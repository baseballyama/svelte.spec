/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the requirements of
  sec-custom-element-lifecycle about the environment of a hosted instance, for every state that a
  program reaches (`Reached`: any class, any operations, any interleaving with the microtasks):

  * `create_target` (ce.lifecycle.target);
  * `reads_from_empty`, `outer_invisible` (ce.lifecycle.no-context);
  * `create_no_flush`, `runs_need_flush`, `first_flush` (ce.lifecycle.no-flush);
  * `host_value` (ce.lifecycle.host);
  * `creation_error`, `connect_returns`, `retry` (ce.lifecycle.creation-error);
  * `destroy_removes`, `destroy_after_flush`, `disconnect_destroys` (ce.lifecycle.destroy).
-/
import SvelteElements.Pkg19CustomElements06Inv

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender.Comp (CMap Tmpl Ev Stmt Loc readEv applySets setsOf cget ckeys usersL)
open SvelteRender.Upd (MS mountM setM flushM unmountM MReach Op isRun)

variable {K W F V : Type} [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F] [DecidableEq F] [DecidableLT F]
  {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}

/-! ## ce.lifecycle.target -/

theorem kids_lights : ∀ {ns : List DNode}, insts ns = [] → ns = (lights ns).map .light
  | [], _ => rfl
  | .light c :: ns, h => by
    have : insts ns = [] := h
    show _ = DNode.light c :: (lights ns).map .light
    rw [← kids_lights this]
  | .inst g :: _, h => by cases h

theorem expand_lights (out : List SlotOut) (cs : List HChild) :
    expand out (cs.map .light) = cs.map .light := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [expand, List.map_cons, List.flatMap_cons] at ih ⊢; rw [ih]; rfl

/-- A creation that makes an instance succeeded in evaluating the script and the template. -/
theorem create_made {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) (hy : y.p.h.inst.isSome = true) :
    ∃ hd ms mo p, dataStep C O (withData x.p (slotsStep C x).2) = .ok hd ∧
      evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .ok (ms, mo) ∧
      createP C.P (liftO O) (withData x.p (slotsStep C x).2) = .ok p ∧
      y = insertAt (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target x.p.h.nextGen
          { x with p, live := some { target := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target,
                                     res := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).res, ms, mo, pend := [] } } := by
  obtain ⟨hd, hds, hcase⟩ := createE_cases hc hi h
  rcases hcase with ⟨evs, e, _, rfl⟩ | ⟨ms, mo, p, he, hp, hy'⟩
  · have := (dataStep_frame hds).1
    rw [show ({ withData x.p (slotsStep C x).2 with h := hd } : PHost (HV V)).h.inst = none from
      this.trans hi] at hy
    cases hy
  · exact ⟨hd, ms, mo, p, hds, he, hp, hy'⟩

/-- ce.lifecycle.target: in any state that a program reaches, the creation of the instance puts its
    nodes in the shadow root, whose content they are, and changes nothing in the light DOM, when the
    element has a shadow root; otherwise it appends them to the child nodes that the element has. -/
theorem create_target {x y : EHost K W F V} (hr : Reached C O el outer x)
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) :
    (C.shadow = true → y.rootNodes C = some ((y.rendered C).map .own) ∧
      y.childNodes C = x.childNodes C) ∧
    (C.shadow = false → y.rootNodes C = none ∧
      y.childNodes C = x.childNodes C ++ (y.rendered C).map .own) ∧
    x.childNodes C = (lights x.kids).map .light := by
  have hx := inv_reached hr
  have hl : x.live = none := by
    have := hx.live_inst; rw [hi] at this; simpa using this
  obtain ⟨_, hk, hroot⟩ := hx.hnone hl
  have hcs : ∀ out, expand out x.kids = (lights x.kids).map .light := by
    intro out
    conv => lhs; rw [kids_lights hk]
    exact expand_lights out _
  obtain ⟨hd, ms, mo, p, _, _, _, rfl⟩ := create_made hc hi h hy
  have hsh := hx.hasRoot
  refine ⟨fun hs => ?_, fun hs => ?_, hcs _⟩
  · rw [hs] at hsh hroot
    have hroot' : x.root = some [] := hroot
    simp only [hostedOpts, hsh, ↓reduceIte, insertAt]
    constructor
    · unfold EHost.rootNodes
      show Option.map _ (x.root.map _) = _
      rw [hroot']; simp [expand]
    · unfold EHost.childNodes; rw [hcs]; exact (hcs _).symm
  · rw [hs] at hsh hroot
    have hroot' : x.root = none := hroot
    simp only [hostedOpts, hsh, Bool.false_eq_true, ↓reduceIte, insertAt]
    constructor
    · unfold EHost.rootNodes; show Option.map _ x.root = _; rw [hroot']; rfl
    · unfold EHost.childNodes
      show expand _ (x.kids ++ [DNode.inst _]) = _
      rw [show ∀ (o : List SlotOut) (a b : List DNode), expand o (a ++ b) = expand o a ++ expand o b from
        fun o a b => List.flatMap_append, hcs, hcs]
      congr 1
      simp [expand]

/-! ## The events of the instances -/

/-- The scripts, effects and contexts of a hosted instance are at every moment a state that the
    machine reaches from a mount without a current component context and without `context` option;
    so is where every event of an earlier instance comes from. -/
theorem events_from {x : EHost K W F V} (hr : Reached C O el outer x) :
    ∀ e ∈ x.events, ∃ st : MS K W, MReach C.keys0 [] none C.life st ∧ e ∈ st.log := by
  obtain ⟨ops, h⟩ := hr
  have key : ∀ (ops : List (EOp V)) (x y : EHost K W F V), Inv C el outer x →
      (∀ e ∈ x.hist, ∃ st : MS K W, MReach C.keys0 [] none C.life st ∧ e ∈ st.log) →
      runE C O x ops = .ok y →
      ∀ e ∈ y.hist, ∃ st : MS K W, MReach C.keys0 [] none C.life st ∧ e ∈ st.log := by
    intro ops
    induction ops with
    | nil =>
      intro x y _ hh h
      simp only [runE, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact hh
    | cons op ops ih =>
      intro x y hx hh h
      obtain ⟨z, h1, h2⟩ := except_bind_ok h
      refine ih z y (inv_step hx op h1) ?_ h2
      have same : z.hist = x.hist → ∀ e ∈ z.hist, ∃ st : MS K W, MReach C.keys0 [] none C.life st ∧ e ∈ st.log :=
        fun e => by rw [e]; exact hh
      have fl : ∀ u : EHost K W F V, (flushLive C u).hist = u.hist := by
        intro u; unfold flushLive; split <;> rfl
      have tc : ∀ (u : EHost K W F V) f, (touch u f).hist = u.hist := by
        intro u f; unfold touch; split <;> rfl
      cases op with
      | attr n s =>
        obtain ⟨p, _, h1⟩ := except_bind_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact same rfl
      | setProp n v =>
        obtain ⟨p, _, h1⟩ := except_bind_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
        refine same ?_
        unfold andFlush; split
        · exact fl _
        · rfl
      | assign n v | read n | connect | disconnect | append c | removeChild k =>
        simp only [stepE, pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact same rfl
      | key i v | write i v =>
        simp only [stepE, pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact same (tc _ _)
      | flushSync =>
        obtain ⟨p, _, h1⟩ := except_bind_ok h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact same (fl _)
      | micro =>
        simp only [stepE] at h1
        split at h1
        · simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact same rfl
        · rename_i t ts hq
          have hx' : Inv C el outer { x with p := { x.p with h := { x.p.h with queue := ts } } } :=
            hx.props ⟨rfl, rfl, rfl⟩
          cases t with
          | create =>
            dsimp only at h1
            cases hc : x.p.h.connected && x.p.h.inst.isNone with
            | false => rw [createE_noop (x := { x with p := { x.p with h := { x.p.h with queue := ts } } }) hc h1]; exact hh
            | true =>
              obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
              obtain ⟨hd, _, hcase⟩ := createE_cases (x := { x with p := { x.p with h := { x.p.h with queue := ts } } })
                c1 (by simpa using c2) h1
              rcases hcase with ⟨evs, e, he, rfl⟩ | ⟨ms, mo, p, he, hp, rfl⟩
              · intro e' he'
                rcases List.mem_append.mp he' with m | m
                · exact hh e' m
                · unfold evalBody at he
                  dsimp only at he
                  split at he
                  · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1] at m; cases m
                  · split at he
                    · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1] at m; cases m
                    · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1] at m
                      exact ⟨_, .mount, m⟩
                    · cases he
              · unfold insertAt; split <;> exact hh
          | destroy =>
            simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
            unfold destroyE
            split
            · rename_i l i _ hl _
              obtain ⟨_, _, _, _, _, _, _, hm⟩ := hx'.hsome l hl
              intro e he
              have he' : e ∈ x.hist ++ (unmountM l.ms).log := by
                revert he; unfold removeFrom; split <;> exact id
              rcases List.mem_append.mp he' with m | m
              · exact hh e m
              · exact ⟨_, hm.elim fun _ h => h.reach.op .unmount, m⟩
            · exact hh
          | flush =>
            obtain ⟨p, _, h1⟩ := except_bind_ok h1
            simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
            rw [fl]; exact hh
  have hx := inv_run ops (.new C el outer) h
  intro e he
  rcases List.mem_append.mp he with m | m
  · exact key ops _ x (.new C el outer) (fun _ m => by cases m) h e m
  · cases hl : x.live with
    | none => rw [hl] at m; cases m
    | some l =>
      rw [hl] at m
      obtain ⟨_, _, _, _, _, _, _, hm⟩ := hx.hsome l hl
      exact ⟨_, hm.elim fun _ h => h.reach, m⟩

/-! ## ce.lifecycle.no-context -/

theorem unmount_log {src : Nat → Option Nat} {caller : List (Option (CMap K W))} {opt : Option (CMap K W)}
    {t : Tmpl K W} {st : MS K W} (h : MReach src caller opt t st) :
    ∃ evs, (unmountM st).log = st.log ++ evs ∧
      ∀ e ∈ evs, e = .removed [] ∨ ∃ c r, e = .teardown c r := by
  obtain ⟨ts, _, hs⟩ := SvelteRender.Upd.machine_reach h
  have h2 := SvelteRender.Upd.sim_unmount hs
  have h4 := hs.2.2.2
  cases hrt : st.root with
  | none => exact ⟨[], by simp [unmountM, hrt], by simp⟩
  | some r =>
    rw [hrt] at h4
    cases he : ts.effs with
    | none => rw [he] at h4; exact h4.elim
    | some E =>
      refine ⟨SvelteRender.Comp.unmount E, ?_, ?_⟩
      · rw [h2.2.1, hs.2.1]
        obtain ⟨k, e, l⟩ := ts
        simp only at he; subst he; rfl
      · intro e hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl rfl
        · rw [SvelteRender.Comp.tdL_users] at hm
          obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hm
          simp only [SvelteRender.Comp.tdEv] at hu
          split at hu
          · cases hu; exact .inr ⟨_, _, rfl⟩
          · cases hu

/-- Every context read of a mounted tree, at any time, starts from the map of its root context. -/
theorem machine_reads {src : Nat → Option Nat} {caller : List (Option (CMap K W))} {opt : Option (CMap K W)}
    {t : Tmpl K W} {st : MS K W} (h : MReach src caller opt t st) :
    ∀ e ∈ st.log, e.isRead = true → ∃ σ c A S j s, Loc σ [] t c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j))
        (SvelteRender.Comp.ctxMap (SvelteRender.Comp.inherit caller) opt)) s = some e := by
  induction h with
  | mount =>
    intro e he hrd
    have : (mountM src caller opt t).log = (SvelteRender.Comp.mount src caller opt t).1 :=
      (SvelteRender.Upd.sim_mount src caller opt t).2.1
    rw [this] at he
    exact ⟨src, SvelteRender.Comp.mount_read src caller opt t e he hrd⟩
  | @op st o h ih =>
    intro e he hrd
    cases o with
    | set i v =>
      refine ih e ?_ hrd
      have : (setM i v st).log = st.log := by unfold setM; split <;> rfl
      rw [← this]; exact he
    | flush =>
      obtain ⟨evs, h1, h2⟩ := SvelteRender.Upd.machine_flush_reads h
      have he' : e ∈ (flushM st).log := he
      rw [h1] at he'
      rcases List.mem_append.mp he' with m | m
      · exact ih e m hrd
      · exact ⟨st.src, h2 e m hrd⟩
    | unmount =>
      obtain ⟨evs, h1, h2⟩ := unmount_log h
      have he' : e ∈ (unmountM st).log := he
      rw [h1] at he'
      rcases List.mem_append.mp he' with m | m
      · exact ih e m hrd
      · rcases h2 e m with rfl | ⟨_, _, rfl⟩ <;> cases hrd

/-- ce.lifecycle.no-context: every value that `getContext`, `hasContext` and `getAllContexts` give in
    any instance of the hosted tree, at the creation or in a branch created later, is that of the
    empty map with the `setContext` calls of the hosted components that contain the instance and of
    its own script before the read. Whatever `outer` is, nothing of it is seen. -/
theorem reads_from_empty {x : EHost K W F V} (hr : Reached C O el outer x) (e : Ev K W)
    (he : e ∈ x.events) (hrd : e.isRead = true) :
    ∃ σ c A S j s, Loc σ [] C.life c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) []) s = some e := by
  obtain ⟨st, hm, he⟩ := events_from hr e he
  exact machine_reads hm e he hrd

/-- The context keys that the instance scripts of a hosted tree set (sec-setcontext). -/
def SetsKey (t : Tmpl K W) (k : K) : Prop :=
  ∃ σ c A S w, Loc σ [] t c A S ∧ (k, w) ∈ (A.map setsOf).flatten ++ setsOf S

theorem setsOf_take (k : K) (w : W) : ∀ (S : List (Stmt K W)) (j : Nat), (k, w) ∈ setsOf (S.take j) → (k, w) ∈ setsOf S
  | [], j, h => by simp at h; cases h
  | s :: S, 0, h => by cases h
  | s :: S, j + 1, h => by
    rw [List.take_succ_cons] at h
    cases s with
    | set k' w' =>
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (setsOf_take k w S j h)
    | _ => exact setsOf_take k w S j h

/-- ce.lifecycle.no-context: `getContext(k)` gives undefined, and `hasContext(k)` false, in every
    hosted instance when no component of the hosted tree sets the key `k`, also when a component
    whose template contains the element set it (`outer` is arbitrary). -/
theorem outer_invisible {x : EHost K W F V} (hr : Reached C O el outer x) {k : K} (hk : ¬ SetsKey C.life k)
    {e : Ev K W} (he : e ∈ x.events) (hrd : e.isRead = true) :
    ∃ σ c A S j s, Loc σ [] C.life c A S ∧ S[j]? = some s ∧ (s = .get k → e = .got c j none) ∧
      (s = .has k → e = .had c j false) ∧ (s = .all → ∃ ks, e = .keys c j ks ∧ k ∉ ks) := by
  obtain ⟨σ, c, A, S, j, s, hl, hs, h⟩ := reads_from_empty hr e he hrd
  have hno : ∀ w, (k, w) ∉ (A.map setsOf).flatten ++ setsOf (S.take j) := by
    intro w hw
    refine hk ⟨σ, c, A, S, w, hl, ?_⟩
    rcases List.mem_append.mp hw with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (setsOf_take k w S j m)
  have hg : cget k (applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) []) = none := by
    rw [SvelteRender.Comp.cget_applySets_unset k _ _ hno]; rfl
  refine ⟨σ, c, A, S, j, s, hl, hs, ?_, ?_, ?_⟩
  · rintro rfl; simp only [readEv, hg, Option.some.injEq] at h; exact h.symm
  · rintro rfl; simp only [readEv, hg, Option.some.injEq] at h; exact h.symm
  · rintro rfl
    simp only [readEv, Option.some.injEq] at h
    refine ⟨_, h.symm, ?_⟩
    intro hm
    generalize applySets ((A.map setsOf).flatten ++ setsOf (S.take j)) [] = m at hg hm
    induction m with
    | nil => cases hm
    | cons p m ih =>
      obtain ⟨a, b⟩ := p
      simp only [cget] at hg
      split at hg
      · cases hg
      · rename_i hne
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hne rfl
        · exact ih hg hm

/-! ## ce.lifecycle.no-flush -/

/-- Whether an event is a run or a teardown of an effect (sec-runusereffects). -/
def isEffect : Ev K W → Bool
  | .run .. | .teardown .. => true
  | _ => false

theorem mount_log (src : Nat → Option Nat) (caller : List (Option (CMap K W))) (opt : Option (CMap K W))
    (t : Tmpl K W) : (mountM src caller opt t).log = (SvelteRender.Comp.mount src caller opt t).1 :=
  (SvelteRender.Upd.sim_mount src caller opt t).2.1

theorem mount_no_effect (src : Nat → Option Nat) (caller : List (Option (CMap K W))) (opt : Option (CMap K W))
    (t : Tmpl K W) : ∀ e ∈ (SvelteRender.Comp.mount src caller opt t).1, isEffect e = false := by
  intro e he
  obtain ⟨h1, h2⟩ := SvelteRender.Comp.inst_no_run src t (opt :: caller) [] e he
  cases e with
  | run c r => exact absurd rfl (h1 c r)
  | teardown c r => exact absurd rfl (h2 c r)
  | _ => rfl

/-- ce.lifecycle.no-flush: the creation evaluates the instance scripts of the hosted tree and its
    template (`evs` is what they log in the order of the document, `rendered` the nodes they give,
    already in place, `create_target`), and no effect: no `$effect` or `onMount` callback and no
    teardown runs. A flush is pending afterwards. -/
theorem create_no_flush {x y : EHost K W F V} (hr : Reached C O el outer x)
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) :
    y.events = x.events ++ (SvelteRender.Comp.mount C.keys0 [] none C.life).1 ∧
      (∀ e ∈ (SvelteRender.Comp.mount C.keys0 [] none C.life).1, isEffect e = false) ∧
      Task.flush ∈ y.p.h.queue := by
  have hx := inv_reached hr
  have hl : x.live = none := by
    have := hx.live_inst; rw [hi] at this; simpa using this
  obtain ⟨hd, ms, mo, p, _, he, hp, rfl⟩ := create_made hc hi h hy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ :=
    Pkg19CustomElements04.create_any C.P (liftO O) (withData x.p (slotsStep C x).2) p hi hc hp
  obtain ⟨e1, _, _, _⟩ := evalBody_ok he
  refine ⟨?_, mount_no_effect _ _ _ _, ?_⟩
  · have : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (insertAt t g u).events = u.events := by
      intro t g u; cases t <;> rfl
    rw [this]
    simp only [EHost.events, hl, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      List.append_nil]
    rw [e1]; exact congrArg _ (mount_log _ _ _ _)
  · unfold insertAt; split <;> exact hq

/-- An operation that does not flush runs no `$effect` or `onMount` callback (ce.lifecycle.no-flush):
    the new events of any other operation, a creation included, contain none, in every state. -/
theorem runs_need_flush {x y : EHost K W F V} (hr : Reached C O el outer x) (op : EOp V)
    (hf : flushes C x op = false) (h : stepE C O x op = .ok y) :
    ∃ evs, y.events = x.events ++ evs ∧ ∀ e ∈ evs, isRun e = false := by
  have hx := inv_reached hr
  have same : ∀ {y : EHost K W F V}, y.events = x.events → ∃ evs, y.events = x.events ++ evs ∧ ∀ e ∈ evs, isRun e = false :=
    fun e => ⟨[], by rw [e, List.append_nil], by simp⟩
  cases op with
  | attr n s =>
    obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact same rfl
  | setProp n v =>
    obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    unfold andFlush; rw [hf]; exact same rfl
  | assign n v | read n | connect | disconnect | append c | removeChild k =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h; subst h; exact same rfl
  | key i v =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine same ?_
    unfold touch; split
    · rfl
    · rename_i l hl
      simp only [EHost.events, hl, Option.map_some, Option.getD_some]
      have : (setM i v l.ms).log = l.ms.log := by unfold setM; split <;> rfl
      rw [this]
  | write i v =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine same ?_
    unfold touch; split
    · rfl
    · rename_i l hl; simp only [EHost.events, hl, Option.map_some, Option.getD_some]
  | flushSync => cases hf
  | micro =>
    simp only [stepE] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact same rfl
    · rename_i t ts hq
      have hx' : Inv C el outer { x with p := { x.p with h := { x.p.h with queue := ts } } } :=
        hx.props ⟨rfl, rfl, rfl⟩
      cases t with
      | flush => simp [flushes, hq] at hf
      | create =>
        dsimp only at h
        cases hc : x.p.h.connected && x.p.h.inst.isNone with
        | false => rw [createE_noop (x := { x with p := { x.p with h := { x.p.h with queue := ts } } }) hc h]; exact same rfl
        | true =>
          obtain ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp hc
          have c2' : x.p.h.inst = none := by simpa using c2
          have hl : x.live = none := by
            have := hx.live_inst; rw [c2'] at this; simpa using this
          obtain ⟨hd, _, hcase⟩ := createE_cases (x := { x with p := { x.p with h := { x.p.h with queue := ts } } })
            c1 c2' h
          have hrun : ∀ e ∈ (mountM C.keys0 [] none C.life).log, isRun e = false := by
            intro e he
            rw [mount_log] at he
            have := mount_no_effect _ _ _ _ e he
            cases e <;> first | rfl | cases this
          rcases hcase with ⟨evs, e, he, rfl⟩ | ⟨ms, mo, p, he, hp, rfl⟩
          · refine ⟨evs, ?_, ?_⟩
            · simp only [EHost.events, hl, Option.map_none, Option.getD_none, List.append_nil]
            · unfold evalBody at he
              dsimp only at he
              split at he
              · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1]; simp
              · split at he
                · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1]; simp
                · simp only [Except.error.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact hrun
                · cases he
          · obtain ⟨e1, _, _, _⟩ := evalBody_ok he
            refine ⟨ms.log, ?_, by rw [e1]; exact hrun⟩
            have : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (insertAt t g u).events = u.events := by
              intro t g u; cases t <;> rfl
            rw [this]
            simp only [EHost.events, hl, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
              List.append_nil]
      | destroy =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        unfold destroyE
        split
        · rename_i l i _ hl _
          have hl' : x.live = some l := hl
          obtain ⟨_, _, _, _, _, _, _, hm⟩ := hx'.hsome l hl
          obtain ⟨evs, h1, h2⟩ := unmount_log (hm.elim fun _ h => h.reach)
          refine ⟨evs, ?_, ?_⟩
          · have : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (removeFrom t g u).events = u.events := by
              intro t g u; cases t <;> rfl
            rw [this]
            simp only [EHost.events, hl', Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
              List.append_nil, h1, List.append_assoc]
          · intro e he
            rcases h2 e he with rfl | ⟨_, _, rfl⟩ <;> rfl
        · exact same rfl

/-- The first flush of a mounted tree whose keys did not change (sec-flush): it logs the callbacks of
    the effects that the mount registered, and nothing else. -/
theorem machine_first_flush (src : Nat → Option Nat) (caller : List (Option (CMap K W)))
    (opt : Option (CMap K W)) (t : Tmpl K W) :
    (flushM (mountM src caller opt t)).log = (mountM src caller opt t).log ++
      (usersL (SvelteRender.Comp.mount src caller opt t).2).filterMap
        (fun u => if u.2.2.1.logsRun then some (.run u.1 u.2.1) else none) := by
  have hs := SvelteRender.Upd.sim_flush (SvelteRender.Upd.sim_mount src caller opt t)
  rw [hs.2.1, mount_log]
  show _ ++ (SvelteRender.Comp.step src (SvelteRender.Comp.mount src caller opt t).2).1 = _
  congr 1
  unfold SvelteRender.Comp.step
  dsimp only
  rw [show SvelteRender.Comp.updL src (SvelteRender.Comp.mount src caller opt t).2 =
    ([], (SvelteRender.Comp.mount src caller opt t).2) from
    SvelteRender.Comp.updL_ok src _ (SvelteRender.Comp.inst_ok src t (opt :: caller) [])]
  exact SvelteRender.Comp.mount_runs src

/-- ce.lifecycle.no-flush: the flush after a creation runs the callbacks of the effects of the whole
    hosted tree that the creation registered (`onMount` and `$effect` callbacks, those of
    `onDestroy` only register the teardown): each once, after what the creation logged. The flush
    can be the pending microtask or an explicit `flushSync()`. -/
theorem first_flush {x y : EHost K W F V} (hr : Reached C O el outer x)
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) :
    (flushLive C y).events = y.events ++
      (usersL (SvelteRender.Comp.mount C.keys0 [] none C.life).2).filterMap
        (fun u => if u.2.2.1.logsRun then some (.run u.1 u.2.1) else none) := by
  have hx := inv_reached hr
  have hl : x.live = none := by
    have := hx.live_inst; rw [hi] at this; simpa using this
  obtain ⟨hd, ms, mo, p, _, he, hp, rfl⟩ := create_made hc hi h hy
  obtain ⟨e1, _, _, _⟩ := evalBody_ok he
  have ev : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (insertAt t g u).events = u.events ∧
      (flushLive C (insertAt t g u)).events = (flushLive C u).events := by
    intro t g u; cases t <;> refine ⟨rfl, ?_⟩ <;> (unfold insertAt flushLive; dsimp only; split <;> rfl)
  rw [(ev _ _ _).1, (ev _ _ _).2]
  simp only [flushLive, EHost.events, Option.map_some, Option.getD_some]
  rw [e1, List.append_assoc]
  exact congrArg _ (machine_first_flush C.keys0 [] none C.life)

/-- The operations that flush do so with `flushLive` (ce.lifecycle.no-flush): `flushSync()` and the
    pending microtask flush. -/
theorem flush_ops {x y : EHost K W F V} :
    (stepE C O x .flushSync = .ok y → y.events = (flushLive C x).events) ∧
      (∀ ts, x.p.h.queue = .flush :: ts → stepE C O x .micro = .ok y → y.events = (flushLive C x).events) := by
  have e : ∀ p : PHost (HV V), (flushLive C { x with p }).events = (flushLive C x).events := by
    intro p; unfold flushLive; dsimp only; split <;> rfl
  constructor
  · intro h
    obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact e p
  · intro ts hq h
    simp only [stepE, hq] at h
    obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact e p

/-! ## ce.lifecycle.host -/

theorem record_host (r : List (String × Entry V)) (sl : List (String × SlotVal)) (e : Nat) :
    getAttr "$$host" ([("$$slots", .slots sl), ("$$host", .host e), ("$$events", .events)].foldl
      (fun r (x : String × Entry V) => setAttr x.1 x.2 r) r) = some (.host e) := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [getAttr_setAttr_ne _ (by decide), getAttr_setAttr_same]

/-- ce.lifecycle.host: in every state that a program reaches in which the element has an instance
    (the first one, one of a later connection, before or after any flush), `$host()` is the element,
    also when the program stored a prop value under the name `$$host`. -/
theorem host_value {x : EHost K W F V} (hr : Reached C O el outer x)
    (hi : x.p.h.inst.isSome = true) : x.hostValue = some el := by
  have hx := inv_reached hr
  cases hl : x.live with
  | none => rw [(hx.hnone hl).1] at hi; cases hi
  | some l =>
    obtain ⟨i, sl, a, _, c, _⟩ := hx.hsome l hl
    unfold EHost.hostValue EHost.record
    rw [hl, a]
    dsimp only
    rw [c]
    unfold recordOf
    rw [record_host]

/-! ## ce.lifecycle.creation-error -/

theorem adopt_congr (O : Oracle V) (q : List Task) (c : Bool) : ∀ (l : List PropDef) (h : Host V),
    adopt O l { h with queue := q, connected := c } = { adopt O l h with queue := q, connected := c }
  | [], _ => rfl
  | d :: l, h => by
    unfold adopt
    dsimp only
    split
    · rename_i v _ _
      split
      · exact adopt_congr O q c l h
      · exact adopt_congr O q c l { h with data := setAttr d.name v h.data, own := remAttr d.name h.own }
    · exact adopt_congr O q c l h

/-- Steps 8 and 9 of connectedCallback read neither the queue nor [[Connected]]. -/
theorem dataStep_congr {y : PHost (HV V)} {hd : Host (HV V)} (q : List Task) (c : Bool)
    (h : dataStep C O y = .ok hd) :
    dataStep C O { y with h := { y.h with queue := q, connected := c } } =
      .ok { hd with queue := q, connected := c } := by
  unfold dataStep at h ⊢
  obtain ⟨ds, h1, h2⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  show (initialDataL C.P (liftO O) y.h.attrs y.h.data).bind _ = _
  rw [h1, ← h2]
  exact congrArg Except.ok (adopt_congr (liftO O) q c C.P.defs { y.h with data := ds })

theorem dataStep_congr_ex {y : PHost (HV V)} {hd : Host (HV V)} (q : List Task) (c : Bool)
    (h : dataStep C O { y with h := { y.h with queue := q, connected := c } } = .ok hd) :
    ∃ hd0, dataStep C O y = .ok hd0 ∧ hd = { hd0 with queue := q, connected := c } := by
  have := dataStep_congr (C := C) (O := O) y.h.queue y.h.connected h
  refine ⟨_, this, ?_⟩
  obtain ⟨_, a, b, c'⟩ := dataStep_frame h
  cases hd
  simp only at a b c'
  subst a; subst c'; rfl

/-- ce.lifecycle.creation-error: when the evaluation of the instance script or of the template
    throws `e` in the creation microtask, the microtask completes (the program goes on, `.ok`), the
    exception is added to those reported as uncaught, the element has no instance, and it renders
    nothing: the child nodes of the element and of its shadow root are those from before. -/
theorem creation_error {x : EHost K W F V} (hr : Reached C O el outer x) {ts : List Task}
    (hq : x.p.h.queue = .create :: ts) (hc : x.p.h.connected = true) (hi : x.p.h.inst = none)
    {hd : Host (HV V)} (hs : dataStep C O (withData x.p (slotsStep C x).2) = .ok hd)
    {evs : List (Ev K W)} {e : HV V}
    (he : evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .error (evs, e)) :
    ∃ y, stepE C O x .micro = .ok y ∧ y.errs = x.errs ++ [e] ∧ y.p.h.inst = none ∧ y.live = none ∧
      y.childNodes C = x.childNodes C ∧ y.rootNodes C = x.rootNodes C ∧ y.kids = x.kids ∧
      y.p.h.connected = true ∧ y.p.h.queue = ts ∧ y.tries = x.tries + 1 := by
  have hx := inv_reached hr
  have hl : x.live = none := by
    have := hx.live_inst; rw [hi] at this; simpa using this
  have hs' := dataStep_congr ts x.p.h.connected hs
  obtain ⟨f1, _, _, _⟩ := dataStep_frame hs
  let p' : PHost (HV V) := { x.p with h := { hd with queue := ts, connected := x.p.h.connected } }
  have hpi : p'.h.inst = none := f1.trans hi
  refine ⟨{ x with p := p', tries := x.tries + 1, errs := x.errs ++ [e], hist := x.hist ++ evs },
    ?_, rfl, hpi, hl, ?_, ?_, rfl, hc, rfl, rfl⟩
  · simp only [stepE, hq]
    unfold createE
    have hcond : (x.p.h.connected && x.p.h.inst.isNone) = true := by simp [hc, hi]
    simp only [hcond, ↓reduceIte]
    show (dataStep C O { withData x.p (slotsStep C x).2 with h :=
      { (withData x.p (slotsStep C x).2).h with queue := ts, connected := x.p.h.connected } }).bind _ = _
    rw [hs']
    simp only [Except.bind]
    split
    · rename_i evs' e' he'
      have := (show Except.error (evs, e) = Except.error (evs', e') from (Eq.symm he).trans he')
      cases this; rfl
    · rename_i ms mo he'
      cases (show Except.error (evs, e) = Except.ok (ms, mo) from (Eq.symm he).trans he')
  · unfold EHost.childNodes EHost.rendered
    dsimp only
    rw [hpi, hi]
  · unfold EHost.rootNodes EHost.rendered
    dsimp only
    rw [hpi, hi]

/-- ce.lifecycle.creation-error: `connectedCallback` returns before anything of the component is
    evaluated: connecting never throws, and it logs nothing and reports no exception; the creation is
    a microtask that is queued. -/
theorem connect_returns (x : EHost K W F V) :
    ∃ y, stepE C O x .connect = .ok y ∧ y.events = x.events ∧ y.errs = x.errs ∧ y.tries = x.tries ∧
      (x.p.h.inst = none → y.p.h.queue = x.p.h.queue ++ [.create]) := by
  refine ⟨_, rfl, rfl, rfl, rfl, fun hi => ?_⟩
  simp [connectP, connect, hi]

/-- ce.lifecycle.creation-error: an element without an instance (after a failed creation, or after a
    destruction) that is disconnected and connected again attempts the creation again: the evaluation
    is that of the attempt after the ones that failed, and its result decides whether the element has
    an instance, whose nodes it then shows, or reports the exception and stays without one. -/
theorem retry {x z : EHost K W F V} (hr : Reached C O el outer x) (hq : x.p.h.queue = [])
    (hi : x.p.h.inst = none) (h : runE C O x [.disconnect, .connect, .micro, .micro] = .ok z) :
    ∃ hd, dataStep C O (withData x.p (slotsStep C x).2) = .ok hd ∧
      match evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries with
      | .ok _ => z.p.h.inst.isSome = true ∧ z.live.isSome = true ∧ z.tries = x.tries ∧ z.errs = x.errs
      | .error (_, e) => z.p.h.inst = none ∧ z.tries = x.tries + 1 ∧ z.errs = x.errs ++ [e] := by
  let u : EHost K W F V := { x with p := { x.p with h := { x.p.h with queue := [], connected := true } } }
  have hu : createE C O u = .ok z := by
    have e1 : stepE C O x .disconnect = .ok { x with p := { x.p with h := { x.p.h with
        queue := [.destroy], connected := false } } } := by
      simp [stepE, disconnectP, disconnect, hq]; rfl
    have e2 : stepE C O { x with p := { x.p with h := { x.p.h with queue := [.destroy], connected := false } } }
        .connect = .ok { x with p := { x.p with h := { x.p.h with queue := [.destroy, .create], connected := true } } } := by
      simp [stepE, connectP, connect, hi]; rfl
    have e3 : stepE C O { x with p := { x.p with h := { x.p.h with queue := [.destroy, .create], connected := true } } }
        .micro = .ok { x with p := { x.p with h := { x.p.h with queue := [.create], connected := true } } } := by
      simp [stepE, destroyE]; rfl
    obtain ⟨a, h1, h⟩ := except_bind_ok h
    rw [e1] at h1; cases h1
    obtain ⟨a, h1, h⟩ := except_bind_ok h
    rw [e2] at h1; cases h1
    obtain ⟨a, h1, h⟩ := except_bind_ok h
    rw [e3] at h1; cases h1
    obtain ⟨a, h1, h⟩ := except_bind_ok h
    simp only [runE, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact h1
  have hx := inv_reached hr
  have hl : x.live = none := by
    have := hx.live_inst; rw [hi] at this; simpa using this
  obtain ⟨hd', h1, hcase⟩ := createE_cases (x := u) rfl hi hu
  obtain ⟨hd, h2, rfl⟩ := dataStep_congr_ex (y := withData x.p (slotsStep C x).2) [] true h1
  refine ⟨hd, h2, ?_⟩
  have hev : ∀ (t : Target) (g : Nat) (v : EHost K W F V), (insertAt t g v).p = v.p ∧
      (insertAt t g v).live = v.live ∧ (insertAt t g v).tries = v.tries ∧ (insertAt t g v).errs = v.errs := by
    intro t g v; cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hcase with ⟨evs, e, he, rfl⟩ | ⟨ms, mo, p, he, hp, rfl⟩
  · rw [show evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .error (evs, e) from he]
    exact ⟨(dataStep_frame h2).1.trans hi, rfl, rfl⟩
  · rw [show evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .ok (ms, mo) from he]
    obtain ⟨g1, g2, g3, g4⟩ := hev (hostedOpts u (slotsStep C u).1 hd.data : MountOpts K W V).target u.p.h.nextGen
      { u with p, live := some { target := (hostedOpts u (slotsStep C u).1 hd.data : MountOpts K W V).target, res := (hostedOpts u (slotsStep C u).1 hd.data : MountOpts K W V).res, ms, mo, pend := [] } }
    obtain ⟨_, _, _, _, _, _, _, c5, _⟩ :=
      Pkg19CustomElements04.create_any C.P (liftO O) (withData u.p (slotsStep C u).2) p hi rfl hp
    refine ⟨?_, ?_, g3, g4⟩
    · refine (congrArg (fun q : PHost (HV V) => q.h.inst.isSome) g1).trans ?_
      show p.h.inst.isSome = true
      rw [c5]; rfl
    · exact (congrArg Option.isSome g2)

/-! ## ce.lifecycle.destroy -/

/-- The teardowns of a hosted tree whose branch slots had the keys `last` at its last flush
    (sec-destroyeffect): the cleanups of `onMount`, the `onDestroy` callbacks and the teardowns of
    `$effect` of every component instance that exists then; none when no flush ran the effects. -/
def teardowns (t : Tmpl K W) : Option (Nat → Option Nat) → List (Ev K W)
  | none => []
  | some σ => (usersL (SvelteRender.Comp.mount σ [] none t).2).filterMap
      (fun u => if u.2.2.1.teardown then some (.teardown u.1 u.2.1) else none)

/-- The effects `es` of a hosted tree: those of the mount, not run, or those after a flush with the
    keys `σ`, that have run. -/
def EffsOf (keys0 : Nat → Option Nat) (t : Tmpl K W) (es : List (SvelteRender.Comp.Eff K W)) :
    Option (Nat → Option Nat) → Prop
  | none => es = (SvelteRender.Comp.mount keys0 [] none t).2
  | some σ => SvelteRender.Comp.Reach [] none t σ es

theorem Stage.unmounts {keys0 : Nat → Option Nat} {t : Tmpl K W} {last : Option (Nat → Option Nat)}
    {st : MS K W} (h : Stage keys0 t last st) :
    (unmountM st).log = st.log ++ (.removed [] :: teardowns t last) := by
  have key : ∃ (ts : SvelteRender.Upd.TS K W) (es : List (SvelteRender.Comp.Eff K W)),
      SvelteRender.Upd.TReach keys0 [] none t ts ∧ SvelteRender.Upd.SimS st ts ∧ ts.effs = some es ∧
        EffsOf keys0 t es last := by
    induction h with
    | fresh => exact ⟨_, _, .mount, SvelteRender.Upd.sim_mount keys0 [] none t, rfl, rfl⟩
    | set i v _ ih =>
      obtain ⟨ts, es, a, b, c, d⟩ := ih
      exact ⟨_, es, a.op (.set i v), SvelteRender.Upd.sim_set b i v, c, d⟩
    | @flush last st _ ih =>
      obtain ⟨ts, es, a, b, c, d⟩ := ih
      have hs := SvelteRender.Upd.sim_flush b
      cases he : (SvelteRender.Upd.treeOp .flush ts).effs with
      | none => simp only [SvelteRender.Upd.treeOp, c] at he; cases he
      | some E =>
        have := SvelteRender.Upd.tinv_flush (SvelteRender.Upd.tinv_reach a) he
        rw [← b.1] at this
        exact ⟨_, E, a.op .flush, hs, he, this⟩
  obtain ⟨ts, es, _, hs, he, hc⟩ := key
  have h2 := SvelteRender.Upd.sim_unmount hs
  rw [h2.2.1, hs.2.1]
  obtain ⟨k, e, l⟩ := ts
  simp only at he; subst he
  show _ ++ SvelteRender.Comp.unmount es = _
  congr 1
  cases last with
  | none =>
    have hc : es = _ := hc
    subst hc
    exact SvelteRender.Comp.unmount_before_flush keys0
  | some σ => exact SvelteRender.Comp.unmount_spec hc

theorem lights_filter (g : Nat) : ∀ ns : List DNode, lights (ns.filter (· != .inst g)) = lights ns
  | [] => rfl
  | .light c :: ns => by simpa [lights, List.filter_cons] using lights_filter g ns
  | .inst g' :: ns => by
    have := lights_filter g ns
    by_cases h : g' = g
    · subst h; simpa [lights, List.filter_cons] using this
    · simpa [lights, List.filter_cons, h] using this

/-- ce.lifecycle.destroy: when the microtask of a disconnection runs and the element is still
    disconnected, its instance is destroyed: its nodes are gone from the shadow root or from the
    element, whose other child nodes stay in their order; its nodes are removed before its teardown
    functions and `onDestroy` callbacks run, each once, for every component instance of the hosted tree
    whose effects ran (`teardowns`); and nothing of it is left to run. -/
theorem destroy_removes {x : EHost K W F V} (hr : Reached C O el outer x)
    (hc : x.p.h.connected = false) (hi : x.p.h.inst.isSome = true) :
    ∃ l last, x.live = some l ∧ Stage C.keys0 C.life last l.ms ∧
      (destroyE x).events = x.events ++ (.removed [] :: teardowns C.life last) ∧
      (destroyE x).p.h.inst = none ∧ (destroyE x).live = none ∧
      (destroyE x).childNodes C = (lights x.kids).map .light ∧
      (destroyE x).rootNodes C = (if C.shadow then some [] else none) := by
  have hx := inv_reached hr
  have hd := inv_destroy hx
  cases hl : x.live with
  | none => rw [(hx.hnone hl).1] at hi; cases hi
  | some l =>
    obtain ⟨i, sl, a, b, c, d, r, last, m⟩ := hx.hsome l hl
    have e : destroyE x = removeFrom l.target i.gen { x with p := { x.p with h := destroy x.p.h }, live := none, hist := x.hist ++ (unmountM l.ms).log } := by
      unfold destroyE; rw [hc, hl, a]
    have hev : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (removeFrom t g u).events = u.events ∧
        (removeFrom t g u).live = u.live ∧ lights (removeFrom t g u).kids = lights u.kids := by
      intro t g u
      cases t with
      | shadowRoot => exact ⟨rfl, rfl, rfl⟩
      | element => exact ⟨rfl, rfl, lights_filter g u.kids⟩
    have hlive : (destroyE x).live = none := by rw [e, (hev _ _ _).2.1]
    obtain ⟨h1, h2, h3⟩ := hd.hnone hlive
    refine ⟨l, last, rfl, m, ?_, h1, hlive, ?_, ?_⟩
    · rw [e, (hev _ _ _).1]
      simp only [EHost.events, hl, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        List.append_nil]
      rw [m.unmounts, List.append_assoc]
    · unfold EHost.childNodes
      conv => lhs; rw [kids_lights h2]
      rw [expand_lights, e, (hev _ _ _).2.2]
    · unfold EHost.rootNodes
      rw [h3]; cases C.shadow <;> simp [expand]

/-- ce.lifecycle.destroy, for an instance whose effects have run (`flushLive`, any flush): all the
    teardowns that its component instances have at that flush run at the destruction, whatever was
    written to its state since (`w`, `i`: nothing, or writes that no flush has seen). -/
theorem destroy_after_flush {x y : EHost K W F V} (hr : Reached C O el outer x) (hr' : Reached C O el outer y)
    {l l' : Live K W F V} (hl : x.live = some l) (hl' : y.live = some l')
    (hy : ∃ ws : List (Nat × Option Nat), l'.ms = ws.foldl (fun a w => setM w.1 w.2 a) (flushM l.ms))
    (hc : y.p.h.connected = false) :
    (destroyE y).events = y.events ++ (.removed [] :: teardowns C.life (some l.ms.src)) := by
  have hx := inv_reached hr
  have hyi := inv_reached hr'
  obtain ⟨i, sl, a, _, _, _, _, last, m⟩ := hx.hsome l hl
  obtain ⟨i', sl', a', _⟩ := hyi.hsome l' hl'
  obtain ⟨ws, hw⟩ := hy
  have hs : ∀ (ws : List (Nat × Option Nat)) (σ : Option (Nat → Option Nat)) (st : MS K W), Stage C.keys0 C.life σ st →
      Stage C.keys0 C.life σ (ws.foldl (fun a w => setM w.1 w.2 a) st) := by
    intro ws
    induction ws with
    | nil => intro _ _ h; exact h
    | cons w ws ih => intro σ st h; exact ih σ _ (.set w.1 w.2 h)
  have hst := hs ws _ _ (Stage.flush m)
  rw [← hw] at hst
  unfold destroyE
  rw [hc, hl', a']
  have hev : ∀ (t : Target) (g : Nat) (u : EHost K W F V), (removeFrom t g u).events = u.events := by
    intro t g u; cases t <;> rfl
  dsimp only
  rw [hev]
  simp only [EHost.events, hl', Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    List.append_nil]
  rw [hst.unmounts, List.append_assoc]

/-- ce.lifecycle.destroy: `disconnectedCallback` destroys nothing itself: it queues one microtask, which
    is `destroyE` when it runs. With nothing else pending, one microtask after the disconnection of
    an element with an instance, it has none. -/
theorem disconnect_destroys {x : EHost K W F V} (hr : Reached C O el outer x) (hq : x.p.h.queue = [])
    (hi : x.p.h.inst.isSome = true) :
    ∃ y z, stepE C O x .disconnect = .ok y ∧ y.events = x.events ∧ y.childNodes C = x.childNodes C ∧
      y.rootNodes C = x.rootNodes C ∧ y.p.h.queue = [.destroy] ∧
      stepE C O y .micro = .ok z ∧ z.p.h.inst = none ∧ z.live = none ∧
      z.childNodes C = (lights x.kids).map .light ∧ z.rootNodes C = (if C.shadow then some [] else none) := by
  have hy : stepE C O x .disconnect = .ok { x with p := disconnectP x.p } := rfl
  have hq' : (disconnectP x.p).h.queue = [.destroy] := by simp [disconnectP, disconnect, hq]
  have r1 := hr.step .disconnect hy
  let u : EHost K W F V := { x with p := { (disconnectP x.p) with h := { (disconnectP x.p).h with queue := [] } } }
  have hz : stepE C O { x with p := disconnectP x.p } .micro = .ok (destroyE u) := by
    simp only [stepE, hq']; rfl
  have ru := inv_reached r1
  have hu : Inv C el outer u := ru.props ⟨rfl, rfl, rfl⟩
  have hd := inv_destroy hu
  have hl : x.live.isSome = true := by rw [(inv_reached hr).live_inst]; exact hi
  have hlive : (destroyE u).live = none := by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hi
    unfold destroyE
    rw [show u.p.h.connected = false from rfl, show u.live = some l from hl, show u.p.h.inst = some i from hi]
    dsimp only
    unfold removeFrom; split <;> rfl
  obtain ⟨h1, h2, h3⟩ := hd.hnone hlive
  refine ⟨_, _, hy, rfl, rfl, rfl, hq', hz, h1, hlive, ?_, ?_⟩
  · unfold EHost.childNodes
    conv => lhs; rw [kids_lights h2]
    rw [expand_lights]
    congr 1
    unfold destroyE
    split
    · unfold removeFrom; split
      · exact lights_filter _ x.kids
      · rfl
    · rfl
  · unfold EHost.rootNodes
    rw [h3]; cases C.shadow <;> simp [expand]

end SvelteElements.Pkg19CustomElements06
