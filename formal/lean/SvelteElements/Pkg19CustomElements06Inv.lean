/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": what holds of a host in its
  environment after every program (`Inv`): where the nodes of its instance are, its target, its
  reserved entries, and that its effects and contexts are a state that the machine of
  `SvelteRender/Rows1016Machine.lean` reaches from a mount without `context` option and without a
  current component context. The requirements of `Pkg19CustomElements06Reqs.lean` follow from it.
-/
import SvelteElements.Pkg19CustomElements06

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender.Comp (CMap Tmpl Ev)
open SvelteRender.Upd (MS mountM setM flushM unmountM MReach Op)

variable {V : Type}

/-! ## The operations on the props keep the instance -/

/-- `y` is connected as `x`, and has an instance if `x` has one, of the same generation. -/
structure Frame (x y : PHost V) : Prop where
  conn : y.h.connected = x.h.connected
  next : y.h.nextGen = x.h.nextGen
  gen : y.h.inst.map (·.gen) = x.h.inst.map (·.gen)

theorem Frame.refl (x : PHost V) : Frame x x := ⟨rfl, rfl, rfl⟩

theorem Frame.trans {x y z : PHost V} (a : Frame x y) (b : Frame y z) : Frame x z :=
  ⟨b.conn.trans a.conn, b.next.trans a.next, b.gen.trans a.gen⟩

theorem frame_writeB (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (v : V) : Frame x (writeB P O x i n v) := by
  obtain ⟨_, _, _, _, b4, b5, i', w1, _, _, w4, _⟩ := writeB_spec P O x i n v
  exact ⟨b4, b5, by rw [w1, hi]; simp [w4]⟩

theorem frame_attr (P : PComp V) (O : Oracle V) (x x' : PHost V) (name : String) (s : Option String)
    (h : changeAttr P O x name s = .ok x') : Frame x x' := by
  unfold changeAttr at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact .refl x
  · split at h
    · have hv := h
      unfold attrChanged at hv
      obtain ⟨v, hv, _⟩ := except_bind_ok hv
      obtain ⟨y, r1, _, _, r4, _, _, r7, r8, r9⟩ := attrChanged_ok P O _ _ _ v hv
      rw [h] at r1; cases r1
      refine ⟨r4, r7, ?_⟩
      rcases hx : x.h.inst with _ | i
      · rw [(r8 hx).1]
      · obtain ⟨j, w1, _, w3, _⟩ := r9 i hx
        rw [w1]; simp only [Option.map_some, w3]
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem frame_ceflush (C : CE.Comp V) (O : Oracle V) (h h' : Host V) (hf : CE.flush C O h = .ok h') :
    h'.connected = h.connected ∧ h'.nextGen = h.nextGen ∧
      h'.inst.map (·.gen) = h.inst.map (·.gen) := by
  obtain ⟨_, a2, a3, _, a5⟩ := Pkg19CustomElements04.flush_frame C O h h' hf
  refine ⟨a3, a2, ?_⟩
  cases hi : h.inst with
  | none => rw [a5 hi, hi]
  | some i =>
    obtain ⟨_, ⟨j, z1, _, _, z4, _⟩, _⟩ := flush_reflects _ O _ _ i hi hf
    rw [z1]; simp [z4]

theorem frame_flush (P : PComp V) (O : Oracle V) (x x' : PHost V) (h : flushP P O x = .ok x') :
    Frame x x' := by
  obtain ⟨hf, _⟩ := Pkg19CustomElements04.flushP_ok h
  obtain ⟨a, b, c⟩ := frame_ceflush _ O _ _ hf
  exact ⟨a, b, c⟩

theorem frame_flushSync (P : PComp V) (O : Oracle V) (x x' : PHost V) (h : flushSyncP P O x = .ok x') :
    Frame x x' :=
  Frame.trans (y := { x with h := { x.h with queue := x.h.queue.filter (· != .flush) } })
    ⟨rfl, rfl, rfl⟩ (frame_flush P O _ _ (Pkg19CustomElements04.flushSyncP_ok h))

theorem frame_setProp (P : PComp V) (O : Oracle V) (x x' : PHost V) (name : String) (v : V)
    (h : setPropP P O x name v = .ok x') : Frame x x' := by
  unfold setPropP at h
  split at h
  · rename_i d hd
    dsimp only at h
    have h0 : Frame x { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } } :=
      ⟨rfl, rfl, rfl⟩
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact h0
    · rename_i i hi
      split at h
      · refine h0.trans (Frame.trans ?_ (frame_flushSync P O _ _ h))
        unfold writeRef
        split
        · exact frame_writeB P O { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } }
            i hi _ _
        · refine ⟨rfl, rfl, ?_⟩
          have hi' : x.h.inst = some i := hi
          show some _ = x.h.inst.map _
          rw [hi']
          simp [(assignProp_props (instComp P x.bound) O i name
              (localV P name (accV P O name (coerce O (some d) v)))).2.2]
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact h0.trans (frame_writeB P O
          { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } } i hi _ _)
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem frame_assign (P : PComp V) (O : Oracle V) (x : PHost V) (n : String) (v : V) :
    Frame x (assignP P O x n v) := by
  obtain ⟨_, _, _, a4, _, a6⟩ := Pkg19CustomElements04.assign_frame P O x n v
  refine ⟨a4, a6, ?_⟩
  unfold assignP
  split
  · rfl
  · rename_i i hi
    split
    · exact (frame_writeB P O x i hi n v).gen
    · show (selfAssign _ O x.h n _).inst.map _ = _
      unfold selfAssign
      rw [hi]
      dsimp only
      have hg := (assignProp_props (instComp P x.bound) O i n (localV P n v)).2.2
      split
      · simp [hg]
      · rw [(schedule_frame _).2.2.2.1]; simp [hg]

theorem frame_read (P : PComp V) (O : Oracle V) (x : PHost V) (n : String) :
    Frame x (readPropP P O x n) := by
  unfold readPropP CE.readProp
  split
  · rename_i i _ hi
    split
    · exact ⟨rfl, rfl, by show some _ = x.h.inst.map _; rw [hi]; simp [(evalProp_props _ O i n).2.2.1]⟩
    · exact .refl x
  · exact .refl x

theorem frame_schedule (x : PHost V) : Frame x { x with h := schedule x.h } := by
  obtain ⟨_, _, _, a, b, c⟩ := schedule_frame x.h
  exact ⟨b, c, by show (schedule x.h).inst.map _ = _; rw [a]⟩

/-! ## The invariant -/

section stage
variable {K W : Type} [DecidableEq K]

/-- The states of the effects of a mounted hosted tree (sec-host-connected step 12: no current component
    context, no `context` option) until it is unmounted: just mounted, after a write, after a flush.
    `last` holds the keys of the branch slots at the last flush, if there was one. -/
inductive Stage (keys0 : Nat → Option Nat) (t : Tmpl K W) : Option (Nat → Option Nat) → MS K W → Prop
  | fresh : Stage keys0 t none (mountM keys0 [] none t)
  | set {last : Option (Nat → Option Nat)} {st : MS K W} (i : Nat) (v : Option Nat) :
      Stage keys0 t last st → Stage keys0 t last (setM i v st)
  | flush {last : Option (Nat → Option Nat)} {st : MS K W} :
      Stage keys0 t last st → Stage keys0 t (some st.src) (flushM st)

theorem Stage.reach {keys0 : Nat → Option Nat} {t : Tmpl K W} {last : Option (Nat → Option Nat)}
    {st : MS K W} (h : Stage keys0 t last st) : MReach keys0 [] none t st := by
  induction h with
  | fresh => exact .mount
  | set i v _ ih => exact ih.op (.set i v)
  | flush _ ih => exact ih.op .flush

end stage

variable {K W F : Type} [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The generations of the instances whose nodes are among the entries, in order. -/
def insts (ns : List DNode) : List Nat := ns.filterMap fun | .light _ => none | .inst g => some g

/-- What the environment of a host is, given whether its class attaches a shadow root: when it has
    an instance, its nodes are at one place in the target and the instance was created with the options of
    sec-host-connected steps 10 to 12; when it has none, no node of an instance is left. -/
structure Inv (C : Hosted K W F V) (el : Nat) (outer : List (Option (CMap K W)))
    (x : EHost K W F V) : Prop where
  hel : x.el = el
  houter : x.outer = outer
  hsome : ∀ l, x.live = some l → ∃ i sl, x.p.h.inst = some i ∧
    l.target = (if C.shadow then .shadowRoot else .element) ∧
    l.res = [("$$slots", .slots sl), ("$$host", .host el), ("$$events", .events)] ∧
    insts x.kids = (if C.shadow then [] else [i.gen]) ∧
    x.root = (if C.shadow then some [.inst i.gen] else none) ∧
    ∃ last, Stage C.keys0 C.life last l.ms
  hnone : x.live = none → x.p.h.inst = none ∧ insts x.kids = [] ∧
    x.root = (if C.shadow then some [] else none)

theorem Inv.new (C : Hosted K W F V) (el : Nat) (outer : List (Option (CMap K W))) :
    Inv C el outer (EHost.new el C.shadow outer) :=
  ⟨rfl, rfl, fun _ h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem Inv.live_inst {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) : x.live.isSome = x.p.h.inst.isSome := by
  cases hl : x.live with
  | none => rw [(h.hnone hl).1]; rfl
  | some l => obtain ⟨i, _, hi, _⟩ := h.hsome l hl; rw [hi]; rfl

theorem Inv.hasRoot {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) : x.root.isSome = C.shadow := by
  cases hl : x.live with
  | none => rw [(h.hnone hl).2.2]; cases C.shadow <;> rfl
  | some l => obtain ⟨i, _, _, _, _, _, hr, _⟩ := h.hsome l hl; rw [hr]; cases C.shadow <;> rfl

/-- An operation on the props only. -/
theorem Inv.props {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) {p : PHost (HV V)} (f : Frame x.p p) :
    Inv C el outer { x with p } := by
  refine ⟨h.hel, h.houter, fun l hl => ?_, fun hl => ?_⟩
  · obtain ⟨i, sl, a, b⟩ := h.hsome l hl
    have g := f.gen
    rw [a] at g
    cases hp : p.h.inst with
    | none => rw [hp] at g; cases g
    | some j =>
      rw [hp] at g
      simp only [Option.map_some, Option.some.injEq] at g
      refine ⟨j, sl, rfl, ?_⟩
      rw [g]; exact b
  · obtain ⟨a, b⟩ := h.hnone hl
    have g := f.gen
    rw [a] at g
    exact ⟨by simpa using g, b⟩

/-- A change of the light DOM. -/
theorem Inv.kids {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) {ks : List DNode} (e : insts ks = insts x.kids) :
    Inv C el outer { x with kids := ks } :=
  ⟨h.hel, h.houter, fun l hl => by
    obtain ⟨i, sl, a, b, c, d, r⟩ := h.hsome l hl; exact ⟨i, sl, a, b, c, e.trans d, r⟩,
    fun hl => by obtain ⟨a, b, c⟩ := h.hnone hl; exact ⟨a, e.trans b, c⟩⟩

/-- A change of the effects or transitions by operations of the machine. -/
theorem Inv.liveMap {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) (f : Live K W F V → Live K W F V)
    (ht : ∀ l, (f l).target = l.target ∧ (f l).res = l.res)
    (hm : ∀ l, (∃ last, Stage C.keys0 C.life last l.ms) → ∃ last, Stage C.keys0 C.life last (f l).ms) :
    Inv C el outer { x with live := x.live.map f } := by
  refine ⟨h.hel, h.houter, fun l hl => ?_, fun hl => h.hnone (by simpa using hl)⟩
  cases hx : x.live with
  | none => rw [hx] at hl; cases hl
  | some l0 =>
    rw [hx] at hl; cases hl
    obtain ⟨i, sl, a, b, c, d, r, m⟩ := h.hsome l0 hx
    exact ⟨i, sl, a, (ht l0).1.trans b, (ht l0).2.trans c, d, r, hm l0 m⟩

theorem inv_flushLive {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) : Inv C el outer (flushLive C x) := by
  have e : flushLive C x = { x with live := x.live.map fun l => { l with
      ms := flushM l.ms, mo := SvelteRender.MotionU.flush C.motion l.mo l.pend, pend := [] } } := by
    unfold flushLive
    split
    · rename_i hl; cases x; simp only at hl; subst hl; rfl
    · rename_i l hl; rw [hl]; rfl
  rw [e]
  exact h.liveMap _ (fun _ => ⟨rfl, rfl⟩) (fun l m => m.elim fun _ m => ⟨_, .flush m⟩)

theorem inv_andFlush {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (b : Bool) (h : Inv C el outer x) : Inv C el outer (andFlush C b x) := by
  unfold andFlush; split
  · exact inv_flushLive h
  · exact h

theorem inv_touch {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Inv C el outer x) (f : Live K W F V → Live K W F V)
    (ht : ∀ l, (f l).target = l.target ∧ (f l).res = l.res)
    (hm : ∀ l, (∃ last, Stage C.keys0 C.life last l.ms) → ∃ last, Stage C.keys0 C.life last (f l).ms) :
    Inv C el outer (touch x f) := by
  unfold touch
  split
  · exact h
  · rename_i l hl
    have := (h.liveMap f ht hm).props (p := { x.p with h := schedule x.p.h }) (frame_schedule x.p)
    rw [hl] at this
    exact this

theorem insts_append (a b : List DNode) : insts (a ++ b) = insts a ++ insts b := List.filterMap_append

theorem insts_eraseLight : ∀ (k : Nat) (ns : List DNode), insts (eraseLight k ns) = insts ns
  | _, [] => by unfold eraseLight; rfl
  | 0, .light _ :: ns => rfl
  | k + 1, .light c :: ns => insts_eraseLight k ns
  | 0, .inst g :: ns => by
    show g :: insts (eraseLight 0 ns) = _; rw [insts_eraseLight 0 ns]; rfl
  | k + 1, .inst g :: ns => by
    show g :: insts (eraseLight (k + 1) ns) = _; rw [insts_eraseLight (k + 1) ns]; rfl

theorem insts_removed (g : Nat) : ∀ ns : List DNode, insts ns = [g] → insts (ns.filter (· != .inst g)) = [] := by
  have h0 : ∀ ns : List DNode, insts ns = [] → insts (ns.filter (· != .inst g)) = [] := by
    intro ns
    induction ns with
    | nil => intro _; rfl
    | cons n ns ih =>
      intro h
      cases n with
      | light c => simpa [insts, List.filter_cons] using ih h
      | inst g' => cases h
  intro ns
  induction ns with
  | nil => intro h; cases h
  | cons n ns ih =>
    intro h
    cases n with
    | light c => simpa [insts, List.filter_cons] using ih h
    | inst g' =>
      have h' : g' :: insts ns = [g] := h
      simp only [List.cons.injEq] at h'
      obtain ⟨rfl, h2⟩ := h'
      simpa [List.filter_cons] using h0 ns h2

/-! ## The creation -/

/-- What the microtask of connectedCallback does when the evaluation of the instance script and of
    the template succeeds, and when it throws (sec-host-connected steps 4 to 15). -/
theorem createE_cases {C : Hosted K W F V} {O : Oracle V} {x y : EHost K W F V}
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y) :
    ∃ hd, dataStep C O (withData x.p (slotsStep C x).2) = .ok hd ∧
      ((∃ evs e, evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .error (evs, e) ∧
        y = { x with p := { withData x.p (slotsStep C x).2 with h := hd }, tries := x.tries + 1,
                     errs := x.errs ++ [e], hist := x.hist ++ evs }) ∨
       (∃ ms mo p, evalBody C O [] (hostedOpts x (slotsStep C x).1 hd.data) x.tries = .ok (ms, mo) ∧
        createP C.P (liftO O) (withData x.p (slotsStep C x).2) = .ok p ∧
        y = insertAt (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target x.p.h.nextGen
          { x with p, live := some { target := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target,
                                     res := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).res, ms, mo, pend := [] } })) := by
  have hcond : (x.p.h.connected && x.p.h.inst.isNone) = true := by simp [hc, hi]
  unfold createE at h
  simp only [hcond, ↓reduceIte] at h
  obtain ⟨hd, h1, h⟩ := except_bind_ok h
  refine ⟨hd, h1, ?_⟩
  split at h
  · rename_i evs e he
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inl ⟨evs, e, he, h.symm⟩
  · rename_i ms mo he
    obtain ⟨p, h2, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inr ⟨ms, mo, p, he, h2, h.symm⟩

/-- A creation that does not apply (sec-host-connected step 4: not connected, or an instance
    exists). -/
theorem createE_noop {C : Hosted K W F V} {O : Oracle V} {x y : EHost K W F V}
    (hc : (x.p.h.connected && x.p.h.inst.isNone) = false) (h : createE C O x = .ok y) : y = x := by
  unfold createE at h
  simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem dataStep_frame {C : Hosted K W F V} {O : Oracle V} {y : PHost (HV V)} {h : Host (HV V)}
    (e : dataStep C O y = .ok h) : h.inst = y.h.inst ∧ h.connected = y.h.connected ∧
      h.nextGen = y.h.nextGen ∧ h.queue = y.h.queue := by
  unfold dataStep at e
  obtain ⟨ds, _, e⟩ := except_bind_ok e
  simp only [pure, Except.pure, Except.ok.injEq] at e
  subst e
  obtain ⟨_, a, b, c, d⟩ := adopt_frame (liftO O) C.P.defs { y.h with data := ds }
  exact ⟨a, b, d, c⟩

/-- The machine state of a successful evaluation: a mount without current component contexts and
    without `context` option (sec-host-connected step 12), and the transitions of a mount with the
    intro option false. -/
theorem evalBody_ok {C : Hosted K W F V} {O : Oracle V} {caller : List (Option (CMap K W))}
    {o : MountOpts K W V} {tries : Nat} {ms : MS K W} {mo : SvelteRender.MotionU.UState F}
    (h : evalBody C O caller o tries = .ok (ms, mo)) :
    ms = mountM C.keys0 caller o.context C.life ∧ mo = SvelteRender.MotionU.mount C.motion C.env0 o.intro ∧
      (∃ r, initRecord C.P (liftO O) (boundAt C.P o.data) o.data = .ok r) ∧ C.fails tries o.data = none := by
  unfold evalBody at h
  dsimp only at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · cases h
    · rename_i hf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm, ⟨r, hr⟩, hf⟩

theorem inv_create {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}
    {x y : EHost K W F V} (hx : Inv C el outer x) (h : createE C O x = .ok y) : Inv C el outer y := by
  cases hc : x.p.h.connected && x.p.h.inst.isNone with
  | false => rw [createE_noop hc h]; exact hx
  | true =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
    have hi : x.p.h.inst = none := by simpa using h2
    have hl : x.live = none := by
      have := hx.live_inst; rw [hi] at this; simpa using this
    obtain ⟨_, hk, hr⟩ := hx.hnone hl
    obtain ⟨hd, hds, hcase⟩ := createE_cases h1 hi h
    obtain ⟨f1, _, _, _⟩ := dataStep_frame hds
    rcases hcase with ⟨evs, e, _, rfl⟩ | ⟨ms, mo, p, he, hp, rfl⟩
    · exact ⟨hx.hel, hx.houter, fun l hl' => (by rw [show x.live = some l from hl'] at hl; cases hl),
        fun _ => ⟨f1.trans hi, hk, hr⟩⟩
    · obtain ⟨_, r, _, _, _, _, _, c5, _⟩ :=
        Pkg19CustomElements04.create_any C.P (liftO O) (withData x.p (slotsStep C x).2) p hi h1 hp
      obtain ⟨e1, _, _, _⟩ := evalBody_ok he
      have hsh := hx.hasRoot
      have hm : ∃ last, Stage C.keys0 C.life last ms := by rw [e1]; exact ⟨_, .fresh⟩
      cases hs : C.shadow with
      | true =>
        rw [hs] at hsh hr
        have hr' : x.root = some [] := hr
        simp only [hostedOpts, hsh, ↓reduceIte, insertAt]
        refine ⟨hx.hel, hx.houter, fun l hl' => ?_, fun hl' => by cases hl'⟩
        cases hl'
        refine ⟨_, (slotsStep C x).1, c5, by rw [hs]; rfl, by rw [hx.hel], by rw [hs]; exact hk, ?_, hm⟩
        rw [hs]; show x.root.map _ = _; rw [hr']; rfl
      | false =>
        rw [hs] at hsh hr
        simp only [hostedOpts, hsh, Bool.false_eq_true, ↓reduceIte, insertAt]
        refine ⟨hx.hel, hx.houter, fun l hl' => ?_, fun hl' => by cases hl'⟩
        cases hl'
        refine ⟨_, (slotsStep C x).1, c5, by rw [hs]; rfl, by rw [hx.hel], ?_, by rw [hs]; exact hr, hm⟩
        rw [hs]; show insts (x.kids ++ [_]) = _; rw [insts_append, hk]; rfl

theorem inv_destroy {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (hx : Inv C el outer x) : Inv C el outer (destroyE x) := by
  unfold destroyE
  split
  · rename_i l i hc hl hi
    obtain ⟨j, sl, a, b, c, d, r, m⟩ := hx.hsome l hl
    rw [hi] at a; cases a
    have hd : (destroy x.p.h).inst = none := by unfold destroy; simp [hc, hi]
    cases hs : C.shadow with
    | true =>
      rw [hs] at b d r
      rw [b]
      refine ⟨hx.hel, hx.houter, fun _ h => (by cases h), fun _ => ⟨hd, d, ?_⟩⟩
      show x.root.map _ = _
      rw [r, hs]; simp
    | false =>
      rw [hs] at b d r
      rw [b]
      exact ⟨hx.hel, hx.houter, fun _ h => (by cases h), fun _ => ⟨hd, insts_removed _ _ d, by rw [hs]; exact r⟩⟩
  · exact hx

theorem inv_step {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}
    {x y : EHost K W F V} (hx : Inv C el outer x) (op : EOp V) (h : stepE C O x op = .ok y) :
    Inv C el outer y := by
  cases op with
  | attr n s =>
    obtain ⟨p, hp, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.props (frame_attr _ _ _ _ _ _ hp)
  | setProp n v =>
    obtain ⟨p, hp, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact inv_andFlush _ (hx.props (frame_setProp _ _ _ _ _ _ hp))
  | assign n v =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.props (frame_assign _ _ _ _ _)
  | read n =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.props (frame_read _ _ _ _)
  | connect =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hi : (connectP x.p).h.inst = x.p.h.inst := by
      unfold connectP connect; dsimp only; split <;> rfl
    exact ⟨hx.hel, hx.houter, fun l hl => by show ∃ i sl, (connectP x.p).h.inst = _ ∧ _; rw [hi]; exact hx.hsome l hl,
      fun hl => ⟨hi.trans (hx.hnone hl).1, (hx.hnone hl).2⟩⟩
  | disconnect =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hx.hel, hx.houter, hx.hsome, hx.hnone⟩
  | flushSync =>
    obtain ⟨p, hp, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact inv_flushLive (hx.props (frame_flushSync _ _ _ _ hp))
  | micro =>
    simp only [stepE] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact hx
    · rename_i t ts hq
      have hx' : Inv C el outer { x with p := { x.p with h := { x.p.h with queue := ts } } } :=
        hx.props ⟨rfl, rfl, rfl⟩
      cases t with
      | create => exact inv_create hx' h
      | destroy =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; exact inv_destroy hx'
      | flush =>
        obtain ⟨p, hp, h⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; exact inv_flushLive (hx'.props (frame_flush _ _ _ _ hp))
  | append c =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.kids (by rw [insts_append]; simp [insts])
  | removeChild k =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.kids (insts_eraseLight _ _)
  | key i v =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact inv_touch hx _ (fun _ => ⟨rfl, rfl⟩) (fun l m => m.elim fun _ m => ⟨_, .set i v m⟩)
  | write w v =>
    simp only [stepE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact inv_touch hx _ (fun _ => ⟨rfl, rfl⟩) (fun l m => m)

theorem inv_run {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))} :
    ∀ (ops : List (EOp V)) {x y : EHost K W F V}, Inv C el outer x → runE C O x ops = .ok y → Inv C el outer y
  | [], x, y, hx, h => by
    simp only [runE, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx
  | op :: ops, x, y, hx, h => by
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    exact inv_run ops (inv_step hx op h1) h2

/-- `Inv` holds of every state that a program reaches (sec-custom-element-lifecycle). -/
theorem inv_reached {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}
    {x : EHost K W F V} (h : Reached C O el outer x) : Inv C el outer x := by
  obtain ⟨ops, h⟩ := h
  exact inv_run ops (.new C el outer) h

theorem runE_append {C : Hosted K W F V} {O : Oracle V} : ∀ (a b : List (EOp V)) (x : EHost K W F V),
    runE C O x (a ++ b) = (runE C O x a).bind fun y => runE C O y b
  | [], b, x => rfl
  | op :: a, b, x => by
    show (stepE C O x op).bind (fun y => runE C O y (a ++ b)) =
      ((stepE C O x op).bind fun y => runE C O y a).bind fun y => runE C O y b
    cases stepE C O x op with
    | error e => rfl
    | ok y => exact runE_append a b y

/-- One more operation. -/
theorem Reached.step {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}
    {x y : EHost K W F V} (h : Reached C O el outer x) (op : EOp V) (e : stepE C O x op = .ok y) :
    Reached C O el outer y := by
  obtain ⟨ops, h⟩ := h
  refine ⟨ops ++ [op], ?_⟩
  rw [runE_append, h]
  show (stepE C O x op).bind _ = _
  rw [e]; rfl

end SvelteElements.Pkg19CustomElements06
