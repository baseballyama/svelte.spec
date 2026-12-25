/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: the theorems on whole programs.

  `run_ok`: in every state that a program reaches, the invariant holds, every recorded method call
  is the call of the model on a state with the invariant, and every dependency of a run comes
  from a call that this run made. From this and Pkg20StdlibReactivity04Methods.lean:

  - lib.reactivity.builtins.untracked: `untracked_same`, `untracked_no_dependency`;
  - lib.reactivity.owned.derived: `new_owned`, `owned_derived`, `owned_derived_computed`;
  - lib.reactivity.owned.effect: `owned_effect`, `owned_effect_not_scheduled`, `owned_effect_any_path`,
    `searchParams_owned`;
  - lib.reactivity.unsafe-mutation: `unsafe_mutation`, `legacy_block`, `mutation_allowed`;
  - lib.reactivity.map.getorinsertcomputed: `computed_present`, `computed_not_allowed`, `computed_blocked`,
    `computed_absent`;
  - lib.reactivity.params.write-no-read: `parWrite_no_read`, `write_no_dependency`.
-/
import SvelteStdlib.Pkg20StdlibReactivity04Methods

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04

open FullURL (Comp Setter POp PList affected searchStr)

variable {U α β : Type} {E : Env U} {o : Nat}

/-! ### The invariant of a program -/

/-- The run `n` made this call, and it can read sources of the instance `x`. -/
def Ev.reads (n x : Nat) : Ev U → Prop
  | .call pre o a _ _ => pre.cur = some n ∧ x ∈ a.targets o
  | .computed pre o _ _ _ => pre.cur = some n ∧ x = o
  | _ => False

/-- The run of the reaction owns the sources that it creates. -/
def Ended.owns (E : Env U) (r : Ended U) : Prop := r.kind = .derived ∨ E.async = false

/-- The facts of the trace `tr` about one of its events. -/
def EvOK (E : Env U) (tr : List (Ev U)) : Ev U → Prop
  | .call pre o a res post => Inv E pre ∧ call E o a pre = (res, post)
  | .computed pre _ _ _ _ => Inv E pre
  | .ended r => (∀ x ∈ r.reads, (r.owns E → cov E x.1.role → r.fin.cre x.1.obj ≠ some r.id) ∧ ∃ e ∈ tr, e.reads r.id x.1.obj) ∧
      ∀ w ∈ r.writes, r.owns E → cov E w.role → r.fin.cre w.obj = some r.id → w ∈ r.own
  | _ => True

structure SOK (E : Env U) (s : St U) : Prop where
  inv : Inv E s.c
  evs : ∀ e ∈ s.tr, EvOK E s.tr e
  prov : ∀ f ∈ s.c.frames, ∀ x ∈ f.reads, ∃ e ∈ s.tr, e.reads f.id x.1.obj

/-- Code that keeps the invariant and the runs in progress. -/
def Good (E : Env U) (F : Act U) : Prop := ∀ s, SOK E s → SOK E (F s).2 ∧ Ext s.c (F s).2.c

theorem EvOK.mono {tr tr' : List (Ev U)} {e : Ev U} (h : EvOK E tr e) (hs : ∀ e ∈ tr, e ∈ tr') : EvOK E tr' e := by
  cases e with
  | ended r => exact ⟨fun x hx => ⟨(h.1 x hx).1, by obtain ⟨e, h1, h2⟩ := (h.1 x hx).2; exact ⟨e, hs _ h1, h2⟩⟩, h.2⟩
  | _ => exact h

/-- An event is appended, and the state changes to one whose dependencies are explained. -/
theorem SOK.push {s : St U} (h : SOK E s) {c : Core U} (hc : Inv E c) (e : Ev U) (he : EvOK E (s.tr ++ [e]) e)
    (hp : ∀ f ∈ c.frames, ∀ x ∈ f.reads, ∃ e' ∈ s.tr ++ [e], e'.reads f.id x.1.obj) : SOK E ⟨c, s.tr ++ [e]⟩ := by
  refine ⟨hc, fun e' h' => ?_, hp⟩
  rcases List.mem_append.mp h' with h' | h'
  · exact (h.evs e' h').mono fun _ h => List.mem_append_left _ h
  · simp only [List.mem_singleton] at h'; subst h'; exact he

theorem frames_pair {l l' : List Frame} (h1 : l'.map Frame.shape = l.map Frame.shape) (h2 : l'.map (·.reads) = l.map (·.reads)) :
    ∀ f' ∈ l', ∃ f ∈ l, f.id = f'.id ∧ f.reads = f'.reads := by
  induction l generalizing l' with
  | nil => simp at h1; subst h1; simp
  | cons f l ih =>
    cases l' with
    | nil => simp
    | cons f' l' =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      intro g hg
      rcases List.mem_cons.mp hg with hg | hg
      · subst hg
        have := h1.1; simp only [Frame.shape, Prod.mk.injEq] at this
        exact ⟨f, by simp, this.1.symm, h2.1.symm⟩
      · obtain ⟨k, k1, k2⟩ := ih h1.2 h2.2 g hg
        exact ⟨k, List.mem_cons_of_mem _ k1, k2⟩

/-- Where the dependencies after a step come from. -/
theorem rd_source {S : List Nat} {m : M U α} (h : Rd S m) {c : Core U} (he : Ext c (m c).2) :
    ∀ f' ∈ (m c).2.frames, ∀ x ∈ f'.reads,
      (∃ f ∈ c.frames, f.id = f'.id ∧ x ∈ f.reads) ∨ (c.cur = some f'.id ∧ x.1.obj ∈ S) := by
  obtain ⟨_, l, h1, h2⟩ := h c
  have hs := he.shape
  simp only [Core.rds] at h2
  generalize (m c).2.frames = F' at hs h2
  unfold Core.cur
  cases hf : c.frames with
  | nil => rw [hf] at hs; simp at hs; subst hs; simp
  | cons f fs =>
    rw [hf] at hs h2
    cases F' with
    | nil => simp
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq, addTop] at hs h2
      have hid : g.id = f.id := by have := hs.1; simp only [Frame.shape, Prod.mk.injEq] at this; exact this.1
      intro f' hf' x hx
      rcases List.mem_cons.mp hf' with h | h
      · subst h
        rw [h2.1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl ⟨f, by simp, hid.symm, hx⟩
        · exact .inr ⟨by simp [hid], (h1 x hx).1⟩
      · obtain ⟨k, k1, k2, k3⟩ := frames_pair hs.2 h2.2 f' h
        exact .inl ⟨k, List.mem_cons_of_mem _ k1, k2, k3 ▸ hx⟩

theorem Ext.cur {c c' : Core U} (h : Ext c c') : c'.cur = c.cur := by
  have := congrArg List.head? (ids_of_shape h.shape)
  simpa [Core.cur, List.head?_map] using this

/-- A step whose dependencies the event `e` explains. -/
theorem SOK.step {S : List Nat} {m : M U α} {s : St U} (h : SOK E s) (hi : Inv E (m s.c).2) (he : Ext s.c (m s.c).2) (hr : Rd S m)
    (e : Ev U) (hev : EvOK E (s.tr ++ [e]) e) (hS : ∀ n, s.c.cur = some n → ∀ x ∈ S, e.reads n x) :
    SOK E ⟨(m s.c).2, s.tr ++ [e]⟩ :=
  h.push hi e hev fun f' hf' x hx => by
    rcases rd_source hr he f' hf' x hx with ⟨f, h1, h2, h3⟩ | ⟨h1, h2⟩
    · obtain ⟨e', k1, k2⟩ := h.prov f h1 x h3
      exact ⟨e', List.mem_append_left _ k1, h2 ▸ k2⟩
    · exact ⟨e, by simp, hS _ h1 _ h2⟩

/-- A step that records no dependency. -/
theorem SOK.quiet {m : M U α} {s : St U} (h : SOK E s) (hi : Inv E (m s.c).2) (he : Ext s.c (m s.c).2) (hr : Rd [] m) :
    SOK E ⟨(m s.c).2, s.tr⟩ :=
  ⟨hi, h.evs, fun f' hf' x hx => by
    rcases rd_source hr he f' hf' x hx with ⟨f, h1, h2, h3⟩ | ⟨h1, h2⟩
    · obtain ⟨e', k1, k2⟩ := h.prov f h1 x h3
      exact ⟨e', k1, h2 ▸ k2⟩
    · simp at h2⟩

/-! ### getOrInsertComputed keeps the invariant -/

theorem computedStart_state (o : Nat) (k : Val) (c : Core U) : (computedStart o k c).2 = c := by
  unfold computedStart
  rcases bind_cases (slots o) (fun
    | .map m => if k ∈ akeys m.data then Pure.pure false else Pkg20StdlibReactivity04.check ⟨o, .ver⟩ >>= fun _ => Pure.pure true
    | _ => fail .typeError) c with ⟨e, h1, h2⟩ | ⟨b, h1, h2⟩
  · refine (congrArg Prod.snd h2).trans (slots_state o c)
  · refine (congrArg Prod.snd h2).trans ?_
    rw [slots_state]
    cases b with
    | map m =>
      simp only
      split
      · rfl
      · by_cases hb : c.blocked ⟨o, .ver⟩ = true
        · rw [check_error hb]
        · rw [bind_ok (m := Pkg20StdlibReactivity04.check ⟨o, .ver⟩) (c' := c) (a := ()) (by simp [check, hb])]; rfl
    | _ => rfl

theorem computed_good (o : Nat) (k : Val) {F : Val → Act U} (hF : ∀ v, Good E (F v)) (s : St U) (h : SOK E s) :
    SOK E ⟨(computed E o k F s).2.c, (computed E o k F s).2.tr ++ [.computed s.c o k (computed E o k F s).1 (computed E o k F s).2.c]⟩ ∧
      Ext s.c (computed E o k F s).2.c := by
  have hst := computedStart_state o k s.c
  obtain ⟨_, _, _, q⟩ := Tri.computedStart (E := E) (o := o) k s.c h.inv trivial
  -- the last steps, from a state `s'` that is reached from `s`
  have fin : ∀ (v : Option Val) (s' : St U), SOK E s' → Ext s.c s'.c → CP o s'.c → ∀ res,
      SOK E ⟨(computedEnd E o k v s'.c).2, s'.tr ++ [.computed s.c o k res (computedEnd E o k v s'.c).2]⟩ ∧ Ext s.c (computedEnd E o k v s'.c).2 := by
    intro v s' hs' he hc res
    obtain ⟨a1, a2, _, _⟩ := Tri.computedEnd (E := E) (o := o) k v s'.c hs'.inv hc
    refine ⟨hs'.step (S := [o]) a1 a2 (Rd.computedEnd (by simp) k v) _ h.inv fun n hn x hx => ?_, he.trans a2⟩
    simp only [List.mem_singleton] at hx
    exact ⟨he.cur ▸ hn, hx⟩
  have stop : ∀ (s' : St U), SOK E s' → Ext s.c s'.c → ∀ res,
      SOK E ⟨s'.c, s'.tr ++ [.computed s.c o k res s'.c]⟩ ∧ Ext s.c s'.c := fun s' hs' he res =>
    ⟨hs'.push hs'.inv _ h.inv fun f hf x hx => by obtain ⟨e, h1, h2⟩ := hs'.prov f hf x hx; exact ⟨e, List.mem_append_left _ h1, h2⟩, he⟩
  unfold computed
  rcases hc : computedStart o k s.c with ⟨r, c⟩
  rw [hc] at hst q
  simp only at hst; subst hst
  cases r with
  | error e => exact stop s h (Ext.refl _) _
  | ok b =>
    have hcp := q b rfl
    cases b with
    | false => exact fin none s h (Ext.refl _) hcp _
    | true =>
      have h0 : SOK E ⟨s.c, s.tr ++ [.called o k]⟩ := h.push h.inv _ trivial fun f hf x hx => by
        obtain ⟨e, h1, h2⟩ := h.prov f hf x hx; exact ⟨e, List.mem_append_left _ h1, h2⟩
      obtain ⟨a, b⟩ := hF k _ h0
      simp only
      rcases hf : F k ⟨s.c, s.tr ++ [.called o k]⟩ with ⟨r, s'⟩
      rw [hf] at a b
      cases r with
      | error e => simp only [hf]; exact stop s' a b _
      | ok v => simp only [hf]; exact fin (some v) s' a b (cp_stable _ _ b hcp) _

/-! ### Runs -/

theorem enter_sok {s : St U} (h : SOK E s) (κ : Kind) (runes : Bool) : SOK E ⟨s.c.enter κ runes, s.tr ++ [.began s.c.nextRun κ]⟩ := by
  refine h.push (c := s.c.enter κ runes) ⟨⟨?_, fun f hf => ?_, fun i hi n hn => ?_, fun g hg w hw => ?_⟩, h.inv.links⟩ (.began s.c.nextRun κ) trivial fun f hf x hx => ?_
  rotate_left 3
  · rcases List.mem_cons.mp hg with hg | hg
    · subst hg; simp at hw
    · obtain ⟨a, b⟩ := h.inv.writes g hg w hw
      refine ⟨a, fun f hf ho hc hr => ?_⟩
      rcases List.mem_cons.mp hf with hf | hf
      · subst hf
        obtain ⟨i, k1, k2⟩ := creL_lt hr
        exact absurd (h.inv.cre i (List.mem_of_getElem? k1) _ k2) (Nat.lt_irrefl _)
      · exact b f hf ho hc hr
  rotate_left 1
  · simp only [Core.enter, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun f hf he => absurd (h.inv.frames f hf).lt (by omega), h.inv.nodup⟩
  · rcases List.mem_cons.mp hf with hf | hf
    · subst hf
      refine ⟨Nat.lt_succ_self _, by simp, fun _ o i hi hc => ?_, by simp⟩
      exact absurd (h.inv.cre i (List.mem_of_getElem? hi) _ hc) (Nat.lt_irrefl _)
    · obtain ⟨a, b, d, e⟩ := h.inv.frames f hf
      exact ⟨Nat.lt_succ_of_lt a, b, d, e⟩
  · have := h.inv.cre i hi n hn; show n < s.c.nextRun + 1; omega
  · rcases List.mem_cons.mp hf with hf | hf
    · subst hf; simp at hx
    · obtain ⟨e, h1, h2⟩ := h.prov f hf x hx; exact ⟨e, List.mem_append_left _ h1, h2⟩

theorem leave_inv {c : Core U} (hi : Inv E c) {g : Frame} {gs : List Frame} (hf : c.frames = g :: gs) (u ok : Bool) :
    Inv E (c.leave u ok) ∧ (c.leave u ok).insts = c.insts ∧ (c.leave u ok).nextRun = c.nextRun ∧ (c.leave u ok).untracking = u ∧
    (c.leave u ok).frames.map Frame.shape = gs.map Frame.shape ∧ (c.leave u ok).frames.map (·.reads) = gs.map (·.reads) ∧
    ∀ f' ∈ (c.leave u ok).frames, ∃ f ∈ gs, f.id = f'.id ∧ f.kind = f'.kind ∧ ∀ s ∈ f.own, s ∈ f'.own := by
  have h1 : InvB E { c with frames := gs, untracking := u } := by
    have := hi.nodup; rw [hf] at this; simp only [List.map_cons, List.nodup_cons] at this
    exact ⟨this.2, fun f h => hi.frames f (by rw [hf]; exact List.mem_cons_of_mem _ h), hi.cre, fun f h w hw => by
      obtain ⟨a, b⟩ := hi.writes f (by rw [hf]; exact List.mem_cons_of_mem _ h) w hw
      exact ⟨a, fun f' h' => b f' (by rw [hf]; exact List.mem_cons_of_mem _ h')⟩⟩
  have he : c.leave u ok = ({ c with frames := gs, untracking := u } : Core U).top fun f => { f with writes := f.writes ++ (if ok then g.writes else []) } := by
    simp only [Core.leave, hf, List.tail_cons]
  rw [he]
  obtain ⟨a, e, l⟩ := inv_step (c' := ({ c with frames := gs, untracking := u } : Core U).top fun f => { f with writes := f.writes ++ (if ok then g.writes else []) })
    h1 (top_shape _ _ fun _ => rfl) rfl rfl (fun f' hf' => by
      rcases top_mem hf' with ⟨f, fs, k1, k2⟩ | h
      · subst k2
        exact ⟨f, by simp at k1; simp [k1], rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨f', h, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩) rfl (inst_same rfl) (fun g' hg' w hw => by
      rcases top_mem hg' with ⟨f, fs, k1, k2⟩ | h
      · subst k2
        rcases List.mem_append.mp hw with hw | hw
        · exact .inl ⟨f, by simp at k1; simp [k1], hw⟩
        · cases ok
          · simp at hw
          · obtain ⟨a, b⟩ := hi.writes g (by simp [hf]) w hw
            exact .inr ⟨a, fun f' h' => b f' (by rw [hf]; exact List.mem_cons_of_mem _ h')⟩
      · exact .inl ⟨g', h, hw⟩)
  exact ⟨⟨a, l hi.links⟩, rfl, rfl, rfl, top_shape _ _ fun _ => rfl, top_rds _ _ fun _ => rfl, e.own⟩

/-- The record of a run and the state after it. -/
theorem run_spec {κ : Kind} {runes : Bool} {F : Act U} (hF : Good E F) {s : St U} (h : SOK E s) :
    ∃ g gs s', F ⟨s.c.enter κ runes, s.tr ++ [.began s.c.nextRun κ]⟩ = ((runReaction κ runes F s).1, s') ∧ s'.c.frames = g :: gs ∧
      g.shape = (s.c.nextRun, κ, runes) ∧
      (runReaction κ runes F s).2 = ⟨s'.c.leave s.c.untracking (runReaction κ runes F s).1.isOk, s'.tr ++
        [.ended ⟨g.id, g.kind, g.runes, g.own, g.reads, g.writes, s'.c.leave s.c.untracking (runReaction κ runes F s).1.isOk⟩]⟩ ∧
      SOK E (runReaction κ runes F s).2 ∧ Ext s.c (runReaction κ runes F s).2.c := by
  obtain ⟨a, b⟩ := hF _ (enter_sok h κ runes)
  rcases hr : F ⟨s.c.enter κ runes, s.tr ++ [.began s.c.nextRun κ]⟩ with ⟨r, s'⟩
  rw [hr] at a b
  have hs := b.shape
  cases hf : s'.c.frames with
  | nil => simp [hf, Core.enter] at hs
  | cons g gs =>
    simp only [hf, Core.enter, List.map_cons, List.cons.injEq] at hs
    have hg : g.shape = (s.c.nextRun, κ, runes) := hs.1
    have hrun : runReaction κ runes F s = (r, ⟨s'.c.leave s.c.untracking r.isOk, s'.tr ++
        [.ended ⟨g.id, g.kind, g.runes, g.own, g.reads, g.writes, s'.c.leave s.c.untracking r.isOk⟩]⟩) := by
      simp only [runReaction, hr, hf]
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := leave_inv a.inv hf s.c.untracking r.isOk
    rw [hrun]
    refine ⟨g, gs, s', hr, hf, hg, rfl, a.push l1 _ ⟨fun x hx => ⟨fun ho hb => ?_, ?_⟩, fun w hw ho hb hc => ?_⟩ fun f' hf' x hx => ?_, ?_⟩
    · have hk := (a.inv.frames g (by simp [hf])).reads x hx
      rw [cre_eq, l2]
      have ho' : g.kind = .derived ∨ E.async = false := ho
      exact hk.2 (by rcases ho' with h | h <;> simp [Frame.owns, h]) hb
    · obtain ⟨e, h1, h2⟩ := a.prov g (by simp [hf]) x hx
      exact ⟨e, List.mem_append_left _ h1, h2⟩
    · have ho' : g.kind = .derived ∨ E.async = false := ho
      rw [cre_eq, l2] at hc
      exact (a.inv.writes g (by simp [hf]) w hw).2 g (by simp [hf]) (by rcases ho' with h | h <;> simp [Frame.owns, h]) hb hc
    · obtain ⟨k, k1, k2, k3⟩ := frames_pair l5 l6 f' hf'
      obtain ⟨e, h1, h2⟩ := a.prov k (by simp [hf, k1]) x (k3 ▸ hx)
      exact ⟨e, List.mem_append_left _ h1, k2 ▸ h2⟩
    · refine ⟨l5.trans hs.2, l4, fun o i hi => ?_, ?_, fun f' hf' => ?_⟩
      · simp only [l2]; exact b.insts o i hi
      · simp only [l3]; exact Nat.le_of_succ_le b.next
      · obtain ⟨k, k1, k2, k3, k4⟩ := l7 f' hf'
        obtain ⟨j, j1, j2, j3, j4⟩ := b.own k (by simp [hf, k1])
        refine ⟨j, ?_, j2.trans k2, j3.trans k3, fun s hs => k4 s (j4 s hs)⟩
        rcases List.mem_cons.mp j1 with h | h
        · have hn := a.inv.nodup
          rw [hf] at hn
          simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
          have hg' : g.id = s.c.nextRun := by simp only [Frame.shape, Prod.mk.injEq] at hg; exact hg.1
          exact absurd (by rw [← j2, h, hg']) (hn.1 k k1)
        · exact h

/-! ### Every program -/

theorem exec_good (b : Code U) : Good E (exec E b) := by
  induction b with
  | ret v => exact fun s h => ⟨h, Ext.refl _⟩
  | throw e => exact fun s h => ⟨h, Ext.refl _⟩
  | new i k ih =>
    intro s h
    obtain ⟨a, b, _⟩ := new_inv (E := E) h.inv i
    obtain ⟨x, y⟩ := ih (new E i s.c).1 _ (h.quiet a b (Rd.new i))
    exact ⟨x, b.trans y⟩
  | call o a k ih =>
    intro s h
    obtain ⟨p, q, _, _⟩ := call_tri (E := E) (o := o) a s.c h.inv trivial
    have h1 := h.step p q (call_rd a o) (.call s.c o a (call E o a s.c).1 (call E o a s.c).2) ⟨h.inv, rfl⟩ fun n hn x hx => ⟨hn, hx⟩
    obtain ⟨x, y⟩ := ih (call E o a s.c).1 _ h1
    exact ⟨x, q.trans y⟩
  | computed o key f k ihf ihk =>
    intro s h
    obtain ⟨p, q⟩ := computed_good (E := E) o key ihf s h
    obtain ⟨x, y⟩ := ihk (computed E o key (fun v => exec E (f v)) s).1 _ p
    exact ⟨x, q.trans y⟩
  | untrack b k ihb ihk =>
    intro s h
    obtain ⟨p, q⟩ := ihb { s with c := { s.c with untracking := true } } ⟨⟨⟨h.inv.nodup, h.inv.frames, h.inv.cre, h.inv.writes⟩, h.inv.links⟩, h.evs, h.prov⟩
    have h1 : SOK E (untrack (exec E b) s).2 := ⟨⟨⟨p.inv.nodup, p.inv.frames, p.inv.cre, p.inv.writes⟩, p.inv.links⟩, p.evs, p.prov⟩
    have h2 : Ext s.c (untrack (exec E b) s).2.c := ⟨q.shape, rfl, q.insts, q.next, q.own⟩
    obtain ⟨x, y⟩ := ihk (untrack (exec E b) s).1 _ h1
    exact ⟨x, h2.trans y⟩
  | run κ runes b k ihb ihk =>
    intro s h
    obtain ⟨_, _, _, _, _, _, _, p, q⟩ := run_spec (κ := κ) (runes := runes) ihb h
    obtain ⟨x, y⟩ := ihk (runReaction κ runes (exec E b) s).1 _ p
    exact ⟨x, q.trans y⟩

theorem refresh_inv {c : Core U} (hi : Inv E c) (o : Nat) (m : String) :
    Inv E (refresh E o m c).2 ∧ (refresh E o m c).2.frames = c.frames := by
  have aset_keys : ∀ (ms : List (String × Nat)) (n : Nat), akeys (if m ∈ akeys ms then aset ms m n else ms) = akeys ms := by
    intro ms n; split
    · rename_i h; exact akeys_aset_mem ms n h
    · rfl
  by_cases hd : ∃ t ms, (slots o c).1 = .ok (.date t ms)
  · obtain ⟨t, ms, h⟩ := hd
    have h' : slots o c = (.ok (.date t ms), c) := Prod.ext h (slots_state o c)
    have h'' : date o c = (.ok (t, ms), c) := bind_ok h'
    have he : refresh E o m c = _ := bind_ok h''
    rw [he]
    show Inv E (if alookup ms m = some (c.cells ⟨o, .time⟩).ver then (Except.ok (), c) else _).2 ∧ (if alookup ms m = some (c.cells ⟨o, .time⟩).ver then (Except.ok (), c) else _).2.frames = _
    split
    · exact ⟨hi, rfl⟩
    · refine ⟨(Tri.update (E := E) (o := o) Stable.true o _ (onDate_tag _) (fun b r hr => ?_) _ ?_ trivial).1, rfl⟩
      rotate_left
      · exact ⟨⟨hi.nodup, hi.frames, hi.cre, hi.writes⟩, hi.links⟩
      cases b <;> simp only [Body.onDate, Body.roles, akeys_map_meth, aset_keys] at hr ⊢ <;> exact hr
  · have h2 : date o c = (.error .typeError, c) := by
      have hs := slots_state o c
      rcases hr : slots o c with ⟨r, c'⟩
      rw [hr] at hs hd; simp only at hs hd; subst hs
      cases r with
      | error e =>
        have : e = .typeError := by unfold slots at hr; split at hr <;> cases hr; rfl
        subst this; exact bind_error hr
      | ok b =>
        refine (bind_ok hr).trans ?_
        cases b with
        | date t ms => exact absurd ⟨t, ms, rfl⟩ hd
        | _ => rfl
    have he : refresh E o m c = (.error .typeError, c) := bind_error h2
    rw [he]; exact ⟨hi, rfl⟩

theorem SOK.frames {s : St U} (h : SOK E s) {c : Core U} (hi : Inv E c) (hf : c.frames = s.c.frames) : SOK E { s with c := c } :=
  ⟨hi, h.evs, by simpa only [hf] using h.prov⟩

theorem fresh_inv {c : Core U} (hi : Inv E c) (s : Sig) : Inv E (c.fresh E s).2 ∧ (c.fresh E s).2.frames = c.frames := by
  unfold Core.fresh; split
  · exact refresh_inv hi _ _
  · exact ⟨hi, rfl⟩

theorem dirty_inv (l : List (Sig × Nat)) {c : Core U} (hi : Inv E c) : Inv E (dirty E c l).2 ∧ (dirty E c l).2.frames = c.frames := by
  induction l generalizing c with
  | nil => exact ⟨hi, rfl⟩
  | cons x l ih =>
    obtain ⟨a, b⟩ := fresh_inv hi x.1
    unfold dirty; simp only; split
    · exact ⟨a, b⟩
    · obtain ⟨p, q⟩ := ih a; exact ⟨p, q.trans b⟩

theorem Rx.run_sok (x : Rx U) {s : St U} (h : SOK E s) : SOK E (x.run E s).2 := by
  obtain ⟨_, _, _, _, _, _, _, p, _⟩ := run_spec (κ := x.kind) (runes := x.runes) (exec_good (E := E) (x.body x.runs)) h
  unfold Rx.run; simp only; split <;> exact p

theorem pass_sok (rs : List (Rx U)) {s : St U} (h : SOK E s) : SOK E (pass E s rs).2.1 := by
  induction rs generalizing s with
  | nil => exact h
  | cons x rs ih =>
    unfold pass; simp only
    apply ih
    have : SOK E { s with c := (if x.runs = 0 || x.again then (true, s.c) else dirty E s.c x.deps).2 } := by
      split
      · exact h
      · obtain ⟨a, b⟩ := dirty_inv (E := E) x.deps h.inv; exact h.frames a b
    generalize (if x.runs = 0 || x.again then (true, s.c) else dirty E s.c x.deps) = d at this ⊢
    split
    · exact Rx.run_sok x this
    · exact this

theorem flush_sok (n : Nat) {σ : Sys U} (h : SOK E σ.s) : SOK E (flush E n σ).2.s := by
  induction n generalizing σ with
  | zero => exact h
  | succ n ih =>
    unfold flush; simp only; split
    · exact ih (pass_sok σ.rs h)
    · exact pass_sok σ.rs h

theorem init_ok : SOK E (Sys.init : Sys U).s := by
  refine ⟨⟨⟨by simp [Sys.init], by simp [Sys.init], by simp [Sys.init], by simp [Sys.init]⟩, fun o i h => by simp [Sys.init] at h⟩, by simp [Sys.init], by simp [Sys.init]⟩

/-- Every state that a program reaches satisfies the invariant. -/
theorem run_ok (p : List (Stmt U)) : SOK E (Sys.run E Sys.init p).s := by
  have : ∀ (p : List (Stmt U)) (σ : Sys U), SOK E σ.s → SOK E (Sys.run E σ p).s := by
    intro p
    induction p with
    | nil => exact fun _ h => h
    | cons x p ih =>
      intro σ h
      refine ih _ ?_
      cases x with
      | act b => exact flush_sok _ (exec_good b _ h).1
      | effect κ runes b => exact flush_sok _ h
  exact this p _ init_ok

/-! ### lib.reactivity.builtins.untracked -/

/-- lib.reactivity.builtins.untracked: a call of a reading method (of any of the five classes, on any
    instance) gives the same result, and leaves the instances and sources in the same state, in any two
    contexts: whichever runs are in progress, and whether or not it is made in `untrack`. -/
theorem untracked_same (a : Call) (h : a.reads = true) (o : Nat) (c c' : Core U) (hv : c'.view = c.view) :
    (call E o a c').1 = (call E o a c).1 ∧ (call E o a c').2.view = (call E o a c).2.view := call_par a h o c c' hv

/-- lib.reactivity.builtins.untracked: while IsTrackingContext() is false, no call records a dependency for
    any run in progress. -/
theorem untracked_no_dependency (a : Call) (o : Nat) (c : Core U) (h : c.tracking = false) :
    (call E o a c).2.frames.map (·.reads) = c.frames.map (·.reads) := by
  obtain ⟨_, l, h1, h2⟩ := call_rd (E := E) a o c
  have : l = [] := by
    cases l with
    | nil => rfl
    | cons x l => have := (h1 x (by simp)).2; rw [h] at this; cases this
  subst this
  simpa [Core.rds] using h2

/-- lib.reactivity.builtins.untracked, for every program: a read made outside every reaction or in `untrack` records
    no dependency, and its result is the one that the same read has in any reaction `f` on the same
    instances. -/
theorem untracked (p : List (Stmt U)) {pre post : Core U} {o : Nat} {a : Call} {res : Except Err Out}
    (h : .call pre o a res post ∈ (Sys.run E Sys.init p).s.tr) (hr : a.reads = true) (ht : pre.tracking = false) :
    post.frames.map (·.reads) = pre.frames.map (·.reads) ∧
    ∀ f fs, (call E o a { pre with frames := f :: fs, untracking := false }).1 = res := by
  obtain ⟨_, h2⟩ := (run_ok (E := E) p).evs _ h
  have h3 := untracked_no_dependency (E := E) a o pre ht
  rw [h2] at h3
  refine ⟨h3, fun f fs => ?_⟩
  rw [(untracked_same (E := E) a hr o pre { pre with frames := f :: fs, untracking := false } rfl).1, h2]

/-! ### lib.reactivity.unsafe-mutation -/

/-- lib.reactivity.unsafe-mutation, for every program: a call of a mutating method, outside `untrack`, by the run
    `f` of a derived, a block effect or an async reaction in runes mode, on an instance that `f` did not
    create, throws `state_unsafe_mutation`; the state after it is the state before it. -/
theorem unsafe_mutation (p : List (Stmt U)) {pre post : Core U} {o : Nat} {a : Call} {res : Except Err Out}
    (h : .call pre o a res post ∈ (Sys.run E Sys.init p).s.tr) {f : Frame} {fs : List Frame} (hf : pre.frames = f :: fs)
    (hu : pre.untracking = false) (hr : f.runes = true) (hk : f.kind = .derived ∨ f.kind = .block ∨ f.kind = .async)
    {i : Inst U} (hi : pre.insts[o]? = some i) (hc : i.cre ≠ some f.id) (hm : mutates i.body a = true) :
    res = .error .unsafeMutation ∧ post = pre := by
  obtain ⟨h1, h2⟩ := (run_ok (E := E) p).evs _ h
  have hcre : pre.cre o ≠ some f.id := by rw [cre_eq, creL_some hi]; exact hc
  have hb : blk E pre o = true := by
    unfold blk; simp only [hf, hu, hr, hcre]
    rcases hk with hk | hk | hk <;> simp [hk, Kind.pure]
  rw [call_blocked h1 hi a hm hb] at h2
  cases h2; exact ⟨rfl, rfl⟩

/-- A call that CheckMutation allows does not throw `state_unsafe_mutation`: it has the result and the effect on
    the instances that it has outside every reaction. -/
theorem mutation_allowed {c : Core U} (hi : Inv E c) (o : Nat) (a : Call) (hb : blk E c o = false) :
    (call E o a c).1 ≠ .error .unsafeMutation ∧
    ∀ c', c'.view = c.view → c'.frames = [] → (call E o a c').1 = (call E o a c).1 ∧ (call E o a c').2.view = (call E o a c).2.view := by
  obtain ⟨h1, h2⟩ := (call_tri (E := E) (o := o) a c hi trivial).2.2.1 hb
  exact ⟨h1, fun c' e1 e2 => ⟨(h2 c' e1 e2).1, (h2 c' e1 e2).2.1⟩⟩

/-- lib.reactivity.unsafe-mutation, the last sentence, for every program: a call made by a reaction whose runes
    flag is false (a block effect of a component that is not in runes mode) does not throw
    `state_unsafe_mutation`, and does what it does outside every reaction. -/
theorem legacy_block (p : List (Stmt U)) {pre post : Core U} {o : Nat} {a : Call} {res : Except Err Out}
    (h : .call pre o a res post ∈ (Sys.run E Sys.init p).s.tr) {f : Frame} {fs : List Frame} (hf : pre.frames = f :: fs)
    (hr : f.runes = false) :
    res ≠ .error .unsafeMutation ∧ (call E o a { pre with frames := [], untracking := false }).1 = res ∧
      (call E o a { pre with frames := [], untracking := false }).2.view = post.view := by
  obtain ⟨h1, h2⟩ := (run_ok (E := E) p).evs _ h
  obtain ⟨a1, a2⟩ := mutation_allowed (E := E) h1 o a (by simp [blk, hf, hr])
  obtain ⟨b1, b2⟩ := a2 { pre with frames := [], untracking := false } rfl rfl
  rw [h2] at a1 b1 b2
  exact ⟨a1, b1, b2⟩

/-! ### lib.reactivity.owned.derived -/

/-- An instance that a run creates has the number of this run as its [[CreationRun]]; also the
    [[SearchParams]] of a `SvelteURL`. -/
theorem new_owned (i : Init U) (c : Core U) : ∃ n b, (new E i c).1 = .ok (.val (.ref n)) ∧ (new E i c).2.insts[n]? = some ⟨c.cur, b⟩ := by
  have one : ∀ b : Body U, (construct E b c).2.insts[c.insts.length]? = some ⟨c.cur, b⟩ := by
    intro b
    have := (create_loop (E := E) c.insts.length (b.initial E) (alloc b c).2).1
    have h2 : (construct E b c).2.insts = c.insts ++ [⟨c.cur, b⟩] := this
    rw [h2]; simp
  have two : ∀ (b : Body U) (d : Core U) (n : Nat) (j : Inst U), d.insts[n]? = some j → (construct E b d).2.insts[n]? = some j := by
    intro b d n j h
    have h2 : (construct E b d).2.insts = d.insts ++ [⟨d.cur, b⟩] := (create_loop (E := E) d.insts.length (b.initial E) (alloc b d).2).1
    rw [h2, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  cases i with
  | url u => rw [new_url]; exact ⟨_, _, rfl, two _ _ _ _ (one _)⟩
  | _ => exact ⟨_, _, rfl, one _⟩

/-- lib.reactivity.owned.effect, the parenthesis, for every program: the `searchParams` of a `SvelteURL` was created
    by the run that created the `SvelteURL`. -/
theorem searchParams_owned {c : Core U} (hi : Inv E c) {o q : Nat} {n : Option Nat} {u : U} (h : c.insts[o]? = some ⟨n, .url u q⟩) :
    c.cre q = n := by
  obtain ⟨j, h1, _, h3⟩ := (hi.links o _ h).1 q rfl
  rw [cre_eq, creL_some h1, h3]

/-- lib.reactivity.owned.derived, for every program: a call of any method, by the run `f` of a derived, on an
    instance that `f` created does not throw `state_unsafe_mutation`, and does what it does outside every reaction. -/
theorem owned_derived (p : List (Stmt U)) {pre post : Core U} {o : Nat} {a : Call} {res : Except Err Out}
    (h : .call pre o a res post ∈ (Sys.run E Sys.init p).s.tr) {f : Frame} {fs : List Frame} (hf : pre.frames = f :: fs)
    (hk : f.kind = .derived) (hc : pre.cre o = some f.id) :
    res ≠ .error .unsafeMutation ∧ (call E o a { pre with frames := [], untracking := false }).1 = res ∧
      (call E o a { pre with frames := [], untracking := false }).2.view = post.view := by
  obtain ⟨h1, h2⟩ := (run_ok (E := E) p).evs _ h
  obtain ⟨a1, a2⟩ := mutation_allowed (E := E) h1 o a (by simp [blk, hf, hc, Frame.owns, hk])
  obtain ⟨b1, b2⟩ := a2 { pre with frames := [], untracking := false } rfl rfl
  rw [h2] at a1 b1 b2
  exact ⟨a1, b1, b2⟩

/-! ### lib.reactivity.owned.effect -/

/-- lib.reactivity.owned.effect, for every program: a run outside experimental async mode
    depends on no source of an instance that it created, whatever it read and in whatever order, and no
    write of such a source is a reason to schedule its reaction again. The rule `fixed` is the
    correction of sec-createinstancesource; `written_nested` shows that the printed rule is not enough. -/
theorem owned_effect (hR : E.rule = .fixed) (hA : E.async = false) (p : List (Stmt U)) {r : Ended U}
    (h : .ended r ∈ (Sys.run E Sys.init p).s.tr) :
    (∀ x ∈ r.reads, r.fin.cre x.1.obj ≠ some r.id) ∧ ∀ s ∈ r.causes E, r.fin.cre s.obj ≠ some r.id := by
  have h1 := (run_ok (E := E) p).evs _ h
  have h2 : ∀ x ∈ r.reads, r.fin.cre x.1.obj ≠ some r.id := fun x hx => (h1.1 x hx).1 (.inr hA) (cov_sync hR hA _)
  refine ⟨h2, fun s hs => ?_⟩
  unfold Ended.causes at hs
  split at hs
  · simp only [List.mem_filter, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨_, x, hx, h | h⟩ := hs
    · exact h ▸ h2 x hx
    · exact h.1.2 ▸ h2 x hx
  · simp at hs

/-- lib.reactivity.owned.effect, for every program and every way in which the reaction can depend on the instance: a run
    owns every source of an instance that it created and that it, or a run nested in it, wrote; also a key source that a
    nested run created, and one that `delete` or `clear` removed. So step 1.a of ScheduleSelfInvalidation skips it: if
    the run wrote only instances that it created, it does not schedule its reaction, also when the reaction reads a
    value computed from the instance through a derived that was created elsewhere (`reach` is any relation). -/
theorem owned_effect_any_path (hR : E.rule = .fixed) (hA : E.async = false) (p : List (Stmt U)) {r : Ended U}
    (h : .ended r ∈ (Sys.run E Sys.init p).s.tr) :
    (∀ w ∈ r.writes, r.fin.cre w.obj = some r.id → w ∈ r.own) ∧
    ((∀ w ∈ r.writes, r.fin.cre w.obj = some r.id) → ∀ reach, r.selfInvalidates E reach = false) := by
  have h1 : ∀ w ∈ r.writes, r.fin.cre w.obj = some r.id → w ∈ r.own := fun w hw hc =>
    ((run_ok (E := E) p).evs _ h).2 w hw (.inr hA) (cov_sync hR hA _) hc
  refine ⟨h1, fun hw reach => ?_⟩
  unfold Ended.selfInvalidates
  rw [Bool.and_eq_false_iff]
  refine .inr (List.any_eq_false.mpr fun w hw' => ?_)
  simp [hA, h1 w hw' (hw w hw')]

theorem lastEnded_append (l : List (Ev U)) (r : Ended U) : lastEnded (l ++ [.ended r]) = some r := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [lastEnded, ih]

/-- lib.reactivity.owned.effect: a run of an effect whose writes are all on instances that it created does not
    schedule the effect, and leaves it no dependency on those instances, so no later change of them
    makes it run. -/
theorem owned_effect_not_scheduled (hR : E.rule = .fixed) (hA : E.async = false) (x : Rx U) {s : St U} (h : SOK E s) :
    ∃ r, lastEnded (x.run E s).2.tr = some r ∧ r.id = s.c.nextRun ∧
      ((∀ w ∈ r.writes, r.fin.cre w.obj = some r.id) → (x.run E s).1.again = false) ∧
      ∀ d ∈ (x.run E s).1.deps, (x.run E s).2.c.cre d.1.obj ≠ some r.id := by
  obtain ⟨g, gs, s', h1, h2, h3, h4, h5, h6⟩ := run_spec (κ := x.kind) (runes := x.runes) (exec_good (E := E) (x.body x.runs)) h
  let c := s'.c.leave s.c.untracking (runReaction x.kind x.runes (exec E (x.body x.runs)) s).1.isOk
  let r : Ended U := ⟨g.id, g.kind, g.runes, g.own, g.reads, g.writes, c⟩
  have h4 : (runReaction x.kind x.runes (exec E (x.body x.runs)) s).2 = ⟨c, s'.tr ++ [.ended r]⟩ := h4
  have hl : lastEnded (runReaction x.kind x.runes (exec E (x.body x.runs)) s).2.tr = some r := by rw [h4]; exact lastEnded_append _ _
  let ag : Bool := !(r.causes E).isEmpty
  have hx : x.run E s = (⟨x.kind, x.runes, x.body, x.runs + 1, ag, r.reads.map fun d => (d.1, if ag then d.2 else (c.cells d.1).ver)⟩,
      ⟨c, s'.tr ++ [.ended r]⟩) := by
    simp only [Rx.run, hl]; rw [h4]
  have hev : ∀ y ∈ r.reads, r.fin.cre y.1.obj ≠ some r.id := by
    have := h5.evs (.ended r) (by rw [h4]; simp)
    exact fun y hy => (this.1 y hy).1 (.inr hA) (cov_sync hR hA _)
  rw [hx]
  refine ⟨r, lastEnded_append _ _, ?_, fun hw => ?_, fun d hd => ?_⟩
  · simp only [Frame.shape, Prod.mk.injEq] at h3; exact h3.1
  · have : r.causes E = [] := by
      unfold Ended.causes; split
      · simp only [List.filter_eq_nil_iff, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
        intro w hw' y hy h
        rcases h with h | h
        · exact hev y hy (h ▸ hw w hw')
        · exact hev y hy (h.1.2 ▸ hw w hw')
      · rfl
    show ag = false
    simp [ag, this]
  · simp only [List.mem_map] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    exact hev y hy

/-! ### lib.reactivity.params.write-no-read -/

/-- lib.reactivity.params.write-no-read: `append`, `delete`, `set` and `sort` record no dependency, on
    [[VersionSource]] or any other source, for any run in progress. -/
theorem parWrite_no_read (w : POp) (o : Nat) (c : Core U) :
    (call E o (.parWrite w) c).2.frames.map (·.reads) = c.frames.map (·.reads) := by
  obtain ⟨_, l, h1, h2⟩ := call_rd (E := E) (.parWrite w) o c
  have : l = [] := by
    cases l with
    | nil => rfl
    | cons x l => have := (h1 x (by simp)).1; simp [Call.targets] at this
  subst this
  simpa [Core.rds] using h2

/-- lib.reactivity.params.write-no-read, for every program: a run whose calls on the instance `q` are all
    calls of writing methods of `SvelteURLSearchParams` (and that does not pass `q` to a set method) has no
    dependency on a source of `q`. -/
theorem write_no_dependency (p : List (Stmt U)) {r : Ended U} (h : .ended r ∈ (Sys.run E Sys.init p).s.tr) (q : Nat)
    (hw : ∀ pre o a res post, .call pre o a res post ∈ (Sys.run E Sys.init p).s.tr → pre.cur = some r.id →
      (o = q → ∃ w, a = .parWrite w) ∧ ∀ op, a ≠ .setMethod op (.obj q))
    (hc : ∀ pre k res post, .computed pre q k res post ∈ (Sys.run E Sys.init p).s.tr → pre.cur ≠ some r.id) :
    ∀ x ∈ r.reads, x.1.obj ≠ q := by
  intro x hx hq
  obtain ⟨e, h1, h2⟩ := (((run_ok (E := E) p).evs _ h).1 x hx).2
  rw [hq] at h2
  cases e with
  | call pre o a res post =>
    obtain ⟨h3, h4⟩ := h2
    obtain ⟨h5, h6⟩ := hw _ _ _ _ _ h1 h3
    by_cases ho : o = q
    · obtain ⟨w, rfl⟩ := h5 ho; simp [Call.targets] at h4
    · cases a with
      | setMethod op a =>
        cases a with
        | native l => simp [Call.targets, Arg.objs] at h4; exact ho h4.symm
        | obj i =>
          simp only [Call.targets, Arg.objs, List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with h4 | h4
          · exact ho h4.symm
          · exact h6 op (by rw [h4])
      | _ => first
        | (simp only [Call.targets, List.mem_singleton] at h4; exact ho h4.symm)
        | simp [Call.targets] at h4
  | computed pre o k res post => obtain ⟨h3, h4⟩ := h2; subst h4; exact hc _ _ _ _ h1 h3
  | _ => exact h2

/-! ### lib.reactivity.map.getorinsertcomputed -/

/-- The step returns, and takes a map `o` with the data `d` to a map with the data `d'`. -/
def Vd (o : Nat) (d d' : List (Val × Val)) (m : M U α) (Q : α → Prop) : Prop :=
  ∀ c : Core U, (∃ i m, c.insts[o]? = some i ∧ i.body = .map m ∧ m.data = d) →
    ∃ a, (m c).1 = .ok a ∧ Q a ∧ ∃ i m', (m c).2.insts[o]? = some i ∧ i.body = .map m' ∧ m'.data = d'

theorem Vd.bind {d d' d'' : List (Val × Val)} {m : M U α} {f : α → M U β} {Q : α → Prop} {R : β → Prop} (h1 : Vd o d d' m Q)
    (h2 : ∀ a, Q a → Vd o d' d'' (f a) R) : Vd o d d'' (m >>= f) R := by
  intro c hc
  obtain ⟨a, a1, a2, a3⟩ := h1 c hc
  rcases bind_cases m f c with ⟨e, k1, k2⟩ | ⟨b, k1, k2⟩
  · rw [a1] at k1; cases k1
  · rw [a1] at k1; cases k1
    rw [k2]; exact h2 a a2 _ a3

theorem Vd.pure {d : List (Val × Val)} {Q : α → Prop} {a : α} (h : Q a) : Vd (U := U) o d d (Pure.pure a) Q := fun c hc => ⟨a, rfl, h, hc⟩

theorem Vd.same {d : List (Val × Val)} {m : M U α} (h : ∀ c, (∃ a, (m c).1 = .ok a) ∧ (m c).2.insts = c.insts) : Vd o d d m fun _ => True :=
  fun c hc => by obtain ⟨⟨a, h1⟩, h2⟩ := h c; exact ⟨a, h1, trivial, by rw [h2]; exact hc⟩

theorem Vd.get {d : List (Val × Val)} (s : Sig) : Vd (U := U) o d d (get s) fun _ => True :=
  Vd.same fun c => ⟨⟨_, rfl⟩, by unfold Pkg20StdlibReactivity04.get; simp only; split <;> rfl⟩
theorem Vd.iset {d : List (Val × Val)} (s : Sig) (v : Val) : Vd (U := U) o d d (iset s v) fun _ => True :=
  Vd.same fun c => ⟨⟨_, rfl⟩, (iset_fields s v c).1⟩
theorem Vd.increment {d : List (Val × Val)} (s : Sig) : Vd (U := U) o d d (increment s) fun _ => True :=
  Vd.same fun c => ⟨⟨_, rfl⟩, (iset_fields s _ c).1⟩
theorem Vd.when {d : List (Val × Val)} {b : Bool} {m : M U Unit} (h : Vd o d d m fun _ => True) : Vd o d d (when b m) fun _ => True := by
  unfold Pkg20StdlibReactivity04.when; split
  · exact h
  · exact Vd.pure trivial

theorem map_slots {c : Core U} {i : Inst U} {m : Coll} (h1 : c.insts[o]? = some i) (h2 : i.body = .map m) : slots o c = (.ok (.map m), c) := by
  rw [slots_ok h1, h2]
theorem map_coll {c : Core U} {i : Inst U} {m : Coll} (h1 : c.insts[o]? = some i) (h2 : i.body = .map m) : coll o c = (.ok m, c) :=
  bind_ok (map_slots h1 h2)

theorem Vd.coll {d : List (Val × Val)} : Vd (U := U) o d d (coll o) fun m => m.data = d := by
  rintro c ⟨i, m, h1, h2, h3⟩
  rw [map_coll h1 h2]; exact ⟨m, rfl, h3, i, m, h1, h2, h3⟩

theorem Vd.newKey {d : List (Val × Val)} (k v : Val) : Vd o d d (newKey E o k v) fun _ => True := by
  rintro c ⟨i, m, h1, h2, h3⟩
  rw [newKey_eq]
  refine ⟨_, rfl, trivial, { i with body := i.body.onColl fun m => { m with ks := m.ks ++ [(k, c.gen)] } }, { m with ks := m.ks ++ [(k, c.gen)] }, ?_, by rw [h2]; rfl, h3⟩
  simp [update_get, (createInstance_fields (E := E) _ _ _).1, h1]

theorem Vd.data {d : List (Val × Val)} (g : List (Val × Val) → List (Val × Val)) :
    Vd (U := U) o d (g d) (update o (Body.onColl fun m => { m with data := g m.data })) fun _ => True := by
  rintro c ⟨i, m, h1, h2, h3⟩
  refine ⟨(), rfl, trivial, { i with body := i.body.onColl fun m => { m with data := g m.data } }, { m with data := g m.data }, ?_, by rw [h2]; rfl, by rw [h3]⟩
  simp [update_get, h1]

theorem Vd.mapGet {d : List (Val × Val)} (k : Val) : Vd o d d (mapRead E o (.get k)) fun x => x = .val ((alookup d k).getD .undef) := by
  have hk : Vd o d d (readKey E o k (.num 0)) fun _ => True := by
    refine Vd.bind (d' := d) (Q := fun _ => True) (Vd.coll.bind fun m _ => ?_) fun r _ => ?_
    · split
      · exact Vd.pure trivial
      · split
        · exact (Vd.newKey k _).bind fun _ _ => Vd.pure trivial
        · exact Vd.pure trivial
    · split <;> exact (Vd.get _).bind fun _ _ => Vd.pure trivial
  exact hk.bind fun _ _ => Vd.coll.bind fun m hm => Vd.pure (by rw [hm])

/-- `set` in a state where it is allowed. -/
theorem mapSet_data {c : Core U} (hi : Inv E c) (hb : blk E c o = false) (k v : Val) {i : Inst U} {m : Coll}
    (h1 : c.insts[o]? = some i) (h2 : i.body = .map m) :
    ∃ a, (mapSet E o k v c).1 = .ok a ∧ ∃ i' m', (mapSet E o k v c).2.insts[o]? = some i' ∧ i'.body = .map m' ∧ m'.data = aset m.data k v := by
  have hlive : Live c ⟨o, .ver⟩ := ⟨i, h1, by rw [h2]; simp [Body.roles]⟩
  have hk : Pkg20StdlibReactivity04.check ⟨o, .ver⟩ c = (.ok (), c) := by simp [Pkg20StdlibReactivity04.check, blocked_eq hi.toInvB hlive rfl, hb]
  have he : mapSet E o k v c = _ := (bind_ok (map_coll h1 h2)).trans (bind_ok hk)
  rw [he]
  have hv : Vd (U := U) o m.data (aset m.data k v) (update o (Body.onColl fun m => { m with data := aset m.data k v }) >>= fun _ =>
      (match alookup m.ks k with
        | none => newKey E o k (.num 0) >>= fun _ => Pkg20StdlibReactivity04.iset ⟨o, .size⟩ (.num (aset m.data k v).length) >>= fun _ => Pkg20StdlibReactivity04.increment ⟨o, .ver⟩
        | some n => Pkg20StdlibReactivity04.when (!Val.seq ((alookup m.data k).getD .undef) v)
            (Pkg20StdlibReactivity04.increment ⟨o, .key k n⟩ >>= fun _ => Pkg20StdlibReactivity04.when E.bump (Pkg20StdlibReactivity04.increment ⟨o, .ver⟩))) >>= fun _ =>
      Pure.pure (Out.val (.ref o))) (fun _ => True) := by
    refine (Vd.data (aset · k v)).bind fun _ _ => Vd.bind (d' := aset m.data k v) (Q := fun _ => True) ?_ fun _ _ => Vd.pure trivial
    split
    · exact (Vd.newKey k _).bind fun _ _ => (Vd.iset _ _).bind fun _ _ => Vd.increment _
    · exact Vd.when ((Vd.increment _).bind fun _ _ => Vd.when (Vd.increment _))
  obtain ⟨a, a1, _, a3⟩ := hv c ⟨i, m, h1, h2, rfl⟩
  exact ⟨a, a1, a3⟩

/-- lib.reactivity.map.getorinsertcomputed: when `k` is a key, the callback is not called: whatever it is, the call
    returns the value of `k`, and nothing is added to the trace; the data of the map are unchanged. This
    holds in every context, also where the map may not be written. -/
theorem computed_present (s : St U) (F : Val → Act U) (k : Val) {i : Inst U} {m : Coll} (h1 : s.c.insts[o]? = some i)
    (h2 : i.body = .map m) (hk : k ∈ akeys m.data) :
    (computed E o k F s).1 = .ok (.val ((alookup m.data k).getD .undef)) ∧ (computed E o k F s).2.tr = s.tr ∧
      ∃ i' m', (computed E o k F s).2.c.insts[o]? = some i' ∧ i'.body = .map m' ∧ m'.data = m.data := by
  have hs : computedStart o k s.c = (.ok false, s.c) := by
    refine (bind_ok (map_slots h1 h2)).trans ?_
    simp only [hk, ↓reduceIte]; rfl
  have he : computed E o k F s = ((computedEnd E o k none s.c).1, { s with c := (computedEnd E o k none s.c).2 }) := by
    simp only [computed, hs]
  rw [he]
  have hv : Vd o m.data m.data (computedEnd E o k none) fun x => x = .val ((alookup m.data k).getD .undef) :=
    Vd.bind (d' := m.data) (Q := fun _ => True) (Vd.pure trivial) fun _ _ => Vd.mapGet k
  obtain ⟨a, a1, a2, a3⟩ := hv s.c ⟨i, m, h1, h2, rfl⟩
  exact ⟨by rw [a1, a2], rfl, a3⟩

/-- lib.reactivity.map.getorinsertcomputed, the last sentence: when `k` is not a key and CheckMutation does not
    allow the current reaction to write the map, the call throws `state_unsafe_mutation`; the callback is not
    called, whatever it is, and nothing changes. -/
theorem computed_blocked {s : St U} (h : SOK E s) (F : Val → Act U) (k : Val) {i : Inst U} {m : Coll} (h1 : s.c.insts[o]? = some i)
    (h2 : i.body = .map m) (hk : k ∉ akeys m.data) {f : Frame} {fs : List Frame} (hf : s.c.frames = f :: fs)
    (hu : s.c.untracking = false) (hr : f.runes = true) (hp : f.kind.pure = true) (hc : i.cre ≠ some f.id) :
    computed E o k F s = (.error .unsafeMutation, s) := by
  have hcre : s.c.cre o ≠ some f.id := by rw [cre_eq, creL_some h1]; exact hc
  have hb : blk E s.c o = true := by simp [blk, hf, hu, hr, hp, hcre]
  have hlive : Live s.c ⟨o, .ver⟩ := ⟨i, h1, by rw [h2]; simp [Body.roles]⟩
  have hs : computedStart o k s.c = (.error .unsafeMutation, s.c) := by
    refine (bind_ok (map_slots h1 h2)).trans ?_
    simp only [hk, ↓reduceIte]
    exact check_error (by rw [blocked_eq h.inv.toInvB hlive rfl]; exact hb)
  simp only [computed, hs]

/-- lib.reactivity.map.getorinsertcomputed, the last sentence, with its own condition: whenever `k` is not a key and
    CheckMutation of [[VersionSource]] throws, also in an eager effect inside `untrack`, and in a block effect
    that created the map in experimental async mode, the call throws `state_unsafe_mutation`, the callback is not called,
    and nothing changes. `computed_absent` is about all other calls (`blocked_eq`). -/
theorem computed_not_allowed (s : St U) (F : Val → Act U) (k : Val) {i : Inst U} {m : Coll} (h1 : s.c.insts[o]? = some i)
    (h2 : i.body = .map m) (hk : k ∉ akeys m.data) (hc : (Pkg20StdlibReactivity04.check ⟨o, .ver⟩ s.c).1 = .error .unsafeMutation) :
    computed E o k F s = (.error .unsafeMutation, s) := by
  have hb : s.c.blocked ⟨o, .ver⟩ = true := by
    unfold Pkg20StdlibReactivity04.check at hc; split at hc
    · assumption
    · cases hc
  have hs : computedStart o k s.c = (.error .unsafeMutation, s.c) := by
    refine (bind_ok (map_slots h1 h2)).trans ?_
    simp only [hk, ↓reduceIte]
    exact check_error hb
  simp only [computed, hs]

/-- lib.reactivity.map.getorinsertcomputed: when `k` is not a key and the write is allowed, the callback is called
    once, with `k`, in the state before the call; an exception of the callback is that of the call, and
    nothing is inserted; otherwise its result `v` is returned and is the value of `k` in the map, whose other
    entries are those that the callback left. -/
theorem computed_absent {s : St U} (h : SOK E s) (F : Val → Act U) (hF : ∀ v, Good E (F v)) (k : Val) {i : Inst U} {m : Coll}
    (h1 : s.c.insts[o]? = some i) (h2 : i.body = .map m) (hk : k ∉ akeys m.data) (hb : blk E s.c o = false) :
    (∀ e s', F k ⟨s.c, s.tr ++ [.called o k]⟩ = (.error e, s') → computed E o k F s = (.error e, s')) ∧
    (∀ v s', F k ⟨s.c, s.tr ++ [.called o k]⟩ = (.ok v, s') →
      (computed E o k F s).1 = .ok (.val v) ∧ (computed E o k F s).2.tr = s'.tr ∧
      ∃ i1 m1 i2 m2, s'.c.insts[o]? = some i1 ∧ i1.body = .map m1 ∧ (computed E o k F s).2.c.insts[o]? = some i2 ∧
        i2.body = .map m2 ∧ m2.data = aset m1.data k v) := by
  have hlive : Live s.c ⟨o, .ver⟩ := ⟨i, h1, by rw [h2]; simp [Body.roles]⟩
  have hs : computedStart o k s.c = (.ok true, s.c) := by
    refine (bind_ok (map_slots h1 h2)).trans ?_
    simp only [hk, ↓reduceIte]
    exact bind_ok (a := ()) (by simp [Pkg20StdlibReactivity04.check, blocked_eq h.inv.toInvB hlive rfl, hb])
  have h0 : SOK E ⟨s.c, s.tr ++ [.called o k]⟩ := h.push h.inv _ trivial fun f hf x hx => by
    obtain ⟨e, h1, h2⟩ := h.prov f hf x hx; exact ⟨e, List.mem_append_left _ h1, h2⟩
  obtain ⟨a, b⟩ := hF k _ h0
  refine ⟨fun e s' he => by simp only [computed, hs, he], fun v s' he => ?_⟩
  rw [he] at a b
  have hc : computed E o k F s = ((computedEnd E o k (some v) s'.c).1, { s' with c := (computedEnd E o k (some v) s'.c).2 }) := by
    simp only [computed, hs, he]
  obtain ⟨i1, k1, _, k3⟩ := b.insts o i h1
  obtain ⟨m1, k2⟩ : ∃ m1, i1.body = .map m1 := by
    rw [h2] at k3; cases hb1 : i1.body <;> rw [hb1] at k3 <;> simp [Body.tag] at k3; exact ⟨_, rfl⟩
  obtain ⟨x, x1, x2⟩ := mapSet_data (E := E) a.inv (blk_false_ext b hb) k v k1 k2
  have hset : mapSet E o k v s'.c = (.ok x, (mapSet E o k v s'.c).2) := Prod.ext x1 rfl
  have hend : computedEnd E o k (some v) s'.c = mapRead E o (.get k) (mapSet E o k v s'.c).2 :=
    bind_ok (bind_ok hset)
  obtain ⟨i2', m2', y1, y2, y3⟩ := x2
  obtain ⟨z, z1, z2, i2, m2, z3, z4, z5⟩ := Vd.mapGet (E := E) (o := o) (d := aset m1.data k v) k (mapSet E o k v s'.c).2 ⟨i2', m2', y1, y2, y3⟩
  rw [hc, hend]
  refine ⟨?_, rfl, i1, m1, i2, m2, k1, k2, z3, z4, z5⟩
  rw [z1, z2, alookup_aset_self]; rfl

/-- The code of a program is code to which `computed_absent` applies: the callback of
    `getOrInsertComputed` in `exec`. -/
theorem computed_exec (key : Val) (f : Val → Code U) (k : Except Err Out → Code U) (s : St U) :
    exec E (.computed o key f k) s = exec E (k (computed E o key (fun v => exec E (f v)) s).1)
      ⟨(computed E o key (fun v => exec E (f v)) s).2.c, (computed E o key (fun v => exec E (f v)) s).2.tr ++
        [.computed s.c o key (computed E o key (fun v => exec E (f v)) s).1 (computed E o key (fun v => exec E (f v)) s).2.c]⟩ := rfl

/-- lib.reactivity.owned.derived for `getOrInsertComputed`: in a derived that created the map, the call throws
    `state_unsafe_mutation` only if the callback does. -/
theorem owned_derived_computed {s : St U} (h : SOK E s) (F : Val → Act U) (hF : ∀ v, Good E (F v)) (k : Val) {i : Inst U} {m : Coll}
    (h1 : s.c.insts[o]? = some i) (h2 : i.body = .map m) {f : Frame} {fs : List Frame} (hf : s.c.frames = f :: fs)
    (hd : f.kind = .derived) (hc : i.cre = some f.id) (hx : (F k ⟨s.c, s.tr ++ [.called o k]⟩).1 ≠ .error .unsafeMutation) :
    (computed E o k F s).1 ≠ .error .unsafeMutation := by
  by_cases hk : k ∈ akeys m.data
  · rw [(computed_present (E := E) s F k h1 h2 hk).1]; simp
  · have hcre : s.c.cre o = some f.id := by rw [cre_eq, creL_some h1]; exact hc
    obtain ⟨a, b⟩ := computed_absent h F hF k h1 h2 hk (by simp [blk, hf, hcre, Frame.owns, hd])
    rcases hr : F k ⟨s.c, s.tr ++ [.called o k]⟩ with ⟨r, s'⟩
    rw [hr] at hx
    cases r with
    | error e => rw [a e s' hr]; simpa using hx
    | ok v => rw [(b v s' hr).1]; simp

end Pkg20StdlibReactivity04
end SvelteStdlib
