/-
  Annex D.1, package 04-state-10: state fields on the machine.

  * `FReach C g`: the states that a module with the classes `C` reaches: its code at the top level, its event handlers and its
    effects are programs over `C`. `freach_good`: in each of them the sources of two fields, or of one field of
    two instances, are different, and no own property hides the accessor of a state field.
  * `Reaches`: the point of a program that its evaluation arrives at, through the calls of methods and of functions, and
    through `new`: the arguments of `super(...)`, the field initializers and the statements of the constructors (`InitAt`).
  * `field_read_depends` (req state.field.reactive): a reaction that arrives at a read of a state field, public or private, depends
    on the source of that instance.
  * `field_write_reruns` (req state.field.reactive, req state.field.private-receiver): a program that arrives at an assignment that changes the field, by any of the assignment
    operators, schedules the effects that depend on it, and after the flush they are up to date.
  * `fields_settled` (req state.field.reactive): the same for the assignments of effects, in every state that programs reach.
  * `derived_reads_fields` (req state.field.reactive): a derived that reads state fields has the value for their current values.
  * `assigns_elsewhere` (req state.field.per-instance): no assignment operator changes another field or another instance.
  * `field_write_quiet` (req state.field.per-instance): the assignment schedules no effect that depends only on other fields or other instances.

  Clause references: sec-state-fields-runtime-client, sec-get, sec-set, sec-markreactions, sec-updatereaction, sec-flushbatch.
-/
import SvelteReactivity.Pkg04State10Fields
import SvelteReactivity.Rows46FinQuiet
import SvelteReactivity.StateIntRunes

namespace SvelteReactivity.Pkg04State10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Rows46 SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (bind_ok Mono Gets mono_gets mono_changes getVar_run setVarX_changes isTracked)

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {E : Env P} {C : Prog P} {eq : Nat → SV P → SV P → Bool}

/-! ### The invariant holds in every state that programs reach -/

/-- The memory cell holds a good memory (`Good`). -/
def Cell (C : Prog P) (σ : Nat → SV P) : Prop := ∃ h, σ cell = .mem h ∧ Good C h σ

theorem Good.startRun {h : H P} {σ : Nat → SV P} (hg : Good C h σ) (k : RK) : Good C (startRun k h) σ :=
  ⟨hg.fresh.startRun k, hg.inv.congr rfl (Nat.le_refl _)⟩

theorem Good.endRun {h : H P} {σ : Nat → SV P} (hg : Good C h σ) : Good C (endRun h) σ :=
  ⟨hg.fresh.endRun, hg.inv.congr rfl (Nat.le_refl _)⟩

/-- The effects are reactions whose bodies are programs over the classes `C` (`body_safe`), without teardown, and the
  [[Equals]] of the memory cell is identity on memories (`svEq_mem`). -/
structure Module (C : Prog P) (g : Graph (SV P)) : Prop where
  eff : ∀ e, ∃ k b, g.eff e = react k b ∧ Safe C b
  teardown : ∀ e deps, g.teardown e deps = none
  cell : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v

theorem cell_finish (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (σ : Nat → SV P) (h' : H P) (hg : Good C h' σ) :
    Cell C (if g.srcEquals cell (.mem (endRun h')) (σ cell) = true then σ else fset σ cell (.mem (endRun h'))) := by
  have hi : Inv C (StateExt.endRun h') := hg.endRun.inv
  have hfe := hg.endRun.fresh
  split
  · rename_i he
    exact ⟨StateExt.endRun h', hc _ _ he, hfe, hi⟩
  · refine ⟨StateExt.endRun h', by simp, ⟨fun s hs => ?_, hfe.inits, hfe.owned, hfe.pos⟩, hi⟩
    have : s ≠ cell := by have := hfe.pos; unfold cell; omega
    rw [fset_ne _ _ this]; exact hfe.unset s hs

theorem cell_runEff (g : Graph (SV P)) (hg : Module C g) (e : Nat) (st : St (SV P)) (h : Cell C st.src.val) :
    Cell C (runEff g e st).src.val := by
  obtain ⟨k, body, hge, hb⟩ := hg.eff e
  obtain ⟨h0, hm, hf⟩ := h
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun k h0)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hf' := hb (startRun k h0) g.srcEquals (runStart e st).src.val (hf.startRun k).fresh (hf.startRun k).inv
  have hs : st'.src.val = ((body (startRun k h0)).exec g.srcEquals (runStart e st).src.val).2.2 := h3
  generalize (body (startRun k h0)).exec g.srcEquals (runStart e st).src.val = r at hs hf' ⊢
  obtain ⟨res, acts, σ1⟩ := r
  cases res with
  | ok a h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq, hs]
    exact cell_finish g hg.cell σ1 h' ⟨hf'.1, hf'.2.1⟩
  | err x h' =>
    simp only [finish, execEff]
    rw [setBy_src, set_src_val_eq, hs]
    exact cell_finish g hg.cell σ1 h' ⟨hf'.1, hf'.2.1⟩

theorem cell_top (g : Graph (SV P)) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v)
    (body : M P Unit) (hb : Safe C body) (st : St (SV P)) (h : SrcOk (Cell C) st) : SrcOk (Cell C) (topRun g (top body) st) := by
  obtain ⟨⟨h0, hm, hf⟩, htd⟩ := h
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h0 := hm
  rw [this]
  dsimp only
  obtain ⟨st', h1, h2, h3⟩ := topRun_toEff g finish (body (endRun h0))
    { st with ds := (get g st.src (.src cell) st.ds).1 }
  rw [h1]
  have hf' := hb (endRun h0) g.srcEquals st.src.val hf.endRun.fresh hf.endRun.inv
  have hs : st'.src.val = ((body (endRun h0)).exec g.srcEquals st.src.val).2.2 := h2
  generalize (body (endRun h0)).exec g.srcEquals st.src.val = r at hs hf'
  obtain ⟨res, acts, σ1⟩ := r
  cases res with
  | ok a h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e => ?_⟩
    · rw [set_src_val_eq, hs]; exact cell_finish g hc σ1 h' ⟨hf'.1, hf'.2.1⟩
    · rw [(set_life g st' _ _).2.2.2.2.1, h3]; exact htd e
  | err x h' =>
    simp only [finish, topRun]
    refine ⟨?_, fun e => ?_⟩
    · rw [set_src_val_eq, hs]; exact cell_finish g hc σ1 h' ⟨hf'.1, hf'.2.1⟩
    · rw [(set_life g st' _ _).2.2.2.2.1, h3]; exact htd e

/-- The states that a module with the classes `C` reaches: from the start, where only the methods exist (`Prog.mem0`), by the
  code at the top level and the event handlers (`top`), flushes, and the life cycle of the effects. -/
inductive FReach (C : Prog P) (g : Graph (SV P)) : St (SV P) → Prop
  | init (vals : Nat → SV P) : vals cell = .mem C.mem0 → (∀ s, 1 ≤ s → vals s = .unset) → FReach C g (init g vals)
  | get {st : St (SV P)} (s : Sig) : FReach C g st → FReach C g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St (SV P)} (n : Nat) : FReach C g st → flush g n st = .ok st' → FReach C g st'
  | flushDepth {st st' : St (SV P)} (n : Nat) : FReach C g st → flush g n st = .depthExceeded st' → FReach C g st'
  | flushError {st st' : St (SV P)} (n : Nat) : FReach C g st → flush g n st = .error st' → FReach C g st'
  | destroy {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (destroyTop g e st)
  | createTop {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (createTop g e st)
  | pause {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (pause g e st)
  | resume {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (resume g e st)
  | suspend {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (suspend g e st)
  | resumeOwned {st : St (SV P)} (e : Nat) : FReach C g st → FReach C g (resumeOwned g e st)
  | top {st : St (SV P)} (body : M P Unit) : Safe C body → FReach C g st → FReach C g (topRun g (top body) st)

theorem freach_sreach {g : Graph (SV P)} {st : St (SV P)} (h : FReach C g st) : SReach g st := by
  induction h with
  | init vals hv _ => exact .init vals _ hv
  | get s _ ih => exact .get s ih
  | flushOk n _ hf ih => exact .flushOk n ih hf
  | flushDepth n _ hf ih => exact .flushDepth n ih hf
  | flushError n _ hf ih => exact .flushError n ih hf
  | destroy e _ ih => exact .destroy e ih
  | createTop e _ ih => exact .createTop e ih
  | pause e _ ih => exact .pause e ih
  | resume e _ ih => exact .resume e ih
  | suspend e _ ih => exact .suspend e ih
  | resumeOwned e _ ih => exact .resumeOwned e ih
  | top body _ _ ih => exact .top body ih

/-- No instance exists at the start. -/
theorem mem0_noInst (C : Prog P) (a : Nat) : instAt C.mem0 a = none := by
  cases hx : instAt C.mem0 a with
  | none => rfl
  | some q =>
    obtain ⟨c, els⟩ := q
    have h1 := instAt_iff.mp hx
    unfold recAt Prog.mem0 at h1
    by_cases hl : a < C.meths.length
    · rw [List.getElem?_append_left (by simpa using hl)] at h1
      rw [List.getElem?_map, List.getElem?_eq_getElem hl] at h1
      simp [dec_enc] at h1
    · by_cases he : a = C.meths.length
      · subst he
        rw [List.getElem?_append_right (by simp)] at h1
        simp [dec_enc] at h1
      · rw [List.getElem?_eq_none (by simp; omega)] at h1
        cases h1

theorem mem0_inv (C : Prog P) : Inv C C.mem0 := by
  have hs : ∀ a d, slotOf C.mem0 a d = none := fun a d => by unfold slotOf; rw [mem0_noInst]
  refine ⟨fun a d s h => ?_, fun a d a' d' s h => ?_, fun m x hm => ?_, fun _ a c els _ _ _ h => ?_, fun a d s h => ?_⟩
  · rw [hs] at h; cases h
  · rw [hs] at h; cases h
  · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    unfold recAt Prog.mem0
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, List.getElem?_eq_getElem hl]
    simp [dec_enc]
  · rw [mem0_noInst] at h; cases h
  · rw [hs] at h; cases h

/-- **Every state that programs reach is good** (req state.field.per-instance): the memory cell holds a memory where different state
  fields, and one field of different instances, have different sources, which exist; and where no instance has an own
  property with the name of a state field of its classes. -/
theorem freach_good {g : Graph (SV P)} (hg : Module C g) {st : St (SV P)} (h : FReach C g st) : SrcOk (Cell C) st := by
  have hR : ∀ e st, SrcOk (Cell C) st → Cell C (runEff g e st).src.val := fun e st h => cell_runEff g hg e st h.1
  induction h with
  | init vals hv hu =>
    exact ⟨⟨C.mem0, hv, ⟨⟨hu, fun q hq => absurd hq List.not_mem_nil, fun s hs => absurd hs List.not_mem_nil, Nat.one_pos⟩, mem0_inv C⟩⟩, fun _ => rfl⟩
  | get s _ ih => exact ih.congr rfl rfl
  | flushOk n _ hf ih => exact ok_flushOk g hg.teardown hR n _ _ ih hf
  | flushDepth n _ hf ih => exact ok_flushDepth g hg.teardown hR n _ _ ih hf
  | flushError n _ hf ih => exact ok_flushError g hg.teardown hR n _ _ ih hf
  | destroy e _ ih => exact ok_destroyTop g hg.teardown e _ ih
  | createTop e _ ih => exact ok_createTop g e _ ih
  | pause e _ ih => exact ok_pause g e _ ih
  | resume e _ ih => exact ok_resume g e _ ih
  | suspend e _ ih => exact ok_suspend g e _ ih
  | resumeOwned e _ ih => exact ok_resumeOwned g hg.teardown hR e _ ih
  | top body hb _ ih => exact cell_top g hg.cell body hb _ ih

theorem freach_mem {g : Graph (SV P)} (hg : Module C g) {st : St (SV P)} (hr : FReach C g st) {h : H P}
    (hm : st.src.val cell = .mem h) : Good C h st.src.val := by
  obtain ⟨⟨h0, hm0, hf⟩, _⟩ := freach_good hg hr
  rw [hm] at hm0; cases hm0; exact hf

/-! ### Where the creation of an instance arrives -/

/-- The expression of an element of the creation of an instance. -/
def Elem.ex : Elem P → Ex P
  | .state _ e | .own _ e | .stmt e => e

/-- What `super(...)` of the class `c` performs on the instance `i`. -/
def superPart (E : Env P) (C : Prog P) (n c i : Nat) (v : XJ P) : M P Unit :=
  match (C.cls c).base with
  | some b => M.bind (evalF E C (run E C n) ⟨.undef, v⟩ (C.cls c).superArg) (fun v => M.bind (run E C n (.init b i v)) (fun _ => M.pure ()))
  | none => M.pure ()

theorem run_init (n c i : Nat) (v : XJ P) : run E C (n + 1) (.init c i v) = M.bind (superPart E C n c i v) (fun _ =>
    M.bind (execElems E C (evalF E C (run E C n) ⟨.ext i, .undef⟩) i (C.cls c).elems) (fun _ =>
    M.bind (execElems E C (evalF E C (run E C n) ⟨.ext i, v⟩) i (C.cls c).ctor) (fun _ => M.pure .undef))) := rfl

/-- The part of `new` that the class `c` performs on the instance `i`, with the argument `v`, arrives at the evaluation of `w` in
  the frame `fr'`: the argument of `super(...)`, an initializer of a field, or an expression of the constructor, of `c` or of a
  class above it. What comes before it completes. -/
inductive InitAt (E : Env P) (C : Prog P) (eq : Nat → SV P → SV P → Bool) (i : Nat) : Nat → Frame P → Ex P → H P → (Nat → SV P) →
    Nat → Nat → XJ P → H P → (Nat → SV P) → Prop
  | superArg {n c b : Nat} {v : XJ P} {h : H P} {σ : Nat → SV P} : (C.cls c).base = some b →
      InitAt E C eq i n ⟨.undef, v⟩ (C.cls c).superArg h σ (n + 1) c v h σ
  | super {n' n c b : Nat} {fr' : Frame P} {w : Ex P} {v u : XJ P} {h' h h1 : H P} {σ' σ σ1 : Nat → SV P} {A : List (Prg.Act (SV P))} :
      (C.cls c).base = some b → Runs E C eq n ⟨.undef, v⟩ (C.cls c).superArg h σ u h1 A σ1 →
      InitAt E C eq i n' fr' w h' σ' n b u h1 σ1 → InitAt E C eq i n' fr' w h' σ' (n + 1) c v h σ
  | field {n c : Nat} {v : XJ P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {A B : List (Prg.Act (SV P))} {l1 l2 : List (Elem P)} {x : Elem P} :
      (superPart E C n c i v h).exec eq σ = (.ok () h1, A, σ1) → (C.cls c).elems = l1 ++ x :: l2 →
      (execElems E C (evalF E C (run E C n) ⟨.ext i, .undef⟩) i l1 h1).exec eq σ1 = (.ok () h2, B, σ2) →
      InitAt E C eq i n ⟨.ext i, .undef⟩ x.ex h2 σ2 (n + 1) c v h σ
  | ctor {n c : Nat} {v : XJ P} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P} {A B D : List (Prg.Act (SV P))} {l1 l2 : List (Elem P)} {x : Elem P} :
      (superPart E C n c i v h).exec eq σ = (.ok () h1, A, σ1) →
      (execElems E C (evalF E C (run E C n) ⟨.ext i, .undef⟩) i (C.cls c).elems h1).exec eq σ1 = (.ok () h2, B, σ2) →
      (C.cls c).ctor = l1 ++ x :: l2 →
      (execElems E C (evalF E C (run E C n) ⟨.ext i, v⟩) i l1 h2).exec eq σ2 = (.ok () h3, D, σ3) →
      InitAt E C eq i n ⟨.ext i, v⟩ x.ex h3 σ3 (n + 1) c v h σ

section initAt

/-- The first part of a sequence that completes. -/
theorem bind_ok_inv {α β : Type} {p : M P α} {f : α → M P β} {h h' : H P} {σ σ' : Nat → SV P} {b : β} {A : List (Prg.Act (SV P))}
    (hr : (M.bind p f h).exec eq σ = (.ok b h', A, σ')) :
    ∃ a h1 A1 σ1 A2, (p h).exec eq σ = (.ok a h1, A1, σ1) ∧ (f a h1).exec eq σ1 = (.ok b h', A2, σ') := by
  unfold M.bind at hr
  rw [Prg.exec_bind] at hr
  generalize (p h).exec eq σ = q at hr
  obtain ⟨r, A1, σ1⟩ := q
  cases r with
  | err y h2 => simp [Prg.exec] at hr
  | ok a h2 => exact ⟨a, h2, A1, σ1, _, rfl, Prod.ext (congrArg (·.1) hr) (Prod.ext rfl (congrArg (·.2.2) hr))⟩

variable {K : ∀ {α : Type}, Prg (SV P) α → (Nat → SV P) → Prop}

theorem elem_mono (L : Mono eq K) {ev : Ex P → M P (XJ P)} {i : Nat} (x : Elem P) {h : H P} {σ : Nat → SV P} (hk : K (ev x.ex h) σ) :
    K (execElem E C ev i x h) σ := by
  cases x <;> exact L.bindFirst hk

theorem elems_mono (L : Mono eq K) {ev : Ex P → M P (XJ P)} {i : Nat} {x : Elem P} {l2 : List (Elem P)} {h2 : H P} {σ2 : Nat → SV P}
    (hk : K (ev x.ex h2) σ2) : ∀ (l1 : List (Elem P)) (h : H P) (σ : Nat → SV P) {B : List (Prg.Act (SV P))},
      (execElems E C ev i l1 h).exec eq σ = (.ok () h2, B, σ2) → K (execElems E C ev i (l1 ++ x :: l2) h) σ
  | [], h, σ, B, hr => by
    simp only [execElems, M.pure, Prg.exec, Prod.mk.injEq, Res.ok.injEq, true_and] at hr
    obtain ⟨rfl, _, rfl⟩ := hr
    exact L.bindFirst (elem_mono L x hk)
  | y :: l1, h, σ, B, hr => by
    obtain ⟨_, h1, A1, σ1, A2, r1, r2⟩ := bind_ok_inv (show (M.bind (execElem E C ev i y) (fun _ => execElems E C ev i l1) h).exec eq σ = _ from hr)
    exact L.bindAfter r1 (elems_mono L hk l1 h1 σ1 r2)

/-- What the evaluation does where the creation arrives, the creation does. -/
theorem InitAt.mono (L : Mono eq K) {i n n' c : Nat} {fr' : Frame P} {w : Ex P} {v : XJ P} {h h' : H P} {σ σ' : Nat → SV P}
    (hr : InitAt E C eq i n' fr' w h' σ' n c v h σ) (hw : K (eval E C n' fr' w h') σ') : K (run E C n (.init c i v) h) σ := by
  induction hr with
  | superArg hb => rw [run_init]; unfold superPart; rw [hb]; exact L.bindFirst (L.bindFirst hw)
  | super hb ha _ ih => rw [run_init]; unfold superPart; rw [hb]; exact L.bindFirst (L.bindAfter ha (L.bindFirst (ih hw)))
  | field hs he hx => rw [run_init, he]; exact L.bindAfter hs (L.bindFirst (elems_mono L hw _ _ _ hx))
  | ctor hs hf he hx => rw [run_init, he]; exact L.bindAfter hs (L.bindAfter hf (L.bindFirst (elems_mono L hw _ _ _ hx)))

theorem SafeAt.good {α : Type} {p : M P α} {h h' : H P} {σ σ' : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))} (hs : SafeAt C p h)
    (hr : (p h).exec eq σ = (.ok a h', A, σ')) (hg : Good C h σ) : Good C h' σ' ∧ Grow h h' := by
  have := hs eq σ hg.fresh hg.inv
  rw [hr] at this
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

theorem superPart_safe (L : EnvObj E) (hC : C.Ordered) (n c i c0 : Nat) (v : XJ P) (h : H P) (hi : ∃ els, instAt h i = some (c0, els))
    (hc0 : c ∈ C.anc c0) : SafeAt C (superPart E C n c i v) h := by
  unfold superPart
  obtain ⟨els, hi⟩ := hi
  cases hb0 : (C.cls c).base with
  | none => exact .pure _ h
  | some b0 =>
    exact .bind (evalF_safe L (run_safe L hC n) _ _ h) (fun v h1 g1 => .bind (run_safe L hC n (.init b0 i v) h1 (by
      obtain ⟨els', hi'⟩ := g1.inst i c0 els hi
      exact ⟨c0, els', hi', chain_base hC _ c0 c b0 (Nat.lt_succ_self _) hc0 hb0⟩)) (fun _ h _ => .pure _ h))

/-- The invariant holds where the creation arrives, and the instances and their fields are still there. -/
theorem InitAt.good (L : EnvObj E) (hC : C.Ordered) {i n n' c c0 : Nat} {fr' : Frame P} {w : Ex P} {v : XJ P} {h h' : H P} {σ σ' : Nat → SV P}
    (hr : InitAt E C eq i n' fr' w h' σ' n c v h σ) (hg : Good C h σ) (hi : ∃ els, instAt h i = some (c0, els)) (hc0 : c ∈ C.anc c0) :
    Good C h' σ' ∧ Grow h h' := by
  have hown : ∀ c, c ∈ C.anc c0 → ∀ l : List (Elem P), (∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor) →
      ∀ k e, .own k e ∈ l → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d) :=
    fun c hc0 l hl k e he hN => hN.own c0 c k e hc0 (hl _ he)
  have keep : ∀ {h h1 : H P}, (∃ els, instAt h i = some (c0, els)) → Grow h h1 → ∃ els, instAt h1 i = some (c0, els) :=
    fun hi g => by obtain ⟨els, hi⟩ := hi; exact g.inst i c0 els hi
  induction hr with
  | superArg _ => exact ⟨hg, .refl _⟩
  | super hb ha _ ih =>
    obtain ⟨g1, w1⟩ := ha.good L hC hg
    obtain ⟨g2, w2⟩ := ih g1 (keep hi w1) (chain_base hC _ c0 _ _ (Nat.lt_succ_self _) hc0 hb)
    exact ⟨g2, w1.trans w2⟩
  | field hs he hx =>
    obtain ⟨g1, w1⟩ := (superPart_safe L hC _ _ i c0 _ _ hi hc0).good hs hg
    obtain ⟨g2, w2⟩ := (safe_elems (E := E) (evalF_safe L (run_safe L hC _) _) i c0 _
      (hown _ hc0 _ (fun y hy => by rw [he]; simp [hy])) (keep hi w1)).good hx g1
    exact ⟨g2, w1.trans w2⟩
  | ctor hs hf he hx =>
    obtain ⟨g1, w1⟩ := (superPart_safe L hC _ _ i c0 _ _ hi hc0).good hs hg
    obtain ⟨g2, w2⟩ := (safe_elems (E := E) (evalF_safe L (run_safe L hC _) _) i c0 _
      (hown _ hc0 _ (fun y hy => List.mem_append_left _ hy)) (keep hi w1)).good hf g1
    obtain ⟨g3, w3⟩ := (safe_elems (E := E) (evalF_safe L (run_safe L hC _) _) i c0 _
      (hown _ hc0 _ (fun y hy => by rw [he]; simp [hy])) (keep (keep hi w1) w2)).good hx g2
    exact ⟨g3, (w1.trans w2).trans w3⟩

/-- The memory in which `new C(…)` starts to initialize the instance: that of the argument, with one more object. -/
def pushInst (h : H P) (c : Nat) : H P := { h with objs := h.objs ++ [(⟨.inst, c, []⟩ : Rec P).enc] }

theorem run_new (n c : Nat) (v : XJ P) (h : H P) : run E C (n + 1) (.new c v) h =
    M.bind (run E C n (.init c h.objs.length v)) (fun _ => M.pure (.ext h.objs.length)) (pushInst h c) := rfl

theorem pushInst_good {h : H P} {σ : Nat → SV P} (hg : Good C h σ) (c : Nat) :
    Good C (pushInst h c) σ ∧ Grow h (pushInst h c) ∧ instAt (pushInst h c) h.objs.length = some (c, []) := by
  have g := (SafeAt.allocRec (C := C) (r := (⟨.inst, c, []⟩ : Rec P)) (fun _ => rfl) h).good (eq := fun _ _ _ => true)
    (show (allocRec (⟨.inst, c, []⟩ : Rec P) h).exec _ σ = (.ok h.objs.length (pushInst h c), [], σ) from rfl) hg
  exact ⟨g.1, g.2, instAt_iff.mpr (by rw [recAt_push (h := h) (h' := pushInst h c) rfl, ite_eq_left rfl, dec_enc])⟩

end initAt

/-! ### Where the evaluation of a program arrives -/

/-- The operand that is always evaluated first, in the same run. -/
def Ex.first : Ex P → Option (Ex P)
  | .setG _ e | .get e _ | .set e _ _ | .logic e _ _ _ | .comp e _ _ _ | .upd e _ _ _ | .new _ e | .callM e _ _ | .callV e _ _
  | .keys e | .json e | .inn _ e | .hasOwn e _ | .bin _ e _ | .seq e _ | .ite e _ _ | .print e | .attempt e => some e
  | _ => none

/-- The operand that is evaluated when the first one completes. -/
def Ex.second : Ex P → Option (Ex P)
  | .set _ _ e | .callV _ e _ | .bin _ _ e | .seq _ e => some e
  | _ => none

/-- The evaluation of `e` in the frame `fr` arrives at the evaluation of `w` in the frame `fr'`, from the memory `h'` and the values
  `σ'`, in the same run: `w` is a part of `e`, or of the body of a method or a function that it calls, or of a class body or
  constructor that `new` evaluates (`InitAt`), at any depth. The inside of another derived is not in this relation. -/
inductive Reaches (E : Env P) (C : Prog P) (eq : Nat → SV P → SV P → Bool) (n' : Nat) (fr' : Frame P) (w : Ex P) (h' : H P)
    (σ' : Nat → SV P) : Nat → Frame P → Ex P → H P → (Nat → SV P) → Prop
  | here : Reaches E C eq n' fr' w h' σ' n' fr' w h' σ'
  | first {n : Nat} {fr : Frame P} {e a : Ex P} {h : H P} {σ : Nat → SV P} : e.first = some a →
      Reaches E C eq n' fr' w h' σ' n fr a h σ → Reaches E C eq n' fr' w h' σ' n fr e h σ
  | second {n : Nat} {fr : Frame P} {e a b : Ex P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : XJ P} {A : List (Prg.Act (SV P))} :
      e.first = some a → e.second = some b → Runs E C eq n fr a h σ v h1 A σ1 →
      Reaches E C eq n' fr' w h' σ' n fr b h1 σ1 → Reaches E C eq n' fr' w h' σ' n fr e h σ
  | logicR {n : Nat} {fr : Frame P} {o a : Ex P} {r : Acc} {op : LOp} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {ov u : XJ P}
      {A B : List (Prg.Act (SV P))} : Runs E C eq n fr o h σ ov h1 A σ1 → (getRef E C ov r h1).exec eq σ1 = (.ok u h2, B, σ2) →
      op.takes C.js.js u = true → Reaches E C eq n' fr' w h' σ' n fr a h2 σ2 →
      Reaches E C eq n' fr' w h' σ' n fr (.logic o r op a) h σ
  | compR {n : Nat} {fr : Frame P} {o a : Ex P} {r : Acc} {op : String} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {ov u : XJ P}
      {A B : List (Prg.Act (SV P))} : Runs E C eq n fr o h σ ov h1 A σ1 → (getRef E C ov r h1).exec eq σ1 = (.ok u h2, B, σ2) →
      Reaches E C eq n' fr' w h' σ' n fr a h2 σ2 → Reaches E C eq n' fr' w h' σ' n fr (.comp o r op a) h σ
  | branch {n : Nat} {fr : Frame P} {c a b : Ex P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : XJ P} {A : List (Prg.Act (SV P))} :
      Runs E C eq n fr c h σ v h1 A σ1 → Reaches E C eq n' fr' w h' σ' n fr (if C.js.js.truthyJ v then a else b) h1 σ1 →
      Reaches E C eq n' fr' w h' σ' n fr (.ite c a b) h σ
  | method {n j code : Nat} {fr : Frame P} {o x : Ex P} {k : Key} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P} {ov v : XJ P}
      {els : List (PKey × XJ P)} {A1 A2 A3 : List (Prg.Act (SV P))} : Runs E C eq (n + 1) fr o h σ ov h1 A1 σ1 →
      (getRef E C ov (.pub k) h1).exec eq σ1 = (.ok (.ext j) h2, A2, σ2) → Runs E C eq (n + 1) fr x h2 σ2 v h3 A3 σ3 →
      recAt h3 j = some ⟨.fn, code, els⟩ →
      Reaches E C eq n' fr' w h' σ' n ⟨(propOf els (.sym 0)).getD ov, v⟩ (C.fns code) h3 σ3 →
      Reaches E C eq n' fr' w h' σ' (n + 1) fr (.callM o k x) h σ
  | function {n j code : Nat} {fr : Frame P} {f t x : Ex P} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P} {u v : XJ P}
      {els : List (PKey × XJ P)} {A1 A2 A3 : List (Prg.Act (SV P))} : Runs E C eq (n + 1) fr f h σ (.ext j) h1 A1 σ1 →
      Runs E C eq (n + 1) fr t h1 σ1 u h2 A2 σ2 → Runs E C eq (n + 1) fr x h2 σ2 v h3 A3 σ3 →
      recAt h3 j = some ⟨.fn, code, els⟩ →
      Reaches E C eq n' fr' w h' σ' n ⟨(propOf els (.sym 0)).getD u, v⟩ (C.fns code) h3 σ3 →
      Reaches E C eq n' fr' w h' σ' (n + 1) fr (.callV f t x) h σ
  | create {n n0 c : Nat} {fr fr0 : Frame P} {a e0 : Ex P} {h h1 h0 : H P} {σ σ1 σ0 : Nat → SV P} {v : XJ P} {A : List (Prg.Act (SV P))} :
      Runs E C eq (n + 1) fr a h σ v h1 A σ1 → InitAt E C eq h1.objs.length n0 fr0 e0 h0 σ0 n c v (pushInst h1 c) σ1 →
      Reaches E C eq n' fr' w h' σ' n0 fr0 e0 h0 σ0 → Reaches E C eq n' fr' w h' σ' (n + 1) fr (.new c a) h σ

section reaches
variable {n n' : Nat} {fr fr' : Frame P} {e w : Ex P} {h h' : H P} {σ σ' : Nat → SV P}

/-- What the evaluation does where it arrives, the whole evaluation does. -/
theorem Reaches.mono {K : ∀ {α : Type}, Prg (SV P) α → (Nat → SV P) → Prop} (L : Mono eq K)
    (hr : Reaches E C eq n' fr' w h' σ' n fr e h σ) (hw : K (eval E C n' fr' w h') σ') : K (eval E C n fr e h) σ := by
  induction hr with
  | here => exact hw
  | @first n fr e a h σ hf _ ih =>
    cases e <;> simp only [Ex.first, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case attempt => exact L.first ih
    all_goals exact L.bindFirst ih
  | @second n fr e a b h h1 σ σ1 v A hf hs ha _ ih =>
    cases e <;> simp only [Ex.first, Ex.second, Option.some.injEq, reduceCtorEq] at hf hs <;> subst hf <;> subst hs
    case seq => exact L.bindAfter ha ih
    all_goals exact L.bindAfter ha (L.bindFirst ih)
  | logicR ho hg ht _ ih =>
    refine L.bindAfter ho (L.bindAfter hg ?_)
    simp only [ht, ite_true]
    exact L.bindFirst ih
  | compR ho hg _ ih => exact L.bindAfter ho (L.bindAfter hg (L.bindFirst ih))
  | branch hc _ ih =>
    refine L.bindAfter hc ?_
    split <;> rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] at ih <;> exact ih
  | method ho hg hx hj _ ih =>
    refine L.bindAfter ho (L.bindAfter hg (L.bindAfter hx ?_))
    simp only [callVal, hj]; exact ih
  | function hf ht hx hj _ ih =>
    refine L.bindAfter hf (L.bindAfter ht (L.bindAfter hx ?_))
    simp only [callVal, hj]; exact ih
  | @create n n0 c fr fr0 a e0 h h1 h0 σ σ1 σ0 v A ha hi _ ih =>
    refine L.bindAfter ha ?_
    rw [run_new]
    exact L.bindFirst (hi.mono L ih)

/-- The invariant holds where the evaluation arrives, and the instances and their fields are still there. -/
theorem Reaches.good (L : EnvObj E) (hC : C.Ordered) (hr : Reaches E C eq n' fr' w h' σ' n fr e h σ) (hg : Good C h σ) :
    Good C h' σ' ∧ Grow h h' := by
  have ref : ∀ {ov u : XJ P} {r : Acc} {h h1 : H P} {σ σ1 : Nat → SV P} {B : List (Prg.Act (SV P))},
      (getRef E C ov r h).exec eq σ = (.ok u h1, B, σ1) → Good C h σ → Good C h1 σ1 ∧ Grow h h1 := by
    intro ov u r h h1 σ σ1 B hx hg
    have := safe_getRef L ov r h eq σ hg.fresh hg.inv
    rw [hx] at this
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  induction hr with
  | here => exact ⟨hg, .refl _⟩
  | first _ _ ih => exact ih hg
  | second _ _ ha _ ih =>
    obtain ⟨g1, w1⟩ := ha.good L hC hg
    obtain ⟨g2, w2⟩ := ih g1
    exact ⟨g2, w1.trans w2⟩
  | logicR ho hx _ _ ih =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := ref hx g1
    obtain ⟨g3, w3⟩ := ih g2
    exact ⟨g3, (w1.trans w2).trans w3⟩
  | compR ho hx _ ih =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := ref hx g1
    obtain ⟨g3, w3⟩ := ih g2
    exact ⟨g3, (w1.trans w2).trans w3⟩
  | branch hc _ ih =>
    obtain ⟨g1, w1⟩ := hc.good L hC hg
    obtain ⟨g2, w2⟩ := ih g1
    exact ⟨g2, w1.trans w2⟩
  | method ho hf hx _ _ ih =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := ref hf g1
    obtain ⟨g3, w3⟩ := hx.good L hC g2
    obtain ⟨g4, w4⟩ := ih g3
    exact ⟨g4, ((w1.trans w2).trans w3).trans w4⟩
  | function hf ht hx _ _ ih =>
    obtain ⟨g1, w1⟩ := hf.good L hC hg
    obtain ⟨g2, w2⟩ := ht.good L hC g1
    obtain ⟨g3, w3⟩ := hx.good L hC g2
    obtain ⟨g4, w4⟩ := ih g3
    exact ⟨g4, ((w1.trans w2).trans w3).trans w4⟩
  | @create n n0 c fr fr0 a e0 h h1 h0 σ σ1 σ0 v A ha hi _ ih =>
    obtain ⟨g1, w1⟩ := ha.good L hC hg
    obtain ⟨g2, w2, hin⟩ := pushInst_good g1 c
    obtain ⟨g3, w3⟩ := hi.good L hC g2 ⟨[], hin⟩ (anc_self c)
    obtain ⟨g4, w4⟩ := ih g3
    exact ⟨g4, ((w1.trans w2).trans w3).trans w4⟩

end reaches

/-! ### Reactions -/

/-- The expressions that read `o.r` as soon as `o` is evaluated: the read, and the logical, compound and update assignments. -/
def Ex.reads : Ex P → Option (Ex P × Acc)
  | .get o r | .logic o r _ _ | .comp o r _ _ | .upd o r _ _ => some (o, r)
  | _ => none

/-- `w` performs, from `h` and `σ`, the assignment of `v` to `r` of the instance `a`, when the memory is `h2` and the values are
  `σ2`: `=`, a logical assignment that evaluates its right operand, a compound assignment, `++` or `--`. -/
inductive Assigns (E : Env P) (C : Prog P) (eq : Nat → SV P → SV P → Bool) (n : Nat) (fr : Frame P) (h : H P) (σ : Nat → SV P) (a : Nat) (r : Acc) :
    Ex P → XJ P → H P → (Nat → SV P) → Prop
  | set {o e : Ex P} {v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} {A1 A2 : List (Prg.Act (SV P))} :
      Runs E C eq n fr o h σ (.ext a) h1 A1 σ1 → Runs E C eq n fr e h1 σ1 v h2 A2 σ2 → Assigns E C eq n fr h σ a r (.set o r e) v h2 σ2
  | logic {o e : Ex P} {op : LOp} {u v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} {A1 A2 B : List (Prg.Act (SV P))} :
      Runs E C eq n fr o h σ (.ext a) h1 A1 σ1 → (getRef E C (.ext a) r h1).exec eq σ1 = (.ok u h1, B, σ1) → op.takes C.js.js u = true →
      Runs E C eq n fr e h1 σ1 v h2 A2 σ2 → Assigns E C eq n fr h σ a r (.logic o r op e) v h2 σ2
  | comp {o e : Ex P} {op : String} {u v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} {A1 A2 B : List (Prg.Act (SV P))} :
      Runs E C eq n fr o h σ (.ext a) h1 A1 σ1 → (getRef E C (.ext a) r h1).exec eq σ1 = (.ok u h1, B, σ1) →
      Runs E C eq n fr e h1 σ1 v h2 A2 σ2 → Assigns E C eq n fr h σ a r (.comp o r op e) (C.js.bin op u v) h2 σ2
  | upd {o : Ex P} {inc pre : Bool} {u : XJ P} {h1 : H P} {σ1 : Nat → SV P} {A1 B : List (Prg.Act (SV P))} :
      Runs E C eq n fr o h σ (.ext a) h1 A1 σ1 → (getRef E C (.ext a) r h1).exec eq σ1 = (.ok u h1, B, σ1) →
      Assigns E C eq n fr h σ a r (.upd o r inc pre) (C.js.step inc (C.js.numeric u)) h1 σ1

/-- A change of a source is a Set in the list of the reads and writes. -/
theorem act_of_changes (s : Nat) {α : Type} : ∀ (p : Prg (SV P) α) (σ : Nat → SV P), p.Changes eq s σ → ∃ v, Prg.Act.set s v ∈ (p.exec eq σ).2.1
  | .ret _, _, h => absurd h id
  | .get t k, σ, h => by obtain ⟨v, h1⟩ := act_of_changes s (k (σ t)) σ h; exact ⟨v, List.mem_cons_of_mem _ h1⟩
  | .peek t k, σ, h => by obtain ⟨v, h1⟩ := act_of_changes s (k (σ t)) σ h; exact ⟨v, List.mem_cons_of_mem _ h1⟩
  | .set t v k, σ, h => by
    rcases h with ⟨rfl, _⟩ | h
    · exact ⟨v, List.mem_cons_self⟩
    · obtain ⟨w, h1⟩ := act_of_changes s k _ h; exact ⟨w, List.mem_cons_of_mem _ h1⟩

section machine
variable {n n' : Nat} {fr' : Frame P} {x w : Ex P} {h h' h1 h2 : H P} {σ' σ1 σ2 : Nat → SV P} {a d s : Nat} {r : Acc}
  {g : Graph (SV P)} {st : St (SV P)}

theorem Assigns.good (L : EnvObj E) (hC : C.Ordered) {n : Nat} {fr : Frame P} {h : H P} {σ : Nat → SV P} {v : XJ P}
    (ha : Assigns E C eq n fr h σ a r w v h2 σ2) (hg : Good C h σ) : Good C h2 σ2 ∧ Grow h h2 := by
  cases ha with
  | set ho he =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := he.good L hC g1
    exact ⟨g2, w1.trans w2⟩
  | logic ho _ _ he =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := he.good L hC g1
    exact ⟨g2, w1.trans w2⟩
  | comp ho _ he =>
    obtain ⟨g1, w1⟩ := ho.good L hC hg
    obtain ⟨g2, w2⟩ := he.good L hC g1
    exact ⟨g2, w1.trans w2⟩
  | upd ho _ => exact ho.good L hC hg

/-- What the assignment itself does, the expression does. -/
theorem Assigns.mono {K : ∀ {α : Type}, Prg (SV P) α → (Nat → SV P) → Prop} (M : Mono eq K) {n : Nat} {fr : Frame P} {h : H P} {σ : Nat → SV P}
    {v : XJ P} (ha : Assigns E C eq n fr h σ a r w v h2 σ2) (hk : K (setRef E C (.ext a) r v h2) σ2) : K (eval E C n fr w h) σ := by
  cases ha with
  | set ho he => exact M.bindAfter ho (M.bindAfter he hk)
  | logic ho hu ht he =>
    refine M.bindAfter ho (M.bindAfter hu ?_)
    simp only [ht, ite_true]
    exact M.bindAfter he hk
  | comp ho hu he => exact M.bindAfter ho (M.bindAfter hu (M.bindAfter he hk))
  | upd ho hu => exact M.bindAfter ho (M.bindAfter hu (M.bindFirst hk))

/-- **Reading a state field in a reaction makes the reaction depend on it** (req state.field.reactive, req state.field.private-receiver, req state.field.subclass). An effect
  whose function is the program `x` arrives, in itself, in a method or function that it calls or in a constructor or field initializer that it runs, at an expression `w` that reads
  `o.r`; `o` evaluates to the instance `a`, whose state field `d` it is, public or private, `this` or another instance, of the class
  or of a class above it; the field existed when the run started. Then the run leaves the effect with the source of that field of that instance in its dependencies. -/
theorem field_read_depends (L : EnvObj E) (hC : C.Ordered) (hv : g.variant = .spec) (hg : Module C g) {k : RK} {e : Nat}
    (hge : g.eff e = react k (body E C n x)) (hr : FReach C g st) (hm : st.src.val cell = .mem h) (hs : slotOf h a d = some s)
    (hw : Reaches E C g.srcEquals n' fr' w h' σ' n ⟨.undef, .undef⟩ x (startRun k h) st.src.val) {o : Ex P} (hrd : w.reads = some (o, r))
    {A : List (Prg.Act (SV P))} (ho : Runs E C g.srcEquals n' fr' o h' σ' (.ext a) h1 A σ1) (hf : FieldAt C h1 a r d) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  have g0 := (freach_mem hg hr hm).startRun k
  obtain ⟨g1, w1⟩ := hw.good L hC g0
  obtain ⟨g2, w2⟩ := ho.good L hC g1
  have w3 := w1.trans w2
  have hs0 : slotOf (startRun k h) a d = some s := hs
  have hown : s ∉ h1.owned := fun hh => absurd (w3.owned s (g0.inv.lt a d s hs0) hh) (by simp [startRun])
  have hu : h1.untrack = false := w3.untrack
  have hget : Gets g.srcEquals s (getRef E C (.ext a) r h1) σ1 := by
    rw [getRef_field hf]
    unfold getField Gets
    rw [w3.slot a d s hs0]
    simp only
    rw [(getVar_run h1 σ1 s).2.2]
    simp [isTracked, hu, hown]
  rw [react_run_deps g hv e k _ hge st h hm]
  apply mem_addSigs
  apply List.mem_map_of_mem
  refine (mono_gets (eq := g.srcEquals) s).bindFirst (hw.mono (mono_gets s) ?_)
  cases w <;> simp only [Ex.reads, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hrd <;> obtain ⟨rfl, rfl⟩ := hrd
  case get => exact (mono_gets s).bindAfter ho hget
  all_goals exact (mono_gets s).bindAfter ho ((mono_gets s).bindFirst hget)

/-- **Assigning a state field re-runs the reactions that read it** (req state.field.reactive, req state.field.private-receiver, req state.field.logical-assignment). An event handler, or
  code at the top level, arrives at an assignment, by any of the operators, that gives the value `v` to `o.r`, public or
  private, `this` or another instance; `pv` is what CreateStateProxy makes of `v` for `$state`, and differs from the current value.
  Then every live effect that depends on the source of that field is scheduled, and after a flush that completes its value
  is current: it is clean, and it has run with the values that its dependencies have. -/
theorem field_write_reruns (L : EnvObj E) (hN : C.NoHide) (hgr : g.Acyclic) (hrm : g.Std) (hg : Module C g) (hEq : Strict E g.srcEquals)
    (hr : FReach C g st) (hm : st.src.val cell = .mem h) (hs : slotOf h a d = some s)
    (hw : Reaches E C g.srcEquals n' fr' w h' σ' n ⟨.undef, .undef⟩ x (endRun h) st.src.val) {v pv : XJ P} {h3 : H P}
    (ha : Assigns E C g.srcEquals n' fr' h' σ' a r w v h2 σ2) (hf : FieldAt C h2 a r d)
    (hc : conv E (C.rawOf d) v h2 = .ret (.ok pv h3)) (hne : svEq E.O (.js pv) (cur h2 σ2 s) = false)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : ∃ q ∈ st.effDeps e, q.sig = .src s) :
    e ∈ (topRun g (top (body E C n x)) st).sched ∧
    ∀ m st', flush g m (topRun g (top (body E C n x)) st) = .ok st' → st'.live e = true → e ∉ st'.held → st'.susp e = false → e ∉ st'.failed →
      st'.effStatus e = .clean ∧ st'.effRan e = true ∧ ∀ q ∈ st'.effDeps e, q.val = trueVal g st'.src q.sig := by
  have hC := hN.ordered
  have g0 := (freach_mem hg hr hm).endRun
  obtain ⟨g1, w1⟩ := hw.good L hC g0
  obtain ⟨g2, w2⟩ := ha.good L hC g1
  have w3 := w1.trans w2
  have hs0 : slotOf (endRun h) a d = some s := hs
  have hs2 := w3.slot a d s hs0
  have hmw : MayWrite s h2 := mayWrite_of h2 s (.inl w3.rx)
  have hch : (setRef E C (.ext a) r v h2).Changes g.srcEquals s σ2 := by
    rw [setRef_field hf]
    refine (mono_changes (eq := g.srcEquals) s).bindFirst ?_
    unfold setField; rw [hs2]
    exact setVarX_changes _ v (g2.inv.lt a d s hs2) hmw (hEq s) hc hne
  refine ⟨top_write_schedules hgr hrm (freach_sreach hr) hm _ s e he hl hh hd
    ((mono_changes (eq := g.srcEquals) s).bindFirst (hw.mono (mono_changes s) (ha.mono (mono_changes s) hch))), fun m st' hf hl' hh' hs' hfl => ?_⟩
  obtain ⟨c1, c2, c3, _⟩ := sx_no_lost_updates hgr hrm (.top _ (freach_sreach hr)) m hf e he hl' hh' (Or.inl hs') hfl
  exact ⟨c1, c2, fun q hq => (c3 q hq).2.1⟩

/-- **An assignment re-runs no reaction of another field or another instance** (req state.field.per-instance, req state.field.private-receiver). When the
  dependencies of an effect are sources of state fields other than the field `d` of `a`, for example the same field of other
  instances, or `count` when `#count` is assigned, the handler `(…).r = v` schedules it only if it was
  scheduled before. The operands set no dependency of the
  effect themselves. -/
theorem field_write_quiet (L : EnvObj E) (hN : C.NoHide) (hg : Module C g) (hEq : Strict E g.srcEquals)
    (hr : FReach C g st) (hm : st.src.val cell = .mem h) (hs : slotOf h a d = some s) {o y : Ex P} {v : XJ P} {A1 A2 : List (Prg.Act (SV P))}
    (ho : Runs E C g.srcEquals n ⟨.undef, .undef⟩ o (endRun h) st.src.val (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d)
    (hy : Runs E C g.srcEquals n ⟨.undef, .undef⟩ y h1 σ1 v h2 A2 σ2) {e : Nat}
    (h0 : ∀ q ∈ st.effDeps e, ∀ t v, q.sig = .src t → .set t v ∉ A1 ∧ .set t v ∉ A2)
    (hd : ∀ q ∈ st.effDeps e, ∃ b d' t, q.sig = .src t ∧ slotOf h b d' = some t ∧ (b, d') ≠ (a, d))
    (hin : e ∈ (topRun g (top (body E C n (.set o r y))) st).sched) : e ∈ st.sched := by
  have hC := hN.ordered
  have gg := freach_mem hg hr hm
  have g0 := gg.endRun
  obtain ⟨g1, w1⟩ := ho.good L hC g0
  obtain ⟨g2, w2⟩ := hy.good L hC g1
  have w3 := w1.trans w2
  have hs0 : slotOf (endRun h) a d = some s := hs
  obtain ⟨pv, h3, σ3, hx, _⟩ := assign_exec L hN hEq g1 ho hf (w1.slot a d s hs0) hy (mayWrite_of h2 s (.inl w3.rx))
  refine Rows46Fin.top_quiet st h hm _ e (fun q hq => ?_) hin
  obtain ⟨b, d', t, h4, h5, h6⟩ := hd q hq
  have hlt := gg.fresh.pos
  have hts : t ≠ s := fun hh => by
    subst hh
    obtain ⟨rfl, rfl⟩ := gg.inv.inj b d' a d t h5 hs
    exact h6 rfl
  refine ⟨t, h4, ?_, fun hch => ?_⟩
  · have := gg.inv.pos b d' t h5; unfold cell; omega
  · obtain ⟨v', h7⟩ := act_of_changes t _ _ hch
    rw [show (body E C n (.set o r y) (StateExt.endRun h)).exec g.srcEquals st.src.val = _ from bind_ok hx] at h7
    simp only [M.pure, Prg.exec, List.append_nil, List.mem_append] at h7
    rcases h7 with h7 | h7 | h7
    · exact (h0 q hq t v' h4).1 h7
    · exact (h0 q hq t v' h4).2 h7
    · unfold setActs at h7
      split at h7
      · simp at h7; exact hts h7.1
      · simp at h7

/-- **Assignments of reactions** (req state.field.reactive). Whoever assigned the fields, an event handler, another effect or the effect itself, in every state
  that programs reach: after a flush that completes, every live effect that depends on the source of a state field is clean and has run with
  the value that the field has now. -/
theorem fields_settled (hgr : g.Acyclic) (hrm : g.Std) (hr : FReach C g st) {m : Nat} {st' : St (SV P)}
    (hfl : flush g m st = .ok st') {e : Nat} (he : e < g.nEff) (hl : st'.live e = true) (hh : e ∉ st'.held) (hsu : st'.susp e = false)
    (hfa : e ∉ st'.failed) {q : Dep (SV P)} (hq : q ∈ st'.effDeps e) (hs : q.sig = .src s) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧ q.val = st'.src.val s := by
  obtain ⟨c1, c2, c3, _⟩ := sx_no_lost_updates hgr hrm (freach_sreach hr) m hfl e he hl hh (Or.inl hsu) hfa
  have := (c3 q hq).2.1
  rw [hs] at this
  exact ⟨c1, c2, this⟩

/-- The function of a derived whose expression is the program `x`. -/
def fieldDer (E : Env P) (C : Prog P) (n : Nat) (x : Ex P) : SvelteReactivity.Prog (SV P) :=
  rder (fun r => match r with | .ok v _ => .js v | .err _ _ => .missing) (eval E C n ⟨.undef, .undef⟩ x)

/-- **A derived that reads state fields** (req state.field.reactive): in every state that programs reach, so after every assignment by a handler or an
  effect, with or without a flush, the value of a derived whose expression `x` only reads is the value that `x` has now; when `x`
  arrives at a read of `o.r`, that read gives the current value of the source (`read_exec`). -/
theorem derived_reads_fields (hgr : g.Acyclic) (hrm : g.Std) (hr : FReach C g st) (hm : st.src.val cell = .mem h) {y : Nat}
    (hy : g.fn y = fieldDer E C n x) (hns : (eval E C n ⟨.undef, .undef⟩ x (startRun .derived h)).NoSet) {v : XJ P} {A : List (Prg.Act (SV P))}
    (hx : Runs E C g.srcEquals n ⟨.undef, .undef⟩ x (startRun .derived h) st.src.val v h1 A σ1) :
    (get g st.src (.der y) st.ds).2 = .js v := by
  rw [derived_reads_proxy hgr hrm (sreach_base (freach_sreach hr)) y _ _ hy h hm hns g.srcEquals]
  rw [show (eval E C n ⟨.undef, .undef⟩ x (startRun .derived h)).exec g.srcEquals st.src.val = _ from hx]

/-- The same for `o.r` itself: the derived has the current value of the source of the field of the instance `a`. -/
theorem derived_reads_field (hgr : g.Acyclic) (hrm : g.Std) (hr : FReach C g st) (hm : st.src.val cell = .mem h) {y : Nat} {o : Ex P}
    (hy : g.fn y = fieldDer E C n (.get o r)) (hns : (eval E C n ⟨.undef, .undef⟩ (.get o r) (startRun .derived h)).NoSet) {A : List (Prg.Act (SV P))}
    (ho : Runs E C g.srcEquals n ⟨.undef, .undef⟩ o (startRun .derived h) st.src.val (.ext a) h1 A σ1) (hf : FieldAt C h1 a r d)
    (hs : slotOf h1 a d = some s) : (get g st.src (.der y) st.ds).2 = .js (val h1 σ1 s) := by
  obtain ⟨A', h3, _⟩ := read_exec ho hf hs
  exact derived_reads_fields hgr hrm hr hm hy hns h3

/-- **No assignment operator changes another state field** (req state.field.per-instance, req state.field.private-receiver): `=`, a logical assignment
  that evaluates its operand, a compound assignment, `++` and `--` of the field `d` of `a` perform, after their operands, one Set of its source; every other field
  of `a`, and every field of another instance, keeps its source and its value. -/
theorem assigns_elsewhere (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) {n : Nat} {fr : Frame P} {h : H P} {σ : Nat → SV P} {v : XJ P}
    (hg : Good C h σ) (ha : Assigns E C eq n fr h σ a r w v h2 σ2) (hf : FieldAt C h2 a r d) (hs : slotOf h2 a d = some s) (hw : MayWrite s h2) :
    ∃ u h' A pv σ', Runs E C eq n fr w h σ u h' (A ++ setActs E s pv h2 σ2) σ' ∧ Stores E (C.rawOf d) s v h2 σ2 pv h' σ' ∧
      ∀ b d' s', slotOf h2 b d' = some s' → (b, d') ≠ (a, d) → s' ≠ s ∧ slotOf h' b d' = some s' ∧ val h' σ' s' = val h2 σ2 s' := by
  obtain ⟨g2, _⟩ := ha.good L hN.ordered hg
  obtain ⟨pv, h', σ', h3, h4⟩ := setRef_exec hEq hf hs g2.inv hw σ2 v
  have rest : ∀ b d' s', slotOf h2 b d' = some s' → (b, d') ≠ (a, d) → s' ≠ s ∧ slotOf h' b d' = some s' ∧ val h' σ' s' = val h2 σ2 s' := by
    intro b d' s' h5 h6
    have hne : s' ≠ s := fun hh => by
      subst hh
      obtain ⟨rfl, rfl⟩ := g2.inv.inj b d' a d s' h5 hs
      exact h6 rfl
    refine ⟨hne, by rw [slotOf_congr h4.spec.objs]; exact h5, ?_⟩
    unfold val; rw [h4.others hne (g2.inv.lt b d' s' h5)]
  cases ha with
  | @set o e _ h1 _ σ1 _ A1 A2 ho he =>
    refine ⟨if r.isPriv then pv else v, h', A1 ++ A2, pv, σ', ?_, h4, rest⟩
    refine (bind_ok ho).trans ?_
    rw [bind_ok (show (evalF E C (run E C n) fr e h1).exec eq σ1 = _ from he), h3, List.append_assoc]
  | @logic o e op u _ h1 _ σ1 _ A1 A2 B ho hu ht he =>
    refine ⟨if r.isPriv then pv else v, h', A1 ++ (B ++ A2), pv, σ', ?_, h4, rest⟩
    refine (bind_ok ho).trans ?_
    rw [bind_ok hu]
    simp only [ht, ite_true]
    rw [bind_ok (show (evalF E C (run E C n) fr e h1).exec eq σ1 = _ from he), h3]
    simp only [List.append_assoc]
  | @comp o e op u v' h1 _ σ1 _ A1 A2 B ho hu he =>
    refine ⟨if r.isPriv then pv else C.js.bin op u v', h', A1 ++ (B ++ A2), pv, σ', ?_, h4, rest⟩
    refine (bind_ok ho).trans ?_
    rw [bind_ok hu, bind_ok (show (evalF E C (run E C n) fr e h1).exec eq σ1 = _ from he), h3]
    simp only [List.append_assoc]
  | @upd o inc pre u _ _ A1 B ho hu =>
    refine ⟨if pre then (if r.isPriv then pv else C.js.step inc (C.js.numeric u)) else C.js.numeric u, h', A1 ++ B, pv, σ', ?_, h4, rest⟩
    refine (bind_ok ho).trans ?_
    rw [bind_ok hu, bind_ok h3]
    simp only [M.pure, Prg.exec, List.append_nil, List.append_assoc]

end machine

end SvelteReactivity.Pkg04State10
