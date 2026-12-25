/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: the effects of the `use:` directives, attach
  tags and `bind:this` of `svelte:window`, `svelte:document` and `svelte:body`, in every sequence of
  operations.

  * `travI_at`: a pass over the effects of all instances performs the step of each effect once, and records
    its calls under its number.
  * `step_eff`: what one operation does to one effect and to the calls that it has made (`World.trace`).
  * `Proto`: the calls of one effect: each call gets the target as its first argument, and the cleanup
    function that a call returned is called once, before the next call. `reach_eok`: the calls of every effect
    satisfy it, and nothing is left to clean up when the instance is destroyed.
-/
import SvelteRender.Pkg16SpecialElements04Listeners

namespace SvelteRender.Pkg16SpecialElements04

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

variable {U : Type}

/-! ## Passes over the effects -/

/-- The calls in a log of the effect `j` of the instance `i`. -/
def tr (L : Log U) (i j : Nat) : List (LogEv U) :=
  L.filterMap fun p => if p.1 = (i, j) then some p.2 else none

theorem trace_eq (W : World U) (i j : Nat) : W.trace i j = tr W.log i j := rfl

theorem tr_append (A B : Log U) (i j : Nat) : tr (A ++ B) i j = tr A i j ++ tr B i j := by
  simp [tr]

theorem tr_self (l : List (LogEv U)) (i j : Nat) : tr (l.map (((i, j), ·))) i j = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tr at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, ite_true, ih]

theorem tr_other (l : List (LogEv U)) {i j i' j' : Nat} (h : (i, j) ≠ (i', j')) :
    tr (l.map (((i, j), ·))) i' j' = [] := by
  unfold tr
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
  exact ite_eq_right h

section
variable (f : EffStep U)

theorem travE_none (i : Nat) : ∀ (es : List (DirEff U)) (j : Nat) (v : Nat → JS U) (i' j' : Nat),
    (i' ≠ i ∨ j' < j ∨ es[j' - j]? = none) → tr (travE f i j es v).2.2 i' j' = []
  | [], _, _, _, _, _ => rfl
  | e :: es, j, v, i', j', h => by
    simp only [travE]
    have h1 : (i, j) ≠ (i', j') := by
      intro e1; cases e1
      rcases h with h | h | h
      · exact h rfl
      · omega
      · simp at h
    rw [tr_append, tr_other _ h1, List.nil_append]
    refine travE_none i es (j + 1) _ i' j' ?_
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (by omega))
    · by_cases hj : j' < j + 1
      · exact .inr (.inl hj)
      · refine .inr (.inr ?_)
        rw [show j' - j = (j' - (j + 1)) + 1 by omega] at h
        simpa using h

variable (Q : (Nat → JS U) → Prop)

theorem travE_state (i : Nat) : ∀ (es : List (DirEff U)) (j : Nat) (v : Nat → JS U),
    (∀ e ∈ es, ∀ v, Q v → Q (f v e).2.1) → Q v → Q (travE f i j es v).2.1
  | [], _, _, _, h => h
  | e :: es, j, v, hq, h =>
    travE_state i es (j + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (hq e (by simp) v h)

theorem travE_at (i : Nat) : ∀ (es : List (DirEff U)) (j : Nat) (v : Nat → JS U),
    (∀ e ∈ es, ∀ v, Q v → Q (f v e).2.1) → Q v → ∀ n e, es[n]? = some e →
      ∃ s, Q s ∧ (travE f i j es v).1[n]? = some (f s e).1 ∧
        tr (travE f i j es v).2.2 i (j + n) = (f s e).2.2
  | [], _, _, _, _, _, _, hn => by simp at hn
  | e :: es, j, v, hq, h, n, d, hn => by
    simp only [travE]
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn; subst hn
      refine ⟨v, h, rfl, ?_⟩
      rw [tr_append, Nat.add_zero, tr_self, travE_none f i es (j + 1) _ i j (.inr (.inl (by omega))),
        List.append_nil]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hn ⊢
      obtain ⟨s, h1, h2, h3⟩ := travE_at i es (j + 1) (f v e).2.1
        (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (hq e (by simp) v h) n d hn
      refine ⟨s, h1, h2, ?_⟩
      rw [tr_append, tr_other _ (by simp), List.nil_append, ← h3]
      congr 1; omega

/-- A property that the step of one of the effects establishes and that all steps keep holds at the end. -/
theorem travE_reaches (i : Nat) : ∀ (es : List (DirEff U)) (j : Nat) (v : Nat → JS U),
    (∀ e ∈ es, ∀ v, Q v → Q (f v e).2.1) → (P : (Nat → JS U) → Prop) → P v →
      (∀ e ∈ es, ∀ v, P v → P (f v e).2.1) → (∃ e ∈ es, ∀ v, P v → Q (f v e).2.1) →
      Q (travE f i j es v).2.1
  | [], _, _, _, _, _, _, h => by obtain ⟨e, he, -⟩ := h; cases he
  | e :: es, j, v, hq, P, hp, hpp, h => by
    obtain ⟨d, hd, h⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact travE_state f Q i es (j + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (h v hp)
    · exact travE_reaches i es (j + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha)) P
        (hpp e (by simp) v hp) (fun a ha => hpp a (List.mem_cons_of_mem _ ha)) ⟨d, hd, h⟩

theorem travI_none : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U) (i' j' : Nat),
    (i' < i ∨ ∀ I, Is[i' - i]? = some I → I.effs[j']? = none) → tr (travI f i Is v).2.2 i' j' = []
  | [], _, _, _, _, _ => rfl
  | I :: Is, i, v, i', j', h => by
    simp only [travI]
    have h1 : tr (travE f i 0 I.effs v).2.2 i' j' = [] := by
      refine travE_none f i _ 0 v i' j' ?_
      by_cases e : i' = i
      · subst e
        rcases h with h | h
        · omega
        · exact .inr (.inr (h I (by simp)))
      · exact .inl e
    rw [tr_append, h1, List.nil_append]
    refine travI_none Is (i + 1) _ i' j' ?_
    by_cases e : i' < i + 1
    · exact .inl e
    · refine .inr fun J hJ => ?_
      rcases h with h | h
      · omega
      · refine h J ?_
        rw [show i' - i = (i' - (i + 1)) + 1 by omega]
        simpa using hJ

theorem travI_state : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U),
    (∀ I ∈ Is, ∀ e ∈ I.effs, ∀ v, Q v → Q (f v e).2.1) → Q v → Q (travI f i Is v).2.1
  | [], _, _, _, h => h
  | I :: Is, i, v, hq, h =>
    travI_state Is (i + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha))
      (travE_state f Q i I.effs 0 v (hq I (by simp)) h)

theorem travI_reaches : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U),
    (∀ I ∈ Is, ∀ e ∈ I.effs, ∀ v, Q v → Q (f v e).2.1) →
      (∃ I ∈ Is, ∃ e ∈ I.effs, ∀ v, Q (f v e).2.1) → Q (travI f i Is v).2.1
  | [], _, _, _, h => by obtain ⟨I, hI, -⟩ := h; cases hI
  | I :: Is, i, v, hq, h => by
    obtain ⟨J, hJ, e, he, h⟩ := h
    rcases List.mem_cons.mp hJ with rfl | hJ
    · exact travI_state f Q Is (i + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha))
        (travE_reaches f Q i _ 0 v (hq J (by simp)) (fun _ => True) trivial (fun _ _ _ _ => trivial)
          ⟨e, he, fun v _ => h v⟩)
    · exact travI_reaches Is (i + 1) _ (fun a ha => hq a (List.mem_cons_of_mem _ ha)) ⟨J, hJ, e, he, h⟩

theorem travI_length : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U), (travI f i Is v).1.length = Is.length
  | [], _, _ => rfl
  | I :: Is, i, v => by simp [travI, travI_length Is]

/-- **A pass performs the step of each effect once** and records its calls under its number, in a state of
    the variables that satisfies whatever all steps keep. -/
theorem travI_at : ∀ (Is : List (Inst U)) (i : Nat) (v : Nat → JS U),
    (∀ I ∈ Is, ∀ e ∈ I.effs, ∀ v, Q v → Q (f v e).2.1) → Q v → ∀ n I, Is[n]? = some I →
      ∃ I', (travI f i Is v).1[n]? = some I' ∧ I'.handlers = I.handlers ∧
        I'.effs.length = I.effs.length ∧ ∀ m e, I.effs[m]? = some e →
        ∃ s, Q s ∧ I'.effs[m]? = some (f s e).1 ∧ tr (travI f i Is v).2.2 (i + n) m = (f s e).2.2
  | [], _, _, _, _, _, _, hn => by simp at hn
  | J :: Is, i, v, hq, h, n, I, hn => by
    simp only [travI]
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn; subst hn
      refine ⟨_, rfl, rfl, travE_length f i _ _ _, fun m e he => ?_⟩
      obtain ⟨s, h1, h2, h3⟩ := travE_at f Q i J.effs 0 v (hq J (by simp)) h m e he
      refine ⟨s, h1, h2, ?_⟩
      rw [tr_append, Nat.add_zero, travI_none f Is (i + 1) _ i m (.inl (by omega)), List.append_nil, ← h3,
        Nat.zero_add]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hn ⊢
      obtain ⟨I', h1, h2, h2', h3⟩ := travI_at Is (i + 1) (travE f i 0 J.effs v).2.1
        (fun a ha => hq a (List.mem_cons_of_mem _ ha)) (travE_state f Q i J.effs 0 v (hq J (by simp)) h) n I hn
      refine ⟨I', h1, h2, h2', fun m e he => ?_⟩
      obtain ⟨s, h4, h5, h6⟩ := h3 m e he
      refine ⟨s, h4, h5, ?_⟩
      rw [tr_append, travE_none f i _ 0 v _ m (.inl (by omega)), List.nil_append, ← h6]
      congr 1; omega

end

/-! ## One operation and one effect -/

/-- The effect `j` of the instance `i`. -/
def World.eff (W : World U) (i j : Nat) : Option (DirEff U) := W.insts[i]?.bind (·.effs[j]?)

theorem eff_some {W : World U} {i j : Nat} {e : DirEff U} :
    W.eff i j = some e ↔ ∃ I, W.insts[i]? = some I ∧ I.effs[j]? = some e := by
  unfold World.eff; cases W.insts[i]? <;> simp

theorem eff_mem {W : World U} {i j : Nat} {e : DirEff U} (h : W.eff i j = some e) :
    ∃ I ∈ W.insts, e ∈ I.effs := by
  obtain ⟨I, h1, h2⟩ := eff_some.mp h
  exact ⟨I, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

/-- The new effect of a directive on the node `y`. -/
def DirEff.new (y : Nat) (d : Dir U) : DirEff U := ⟨y, d, false, .undef, false, none⟩

/-- The effects of the elements of an instance, where `body` is `document.body`: of each element the
    directives in source order, with its target as their node (sec-instantiatewindowelement steps 3 and 4). -/
def effsOf (body : Nat) (els : List (Host × List (SpItem U))) : List (DirEff U) :=
  els.flatMap fun p => (dirsOf p.2).map (DirEff.new (p.1.node body))

theorem addEvents_body (y : Nat) : ∀ (es : List (String × HExpr U)) (W : World U),
    (addEvents y es W).1.body = W.body
  | [], _ => rfl
  | _ :: es, _ => addEvents_body y es _

theorem addHosts_effs : ∀ (els : List (Host × List (SpItem U))) (W : World U),
    (addHosts els W).2.effs = effsOf W.body els
  | [], _ => rfl
  | (t, items) :: els, W => by
    simp only [addHosts, effsOf, List.flatMap_cons]
    rw [addHosts_effs els, addEvents_body]; rfl

theorem addEvents_rest (y : Nat) : ∀ (es : List (String × HExpr U)) (W : World U),
    (addEvents y es W).1.insts = W.insts ∧ (addEvents y es W).1.vals = W.vals ∧ (addEvents y es W).1.log = W.log
  | [], _ => ⟨rfl, rfl, rfl⟩
  | _ :: es, _ => addEvents_rest y es _

theorem addHosts_rest : ∀ (els : List (Host × List (SpItem U))) (W : World U),
    (addHosts els W).1.insts = W.insts ∧ (addHosts els W).1.vals = W.vals ∧ (addHosts els W).1.log = W.log
  | [], _ => ⟨rfl, rfl, rfl⟩
  | (t, items) :: els, W => by
    obtain ⟨a, b, c⟩ := addHosts_rest els (addEvents (t.node W.body) (eventsOf items) W).1
    obtain ⟨a', b', c'⟩ := addEvents_rest (t.node W.body) (eventsOf items) W
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

variable [DecidableEq U] (ret : U → List (JS U) → Option U)

/-- The operation changes neither the instances, the variables nor the log. -/
def Op.plain : Op U → Bool
  | .page _ | .body _ => true
  | _ => false

theorem plain_step (W : World U) {o : Op U} (h : o.plain = true) :
    (step ret W o).insts = W.insts ∧ (step ret W o).vals = W.vals ∧ (step ret W o).log = W.log := by
  cases o with
  | page o => cases o <;> exact ⟨rfl, rfl, rfl⟩
  | body x => simp only [step]; split <;> exact ⟨rfl, rfl, rfl⟩
  | _ => cases h

omit [DecidableEq U] in
theorem mount_insts (W : World U) (els : List (Host × List (SpItem U))) :
    (W.mount els).insts = W.insts ++ [(addHosts els W).2] ∧ (W.mount els).vals = W.vals ∧
      (W.mount els).log = W.log := by
  obtain ⟨a, b, c⟩ := addHosts_rest els W
  exact ⟨by simp only [World.mount, a], b, c⟩

omit [DecidableEq U] in
theorem mount_eff_new (W : World U) (els : List (Host × List (SpItem U))) (j : Nat) :
    (W.mount els).eff W.insts.length j = (effsOf W.body els)[j]? := by
  unfold World.eff
  rw [(mount_insts W els).1]
  simp [addHosts_effs]

omit [DecidableEq U] in
theorem mount_eff_old (W : World U) (els : List (Host × List (SpItem U))) {i : Nat} (hi : i < W.insts.length)
    (j : Nat) : (W.mount els).eff i j = W.eff i j := by
  unfold World.eff
  rw [(mount_insts W els).1, List.getElem?_append_left hi]

/-- An effect keeps its node and its directive in every step. -/
theorem blockStep_same (v : Nat → JS U) (e : DirEff U) :
    (blockStep v e).1.node = e.node ∧ (blockStep v e).1.dir = e.dir ∧ (blockStep v e).2.1 = v ∧
      (blockStep v e).1.ran = e.ran := by
  unfold blockStep; split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq U] in
theorem userStep_same (v : Nat → JS U) (e : DirEff U) :
    (userStep ret v e).1.node = e.node ∧ (userStep ret v e).1.dir = e.dir := by
  unfold userStep; split
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- **What a flush does to one effect**: its block effect, in the variables before the flush, and then its
    user effect, in a state `s` of the variables that satisfies whatever `bind:this` keeps. -/
theorem flush_eff (W : World U) (Q : (Nat → JS U) → Prop) (h0 : Q W.vals)
    (hq : ∀ i j e, W.eff i j = some e → ∀ x, e.dir = .bindThis x → e.ran = false →
      ∀ v, Q v → Q (assign v x (.node e.node))) {i j : Nat} {e : DirEff U} (he : W.eff i j = some e) :
    ∃ s, Q s ∧ (W.flush ret).eff i j = some (userStep ret s (blockStep W.vals e).1).1 ∧
      (W.flush ret).trace i j =
        W.trace i j ++ ((blockStep W.vals e).2.2 ++ (userStep ret s (blockStep W.vals e).1).2.2) := by
  obtain ⟨I, hI, hj⟩ := eff_some.mp he
  obtain ⟨I1, a1, -, a2', a3⟩ := travI_at blockStep (· = W.vals) W.insts 0 W.vals
    (fun _ _ e _ v hv => (blockStep_same v e).2.2.1.trans hv) rfl i I hI
  obtain ⟨s1, rfl, a4, a5⟩ := a3 j e hj
  have hvals : (travI blockStep 0 W.insts W.vals).2.1 = W.vals :=
    travI_state blockStep (· = W.vals) W.insts 0 W.vals
      (fun _ _ e _ v hv => (blockStep_same v e).2.2.1.trans hv) rfl
  have hq2 : ∀ J ∈ (travI blockStep 0 W.insts W.vals).1, ∀ d ∈ J.effs, ∀ v, Q v → Q (userStep ret v d).2.1 := by
    intro J hJ d hd v hv
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hJ
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hd
    have hlt : n < W.insts.length := by
      have := (List.getElem?_eq_some_iff.mp hn).1
      rwa [travI_length] at this
    obtain ⟨J1, b1, -, b2', b3⟩ := travI_at blockStep (· = W.vals) W.insts 0 W.vals
      (fun _ _ e _ v hv => (blockStep_same v e).2.2.1.trans hv) rfl n _ (List.getElem?_eq_getElem hlt)
    rw [hn] at b1; cases b1
    have hmlt : m < (W.insts[n]).effs.length := by rw [← b2']; exact (List.getElem?_eq_some_iff.mp hm).1
    obtain ⟨s, rfl, b4, -⟩ := b3 m _ (List.getElem?_eq_getElem hmlt)
    rw [hm] at b4; cases b4
    have he0 : W.eff n m = some (W.insts[n]).effs[m] :=
      eff_some.mpr ⟨_, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hmlt⟩
    generalize (W.insts[n]).effs[m] = d0 at he0 ⊢
    obtain ⟨c1, c2, -, c4⟩ := blockStep_same W.vals d0
    unfold userStep
    split
    · split
      · exact hv
      · split <;> exact hv
    · split
      · exact hv
      · split <;> exact hv
    · rename_i x hx
      split
      · exact hv
      · rename_i hr
        rw [c1]
        exact hq n m d0 he0 x (by rw [← c2]; exact hx) (by rw [← c4]; simpa using hr) v hv
  obtain ⟨I2, b1, -, -, b3⟩ := travI_at (userStep ret) Q _ 0 (travI blockStep 0 W.insts W.vals).2.1 hq2
    (by rw [hvals]; exact h0) i I1 a1
  obtain ⟨s, b4, b5, b6⟩ := b3 j _ a4
  refine ⟨s, b4, eff_some.mpr ⟨I2, b1, b5⟩, ?_⟩
  rw [trace_eq, World.flush]
  simp only [tr_append, trace_eq]
  rw [Nat.zero_add] at a5 b6
  rw [a5, b6]

theorem flush_length (W : World U) : (W.flush ret).insts.length = W.insts.length := by
  simp [World.flush, travI_length]

theorem flush_none (W : World U) {i j : Nat} (h : W.eff i j = none) :
    (W.flush ret).eff i j = none ∧ (W.flush ret).trace i j = W.trace i j := by
  cases hI : W.insts[i]? with
  | none =>
    have hlen : W.insts.length ≤ i := List.getElem?_eq_none_iff.mp hI
    constructor
    · unfold World.eff
      rw [List.getElem?_eq_none_iff.mpr (by rw [flush_length]; exact hlen)]; rfl
    · rw [trace_eq, World.flush]
      simp only [tr_append, trace_eq]
      rw [travI_none _ _ 0 _ i j (.inr fun I h => by rw [Nat.sub_zero, hI] at h; cases h),
        travI_none _ _ 0 _ i j (.inr fun I h => by
          rw [Nat.sub_zero, List.getElem?_eq_none_iff.mpr (by rw [travI_length]; exact hlen)] at h; cases h)]
      simp
  | some I =>
    have hj : I.effs[j]? = none := by unfold World.eff at h; rw [hI] at h; exact h
    obtain ⟨I1, a1, -, a2, -⟩ := travI_at blockStep (fun _ => True) W.insts 0 W.vals
      (fun _ _ _ _ _ _ => trivial) trivial i I hI
    obtain ⟨I2, b1, -, b2, -⟩ := travI_at (userStep ret) (fun _ => True) _ 0
      (travI blockStep 0 W.insts W.vals).2.1 (fun _ _ _ _ _ _ => trivial) trivial i I1 a1
    have hj1 : I1.effs[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [a2]; exact List.getElem?_eq_none_iff.mp hj)
    have hj2 : I2.effs[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [b2]; exact List.getElem?_eq_none_iff.mp hj1)
    constructor
    · unfold World.eff
      rw [show (W.flush ret).insts[i]? = some I2 from b1]; exact hj2
    · rw [trace_eq, World.flush]
      simp only [tr_append, trace_eq]
      rw [travI_none _ _ 0 _ i j (.inr fun J h => by rw [Nat.sub_zero, hI] at h; cases h; exact hj),
        travI_none _ _ 0 _ i j (.inr fun J h => by rw [Nat.sub_zero, a1] at h; cases h; exact hj1)]
      simp

/-- The effects of the instance `i` when it is destroyed. -/
theorem destroy_self (W : World U) (i j : Nat) : (W.destroy i).eff i j = none ∧
    (W.destroy i).trace i j = W.trace i j ++
      (match W.eff i j with | some e => e.cleanup.toList.map .cleaned | none => []) := by
  unfold World.destroy
  cases hI : W.insts[i]? with
  | none => simp [World.eff, hI]
  | some I =>
    have hlt : i < W.insts.length := (List.getElem?_eq_some_iff.mp hI).1
    constructor
    · simp [World.eff, List.getElem?_set_self hlt]
    · simp only [trace_eq, tr_append, World.eff, hI, Option.bind_some]
      congr 1
      cases hj : I.effs[j]? with
      | none => exact travE_none _ i _ 0 _ i j (.inr (.inr hj))
      | some e =>
        obtain ⟨s, -, -, h3⟩ := travE_at teardownStep (fun _ => True) i I.effs 0 W.vals
          (fun _ _ _ _ => trivial) trivial j e hj
        rw [Nat.zero_add] at h3
        exact h3

theorem destroy_other (W : World U) {i i' : Nat} (h : i' ≠ i) (j : Nat) :
    (W.destroy i').eff i j = W.eff i j ∧ (W.destroy i').trace i j = W.trace i j := by
  unfold World.destroy
  cases hI : W.insts[i']? with
  | none => exact ⟨rfl, rfl⟩
  | some I =>
    refine ⟨by simp only [World.eff, List.getElem?_set_ne h], ?_⟩
    simp only [trace_eq, tr_append]
    rw [travE_none _ i' _ 0 _ i j (.inl fun e => h e.symm), List.append_nil]

theorem step_length (W : World U) (o : Op U) : W.insts.length ≤ (step ret W o).insts.length := by
  cases o with
  | page o => rw [(plain_step ret W (o := .page o) rfl).1]; exact Nat.le_refl _
  | body x => rw [(plain_step ret W (o := .body x) rfl).1]; exact Nat.le_refl _
  | set x v => exact Nat.le_refl _
  | mount els => simp only [step, (mount_insts W els).1, List.length_append]; omega
  | flush => simp only [step, flush_length]; exact Nat.le_refl _
  | destroy i => simp only [step, World.destroy]; split <;> simp

/-- **An operation other than a flush and the destruction of the instance** changes neither an effect of an
    instance nor the calls that it has made. -/
theorem step_quiet (W : World U) (o : Op U) {i : Nat} (hi : i < W.insts.length) (h1 : o ≠ .flush)
    (h2 : o ≠ .destroy i) (j : Nat) :
    (step ret W o).eff i j = W.eff i j ∧ (step ret W o).trace i j = W.trace i j := by
  cases o with
  | page o =>
    obtain ⟨a, -, c⟩ := plain_step ret W (o := .page o) rfl
    exact ⟨by unfold World.eff; rw [a], by unfold World.trace; rw [c]⟩
  | body x =>
    obtain ⟨a, -, c⟩ := plain_step ret W (o := .body x) rfl
    exact ⟨by unfold World.eff; rw [a], by unfold World.trace; rw [c]⟩
  | set x v => exact ⟨rfl, rfl⟩
  | mount els => exact ⟨mount_eff_old W els hi j, by
      unfold World.trace; rw [show (step ret W (.mount els)).log = W.log from (mount_insts W els).2.2]⟩
  | flush => exact absurd rfl h1
  | destroy i' => exact destroy_other W (fun e => h2 (by rw [e])) j

theorem quiet_steps : ∀ (os : List (Op U)) (W : World U) {i : Nat}, i < W.insts.length →
    (∀ o ∈ os, o ≠ .flush ∧ o ≠ .destroy i) → ∀ j,
    (steps ret W os).eff i j = W.eff i j ∧ (steps ret W os).trace i j = W.trace i j
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | o :: os, W, i, hi, h, j => by
    obtain ⟨a, b⟩ := step_quiet ret W o hi (h o (by simp)).1 (h o (by simp)).2 j
    obtain ⟨c, d⟩ := quiet_steps os (step ret W o) (Nat.lt_of_lt_of_le hi (step_length ret W o))
      (fun o ho => h o (List.mem_cons_of_mem _ ho)) j
    exact ⟨c.trans a, d.trans b⟩

/-! ## The calls of one effect -/

/-- The calls of an effect whose node is `y`, and the cleanup function that is left to call: a call has the
    node as its first argument, and is made only when no cleanup is left; what it returns is left; and only
    what is left is called as a cleanup (sec-applyaction, sec-applyattachment). -/
inductive Proto (y : Nat) : List (LogEv U) → Option U → Prop where
  | nil : Proto y [] none
  | called {l : List (LogEv U)} (u : U) (args : List (JS U)) : Proto y l none →
      Proto y (l ++ [.called u (.node y :: args)]) (ret u (.node y :: args))
  | cleaned {l : List (LogEv U)} {c : U} : Proto y l (some c) → Proto y (l ++ [.cleaned c]) none

omit [DecidableEq U] in
theorem Proto.clean {y : Nat} {l : List (LogEv U)} {c : Option U} (h : Proto ret y l c) :
    Proto ret y (l ++ c.toList.map .cleaned) none := by
  cases c with
  | none => simpa using h
  | some c => exact h.cleaned

omit [DecidableEq U] in
/-- Every call gets the node. -/
theorem Proto.args {y : Nat} {l : List (LogEv U)} {c : Option U} (h : Proto ret y l c) :
    ∀ u args, .called u args ∈ l → args.head? = some (.node y) := by
  induction h with
  | nil => intro u args h; cases h
  | called v as _ ih =>
    intro u args h
    rcases List.mem_append.mp h with h | h
    · exact ih u args h
    · simp only [List.mem_singleton, LogEv.called.injEq] at h; rw [h.2]; rfl
  | cleaned _ ih =>
    intro u args h
    rcases List.mem_append.mp h with h | h
    · exact ih u args h
    · simp only [List.mem_singleton, reduceCtorEq] at h

omit [DecidableEq U] in
/-- When nothing is left to clean up, the cleanup function that a call returned was called next. -/
theorem Proto.followed {y : Nat} {l : List (LogEv U)} {c : Option U} (h : Proto ret y l c) :
    ∀ {A B : List (LogEv U)} {u : U} {args : List (JS U)} {d : U}, l = A ++ .called u args :: B →
      ret u args = some d → (∃ B', B = .cleaned d :: B') ∨ (B = [] ∧ c = some d) := by
  induction h with
  | nil => intro A B u args d e; simp at e
  | called v as _ ih =>
    rename_i l0 _
    intro A B u args d e hr
    rcases List.eq_nil_or_concat B with rfl | ⟨B0, b, rfl⟩
    · have := List.append_inj' (t₁ := [LogEv.called v (.node y :: as)]) (t₂ := [.called u args]) e rfl
      simp only [List.cons.injEq, LogEv.called.injEq, and_true] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact .inr ⟨rfl, hr⟩
    · have e' : l0 ++ [LogEv.called v (.node y :: as)] = (A ++ LogEv.called u args :: B0) ++ [b] := by rw [e]; simp
      obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
      rcases ih e1 hr with ⟨B', rfl⟩ | ⟨-, h⟩
      · exact .inl ⟨B' ++ [b], by simp⟩
      · cases h
  | cleaned _ ih =>
    rename_i l0 c0 _
    intro A B u args d e hr
    rcases List.eq_nil_or_concat B with rfl | ⟨B0, b, rfl⟩
    · have := List.append_inj' (t₁ := [LogEv.cleaned c0]) (t₂ := [.called u args]) e rfl
      simp at this
    · have e' : l0 ++ [LogEv.cleaned c0] = (A ++ LogEv.called u args :: B0) ++ [b] := by rw [e]; simp
      obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
      rcases ih e1 hr with ⟨B', rfl⟩ | ⟨rfl, h⟩
      · exact .inl ⟨B' ++ [b], by simp⟩
      · cases h; cases e2; exact .inl ⟨[], rfl⟩

/-- The invariant of an effect `e` that has made the calls `l`. -/
structure EffOK (e : DirEff U) (l : List (LogEv U)) : Prop where
  proto : Proto ret e.node l e.cleanup
  action : ∀ a arg, e.dir = .action a arg → e.ran = false → l = [] ∧ e.cleanup = none
  pending : ∀ f, e.dir = .attach f → e.pending = true → e.cleanup = none
  current : ∀ f, e.dir = .attach f → e.pending = false → ∀ u, e.last = .fn u →
    ∃ pre, l = pre ++ [.called u [.node e.node]] ∧ e.cleanup = ret u [.node e.node]
  bind : ∀ x, e.dir = .bindThis x → l = []

omit [DecidableEq U] in
theorem EffOK.new (y : Nat) (d : Dir U) : EffOK ret (DirEff.new y d) [] :=
  ⟨.nil, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ => rfl⟩

theorem EffOK.block {e : DirEff U} {l : List (LogEv U)} (h : EffOK ret e l) (v : Nat → JS U) :
    EffOK ret (blockStep v e).1 (l ++ (blockStep v e).2.2) := by
  unfold blockStep; split
  · rename_i f hf
    split
    · simpa using h
    · refine ⟨h.proto.clean, fun a arg h' => ?_, fun _ _ _ => rfl, fun g _ hp u hu => ?_, fun x h' => ?_⟩
      · simp only [hf] at h'; cases h'
      · simp only at hp hu; rw [hu] at hp; cases hp
      · simp only [hf] at h'; cases h'
  · simpa using h

omit [DecidableEq U] in
theorem EffOK.user {e : DirEff U} {l : List (LogEv U)} (h : EffOK ret e l) (v : Nat → JS U) :
    EffOK ret (userStep ret v e).1 (l ++ (userStep ret v e).2.2) := by
  unfold userStep; split
  · rename_i a arg hd
    split
    · simpa using h
    · rename_i hr
      obtain ⟨rfl, hc⟩ := h.action a arg hd (by simpa using hr)
      split
      · refine ⟨Proto.called (l := []) _ _ .nil, fun _ _ _ hr => ?_, fun f h' => ?_, fun f h' => ?_,
          fun x h' => ?_⟩
        · cases hr
        all_goals simp only [hd] at h'; cases h'
      · refine ⟨by simpa [hc] using Proto.nil, fun _ _ _ hr => ?_, fun f h' => ?_, fun f h' => ?_, fun x h' => ?_⟩
        · cases hr
        all_goals simp only [hd] at h'; cases h'
  · rename_i f hd
    split
    · simpa using h
    · rename_i hp
      have hc := h.pending f hd (by simpa using hp)
      split
      · rename_i u hu
        refine ⟨Proto.called _ [] (hc ▸ h.proto), fun _ _ h' => ?_, fun _ _ h' => ?_,
          fun g _ _ w hw => ?_, fun x h' => ?_⟩
        · simp only [hd] at h'; cases h'
        · cases h'
        · simp only [hu] at hw; cases hw; exact ⟨l, rfl, rfl⟩
        · simp only [hd] at h'; cases h'
      · rename_i hu
        refine ⟨by simpa using h.proto, fun _ _ h' => ?_, fun _ _ h' => ?_, fun g _ _ w hw => ?_, fun x h' => ?_⟩
        · simp only [hd] at h'; cases h'
        · cases h'
        · exact absurd hw (hu w)
        · simp only [hd] at h'; cases h'
  · rename_i x hd
    split
    · simpa using h
    · refine ⟨by simpa using h.proto, fun _ _ h' => ?_, fun _ h' => ?_, fun _ h' => ?_, fun _ _ => ?_⟩
      · simp only [hd] at h'; cases h'
      · simp only [hd] at h'; cases h'
      · simp only [hd] at h'; cases h'
      · simp [h.bind x hd]

/-- The invariant of the effects of a state: the calls of an effect that exists satisfy `EffOK`; the other
    calls, of the effects of destroyed instances, satisfy `Proto` and nothing is left to clean up. -/
structure EOK (W : World U) : Prop where
  live : ∀ i j e, W.eff i j = some e → EffOK ret e (W.trace i j)
  dead : ∀ i j, W.eff i j = none → ∃ y, Proto ret y (W.trace i j) none
  fresh : ∀ i j, W.insts.length ≤ i → W.trace i j = []

theorem EOK.step {W : World U} (h : EOK ret W) (o : Op U) : EOK ret (step ret W o) := by
  have hsame : ∀ W' : World U, W'.insts = W.insts → W'.log = W.log → EOK ret W' := by
    intro W' h1 h2
    have he : ∀ i j, W'.eff i j = W.eff i j := fun i j => by unfold World.eff; rw [h1]
    have ht : ∀ i j, W'.trace i j = W.trace i j := fun i j => by unfold World.trace; rw [h2]
    exact ⟨fun i j e hh => ht i j ▸ h.live i j e (he i j ▸ hh), fun i j hh => ht i j ▸ h.dead i j (he i j ▸ hh),
      fun i j hh => ht i j ▸ h.fresh i j (h1 ▸ hh)⟩
  cases o with
  | page o => exact hsame _ (plain_step ret W (o := .page o) rfl).1 (plain_step ret W (o := .page o) rfl).2.2
  | body x => exact hsame _ (plain_step ret W (o := .body x) rfl).1 (plain_step ret W (o := .body x) rfl).2.2
  | set x v => exact hsame _ rfl rfl
  | mount els =>
    have ht : ∀ i j, (W.mount els).trace i j = W.trace i j := fun i j => by
      unfold World.trace; rw [(mount_insts W els).2.2]
    have hlen : (W.mount els).insts.length = W.insts.length + 1 := by rw [(mount_insts W els).1]; simp
    refine ⟨fun i j e he => ?_, fun i j he => ?_, fun i j hi => ?_⟩ <;>
      simp only [Pkg16SpecialElements04.step, ht] at *
    · rcases Nat.lt_trichotomy i W.insts.length with hi | rfl | hi
      · rw [mount_eff_old W els hi] at he; exact h.live i j e he
      · rw [mount_eff_new] at he
        obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp (List.mem_of_getElem? he)
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp hp
        rw [h.fresh _ j (Nat.le_refl _)]; exact EffOK.new ret _ d
      · unfold World.eff at he
        rw [List.getElem?_eq_none_iff.mpr (by omega)] at he; cases he
    · by_cases hi : i < W.insts.length
      · rw [mount_eff_old W els hi] at he; exact h.dead i j he
      · rw [h.fresh i j (by omega)]; exact ⟨0, .nil⟩
    · exact h.fresh i j (by omega)
  | flush =>
    refine ⟨fun i j e he => ?_, fun i j he => ?_, fun i j hi => ?_⟩ <;>
      simp only [Pkg16SpecialElements04.step] at *
    · cases h0 : W.eff i j with
      | none => rw [(flush_none ret W h0).1] at he; cases he
      | some e0 =>
        obtain ⟨s, -, h2, h3⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) h0
        rw [h2] at he; cases he
        rw [h3, ← List.append_assoc]
        exact ((h.live i j e0 h0).block ret W.vals).user ret s
    · cases h0 : W.eff i j with
      | none => rw [(flush_none ret W h0).2]; exact h.dead i j h0
      | some e0 =>
        obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) h0
        rw [h2] at he; cases he
    · rw [flush_length] at hi
      have h0 : W.eff i j = none := by
        unfold World.eff; rw [List.getElem?_eq_none_iff.mpr hi]; rfl
      rw [(flush_none ret W h0).2]; exact h.fresh i j hi
  | destroy i' =>
    refine ⟨fun i j e he => ?_, fun i j he => ?_, fun i j hi => ?_⟩ <;>
      simp only [Pkg16SpecialElements04.step] at *
    · by_cases e' : i' = i
      · subst e'; rw [(destroy_self W i' j).1] at he; cases he
      · rw [(destroy_other W e' j).1] at he; rw [(destroy_other W e' j).2]; exact h.live i j e he
    · by_cases e' : i' = i
      · subst e'; rw [(destroy_self W i' j).2]
        cases h0 : W.eff i' j with
        | none => simpa using h.dead i' j h0
        | some e0 => exact ⟨e0.node, (h.live i' j e0 h0).proto.clean⟩
      · rw [(destroy_other W e' j).1] at he; rw [(destroy_other W e' j).2]; exact h.dead i j he
    · have hi' : W.insts.length ≤ i := by
        refine Nat.le_trans ?_ hi
        unfold World.destroy; split <;> simp
      have h0 : W.eff i j = none := by
        unfold World.eff; rw [List.getElem?_eq_none_iff.mpr hi']; rfl
      by_cases e' : i' = i
      · subst e'; rw [(destroy_self W i' j).2, h0, h.fresh i' j hi']; rfl
      · rw [(destroy_other W e' j).2]; exact h.fresh i j hi'

theorem reach_eok {W : World U} (h : Reach ret W) : EOK ret W := by
  obtain ⟨os, rfl⟩ := h
  have hinit : EOK ret (World.init : World U) :=
    ⟨fun i j e h => by simp [World.eff, World.init] at h, fun i j _ => ⟨0, .nil⟩, fun i j _ => rfl⟩
  unfold steps
  generalize (World.init : World U) = W at hinit ⊢
  induction os generalizing W with
  | nil => exact hinit
  | cons o os ih => exact ih _ (hinit.step ret o)

end SvelteRender.Pkg16SpecialElements04
