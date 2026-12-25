/-
  Annex D.6 (SvelteRender): the binding of a pattern on the client, where the parts of the element
  are read when they are needed and the value of each default value is kept in a cell.

  * `client_reads`: whatever the cells of an item hold from earlier states, an expression of the
    body has the value that it has with the identifiers of BindingInitialization
    (each.context-pattern).
  * `default_once`: over any sequence of runs of an item, each default value is evaluated at most
    once as long as the element and the other signals that it depends on do not change, for any
    number of reads (each.context-pattern.default-once); `default_only_undefined`: only for an
    undefined part; `server_once`: the same during server rendering.
  * `client_tdz`, `dev_detects`: a default value that is evaluated and refers to a later identifier
    throws a ReferenceError in development mode (each.context-pattern.tdz).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Parts

namespace SvelteRender.Pkg09ControlFlow06

set_option linter.unusedSectionVars false

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## Equality of values -/

mutual
theorem Val.beq_eq : ∀ a b : Val, Val.beq a b = true → a = b
  | .undef, b, h => by cases b <;> simp_all [Val.beq]
  | .null, b, h => by cases b <;> simp_all [Val.beq]
  | .bool _, b, h => by cases b <;> simp_all [Val.beq]
  | .int _, b, h => by cases b <;> simp_all [Val.beq]
  | .str _, b, h => by cases b <;> simp_all [Val.beq]
  | .ref _, b, h => by cases b <;> simp_all [Val.beq]
  | .err _, b, h => by cases b <;> simp_all [Val.beq]
  | .obj ps, b, h => by
    cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
    rw [Val.beqP_eq ps _ h]
  | .arr ps, b, h => by
    cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
    rw [Val.beqL_eq ps _ h]
  | .iter ps, b, h => by
    cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
    rw [Val.beqL_eq ps _ h]
  | .prom none, b, h => by
    cases b
    case prom st => cases st <;> simp_all [Val.beq]
    all_goals simp_all [Val.beq]
  | .prom (some (a, x)), b, h => by
    cases b
    case prom st =>
      cases st with
      | none => simp [Val.beq] at h
      | some q =>
        obtain ⟨b, y⟩ := q
        simp only [Val.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, Val.beq_eq x y h.2]
    all_goals simp [Val.beq] at h
theorem Val.beqL_eq : ∀ a b : List Val, Val.beqL a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Val.beqL]
  | a :: as, b, h => by
    cases b with
    | nil => simp [Val.beqL] at h
    | cons b bs =>
      simp only [Val.beqL, Bool.and_eq_true] at h
      rw [Val.beq_eq a b h.1, Val.beqL_eq as bs h.2]
theorem Val.beqP_eq : ∀ a b : List (PKey × Val), Val.beqP a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Val.beqP]
  | (k, a) :: as, b, h => by
    cases b with
    | nil => simp [Val.beqP] at h
    | cons q bs =>
      obtain ⟨l, b⟩ := q
      simp only [Val.beqP, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1.1, Val.beq_eq a b h.1.2, Val.beqP_eq as bs h.2]
end

mutual
theorem Val.beq_refl : ∀ a : Val, Val.beq a a = true
  | .undef => rfl
  | .null => rfl
  | .bool _ => by simp [Val.beq]
  | .int _ => by simp [Val.beq]
  | .str _ => by simp [Val.beq]
  | .ref _ => by simp [Val.beq]
  | .err _ => by simp [Val.beq]
  | .obj ps => by simp only [Val.beq]; exact Val.beqP_refl ps
  | .arr ps => by simp only [Val.beq]; exact Val.beqL_refl ps
  | .iter ps => by simp only [Val.beq]; exact Val.beqL_refl ps
  | .prom none => rfl
  | .prom (some (a, x)) => by simp [Val.beq, Val.beq_refl x]
theorem Val.beqL_refl : ∀ a : List Val, Val.beqL a a = true
  | [] => rfl
  | a :: as => by simp [Val.beqL, Val.beq_refl a, Val.beqL_refl as]
theorem Val.beqP_refl : ∀ a : List (PKey × Val), Val.beqP a a = true
  | [] => rfl
  | (k, a) :: as => by simp [Val.beqP, Val.beq_refl a, Val.beqP_refl as]
end

theorem Val.beq_iff (a b : Val) : Val.beq a b = true ↔ a = b :=
  ⟨Val.beq_eq a b, fun h => h ▸ Val.beq_refl a⟩

/-- Every answer in the list is still the answer (sec-updatederived). -/
def Same (A : Answers) (rs : List (Q × Val)) : Prop := ∀ q v, (q, v) ∈ rs → A q = .ok v

/-- A cell is valid when every answer that it was computed from is still the same
    (each.context-pattern.default-once). -/
theorem valid_iff (A : Answers) (c : Cell) : c.valid A = true ↔ Same A c.reads := by
  simp only [Cell.valid, List.all_eq_true, Same]
  constructor
  · intro h q v hm
    have := h (q, v) hm
    simp only at this
    split at this
    · rename_i w hw; rw [hw, (Val.beq_iff _ _).1 this]
    · cases this
  · rintro h ⟨q, v⟩ hm
    simp only [h q v hm, Val.beq_refl]

/-! ## The value of a step without cells -/

/-- A result with the answers that it depends on (each.context-pattern.default-once). -/
abbrev Den := Except Val Val × List (Q × Val)

/-- `interpC` without cells (each.context-pattern). -/
def interpD (A : Answers) (sl : Nat → Den) : Prog Val → Den
  | .ret a => (.ok a, [])
  | .throw e => (.error e, [])
  | .note _ k => interpD A sl k
  | .ask (.slot j) k => match (sl j).1 with
    | .error e => (.error e, (sl j).2)
    | .ok v => ((interpD A sl (k v)).1, (sl j).2 ++ (interpD A sl (k v)).2)
  | .ask q k => match A q with
    | .error e => (.error e, [])
    | .ok v => ((interpD A sl (k v)).1, (q, v) :: (interpD A sl (k v)).2)

section client
variable (A : Answers) (all : List String) (code : Code)

/-- The value of step `i` when nothing is kept: the default values are computed again
    (each.context-pattern). -/
def den (i : Nat) : Den := match code[i]? with
  | none => (.error noSlot, [])
  | some ins => interpD A (fun j => if _h : j < i then den j else (.error noSlot, [])) (ins.prog all i)
termination_by i

/-- The cells were computed for the pattern: a cell that is valid has the value of its step
    (each.context-pattern.default-once). -/
def Inv (c : Cache) : Prop := ∀ i cell, c.lookup i = some cell → ∀ A : Answers, Same A cell.reads →
  den A all code i = (.ok cell.val, cell.reads)

theorem Inv.nil : Inv all code [] := fun _ _ h => by cases h

/-- An evaluation with the result `r` agrees with the value without cells `d` (each.context-pattern). -/
def Agrees (r : Res) (d : Den) : Prop := r.out = d.1 ∧ r.reads = d.2 ∧ Inv all code r.cache

theorem interpC_agrees {slc : Nat → Cache → Res} {sld : Nat → Den}
    (h : ∀ j c, Inv all code c → Agrees all code (slc j c) (sld j)) :
    ∀ (m : Prog Val) (c : Cache), Inv all code c → Agrees all code (interpC A slc m c) (interpD A sld m)
  | .ret _, _, hc => ⟨rfl, rfl, hc⟩
  | .throw _, _, hc => ⟨rfl, rfl, hc⟩
  | .note _ k, c, hc => interpC_agrees h k c hc
  | .ask q k, c, hc => by
    cases q
    case slot j =>
      obtain ⟨h1, h2, h3⟩ := h j c hc
      simp only [interpC, interpD, ← h1]
      cases ho : (slc j c).out with
      | error e => exact ⟨rfl, h2, h3⟩
      | ok v =>
        obtain ⟨g1, g2, g3⟩ := interpC_agrees h (k v) _ h3
        exact ⟨g1, by simp only [h2, g2], g3⟩
    all_goals
      simp only [interpC, interpD]
      split <;> rename_i w hw <;> simp only [hw]
      · exact ⟨rfl, rfl, hc⟩
      · obtain ⟨g1, g2, g3⟩ := interpC_agrees h (k w) _ hc
        exact ⟨g1, by simp only [g2], g3⟩

/-- A successful evaluation gives the same result, and depends on the same answers, for all answers
    that agree on those (each.context-pattern.default-once). -/
theorem interpD_same {A A' : Answers} {sl sl' : Nat → Den}
    (h : ∀ j v, (sl j).1 = .ok v → Same A' (sl j).2 → sl' j = sl j) : ∀ (m : Prog Val) (v : Val),
    (interpD A sl m).1 = .ok v → Same A' (interpD A sl m).2 → interpD A' sl' m = interpD A sl m
  | .ret _, _, _, _ => rfl
  | .throw _, _, _, _ => rfl
  | .note _ k, v, hv, hs => interpD_same h k v hv hs
  | .ask q k, v, hv, hs => by
    cases q
    case slot j =>
      simp only [interpD] at hv hs ⊢
      cases ho : (sl j).1 with
      | error e => rw [ho] at hv; cases hv
      | ok w =>
        rw [ho] at hv hs
        simp only at hv hs
        have h1 := h j w ho (fun q v hm => hs q v (by simp [hm]))
        have h2 := interpD_same h (k w) v hv (fun q v hm => hs q v (by simp [hm]))
        simp only [h1, ho, h2]
    all_goals
      simp only [interpD] at hv hs ⊢
      split at hv
      · cases hv
      · rename_i w hw
        simp only [hw] at hs
        have h1 := hs _ w List.mem_cons_self
        have h2 := interpD_same h (k w) v hv (fun q v hm => hs q v (by simp [hm]))
        simp only [h1, h2]

theorem den_same {A A' : Answers} : ∀ (i : Nat) (v : Val), (den A all code i).1 = .ok v →
    Same A' (den A all code i).2 → den A' all code i = den A all code i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro v hv hs
    rw [den] at hv hs ⊢
    rw [den]
    cases hc : code[i]? with
    | none => rfl
    | some ins =>
      rw [hc] at hv hs
      refine interpD_same ?_ _ v hv hs
      intro j w hw hs'
      by_cases hj : j < i
      · simp only [hj, dite_true] at hw hs' ⊢; exact ih j hj w hw hs'
      · simp only [hj, dite_false]

theorem lookup_cons_self (i : Nat) (cell : Cell) (c : Cache) :
    List.lookup i ((i, cell) :: c) = some cell := by simp

theorem lookup_cons_ne {i j : Nat} (h : j ≠ i) (cell : Cell) (c : Cache) :
    List.lookup j ((i, cell) :: c) = List.lookup j c := by
  simp only [List.lookup_cons, beq_eq_false_iff_ne.2 h]

/-- The body of `slotC`: the evaluation of a step without looking at its own cell. -/
def runSlot (i : Nat) (ins : Instr) (c : Cache) : Res :=
  interpC A (fun j c => if j < i then slotC A all code j c else ⟨.error noSlot, [], c, []⟩)
    (ins.prog all i) c

/-- The cases of `slotC` (each.context-pattern.default-once): no step; a valid cell; a computation. -/
theorem slotC_cases (i : Nat) (c : Cache) :
    (code[i]? = none ∧ slotC A all code i c = ⟨.error noSlot, [], c, []⟩) ∨
    ∃ ins, code[i]? = some ins ∧
      ((ins.keeps = false ∧ slotC A all code i c = runSlot A all code i ins c) ∨
       (∃ cell, ins.keeps = true ∧ c.lookup i = some cell ∧ Same A cell.reads ∧
          slotC A all code i c = ⟨.ok cell.val, cell.reads, c, []⟩) ∨
       (ins.keeps = true ∧ (∀ cell, c.lookup i = some cell → ¬ Same A cell.reads) ∧
          ((∃ e, (runSlot A all code i ins c).out = .error e ∧
              slotC A all code i c = runSlot A all code i ins c) ∨
           ∃ v, (runSlot A all code i ins c).out = .ok v ∧ slotC A all code i c =
             { runSlot A all code i ins c with
                cache := (i, ⟨v, (runSlot A all code i ins c).reads⟩) ::
                  (runSlot A all code i ins c).cache }))) := by
  have hu : slotC A all code i c = match code[i]? with
      | none => ⟨.error noSlot, [], c, []⟩
      | some ins => if ins.keeps then
          match (c.lookup i).filter (·.valid A) with
          | some cell => ⟨.ok cell.val, cell.reads, c, []⟩
          | none => match (runSlot A all code i ins c).out with
            | .ok v => { runSlot A all code i ins c with
                cache := (i, ⟨v, (runSlot A all code i ins c).reads⟩) ::
                  (runSlot A all code i ins c).cache }
            | .error _ => runSlot A all code i ins c
        else runSlot A all code i ins c := by
    rw [slotC]
    simp only [runSlot, dite_eq_ite]
    rfl
  cases hc : code[i]? with
  | none => rw [hc] at hu; exact .inl ⟨rfl, hu⟩
  | some ins =>
    rw [hc] at hu
    refine .inr ⟨ins, rfl, ?_⟩
    simp only at hu
    cases hk : ins.keeps with
    | false => rw [hk] at hu; exact .inl ⟨rfl, hu⟩
    | true =>
      rw [hk] at hu
      simp only [ite_true] at hu
      right
      cases hl : c.lookup i with
      | none =>
        rw [hl] at hu
        right
        refine ⟨rfl, by simp, ?_⟩
        simp only [Option.filter_none] at hu
        cases hr : (runSlot A all code i ins c).out with
        | error e => rw [hr] at hu; exact .inl ⟨e, rfl, hu⟩
        | ok v => rw [hr] at hu; exact .inr ⟨v, rfl, by rw [hu]; simp only [hr]⟩
      | some cell =>
        rw [hl] at hu
        by_cases hv : cell.valid A
        · left
          refine ⟨cell, rfl, rfl, (valid_iff A cell).1 hv, ?_⟩
          simpa only [Option.filter_some, hv, ite_true] using hu
        · right
          refine ⟨rfl, ?_, ?_⟩
          · intro cell' h; cases h; exact fun h => hv ((valid_iff A cell).2 h)
          · simp only [Option.filter_some, hv, Bool.false_eq_true, ite_false] at hu
            cases hr : (runSlot A all code i ins c).out with
            | error e => rw [hr] at hu; exact .inl ⟨e, rfl, hu⟩
            | ok v => rw [hr] at hu; exact .inr ⟨v, rfl, by rw [hu]; simp only [hr]⟩

/-- Evaluating a step with cells gives its value without cells, and keeps the cells consistent
    (each.context-pattern). -/
theorem slotC_agrees : ∀ (i : Nat) (c : Cache), Inv all code c →
    Agrees all code (slotC A all code i c) (den A all code i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro c hc
    have hrun : ∀ ins, code[i]? = some ins →
        Agrees all code (runSlot A all code i ins c) (den A all code i) := by
      intro ins hi
      rw [den, hi]
      refine interpC_agrees A all code (fun j c hc => ?_) _ c hc
      by_cases hj : j < i
      · simp only [hj, ite_true, dite_true]; exact ih j hj c hc
      · simp only [hj, ite_false, dite_false]; exact ⟨rfl, rfl, hc⟩
    rcases slotC_cases A all code i c with ⟨hn, h⟩ | ⟨ins, hi, h⟩
    · rw [h, den, hn]; exact ⟨rfl, rfl, hc⟩
    · rcases h with ⟨_, h⟩ | ⟨cell, _, hl, hs, h⟩ | ⟨_, _, h⟩
      · rw [h]; exact hrun ins hi
      · rw [h, hc i cell hl A hs]; exact ⟨rfl, rfl, hc⟩
      · obtain ⟨h1, h2, h3⟩ := hrun ins hi
        rcases h with ⟨e, _, h⟩ | ⟨v, hv, h⟩
        · rw [h]; exact ⟨h1, h2, h3⟩
        · rw [h]
          refine ⟨h1, h2, ?_⟩
          intro j cell hl A' hs
          by_cases hj : j = i
          · subst hj
            rw [lookup_cons_self] at hl
            cases hl
            simp only [h2] at hs ⊢
            rw [den_same all code j v (by rw [← h1]; exact hv) hs, ← hv, h1]
          · rw [lookup_cons_ne hj] at hl
            exact h3 j cell hl A' hs

theorem bodyC_agrees (m : Prog Val) (c : Cache) (hc : Inv all code c) :
    Agrees all code (bodyC A all code m c) (interpD A (den A all code) m) :=
  interpC_agrees A all code (slotC_agrees A all code) m c hc

/-! ## The client agrees with BindingInitialization -/

theorem interpD_base (A : Answers) (sl : Nat → Den) (q : Q) (k : Val → Prog Val) (hq : ∀ j, q ≠ .slot j) :
    (interpD A sl (.ask q k)).1 = match A q with
      | .ok v => (interpD A sl (k v)).1
      | .error e => .error e := by
  cases q
  case slot j => exact absurd rfl (hq j)
  all_goals simp only [interpD]; split <;> rename_i h <;> simp only [h]

theorem interpD_out {A B : Answers} {sl : Nat → Den} (hs : ∀ j, (sl j).1 = B (.slot j))
    (hb : ∀ q, (∀ j, q ≠ .slot j) → B q = A q) : ∀ m, (interpD A sl m).1 = out B m
  | .ret _ => rfl
  | .throw _ => rfl
  | .note _ k => interpD_out hs hb k
  | .ask q k => by
    by_cases hq : ∀ j, q ≠ .slot j
    · rw [interpD_base A sl q k hq]
      simp only [out, hb q hq]
      cases A q with
      | error e => rfl
      | ok v => exact interpD_out hs hb (k v)
    · simp only [Classical.not_forall, Classical.not_not] at hq
      obtain ⟨j, rfl⟩ := hq
      simp only [interpD, out, ← hs]
      cases (sl j).1 with
      | error e => rfl
      | ok v => exact interpD_out hs hb (k v)

theorem exec_getElem : ∀ (c : Code) (vs us : List Val), exec A all c vs = .ok us →
    ∃ ws, us = vs ++ ws ∧ ws.length = c.length ∧ ∀ k ins, c[k]? = some ins → ∃ w, ws[k]? = some w ∧
      out (withSlots A (vs ++ ws.take k)) (ins.prog all (vs.length + k)) = .ok w
  | [], vs, us, h => by
    simp only [exec, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl, fun k ins hk => by simp at hk⟩
  | i :: c, vs, us, h => by
    simp only [exec] at h
    split at h
    · rename_i v hv
      obtain ⟨ws, h1, h2, h3⟩ := exec_getElem c _ us h
      refine ⟨v :: ws, by simp [h1], by simp [h2], fun k ins hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨v, rfl, by simpa using hv⟩
      | succ k =>
        obtain ⟨w, hw, he⟩ := h3 k ins (by simpa using hk)
        refine ⟨w, by simpa using hw, ?_⟩
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at he
        rw [List.take_succ_cons, show vs.length + (k + 1) = vs.length + 1 + k by omega]
        exact he
    · cases h

theorem den_exec {vs : List Val} (h : exec A all code [] = .ok vs) :
    ∀ i, (den A all code i).1 = withSlots A vs (.slot i) := by
  obtain ⟨ws, h1, h2, h3⟩ := exec_getElem A all code [] vs h
  simp only [List.nil_append] at h1
  subst h1
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [den]
    cases hc : code[i]? with
    | none =>
      have : vs[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hc ⊢; omega
      simp only [withSlots, this]
    | some ins =>
      obtain ⟨w, hw, he⟩ := h3 i ins hc
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at he
      simp only [withSlots, hw]
      rw [← he]
      refine interpD_out (fun j => ?_) (fun q hq => ?_) _
      · by_cases hj : j < i
        · simp only [hj, dite_true, ih j hj, withSlots, List.getElem?_take, ite_true]
        · simp only [hj, dite_false, withSlots, List.getElem?_take, ite_false]
      · cases q <;> first | rfl | exact absurd rfl (hq _)
end client

theorem codeOf_values (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) : ∃ vs, exec A p.names (codeOf p).1 [] = .ok vs ∧
      E = valuesOf (codeOf p).2 vs ∧ EnvOk (codeOf p).2 vs := by
  obtain ⟨d, h1, h2⟩ := cPat_runs A p.names p 0 [⟨.elem, []⟩] []
  have h3 := h2 [v] v rfl rfl (fun e h => by simp at h)
  have he : exec A p.names [⟨.elem, []⟩] [] = .ok [v] := by
    simp only [exec_one, Instr.prog, out_askQ, withSlots, hv]; rfl
  rw [server_bind_eq A p v hv] at h
  change Runs A p.names d [v] (out A (bindP p.names p v [])) _ at h3
  rw [h] at h3
  obtain ⟨ws, h4, _, h5, h6⟩ := h3
  exact ⟨[v] ++ ws, by simp only [codeOf, h1, exec_append, he, ebind_ok, h4], h6, h5⟩

/-- **each.context-pattern** on the client. Let the pattern bind the element to the identifiers and
    values `E`, as BindingInitialization does (`server_bind_eq`, `parts`). Then an expression of the
    body, evaluated in the item with any cells that earlier states left, has the value that it has
    when its identifiers have the values `E`. -/
theorem client_reads (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) (c : Cache) (hc : Inv p.names (codeOf p).1 c) (e : TE) :
    (bodyC A p.names (codeOf p).1 (evalE (lookN p.names (codeOf p).2) e) c).out =
      out A (evalE (lookE p.names E) e) := by
  obtain ⟨vs, h1, rfl, h3⟩ := codeOf_values A p v E hv h
  rw [(bodyC_agrees A p.names (codeOf p).1 _ c hc).1,
    interpD_out (B := withSlots A vs) (den_exec A p.names (codeOf p).1 h1)
      (fun q hq => by cases q <;> first | rfl | exact absurd rfl (hq _))]
  exact evalE_same (withSlots_heap A vs) (look_same A p.names h3) e

/-- `client_reads` for an identifier: it reads the part of the element at its path
    (each.context-pattern). -/
theorem client_reads_part (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) (c : Cache) (hc : Inv p.names (codeOf p).1 c) (hd : p.names.Nodup)
    (j : Nat) (x : String) (π : List Step) (hj : (p.paths [] 0)[j]? = some (x, π)) :
    (bodyC A p.names (codeOf p).1 (evalE (lookN p.names (codeOf p).2) (.var x)) c).out =
      follow A p.names E π v := by
  obtain ⟨w, hw, hf⟩ := part_of A p v E hv h j x π hj
  rw [client_reads A p v E hv h c hc, hf]
  have hn := (parts A p v E hv h).1
  rw [← hn] at hd
  have key : ∀ (E : Env) (j : Nat), (E.map Prod.fst).Nodup → E[j]? = some (x, w) →
      E.lookup x = some w := by
    intro E
    induction E with
    | nil => intro j _ h; simp at h
    | cons a E ih =>
      intro j hd h
      obtain ⟨y, u⟩ := a
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; simp [h]
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        simp only [List.map_cons, List.nodup_cons] at hd
        have hx : x ≠ y := by
          rintro rfl; exact hd.1 (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? h))
        rw [List.lookup_cons, beq_eq_false_iff_ne.2 hx]
        exact ih j hd.2 h
  simp only [evalE, lookE, key E j hd hw, out_ret]

/-! ## Computations that evaluate no default value -/

/-- A computation has no note: it evaluates no default value itself
    (each.context-pattern.default-once). -/
def Quiet {α : Type} : Prog α → Prop
  | .ret _ => True
  | .throw _ => True
  | .ask _ k => ∀ v, Quiet (k v)
  | .note _ _ => False

theorem Quiet.bind {α β : Type} {f : α → Prog β} (hf : ∀ a, Quiet (f a)) : ∀ {p : Prog α}, Quiet p →
    Quiet (p >>= f)
  | .ret a, _ => hf a
  | .throw _, _ => trivial
  | .ask _ _, h => fun v => Quiet.bind hf (h v)

theorem Quiet.pure {α : Type} (a : α) : Quiet (pure a : Prog α) := trivial
theorem quiet_ask (q : Q) : Quiet (askQ q) := fun _ => trivial

theorem quiet_getP (v : Val) (k : PKey) : Quiet (getP v k) := by
  cases v <;> first | trivial | exact quiet_ask _
theorem quiet_ownP (v : Val) : Quiet (ownP v) := by
  cases v <;> first | trivial | exact quiet_ask _
theorem quiet_binop (op : String) (a b : Val) : Quiet (binop op a b) := by
  unfold binop; repeat' split
  all_goals trivial
theorem quiet_collectP {α : Type} {f : α → Prog (Option String)} (hf : ∀ a, Quiet (f a)) :
    ∀ l, Quiet (collectP f l)
  | [] => trivial
  | a :: l => Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_collectP hf l)) (hf a)
theorem quiet_jsonP : ∀ n v, Quiet (jsonP n v)
  | 0, _ => trivial
  | n + 1, v => by
    simp only [jsonP]
    refine Quiet.bind (fun c => ?_) (quiet_ownP v)
    cases c
    case obj ps =>
      exact Quiet.bind (fun _ => Quiet.pure _)
        (quiet_collectP (fun e => Quiet.bind (fun _ => Quiet.pure _) (quiet_jsonP n e.2)) ps)
    case arr xs =>
      exact Quiet.bind (fun _ => Quiet.pure _)
        (quiet_collectP (fun e => Quiet.bind (fun _ => Quiet.pure _) (quiet_jsonP n e)) xs)
    all_goals trivial

section
variable {look : String → Prog Val} (hl : ∀ x, Quiet (look x))
include hl
mutual
/-- An expression of the body evaluates no default value itself (each.context-pattern.default-once). -/
theorem quiet_evalE : ∀ e : TE, Quiet (evalE look e)
  | .lit _ => trivial
  | .var x => by simp only [evalE]; exact hl x
  | .arr es => by simp only [evalE]; exact Quiet.bind (fun _ => Quiet.pure _) (quiet_evalL es)
  | .obj kvs => by simp only [evalE]; exact Quiet.bind (fun _ => Quiet.pure _) (quiet_evalPs kvs)
  | .mem e k opt => by
    simp only [evalE]
    refine Quiet.bind (fun v => ?_) (quiet_evalE e)
    split
    · trivial
    · exact quiet_getP _ _
  | .idx e i => by
    simp only [evalE]
    exact Quiet.bind (fun v => Quiet.bind (fun k => quiet_getP _ _) (quiet_evalE i)) (quiet_evalE e)
  | .un op e => by
    simp only [evalE]
    refine Quiet.bind (fun v => ?_) (quiet_evalE e)
    split
    · trivial
    · split <;> trivial
  | .bin op a b => by
    simp only [evalE]
    refine Quiet.bind (fun x => ?_) (quiet_evalE a)
    split
    · split
      · exact quiet_evalE b
      · trivial
    · split
      · split
        · trivial
        · exact quiet_evalE b
      · split
        · split
          · exact quiet_evalE b
          · trivial
        · exact Quiet.bind (fun y => quiet_binop _ _ _) (quiet_evalE b)
  | .cond c a b => by
    simp only [evalE]
    refine Quiet.bind (fun x => ?_) (quiet_evalE c)
    split
    · exact quiet_evalE a
    · exact quiet_evalE b
  | .call f args => by
    simp only [evalE]
    refine Quiet.bind (fun vs => ?_) (quiet_evalL args)
    split
    · exact Quiet.bind (fun _ => Quiet.pure _) (quiet_jsonP _ _)
    · trivial
theorem quiet_evalL : ∀ es : List TE, Quiet (evalL look es)
  | [] => trivial
  | e :: es => by
    simp only [evalL]
    exact Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_evalL es)) (quiet_evalE e)
theorem quiet_evalPs : ∀ es : List (String × TE), Quiet (evalPs look es)
  | [] => trivial
  | (k, e) :: es => by
    simp only [evalPs]
    exact Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_evalPs es)) (quiet_evalE e)
end
end

theorem quiet_lookN (all : List String) (env : Names) (x : String) : Quiet (lookN all env x) := by
  simp only [lookN]; repeat' split
  all_goals exact quiet_ask _

theorem quiet_krefP (k : KRef) : Quiet (krefP k) := by
  cases k with
  | lit k => trivial
  | slot j => exact Quiet.bind (fun _ => Quiet.pure _) (quiet_ask _)

theorem quiet_krefsP : ∀ ks, Quiet (krefsP ks)
  | [] => trivial
  | k :: ks => Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_krefsP ks)) (quiet_krefP k)

theorem quiet_coerceP (v : Val) : Quiet (coerceP v) := by unfold coerceP; split <;> trivial
theorem quiet_listP (v : Val) : Quiet (listP v) := by
  simp only [listP]; refine Quiet.bind (fun c => ?_) (quiet_ownP v); split <;> trivial

/-- Whether a value is undefined (each.context-pattern). -/
def isUndef : Val → Bool
  | .undef => true
  | _ => false

theorem isUndef_eq {v : Val} (h : isUndef v = true) : v = .undef := by
  cases v <;> first | rfl | cases h

/-- Only a default value has a note (each.context-pattern.default-once): a step that is not one has
    none, and the note of a default value, for an undefined operand, is that of its own step. -/
theorem prog_shape (all : List String) (i : Nat) (ins : Instr) :
    (ins.keeps = false → Quiet (ins.prog all i)) ∧
    (ins.keeps = true → ∃ s e, ins.op = .dflt s e ∧ ∃ m, Quiet m ∧
      ins.prog all i = .ask (.slot s) (fun v => if isUndef v then .note i m else .ret v)) := by
  obtain ⟨op, env⟩ := ins
  cases op
  case dflt s e =>
    refine ⟨fun h => by simp [Instr.keeps] at h, fun _ => ⟨s, e, rfl, evalE (lookN all env) e,
      quiet_evalE (quiet_lookN all env) e, ?_⟩⟩
    simp only [Instr.prog, askQ, bind_eq, Prog.bind]
    congr 1; funext v
    cases v <;> rfl
  case elem => exact ⟨fun _ => quiet_ask _, fun h => by cases h⟩
  case key e =>
    exact ⟨fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_evalE (quiet_lookN all env) e), fun h => by cases h⟩
  case coerce s => exact ⟨fun _ => Quiet.bind (fun _ => quiet_coerceP _) (quiet_ask _), fun h => by cases h⟩
  case get s k =>
    exact ⟨fun _ => Quiet.bind (fun _ => Quiet.bind (fun _ => quiet_getP _ _) (quiet_ask _)) (quiet_krefP k),
      fun h => by cases h⟩
  case rest s ks =>
    exact ⟨fun _ => Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_ownP _))
      (quiet_ask _)) (quiet_krefsP ks), fun h => by cases h⟩
  case list s => exact ⟨fun _ => Quiet.bind (fun _ => quiet_listP _) (quiet_ask _), fun h => by cases h⟩
  case «at» s n => exact ⟨fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_ask _), fun h => by cases h⟩
  case drop s n => exact ⟨fun _ => Quiet.bind (fun _ => Quiet.pure _) (quiet_ask _), fun h => by cases h⟩

/-! ## Each default value is evaluated at most once -/

section once
variable (all : List String) (code : Code)

/-- The default values that a computation of the body evaluates are those of the steps that it asks
    for, and what holds for each of those holds for all (each.context-pattern.default-once). -/
theorem interpC_log (A : Answers) {sl : Nat → Cache → Res} {P : Nat → Prop}
    (h : ∀ j c, Inv all code c → Inv all code (sl j c).cache ∧ ∀ n ∈ (sl j c).log, P n) :
    ∀ (m : Prog Val) (c : Cache), Quiet m → Inv all code c → ∀ n ∈ (interpC A sl m c).log, P n
  | .ret _, _, _, _, n, hn => by simp [interpC] at hn
  | .throw _, _, _, _, n, hn => by simp [interpC] at hn
  | .ask q k, c, hq, hc, n, hn => by
    cases q
    case slot j =>
      simp only [interpC] at hn
      cases ho : (sl j c).out with
      | error e => rw [ho] at hn; exact (h j c hc).2 n hn
      | ok v =>
        rw [ho] at hn
        simp only [List.mem_append] at hn
        rcases hn with hn | hn
        · exact (h j c hc).2 n hn
        · exact interpC_log A h (k v) _ (hq v) (h j c hc).1 n hn
    all_goals
      simp only [interpC] at hn
      split at hn
      · simp at hn
      · exact interpC_log A h (k _) _ (hq _) hc n hn

/-- The default values that the evaluation of step `i` evaluates are of steps up to `i`, and the
    operand of each is undefined (each.context-pattern.default-once). -/
theorem slotC_log (A : Answers) : ∀ (i : Nat) (c : Cache), Inv all code c → ∀ n ∈ (slotC A all code i c).log,
    n ≤ i ∧ ∃ s e env, code[n]? = some ⟨.dflt s e, env⟩ ∧ (den A all code s).1 = .ok .undef := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro c hc
    let P := fun n => n < i ∧ ∃ s e env, code[n]? = some ⟨.dflt s e, env⟩ ∧
      (den A all code s).1 = .ok .undef
    have hsl : ∀ j c, Inv all code c →
        Inv all code (if j < i then slotC A all code j c else ⟨.error noSlot, [], c, []⟩).cache ∧
        ∀ n ∈ (if j < i then slotC A all code j c else ⟨.error noSlot, [], c, []⟩).log, P n := by
      intro j c hc
      by_cases hj : j < i
      · simp only [hj, ite_true]
        exact ⟨(slotC_agrees A all code j c hc).2.2, fun n hn =>
          ⟨Nat.lt_of_le_of_lt (ih j hj c hc n hn).1 hj, (ih j hj c hc n hn).2⟩⟩
      · simp only [hj, ite_false]; exact ⟨hc, fun n hn => by simp at hn⟩
    have hrun : ∀ ins, code[i]? = some ins → ∀ n ∈ (runSlot A all code i ins c).log,
        n ≤ i ∧ ∃ s e env, code[n]? = some ⟨.dflt s e, env⟩ ∧ (den A all code s).1 = .ok .undef := by
      intro ins hi n hn
      cases hk : ins.keeps with
      | false =>
        have := interpC_log all code A hsl _ c ((prog_shape all i ins).1 hk) hc n hn
        exact ⟨Nat.le_of_lt this.1, this.2⟩
      | true =>
        obtain ⟨s, e, ho, m, hm, hp⟩ := (prog_shape all i ins).2 hk
        simp only [runSlot, hp, interpC] at hn
        have hs := hsl s c hc
        cases hr : (if s < i then slotC A all code s c else ⟨.error noSlot, [], c, []⟩ : Res).out with
        | error e' => rw [hr] at hn; have := hs.2 n hn; exact ⟨Nat.le_of_lt this.1, this.2⟩
        | ok v =>
          rw [hr] at hn
          simp only [List.mem_append] at hn
          rcases hn with hn | hn
          · have := hs.2 n hn; exact ⟨Nat.le_of_lt this.1, this.2⟩
          · by_cases hv : isUndef v = true
            · obtain rfl := isUndef_eq hv
              simp only [isUndef, ite_true, interpC, List.mem_cons] at hn
              rcases hn with rfl | hn
              · refine ⟨Nat.le_refl _, s, e, ins.env, by rw [hi, ← ho], ?_⟩
                by_cases hsi : s < n
                · simp only [hsi, ite_true] at hr
                  rw [← (slotC_agrees A all code s c hc).1]; exact hr
                · simp only [hsi, ite_false] at hr; cases hr
              · have := interpC_log all code A hsl m _ hm hs.1 n hn
                exact ⟨Nat.le_of_lt this.1, this.2⟩
            · simp [hv, interpC] at hn
    rcases slotC_cases A all code i c with ⟨_, h⟩ | ⟨ins, hi, h⟩
    · rw [h]; intro n hn; simp at hn
    · rcases h with ⟨_, h⟩ | ⟨cell, _, _, _, h⟩ | ⟨_, _, ⟨e, _, h⟩ | ⟨v, _, h⟩⟩
      · rw [h]; exact hrun ins hi
      · rw [h]; intro n hn; simp at hn
      · rw [h]; exact hrun ins hi
      · rw [h]; exact hrun ins hi

variable (i : Nat) (S : Answers → Prop)

/-- The cell of step `i` is valid in all the states `S`. -/
def Kept (c : Cache) : Prop := ∃ cell, c.lookup i = some cell ∧ ∀ A, S A → Same A cell.reads

/-- An evaluation that leads from the cells `c` to `c'` evaluates default value `i` at most once, not
    at all when its cell is valid, and leaves a valid cell when it has evaluated it, unless it
    throws (each.context-pattern.default-once). -/
def Once (c c' : Cache) (log : List Nat) (ok : Prop) : Prop :=
  (Kept i S c → Kept i S c' ∧ log.count i = 0) ∧ log.count i ≤ 1 ∧
    (ok → log.count i = 1 → Kept i S c')

theorem Once.same (c : Cache) (ok : Prop) : Once i S c c [] ok :=
  ⟨fun h => ⟨h, rfl⟩, by simp, fun _ h => by simp at h⟩

theorem Once.trans {c c1 c2 : Cache} {l1 l2 : List Nat} {ok : Prop} (h1 : Once i S c c1 l1 True)
    (h2 : Once i S c1 c2 l2 ok) : Once i S c c2 (l1 ++ l2) ok := by
  obtain ⟨a1, b1, d1⟩ := h1
  obtain ⟨a2, b2, d2⟩ := h2
  simp only [Once, List.count_append]
  refine ⟨fun h => ?_, ?_, fun ho h => ?_⟩
  · obtain ⟨k1, n1⟩ := a1 h
    obtain ⟨k2, n2⟩ := a2 k1
    exact ⟨k2, by omega⟩
  · by_cases h : l1.count i = 1
    · have := (a2 (d1 trivial h)).2; omega
    · omega
  · by_cases h' : l1.count i = 1
    · exact (a2 (d1 trivial h')).1
    · exact d2 ho (by omega)

theorem interpC_once (A : Answers) {sl : Nat → Cache → Res}
    (h : ∀ j c, Inv all code c → Inv all code (sl j c).cache ∧
      Once i S c (sl j c).cache (sl j c).log (∃ v, (sl j c).out = .ok v)) :
    ∀ (m : Prog Val) (c : Cache), Quiet m → Inv all code c →
      Once i S c (interpC A sl m c).cache (interpC A sl m c).log (∃ v, (interpC A sl m c).out = .ok v)
  | .ret _, c, _, _ => Once.same i S c _
  | .throw _, c, _, _ => Once.same i S c _
  | .ask q k, c, hq, hc => by
    cases q
    case slot j =>
      obtain ⟨h1, h2⟩ := h j c hc
      simp only [interpC]
      cases ho : (sl j c).out with
      | error e => rw [ho] at h2; exact ⟨h2.1, h2.2.1, fun ⟨v, hv⟩ => by cases hv⟩
      | ok v =>
        have h2' : Once i S c (sl j c).cache (sl j c).log True :=
          ⟨h2.1, h2.2.1, fun _ => h2.2.2 ⟨v, ho⟩⟩
        exact Once.trans i S h2' (interpC_once A h (k v) _ (hq v) h1)
    all_goals
      simp only [interpC]
      split
      · exact Once.same i S c _
      · exact interpC_once A h (k _) _ (hq _) hc

/-- `Once` for the evaluation of a step, in a state `A` of the class `S` of states in which the
    answers that default value `i` depends on are the same (each.context-pattern.default-once). -/
theorem slotC_once (hS : ∀ A A' v, S A → S A' → (den A all code i).1 = .ok v →
    Same A' (den A all code i).2) (A : Answers) (hA : S A) : ∀ (j : Nat) (c : Cache), Inv all code c →
    Once i S c (slotC A all code j c).cache (slotC A all code j c).log
      (∃ v, (slotC A all code j c).out = .ok v) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro c hc
    have hsl : ∀ k c, Inv all code c →
        Inv all code (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩).cache ∧
        Once i S c (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩).cache
          (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩).log
          (∃ v, (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩ : Res).out = .ok v) := by
      intro k c hc
      by_cases hk : k < j
      · simp only [hk, ite_true]; exact ⟨(slotC_agrees A all code k c hc).2.2, ih k hk c hc⟩
      · simp only [hk, ite_false]; exact ⟨hc, Once.same i S c _⟩
    rcases slotC_cases A all code j c with ⟨_, h⟩ | ⟨ins, hi, h⟩
    · rw [h]; exact Once.same i S c _
    · rcases h with ⟨hk, h⟩ | ⟨cell, _, _, _, h⟩ | ⟨hk, hno, h⟩
      · rw [h]; exact interpC_once all code i S A hsl _ c ((prog_shape all j ins).1 hk) hc
      · rw [h]; exact Once.same i S c _
      · by_cases hji : j = i
        · -- the default value itself
          subst hji
          have hnk : ¬ Kept j S c := fun ⟨cell, hl, hs⟩ => hno cell hl (hs A hA)
          have hcount : (runSlot A all code j ins c).log.count j ≤ 1 := by
            obtain ⟨s, e, _, m, hm, hp⟩ := (prog_shape all j ins).2 hk
            have hlt : ∀ k c, Inv all code c →
                Inv all code (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩).cache ∧
                ∀ n ∈ (if k < j then slotC A all code k c else ⟨.error noSlot, [], c, []⟩).log, n ≠ j := by
              intro k c hc
              refine ⟨(hsl k c hc).1, fun n hn => ?_⟩
              by_cases hk : k < j
              · simp only [hk, ite_true] at hn
                have := (slotC_log all code A k c hc n hn).1; omega
              · simp only [hk, ite_false] at hn; simp at hn
            have h0 : ∀ l : List Nat, (∀ n ∈ l, n ≠ j) → l.count j = 0 := fun l hl =>
              List.count_eq_zero.2 fun hm => hl j hm rfl
            simp only [runSlot, hp, interpC]
            obtain ⟨g1, g2⟩ := hlt s c hc
            split
            · simp only [h0 _ g2]; omega
            · rename_i v hv
              simp only [List.count_append, h0 _ g2]
              split
              · simp only [interpC, List.count_cons_self,
                  h0 _ (interpC_log all code A hlt m _ hm g1)]; omega
              · simp [interpC]
          have hr : (slotC A all code j c).log = (runSlot A all code j ins c).log := by
            rcases h with ⟨e, _, h⟩ | ⟨v, _, h⟩ <;> rw [h]
          refine ⟨fun h => absurd h hnk, by rw [hr]; exact hcount, fun ⟨v, hv⟩ _ => ?_⟩
          obtain ⟨g1, g2, _⟩ := slotC_agrees A all code j c hc
          rcases h with ⟨e, he, h⟩ | ⟨w, hw, h⟩
          · rw [h, he] at hv; cases hv
          · refine ⟨⟨w, (runSlot A all code j ins c).reads⟩, by rw [h]; exact lookup_cons_self _ _ _, ?_⟩
            intro A' hA'
            have : (slotC A all code j c).reads = (runSlot A all code j ins c).reads := by rw [h]
            simp only
            rw [← this, g2]
            exact hS A A' v hA hA' (by rw [← g1]; exact hv)
        · -- another default value
          have key : Once i S c (runSlot A all code j ins c).cache (runSlot A all code j ins c).log
              (∃ v, (runSlot A all code j ins c).out = .ok v) := by
            obtain ⟨s, e, _, m, hm, hp⟩ := (prog_shape all j ins).2 hk
            simp only [runSlot, hp, interpC]
            obtain ⟨g1, g2⟩ := hsl s c hc
            split
            · exact ⟨g2.1, g2.2.1, fun ⟨v, hv⟩ => by cases hv⟩
            · rename_i v hv
              have g2' := (⟨g2.1, g2.2.1, fun _ => g2.2.2 ⟨v, hv⟩⟩ : Once i S c _ _ True)
              refine Once.trans i S g2' ?_
              cases isUndef v with
              | false =>
                simp only [Bool.false_eq_true, ite_false, interpC]
                exact Once.same i S _ _
              | true =>
                have := interpC_once all code i S A hsl m _ hm g1
                simp only [ite_true, interpC, Once, List.count_cons, beq_iff_eq, hji, ite_false,
                  Nat.add_zero]
                exact this
          rcases h with ⟨e, _, h⟩ | ⟨v, hv, h⟩
          · rw [h]; exact key
          · rw [h]
            have hkept : ∀ cell, Kept i S ((j, cell) :: (runSlot A all code j ins c).cache) ↔
                Kept i S (runSlot A all code j ins c).cache := by
              intro cell; simp only [Kept, lookup_cons_ne (Ne.symm hji)]
            simp only [Once, hkept]
            exact key

/-- `Once` for a list of computations that run one after the other until one throws
    (each.context-pattern.default-once). -/
theorem runAll_once (hS : ∀ A A' v, S A → S A' → (den A all code i).1 = .ok v →
    Same A' (den A all code i).2) (A : Answers) (hA : S A) : ∀ (ms : List (Prog Val)) (c : Cache),
    (∀ m ∈ ms, Quiet m) → Inv all code c →
    Inv all code (runAll A all code ms c).2.1 ∧
    Once i S c (runAll A all code ms c).2.1 (runAll A all code ms c).2.2
      (∃ vs, (runAll A all code ms c).1 = .ok vs)
  | [], c, _, hc => ⟨hc, Once.same i S c _⟩
  | m :: ms, c, hq, hc => by
    have h1 := interpC_once all code i S A
      (fun j c hc => ⟨(slotC_agrees A all code j c hc).2.2, slotC_once all code i S hS A hA j c hc⟩)
      m c (hq m (by simp)) hc
    have h2 := (bodyC_agrees A all code m c hc).2.2
    simp only [runAll]
    simp only [bodyC] at h2 ⊢
    cases ho : (interpC A (slotC A all code) m c).out with
    | error e => exact ⟨h2, h1.1, h1.2.1, fun ⟨v, hv⟩ => by cases hv⟩
    | ok v =>
      obtain ⟨g1, g2⟩ := runAll_once hS A hA ms _ (fun m hm => hq m (by simp [hm])) h2
      refine ⟨g1, Once.trans i S ⟨h1.1, h1.2.1, fun _ => h1.2.2 ⟨v, ho⟩⟩ ⟨g2.1, g2.2.1, ?_⟩⟩
      rintro ⟨vs, hvs⟩
      refine g2.2.2 ?_
      cases hr : (runAll A all code ms (interpC A (slotC A all code) m c).cache).1 with
      | error e => rw [hr] at hvs; cases hvs
      | ok ws => exact ⟨ws, rfl⟩
end once

/-! ## The runs of an item -/

/-- The runs of an item, one after the other until one throws: in each, the state, whether the item
    is created in it in development mode, and the item with the element and the position that it has
    in this run (sec-createeachblock step 3.d.v). `c` are the cells that the item has. The result
    is the default values evaluated in all of them. -/
def Block.history (b : Block) (l : Late) : List (World × Bool × Val × Nat) → Val → Cache → List Nat
  | [], _, _ => []
  | (W, touch, x, i) :: rest, k, c =>
    let r := b.runItem W l touch ⟨k, x, i, c⟩
    r.2.2 ++ match r.1 with
      | .ok _ => b.history l rest k r.2.1.cache
      | .error _ => []

theorem quiet_work (b : Block) (touch : Bool) : ∀ m ∈ b.work (codeOf b.pat).2 touch, Quiet m := by
  intro m hm
  simp only [Block.work, List.mem_append, List.mem_map] at hm
  rcases hm with hm | ⟨e, _, rfl⟩
  · split at hm
    · simp only [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; exact quiet_ask _
    · simp at hm
  · exact quiet_evalE (quiet_lookN _ _) e

/-- **each.context-pattern.default-once** on the client, in development mode (`touch`) and in
    production mode. Take any sequence of runs of an item, from its creation, with any number of
    reads of its identifiers in the body and in `bind:` directives. If the answers that the default
    value of step `n` depends on (the element, and the properties and variables that were read to
    evaluate it) are the same in all these runs, then it is evaluated at most once. Other state may
    change between the runs, and so may the position of the item. -/
theorem default_once (b : Block) (l : Late) (runs : List (World × Bool × Val × Nat)) (k : Val) (n : Nat)
    (hS : ∀ r ∈ runs, ∀ r' ∈ runs, ∀ v,
      (den (b.answers r.1 l ⟨k, r.2.2.1, r.2.2.2, []⟩) b.pat.names (codeOf b.pat).1 n).1 = .ok v →
      Same (b.answers r'.1 l ⟨k, r'.2.2.1, r'.2.2.2, []⟩)
        (den (b.answers r.1 l ⟨k, r.2.2.1, r.2.2.2, []⟩) b.pat.names (codeOf b.pat).1 n).2) :
    (b.history l runs k []).count n ≤ 1 := by
  let S : Answers → Prop := fun A => ∃ r ∈ runs, A = b.answers r.1 l ⟨k, r.2.2.1, r.2.2.2, []⟩
  have hS' : ∀ A A' v, S A → S A' → (den A b.pat.names (codeOf b.pat).1 n).1 = .ok v →
      Same A' (den A b.pat.names (codeOf b.pat).1 n).2 := by
    rintro _ _ v ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩ hv; exact hS r hr r' hr' v hv
  have key : ∀ (rs : List (World × Bool × Val × Nat)), (∀ r ∈ rs, r ∈ runs) → ∀ c : Cache,
      Inv b.pat.names (codeOf b.pat).1 c → ∃ c', Once n S c c' (b.history l rs k c) False := by
    intro rs
    induction rs with
    | nil => intro _ c _; exact ⟨c, Once.same n S c _⟩
    | cons r rs ih =>
      intro hr c hc
      obtain ⟨W, touch, x, i⟩ := r
      have hA : S (b.answers W l ⟨k, x, i, c⟩) := ⟨_, hr _ List.mem_cons_self, rfl⟩
      obtain ⟨g1, g2⟩ := runAll_once b.pat.names (codeOf b.pat).1 n S hS' _ hA
        (b.work (codeOf b.pat).2 touch) c (quiet_work b touch) hc
      simp only [Block.history, Block.runItem]
      cases ho : (runAll (b.answers W l ⟨k, x, i, c⟩) b.pat.names (codeOf b.pat).1
          (b.work (codeOf b.pat).2 touch) c).1 with
      | error e => exact ⟨_, by simpa [Except.map] using ⟨g2.1, g2.2.1, fun h => h.elim⟩⟩
      | ok vs =>
        obtain ⟨c', h'⟩ := ih (fun r h => hr r (by simp [h])) _ g1
        exact ⟨c', Once.trans n S ⟨g2.1, g2.2.1, fun _ => g2.2.2 ⟨vs, ho⟩⟩ h'⟩
  obtain ⟨c', h⟩ := key runs (fun _ h => h) [] (Inv.nil _ _)
  exact h.2.1

/-- `default_once` when nothing changes between the runs: the item is bound to one element value, and
    its identifiers are read any number of times (each.context-pattern.default-once). -/
theorem default_once_same (b : Block) (l : Late) (W : World) (x k : Val) (i n : Nat) (touches : List Bool) :
    (b.history l (touches.map (fun t => (W, t, x, i))) k []).count n ≤ 1 := by
  refine default_once b l _ k n ?_
  rintro r hr r' hr' v hv
  simp only [List.mem_map] at hr hr'
  obtain ⟨_, _, rfl⟩ := hr
  obtain ⟨_, _, rfl⟩ := hr'
  simp only at hv ⊢
  -- every answer that a result depends on is an answer of the state
  have hi : ∀ (A : Answers) (sl : Nat → Den), (∀ j, Same A (sl j).2) → ∀ m, Same A (interpD A sl m).2 := by
    intro A sl hs m
    induction m with
    | ret _ => intro q v h; simp [interpD] at h
    | throw _ => intro q v h; simp [interpD] at h
    | note _ k ih => exact ih
    | ask q k ih =>
      cases q
      case slot j =>
        simp only [interpD]
        split
        · exact hs j
        · intro q v h
          simp only [List.mem_append] at h
          rcases h with h | h
          · exact hs j q v h
          · exact ih _ q v h
      all_goals
        simp only [interpD]
        split
        · intro q v h; simp at h
        · rename_i w hw
          intro q v h
          simp only [List.mem_cons] at h
          rcases h with h | h
          · cases h; exact hw
          · exact ih _ q v h
  have hd : ∀ (A : Answers) (all : List String) (code : Code) (i : Nat), Same A (den A all code i).2 := by
    intro A all code i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      rw [den]
      split
      · intro q v h; simp at h
      · refine hi A _ (fun j => ?_) _
        by_cases hj : j < i
        · simp only [hj, dite_true]; exact ih j hj
        · simp only [hj, dite_false]; intro q v h; simp at h
  exact hd _ _ _ _

/-- A default value is evaluated only for an undefined part (each.context-pattern.default-once,
    each.context-pattern): if a run of an item evaluates the default value of step `n`, then the
    operand of this step is undefined. -/
theorem default_only_undefined (A : Answers) (all : List String) (code : Code) : ∀ (ms : List (Prog Val))
    (c : Cache), (∀ m ∈ ms, Quiet m) → Inv all code c → ∀ n ∈ (runAll A all code ms c).2.2,
    ∃ s e env, code[n]? = some ⟨.dflt s e, env⟩ ∧ (den A all code s).1 = .ok .undef
  | [], _, _, _, n, hn => by simp [runAll] at hn
  | m :: ms, c, hq, hc, n, hn => by
    have h1 := interpC_log all code A (P := fun n => ∃ s e env, code[n]? = some ⟨.dflt s e, env⟩ ∧
        (den A all code s).1 = .ok .undef)
      (fun j c hc => ⟨(slotC_agrees A all code j c hc).2.2, fun n hn => (slotC_log all code A j c hc n hn).2⟩)
      m c (hq m (by simp)) hc
    simp only [runAll] at hn
    split at hn
    · exact h1 n hn
    · simp only [List.mem_append] at hn
      rcases hn with hn | hn
      · exact h1 n hn
      · exact default_only_undefined A all code ms _ (fun m hm => hq m (by simp [hm]))
          (bodyC_agrees A all code m c hc).2.2 n hn

/-! ## Server rendering -/

theorem quiet_notes {α : Type} (A : Answers) : ∀ m : Prog α, Quiet m → notes A m = []
  | .ret _, _ => rfl
  | .throw _, _ => rfl
  | .ask q k, h => by
    simp only [notes]; split
    · exact quiet_notes A _ (h _)
    · rfl

theorem prog_notes (A : Answers) (all : List String) (i : Nat) (ins : Instr) :
    notes A (ins.prog all i) = [] ∨ notes A (ins.prog all i) = [i] := by
  cases hk : ins.keeps with
  | false => exact .inl (quiet_notes A _ ((prog_shape all i ins).1 hk))
  | true =>
    obtain ⟨s, e, _, m, hm, hp⟩ := (prog_shape all i ins).2 hk
    simp only [hp, notes]
    split
    · split
      · exact .inr (by simp only [notes, quiet_notes A m hm])
      · exact .inl rfl
    · exact .inl rfl

theorem execNotes_ge (A : Answers) (all : List String) : ∀ (c : Code) (vs : List Val),
    ∀ n ∈ execNotes A all c vs, vs.length ≤ n
  | [], _, n, h => by simp [execNotes] at h
  | ins :: c, vs, n, h => by
    simp only [execNotes, List.mem_append] at h
    rcases h with h | h
    · rcases prog_notes (withSlots A vs) all vs.length ins with h' | h' <;> rw [h'] at h <;> simp at h
      omega
    · split at h
      · have := execNotes_ge A all c _ n h
        simp only [List.length_append, List.length_singleton] at this; omega
      · simp at h

/-- **each.context-pattern.default-once** during server rendering: the binding of the pattern to an
    element evaluates each default value at most once. An expression of the body then evaluates none:
    its identifiers have values (`quiet_evalE`, `quiet_notes`). -/
theorem server_once (A : Answers) (p : Pat) (n : Nat) : (serverNotes A p).count n ≤ 1 := by
  have key : ∀ (c : Code) (vs : List Val), (execNotes A p.names c vs).count n ≤ 1 := by
    intro c
    induction c with
    | nil => intro vs; simp [execNotes]
    | cons ins c ih =>
      intro vs
      simp only [execNotes, List.count_append]
      rcases prog_notes (withSlots A vs) p.names vs.length ins with h | h <;> rw [h]
      · simp only [List.count_nil, Nat.zero_add]
        split
        · exact ih _
        · simp
      · by_cases hn : n = vs.length
        · have : ∀ v, (execNotes A p.names c (vs ++ [v])).count n = 0 := by
            intro v
            refine List.count_eq_zero.2 fun hm => ?_
            have := execNotes_ge A p.names c _ n hm
            simp only [List.length_append, List.length_singleton] at this; omega
          split
          · rw [this]; subst hn; simp
          · subst hn; simp
        · have h0 : [vs.length].count n = 0 := by
            simp [Ne.symm hn]
          rw [h0, Nat.zero_add]
          split
          · exact ih _
          · simp
  exact key _ _

/-! ## Identifiers that are not initialized, on the client -/

/-- The answers with which step `i` of a pattern is evaluated on the client: the earlier steps have
    their values (each.context-pattern.tdz). -/
def before (A : Answers) (all : List String) (code : Code) (i : Nat) : Answers
  | .slot j => if j < i then (den A all code j).1 else .error noSlot
  | q => A q

theorem den_eq (A : Answers) (all : List String) (code : Code) (i : Nat) (ins : Instr)
    (h : code[i]? = some ins) : (den A all code i).1 = out (before A all code i) (ins.prog all i) := by
  rw [den, h]
  refine interpD_out (fun j => ?_) (fun q hq => ?_) _
  · by_cases hj : j < i <;> simp [before, hj]
  · cases q <;> first | rfl | exact absurd rfl (hq _)

/-- The answers `A` with the values `L` for identifiers that are not initialized
    (each.context-pattern.tdz). -/
def leniently (A : Answers) (L : String → Val) : Answers
  | .late x => .ok (L x)
  | q => A q

/-- **each.context-pattern.tdz** on the client in development mode, at the creation of an item and at
    every later run, whatever its cells hold. When the default value `e` of step `i` is evaluated,
    because its operand is undefined, and the evaluation reads an identifier that is declared later,
    the evaluation throws a ReferenceError. -/
theorem client_tdz (A : Answers) (hA : ∀ x, A (.late x) = .error referenceError) (all : List String)
    (code : Code) (L : String → Val) (i s : Nat) (e : TE) (env : Names)
    (hi : code[i]? = some ⟨.dflt s e, env⟩) (hs : before A all code i (.slot s) = .ok .undef)
    (hx : ∃ x, .late x ∈ asks (leniently (before A all code i) L) (evalE (lookN all env) e))
    (c : Cache) (hc : Inv all code c) : (slotC A all code i c).out = .error referenceError := by
  rw [(slotC_agrees A all code i c hc).1, den_eq A all code i _ hi]
  simp only [Instr.prog, out_bind, out_askQ, hs, ebind_ok, out]
  have h : strictly (leniently (before A all code i) L) = before A all code i := by
    funext q; cases q <;> first | rfl | exact (hA _).symm
  rw [← h]
  exact (out_strictly _ _).1 hx

/-- In development mode an item evaluates every identifier of the pattern when it is created: if one
    of them throws, also one that the body does not read, then so does the item
    (each.context-pattern.tdz). -/
theorem dev_detects (b : Block) (W : World) (l : Late) (it : Item)
    (hc : Inv b.pat.names (codeOf b.pat).1 it.cache) (x : String) (j : Nat) (e : Val)
    (hj : (x, j) ∈ (codeOf b.pat).2)
    (h : (den (b.answers W l it) b.pat.names (codeOf b.pat).1 j).1 = .error e) :
    ∃ e', (b.runItem W l true it).1 = .error e' := by
  have key : ∀ (ms : List (Prog Val)) (c : Cache), Inv b.pat.names (codeOf b.pat).1 c →
      askQ (.slot j) ∈ ms → ∃ e', (runAll (b.answers W l it) b.pat.names (codeOf b.pat).1 ms c).1 = .error e' := by
    intro ms
    induction ms with
    | nil => intro c _ hm; simp at hm
    | cons m ms ih =>
      intro c hc hm
      obtain ⟨h1, -, h3⟩ := bodyC_agrees (b.answers W l it) b.pat.names (codeOf b.pat).1 m c hc
      simp only [runAll]
      cases ho : (bodyC (b.answers W l it) b.pat.names (codeOf b.pat).1 m c).out with
      | error e' => exact ⟨e', rfl⟩
      | ok v =>
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · rw [ho] at h1; simp only [askQ, interpD, h] at h1; cases h1
        · obtain ⟨e', he⟩ := ih _ h3 hm
          exact ⟨e', by simp only [he]; rfl⟩
  obtain ⟨e', he⟩ := key (b.work (codeOf b.pat).2 true) it.cache hc (by
    simp only [Block.work, ite_true, List.mem_append, List.mem_map]
    exact .inl ⟨_, hj, rfl⟩)
  exact ⟨e', by simp only [Block.runItem, he]; rfl⟩

end SvelteRender.Pkg09ControlFlow06
