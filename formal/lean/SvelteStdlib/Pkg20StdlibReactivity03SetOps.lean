/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: the seven set methods with an argument
  (sec-svelteset-read-methods). `runOp` follows the steps of ECMA-262 with every reactive read of the
  argument; `native` is the result without the steps; `SetFacts` says what it is as a set. The
  requirements are theorems about every program: what the methods return, and that a reaction which
  called one of them runs again when an element of the receiver is added or deleted.
-/
import SvelteStdlib.Pkg20StdlibReactivity03Proofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03

/-! ### Distinct values of a list -/

theorem mem_nub {l : List Val} {k : Val} : k ∈ nub l ↔ k ∈ l := by
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    by_cases h : k = a
    · subst h; simp [nub]
    · simp [nub, h, ih]

theorem nub_nodup (l : List Val) : (nub l).Nodup := by
  induction l with
  | nil => simp [nub]
  | cons a l ih => simp only [nub, List.nodup_cons]; exact ⟨by simp, ih.filter _⟩

theorem nub_snoc (l : List Val) (k : Val) : nub (l ++ [k]) = push (nub l) k := by
  induction l with
  | nil => simp [nub, push]
  | cons a l ih =>
    by_cases h : k = a
    · subst h
      have : nub (k :: l ++ [k]) = k :: (push (nub l) k).filter (· ≠ k) := by simp [nub, ih]
      rw [this]; unfold push
      split <;> simp [nub, List.filter_append]
    · have : nub (a :: l ++ [k]) = a :: (push (nub l) k).filter (· ≠ a) := by simp [nub, ih]
      rw [this]; unfold push
      by_cases hk : k ∈ nub l <;> simp [nub, hk, h, List.filter_append]

theorem foldl_inv {α β : Type} (f : β → α → β) (g : List α → β) (hs : ∀ p k, f (g p) k = g (p ++ [k])) :
    ∀ ks p, ks.foldl f (g p) = g (p ++ ks) := by
  intro ks
  induction ks with
  | nil => simp
  | cons k ks ih => intro p; rw [List.foldl_cons, hs, ih]; simp

theorem push_append {O : List Val} {k : Val} (h : k ∉ O) (r : List Val) : push (O ++ r) k = O ++ push r k := by
  unfold push
  by_cases h' : k ∈ r <;> simp [h, h', List.append_assoc]

theorem filter_tt (O : List Val) : O.filter (fun _ => true) = O := List.filter_eq_self.mpr fun _ _ => rfl

theorem union_eq (O ks : List Val) : ks.foldl push O = O ++ nub (ks.filter fun k => decide (k ∉ O)) := by
  have := foldl_inv push (fun p => O ++ nub (p.filter fun k => decide (k ∉ O))) (fun p k => by
    by_cases h : k ∈ O
    · simp [push, h, List.filter_append]
    · simp only [List.filter_append, List.filter_cons, h, not_false_eq_true, decide_true, ite_true, List.filter_nil, nub_snoc]
      exact push_append h _) ks []
  simpa [nub] using this

theorem inter_eq (O ks : List Val) : ks.foldl (interStep O) [] = nub (ks.filter fun k => decide (k ∈ O)) := by
  have := foldl_inv (interStep O) (fun p => nub (p.filter fun k => decide (k ∈ O))) (fun p k => by
    by_cases h : k ∈ O <;> simp [interStep, h, List.filter_append, nub_snoc]) ks []
  simpa [nub] using this

theorem diff_eq (O ks : List Val) :
    ks.foldl (fun r k => r.filter (· ≠ k)) O = O.filter fun k => decide (k ∉ ks) := by
  have := foldl_inv (fun (r : List Val) k => r.filter (· ≠ k)) (fun p => O.filter fun k => decide (k ∉ p)) (fun p k => by
    rw [List.filter_filter]
    congr 1; funext x; simp [Bool.and_comm]) ks []
  simpa [filter_tt] using this

theorem symm_eq (O ks : List Val) :
    ks.foldl (symmStep O) O = O.filter (fun k => decide (k ∉ ks)) ++ nub (ks.filter fun k => decide (k ∉ O)) := by
  have := foldl_inv (symmStep O)
    (fun p => O.filter (fun k => decide (k ∉ p)) ++ nub (p.filter fun k => decide (k ∉ O))) (fun p k => by
    by_cases h : k ∈ O
    · have h1 : (nub (p.filter fun k => decide (k ∉ O))).filter (· ≠ k) = nub (p.filter fun k => decide (k ∉ O)) := by
        rw [List.filter_eq_self]
        intro x hx
        have := (List.mem_filter.mp (mem_nub.mp hx)).2
        have hxk : x ≠ k := fun e => by subst e; simp [h] at this
        simp [hxk]
      have h2 : (O.filter fun k => decide (k ∉ p)).filter (· ≠ k) = O.filter fun x => decide (x ∉ p ++ [k]) := by
        rw [List.filter_filter]; congr 1; funext x; simp [Bool.and_comm]
      simp only [symmStep, h, ite_true, List.filter_append, h1, h2]
      simp [h]
    · have h1 : (O.filter fun x => decide (x ∉ p ++ [k])) = O.filter fun k => decide (k ∉ p) := by
        apply List.filter_congr
        intro x hx
        have : x ≠ k := fun e => h (e ▸ hx)
        simp [this]
      simp only [symmStep, h, ite_false, h1, List.filter_append, List.filter_cons, not_false_eq_true, decide_true,
        ite_true, List.filter_nil, nub_snoc]
      exact push_append (fun hk => h (List.mem_filter.mp hk).1) _) ks []
  simpa [nub, filter_tt] using this

/-! ### The reads of the argument -/

theorem recAt_lt {w : World} {j : Nat} {r : SetRec} (h : recAt w j = some r) : j < w.length := by
  unfold recAt at h
  split at h <;> first | exact getElem?_lt ‹_› | cases h

/-- What the reads of a map or a set of `svelte/reactivity` give is what its Set Record says, and they keep it. -/
theorem readObj_rec {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r)
    (ha : ∀ r' p, w[j]? ≠ some ⟨.alike r', p⟩) :
    (∃ n : Nat, r.size = .fin n ∧ (readObj w j .size).out = .val (.num n)) ∧
    (∀ k, (readObj w j (.has k)).out = .val (.bool (r.has k))) ∧
    (readObj w j .keys).out = .keys r.keys ∧ ∀ x, recAt (readObj w j x).w j = some r := by
  unfold recAt at h
  split at h
  · exact absurd ‹_› (ha _ _)
  · rename_i m p hm
    cases h
    have hb := SMap.read_builtin m (hw j _ hm)
    refine ⟨⟨m.data.length, rfl, ?_⟩, fun k => ?_, ?_, fun x => ?_⟩
    · simp only [readObj, hm, hb]; rfl
    · simp only [readObj, hm, hb]; rfl
    · simp only [readObj, hm, hb]; rfl
    · simp only [readObj, hm, recAt, get_set hm, SMap.read_data]
  · rename_i m p hm
    cases h
    have hb := SMap.read_builtin m (hw j _ hm)
    refine ⟨⟨m.data.length, rfl, ?_⟩, fun k => ?_, ?_, fun x => ?_⟩
    · simp only [readObj, hm, setRead, SSet.read, SSet.Read.toMap, hb]; rfl
    · simp only [readObj, hm, setRead, SSet.read, SSet.Read.toMap, hb]; rfl
    · simp only [readObj, hm, setRead, SSet.read, SSet.Read.toMap, hb]; rfl
    · simp only [readObj, hm]
      cases x <;> simp only [setRead, recAt, get_set hm, SSet.read, SMap.read_data, SSet.elems, hm] <;> rfl
  · cases h

theorem arg_cases (w : World) (j : Nat) :
    (∃ r p, w[j]? = some ⟨.alike r, p⟩) ∨ (∀ r' p, w[j]? ≠ some ⟨.alike r', p⟩) := by
  by_cases h : ∃ r p, w[j]? = some ⟨.alike r, p⟩
  · exact Or.inl h
  · exact Or.inr fun r p e => h ⟨r, p, e⟩

theorem argSize_rec {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r) :
    (argSize w j).1 = r.size ∧ recAt (argSize w j).2.2 j = some r := by
  rcases arg_cases w j with ⟨r', p, ha⟩ | ha
  · have : r' = r := by simpa [recAt, ha] using h
    subst this; simp [argSize, ha, h]
  · obtain ⟨⟨n, h1, h2⟩, _, _, h3⟩ := readObj_rec hw h ha
    unfold argSize; split
    · exact absurd ‹_› (ha _ _)
    · simp [h1, h2, h3]

theorem argHas_rec {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r) (k : Val) :
    (argHas w j k).1 = r.has k ∧ recAt (argHas w j k).2.2 j = some r := by
  rcases arg_cases w j with ⟨r', p, ha⟩ | ha
  · have : r' = r := by simpa [recAt, ha] using h
    subst this; simp [argHas, ha, h]
  · obtain ⟨_, h2, _, h3⟩ := readObj_rec hw h ha
    unfold argHas; split
    · exact absurd ‹_› (ha _ _)
    · simp [h2, h3]

theorem argKeys_rec {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r) :
    (argKeys w j).1 = r.keys := by
  rcases arg_cases w j with ⟨r', p, ha⟩ | ha
  · have : r' = r := by simpa [recAt, ha] using h
    subst this; simp [argKeys, ha]
  · obtain ⟨_, _, h2, _⟩ := readObj_rec hw h ha
    unfold argKeys; split
    · exact absurd ‹_› (ha _ _)
    · simp [h2]

/-- The calls of `has` that a method makes: all of them, or those up to the first that gives `stop`. -/
def probe (has : Val → Bool) (stop : Option Bool) : List Val → List (Val × Bool)
  | [] => []
  | e :: l => if stop = some (has e) then [(e, has e)] else (e, has e) :: probe has stop l

theorem hasLoop_rec {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r) (stop : Option Bool)
    (l : List Val) : (hasLoop w j stop l).1 = probe r.has stop l := by
  induction l generalizing w with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := argHas_rec hw h e
    simp only [hasLoop, probe, h1]
    split
    · rfl
    · simp only [ih ((argHas_good w j e).1.2 hw) h2]

theorem probe_none (has : Val → Bool) (l : List Val) : probe has none l = l.map fun k => (k, has k) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [probe, ih]

theorem probe_false (has : Val → Bool) (l : List Val) : (probe has (some false) l).all (·.2) = l.all has := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : has e <;> simp [probe, h, ← ih]

theorem probe_true (has : Val → Bool) (l : List Val) : (probe has (some true) l).all (!·.2) = l.all fun k => !has k := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : has e <;> simp [probe, h, ← ih]

/-- The steps of ECMA-262 with the reactive reads of the argument give the result `native` of its
    Set Record. -/
theorem runOp_native (op : SetOp) (O : List Val) {w : World} (hw : WInv w) {j : Nat} {r : SetRec}
    (h : recAt w j = some r) : (runOp op O w j).1 = native op O r := by
  obtain ⟨h1, h2⟩ := argSize_rec hw h
  have hw' := (argSize_good w j).1.2 hw
  have hk := argKeys_rec hw' h2
  have hh := fun st => hasLoop_rec hw' h2 st O
  unfold runOp native
  simp only [h1]
  split
  · rfl
  · cases op <;> dsimp only
    · split <;> simp_all [probe_true]
    · split <;> simp_all [probe_false]
    · split <;> simp_all
    · split
      · simp_all [probe_none, List.filter_map, Function.comp_def]
      · rw [hk, diff_eq]
    · split
      · simp_all [probe_none, List.filter_map, Function.comp_def]
      · simp_all [inter_eq]
    · rw [hk, symm_eq]
    · rw [hk, union_eq]

/-- An argument that has no Set Record is a TypeError. -/
theorem runOp_none (op : SetOp) (O : List Val) {w : World} {j : Nat} (h : recAt w j = none) :
    (runOp op O w j).1 = .error .typeError := by
  have : (argSize w j).1 = .nan := by
    unfold recAt at h; unfold argSize
    split
    · simp_all
    · have : (readObj w j .size).out = .throws .typeError := by
        unfold readObj; split
        · simp_all
        · simp_all
        · rfl
      simp [this]
  unfold runOp
  simp [this, Sz.check]

theorem native_nodup {op : SetOp} {O : List Val} (hO : O.Nodup) {r : SetRec} {l : List Val}
    (h : native op O r = .ok (.set l)) : l.Nodup := by
  unfold native at h
  split at h
  · cases h
  · have hd : ∀ (p : Val → Bool) (ks : List Val),
        (O.filter p ++ nub (ks.filter fun k => decide (k ∉ O))).Nodup := by
      intro p ks
      rw [List.nodup_append]
      refine ⟨hO.filter _, nub_nodup _, fun a ha b hb e => ?_⟩
      subst e
      have h1 := (List.mem_filter.mp ha).1
      have h2 := (List.mem_filter.mp (mem_nub.mp hb)).2
      simp [h1] at h2
    cases op <;> simp at h <;> subst h
    · split
      · exact hO.filter _
      · exact hO.filter _
    · split
      · exact hO.filter _
      · exact nub_nodup _
    · exact hd _ _
    · have := hd (fun _ => true) r.keys
      simpa [filter_tt] using this

/-! ### The results as sets -/

theorem length_le_of_nodup {a b : List Val} (h : a.Nodup) (hs : ∀ k ∈ a, k ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    simp only [List.nodup_cons] at h
    have hx : x ∈ b := hs x (List.mem_cons_self ..)
    have := ih h.2 (b := b.erase x) fun k hk =>
      (List.mem_erase_of_ne fun e => h.1 (by rw [← e]; exact hk)).mpr (hs k (List.mem_cons_of_mem _ hk))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- A Set Record as that of a Set or a Map: `has` answers for the keys, which are distinct, and `size` is
    their number. -/
def SetRec.Coherent (r : SetRec) : Prop :=
  r.size = .fin r.keys.length ∧ (∀ k, r.has k = decide (k ∈ r.keys)) ∧ r.keys.Nodup

/-- The Set Record of a map or a set of `svelte/reactivity` is coherent. -/
theorem recAt_coherent {w : World} (hw : WInv w) {j : Nat} {r : SetRec} (h : recAt w j = some r)
    (ha : ∀ r' p, w[j]? ≠ some ⟨.alike r', p⟩) : r.Coherent := by
  unfold recAt at h
  split at h
  · exact absurd ‹_› (ha _ _)
  · rename_i m p hm; cases h
    exact ⟨by simp [akeys], fun _ => rfl, (hw j _ hm : SMap.Inv m).nodup⟩
  · rename_i m p hm; cases h
    exact ⟨by simp [SSet.elems, akeys], fun _ => rfl, (hw j _ hm : SMap.Inv m).nodup⟩
  · cases h

/-- What the result of the method is, for the elements `O` and the elements `P` of the argument. -/
def SetFacts (O P : List Val) : SetOp → BRes → Prop
  | .union, .set l => ∀ k, k ∈ l ↔ k ∈ O ∨ k ∈ P
  | .intersection, .set l => ∀ k, k ∈ l ↔ k ∈ O ∧ k ∈ P
  | .difference, .set l => ∀ k, k ∈ l ↔ k ∈ O ∧ k ∉ P
  | .symmetricDifference, .set l => ∀ k, k ∈ l ↔ (k ∈ O ∧ k ∉ P) ∨ (k ∈ P ∧ k ∉ O)
  | .isSubsetOf, .bool b => b = true ↔ ∀ k ∈ O, k ∈ P
  | .isSupersetOf, .bool b => b = true ↔ ∀ k ∈ P, k ∈ O
  | .isDisjointFrom, .bool b => b = true ↔ ∀ k ∈ O, k ∉ P
  | _, _ => False

/-- The built-in methods are the operations of set theory: the shortcuts of ECMA-262 by size do not change
    the result. -/
theorem native_facts (op : SetOp) {O : List Val} (hO : O.Nodup) {r : SetRec} (hr : r.Coherent) :
    ∃ x, native op O r = .ok x ∧ SetFacts O r.keys op x := by
  obtain ⟨h1, h2, h3⟩ := hr
  have hc : r.size.check = none := by rw [h1]; simp [Sz.check]
  have h2' : r.has = fun k => decide (k ∈ r.keys) := funext h2
  refine ⟨_, by unfold native; rw [hc], ?_⟩
  cases op <;> simp only [SetFacts]
  · split
    · simp [h2']
    · simp only [List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun h k hk hk' => h k hk' hk, fun h k hk hk' => h k hk' hk⟩
  · simp only [h1, Sz.ge, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h2']
    exact ⟨fun h => h.2, fun h => ⟨by have := length_le_of_nodup hO h; omega, h⟩⟩
  · simp only [h1, Sz.le, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨fun h => h.2, fun h => ⟨by have := length_le_of_nodup h3 h; omega, h⟩⟩
  · intro k; split <;> simp [h2']
  · intro k; split
    · simp [h2']
    · simp [mem_nub, And.comm]
  · intro k; simp [mem_nub]
  · intro k
    simp only [List.mem_append, mem_nub, List.mem_filter, decide_eq_true_eq]
    by_cases hk : k ∈ O <;> simp [hk]

/-! ### The calls -/

theorem foldl_aset_nodup (l : List Val) (d : List (Val × Unit)) (h : (akeys d ++ l).Nodup) :
    akeys ((l.map fun k => (k, ())).foldl (fun d p => aset d p.1 p.2) d) = akeys d ++ l := by
  induction l generalizing d with
  | nil => simp
  | cons k l ih =>
    have hk : k ∉ akeys d := by
      intro hk; rw [List.nodup_append] at h; exact h.2.2 k hk k (List.mem_cons_self ..) rfl
    have e := akeys_aset_not_mem d () hk
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (by rw [e]; simpa using h), e]; simp

/-- A set created from distinct elements has them, in order (sec-svelteset-constructor). -/
theorem elems_create {l : List Val} (h : l.Nodup) : SSet.elems (SSet.create l) = l := by
  have := foldl_aset_nodup l [] (by simpa using h)
  simpa [SSet.elems, SSet.create, SMap.create] using this

theorem call_setOp {w : World} {i : Nat} {m : SSet.St Val} {p : List (String × Val)} (h : w[i]? = some ⟨.set m, p⟩)
    (op : SetOp) (j : Nat) :
    call w i (.setOp op (.ref j)) = match (runOp op (SSet.elems m) w j).1 with
      | .error e => ⟨(runOp op (SSet.elems m) w j).2.2, .throws e,
          tag i (SSet.read m .values).2.1 ++ (runOp op (SSet.elems m) w j).2.1⟩
      | .ok (.bool b) => ⟨(runOp op (SSet.elems m) w j).2.2, .val (.bool b),
          tag i (SSet.read m .values).2.1 ++ (runOp op (SSet.elems m) w j).2.1⟩
      | .ok (.set l) => ⟨(runOp op (SSet.elems m) w j).2.2 ++ [⟨.set (SSet.create l), []⟩],
          .val (.ref (runOp op (SSet.elems m) w j).2.2.length),
          tag i (SSet.read m .values).2.1 ++ (runOp op (SSet.elems m) w j).2.1⟩ := by
  have : w.set i ⟨.set (SSet.read m .values).2.2, p⟩ = w := set_self h
  simp only [call, h, setCall, this]
  rcases (runOp op (SSet.elems m) w j).1 with e | b | l <;> rfl

theorem readObj_length (w : World) (j : Nat) (r : SMap.Read Val) : (readObj w j r).w.length = w.length := by
  unfold readObj; split
  · simp
  · split <;> simp
  · rfl

theorem runOp_length (op : SetOp) (O : List Val) (w : World) (j : Nat) : (runOp op O w j).2.2.length = w.length := by
  have hs : ∀ w, (argSize w j).2.2.length = w.length := by
    intro w; unfold argSize; split
    · rfl
    · exact readObj_length ..
  have hk : ∀ w, (argKeys w j).2.2.length = w.length := by
    intro w; unfold argKeys; split
    · rfl
    · exact readObj_length ..
  have hh1 : ∀ w k, (argHas w j k).2.2.length = w.length := by
    intro w k; unfold argHas; split
    · rfl
    · exact readObj_length ..
  have hh : ∀ st l w, (hasLoop w j st l).2.2.length = w.length := by
    intro st l
    induction l with
    | nil => intro w; rfl
    | cons e l ih => intro w; simp only [hasLoop]; split <;> simp [ih, hh1]
  unfold runOp
  dsimp only
  split
  · exact hs w
  · cases op <;> dsimp only <;> (try split) <;> simp [hs, hk, hh]

/-- `difference`, `intersection`, `symmetricDifference` or `union`. -/
def SetOp.setLike : SetOp → Bool
  | .difference | .intersection | .symmetricDifference | .union => true
  | _ => false

theorem native_kind {op : SetOp} {O : List Val} {r : SetRec} {x : BRes} (h : native op O r = .ok x) :
    (op.setLike = true → ∃ l, x = .set l) ∧ (op.setLike = false → ∃ b, x = .bool b) := by
  unfold native at h
  split at h
  · cases h
  · cases op <;> simp at h <;> subst h <;> simp [SetOp.setLike]

/-- The result of the seven set methods, in every state of every program (sec-svelteset-read-methods):
    `isDisjointFrom`, `isSubsetOf` and `isSupersetOf` return the Boolean of the built-in method;
    an exception of the built-in method propagates; an argument without a Set Record is a TypeError. -/
theorem set_op_result {w : World} (hw : WInv w) {i : Nat} {l : List Val} (h : IsSet w i l) (op : SetOp) (j : Nat) :
    (∀ r b, recAt w j = some r → native op l r = .ok (.bool b) → (call w i (.setOp op (.ref j))).out = .val (.bool b)) ∧
    (∀ r e, recAt w j = some r → native op l r = .error e → (call w i (.setOp op (.ref j))).out = .throws e) ∧
    (recAt w j = none → (call w i (.setOp op (.ref j))).out = .throws .typeError) := by
  obtain ⟨m, p, h, rfl⟩ := h
  rw [call_setOp h]
  refine ⟨fun r b hr hn => ?_, fun r e hr hn => ?_, fun hr => ?_⟩
  · rw [runOp_native op _ hw hr, hn]
  · rw [runOp_native op _ hw hr, hn]
  · rw [runOp_none op _ hr]

/-- lib.reactivity.set.set-like-result, the result: in every state of every program, `difference`,
    `intersection`, `symmetricDifference` and `union` of the set `i` with any argument for which the
    built-in method gives a Set return a new object, which is a `SvelteSet` with exactly the elements of the
    built-in result, in the same order; no object that existed is replaced by it. -/
theorem set_like_result {w : World} (hw : WInv w) {i : Nat} {l : List Val} (h : IsSet w i l) (op : SetOp) (j : Nat)
    {r : SetRec} (hr : recAt w j = some r) {l' : List Val} (hn : native op l r = .ok (.set l')) :
    let x := call w i (.setOp op (.ref j))
    x.out = .val (.ref w.length) ∧ IsSet x.w w.length l' ∧ w[w.length]? = none ∧ IsSet x.w i l := by
  obtain ⟨m, p, h, rfl⟩ := h
  have hl := runOp_length op (SSet.elems m) w j
  intro x
  have hx : x = ⟨(runOp op (SSet.elems m) w j).2.2 ++ [⟨.set (SSet.create l'), []⟩], .val (.ref w.length),
      tag i (SSet.read m .values).2.1 ++ (runOp op (SSet.elems m) w j).2.1⟩ := by
    show call w i _ = _
    rw [call_setOp h, runOp_native op _ hw hr, hn]
    simp only [hl]
  have hnd := native_nodup (hw i _ h : SMap.Inv m).nodup hn
  refine ⟨by rw [hx], ⟨SSet.create l', [], ?_, elems_create hnd⟩, by simp, ?_⟩
  · rw [hx]
    show (_ ++ _)[w.length]? = _
    rw [← hl]; simp
  · -- the reads of the argument keep the elements of every set
    have hread : ∀ (w : World) (j : Nat) (y : SMap.Read Val) l, IsSet w i l → IsSet (readObj w j y).w i l := by
      intro w j y l ⟨m, p, h, he⟩
      unfold readObj
      split
      · rename_i m' p' hm'
        by_cases hij : j = i
        · subst hij; rw [h] at hm'; cases hm'
        · exact ⟨m, p, by simp [hij, h], he⟩
      · rename_i m' p' hm'
        split
        · by_cases hij : j = i
          · subst hij; rw [h] at hm'; cases hm'
            refine ⟨_, p, get_set h _, ?_⟩
            simp only [SSet.elems, SSet.read, SMap.read_data]; exact he
          · exact ⟨m, p, by simp [hij, h], he⟩
        · exact ⟨m, p, h, he⟩
      · exact ⟨m, p, h, he⟩
    have hrun : IsSet (runOp op (SSet.elems m) w j).2.2 i (SSet.elems m) := by
      have h0 : IsSet w i (SSet.elems m) := ⟨m, p, h, rfl⟩
      have hs : IsSet (argSize w j).2.2 i (SSet.elems m) := by
        unfold argSize; split
        · exact h0
        · exact hread _ _ _ _ h0
      have hk : ∀ w, IsSet w i (SSet.elems m) → IsSet (argKeys w j).2.2 i (SSet.elems m) := by
        intro w h; unfold argKeys; split
        · exact h
        · exact hread _ _ _ _ h
      have hh1 : ∀ w k, IsSet w i (SSet.elems m) → IsSet (argHas w j k).2.2 i (SSet.elems m) := by
        intro w k h; unfold argHas; split
        · exact h
        · exact hread _ _ _ _ h
      have hh : ∀ st l w, IsSet w i (SSet.elems m) → IsSet (hasLoop w j st l).2.2 i (SSet.elems m) := by
        intro st l
        induction l with
        | nil => intro w h; exact h
        | cons e l ih => intro w h; simp only [hasLoop]; split
                         · exact hh1 _ _ h
                         · exact ih _ (hh1 _ _ h)
      unfold runOp
      dsimp only
      split
      · exact hs
      · cases op <;> dsimp only <;> (try split) <;> first | exact hs | exact hk _ hs | exact hh _ _ _ hs
    obtain ⟨m', p', h', he⟩ := hrun
    rw [hx]
    exact ⟨m', p', by show (_ ++ _)[i]? = _; rw [List.getElem?_append_left (getElem?_lt h')]; exact h', he⟩

/-! ### Reactions that called a set method -/

/-- The call `c` adds an element to the set `i`, or deletes one. -/
inductive ElementChange (w : World) (i : Nat) : Call → Prop where
  | add {l : List Val} (h : IsSet w i l) (k : Val) (hk : k ∉ l) : ElementChange w i (.add k)
  | delete {l : List Val} (h : IsSet w i l) (k : Val) (hk : k ∈ l) : ElementChange w i (.delete k)
  | clear {l : List Val} (h : IsSet w i l) (hl : l ≠ []) : ElementChange w i .clear

theorem whole_then (m : SSet.St Val) (hi : SMap.Inv m) (ops : List (SMap.Op Val Unit)) :
    let D := (SSet.read m .values).2.1
    let m' := SMap.run SSet.useq (SSet.read m .values).2.2 ops
    (∀ k, k ∉ SSet.elems m' → Notified (SSet.write m' (.add k)).heap D) ∧
    (∀ k, k ∈ SSet.elems m' → Notified (SSet.write m' (.delete k)).heap D) ∧
    (SSet.elems m' ≠ [] → Notified (SSet.write m' .clear).heap D) := by
  intro D m'
  have hi' : SMap.Inv m' := smap_run_inv _ _ _ (SMap.read_inv m hi _)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun hne => ?_⟩
  · refine read_then useq_trans m hi .keys ops _ fun ⟨n, h, _⟩ => ⟨m'.verS, n, by rw [h]; simp; rfl, ?_⟩
    refine (SMap.set_new_bumps SSet.useq m' hi' k () false ?_ hk).1
    cases h : alookup m'.ks k with
    | none => rfl
    | some s => exact absurd (hi'.ksSub k s h) hk
  · exact read_then useq_trans m hi .keys ops _ fun ⟨n, h, _⟩ => ⟨m'.verS, n, by rw [h]; simp; rfl,
      (SMap.delete_bumps SSet.useq m' hi' k hk).1⟩
  · exact read_then useq_trans m hi .keys ops _ fun ⟨n, h, _⟩ => ⟨m'.verS, n, by rw [h]; simp; rfl,
      (SMap.clear_bumps SSet.useq m' hi' (fun e => hne (by simp [SSet.elems, e]))).1⟩

theorem setOp_then {w w' : World} (hw : WInv w) {i : Nat} (hi : i < w.length) (op : SetOp) (a : Val)
    (hl : Later (call w i (.setOp op a)).w w') {c : Call} (hc : ElementChange w' i c) :
    WNotified (call w' i c).w (onObj i (call w i (.setOp op a)).deps) := by
  have hm : ∃ d, IsSet w' i d := by cases hc <;> exact ⟨_, ‹IsSet w' i _›⟩
  obtain ⟨d', hm⟩ := hm
  have hl' : Later w w' := (call_good w i _).1.trans hl
  obtain ⟨_, m, p, h, _⟩ := was_set hl' hi hm
  -- the call reads the version source of the receiver first
  have hD : ∀ d ∈ tag i (SSet.read m .values).2.1, d ∈ onObj i (call w i (.setOp op a)).deps := by
    intro d hd
    refine List.mem_filter.mpr ⟨?_, by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; simp⟩
    cases a with
    | ref j =>
      rw [call_setOp h]
      split <;> exact List.mem_append_left _ hd
    | undef | null | bool | num | nan | str =>
      simp only [call, h, setCall]; exact hd
  refine WNotified.mono hD ?_
  obtain ⟨o', ho', e⟩ := hl'.1 i _ h
  obtain ⟨ops, hb⟩ := evo_set_inv e
  obtain ⟨b, p'⟩ := o'
  simp only at hb; subst hb
  have := whole_then m (hw i _ h) ops
  have hr : (SSet.read m .values).2.2 = m := rfl
  rw [hr] at this
  unfold WNotified
  cases hc with
  | add h' k hk =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', setCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.1 k hk
  | delete h' k hk =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', setCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.2.1 k hk
  | clear h' hne =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', setCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.2.2 hne

/-- lib.reactivity.set.set-methods and the second part of lib.reactivity.set.set-like-result. Let a
    reaction of a program have called one of the seven methods on the set `i` in its last run, with any
    argument (also one for which the method throws) and among any other calls, where the run did not create
    that set itself (`i < R.own`, see `own_untracked`). After any later
    statements, when a statement (any list of calls) contains a call that adds an element to that set or
    deletes one, the flush after the statement runs the reaction again. -/
theorem set_op_reruns (cs : List Stmt) (j : Nat) (R : Reaction) (hj : (after cs).rs[j]? = some R)
    (i : Nat) (op : SetOp) (a : Val) (hR : (i, .setOp op a) ∈ R.trace) (ho : i < R.own) (pre post : List BCall) (c : Call)
    (hc : ElementChange (exec (after cs).w pre).w i c) :
    j ∈ ((after cs).step (.act (pre ++ ⟨.obj i, c⟩ :: post))).2.runs.map (·.1) := by
  have h := after_inv cs
  have hlt : i < (exec (after cs).w pre).w.length := by
    cases hc <;> exact IsSet.lt ‹_›
  exact act_runs_made h pre post i c _ j R hj hlt hR ho fun w0 hw0 hi hl => setOp_then hw0 hi op a hl hc

end Pkg20StdlibReactivity03
end SvelteStdlib
