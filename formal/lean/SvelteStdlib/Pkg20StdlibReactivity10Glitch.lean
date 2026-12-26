/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: how often a `set` calls the callback of a derived store, and with which values:
  lib.store.derived.glitch-free (`once`), lib.store.derived.unequal-paths (`twice`), and the order of the values of lib.store.derived.reentrant-write (`in_order`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Quiet

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {H : User} {k : Nat} {w w' : World} {r : Res} {M : Nat → Prop}

/-- The delivery loop, with quiet callbacks, when no function throws: a property of the state and of the new events that every notification keeps holds at the end. -/
theorem drain_ind (P : World → List Ev → Prop)
    (hP : ∀ w w1 e l0 l, Inv w → Extra w → Quiet H M w → P w l0 → rest w = e :: w.queue.drop (w.idx + 1) → e.1 < w.nsub → Iter w w1 e (w.queue.drop (w.idx + 1)) l → P w1 (l0 ++ l)) :
    ∀ k {w w' : World} {x : Value} {l0 : List Ev}, Inv w → Extra w → Quiet H M w → P w l0 → run H k .drain w = some (.ok x, w') →
      ∃ w1 l, Inv w1 ∧ rest w1 = [] ∧ P w1 (l0 ++ l) ∧ w' = w1.clear ∧ w1.log = w.log ++ l := by
  intro k
  induction k with
  | zero => intro w w' x l0 _ _ _ _ h; cases h
  | succ k ih =>
    intro w w' x l0 I E Q hw h
    have h0 := h
    rw [run] at h
    simp only [step] at h
    split at h
    · next e =>
      cases h
      exact ⟨w, [], I, List.drop_eq_nil_iff.2 (List.getElem?_eq_none_iff.1 e), by simpa using hw, rfl, by simp⟩
    · next sid v e =>
      rcases andThen_some h with ⟨_, _, h⟩ | ⟨v1, w1, e1, e2⟩
      · cases h
      · obtain ⟨l, h1, h2, h3⟩ := iter I Q e e1
        have hs := (I.queue.queue _ (List.mem_of_getElem? e)).1
        have c := Change.take (b := 0) (m := 0) w sid v e
        have I1 := c.inv I
        have hn : (w.pop.reach sid v).nsub = w.nsub := (reach_facts w.pop sid v).2.2.1
        have g := (run_steps k (.fire (.deliver sid) sid v) (b := 0) (m := 0) I1 (Nat.zero_le _) (Nat.zero_le _) ⟨by rw [hn]; exact hs, .inr rfl⟩ e1).1
        obtain ⟨w2, l', a1, a2, a3, a4, a5⟩ := ih (g.inv I1) (g.extra I1 (c.extra I E)) h2 (hP w w1 _ l0 l I E Q hw (rest_cons e) hs h3) e2
        exact ⟨w2, l ++ l', a1, a2, by rw [← List.append_assoc]; exact a3, a4, by rw [a5, h1, List.append_assoc]⟩

/-- The derived store `s` is started, with the period `p`, and is not being stopped. -/
structure Running (w : World) (s p : Nat) : Prop where
  stop : (w.store s).stop = some (.period p)
  started : (w.per p).started = true
  opened : .closing p ∉ w.log

/-- The callback of a period whose store is started was set up by a start that did not throw. -/
def Settled (w : World) : Prop := ∀ p, (w.per p).started = true → (w.store (w.per p).store).stop = some (.period p)

theorem Running.store {s p : Nat} (R : Running w s p) (I : Inv w) : (w.per p).store = s := (I.shape.began _ _ (I.shape.stop _ _ R.stop)).2

/-- The records of a started derived store at its dependencies. -/
theorem Running.recs {s p : Nat} (R : Running w s p) (I : Inv w) : p < w.nper ∧ ∀ i, i < (w.deps p).length → ∃ sid, sid < w.nsub ∧ (w.sub sid).tgt = .dep p i ∧ (w.per p).vals i ≠ none ∧
    sid ∈ (w.store (w.sub sid).store).subs := by
  obtain ⟨h1, h2, h3⟩ := I.shape.ready p (I.shape.began _ _ (I.shape.stop _ _ R.stop)).1
  refine ⟨h1, fun i hi => ?_⟩
  obtain ⟨a1, a2, a3⟩ := I.shape.unsubs p i _ (List.getElem?_eq_getElem (by rw [h2]; exact hi))
  exact ⟨_, a1, a2, a3, I.shape.held _ a1 p i a2 R.opened⟩

/-- `n` new notifications for the records of `N`: at most one for each. -/
theorem count_new {N : List Nat} (h : N.Nodup) (y : Value) (sid : Nat) : ((N.map (·, y)).map (·.1)).count sid ≤ 1 := by
  have : (N.map (·, y)).map (·.1) = N := by rw [List.map_map]; exact List.map_id _
  rw [this]; exact List.nodup_iff_count.1 h sid

/-! ## Glitch-free -/

/-- The bookkeeping of a delivery for a derived store with the dependencies `δ`, which are all derived from one store. `R x i`: the record `x` is that of the dependency `i` of the derived store; `S x d`: it is the record of the dependency `d` at the common store;
    `st x`: the store of a record. The notifications are `A`, then `B`; `A` has all those of the kind `S`, `B` all those of the kind `R`. `val`: the values of the stores; `vals`, `pend`: values and pending of the derived store; `calls`: the calls of its callback. -/
structure Parts (δ : List Nat) (R S : Nat → Nat → Prop) (st : Nat → Nat) (v0 : Nat → Value) (A B : List (Nat × Value)) (val : Nat → Value) (vals : Nat → Option Value) (pend : Nat → Bool) (calls : List (List (Option Value))) : Prop where
  a : ∀ e, e ∈ A → ∀ i, ¬ R e.1 i
  b : ∀ e, e ∈ B → ∀ d, ¬ S e.1 d
  countA : ∀ x d, S x d → (A.map (·.1)).count x ≤ 1
  countB : ∀ x i, R x i → (B.map (·.1)).count x ≤ 1
  pendB : ∀ i, pend i = true ↔ ∃ e, e ∈ B ∧ R e.1 i
  value : ∀ e, e ∈ B → ∀ i, R e.1 i → e.2 = val (st e.1)
  valsN : ∀ i d, δ[i]? = some d → pend i = false → vals i = some (val d)
  order : ∀ e, e ∈ A → ∀ d, S e.1 d → ∀ e', e' ∈ B → st e'.1 ≠ d
  callsN : (calls = [] ∧ ((∀ i, pend i = false) → ∀ d, d ∈ δ → val d = v0 d)) ∨ calls = [δ.map fun d => some (val d)] ∧ (∀ i, pend i = false) ∧ ∀ e, e ∈ A → ∀ d, ¬ S e.1 d

/-- The records of the two kinds. -/
structure Kinds (δ : List Nat) (R S : Nat → Nat → Prop) (st : Nat → Nat) (a : Nat) : Prop where
  r : ∀ x i, R x i → δ[i]? = some (st x)
  s : ∀ x d, S x d → d ∈ δ ∧ st x = a
  root : a ∉ δ
  one : ∀ x d d', S x d → S x d' → d = d'
  uniq : ∀ x x' d, S x d → S x' d → x = x'
  oneR : ∀ x i i', R x i → R x i' → i = i'
  uniqR : ∀ x x' i, R x i → R x' i → x = x'

section
variable {δ : List Nat} {R S : Nat → Nat → Prop} {st : Nat → Nat} {a : Nat} {v0 : Nat → Value} {A B : List (Nat × Value)} {val val' : Nat → Value} {vals vals' : Nat → Option Value} {pend pend' : Nat → Bool}
  {calls : List (List (Option Value))} {e : Nat × Value}

theorem count_tail {l : List (Nat × Value)} {x : Nat} (h : ((e :: l).map (·.1)).count x ≤ 1) : (l.map (·.1)).count x ≤ 1 ∧ (e.1 = x → ∀ e', e' ∈ l → e'.1 ≠ x) := by
  rw [List.map_cons, List.count_cons] at h
  refine ⟨by omega, fun h1 e' h2 h3 => ?_⟩
  have : x ∈ l.map (·.1) := List.mem_map.2 ⟨e', h2, h3⟩
  have := List.count_pos_iff.2 this
  simp only [h1, beq_self_eq_true, ite_true] at h; omega

theorem count_app {l l' : List (Nat × Value)} {x : Nat} (h : (l.map (·.1)).count x ≤ 1) (h' : (l'.map (·.1)).count x ≤ 1) (hd : (∀ e, e ∈ l → e.1 ≠ x) ∨ ∀ e, e ∈ l' → e.1 ≠ x) : ((l ++ l').map (·.1)).count x ≤ 1 := by
  rw [List.map_append, List.count_append]
  have z : ∀ l : List (Nat × Value), (∀ e, e ∈ l → e.1 ≠ x) → (l.map (·.1)).count x = 0 := by
    intro l h; refine List.count_eq_zero.2 fun h' => ?_
    obtain ⟨e, h1, h2⟩ := List.mem_map.1 h'; exact h e h1 h2
  rcases hd with hd | hd <;> rw [z _ hd] <;> omega

/-- The notifications of other records leave. -/
theorem Parts.skipA (D : Parts δ R S st v0 (e :: A) B val vals pend calls) : Parts δ R S st v0 A B val vals pend calls :=
  ⟨fun e h => D.a e (List.mem_cons_of_mem _ h), D.b, fun x d h => (count_tail (D.countA x d h)).1, D.countB, D.pendB, D.value, D.valsN, fun e h => D.order e (List.mem_cons_of_mem _ h),
    D.callsN.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun e h => h3 e (List.mem_cons_of_mem _ h)⟩⟩

theorem Parts.skipB (D : Parts δ R S st v0 [] (e :: B) val vals pend calls) (he : ∀ i, ¬ R e.1 i) : Parts δ R S st v0 [] B val vals pend calls := by
  refine ⟨D.a, fun e h => D.b e (List.mem_cons_of_mem _ h), D.countA, fun x d h => (count_tail (D.countB x d h)).1, fun i => ?_, fun e h => D.value e (List.mem_cons_of_mem _ h), D.valsN, fun _ h => (nomatch h), D.callsN⟩
  rw [D.pendB]
  constructor
  · rintro ⟨e', h1, h2⟩
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact absurd h2 (he i)
    · exact ⟨e', h1, h2⟩
  · rintro ⟨e', h1, h2⟩; exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩

/-- Another store `s` is written: its subscribers `N` are of neither kind. -/
theorem Parts.write (D : Parts δ R S st v0 A B val vals pend calls) {N : List Nat} {y : Value} (hR : ∀ x, x ∈ N → ∀ i, ¬ R x i) (hS : ∀ x, x ∈ N → ∀ d, ¬ S x d) (hv : ∀ d, d ∈ δ → val' d = val d) (K : Kinds δ R S st a)
    (hst : ∀ x, x ∈ N → st x ∉ δ) : Parts δ R S st v0 A (B ++ N.map (·, y)) val' vals pend calls := by
  have hn : ∀ e, e ∈ N.map (·, y) → e.1 ∈ N := by
    intro e h; obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h; exact h1
  have hd : ∀ i d, δ[i]? = some d → val' d = val d := fun i d h => hv d (List.mem_of_getElem? h)
  have hm : (δ.map fun d => some (val' d)) = δ.map fun d => some (val d) := List.map_congr_left fun d h => by rw [hv d h]
  refine ⟨D.a, fun e h => (List.mem_append.1 h).elim (D.b e) fun h => hS _ (hn e h), D.countA, fun x i h => ?_, fun i => ?_, fun e h i h1 => ?_, fun i d h1 h2 => by rw [hd i d h1]; exact D.valsN i d h1 h2, fun e h d h1 e' h2 => ?_, ?_⟩
  · refine count_app (D.countB x i h) ?_ (.inr fun e h1 h2 => hR _ (hn e h1) i (h2 ▸ h))
    rw [List.count_eq_zero.2]
    · exact Nat.zero_le _
    · intro h1; obtain ⟨e, h2, h3⟩ := List.mem_map.1 h1; exact hR _ (hn e h2) i (h3 ▸ h)
  · rw [D.pendB]
    exact ⟨fun ⟨e, h1, h2⟩ => ⟨e, List.mem_append_left _ h1, h2⟩, fun ⟨e, h1, h2⟩ => (List.mem_append.1 h1).elim (fun h => ⟨e, h, h2⟩) fun h => absurd h2 (hR _ (hn e h) i)⟩
  · rcases List.mem_append.1 h with h | h
    · rw [hd i _ (K.r _ _ h1)]; exact D.value e h i h1
    · exact absurd h1 (hR _ (hn e h) i)
  · rcases List.mem_append.1 h2 with h2 | h2
    · exact D.order e h d h1 e' h2
    · intro h3; exact hst _ (hn e' h2) (h3 ▸ (K.s _ _ h1).1)
  · rcases D.callsN with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, fun h d hd => by rw [hv d hd]; exact h2 h d hd⟩
    · exact .inr ⟨by rw [hm]; exact h1, h2, h3⟩

/-- A dependency `s` is written, after the notification `e` of the common store. -/
theorem Parts.dep (D : Parts δ R S st v0 (e :: A) B val vals pend calls) {s : Nat} {N : List Nat} {y : Value} (he : S e.1 s) (hN : N.Nodup) (hst : ∀ x, x ∈ N → st x = s) (hall : ∀ x i, R x i → st x = s → x ∈ N)
    (hex : ∀ i, i < δ.length → ∃ x, R x i) (hv : val' s = y) (hv' : ∀ d, d ≠ s → val' d = val d) (hp : ∀ i, pend' i = true ↔ pend i = true ∨ ∃ x, x ∈ N ∧ R x i) (K : Kinds δ R S st a) :
    Parts δ R S st v0 A (B ++ N.map (·, y)) val' vals pend' calls := by
  have hn : ∀ e, e ∈ N.map (·, y) → e.1 ∈ N ∧ e.2 = y := by
    intro e h; obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h; exact ⟨h1, rfl⟩
  have hs := (K.s _ _ he).1
  have hns : ∀ x, x ∈ N → ∀ d, ¬ S x d := fun x h d h1 => K.root (by rw [← (K.s _ _ h1).2, hst x h]; exact hs)
  have ho := D.order e List.mem_cons_self s he
  obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨x0, hx0⟩ := hex i0 (List.getElem?_eq_some_iff.1 hi0).1
  have hst0 : st x0 = s := by have := K.r _ _ hx0; rw [hi0] at this; exact (Option.some.inj this).symm
  have hp0 : pend' i0 = true := (hp i0).2 (.inr ⟨x0, hall x0 i0 hx0 hst0, hx0⟩)
  refine ⟨fun e h => D.a e (List.mem_cons_of_mem _ h), fun e h => (List.mem_append.1 h).elim (D.b e) fun h => hns _ (hn e h).1, fun x d h => (count_tail (D.countA x d h)).1, fun x i h => ?_, fun i => ?_, fun e' h i h1 => ?_, fun i d h1 h2 => ?_,
    fun e' h d h1 e'' h2 => ?_, ?_⟩
  · refine count_app (D.countB x i h) (count_new hN y x) ?_
    by_cases e2 : st x = s
    · exact .inl fun e' h1 h2 => ho e' h1 (h2 ▸ e2)
    · exact .inr fun e' h1 h2 => e2 (h2 ▸ hst _ (hn e' h1).1)
  · rw [hp, D.pendB]
    constructor
    · rintro (⟨e', h1, h2⟩ | ⟨x, h1, h2⟩)
      · exact ⟨e', List.mem_append_left _ h1, h2⟩
      · exact ⟨(x, y), List.mem_append_right _ (List.mem_map.2 ⟨x, h1, rfl⟩), h2⟩
    · rintro ⟨e', h1, h2⟩
      rcases List.mem_append.1 h1 with h1 | h1
      · exact .inl ⟨e', h1, h2⟩
      · exact .inr ⟨_, (hn e' h1).1, h2⟩
  · rcases List.mem_append.1 h with h | h
    · rw [hv' _ (ho e' h)]; exact D.value e' h i h1
    · rw [hst _ (hn e' h).1, hv]; exact (hn e' h).2
  · have h3 : ¬ pend i = true := fun h => by rw [(hp i).2 (.inl h)] at h2; cases h2
    by_cases e2 : d = s
    · subst e2
      obtain ⟨x, hx⟩ := hex i (List.getElem?_eq_some_iff.1 h1).1
      have h4 : st x = d := by have := K.r _ _ hx; rw [h1] at this; exact (Option.some.inj this).symm
      rw [(hp i).2 (.inr ⟨x, hall x i hx h4, hx⟩)] at h2; cases h2
    · rw [hv' d e2]; exact D.valsN i d h1 (by simpa using h3)
  · rcases List.mem_append.1 h2 with h2 | h2
    · exact D.order e' (List.mem_cons_of_mem _ h) d h1 e'' h2
    · rw [hst _ (hn e'' h2).1]; rintro rfl
      have := K.uniq _ _ _ h1 he
      exact (count_tail (D.countA _ _ he)).2 rfl e' h this
  · rcases D.callsN with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, fun h => by rw [h i0] at hp0; cases hp0⟩
    · exact absurd he (h3 e List.mem_cons_self s)

/-- The notification `e` of the dependency `i` is delivered. -/
theorem Parts.take (D : Parts δ R S st v0 [] (e :: B) val vals pend calls) {i : Nat} (he : R e.1 i) (hv : ∀ j, vals' j = if j = i then some e.2 else vals j) (hp : ∀ j, pend' j = if j = i then false else pend j) (K : Kinds δ R S st a) : (pend i = true ∧ calls = []) ∧
    ((∃ j, pend' j = true) → Parts δ R S st v0 [] B val vals' pend' []) ∧ ((∀ j, pend' j = false) → Parts δ R S st v0 [] B val vals' pend' [δ.map fun d => some (val d)] ∧ (List.range δ.length).map vals' = δ.map fun d => some (val d)) := by
  have hi : pend i = true := (D.pendB i).2 ⟨e, List.mem_cons_self, he⟩
  have hc : calls = [] := by
    rcases D.callsN with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · exact h1
    · rw [h2 i] at hi; cases hi
  have main : ∀ cs, (cs = [] ∧ ((∀ i, pend' i = false) → ∀ d, d ∈ δ → val d = v0 d) ∨ cs = [δ.map fun d => some (val d)] ∧ (∀ i, pend' i = false) ∧ ∀ e, e ∈ ([] : List (Nat × Value)) → ∀ d, ¬ S e.1 d) → Parts δ R S st v0 [] B val vals' pend' cs := by
    intro cs hcs
    refine ⟨D.a, fun e h => D.b e (List.mem_cons_of_mem _ h), D.countA, fun x d h => (count_tail (D.countB x d h)).1, fun j => ?_, fun e h => D.value e (List.mem_cons_of_mem _ h), fun j d h1 h2 => ?_, fun _ h => (nomatch h), hcs⟩
    · rw [hp]
      split
      · next e2 =>
        subst e2
        refine ⟨fun h => (nomatch h), fun ⟨e', h1, h2⟩ => absurd (K.uniqR _ _ _ h2 he) ((count_tail (D.countB _ _ he)).2 rfl e' h1)⟩
      · next e2 =>
        rw [D.pendB]
        refine ⟨fun ⟨e', h1, h2⟩ => ?_, fun ⟨e', h1, h2⟩ => ⟨e', List.mem_cons_of_mem _ h1, h2⟩⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd (K.oneR _ _ _ h2 he) e2
        · exact ⟨e', h1, h2⟩
    · rw [hv]; rw [hp] at h2
      split
      · next e2 =>
        subst e2
        have := K.r _ _ he; rw [h1] at this
        rw [Option.some.inj this, D.value e List.mem_cons_self _ he]
      · next e2 => rw [ite_eq_right e2] at h2; exact D.valsN j d h1 h2
  refine ⟨⟨hi, hc⟩, fun ⟨j, hj⟩ => main _ (.inl ⟨rfl, fun h => by rw [h j] at hj; cases hj⟩), fun h => ?_⟩
  have P := main [δ.map fun d => some (val d)] (.inr ⟨rfl, h, fun _ h => (nomatch h)⟩)
  refine ⟨P, List.ext_getElem? fun j => ?_⟩
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hj : j < δ.length
  · rw [List.getElem?_range hj, List.getElem?_eq_getElem hj]
    simp only [Option.map_some]; rw [P.valsN j _ (List.getElem?_eq_getElem hj) (h j)]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]; rfl

end

/-- The records of the period `P`, and those of the started periods of the stores `δ` at the store `a`. -/
def kindR (w : World) (P x i : Nat) : Prop := x < w.nsub ∧ (w.sub x).tgt = .dep P i
def kindS (w : World) (a : Nat) (δ : List Nat) (x d : Nat) : Prop := x < w.nsub ∧ d ∈ δ ∧ (w.sub x).store = a ∧ ∃ q j, (w.store d).stop = some (.period q) ∧ (w.sub x).tgt = .dep q j

/-- `s` is not a derived store: a `writable` or `readable` one. -/
def Root (w : World) (s : Nat) : Prop := ∀ ds sg f au, (w.store s).kind ≠ .derived ds sg f au

/-- The stores `U` do not depend on `a`: `a` is none of them, and the dependencies of a derived one are again in `U`. -/
structure Aside (w : World) (a : Nat) (U : Nat → Prop) : Prop where
  not : ¬ U a
  deps : ∀ s, U s → ∀ ds sg f au, (w.store s).kind = .derived ds sg f au → ∀ c : Nat, Value.store c ∈ ds → U c

/-- The dependencies of the period `q` are the store `a`, once, and any stores in `U`. -/
def Direct (w : World) (U : Nat → Prop) (a q : Nat) : Prop := ∃ j : Nat, (w.deps q)[j]? = some (Value.store a) ∧ ∀ (i c : Nat), (w.deps q)[i]? = some (Value.store c) → i ≠ j → U c

theorem Aside.per {U : Nat → Prop} {a q c i : Nat} (A : Aside w a U) (h : U (w.per q).store) (hc : (w.deps q)[i]? = some (Value.store c)) : U c := by
  have hm := List.mem_of_getElem? hc
  unfold World.deps at hm
  split at hm
  · next ds sg f au e => exact A.deps _ h ds sg f au e c hm
  · cases hm

theorem Aside.same {U : Nat → Prop} {a : Nat} (A : Aside w a U) (h : Same w w') : Aside w' a U :=
  ⟨A.not, fun s hs ds sg f au e => A.deps s hs ds sg f au (by rw [← (h.store s).1]; exact e)⟩

/-- What holds during the delivery of a `set` of the store `a`: `P` is a period of a store with the dependencies `δ`, each of which is derived directly from `a`, or is a store in `U`, which do not depend on `a`; `v0` are the values before. -/
structure Diamond (U : Nat → Prop) (a P : Nat) (δ : List Nat) (v0 : Nat → Value) (w : World) (l : List Ev) : Prop where
  dep : w.deps P = δ.map .store
  lt : P < w.nper
  aside : Aside w a U
  src : ∀ d, d ∈ δ → d ≠ a ∧ (U d ∨ ∃ q, (w.store d).stop = some (.period q) ∧ Direct w U a q ∧ (w.per q).store = d)
  root : ∀ p ds sg f au, (w.store (w.per p).store).kind = .derived ds sg f au → (w.per p).store ≠ a
  settled : Settled w
  self : ∀ i sid, sid < w.nsub → (w.sub sid).tgt = .dep P i → sid ∈ (w.store (w.sub sid).store).subs
  recs : ∀ i, i < δ.length → ∃ sid, sid < w.nsub ∧ (w.sub sid).tgt = .dep P i
  other : ∀ q, (w.per q).started = false → fnCalls l q = []
  started : (w.per P).started = true
  from_ : ∀ e, e ∈ rest w → ¬ U (w.sub e.1).store
  parts : ∃ A B, rest w = A ++ B ∧ Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A B (fun s => (w.store s).value) (w.per P).vals (w.per P).pending (fnCalls l P)

theorem Diamond.kinds {U : Nat → Prop} {a P : Nat} {δ : List Nat} {v0 : Nat → Value} {l : List Ev} (I : Inv w) (D : Diamond U a P δ v0 w l) : Kinds δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) a := by
  have S := I.shape
  -- the record of a dependency at `a`
  have hs : ∀ x d, d ∈ δ → ∀ q j, x < w.nsub → (w.sub x).store = a → (w.store d).stop = some (.period q) → (w.sub x).tgt = .dep q j →
      (w.per q).store = d ∧ ∀ x' j', x' < w.nsub → (w.sub x').store = a → (w.sub x').tgt = .dep q j' → x = x' := by
    intro sid d h2 q j h1 h0 h3 h4
    have hqd := (I.shape.began _ _ (I.shape.stop _ _ h3)).2
    refine ⟨hqd, fun x' j' h1' h0' h4' => ?_⟩
    rcases (D.src d h2).2 with h5 | ⟨q', a1, ⟨j0, a2, a3⟩, _⟩
    · exact absurd (h0 ▸ D.aside.per (hqd ▸ h5) (S.dep sid h1 q j h4).2) D.aside.not
    · rw [h3] at a1; cases a1
      have b1 := (S.dep sid h1 q j h4).2
      have b2 := (S.dep x' h1' q j' h4').2
      rw [h0] at b1; rw [h0'] at b2
      have e1 : j = j0 := Classical.byContradiction fun h => D.aside.not (a3 j a b1 h)
      have e2 : j' = j0 := Classical.byContradiction fun h => D.aside.not (a3 j' a b2 h)
      subst e1; subst e2
      exact S.uniq _ _ h1 h1' q _ h4 h4'
  refine ⟨fun x i h => ?_, fun x d h => ⟨h.2.1, h.2.2.1⟩, fun h => (D.src a h).1 rfl, ?_, ?_, ?_, fun x x' i h h' => S.uniq x x' h.1 h'.1 P i h.2 h'.2⟩
  · have := (S.dep x h.1 P i h.2).2
    rw [D.dep, List.getElem?_map] at this
    cases h : δ[i]? with
    | none => rw [h] at this; cases this
    | some d => rw [h] at this; cases this; rfl
  · rintro x d d' ⟨h1, h2, h0, q, j, h3, h4⟩ ⟨_, h2', _, q', j', h3', h4'⟩
    rw [h4] at h4'; cases h4'
    exact (hs x d h2 q j h1 h0 h3 h4).1.symm.trans (hs x d' h2' q j h1 h0 h3' h4).1
  · rintro x x' d ⟨h1, h2, h0, q, j, h3, h4⟩ ⟨h1', _, h0', q', j', h3', h4'⟩
    rw [h3] at h3'; cases h3'
    exact (hs x d h2 q j h1 h0 h3 h4).2 x' j' h1' h0' h4'
  · rintro x i i' ⟨_, h⟩ ⟨_, h'⟩; rw [h] at h'; cases h'; rfl

theorem Diamond.step {U : Nat → Prop} {a P : Nat} {δ : List Nat} {v0 : Nat → Value} {w1 : World} {e : Nat × Value} {l0 l : List Ev} {t : List (Nat × Value)} (I : Inv w) (E : Extra w) (D : Diamond U a P δ v0 w l0) (hr : rest w = e :: t) (he : e.1 < w.nsub)
    (T : Iter w w1 e t l) : Diamond U a P δ v0 w1 (l0 ++ l) := by
  have K := D.kinds I
  obtain ⟨D1, D2, D0, D3, D4, D5, D6, D7, D8, D9, D10, A, B, B1, X⟩ := D
  have ⟨T1, T2, T3⟩ := T
  have hlen : (w.deps P).length = δ.length := by rw [D1]; simp
  have hdep : ∀ p, w1.deps p = w.deps p := T1.deps
  have hs := T1.store
  have hpe := T1.per
  have hsub := T1.sub
  have hex : ∀ i, i < δ.length → ∃ x, kindR w P x i := D7
  -- the period of the called callback
  have hper : ∀ p i, (w.sub e.1).tgt = .dep p i → (w.per p).started = true → (w.per p).store ≠ a ∧ ((w.per p).store ∈ δ → kindS w a δ e.1 (w.per p).store) := by
    intro p i h1 h2
    obtain ⟨_, _, ds, sg, f, au, h4⟩ := I.view.opened' p (I.shape.dep _ he p i h1).1
    refine ⟨D4 p ds sg f au h4, fun h => ⟨he, h, ?_, p, i, D5 p h2, h1⟩⟩
    -- a notification of a dependency of a store in `δ` is one of `a`
    have h5 := D10 e (by rw [hr]; exact List.mem_cons_self)
    have b1 := (I.shape.dep _ he p i h1).2
    rcases (D3 _ h).2 with h6 | ⟨q, a1, ⟨j0, a2, a3⟩, _⟩
    · exact absurd (D0.per h6 b1) h5
    · rw [D5 p h2] at a1; cases a1
      by_cases h7 : i = j0
      · subst h7; rw [a2] at b1; cases b1; rfl
      · exact absurd (a3 i _ b1 h7) h5
  -- a write of another store
  have other : ∀ {A B : List (Nat × Value)} {cs : List (List (Option Value))} {vs : Nat → Option Value} {pe : Nat → Bool} {p i : Nat} {N : List Nat} {y : Value}, (w.sub e.1).tgt = .dep p i → (w.per p).started = true → (w.per p).store ∉ δ →
      (N = [] ∧ (∀ s, (w1.store s).value = (w.store s).value) ∨ N = (if (w.store (w.per p).store).stop.isSome then (w.store (w.per p).store).subs else []) ∧ (w1.store (w.per p).store).value = y ∧ ∀ s, s ≠ (w.per p).store → (w1.store s).value = (w.store s).value) →
      Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A B (fun s => (w.store s).value) vs pe cs →
      Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A (B ++ N.map (·, y)) (fun s => (w1.store s).value) vs pe cs ∧ ∀ x, x ∈ N → ∀ i, ¬ kindR w P x i := by
    intro A B cs vs pe p i N y h1 h2 h3 h4 X
    have hst : ∀ x, x ∈ N → (w.sub x).store = (w.per p).store := by
      intro x hx
      rcases h4 with ⟨rfl, _⟩ | ⟨h4, _⟩
      · cases hx
      · rw [h4] at hx; split at hx
        · exact (I.shape.subLt _ _ hx).2
        · cases hx
    have hR : ∀ x, x ∈ N → ∀ i, ¬ kindR w P x i := fun x hx i h => h3 (by rw [← hst x hx]; exact List.mem_of_getElem? (K.r x i h))
    refine ⟨X.write hR (fun x hx d h => ?_) (fun d hd => ?_) K fun x hx => by rw [hst x hx]; exact h3, hR⟩
    · exact (hper p i h1 h2).1 (by rw [← hst x hx]; exact (K.s x d h).2)
    · rcases h4 with ⟨_, h4⟩ | ⟨_, _, h4⟩
      · exact h4 d
      · exact h4 d (by rintro rfl; exact h3 hd)
  have hc0 : ∀ p, p ≠ P → ∀ {v : List (List (Option Value))}, (∀ q, fnCalls l q = if q = p then v else []) → fnCalls (l0 ++ l) P = fnCalls l0 P := by
    intro p hp v h; rw [fnCalls_append, h, ite_eq_right (Ne.symm hp), List.append_nil]
  have hb : ∀ {b c : Bool}, (b = true ↔ c = true) → b = c := by intro b c; cases b <;> cases c <;> simp
  have core : ∃ A B, rest w1 = A ++ B ∧ Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A B (fun s => (w1.store s).value) (w1.per P).vals (w1.per P).pending (fnCalls (l0 ++ l) P) := by
    by_cases hR : ∃ i, (w.sub e.1).tgt = .dep P i
    · -- a notification of a dependency
      obtain ⟨i, hi⟩ := hR
      have hkR : kindR w P e.1 i := ⟨he, hi⟩
      cases A with
      | cons e' A => rw [hr] at B1; cases B1; exact absurd hkR (X.a e List.mem_cons_self i)
      | nil =>
      cases B with
      | nil => rw [hr] at B1; cases B1
      | cons e' B =>
      rw [hr] at B1; cases B1
      have hv : ∀ j, (w1.per P).vals j = if j = i then some e.2 else (w.per P).vals j := by
        intro j; rw [T2, hi]; simp only [Target.dep.injEq, true_and, eq_comm]
      rcases T3 with ⟨a1, a2, a3, a4, a5⟩ | ⟨p, i', N, y, a1, a2, a3, a4, a5, a6, a7⟩
      · have hp : ∀ j, (w1.per P).pending j = if j = i then false else (w.per P).pending j := by
          intro j; rw [a2, hi]; simp only [Target.dep.injEq, true_and, eq_comm]
        obtain ⟨⟨_, h1⟩, h2, _⟩ := X.take hkR hv hp K
        obtain ⟨j, _, hj⟩ := a5 P i hi D9
        refine ⟨[], t, a1, ?_⟩
        rw [fnCalls_append, h1, a4, funext a3]; exact h2 ⟨j, hj⟩
      · rw [hi] at a1; cases a1
        have hnD : (w.per P).store ∉ δ := fun h => X.b e List.mem_cons_self _ ((hper P i hi a2).2 h)
        have hp : ∀ j, (if j = i then false else (w.per P).pending j) = false := by
          intro j; split
          · rfl
          · next h =>
            by_cases hj : j < (w.deps P).length
            · exact a3 j hj h
            · refine Bool.eq_false_iff.2 fun h' => ?_
              obtain ⟨e', _, h''⟩ := (X.pendB j).1 h'
              exact hj (by rw [hlen]; exact (List.getElem?_eq_some_iff.1 (K.r _ _ h'')).1)
        obtain ⟨⟨_, h1⟩, _, h2⟩ := X.take hkR hv (pend' := fun j => if j = i then false else (w.per P).pending j) (fun _ => rfl) K
        obtain ⟨h3, h4⟩ := h2 hp
        obtain ⟨h5, h6⟩ := other hi a2 hnD a7 h3
        refine ⟨[], _, a5, ?_⟩
        have hpe : (w1.per P).pending = fun j => if j = i then false else (w.per P).pending j := by
          funext j; rw [hp]
          refine Bool.eq_false_iff.2 fun h => ?_
          rcases (a6 P j).1 h with ⟨h7, h8⟩ | ⟨x, h7, h8⟩
          · have := hp j
            rw [ite_eq_right (by rintro rfl; exact h7 hi), h8] at this; cases this
          · refine h6 x h7 j ⟨?_, h8⟩
            rcases a7 with ⟨rfl, _⟩ | ⟨h9, _⟩
            · cases h7
            · rw [h9] at h7; split at h7
              · exact (I.shape.subLt _ _ h7).1
              · cases h7
        have hcall : fnCalls (l0 ++ l) P = [δ.map fun d => some (w.store d).value] := by
          rw [fnCalls_append, h1, a4, ite_eq_left rfl, hlen, h4]; rfl
        have hval : (δ.map fun d => some (w1.store d).value) = δ.map fun d => some (w.store d).value := by
          refine List.map_congr_left fun d hd => ?_
          rcases a7 with ⟨_, h9⟩ | ⟨_, _, h9⟩
          · rw [h9]
          · rw [h9 d (by rintro rfl; exact hnD hd)]
        rw [hpe, hcall]; exact h5
    · -- another notification
      have hnR : ∀ i, ¬ kindR w P e.1 i := fun i h => hR ⟨i, h.2⟩
      have hv : (w1.per P).vals = (w.per P).vals := by funext j; rw [T2, ite_eq_right fun h => hR ⟨j, h⟩]
      rcases T3 with ⟨a1, a2, a3, a4, a5⟩ | ⟨p, i, N, y, a1, a2, a3, a4, a5, a6, a7⟩
      · have hp : (w1.per P).pending = (w.per P).pending := by funext j; rw [a2, ite_eq_right fun h => hR ⟨j, h⟩]
        rw [fnCalls_append, a4, List.append_nil, hv, hp, funext a3]
        cases A with
        | cons e' A => rw [hr] at B1; cases B1; exact ⟨A, B, a1, X.skipA⟩
        | nil =>
          cases B with
          | nil => rw [hr] at B1; cases B1
          | cons e' B => rw [hr] at B1; cases B1; exact ⟨[], t, a1, X.skipB hnR⟩
      · have hpP : p ≠ P := by rintro rfl; exact hR ⟨i, a1⟩
        rw [hc0 p hpP a4, hv]
        have hlt : ∀ x, x ∈ N → x < w.nsub := by
          intro x hx
          rcases a7 with ⟨rfl, _⟩ | ⟨h9, _⟩
          · cases hx
          · rw [h9] at hx; split at hx
            · exact (I.shape.subLt _ _ hx).1
            · cases hx
        have hp : ∀ j, (w1.per P).pending j = true ↔ (w.per P).pending j = true ∨ ∃ x, x ∈ N ∧ kindR w P x j := by
          intro j; rw [a6]
          exact ⟨fun h => h.imp (·.2) fun ⟨x, h1, h2⟩ => ⟨x, h1, hlt x h1, h2⟩, fun h => h.imp (fun h => ⟨fun h' => hR ⟨j, h'⟩, h⟩) fun ⟨x, h1, h2⟩ => ⟨x, h1, h2.2⟩⟩
        by_cases hd : (w.per p).store ∈ δ
        · -- the notification is for a dependency
          have hkS := (hper p i a1 a2).2 hd
          cases A with
          | nil =>
            cases B with
            | nil => rw [hr] at B1; cases B1
            | cons e' B => rw [hr] at B1; cases B1; exact absurd hkS (X.b e List.mem_cons_self _)
          | cons e' A =>
            rw [hr] at B1; cases B1
            rcases a7 with ⟨rfl, h9⟩ | ⟨h9, h10, h11⟩
            · refine ⟨A, B, by rw [a5]; simp, ?_⟩
              have : (w1.per P).pending = (w.per P).pending := by funext j; exact hb ((hp j).trans (by simp))
              rw [this, funext h9]; exact X.skipA
            · rw [D5 p a2] at h9; simp only [Option.isSome_some, ite_true] at h9
              refine ⟨A, _, by rw [a5]; exact List.append_assoc _ _ _, X.dep hkS (h9 ▸ E.nodup _) (fun x hx => ?_) (fun x j h1 h2 => ?_) hex h10 h11 hp K⟩
              · rw [h9] at hx; exact (I.shape.subLt _ _ hx).2
              · have := D6 j x h1.1 h1.2
                rw [h9]; rw [h2] at this; exact this
        · have fin : ∀ {A B : List (Nat × Value)}, Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A B (fun s => (w.store s).value) (w.per P).vals (w.per P).pending (fnCalls l0 P) →
              Parts δ (kindR w P) (kindS w a δ) (fun x => (w.sub x).store) v0 A (B ++ N.map (·, y)) (fun s => (w1.store s).value) (w.per P).vals (w1.per P).pending (fnCalls l0 P) := by
            intro A B X
            obtain ⟨h1, h2⟩ := other a1 a2 hd a7 X
            have : (w1.per P).pending = (w.per P).pending := by
              funext j; exact hb ((hp j).trans ⟨fun h => h.elim id fun ⟨x, h3, h4⟩ => absurd h4 (h2 x h3 j), .inl⟩)
            rw [this]; exact h1
          cases A with
          | cons e' A => rw [hr] at B1; cases B1; exact ⟨A, _, by rw [a5]; exact List.append_assoc _ _ _, fin X.skipA⟩
          | nil =>
            cases B with
            | nil => rw [hr] at B1; cases B1
            | cons e' B => rw [hr] at B1; cases B1; exact ⟨[], _, a5, fin (X.skipB hnR)⟩
  refine ⟨by rw [hdep]; exact D1, by rw [T1.nper]; exact D2, D0.same T1, fun d hd => ?_, fun p ds sg f au h => ?_, fun p h => ?_, fun i sid h1 h2 => ?_, fun i hi => ?_, fun q h => ?_, by rw [(hpe P).2]; exact D9, fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := D3 d hd
    refine ⟨h1, h2.imp id ?_⟩
    rintro ⟨q, h2, ⟨j, h3, h5⟩, h4⟩
    exact ⟨q, by rw [(hs d).2.2]; exact h2, ⟨j, by rw [hdep]; exact h3, fun i c h h' => by rw [hdep] at h; exact h5 i c h h'⟩, by rw [(hpe q).1]; exact h4⟩
  · rw [(hpe p).1] at h ⊢; rw [(hs _).1] at h; exact D4 p ds sg f au h
  · rw [(hpe p).2] at h; rw [(hpe p).1, (hs _).2.2]; exact D5 p h
  · rw [hsub] at h2 ⊢; rw [(hs _).2.1]; exact D6 i sid (T1.nsub ▸ h1) h2
  · obtain ⟨sid, h1, h2⟩ := D7 i hi; exact ⟨sid, by rw [T1.nsub]; exact h1, by rw [hsub]; exact h2⟩
  · rw [(hpe q).2] at h
    rw [fnCalls_append, D8 q h, List.nil_append]
    rcases T3 with ⟨_, _, _, h4, _⟩ | ⟨p, i, N, y, _, h2, _, h4, _⟩
    · exact h4 q
    · rw [h4]; refine ite_eq_right ?_; rintro rfl; rw [h] at h2; cases h2
  · rw [hsub]
    have old : ∀ x, x ∈ t → ¬ U (w.sub x.1).store := fun x h => D10 x (by rw [hr]; exact List.mem_cons_of_mem _ h)
    rcases T3 with ⟨a1, _⟩ | ⟨p, i, N, y, a1, a2, _, _, a5, _, a7⟩
    · rw [a1] at hx; exact old x hx
    · rw [a5] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact old x hx
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        rcases a7 with ⟨rfl, _⟩ | ⟨h9, _⟩
        · cases hz
        · rw [h9] at hz; split at hz
          · dsimp only; rw [(I.shape.subLt _ _ hz).2]
            exact fun h => D10 e (by rw [hr]; exact List.mem_cons_self) (D0.per h (I.shape.dep _ he p i a1).2)
          · cases hz
  · have k1 : kindR w1 P = kindR w P := by unfold kindR; rw [hsub, T1.nsub]
    have k2 : kindS w1 a δ = kindS w a δ := by funext x d; unfold kindS; rw [hsub, T1.nsub, (hs d).2.2]
    rw [k1, k2, hsub]; exact core

/-! ## A call of `set` -/

theorem Settled.same (S : Settled w) (h : Same w w') : Settled w' := by
  intro p hp; rw [(h.per p).2] at hp; rw [(h.per p).1, (h.store _).2.2]; exact S p hp

/-- A call `a.set(v)` with a new value outside of a delivery, with quiet callbacks, when no function throws. `w1` is the state after step 6 of StoreSet: `a` has the value `v`, and its subscribers are marked and queued. A property that holds then, and that every notification keeps, holds after the call. -/
theorem set_ind (P : World → List Ev → Prop)
    (hP : ∀ w w1 e l0 l, Inv w → Extra w → Quiet H M w → P w l0 → rest w = e :: w.queue.drop (w.idx + 1) → e.1 < w.nsub → Iter w w1 e (w.queue.drop (w.idx + 1)) l → P w1 (l0 ++ l))
    {a : Nat} {v x : Value} (h : Reach w) (Q : Quiet H M w) (hq : w.queue = []) (hr : run H k (.call .user (.fn (.set a)) [v]) w = some (.ok x, w'))
    (h0 : ∀ w1, Same w w1 → (∀ q j, (w1.per q).vals j = (w.per q).vals j) → (w1.store a).value = v → (∀ s, s ≠ a → (w1.store s).value = (w.store s).value) →
      rest w1 = (if (w.store a).stop.isSome then (w.store a).subs else []).map (·, v) →
      (∀ q j, (w1.per q).pending j = true ↔ ∃ s, s ∈ (if (w.store a).stop.isSome then (w.store a).subs else []) ∧ (w.sub s).tgt = .dep q j) → P w1 []) :
    ∃ l, w'.log = w.log ++ l ∧ (((w.store a).value.safeEq v = true ∧ w'.store = w.store ∧ ∀ p, fnCalls l p = []) ∨
      (w.store a).value.safeEq v = false ∧ ∃ w2 l2, rest w2 = [] ∧ P w2 l2 ∧ w'.store = w2.store ∧ ∀ p, fnCalls l p = fnCalls l2 p) := by
  have I := h.inv
  cases k with
  | zero => cases hr
  | succ k =>
  rw [run] at hr
  simp only [step] at hr
  rcases finish_some hr with ⟨x', w3, rfl', h1, rfl⟩ | ⟨e, _, h1, _⟩
  rotate_left
  · cases h1
  split at h1
  rotate_left
  · cases h1
  next hc =>
  have ha : a < w.nstore := of_decide_eq_true hc
  cases k with
  | zero => cases h1
  | succ k =>
  rw [run] at h1
  simp only [step, arg, List.getElem?_cons_zero, Option.getD_some] at h1
  have c0 := Change.note (b := 0) (m := 0) w (.call .user (.fn (.set a)) [v]) trivial
  have I0 := c0.inv I
  have E0 := c0.extra I h.extra
  generalize hw0 : w.note (.call .user (.fn (.set a)) [v]) = w0 at *
  have e1 : w0.store = w.store ∧ w0.sub = w.sub ∧ w0.per = w.per ∧ w0.queue = w.queue ∧ w0.idx = w.idx ∧ w0.nsub = w.nsub ∧ w0.nper = w.nper ∧ w0.nstore = w.nstore ∧ w0.log = w.log ++ [.call .user (.fn (.set a)) [v]] := by
    subst hw0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := e1
  rcases set_run h1 with ⟨h2, _, h3⟩ | ⟨h2, _, _, h3⟩
  · refine ⟨[.call .user (.fn (.set a)) [v], .ret .user x'], ?_, .inl ⟨by rw [← b1]; exact h2, by rw [h3]; exact b1, fun _ => rfl⟩⟩
    rw [h3]; show w0.log ++ _ = _; rw [b9]; simp
  · obtain ⟨N, U⟩ := published w0 a v
    obtain ⟨es, U1, U2, _⟩ := U.log
    have c1 := Change.publish (b := 0) (m := 0) w0 a v (by rw [b8]; exact ha) (.inl ⟨.user, [v], by rw [b9]; exact List.getLast?_concat, rfl⟩)
    have I1 := c1.inv I0
    have E1 := c1.extra I0 E0
    generalize w0.publish a v = w1 at *
    have hN : N = if (w.store a).stop.isSome then (w.store a).subs else [] := by rw [U.live, b1]
    have hidx : w.idx = 0 := by have := I.queue.idx; rw [hq] at this; simpa using this
    have hS : Same w w1 := by
      refine ⟨by rw [U.sub, b2], by rw [U.nsub, b6], by rw [U.nper, b7], by rw [U.nstore, b8], fun s => ?_, fun p => by rw [(U.per p).1, (U.per p).2.1, b3]; exact ⟨rfl, rfl⟩⟩
      rw [U.store, b1]; simp only [upd]; split
      · next e => subst e; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    have Q1 : Quiet H M w1 := Q.same hS fun q c h => Q.cleanup q c (by rw [← h, (U.per q).2.2.2.2, b3])
    have hrest : rest w1 = N.map (·, v) := by unfold rest; rw [U.queue, U.idx, b4, b5, hq, hidx]; rfl
    have hP1 := h0 w1 hS (fun q j => by rw [(U.per q).2.2.1, b3]) (by rw [U.store]; simp [upd]) (fun s hs => by rw [U.store, b1]; simp [upd, hs]) (by rw [hrest, hN]) (fun q j => by
      rw [U.pend, b2, ← hN, b3]
      refine ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
      obtain ⟨e, h4, _⟩ := I.queue.pend q j h
      rw [hq] at h4; simp at h4)
    have fes : ∀ p, fnCalls es p = [] := by
      intro p; simp only [fnCalls, List.filterMap_eq_nil_iff]; intro e he; obtain ⟨_, _, rfl⟩ := U2 e he; rfl
    have fin : ∀ {w2 : World} {l2 : List Ev}, rest w2 = [] → P w2 l2 → w3.store = w2.store → w3.log = w1.log ++ l2 → ∃ l, (w3.note (.ret .user x')).log = w.log ++ l ∧ (((w.store a).value.safeEq v = true ∧ (w3.note (.ret .user x')).store = w.store ∧ ∀ p, fnCalls l p = []) ∨
        (w.store a).value.safeEq v = false ∧ ∃ w2 l2, rest w2 = [] ∧ P w2 l2 ∧ (w3.note (.ret .user x')).store = w2.store ∧ ∀ p, fnCalls l p = fnCalls l2 p) := by
      intro w2 l2 h4 h5 h6 h7
      refine ⟨[.call .user (.fn (.set a)) [v]] ++ ([.wrote a v (w0.store a).stop.isSome] ++ es ++ l2) ++ [.ret .user x'], ?_, .inr ⟨by rw [← b1]; exact h2, w2, l2, h4, h5, h6, fun p => ?_⟩⟩
      · show w3.log ++ _ = _; rw [h7, U1, b9]; simp
      · rw [fnCalls_append, fnCalls_append, fnCalls_append, fnCalls_append, fes]; simp [fnCalls]
    rcases h3 with ⟨_, rfl, h3⟩ | ⟨k', _, _, _, h3⟩
    · have : N = [] := by
        rcases h3 with h3 | h3
        · rw [hN, ← b1, h3]; rfl
        · exact absurd (b4.trans hq) h3
      exact fin (by rw [hrest, this]; rfl) hP1 rfl (by simp)
    · obtain ⟨w2, l, _, a2, a3, a4, a5⟩ := drain_ind P hP k' I1 E1 Q1 hP1 h3
      exact fin (l2 := l) a2 (by simpa using a3) (by rw [a4]; rfl) (by rw [a4]; exact a5)

/-! ## Once -/

/-- **lib.store.derived.glitch-free**, second part: `D` is a started derived store with the dependencies `δ` (any number of them, the same one may occur twice). Each of them is a started derived store with `a` as a dependency, once, and with any other dependencies in `U`, or it is a store in `U`, where `U` are stores that do not depend on `a`, directly or not.
    The other stores, callbacks and subscribers are arbitrary, but the callbacks write no stores, except that a manual one may call `set` of its own store once (`Quiet`).
    When `a.set(v)` is called outside of a delivery and no function throws, then either no dependency gets a new value and the callback of `D` is not called, or it is called exactly once, with the values that all the dependencies have after the call.
    (`Messy`, `Missed`: no store was subscribed or written before in a function that starts or stops it. `Settled`: no start of a derived store threw.) -/
theorem once (h : Reach w) (hm : ¬ Messy w.log) (hS : Settled w) (Q : Quiet H M w) (hq : w.queue = []) {a : Nat} (ha : Root w a) {U : Nat → Prop} (hU : Aside w a U)
    {D P : Nat} {δ : List Nat} {sg : Bool} {f : Value} {au : Bool} (hD : (w.store D).kind = .derived (δ.map .store) sg f au) (hP : Running w D P)
    (hδ : ∀ d, d ∈ δ → d ≠ a ∧ (U d ∨ ∃ q, Running w d q ∧ Direct w U a q)) (hmiss : ∀ i d, δ[i]? = some d → ¬ Missed w.log d P i)
    {v x : Value} (hr : run H k (.call .user (.fn (.set a)) [v]) w = some (.ok x, w')) :
    ∃ l, w'.log = w.log ++ l ∧ (∀ q, (w.per q).store = D → q ≠ P → fnCalls l q = []) ∧
      ((fnCalls l P = [] ∧ ∀ d, d ∈ δ → (w'.store d).value = (w.store d).value) ∨ fnCalls l P = [δ.map fun d => some (w'.store d).value]) := by
  have I := h.inv
  have hPD := hP.store I
  have hdP : w.deps P = δ.map .store := by simp only [World.deps, hPD, hD]
  obtain ⟨hPl, hrec⟩ := hP.recs I
  rw [hdP, List.length_map] at hrec
  have hsrc : ∀ d, d ∈ δ → d ≠ a ∧ (U d ∨ ∃ q, (w.store d).stop = some (.period q) ∧ Direct w U a q ∧ (w.per q).store = d) :=
    fun d hd => ⟨(hδ d hd).1, (hδ d hd).2.imp_right fun ⟨q, h1, h2⟩ => ⟨q, h1.stop, h2, h1.store I⟩⟩
  have hns : ∀ q, (w.per q).store = D → q ≠ P → (w.per q).started = false := by
    intro q h1 h2; refine Bool.eq_false_iff.2 fun h3 => h2 ?_
    have := hS q h3; rw [h1, hP.stop] at this; cases this; rfl
  obtain ⟨l, h1, h2⟩ := set_ind (fun w1 l => Diamond U a P δ (fun s => (w.store s).value) w1 l ∧ Same w w1) (fun w w1 e l0 l I E _ D hr he T => ⟨D.1.step I E hr he T, D.2.trans T.same⟩) h Q hq hr (fun w1 T hv hva hvo hrest hpend => by
    refine ⟨?_, T⟩
    have hdeps := T.deps
    have hrec' : ∀ x i, x < w.nsub → (w.sub x).tgt = .dep P i → δ[i]? = some (w.sub x).store := by
      intro x i h1 h2
      have := (I.shape.dep x h1 P i h2).2
      rw [hdP, List.getElem?_map] at this
      cases h : δ[i]? with
      | none => rw [h] at this; cases this
      | some d => rw [h] at this; cases this; rfl
    have hnR : ∀ x, x ∈ (if (w.store a).stop.isSome then (w.store a).subs else []) → ∀ i, (w.sub x).tgt ≠ .dep P i := by
      intro x hx i hi
      split at hx
      · obtain ⟨h3, h4⟩ := I.shape.subLt _ _ hx
        exact (hsrc _ (List.mem_of_getElem? (hrec' x i h3 hi))).1 h4
      · cases hx
    refine ⟨by rw [hdeps]; exact hdP, by rw [T.nper]; exact hPl, hU.same T, fun d hd => ?_, fun p ds sg f au h => ?_, hS.same T, fun i sid h1 h2 => ?_, fun i hi => ?_, fun _ _ => rfl, by rw [(T.per P).2]; exact hP.started, fun e he => ?_, _, [], by rw [hrest]; exact (List.append_nil _).symm, ?_⟩
    · obtain ⟨h1, h2⟩ := hsrc d hd
      refine ⟨h1, h2.imp id ?_⟩
      rintro ⟨q, h2, ⟨j, h3, h5⟩, h4⟩
      exact ⟨q, by rw [(T.store d).2.2]; exact h2, ⟨j, by rw [hdeps]; exact h3, fun i c h h' => by rw [hdeps] at h; exact h5 i c h h'⟩, by rw [(T.per q).1]; exact h4⟩
    · rintro e; rw [e, (T.store _).1] at h; exact ha _ _ _ _ h
    · rw [T.sub] at h2 ⊢; rw [(T.store _).2.1]; exact I.shape.held sid (T.nsub ▸ h1) P i h2 hP.opened
    · obtain ⟨sid, h1, h2, _⟩ := hrec i hi; exact ⟨sid, by rw [T.nsub]; exact h1, by rw [T.sub]; exact h2⟩
    · rw [hrest] at he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      split at hx
      · rw [T.sub]; dsimp only; rw [(I.shape.subLt _ _ hx).2]; exact hU.not
      · cases hx
    · refine ⟨fun e he i => ?_, fun _ h => (nomatch h), fun x d _ => ?_, fun _ _ _ => Nat.zero_le _, fun i => ?_, fun _ h => (nomatch h), fun i d h1 _ => ?_, fun _ _ _ _ _ h => (nomatch h), .inl ⟨rfl, fun _ d hd => hvo d (hsrc d hd).1⟩⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        rintro ⟨_, h1⟩; rw [T.sub] at h1; exact hnR x hx i h1
      · refine count_new ?_ v x
        split
        · exact h.extra.nodup a
        · exact List.nodup_nil
      · rw [hpend]
        exact ⟨fun ⟨x, h1, h2⟩ => absurd h2 (hnR x h1 i), fun ⟨_, h1, _⟩ => (nomatch h1)⟩
      · obtain ⟨sid, h2, h3, h4, h5⟩ := hrec i (List.getElem?_eq_some_iff.1 h1).1
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h4
        have e := hrec' sid i h2 h3; rw [h1] at e; cases e
        have := I.queue.current hm sid h2 P i z h3 h5 hz (hmiss i _ h1)
        rw [hq, List.drop_nil] at this
        rw [hv, hz, hvo _ (hsrc _ (List.mem_of_getElem? h1)).1]; exact congrArg some this)
  refine ⟨l, h1, ?_⟩
  rcases h2 with ⟨_, h3, h4⟩ | ⟨_, w2, l2, h3, ⟨h4, hT⟩, h5, h6⟩
  · exact ⟨fun q _ _ => h4 q, .inl ⟨h4 P, fun d _ => by rw [h3]⟩⟩
  · refine ⟨fun q h7 h8 => by rw [h6]; exact h4.other q (by rw [(hT.per q).2]; exact hns q h7 h8), ?_⟩
    · obtain ⟨A, B, h7, X⟩ := h4.parts
      rw [h3] at h7
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h7.symm
      rw [h5, h6]
      have hp : ∀ i, (w2.per P).pending i = false := fun i => Bool.eq_false_iff.2 fun h => by obtain ⟨_, h, _⟩ := (X.pendB i).1 h; cases h
      exact X.callsN.imp (fun ⟨h, h'⟩ => ⟨h, h' hp⟩) (·.1)

/-! ## In order -/

/-- **lib.store.derived.reentrant-write**, for all queued values: `P` is the period of a started derived store whose only dependency is the store `a`, and `ρ` its record. In a delivery (whatever was written before, for example by a subscriber of `a` that wrote `a` again while the notifications of an earlier
    write were queued), when no function throws and the remaining callbacks write no store but at most their own once (`Quiet`), the callback is called once for each queued notification of `ρ`, in the order of the queue, with the value of that notification: first with the earlier values, although `a` already has the last one. -/
theorem in_order (h : Reach w) (Q : Quiet H M w) {a P ρ : Nat} {st : Value} (ha : (w.store a).kind = .writable st) (hP : (w.per P).started = true) (hd : w.deps P = [.store a]) (hρ : ρ < w.nsub) (ht : (w.sub ρ).tgt = .dep P 0)
    {x : Value} (hr : run H k .drain w = some (.ok x, w')) :
    ∃ l, w'.log = w.log ++ l ∧ fnCalls l P = ((rest w).filter (·.1 = ρ)).map fun e => [some e.2] := by
  obtain ⟨w1, l, I1, h1, ⟨_, h2⟩, h3, h4⟩ := drain_ind (H := H) (M := M) (fun w1 l => Same w w1 ∧ fnCalls l P ++ ((rest w1).filter (·.1 = ρ)).map (fun e => [some e.2]) = ((rest w).filter (·.1 = ρ)).map fun e => [some e.2])
    (fun u u1 e l0 l I E _ ⟨S, D⟩ hr he T => by
      refine ⟨S.trans T.same, ?_⟩
      rw [← D, hr, fnCalls_append]
      have hst : ∀ q, (u.per q).started = (w.per q).started := fun q => (S.per q).2
      have hsub := S.sub
      have hρu : (u.sub ρ).store = a := by
        have := (I.shape.dep ρ (by rw [S.nsub]; exact hρ) P 0 (by rw [hsub]; exact ht)).2
        rw [S.deps, hd] at this; simpa using this.symm
      have hidx : ∀ i, (u.sub e.1).tgt = .dep P i → i = 0 ∧ e.1 = ρ := by
        intro i h
        have h1 := (I.shape.dep e.1 he P i h).2
        rw [S.deps, hd] at h1
        cases i with
        | zero => exact ⟨rfl, I.shape.uniq _ _ he (by rw [S.nsub]; exact hρ) P 0 h (by rw [hsub]; exact ht)⟩
        | succ i => simp at h1
      -- the new notifications are not for `ρ`
      have new : ∀ {p i N y}, (u.sub e.1).tgt = .dep p i → (N = [] ∧ (∀ s, (u1.store s).value = (u.store s).value) ∨ N = (if (u.store (u.per p).store).stop.isSome then (u.store (u.per p).store).subs else []) ∧ (u1.store (u.per p).store).value = y ∧ ∀ s, s ≠ (u.per p).store → (u1.store s).value = (u.store s).value) →
          (N.map (·, y)).filter (fun e => decide (e.1 = ρ)) = [] := by
        intro p i N y h1 h2
        rw [List.filter_eq_nil_iff]
        intro e' he' h3
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he'
        have h3 : z = ρ := of_decide_eq_true h3
        subst h3
        rcases h2 with ⟨rfl, _⟩ | ⟨h2, _⟩
        · cases hz
        · rw [h2] at hz; split at hz
          · have h4 := (I.shape.subLt _ _ hz).2
            obtain ⟨_, _, _, _, _, _, h5⟩ := I.view.opened' p (I.shape.dep _ he p i h1).1
            rw [← h4, hρu, (S.store a).1, ha] at h5; cases h5
          · cases hz
      by_cases h : e.1 = ρ
      · have h1 : (u.sub e.1).tgt = .dep P 0 := by rw [h, hsub]; exact ht
        rcases T.what with ⟨_, a2, _, _, a5⟩ | ⟨p, i, N, y, a1, a2, a3, a4, a5, _, a7⟩
        · obtain ⟨j, h2, h3⟩ := a5 P 0 h1 (by rw [hst]; exact hP)
          rw [S.deps, hd] at h2
          have : j = 0 := by simp at h2; omega
          subst this; rw [a2, ite_eq_left h1] at h3; cases h3
        · have h2 := h1; rw [a1] at h2; cases h2
          rw [a4, ite_eq_left rfl, a5, List.filter_append, new a1 a7, List.filter_cons_of_pos (by simpa using h), S.deps, hd]
          have : (u1.per P).vals 0 = some e.2 := by rw [T.vals, ite_eq_left h1]
          simp [List.range_succ, this]
      · rcases T.what with ⟨a1, _, _, a4, _⟩ | ⟨p, i, N, y, a1, a2, a3, a4, a5, _, a7⟩
        · rw [a4, a1, List.filter_cons_of_neg (by simpa using h), List.append_nil]
        · have : P ≠ p := by rintro rfl; exact h (hidx i a1).2
          rw [a4, ite_eq_right this, a5, List.filter_append, new a1 a7, List.filter_cons_of_neg (by simpa using h), List.append_nil, List.append_nil])
    k (l0 := []) h.inv h.extra Q ⟨.refl _, by simp [fnCalls]⟩ hr
  refine ⟨l, by rw [h3]; exact h4, ?_⟩
  rw [h1] at h2
  simpa using h2

/-! ## Twice -/

/-- The records and stores of `derived([a, b], fn)` with `b` derived from `a`: `P` is its period, `q` that of `b`; `ρ0` and `ρ1` are its records at `a` and at `b`, and `σ` is that of `b` at `a`. -/
structure Long (a b P q ρ0 ρ1 σ : Nat) (w : World) : Prop where
  depP : w.deps P = [.store a, .store b]
  depq : w.deps q = [.store a]
  perq : (w.per q).store = b
  stopb : (w.store b).stop = some (.period q)
  root : ∀ p ds sg f au, (w.store (w.per p).store).kind = .derived ds sg f au → (w.per p).store ≠ a
  settled : Settled w
  startP : (w.per P).started = true
  startq : (w.per q).started = true
  r0 : ρ0 < w.nsub ∧ (w.sub ρ0).tgt = .dep P 0
  r1 : ρ1 < w.nsub ∧ (w.sub ρ1).tgt = .dep P 1 ∧ ρ1 ∈ (w.store b).subs
  s : σ < w.nsub ∧ (w.sub σ).tgt = .dep q 0

/-- The four phases: before the notification of `ρ0`; between it and that of `σ`; after that, when `b` was written; at the end. -/
inductive Phase (ρ0 ρ1 σ : Nat) (v old : Value) (q : List (Nat × Value)) (b : Value) (v0 v1 : Option Value) (p0 p1 : Bool) (calls : List (List (Option Value))) : Prop
  | one (X Y) (hq : q = X ++ (ρ0, v) :: Y) (hX : ∀ e, e ∈ X → e.1 ≠ ρ0 ∧ e.1 ≠ ρ1 ∧ e.1 ≠ σ) (hY : ∀ e, e ∈ Y → e.1 ≠ ρ0 ∧ e.1 ≠ ρ1) (hs : ∃ e, e ∈ Y ∧ e.1 = σ) (hc : (Y.map (·.1)).count σ ≤ 1) (hb : b = old) (h1 : v1 = some old) (hp : p1 = false) (hf : calls = [])
  | two (hY : ∀ e, e ∈ q → e.1 ≠ ρ0 ∧ e.1 ≠ ρ1) (hs : ∃ e, e ∈ q ∧ e.1 = σ) (hc : (q.map (·.1)).count σ ≤ 1) (hb : b = old) (h0 : v0 = some v) (h1 : v1 = some old) (hp : p0 = false ∧ p1 = false) (hf : calls = [[some v, some old]])
  | three (hY : ∀ e, e ∈ q → e.1 ≠ ρ0 ∧ e.1 ≠ σ) (hs : ∃ e, e ∈ q ∧ e.1 = ρ1) (hc : (q.map (·.1)).count ρ1 ≤ 1) (hv : ∀ e, e ∈ q → e.1 = ρ1 → e.2 = b) (h0 : v0 = some v) (hp : p0 = false) (hf : calls = [[some v, some old]])
  | four (hY : ∀ e, e ∈ q → e.1 ≠ ρ0 ∧ e.1 ≠ ρ1 ∧ e.1 ≠ σ) (hf : calls = [[some v, some old]] ∧ b = old ∨ calls = [[some v, some old], [some v, some b]])

theorem Long.same {a b P q ρ0 ρ1 σ : Nat} (D : Long a b P q ρ0 ρ1 σ w) (T : Same w w') : Long a b P q ρ0 ρ1 σ w' := by
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11⟩ := D
  refine ⟨by rw [T.deps]; exact D1, by rw [T.deps]; exact D2, by rw [(T.per q).1]; exact D3, by rw [(T.store b).2.2]; exact D4, fun p ds sg f au h => ?_, D6.same T, by rw [(T.per P).2]; exact D7, by rw [(T.per q).2]; exact D8, ?_, ?_, ?_⟩
  · rw [(T.per p).1] at h ⊢; rw [(T.store _).1] at h; exact D5 p ds sg f au h
  · rw [T.sub, T.nsub]; exact D9
  · rw [T.sub, T.nsub, (T.store b).2.1]; exact D10
  · rw [T.sub, T.nsub]; exact D11

theorem Phase.step {a b P q ρ0 ρ1 σ : Nat} {v old : Value} {w1 : World} {e : Nat × Value} {l0 l : List Ev} {t : List (Nat × Value)} (I : Inv w) (E : Extra w) (D : Long a b P q ρ0 ρ1 σ w) (hr : rest w = e :: t) (he : e.1 < w.nsub) (T : Iter w w1 e t l)
    (F : Phase ρ0 ρ1 σ v old (rest w) (w.store b).value ((w.per P).vals 0) ((w.per P).vals 1) ((w.per P).pending 0) ((w.per P).pending 1) (fnCalls l0 P)) :
    Phase ρ0 ρ1 σ v old (rest w1) (w1.store b).value ((w1.per P).vals 0) ((w1.per P).vals 1) ((w1.per P).pending 0) ((w1.per P).pending 1) (fnCalls (l0 ++ l) P) := by
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11⟩ := D
  have S := I.shape
  have hba : b ≠ a := by
    obtain ⟨_, _, ds, sg, f, au, h⟩ := I.view.opened' q (S.dep σ D11.1 q 0 D11.2).1
    have := D5 q ds sg f au h; rw [D3] at this; exact this
  have hPq : P ≠ q := by rintro rfl; rw [D1] at D2; cases D2
  have st0 : (w.sub ρ0).store = a := by have := (S.dep ρ0 D9.1 P 0 D9.2).2; rw [D1] at this; simpa using this.symm
  have st1 : (w.sub ρ1).store = b := by have := (S.dep ρ1 D10.1 P 1 D10.2.1).2; rw [D1] at this; simpa using this.symm
  have sts : (w.sub σ).store = a := by have := (S.dep σ D11.1 q 0 D11.2).2; rw [D2] at this; simpa using this.symm
  have n01 : ρ0 ≠ ρ1 := by rintro rfl; exact hba (st1.symm.trans st0)
  have n0s : ρ0 ≠ σ := by rintro rfl; have := D9.2; rw [D11.2] at this; cases this; exact hPq rfl
  have n1s : ρ1 ≠ σ := by rintro rfl; exact hba (st1.symm.trans sts)
  rw [fnCalls_append]
  -- the subscribers of a written store
  have hN : ∀ {p i N y}, (w.sub e.1).tgt = .dep p i → (w.per p).started = true → (N = [] ∧ (∀ s, (w1.store s).value = (w.store s).value) ∨ N = (if (w.store (w.per p).store).stop.isSome then (w.store (w.per p).store).subs else []) ∧ (w1.store (w.per p).store).value = y ∧ ∀ s, s ≠ (w.per p).store → (w1.store s).value = (w.store s).value) →
      N.Nodup ∧ ∀ e', e' ∈ N.map (·, y) → e'.1 < w.nsub ∧ e'.1 ≠ ρ0 ∧ e'.1 ≠ σ ∧ (p ≠ q → e'.1 ≠ ρ1) := by
    intro p i N y h1 h2 h3
    obtain ⟨_, _, ds, sg, f, au, h4⟩ := I.view.opened' p (S.dep _ he p i h1).1
    have h5 := D5 p ds sg f au h4
    rcases h3 with ⟨rfl, _⟩ | ⟨h3, _⟩
    · exact ⟨List.nodup_nil, by simp⟩
    · have h6 : ∀ x, x ∈ N → x < w.nsub ∧ (w.sub x).store = (w.per p).store := by
        intro x hx; rw [h3] at hx; split at hx
        · exact S.subLt _ _ hx
        · cases hx
      refine ⟨by rw [h3]; split; exact E.nodup _; exact List.nodup_nil, fun e' he' => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
      obtain ⟨h7, h8⟩ := h6 x hx
      refine ⟨h7, ?_, ?_, fun h9 => ?_⟩
      · rintro rfl; exact h5 (h8.symm.trans st0)
      · rintro rfl; exact h5 (h8.symm.trans sts)
      · rintro rfl
        have := D6 p h2; rw [← h8, st1, D4] at this; cases this; exact h9 rfl
  have hids : ∀ p i, (w.sub e.1).tgt = .dep p i → (p = P → e.1 = ρ0 ∧ i = 0 ∨ e.1 = ρ1 ∧ i = 1) ∧ (p = q → e.1 = σ ∧ i = 0) := by
    intro p i h
    have h1 := (S.dep _ he p i h).2
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [D1] at h1
      match i, h1, h with
      | 0, _, h => exact .inl ⟨S.uniq _ _ he D9.1 _ _ h D9.2, rfl⟩
      | 1, _, h => exact .inr ⟨S.uniq _ _ he D10.1 _ _ h D10.2.1, rfl⟩
      | i + 2, h1, _ => simp at h1
    · rintro rfl
      rw [D2] at h1
      match i, h1, h with
      | 0, _, h => exact ⟨S.uniq _ _ he D11.1 _ _ h D11.2, rfl⟩
      | i + 1, h1, _ => simp at h1
  -- a notification for another record
  have plain : e.1 ≠ ρ0 → e.1 ≠ ρ1 → e.1 ≠ σ → (∃ N : List (Nat × Value), rest w1 = t ++ N ∧ ∀ e', e' ∈ N → e'.1 ≠ ρ0 ∧ e'.1 ≠ ρ1 ∧ e'.1 ≠ σ) ∧ (w1.store b).value = (w.store b).value ∧ (∀ j, (w1.per P).vals j = (w.per P).vals j) ∧
      (∀ j, j < 2 → (w1.per P).pending j = (w.per P).pending j) ∧ fnCalls l P = [] := by
    intro h1 h2 h3
    have h4 : ∀ j, (w.sub e.1).tgt ≠ .dep P j := fun j h => ((hids P j h).1 rfl).elim (fun h => h1 h.1) fun h => h2 h.1
    have h5 : ∀ j, (w1.per P).vals j = (w.per P).vals j := fun j => by rw [T.vals, ite_eq_right (h4 j)]
    rcases T.what with ⟨a1, a2, a3, a4, _⟩ | ⟨p, i, N, y, a1, a2, a3, a4, a5, a6, a7⟩
    · exact ⟨⟨[], by rw [a1]; simp, by simp⟩, a3 b, h5, fun j _ => by rw [a2, ite_eq_right (h4 j)], a4 P⟩
    · have hpP : p ≠ P := by rintro rfl; exact h4 i a1
      have hpq : p ≠ q := by rintro rfl; exact h3 ((hids _ i a1).2 rfl).1
      obtain ⟨_, b2⟩ := hN a1 a2 a7
      refine ⟨⟨_, a5, fun e' h => ⟨(b2 e' h).2.1, (b2 e' h).2.2.2 hpq, (b2 e' h).2.2.1⟩⟩, ?_, h5, fun j hj => ?_, by rw [a4, ite_eq_right (Ne.symm hpP)]⟩
      · rcases a7 with ⟨_, a7⟩ | ⟨_, _, a7⟩
        · exact a7 b
        · refine a7 b ?_; rintro e'
          have := D6 p a2; rw [← e', D4] at this; cases this; exact hpq rfl
      · have h8 := a6 P j
        have h9 : ¬ ∃ s, s ∈ N ∧ (w.sub s).tgt = .dep P j := by
          rintro ⟨x, h10, h11⟩
          have h12 := b2 (x, y) (List.mem_map.2 ⟨x, h10, rfl⟩)
          have h13 := (S.uniq x · h12.1 · P j h11 ·)
          match j, hj with
          | 0, _ => exact h12.2.1 (h13 ρ0 D9.1 D9.2)
          | 1, _ => exact h12.2.2.2 hpq (h13 ρ1 D10.1 D10.2.1)
        have h10 : (w1.per P).pending j = true ↔ (w.per P).pending j = true := h8.trans ⟨fun h => h.elim (·.2) fun h => absurd h h9, fun h => .inl ⟨h4 j, h⟩⟩
        exact Bool.eq_iff_iff.2 h10
  -- a notification for the derived store itself, when no dependency is pending any more
  have call : ∀ i, (w.sub e.1).tgt = .dep P i → i < 2 → (w.per P).pending (1 - i) = false → (∃ N : List (Nat × Value), rest w1 = t ++ N ∧ ∀ e', e' ∈ N → e'.1 ≠ ρ0 ∧ e'.1 ≠ ρ1 ∧ e'.1 ≠ σ) ∧ (w1.store b).value = (w.store b).value ∧
      (∀ j, j < 2 → (w1.per P).pending j = false) ∧ fnCalls l P = [[(w1.per P).vals 0, (w1.per P).vals 1]] := by
    intro i h1 h2 h3
    have h2' : i = 0 ∨ i = 1 := by omega
    rcases T.what with ⟨a1, a2, a3, a4, a5⟩ | ⟨p, i', N, y, a1, a2, a3, a4, a5, a6, a7⟩
    · obtain ⟨j, h4, h5⟩ := a5 P i h1 D7
      rw [D1] at h4; have h4 : j < 2 := h4
      rw [a2] at h5
      split at h5
      · cases h5
      · next h6 =>
        have h7 : j ≠ i := by rintro rfl; exact h6 h1
        have : j = 1 - i := by omega
        rw [this, h3] at h5; cases h5
    · rw [h1] at a1; cases a1
      obtain ⟨_, b2⟩ := hN h1 a2 a7
      have b3 : ∀ e', e' ∈ N.map (·, y) → e'.1 ≠ ρ0 ∧ e'.1 ≠ ρ1 ∧ e'.1 ≠ σ := fun e' h => ⟨(b2 e' h).2.1, (b2 e' h).2.2.2 hPq, (b2 e' h).2.2.1⟩
      refine ⟨⟨_, a5, b3⟩, ?_, fun j hj => ?_, ?_⟩
      · rcases a7 with ⟨_, a7⟩ | ⟨_, _, a7⟩
        · exact a7 b
        · refine a7 b ?_; rintro e'
          have := D6 P a2; rw [← e', D4] at this; cases this; exact hPq rfl
      · refine Bool.eq_false_iff.2 fun h => ?_
        rcases (a6 P j).1 h with ⟨h4, h5⟩ | ⟨x, h4, h5⟩
        · have h7 : j ≠ i := by rintro rfl; exact h4 h1
          have : j = 1 - i := by omega
          rw [this, h3] at h5; cases h5
        · have h12 := b3 (x, y) (List.mem_map.2 ⟨x, h4, rfl⟩)
          have h14 := (b2 (x, y) (List.mem_map.2 ⟨x, h4, rfl⟩)).1
          have h13 := (S.uniq x · h14 · P j h5 ·)
          match j, hj with
          | 0, _ => exact h12.1 (h13 ρ0 D9.1 D9.2)
          | 1, _ => exact h12.2.1 (h13 ρ1 D10.1 D10.2.1)
      · rw [a4, ite_eq_left rfl, D1]; rfl
  have app3 : ∀ {t N : List (Nat × Value)} {R : Nat × Value → Prop}, (∀ e, e ∈ t → R e) → (∀ e, e ∈ N → R e) → ∀ e, e ∈ t ++ N → R e := fun h h' e he => (List.mem_append.1 he).elim (h e) (h' e)
  cases F with
  | one X Y hq hX hY hs hc hb h1 hp hf =>
    rw [hr] at hq
    cases X with
    | cons e' X =>
      cases hq
      obtain ⟨h2, h3, h4⟩ := hX e List.mem_cons_self
      obtain ⟨⟨N, a1, a2⟩, a3, a4, a5, a6⟩ := plain h2 h3 h4
      obtain ⟨e', h5, h6⟩ := hs
      exact .one X (Y ++ N) (by rw [a1]; simp) (fun e h => hX e (List.mem_cons_of_mem _ h)) (app3 hY fun e h => ⟨(a2 e h).1, (a2 e h).2.1⟩) ⟨e', List.mem_append_left _ h5, h6⟩
        (count_app hc (by rw [List.count_eq_zero.2]; exact Nat.zero_le _; intro h; obtain ⟨e, h7, h8⟩ := List.mem_map.1 h; exact (a2 e h7).2.2 h8) (.inr fun e h => (a2 e h).2.2)) (a3.trans hb) (by rw [a4]; exact h1) (by rw [a5 1 (by omega)]; exact hp) (by rw [hf, a6]; rfl)
    | nil =>
      cases hq
      obtain ⟨⟨N, a1, a2⟩, a3, a4, a5⟩ := call 0 D9.2 (by omega) hp
      have b0 : (w1.per P).vals 0 = some v := by rw [T.vals, ite_eq_left D9.2]
      have b1 : (w1.per P).vals 1 = some old := by rw [T.vals, ite_eq_right (by dsimp only; rw [D9.2]; simp)]; exact h1
      obtain ⟨e', h5, h6⟩ := hs
      rw [a1]
      exact .two (app3 hY fun e h => ⟨(a2 e h).1, (a2 e h).2.1⟩) ⟨e', List.mem_append_left _ h5, h6⟩
        (count_app hc (by rw [List.count_eq_zero.2]; exact Nat.zero_le _; intro h; obtain ⟨e, h7, h8⟩ := List.mem_map.1 h; exact (a2 e h7).2.2 h8) (.inr fun e h => (a2 e h).2.2)) (a3.trans hb) b0 b1 ⟨a4 0 (by omega), a4 1 (by omega)⟩ (by rw [hf, a5, b0, b1]; rfl)
  | two hY hs hc hb h0 h1 hp hf =>
    rw [hr] at hY hs hc
    by_cases h2 : e.1 = σ
    · have hte : (w.sub e.1).tgt = .dep q 0 := by rw [h2]; exact D11.2
      have hnt : ∀ e', e' ∈ t → e'.1 ≠ ρ0 ∧ e'.1 ≠ ρ1 ∧ e'.1 ≠ σ := fun e' h => ⟨(hY e' (List.mem_cons_of_mem _ h)).1, (hY e' (List.mem_cons_of_mem _ h)).2, (count_tail hc).2 h2 e' h⟩
      have hv : ∀ j, (w1.per P).vals j = (w.per P).vals j := fun j => by rw [T.vals, ite_eq_right (by rw [hte]; intro h; cases h; exact hPq rfl)]
      rcases T.what with ⟨a1, a2, a3, a4, a5⟩ | ⟨p, i, N, y, a1, a2, a3, a4, a5, a6, a7⟩
      · exact .four (by rw [a1]; exact hnt) (.inl ⟨by rw [hf, a4]; rfl, (a3 b).trans hb⟩)
      · rw [hte] at a1; cases a1
        obtain ⟨b1, b2⟩ := hN hte a2 a7
        rw [a4, ite_eq_right hPq, List.append_nil, a5]
        rcases a7 with ⟨rfl, a7⟩ | ⟨a7, a8, a9⟩
        · exact .four (by simpa using hnt) (.inl ⟨hf, (a7 b).trans hb⟩)
        · rw [D3] at a7 a8
          rw [D4] at a7; simp only [Option.isSome_some, ite_true] at a7
          have hm : (ρ1, y) ∈ N.map (·, y) := List.mem_map.2 ⟨ρ1, by rw [a7]; exact D10.2.2, rfl⟩
          have hp0 : (w1.per P).pending 0 = false := by
            refine Bool.eq_false_iff.2 fun h => ?_
            rcases (a6 P 0).1 h with ⟨_, h5⟩ | ⟨x, h4, h5⟩
            · rw [hp.1] at h5; cases h5
            · have := b2 (x, y) (List.mem_map.2 ⟨x, h4, rfl⟩)
              exact this.2.1 (S.uniq x ρ0 this.1 D9.1 P 0 h5 D9.2)
          refine .three (app3 (fun e h => ⟨(hnt e h).1, (hnt e h).2.2⟩) fun e h => ⟨(b2 e h).2.1, (b2 e h).2.2.1⟩) ⟨_, List.mem_append_right _ hm, rfl⟩ ?_ ?_ (by rw [hv]; exact h0) hp0 hf
          · refine count_app ?_ (count_new b1 y ρ1) (.inl fun e h => (hnt e h).2.1)
            rw [List.count_eq_zero.2]
            · exact Nat.zero_le _
            · intro h; obtain ⟨e, h7, h8⟩ := List.mem_map.1 h; exact (hnt e h7).2.1 h8
          · refine app3 (fun e h h' => absurd h' (hnt e h).2.1) fun e' h _ => ?_
            obtain ⟨x, _, rfl⟩ := List.mem_map.1 h; exact a8.symm
    · obtain ⟨h3, h4⟩ := hY e List.mem_cons_self
      obtain ⟨⟨N, a1, a2⟩, a3, a4, a5, a6⟩ := plain h3 h4 h2
      obtain ⟨e', h5, h6⟩ := hs
      rw [a1, a6, List.append_nil]
      refine .two (app3 (fun e h => hY e (List.mem_cons_of_mem _ h)) fun e h => ⟨(a2 e h).1, (a2 e h).2.1⟩) ⟨e', List.mem_append_left _ ?_, h6⟩
        (count_app (count_tail hc).1 (by rw [List.count_eq_zero.2]; exact Nat.zero_le _; intro h; obtain ⟨e, h7, h8⟩ := List.mem_map.1 h; exact (a2 e h7).2.2 h8) (.inr fun e h => (a2 e h).2.2)) (a3.trans hb) (by rw [a4]; exact h0) (by rw [a4]; exact h1)
        ⟨by rw [a5 0 (by omega)]; exact hp.1, by rw [a5 1 (by omega)]; exact hp.2⟩ hf
      rcases List.mem_cons.1 h5 with rfl | h5
      · exact absurd h6 h2
      · exact h5
  | three hY hs hc hv h0 hp hf =>
    rw [hr] at hY hs hc hv
    by_cases h2 : e.1 = ρ1
    · have hte : (w.sub e.1).tgt = .dep P 1 := by rw [h2]; exact D10.2.1
      obtain ⟨⟨N, a1, a2⟩, a3, a4, a5⟩ := call 1 hte (by omega) hp
      have b0 : (w1.per P).vals 0 = some v := by rw [T.vals, ite_eq_right (by rw [hte]; simp)]; exact h0
      have b1 : (w1.per P).vals 1 = some (w1.store b).value := by rw [T.vals, ite_eq_left hte, a3, hv e List.mem_cons_self h2]
      rw [a1]
      exact .four (app3 (fun e' h => ⟨(hY e' (List.mem_cons_of_mem _ h)).1, (count_tail hc).2 h2 e' h, (hY e' (List.mem_cons_of_mem _ h)).2⟩) a2) (.inr (by rw [hf, a5, b0, b1]; rfl))
    · obtain ⟨h3, h4⟩ := hY e List.mem_cons_self
      obtain ⟨⟨N, a1, a2⟩, a3, a4, a5, a6⟩ := plain h3 h2 h4
      obtain ⟨e', h5, h6⟩ := hs
      rw [a1, a6, List.append_nil]
      refine .three (app3 (fun e h => hY e (List.mem_cons_of_mem _ h)) fun e h => ⟨(a2 e h).1, (a2 e h).2.2⟩) ⟨e', List.mem_append_left _ ?_, h6⟩
        (count_app (count_tail hc).1 (by rw [List.count_eq_zero.2]; exact Nat.zero_le _; intro h; obtain ⟨e, h7, h8⟩ := List.mem_map.1 h; exact (a2 e h7).2.1 h8) (.inr fun e h => (a2 e h).2.1))
        (app3 (fun e h h' => by rw [a3]; exact hv e (List.mem_cons_of_mem _ h) h') fun e h h' => absurd h' (a2 e h).2.1) (by rw [a4]; exact h0) (by rw [a5 0 (by omega)]; exact hp) hf
      rcases List.mem_cons.1 h5 with rfl | h5
      · exact absurd h6 h2
      · exact h5
  | four hY hf =>
    rw [hr] at hY
    obtain ⟨h2, h3, h4⟩ := hY e List.mem_cons_self
    obtain ⟨⟨N, a1, a2⟩, a3, a4, a5, a6⟩ := plain h2 h3 h4
    rw [a1, a6, List.append_nil, a3]
    exact .four (app3 (fun e h => hY e (List.mem_cons_of_mem _ h)) a2) hf

/-- **lib.store.derived.unequal-paths**: `D` is started, with the dependencies `a` and `b`, and `b` is derived from `a`. `D` subscribed to `a` (the record `ρ`) before `b` did (the record `σ`), as it is when `D` was the first subscriber of `b`, because the dependencies are subscribed in order (`twice_example`); if `b` had a subscriber before, the callback is called only once (`once_after_example`). When `a.set(v)` is called with a new value,
    outside of a delivery, the callbacks write no stores but at most their own once (`Quiet`) and no function throws, the callback of `D` is called with `[v, old]`, where `old` is the value that `b` had before; and if `b` then gets a new value, exactly once more, with `[v, new]`. -/
theorem twice (h : Reach w) (hm : ¬ Messy w.log) (hS : Settled w) (Q : Quiet H M w) (hq : w.queue = []) {a b D P q ρ σ : Nat} {st : Value} (ha : (w.store a).kind = .writable st) (has : (w.store a).stop ≠ none)
    {sg sg' : Bool} {f g : Value} {au au' : Bool} (hD : (w.store D).kind = .derived [.store a, .store b] sg f au) (hP : Running w D P) (hb : (w.store b).kind = .derived [.store a] sg' g au') (hbq : Running w b q)
    (hmiss : ¬ Missed w.log b P 1) (hρ : (w.sub ρ).tgt = .dep P 0) (hσ : (w.sub σ).tgt = .dep q 0) (hρn : ρ < w.nsub) (hσn : σ < w.nsub) (hord : ρ < σ)
    {v x : Value} (hne : (w.store a).value.safeEq v = false) (hr : run H k (.call .user (.fn (.set a)) [v]) w = some (.ok x, w')) :
    ∃ l, w'.log = w.log ++ l ∧
      (fnCalls l P = [[some v, some (w.store b).value]] ∧ (w'.store b).value = (w.store b).value ∨ fnCalls l P = [[some v, some (w.store b).value], [some v, some (w'.store b).value]]) := by
  have I := h.inv
  have E := h.extra
  have S := I.shape
  have hPD := hP.store I
  have hqb := hbq.store I
  have hdP : w.deps P = [.store a, .store b] := by simp only [World.deps, hPD, hD]
  have hdq : w.deps q = [.store a] := by simp only [World.deps, hqb, hb]
  obtain ⟨X, Y, hXY, hσY⟩ : ∃ X Y, (w.store a).subs = X ++ ρ :: Y ∧ σ ∈ Y := by
    have e1 : (w.sub ρ).store = a := by have := (S.dep ρ hρn P 0 hρ).2; rw [hdP] at this; simpa using this.symm
    have e2 : (w.sub σ).store = a := by have := (S.dep σ hσn q 0 hσ).2; rw [hdq] at this; simpa using this.symm
    have m1 := S.held ρ hρn P 0 hρ hP.opened
    have m2 := S.held σ hσn q 0 hσ hbq.opened
    rw [e1] at m1; rw [e2] at m2
    obtain ⟨X, Y, e⟩ := List.append_of_mem m1
    refine ⟨X, Y, e, ?_⟩
    have hs := E.sorted a
    rw [e] at m2 hs
    rcases List.mem_append.1 m2 with h1 | h1
    · have := (List.pairwise_append.1 hs).2.2 σ h1 ρ List.mem_cons_self; omega
    · rcases List.mem_cons.1 h1 with h1 | h1
      · omega
      · exact h1
  have hnd := E.nodup a; rw [hXY] at hnd
  have hmem : ∀ z, z ∈ X ++ ρ :: Y → z < w.nsub ∧ (w.sub z).store = a := fun z hz => S.subLt a z (by rw [hXY]; exact hz)
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd
  obtain ⟨n4, n5⟩ := List.nodup_cons.1 n2
  obtain ⟨hPl, hrec⟩ := hP.recs I
  obtain ⟨ρ1, r1, r2, r3, r4⟩ := hrec 1 (by rw [hdP]; exact Nat.lt_succ_self 1)
  have st1 : (w.sub ρ1).store = b := by have := (S.dep ρ1 r1 P 1 r2).2; rw [hdP] at this; simpa using this.symm
  rw [st1] at r4
  have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
  have hr1 : ∀ z, z ∈ X ++ ρ :: Y → z ≠ ρ1 := by rintro z hz rfl; exact hba (st1.symm.trans (hmem _ hz).2)
  have hsome : (w.store a).stop.isSome = true := by cases h : (w.store a).stop with | none => exact absurd h has | some _ => rfl
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 r3
  have hzv : z = (w.store b).value := by
    have := I.queue.current hm ρ1 r1 P 1 z r2 (by rw [st1]; exact r4) hz (by rw [st1]; exact hmiss)
    rw [hq, List.drop_nil, st1] at this; exact this
  subst hzv
  obtain ⟨l, h1, h2⟩ := set_ind (fun w1 l => Long a b P q ρ ρ1 σ w1 ∧ Phase ρ ρ1 σ v (w.store b).value (rest w1) (w1.store b).value ((w1.per P).vals 0) ((w1.per P).vals 1) ((w1.per P).pending 0) ((w1.per P).pending 1) (fnCalls l P))
    (fun w w1 e l0 l I E _ D hr he T => ⟨D.1.same T.same, D.2.step I E D.1 hr he T⟩) h Q hq hr (fun w1 T hv hva hvo hrest hpend => by
    refine ⟨Long.same (w := w) ⟨hdP, hdq, hqb, hbq.stop, fun p ds sg f au h h' => ?_, hS, hP.started, hbq.started, ⟨(hmem ρ (by simp)).1, hρ⟩, ⟨r1, r2, r4⟩, ⟨(hmem σ (by simp [hσY])).1, hσ⟩⟩ T, ?_⟩
    · rw [h', ha] at h; cases h
    · rw [hsome, ite_eq_left rfl, hXY] at hrest hpend
      refine .one (X.map (·, v)) (Y.map (·, v)) (by rw [hrest]; simp) (fun e he => ?_) (fun e he => ?_) ⟨(σ, v), List.mem_map.2 ⟨σ, hσY, rfl⟩, rfl⟩ (count_new n5 v σ) (hvo b hba) (by rw [hv]; exact hz) ?_ rfl
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
        exact ⟨n3 z hz ρ List.mem_cons_self, hr1 z (List.mem_append_left _ hz), n3 z hz σ (List.mem_cons_of_mem _ hσY)⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
        exact ⟨by rintro rfl; exact n4 hz, hr1 z (by simp [hz])⟩
      · refine Bool.eq_false_iff.2 fun h => ?_
        obtain ⟨z, h3, h4⟩ := (hpend P 1).1 h
        exact hr1 z h3 (S.uniq z ρ1 (hmem z h3).1 r1 P 1 h4 r2))
  refine ⟨l, h1, ?_⟩
  rcases h2 with ⟨h3, _⟩ | ⟨_, w2, l2, h3, ⟨_, F⟩, h5, h6⟩
  · rw [hne] at h3; cases h3
  · rw [h5, h6]
    cases F with
    | one X Y hq => rw [h3] at hq; simp at hq
    | two _ hs => rw [h3] at hs; simp at hs
    | three _ hs => rw [h3] at hs; simp at hs
    | four _ hf => exact hf

end Pkg20StdlibReactivity10
end SvelteStdlib
