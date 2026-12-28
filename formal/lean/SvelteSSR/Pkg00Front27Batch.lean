/-
  Annex D.7 (SvelteSSR), work package 00-front-27: the batches of a flush, and when user effects run (conformance.runtime.client).

  `client_batches` of package 00-front-22 speaks about a machine without exceptions and promises. Here the same is stated for the machine of
  the joined language, on which boundaries take exceptions and `{#await}` blocks run in every phase: a flush is a sequence of
  batches (`flush_batches_z`); in each one the user effects run in the order in which the last round collected them, each at most once
  (`batch_order_z`), and see the finished document (`batch_sees_z`).
-/
import SvelteSSR.Pkg00Front27Run

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26

set_option autoImplicit false

/-! ## Only the turn of a user effect runs one -/

theorem seen_nil {evs : List Ev} : seen evs = [] ↔ ∀ e ∈ evs, seen [e] = [] := by
  induction evs with
  | nil => simp [seen]
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl, seen_append, List.append_eq_nil_iff, ih]
    simp

theorem seen_sub {a b : List Ev} (h : ∀ e ∈ a, e ∈ b) (hb : seen b = []) : seen a = [] :=
  seen_nil.mpr fun e he => seen_nil.mp hb e (h e he)

theorem seen_split : ∀ {evs b c : List Ev} {x : Tag × Val}, splitMark evs = some (b, x, c) → seen evs = [] → seen b = [] ∧ seen c = [] := by
  intro evs b c x h hs
  obtain ⟨_, e, _, rfl⟩ := split_some h
  exact ⟨seen_sub (fun e he => List.mem_append_left _ he) hs, seen_sub (fun e he => List.mem_append_right _ (List.mem_cons_of_mem _ he)) hs⟩

theorem seen_unwind (n : Nd) (R : Path) (t : Tag) (evs : List Ev) : seen (unwind n R t evs) = [] := by
  refine seen_nil.mpr fun e he => ?_
  simp only [unwind, List.mem_flatMap, Option.mem_toList, Option.map_eq_some_iff] at he
  obtain ⟨_, _, _, _, _, _, rfl⟩ := he
  rfl

theorem seen_scan (n : Nd) (news : List Bnd) : ∀ (k : Nat) (a evs : List Ev), seen a = [] → seen evs = [] → seen (scan n news k a evs).1 = []
  | 0, a, evs, ha, he => by simp only [scan, seen_append, ha, he, List.nil_append]
  | k + 1, a, evs, ha, he => by
    simp only [scan]
    split
    · simp only [seen_append, ha, he, List.nil_append]
    · rename_i b t v c hs
      obtain ⟨hb, hc⟩ := seen_split hs he
      split
      · simp only [seen_append, ha, hb, seen_unwind, List.nil_append]
      · refine seen_scan n news k _ _ ?_ (seen_sub (fun e h => (List.mem_filter.mp h).1) hc)
        simp only [seen_append, ha, hb, seen_unwind, List.nil_append]; rfl

theorem seen_go (p : Phase) : ∀ (n : Nat) (m : M), seen (go p n m).2 = []
  | 0, _ => rfl
  | n + 1, m => by
    simp only [go]; split
    · rfl
    · rename_i q hq; simp only [seen_append, seen_stp _ _ _ _ hq, seen_go p n, List.nil_append]

theorem seen_raise (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) : seen (raise p o no ex P v w).evs = seen w.evs := by
  unfold raise; split
  · rfl
  · show seen (w.evs ++ contentStops o _ ex) = _
    rw [seen_append, contentStops, seen_flat seen_stop, List.append_nil]

theorem fold_seen {α : Type} {f : W → α → W} (hf : ∀ w x, seen (f w x).evs = seen w.evs) : ∀ (xs : List α) (w : W), seen (xs.foldl f w).evs = seen w.evs
  | [], _ => rfl
  | x :: xs, w => (fold_seen hf xs (f w x)).trans (hf w x)

theorem listen_evs (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).evs = w.evs := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

theorem seen_hear {f : Nd → List Ev → W → W} (hf : ∀ o evs w, seen evs = [] → seen (f o evs w).evs = seen w.evs) (hy : Bool) (p : Phase) (w : W)
    (x : Path × Val) : seen (hear f hy p w x).evs = seen w.evs := by
  unfold hear
  split
  · split
    · rw [listen_evs]
    · dsimp only; split
      · rfl
      · split
        · rfl
        · exact hf _ _ _ (seen_go _ _ _)
  · rfl

theorem seen_deed {f : Nd → List Ev → W → W} (hf : ∀ o evs w, seen evs = [] → seen (f o evs w).evs = seen w.evs) (hy : Bool) (p : Phase)
    (news : List Bnd) (w : W) (e : Ev) : seen (deed f hy p news w e).evs = seen w.evs := by
  unfold deed
  split
  · split
    · split <;> rfl
    · split
      · exact seen_hear hf hy p w _
      · rfl
  · rfl

theorem seen_absorb (hy : Bool) (p : Phase) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) (w : W), seen evs = [] →
    seen (absorb hy p k o no evs w).evs = seen w.evs
  | 0, _, _, _, _, _ => rfl
  | k + 1, o, no, evs, w, he => by
    have h0 : ∀ xs : List Ev, seen xs = [] → seen (w.add xs).evs = seen w.evs := fun xs h => by
      show seen (w.evs ++ xs) = _; rw [seen_append, h, List.append_nil]
    have h1 : ∀ (news : List Bnd) (xs : List Ev) (w : W), seen (xs.foldl (deed (fun o evs w => absorb hy p k o none evs w) hy p news) w).evs = seen w.evs :=
      fun news xs w => fold_seen (fun w e => seen_deed (fun o evs w h => seen_absorb hy p k o none evs w h) hy p news w e) xs w
    simp only [absorb]
    split
    · exact h0 _ he
    · split
      · rw [seen_raise, h1]; exact h0 _ (seen_scan _ _ _ _ _ rfl he)
      · rw [h1]; exact h0 _ (seen_scan _ _ _ _ _ rfl he)

theorem seen_visits : ∀ (n : Nat) (w : W) (c : List Spec) (a : Bool), seen (visitsE n w c a).1.evs = seen w.evs
  | 0, _, _, _ => rfl
  | n + 1, w, c, a => by
    simp only [visitsE]; split
    · rfl
    · rename_i q hq
      have hs := seen_stp _ _ _ _ hq
      split
      · exact seen_absorb _ _ _ _ _ _ _ hs
      · rw [seen_visits n]; show seen (w.evs ++ q.evs) = _; rw [seen_append, hs, List.append_nil]

/-- No user effect runs in the rounds of a batch. -/
theorem seen_rounds : ∀ (n : Nat) (w : W), seen (roundsE n w).1.evs = seen w.evs
  | 0, _ => rfl
  | n + 1, w => by
    have h := seen_visits w.t.size { w with t := resN (w.t.any fun _ x => x.busy) w.t } [] false
    simp only [roundsE]; split
    · exact h
    · split
      · exact (seen_rounds n _).trans h
      · exact h

theorem seen_eager : ∀ (n : Nat) (o : List BName) (w : W), seen (eagerE n o w).evs = seen w.evs
  | 0, _, _ => rfl
  | n + 1, o, w => by
    simp only [eagerE]; split
    · rfl
    · split
      · rw [seen_eager n, seen_raise]
      · split
        · rw [seen_eager n, seen_absorb _ _ _ _ _ _ _ (seen_go _ _ _)]; rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i q hq; rw [seen_eager n, seen_absorb _ _ _ _ _ _ _ (seen_stp _ _ _ _ hq)]; rfl

/-- **The turn of a user effect** runs this effect and no other, at most once. -/
theorem seen_turn (w : W) (s : Spec) : seen (turnE w s).evs = seen w.evs ∨ seen (turnE w s).evs = seen w.evs ++ [(s.t, s.l, w.t.dom)] := by
  unfold turnE
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i x _
  dsimp only
  split
  · exact .inl rfl
  · right
    have hc : ∀ (as : List CAct) (S : Sto), seen ((runFn (some s.t) true as S).evs.filter fun e => (markOf e).isNone) = [] := fun as S =>
      seen_sub (fun e h => (List.mem_filter.mp h).1) (seen_fn (some s.t) true as S)
    have h1 : ∀ (as : List CAct) (S : Sto), seen (w.evs ++ (x.stop ++ .run s.t s.l w.t.dom :: (runFn (some s.t) true as S).evs.filter fun e => (markOf e).isNone)) =
        seen w.evs ++ [(s.t, s.l, w.t.dom)] := fun as S => by
      rw [seen_append, seen_append, seen_stop, List.nil_append]
      show seen w.evs ++ ((s.t, s.l, w.t.dom) :: seen _) = _
      rw [hc]
    refine (seen_eager _ _ _).trans ?_
    split
    · exact h1 _ _
    · exact (seen_raise _ _ _ _ _ _ _).trans (h1 _ _)

theorem seen_turns : ∀ (ss : List Spec) (w : W), ∃ l, seen (ss.foldl turnE w).evs = seen w.evs ++ l ∧ (l.map fun x => (x.1, x.2.1)).Sublist (ss.map fun s => (s.t, s.l))
  | [], w => ⟨[], by simp, by simp⟩
  | s :: ss, w => by
    obtain ⟨l, h1, h2⟩ := seen_turns ss (turnE w s)
    rcases seen_turn w s with h | h
    · exact ⟨l, h1.trans (by rw [h]), h2.cons _⟩
    · exact ⟨(s.t, s.l, w.t.dom) :: l, h1.trans (by rw [h, List.append_assoc]; rfl), h2.cons_cons _⟩

mutual
theorem seen_comB (k : BName) : ∀ n : Nd, seen (comB k n).1 = []
  | .text _ => rfl
  | .el _ _ _ kids => seen_comBL k kids
  | .blk _ L _ n p _ items => by
    simp only [comB]; split
    · split
      · exact seen_stopL _
      · rfl
    · exact seen_comBL k items
  | .item _ _ _ h kids => by
    simp only [comB]; split
    · rfl
    · exact seen_comBL k kids
  | .inst _ _ _ tpl _ => seen_comBL k tpl

theorem seen_comBL (k : BName) : ∀ ns : List Nd, seen (comBL k ns).1 = []
  | [] => rfl
  | n :: ns => by simp only [comBL, seen_append, seen_comB k n, seen_comBL k ns, List.nil_append]
end

theorem seen_comEvs (cq : List BName) (n : Nd) : seen (comEvs cq n) = [] := by
  have : ∀ (cq : List BName) (r : List Ev × Nd), seen r.1 = [] → seen (cq.foldl (fun r k => let q := comB k r.2; (r.1 ++ q.1, q.2)) r).1 = [] := by
    intro cq
    induction cq with
    | nil => exact fun _ h => h
    | cons k ks ih => exact fun r h => ih _ (by simp only [seen_append, h, seen_comB, List.nil_append])
  have h := this cq ([], n) rfl
  simp only [comEvs, seen_append, seen_com, List.append_nil]
  exact h

/-! ## The batches of a flush -/

/-- **The order of user effects** (reactivity.effect.order-update, effect.order.siblings, sec-runusereffects): in a batch those that run do so in the order in
    which the last round of the traversal collected them, each at most once, also if exceptions are taken and promises are heard
    in between. An effect that throws did run. -/
theorem batch_order_z (k : Nat) (w : W) : ∃ l, seen (batchE k w).evs = seen w.evs ++ l ∧
    (l.map fun x => (x.1, x.2.1)).Sublist ((roundsE k { w with t := w.t.map openM }).2.map fun s => (s.t, s.l)) := by
  have hr := seen_rounds k { w with t := w.t.map openM }
  simp only [batchE]
  split
  · exact ⟨[], by simpa using hr, by simp⟩
  · obtain ⟨l, h1, h2⟩ := seen_turns (roundsE k { w with t := w.t.map openM }).2
      (({ (roundsE k { w with t := w.t.map openM }).1 with cq := [] }.at ⟨(roundsE k { w with t := w.t.map openM }).1.S,
        (comN (roundsE k { w with t := w.t.map openM }).1.t).2⟩).add
          (comEvs (roundsE k { w with t := w.t.map openM }).1.cq (roundsE k { w with t := w.t.map openM }).1.t))
    refine ⟨l, h1.trans ?_, h2⟩
    show seen (_ ++ _) ++ l = _
    rw [seen_append, seen_comEvs, List.append_nil]
    exact congrArg (· ++ l) hr

/-- The batches of a flush (sec-flushbatch): each starts in the state that the one before left, while something waits. -/
inductive BatchesZ (r : Nat) : W → List W → W → Prop
  | nil {w : W} : BatchesZ r w [] w
  | cons {w w' : W} {bs : List W} : w.halt = none → w.t.waits = true → BatchesZ r (batchE r w) bs w' → BatchesZ r w (w :: bs) w'

/-- A flush that no exception left is a sequence of batches, after which nothing waits. -/
theorem flush_batches_z (r : Nat) : ∀ (k : Nat) (w : W), (flushE r k w).halt = none →
    ∃ bs w', BatchesZ r w bs w' ∧ flushE r k w = { w' with batch := false } ∧ w'.t.waits = false
  | 0, w, h => by
    simp only [flushE] at h ⊢; split at h
    · simp at h
    · rename_i hw; exact ⟨[], w, .nil, by simp [hw], by simpa using hw⟩
  | k + 1, w, h => by
    simp only [flushE] at h ⊢; split at h
    · rename_i hh; rw [h] at hh; cases hh
    · rename_i hh
      split at h
      · rename_i hw
        obtain ⟨bs, w', g1, g2, g3⟩ := flush_batches_z r k _ h
        exact ⟨w :: bs, w', .cons (by simpa using hh) hw g1, by simp only [hh, hw, Bool.false_eq_true, ite_false, ite_true, g2], g3⟩
      · rename_i hw; exact ⟨[], w, .nil, by simp [hh, hw], by simpa using hw⟩

theorem batches_ok {t : Tm} {r : Nat} {w w' : W} {bs : List W} (h : BatchesZ r w bs w') (hw : WOk true t w) : ∀ b ∈ bs, WOk true t b := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons _ _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hw
    · exact ih (batchE_ok r hw) b hb

/-- **The batches of any component** (conformance.runtime.client, sec-flushbatch, sec-processbatch): in every state that a component of the joined language
    reaches, the flush of its batch, if no exception leaves it, is a sequence of batches after which nothing waits. In each of them the user effects run in the order in
    which the last round collected them, each at most once; and if the rounds threw nothing, every user effect whose turn comes before something throws in this phase,
    and also the first one that throws, sees the document that the source means for the values that the traversal left, `S1`. -/
theorem client_batches_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hn : (flushE k k z.w).halt = none) :
    ∃ bs w', BatchesZ k z.w bs w' ∧ flushE k k z.w = { w' with batch := false } ∧ w'.t.waits = false ∧ ∀ b ∈ bs,
      (∃ l, seen (batchE k b).evs = seen b.evs ++ l ∧
        (l.map fun x => (x.1, x.2.1)).Sublist ((roundsE k { b with t := b.t.map openM }).2.map fun s => (s.t, s.l))) ∧
      ((roundsE k { b with t := b.t.map openM }).1.halt = none → ∃ (w1 : W) (S1 : Sto),
        batchE k b = (roundsE k { b with t := b.t.map openM }).2.foldl turnE w1 ∧ ((p.prog hy thr).sem (seeA S1)).cur ∧
        ∀ a s c, (roundsE k { b with t := b.t.map openM }).2 = a ++ s :: c → allCalm a w1 = true →
          (a.foldl turnE w1).t.dom = ((p.prog hy thr).sem (seeA S1)).dom) := by
  obtain ⟨bs, w', h1, h2, h3⟩ := flush_batches_z k k z.w hn
  refine ⟨bs, w', h1, h2, h3, fun b hb => ⟨batch_order_z k b, fun hr => ?_⟩⟩
  have hw := batches_ok h1 (reachedZ_ok h).1 b hb
  obtain ⟨w1, S1, a1, a2, a3⟩ := batch_sees hw hr
  rw [app_ok] at a2 a3
  exact ⟨w1, S1, a1, a2, a3⟩

end SvelteSSR.Pkg00Front27
