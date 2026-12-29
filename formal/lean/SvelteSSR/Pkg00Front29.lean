/-
  Annex D.7 (SvelteSSR), work package 00-front-29: the order of the commit actions, and what the promises of a component follow from (conformance.runtime.client).

  * `eager_order`: RunEagerBlocks (sec-runeagerblocks) is a sequence of re-runs (`EagerZ`) that ends only when no block waits, an exception leaves it, or the steps of the model are used up, and [[CommitActions]] has the blocks in the order of their first re-run (`order`, `order_first`).
    `rounds_cq`, `absorb_cq`: nothing else records a commit action.
  * `promises_z`: after any operations of any component the settled promises are those that the operations settled, each with its first outcome; a callback waits exactly for a promise that is
    not settled; and a queued callback for the last run of an `{#await}` is one of the promise of that run (sec-createawaitblock). A run that is over is one of a settled promise.
    That a run that is not over still has its callback is `waits_z` in `Pkg00Front29Waits.lean`.
-/
import SvelteSSR.Pkg00Front29Moves

namespace SvelteSSR.Pkg00Front29

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 SvelteSSR.Pkg00Front27

set_option autoImplicit false

/-! ## The order of the commit actions -/

theorem Moves.cq {w w' : W} (h : Moves false w w') : w'.cq = w.cq := by
  generalize hc : false = b at h
  induction h with
  | keep h => exact congrArg Side.cq h
  | listen w hy L n => unfold W.listen; dsimp only; split <;> split <;> rfl
  | plain => rfl
  | commit => cases hc
  | clear => cases hc
  | trans _ _ a b => exact (b hc).trans (a hc)

/-- What follows from side effects records no commit action. -/
theorem absorb_cq (hy : Bool) (p : Phase) (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) (w : W) : (absorb hy p k o no evs w).cq = w.cq := (absorb_mv hy p k o no evs w).cq

/-- The traversal creates and removes branches at once, and records no commit action either: those of a commit are from user effects of earlier batches. -/
theorem rounds_cq (n : Nat) (w : W) : (roundsE n w).1.cq = w.cq := (rounds_mv n w).cq

/-- The list `cq` after the blocks `ks` have recorded their actions, one after the other: a block is recorded once. -/
def order (cq ks : List BName) : List BName := ks.foldl (fun q k => if q.contains k then q else q ++ [k]) cq

theorem order_more (cq : List BName) : ∀ ks : List BName, ∃ l, order cq ks = cq ++ l := by
  intro ks
  induction ks generalizing cq with
  | nil => exact ⟨[], by simp [order]⟩
  | cons k ks ih =>
    simp only [order, List.foldl_cons]
    split
    · exact ih cq
    · obtain ⟨l, h⟩ := ih (cq ++ [k]); exact ⟨k :: l, by rw [← order, h]; simp⟩

theorem order_mem {cq : List BName} {x : BName} : ∀ {ks : List BName}, x ∈ order cq ks ↔ x ∈ cq ∨ x ∈ ks := by
  intro ks
  induction ks generalizing cq with
  | nil => simp [order]
  | cons k ks ih =>
    simp only [order, List.foldl_cons]
    rw [← order, ih]
    split
    · rename_i h
      have h : k ∈ cq := by simpa using h
      constructor
      · rintro (a | a)
        · exact .inl a
        · exact .inr (List.mem_cons_of_mem _ a)
      · rintro (a | a)
        · exact .inl a
        · rcases List.mem_cons.mp a with rfl | a
          · exact .inl h
          · exact .inr a
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((a | a) | a)
        · exact .inl a
        · exact .inr (.inl a)
        · exact .inr (.inr a)
      · rintro (a | a | a)
        · exact .inl (.inl a)
        · exact .inl (.inr a)
        · exact .inr a

theorem order_nodup {cq : List BName} (h : cq.Nodup) : ∀ ks : List BName, (order cq ks).Nodup := by
  intro ks
  induction ks generalizing cq with
  | nil => exact h
  | cons k ks ih =>
    simp only [order, List.foldl_cons]
    split
    · exact ih h
    · rename_i hk
      refine ih (List.nodup_append.mpr ⟨h, by simp, fun a ha b hb e => hk ?_⟩)
      rw [List.mem_singleton] at hb
      subst hb e
      simpa using ha

/-- **The place of a block is that of its first re-run**: before it are exactly the blocks that had an action already or have re-run before it, whatever re-runs later. -/
theorem order_first {cq a b : List BName} {k : BName} (h1 : k ∉ cq) (h2 : k ∉ a) : ∃ l, order cq (a ++ k :: b) = order cq a ++ k :: l := by
  have h : ¬ (order cq a).contains k = true := by
    simp only [List.contains_iff_mem, order_mem, not_or]; exact ⟨h1, h2⟩
  obtain ⟨l, hl⟩ := order_more (order cq a ++ [k]) b
  refine ⟨l, ?_⟩
  have : order cq (a ++ k :: b) = order (order cq a ++ [k]) b := by
    simp only [order, List.foldl_append, List.foldl_cons] at h ⊢
    rw [ite_eq_right h]
  rw [this, hl]; simp

/-- **A run of RunEagerBlocks** (sec-runeagerblocks) from `w` to `w'`, with the list `o` of the blocks in the order in which MarkReactions found them. `ks` are the blocks that re-ran, in their
    order, and `n` is how many steps the model still allows: a run ends only when an exception leaves it, when no block waits, or when these steps are used up. -/
inductive EagerZ : Nat → List BName → W → List BName → W → Prop
  /-- an exception has left it -/
  | halt {n : Nat} {o : List BName} {w : W} (h : w.halt.isSome = true) : EagerZ (n + 1) o w [] w
  /-- no block waits -/
  | done {n : Nat} {o : List BName} {w : W} (h1 : alarm w = none) (h2 : w.woken = none) (h3 : ∀ k ks, nextB w.t o = some (k, ks) → stp (some k) (renew (outer w.t k) w).S (renew (outer w.t k) w).t = none) :
      EagerZ (n + 1) o w [] (match nextB w.t o with | none => w | some (k, _) => renew (outer w.t k) w)
  /-- the steps are used up -/
  | bound {o : List BName} (w : W) : EagerZ 0 o w [] w
  /-- the expression of a block that waits throws -/
  | throws {n : Nat} {o ks : List BName} {w w' : W} {P : Path} {v : Val} (h : w.halt = none) (ha : alarm w = some (P, v))
      (ht : EagerZ n o (raise (after false .user) .user w.t none [] P v w) ks w') : EagerZ (n + 1) o w ks w'
  /-- an `{#await}` waits -/
  | await {n : Nat} {o ks : List BName} {w w' : W} {s : Spec} (h : w.halt = none) (ha : alarm w = none) (hs : w.woken = some s)
      (ht : EagerZ n (newB (absorb false .user deepest w.t none (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).2 (w.at (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).1)).t.eags w.t.eags ++ o)
        (absorb false .user deepest w.t none (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).2 (w.at (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).1)) ks w') : EagerZ (n + 1) o w ks w'
  /-- the next block `k` re-runs, or the outermost one around it that waits -/
  | block {n : Nat} {o ks l : List BName} {w w' : W} {k : BName} {q : Res Nd} (h : w.halt = none) (ha : alarm w = none) (hs : w.woken = none) (hk : nextB w.t o = some (k, l))
      (hq : stp (some k) (renew (outer w.t k) w).S (renew (outer w.t k) w).t = some q)
      (ht : EagerZ n (k :: l ++ (renew (outer w.t k) w).S.eager q.ws)
        (absorb false .user deepest (renew (outer w.t k) w).t none q.evs
          (((renew (outer w.t k) w).commits (outer (renew (outer w.t k) w).t k)).at ⟨q.S, q.n (markM .user (renew (outer w.t k) w).S q.ws)⟩)) ks w') :
      EagerZ (n + 1) o w (outer (renew (outer w.t k) w).t k :: ks) w'

/-- **[[CommitActions]] has the blocks in the order of their first re-run** (sec-runeagerblocks, sec-updatebranchslot, conformance.runtime.client): for every state of the machine, `eagerE` is a
    run of RunEagerBlocks, and the list afterwards is `order` of the blocks that re-ran, in the sense of `order_first`. A block that only waits, throws or shows an `{#await}` adds nothing. -/
theorem eager_order : ∀ (n : Nat) (o : List BName) (w : W), ∃ ks, EagerZ n o w ks (eagerE n o w) ∧ (eagerE n o w).cq = order w.cq ks
  | 0, o, w => ⟨[], .bound w, rfl⟩
  | n + 1, o, w => by
    have hr : ∀ k (w : W), (renew k w).cq = w.cq := fun k w => (renew_mv k w).cq
    simp only [eagerE]
    split
    · rename_i h; exact ⟨[], .halt h, rfl⟩
    rename_i h
    have h : w.halt = none := by simpa using h
    split
    · rename_i P v ha
      obtain ⟨ks, h1, h2⟩ := eager_order n o (raise (after false .user) .user w.t none [] P v w)
      exact ⟨ks, .throws h ha h1, by rw [h2, (raise_mv (after_mv _ _) _ _ _ _ _ _ _).cq]⟩
    rename_i ha
    split
    · rename_i s hs
      obtain ⟨ks, h1, h2⟩ := eager_order n _ (absorb false .user deepest w.t none (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).2 (w.at (go .user 1 ⟨w.S, w.t.map (wakeM s)⟩).1))
      exact ⟨ks, .await h ha hs h1, by rw [h2, absorb_cq]; rfl⟩
    rename_i hs
    split
    · rename_i hk
      have := EagerZ.done (n := n) (o := o) (w := w) ha hs (by simp [hk])
      rw [hk] at this
      exact ⟨[], this, rfl⟩
    · rename_i k l hk
      split
      · rename_i hq
        have := EagerZ.done (n := n) (o := o) (w := w) ha hs (by intro k' ks' h; rw [hk] at h; cases h; exact hq)
        rw [hk] at this
        exact ⟨[], this, hr _ _⟩
      · rename_i q hq
        obtain ⟨ks, h1, h2⟩ := eager_order n _ (absorb false .user deepest (renew (outer w.t k) w).t none q.evs
          (((renew (outer w.t k) w).commits (outer (renew (outer w.t k) w).t k)).at ⟨q.S, q.n (markM .user (renew (outer w.t k) w).S q.ws)⟩))
        refine ⟨_, .block h ha hs hk hq h1, ?_⟩
        rw [h2, absorb_cq]
        show order (if (renew (outer w.t k) w).cq.contains _ then _ else _) ks = _
        rw [hr]
        rfl

/-! ## Promises -/

/-- What holds for the promises and the runs of the `{#await}` blocks of a machine. -/
structure SideOk (s : Side) : Prop where
  /-- the callbacks that are registered wait for promises that are not settled -/
  regs : ∀ x ∈ s.regs, s.proms.lookup x.1 = none ∧ x.2.2 < s.next
  /-- the callbacks that are queued are those of settled promises -/
  cbs : ∀ n L i, Mt.cb n L i ∈ s.cbs → (s.proms.lookup n).isSome = true ∧ i < s.next
  /-- one run for each place, with a number of its own -/
  keys : (s.runs.map (·.1)).Nodup
  ids : ∀ x ∈ s.runs, x.2.id < s.next
  /-- a settled run is not one of a promise that is not settled -/
  done : ∀ x ∈ s.runs, x.2.done = true → ∀ n, x.2.v = .prom n → (s.proms.lookup n).isSome = true
  /-- a callback of the last run of a block is one of the promise of that run -/
  mine : ∀ n L i, ((n, L, i) ∈ s.regs ∨ Mt.cb n L i ∈ s.cbs) → ∀ x ∈ s.runs, x.2.id = i → x.1 = L ∧ x.2.v = .prom n

/-- `SideOk` of a machine. -/
def Prom (w : W) : Prop := SideOk (side w)

theorem keys_new {runs : List (Path × Run)} (h : (runs.map (·.1)).Nodup) (L : Path) (r : Run) : (((L, r) :: runs.filter (·.1 != L)).map (·.1)).Nodup := by
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, h.sublist (List.filter_sublist.map _)⟩
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
  have := (List.mem_filter.mp hx).2
  rw [he] at this
  simp at this

/-- A new run of the block at `L`, with a callback for its promise. -/
theorem listen_ok {w : W} (h : Prom w) (hy : Bool) (L : Path) (n : Nat) : Prom (w.listen hy L n) := by
  have key : ∀ (rs : List (Nat × Path × Nat)) (cs : List Mt), (∀ x ∈ rs, x ∈ w.regs ∨ (x = (n, L, w.next) ∧ w.proms.lookup n = none)) →
      (∀ m ∈ cs, m ∈ (side w).cbs ∨ (m = .cb n L w.next ∧ (w.proms.lookup n).isSome = true)) →
      SideOk ⟨w.cq, w.proms, rs, cs, (L, ⟨w.next, .prom n, false⟩) :: w.runs.filter (·.1 != L), w.next + 1⟩ := by
    intro rs cs h1 h2
    refine ⟨fun x hx => ?_, fun m M i hx => ?_, keys_new h.keys _ _, fun x hx => ?_, fun x hx hd => ?_, fun m M i hm x hx hi => ?_⟩
    · rcases h1 x hx with g | ⟨rfl, g⟩
      · exact ⟨(h.regs x g).1, Nat.lt_succ_of_lt (h.regs x g).2⟩
      · exact ⟨g, Nat.lt_succ_self _⟩
    · rcases h2 _ hx with g | ⟨g, g'⟩
      · exact ⟨(h.cbs _ _ _ g).1, Nat.lt_succ_of_lt (h.cbs _ _ _ g).2⟩
      · cases g; exact ⟨g', Nat.lt_succ_self _⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.ids x (List.mem_filter.mp hx).1)
    · rcases List.mem_cons.mp hx with rfl | hx
      · cases hd
      · exact h.done x (List.mem_filter.mp hx).1 hd
    · have hm : ((m, M, i) ∈ w.regs ∨ Mt.cb m M i ∈ (side w).cbs) ∨ (m = n ∧ M = L ∧ i = w.next) := by
        rcases hm with hm | hm
        · rcases h1 _ hm with g | ⟨g, _⟩
          · exact .inl (.inl g)
          · cases g; exact .inr ⟨rfl, rfl, rfl⟩
        · rcases h2 _ hm with g | ⟨g, _⟩
          · exact .inl (.inr g)
          · cases g; exact .inr ⟨rfl, rfl, rfl⟩
      rcases hm with hm | ⟨rfl, rfl, rfl⟩
      · have hlt : i < w.next := by
          rcases hm with g | g
          · exact (h.regs _ g).2
          · exact (h.cbs _ _ _ g).2
        rcases List.mem_cons.mp hx with rfl | hx
        · subst hi; exact absurd hlt (Nat.lt_irrefl _)
        · exact h.mine m M i hm x (List.mem_filter.mp hx).1 hi
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨rfl, rfl⟩
        · have := h.ids x (List.mem_filter.mp hx).1
          rw [hi] at this; exact absurd this (Nat.lt_irrefl _)
  have hq : ∀ (b : Bool) (w' : W), side (if b then w' else w'.push (.pend L w.next)) = side w' := by
    intro b w'; cases b
    · exact (by unfold W.push side; dsimp only; split <;> simp [isCb] : side (w'.push (.pend L w.next)) = side w')
    · rfl
  unfold Prom W.listen
  dsimp only
  rw [hq]
  split
  · rename_i hs
    refine key w.regs _ (fun x hx => .inl hx) (fun m hm => ?_)
    simp only [List.filter_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact .inl hm
    · exact .inr ⟨List.mem_singleton.mp (List.mem_filter.mp hm).1, hs⟩
  · rename_i hs
    refine key _ _ (fun x hx => ?_) (fun m hm => .inl hm)
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · exact .inr ⟨List.mem_singleton.mp hx, Option.not_isSome_iff_eq_none.mp hs⟩

/-- **The moves of the machine keep it**, and settle no promise. -/
theorem Moves.ok {c : Bool} {w w' : W} (h : Moves c w w') : w'.proms = w.proms ∧ (Prom w → Prom w') := by
  induction h with
  | keep h => exact ⟨congrArg Side.proms h, fun hw => by unfold Prom; rw [h]; exact hw⟩
  | listen w hy L n => exact ⟨by unfold W.listen; dsimp only; split <;> split <;> rfl, fun hw => listen_ok hw hy L n⟩
  | plain w L v hv =>
    refine ⟨rfl, fun h => ⟨fun x hx => ⟨(h.regs x hx).1, Nat.lt_succ_of_lt (h.regs x hx).2⟩, fun n M i hx => ⟨(h.cbs _ _ _ hx).1, Nat.lt_succ_of_lt (h.cbs _ _ _ hx).2⟩,
      keys_new h.keys _ _, fun x hx => ?_, fun x hx hd n hn => ?_, fun n M i hm x hx hi => ?_⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.ids x (List.mem_filter.mp hx).1)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hn (hv n)
      · exact h.done x (List.mem_filter.mp hx).1 hd n hn
    · rcases List.mem_cons.mp hx with rfl | hx
      · have hlt : i < w.next := by
          rcases hm with g | g
          · exact (h.regs _ g).2
          · exact (h.cbs _ _ _ g).2
        subst hi; exact absurd hlt (Nat.lt_irrefl _)
      · exact h.mine n M i hm x (List.mem_filter.mp hx).1 hi
  | commit w k => exact ⟨rfl, fun h => ⟨h.regs, h.cbs, h.keys, h.ids, h.done, h.mine⟩⟩
  | clear w => exact ⟨rfl, fun h => ⟨h.regs, h.cbs, h.keys, h.ids, h.done, h.mine⟩⟩
  | trans _ _ a b => exact ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩

/-! ## Microtasks -/

theorem gone1_mv (a : Awt) (ok : Bool) (v : Val) (w : W) : Moves true w (gone1 a ok v w) := by
  unfold gone1
  split
  · exact .keep rfl
  · split
    · exact .refl _
    · exact raise_mv (after_mv _ _) _ _ _ _ _ _ _

theorem arrive_mv (a : Awt) (ok : Bool) (v : Val) (w : W) : Moves true w (arrive a ok v w) := by
  have h1 : ∀ m evs, Moves true w (absorb false .out deepest w.t none evs (w.ensure.at m)) := fun m evs => .back (absorb_mv _ _ _ _ _ _ _) (.same (ensure_mv w) rfl)
  exact .back (gone1_mv _ _ _ _) (h1 _ _)

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [eq_of_beq he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem nodup_key {runs : List (Path × Run)} (h : (runs.map (·.1)).Nodup) {x y : Path × Run} (hx : x ∈ runs) (hy : y ∈ runs) (he : x.1 = y.1) : x = y := by
  induction runs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with e1 | g1 <;> rcases List.mem_cons.mp hy with e2 | g2
    · rw [e1, e2]
    · subst e1; exact absurd (List.mem_map.mpr ⟨y, g2, he.symm⟩) h.1
    · subst e2; exact absurd (List.mem_map.mpr ⟨x, g1, he⟩) h.1
    · exact ih h.2 g1 g2

/-- The first microtask is no longer queued. -/
theorem pop_ok {w : W} {m : Mt} {q : List Mt} (h : Prom w) (hq : w.queue = m :: q) : Prom { w with queue := q } := by
  have hs : ∀ x, x ∈ q.filter isCb → x ∈ (side w).cbs := fun x hx => by
    show x ∈ w.queue.filter isCb
    rw [hq, List.filter_cons]; split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  exact ⟨h.regs, fun n L i hx => h.cbs n L i (hs _ hx), h.keys, h.ids, h.done, fun n L i hm => h.mine n L i (hm.imp id (hs _))⟩

/-- A callback runs: it settles the run that it belongs to, whose promise is settled. -/
theorem settled_ok (k n : Nat) (L : Path) (i : Nat) {w : W} (h : Prom w) (hp : (w.proms.lookup n).isSome = true) (hm : ∀ x ∈ w.runs, x.2.id = i → x.1 = L ∧ x.2.v = .prom n) :
    (Pkg00Front26.settled k n L i w).proms = w.proms ∧ Prom (Pkg00Front26.settled k n L i w) := by
  unfold Pkg00Front26.settled
  split
  · rename_i a r ok v ha hr hv
    dsimp only
    split
    · exact ⟨rfl, h⟩
    · rename_i hi
      have hi : r.id = i := by simpa using hi
      have hf : Prom (w.finish L) := by
        have hmem : ∀ x ∈ (w.finish L).runs, ∃ y ∈ w.runs, x.1 = y.1 ∧ x.2.id = y.2.id ∧ x.2.v = y.2.v ∧ (x.2.done = true → y.2.done = true ∨ y.1 = L) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          refine ⟨y, hy, ?_⟩
          dsimp only; split
          · rename_i he; exact ⟨rfl, rfl, rfl, fun _ => .inr he⟩
          · exact ⟨rfl, rfl, rfl, fun h => .inl h⟩
        refine ⟨h.regs, h.cbs, ?_, fun x hx => ?_, fun x hx hd m hv' => ?_, fun m M j hj x hx hx' => ?_⟩
        · have : (w.finish L).runs.map (·.1) = w.runs.map (·.1) := by
            simp only [W.finish, List.map_map]
            refine List.map_congr_left fun x _ => ?_
            simp only [Function.comp]; split <;> rfl
          show ((w.finish L).runs.map (·.1)).Nodup
          rw [this]; exact h.keys
        · obtain ⟨y, hy, _, e, _⟩ := hmem x hx; rw [e]; exact h.ids y hy
        · obtain ⟨y, hy, _, _, e, hd'⟩ := hmem x hx
          rcases hd' hd with g | g
          · exact h.done y hy g m (e ▸ hv')
          · have hy' := nodup_key h.keys hy (lookup_mem hr) g
            subst hy'
            have := (hm _ hy hi).2
            rw [e, this] at hv'
            cases hv'; exact hp
        · obtain ⟨y, hy, e1, e2, e3, _⟩ := hmem x hx
          rw [e1, e3]; exact h.mine m M j hj y hy (e2 ▸ hx')
      have h1 := (Moves.back (flushSync_mv k { arrive a ok v (w.finish L) with halt := none }) (.same (arrive_mv a ok v (w.finish L)) rfl)).ok
      exact ⟨h1.1, h1.2 hf⟩
  · exact ⟨rfl, h⟩

/-- **The microtasks** settle no promise, and each callback that they run is one of a settled promise and of the run with its number. -/
theorem micro_ok (k : Nat) : ∀ (n : Nat) {w : W}, Prom w → (microE k n w).proms = w.proms ∧ Prom (microE k n w)
  | 0, w, h => by simp only [microE]; split <;> exact ⟨rfl, h⟩
  | n + 1, w, h => by
    simp only [microE]
    split
    · exact ⟨rfl, h⟩
    split
    · exact ⟨rfl, h⟩
    · rename_i p L i q hq
      have hm : Mt.cb p L i ∈ (side w).cbs := by show _ ∈ w.queue.filter isCb; rw [hq]; simp [isCb]
      have h1 := settled_ok k p L i (pop_ok h hq) (h.cbs _ _ _ hm).1 (h.mine p L i (.inr hm))
      have h2 := micro_ok k n h1.2
      exact ⟨h2.1.trans h1.1, h2.2⟩
    · rename_i q hq
      have h1 := (flushSync_mv k { w with queue := q }).ok
      have h2 := micro_ok k n (h1.2 (pop_ok h hq))
      exact ⟨h2.1.trans h1.1, h2.2⟩
    · rename_i g q hq
      have h0 := pop_ok h hq
      have h1 := micro_ok k n (w := if g = w.gen then drain (flushSync k) k { w with queue := q } else { w with queue := q }) (by
        split
        · exact (drain_mv (flushSync_mv k) k _).ok.2 h0
        · exact h0)
      refine ⟨h1.1.trans ?_, h1.2⟩
      split
      · exact (drain_mv (flushSync_mv k) k _).ok.1
      · rfl

/-! ## Operations -/

theorem alone_mv {f : W → W} (hf : ∀ w, Moves true w (f w)) (w : W) : Moves true w (alone f w).1 := .same (.back (hf { w with evs := [] }) (.keep rfl)) rfl

theorem resetH_mv (b : Bnd) (w : W) : Moves true w (resetH b w) := by
  unfold resetH; split
  · exact .keep rfl
  · exact .same (reset1_mv (absorb_mv _ _ _) _ _ w) rfl

theorem act_mv (a : CAct) (w : W) : Moves true w (act a w).1 := by
  unfold act
  split
  · exact alone_mv (fun w => resetH_mv _ w) w
  · exact alone_mv (fun w => callE_mv [a] w) w

theorem syncH_mv (w : W) : Moves true w (syncH w) := by
  unfold syncH; dsimp only; split
  · exact .back (ensure_mv _) (flushSync_mv _ _)
  · exact flushSync_mv _ _

theorem fire_mv (z : StZ) (e : Event) : Moves true z.w (fireZ z e).w :=
  fireZ_kept (P := fun w => Moves true z.w w) ⟨fun a w h => .back (act_mv a w) h, fun _ h => .same h rfl, fun b v w h =>
    .back (alone_mv (fun w' => .back (ensure_mv _) (catches_mv (after_mv false .out) .out w.t [] none b v w')) w) h, fun w h => .back (alone_mv syncH_mv w) h⟩ z e (.keep rfl)

/-- A promise is settled: its callbacks are queued, in the order in which they were registered. The first outcome stays. -/
theorem settle_ok (n : Nat) (ok : Bool) (v : Val) {w : W} (h : Prom w) (hn : w.halt = none) :
    (∀ m, ((OpE.settle n ok v).run w).proms.lookup m = (w.proms.lookup m).or (if n = m then some (ok, v) else none)) ∧ Prom ((OpE.settle n ok v).run w) := by
  simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
  split
  · rename_i hs
    refine ⟨fun m => ?_, h⟩
    split
    · rename_i he; subst he; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs; rw [hx]; rfl
    · cases w.proms.lookup m <;> rfl
  · rename_i hs
    have hs : w.proms.lookup n = none := Option.not_isSome_iff_eq_none.mp hs
    have hl : ∀ m, ((n, ok, v) :: w.proms).lookup m = (w.proms.lookup m).or (if n = m then some (ok, v) else none) := by
      intro m
      simp only [List.lookup]
      split
      · rename_i he
        have he := eq_of_beq he
        subst he; simp [hs]
      · rename_i he
        have he : ¬ n = m := fun h => by subst h; simp at he
        simp [he]
    refine ⟨hl, ?_⟩
    have mono : ∀ m, (w.proms.lookup m).isSome = true → (((n, ok, v) :: w.proms).lookup m).isSome = true := fun m hm => by
      rw [hl]; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm; rw [hx]; rfl
    have hc : ∀ m M i, Mt.cb m M i ∈ (w.queue ++ (w.regs.filter (·.1 = n)).map fun x => Mt.cb n x.2.1 x.2.2).filter isCb → Mt.cb m M i ∈ (side w).cbs ∨ (m = n ∧ (n, M, i) ∈ w.regs) := by
      intro m M i hx
      rw [List.filter_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · obtain ⟨y, hy, he⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
        obtain ⟨y1, y2⟩ := List.mem_filter.mp hy
        cases he
        have y2 : y.1 = n := by simpa using y2
        exact .inr ⟨rfl, by rw [← y2]; exact y1⟩
    refine ⟨fun x hx => ?_, fun m M i hx => ?_, h.keys, h.ids, fun x hx hd m hv => mono m (h.done x hx hd m hv), fun m M i hm x hx hi => ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      refine ⟨?_, (h.regs x h1).2⟩
      show ((n, ok, v) :: w.proms).lookup x.1 = none
      rw [hl, show w.proms.lookup x.1 = none from (h.regs x h1).1]
      have : ¬ n = x.1 := fun e => by rw [e] at h2; simp at h2
      simp [this]
    · rcases hc m M i hx with g | ⟨rfl, g⟩
      · exact ⟨mono m (h.cbs _ _ _ g).1, (h.cbs _ _ _ g).2⟩
      · refine ⟨?_, (h.regs _ g).2⟩
        show (((m, ok, v) :: w.proms).lookup m).isSome = true
        rw [hl]; simp [hs]
    · rcases hm with hm | hm
      · exact h.mine m M i (.inl (List.mem_filter.mp hm).1) x hx hi
      · rcases hc m M i hm with g | ⟨rfl, g⟩
        · exact h.mine m M i (.inr g) x hx hi
        · exact h.mine m M i (.inl g) x hx hi

/-- The outcome with which an operation settles the promise `n`. -/
def settles (n : Nat) : OpZ → Option (Bool × Val)
  | .settle m ok v => if m = n then some (ok, v) else none
  | _ => none

/-- **One operation**: it settles the promise that it names, if nothing has settled it before, and no other. -/
theorem op_prom (o : OpZ) {z : StZ} (h : Prom z.w) (hn : z.w.halt = none) :
    (∀ n, (opZ o z).1.w.proms.lookup n = (z.w.proms.lookup n).or (settles n o)) ∧ Prom (opZ o z).1.w := by
  have same : ∀ {w' : W}, w'.proms = z.w.proms → (settles · o) = (fun _ => none) → ∀ n, w'.proms.lookup n = (z.w.proms.lookup n).or (settles n o) := fun h1 h2 n => by
    rw [h1, congrFun h2 n, Option.or_none]
  have mv : ∀ {w' : W}, Moves true z.w w' → (settles · o) = (fun _ => none) → (∀ n, w'.proms.lookup n = (z.w.proms.lookup n).or (settles n o)) ∧ Prom w' := fun h1 h2 =>
    ⟨same h1.ok.1 h2, h1.ok.2 h⟩
  have old : ∀ {w' : W}, Moves true { z.w with evs := [] } w' → Moves true z.w { w' with evs := z.w.evs } := fun h => .same (.back h (.keep rfl)) rfl
  cases ho : o.old with
  | none =>
    unfold opZ
    rw [hn]
    cases o <;> try cases ho
    all_goals
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact mv (.refl _) rfl
      · first
          | exact mv (fire_mv _ _) rfl
          | (rcases userZ_w z _ _ _ _ with e | e <;> rw [e])
            · exact mv (.back (fire_mv (z.give _ _ _) _) (.keep rfl)) rfl
            · exact mv (.back (tick_mv _) (.back (fire_mv (z.give _ _ _) _) (.keep rfl))) rfl
  | some x =>
    rw [opZ_old ho z hn, next_w]
    have h0 : Prom { z.w with evs := [] } := h
    cases o <;> cases ho
    · refine mv (old ?_) rfl
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact .keep rfl
      · exact .same (.back (ensure_mv _) (.keep rfl)) rfl
    · refine mv (old ?_) rfl
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact .back (flushSync_mv _ _) (.keep rfl)
    · exact settle_ok _ _ _ h0 hn
    · rename_i k
      have hr : ∀ k, (OpE.micro k).run { z.w with evs := [] } = microE k k { z.w with evs := [] } := fun k => by simp [OpE.run, hn]
      rw [hr]
      have h1 := micro_ok k k h0
      exact ⟨same h1.1 rfl, h1.2⟩
    · refine mv (old ?_) rfl
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact .keep rfl
      · have h9 := after_mv (c := true) false .out z.w.t z.w.t.stop ({ ({ z.w with evs := [], halt := none } : W) with dead := true } : W)
        exact .same (.back h9 (.keep rfl)) rfl

theorem mount_prom (hy thr : Bool) (p : AppZ) : (startZ (p.mount hy thr)).1.w.proms = [] ∧ Prom (startZ (p.mount hy thr)).1.w := by
  have h := (Moves.same (d := (startZ (p.mount hy thr)).1.w) (begin_mv hy p.toE.hyVar
    ((Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).S.sync (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).n) (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).n
    (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).evs) rfl).ok
  refine ⟨h.1, h.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [side]

theorem halt_stays : ∀ (os : List OpZ) (z : StZ), z.w.halt.isSome = true → (opsZ os z).1 = z
  | [], _, _ => rfl
  | o :: os, z, h => by
    have : (opZ o z).1 = z := by unfold opZ; simp [h]
    simp only [opsZ, this]
    exact halt_stays os z h

theorem ops_prom : ∀ (os : List OpZ) {z : StZ}, Prom z.w → (opsZ os z).1.w.halt = none →
    (∀ n, (opsZ os z).1.w.proms.lookup n = (z.w.proms.lookup n).or (os.findSome? (settles n))) ∧ Prom (opsZ os z).1.w
  | [], z, h, _ => ⟨fun n => by simp [opsZ], h⟩
  | o :: os, z, h, hn => by
    have h0 : z.w.halt = none := by
      cases he : z.w.halt with
      | none => rfl
      | some x => rw [halt_stays (o :: os) z (by simp [he])] at hn; rw [he] at hn; cases hn
    obtain ⟨h1, h2⟩ := op_prom o h h0
    obtain ⟨g1, g2⟩ := ops_prom os (z := (opZ o z).1) h2 hn
    refine ⟨fun n => ?_, g2⟩
    show (opsZ os (opZ o z).1).1.w.proms.lookup n = _
    rw [g1, h1, List.findSome?_cons, Option.or_assoc]
    cases settles n o <;> rfl

/-- **What the promises of a component follow from** (conformance.runtime.client, sec-createawaitblock): after any operations of any component of the joined language, if no exception has left it,
    * the outcome of a promise is the first one that the operations gave it;
    * the callbacks that wait are for promises that no operation has settled;
    * a callback that is queued is one of a settled promise, and if it is for the last run of a block, of the promise of this run;
    * a run that is over is not one of a promise that no operation has settled. -/
theorem promises_z (hy thr : Bool) (p : AppZ) (ops : List OpZ) (hn : (runZ hy thr p ops).1.w.halt = none) :
    let w := (runZ hy thr p ops).1.w
    (∀ n, w.proms.lookup n = ops.findSome? (settles n)) ∧
    (∀ n L i, (n, L, i) ∈ w.regs → ops.findSome? (settles n) = none) ∧
    (∀ n L i, Mt.cb n L i ∈ w.queue → ∃ x, ops.findSome? (settles n) = some x ∧ ∀ r, w.runs.lookup L = some r → r.id = i → r.v = .prom n) ∧
    (∀ L r n, w.runs.lookup L = some r → r.done = true → r.v = .prom n → ∃ x, ops.findSome? (settles n) = some x) := by
  obtain ⟨m1, m2⟩ := mount_prom hy thr p
  obtain ⟨h1, h2⟩ := ops_prom ops m2 hn
  have h1 : ∀ n, (runZ hy thr p ops).1.w.proms.lookup n = ops.findSome? (settles n) := fun n => by
    have := h1 n; rw [m1] at this; exact this
  refine ⟨h1, fun n L i h => ?_, fun n L i h => ?_, fun L r n hr hd hv => ?_⟩
  · rw [← h1]; exact (h2.regs _ h).1
  · have hm : Mt.cb n L i ∈ (side (runZ hy thr p ops).1.w).cbs := List.mem_filter.mpr ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h2.cbs _ _ _ hm).1
    exact ⟨x, (h1 n).symm.trans hx, fun r hr hi => (h2.mine n L i (.inr hm) _ (lookup_mem hr) hi).2⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h2.done _ (lookup_mem hr) hd n hv)
    exact ⟨x, (h1 n).symm.trans hx⟩

end SvelteSSR.Pkg00Front29
