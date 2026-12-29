/-
  Annex D.7 (SvelteSSR), work package 00-front-29: an `{#await}` that waits does not lose its callback (conformance.runtime.client, sec-createawaitblock).

  `promises_z` says that the callbacks that there are belong to the right promises. It would hold for a machine that registers none. `waits_z` is the other half: after any operations of any
  component, a run of an `{#await}` that is not over is one of a promise and has its callback, registered or queued, unless a microtask has run this callback when the block was destroyed
  (`Lost`). So the outcome of a promise reaches each block that still waits for it (`waits_settled`).
-/
import SvelteSSR.Pkg00Front29

namespace SvelteSSR.Pkg00Front29

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 SvelteSSR.Pkg00Front27

set_option autoImplicit false

/-- Every run that is not over has its callback, but for those with the numbers in `G`. -/
def WaitS (G : Nat → Prop) (s : Side) : Prop := ∀ x ∈ s.runs, x.2.done = false →
  ∃ n, x.2.v = .prom n ∧ ((n, x.1, x.2.id) ∈ s.regs ∨ Mt.cb n x.1 x.2.id ∈ s.cbs ∨ G x.2.id)

/-- `WaitS` of a machine. -/
def Waits (G : Nat → Prop) (w : W) : Prop := WaitS G (side w)

theorem Waits.more {G H : Nat → Prop} {w : W} (h : Waits G w) (k : ∀ i, G i → H i) : Waits H w := fun x hx hd => by
  obtain ⟨n, h1, h2⟩ := h x hx hd
  exact ⟨n, h1, h2.imp id (Or.imp id (k _))⟩

/-- A new run has a callback, and the others keep theirs. -/
theorem listen_waits {G : Nat → Prop} {w : W} (h : Waits G w) (hy : Bool) (L : Path) (n : Nat) : Waits G (w.listen hy L n) := by
  have hq : ∀ (b : Bool) (w' : W), side (if b then w' else w'.push (.pend L w.next)) = side w' := by
    intro b w'; cases b
    · exact (by unfold W.push side; dsimp only; split <;> simp [isCb] : side (w'.push (.pend L w.next)) = side w')
    · rfl
  unfold Waits W.listen
  dsimp only
  rw [hq]
  split
  · intro x hx hd
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n, rfl, .inr (.inl (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))⟩
    · obtain ⟨m, h1, h2⟩ := h x (List.mem_filter.mp hx).1 hd
      refine ⟨m, h1, h2.imp id (Or.imp (fun g => ?_) id)⟩
      exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_filter.mp g).1, rfl⟩
  · intro x hx hd
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n, rfl, .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩
    · obtain ⟨m, h1, h2⟩ := h x (List.mem_filter.mp hx).1 hd
      exact ⟨m, h1, h2.imp (List.mem_append_left _) id⟩

theorem Moves.waits {G : Nat → Prop} {c : Bool} {w w' : W} (h : Moves c w w') : Waits G w → Waits G w' := by
  induction h with
  | keep h => intro hw; unfold Waits; rw [h]; exact hw
  | listen w hy L n => exact fun hw => listen_waits hw hy L n
  | plain w L v hv =>
    intro h x hx hd
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hd
    · exact h x (List.mem_filter.mp hx).1 hd
  | commit => exact id
  | clear => exact id
  | trans _ _ a b => exact fun h => b (a h)

/-- **The microtask of a callback** at the front of the queue: afterwards the run is over, or another one is the last one of the block, or the block was destroyed. The other runs keep
    their callbacks. -/
theorem settled_waits {G : Nat → Prop} (k n : Nat) (L : Path) (i : Nat) {q : List Mt} {w : W} (h : Prom w) (hw : Waits G w) (hq : w.queue = .cb n L i :: q) :
    Waits (fun j => G j ∨ (j = i ∧ w.awt L = none)) (Pkg00Front26.settled k n L i { w with queue := q }) := by
  have hm : Mt.cb n L i ∈ (side w).cbs := by show _ ∈ w.queue.filter isCb; rw [hq]; simp [isCb]
  -- a run with another number keeps its callback
  have other : ∀ x ∈ w.runs, x.2.done = false → x.2.id ≠ i → ∃ m, x.2.v = .prom m ∧ ((m, x.1, x.2.id) ∈ w.regs ∨ Mt.cb m x.1 x.2.id ∈ q.filter isCb ∨ G x.2.id) := by
    intro x hx hd hi
    obtain ⟨m, h1, h2⟩ := hw x hx hd
    refine ⟨m, h1, h2.imp id (Or.imp (fun g => ?_) id)⟩
    have g : Mt.cb m x.1 x.2.id ∈ w.queue.filter isCb := g
    rw [hq, List.filter_cons] at g
    simp only [isCb, ite_true] at g
    rcases List.mem_cons.mp g with e | g
    · cases e; exact absurd rfl hi
    · exact g
  have mine : ∀ x ∈ w.runs, x.2.id = i → x.1 = L ∧ x.2.v = .prom n := h.mine n L i (.inr hm)
  have look : ∀ x ∈ w.runs, x.1 = L → w.runs.lookup L = some x.2 := by
    intro x hx he
    cases hl : w.runs.lookup L with
    | some r => rw [nodup_key h.keys hx (lookup_mem hl) he]
    | none =>
      have := List.lookup_eq_none_iff.mp hl x hx
      rw [he] at this; simp at this
  unfold Pkg00Front26.settled
  split
  · rename_i a r ok v ha hr hv
    have hr : w.runs.lookup L = some r := hr
    dsimp only
    split
    · rename_i hi
      have hi : r.id ≠ i := by simpa using hi
      intro x hx hd
      have hx : x ∈ w.runs := hx
      have hne : x.2.id ≠ i := fun e => hi (by have := look x hx (mine x hx e).1; rw [hr] at this; cases this; exact e)
      obtain ⟨m, h1, h2⟩ := other x hx hd hne
      exact ⟨m, h1, h2.imp id (Or.imp id .inl)⟩
    · rename_i hi
      have hi : r.id = i := by simpa using hi
      have hf : Waits (fun j => G j ∨ (j = i ∧ w.awt L = none)) (({ w with queue := q } : W).finish L) := by
        intro x hx hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        dsimp only at hd ⊢
        split at hd
        · cases hd
        · rename_i hL
          rw [ite_eq_right hL]
          have hne : y.2.id ≠ i := fun e => hL (mine y hy e).1
          obtain ⟨m, h1, h2⟩ := other y hy hd hne
          exact ⟨m, h1, h2.imp id (Or.imp id .inl)⟩
      have h1 := (Moves.back (flushSync_mv k { arrive a ok v (({ w with queue := q } : W).finish L) with halt := none })
        (.same (arrive_mv a ok v (({ w with queue := q } : W).finish L)) rfl)).waits hf
      exact h1
  · rename_i hno
    intro x hx hd
    have hx : x ∈ w.runs := hx
    by_cases hi : x.2.id = i
    · obtain ⟨e1, e2⟩ := mine x hx hi
      refine ⟨n, e2, .inr (.inr (.inr ⟨hi, ?_⟩))⟩
      cases ha : w.awt L with
      | none => rfl
      | some a =>
        obtain ⟨⟨ok, v⟩, hp⟩ := Option.isSome_iff_exists.mp (h.cbs _ _ _ hm).1
        exact absurd hp (hno a x.2 ok v ha (look x hx e1))
    · obtain ⟨m, h1, h2⟩ := other x hx hd hi
      exact ⟨m, h1, h2.imp id (Or.imp id .inl)⟩

/-- The machine before each microtask that `microE k n` runs. -/
def heads (k : Nat) : Nat → W → List W
  | 0, _ => []
  | n + 1, w => if w.halt.isSome then [] else match w.queue with
    | [] => []
    | .cb p L i :: q => w :: heads k n (settled k p L i { w with queue := q })
    | .tick :: q => w :: heads k n (flushSync k { w with queue := q })
    | .drain g :: q => w :: heads k n (if g = w.gen then drain (flushSync k) k { w with queue := q } else { w with queue := q })

/-- The machine before each microtask that the operations run. -/
def headsZ : List OpZ → StZ → List W
  | [], _ => []
  | o :: os, z => (match o with
    | .micro k => if z.w.halt.isSome then [] else heads k k { z.w with evs := [] }
    | _ => []) ++ headsZ os (opZ o z).1

/-- The callback with the number `i` ran in one of the machines `ws` in which its `{#await}` was destroyed: it did nothing. -/
def Lost (ws : List W) (i : Nat) : Prop := ∃ w ∈ ws, ∃ n L q, w.queue = .cb n L i :: q ∧ w.awt L = none

theorem micro_waits (k : Nat) : ∀ (n : Nat) {G : Nat → Prop} {w : W}, Prom w → Waits G w → Waits (fun i => G i ∨ Lost (heads k n w) i) (microE k n w)
  | 0, G, w, _, hw => by simp only [microE]; split <;> exact hw.more fun _ => .inl
  | n + 1, G, w, h, hw => by
    have hs : ∀ m q, isCb m = false → w.queue = m :: q → side ({ w with queue := q } : W) = side w := fun m q hm hq => by simp only [side]; rw [hq]; simp [hm]
    have keep : ∀ m q w', isCb m = false → w.queue = m :: q → Moves true { w with queue := q } w' → Waits (fun i => G i ∨ Lost (w :: heads k n w') i) (microE k n w') := fun m q w' hm hq hv => by
      have hw' : Waits G { w with queue := q } := by unfold Waits; rw [hs m q hm hq]; exact hw
      exact (micro_waits k n (hv.ok.2 (pop_ok h hq)) (hv.waits hw')).more fun j hj => hj.imp id fun ⟨v, hv, g⟩ => ⟨v, List.mem_cons_of_mem _ hv, g⟩
    simp only [microE, heads]
    split
    · exact hw.more fun _ => .inl
    · rcases hq : w.queue with _ | ⟨_ | _ | _, q⟩
      · exact hw.more fun _ => .inl
      · rename_i p L i
        have hm : Mt.cb p L i ∈ (side w).cbs := by show _ ∈ w.queue.filter isCb; rw [hq]; simp [isCb]
        have h1 := settled_ok k p L i (pop_ok h hq) (h.cbs _ _ _ hm).1 (h.mine p L i (.inr hm))
        refine (micro_waits k n h1.2 (settled_waits k p L i h hw hq)).more fun j hj => ?_
        rcases hj with (g | ⟨rfl, g⟩) | ⟨v, hv, g⟩
        · exact .inl g
        · exact .inr ⟨w, List.mem_cons_self, p, L, q, hq, g⟩
        · exact .inr ⟨v, List.mem_cons_of_mem _ hv, g⟩
      · refine keep _ q _ rfl hq ?_
        split
        · exact drain_mv (flushSync_mv k) k _
        · exact .refl _
      · exact keep _ q _ rfl hq (flushSync_mv k _)

/-- A promise is settled: the callbacks that wait for it are queued, and none is dropped. -/
theorem settle_waits {G : Nat → Prop} (n : Nat) (ok : Bool) (v : Val) {w : W} (hw : Waits G w) (hn : w.halt = none) : Waits G ((OpE.settle n ok v).run w) := by
  simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
  split
  · exact hw
  · intro x hx hd
    obtain ⟨m, h1, h2⟩ := hw x hx hd
    refine ⟨m, h1, ?_⟩
    rcases h2 with g | g | g
    · have g : (m, x.1, x.2.id) ∈ w.regs := g
      by_cases hm : m = n
      · subst hm
        refine .inr (.inl (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨g, by simp⟩, rfl⟩), rfl⟩))
      · exact .inl (List.mem_filter.mpr ⟨g, by simpa using hm⟩)
    · exact .inr (.inl (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_filter.mp g).1, rfl⟩))
    · exact .inr (.inr g)

theorem op_waits (o : OpZ) {G : Nat → Prop} {z : StZ} (h : Prom z.w) (hw : Waits G z.w) (hn : z.w.halt = none) :
    Waits (fun i => G i ∨ Lost (headsZ [o] z) i) (opZ o z).1.w := by
  have mv : ∀ {w' : W}, Moves true z.w w' → Waits (fun i => G i ∨ Lost (headsZ [o] z) i) w' := fun h1 => (h1.waits hw).more fun _ => .inl
  have old : ∀ {w' : W}, Moves true { z.w with evs := [] } w' → Moves true z.w { w' with evs := z.w.evs } := fun h => .same (.back h (.keep rfl)) rfl
  cases ho : o.old with
  | none =>
    unfold opZ
    rw [hn]
    cases o <;> try cases ho
    all_goals
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact mv (.refl _)
      · first
          | exact mv (fire_mv _ _)
          | (rcases userZ_w z _ _ _ _ with e | e <;> rw [e])
            · exact mv (.back (fire_mv (z.give _ _ _) _) (.keep rfl))
            · exact mv (.back (tick_mv _) (.back (fire_mv (z.give _ _ _) _) (.keep rfl)))
  | some x =>
    rw [opZ_old ho z hn, next_w]
    have h0 : Prom { z.w with evs := [] } := h
    have hw0 : Waits G { z.w with evs := [] } := hw
    cases o <;> cases ho
    · refine mv (old ?_)
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact .keep rfl
      · exact .same (.back (ensure_mv _) (.keep rfl)) rfl
    · refine mv (old ?_)
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact .back (flushSync_mv _ _) (.keep rfl)
    · exact (settle_waits _ _ _ hw0 hn).more fun _ => .inl
    · rename_i k
      have hr : ∀ k, (OpE.micro k).run { z.w with evs := [] } = microE k k { z.w with evs := [] } := fun k => by simp [OpE.run, hn]
      rw [hr]
      have e : headsZ [.micro k] z = heads k k { z.w with evs := [] } := by simp [headsZ, hn]
      rw [e]
      exact micro_waits k k h0 hw0
    · refine mv (old ?_)
      simp only [OpE.run, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · exact .keep rfl
      · have h9 := after_mv (c := true) false .out z.w.t z.w.t.stop ({ ({ z.w with evs := [], halt := none } : W) with dead := true } : W)
        exact .same (.back h9 (.keep rfl)) rfl

theorem ops_waits : ∀ (os : List OpZ) {G : Nat → Prop} {z : StZ}, Prom z.w → Waits G z.w → (opsZ os z).1.w.halt = none →
    Waits (fun i => G i ∨ Lost (headsZ os z) i) (opsZ os z).1.w
  | [], _, _, _, hw, _ => hw.more fun _ => .inl
  | o :: os, G, z, h, hw, hn => by
    have h0 : z.w.halt = none := by
      cases he : z.w.halt with
      | none => rfl
      | some x => rw [halt_stays (o :: os) z (by simp [he])] at hn; rw [he] at hn; cases hn
    have h1 := op_waits o h hw h0
    refine (ops_waits os (z := (opZ o z).1) (op_prom o h h0).2 h1 hn).more fun i hi => ?_
    rcases hi with (g | ⟨v, hv, g⟩) | ⟨v, hv, g⟩
    · exact .inl g
    · refine .inr ⟨v, ?_, g⟩
      simp only [headsZ, List.append_nil] at hv ⊢
      exact List.mem_append_left _ hv
    · refine .inr ⟨v, ?_, g⟩
      simp only [headsZ]
      exact List.mem_append_right _ hv

/-- **An `{#await}` that waits keeps its callback** (conformance.runtime.client, sec-createawaitblock steps 8.c.iv and v): after any operations of any component, if no exception has left it, a run
    that is not over is one of a promise `n`, and its callback waits for `n`, or is queued, or was called by a microtask when the block was destroyed. -/
theorem waits_z (hy thr : Bool) (p : AppZ) (ops : List OpZ) (hn : (runZ hy thr p ops).1.w.halt = none) :
    let w := (runZ hy thr p ops).1.w
    ∀ L r, w.runs.lookup L = some r → r.done = false →
      ∃ n, r.v = .prom n ∧ ((n, L, r.id) ∈ w.regs ∨ Mt.cb n L r.id ∈ w.queue ∨ Lost (headsZ ops (startZ (p.mount hy thr)).1) r.id) := by
  have hw : Waits (fun _ => False) (startZ (p.mount hy thr)).1.w := by
    refine (Moves.same (d := (startZ (p.mount hy thr)).1.w) (begin_mv hy p.toE.hyVar
      ((Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).S.sync (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).n) (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).n
      (Pkg00Front22.inst (p.prog hy thr).lower.tm [] [] .empty).evs) rfl).waits ?_
    intro x hx; cases hx
  intro w L r hr hd
  obtain ⟨n, h1, h2⟩ := ops_waits ops (mount_prom hy thr p).2 hw hn (L, r) (lookup_mem hr) hd
  refine ⟨n, h1, h2.imp id (Or.imp (fun g => (List.mem_filter.mp g).1) fun g => g.elim False.elim id)⟩

/-- **The outcome reaches the block**: if an operation has settled the promise, the callback of a run that is not over does not wait any more; it is queued, unless a microtask called it when the
    block was destroyed. -/
theorem waits_settled (hy thr : Bool) (p : AppZ) (ops : List OpZ) (hn : (runZ hy thr p ops).1.w.halt = none) :
    let w := (runZ hy thr p ops).1.w
    ∀ L r n x, w.runs.lookup L = some r → r.done = false → r.v = .prom n → ops.findSome? (settles n) = some x →
      Mt.cb n L r.id ∈ w.queue ∨ Lost (headsZ ops (startZ (p.mount hy thr)).1) r.id := by
  intro w L r n x hr hd hv hx
  obtain ⟨m, h1, h2⟩ := waits_z hy thr p ops hn L r hr hd
  rw [hv] at h1; cases h1
  rcases h2 with g | g
  · have := (promises_z hy thr p ops hn).2.1 n L r.id g
    rw [hx] at this; cases this
  · exact g

end SvelteSSR.Pkg00Front29
