/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": the theorems about crossings that share a container
  (renderer.cross.shared-container, renderer.cross.shared-container-nested).
-/
import SvelteElements.Pkg22CustomRenderers08Zone

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

variable {E : Type} {z : Cfg} {w w' : World} {p : Nat}

/-! ## What synchronization keeps of the content -/

theorem Same.plain (h : Same w w') {n : Nat} (hp : Plain w n) : Plain w' n := fun b c hc => hp b c ((h.reg b).mem_iff.mp hc)

theorem Same.own (h : Same w w') : ∀ (i : Inst E) (p : Nat), Own w p i → Own w' p i := by
  have top : ∀ p n, Top w p n → Top w' p n := fun p n t => ⟨by rw [h.par]; exact t.1, h.plain t.2⟩
  intro i
  induction i with
  | nil => exact fun _ _ => trivial
  | seq a b iha ihb => exact fun p o => ⟨iha p o.1, ihb p o.2⟩
  | text n e => exact fun p o => top p n o
  | elem n m name k ih => exact fun p o => ⟨top _ _ o.1, top _ _ o.2.1, ih _ o.2.2⟩
  | here k ih => exact fun p o => ih p o
  | cross c k ih => exact fun p o => ⟨top _ _ o.1, (h.reg _).mem_iff.mpr o.2.1, ih _ o.2.2⟩
  | cond m b c x y k ih => exact fun p o => ⟨top _ _ o.1, ih p o.2⟩
  | each m items t k ih => exact fun p o => ⟨top _ _ o.1, ih p o.2⟩
  | item key a b iha ihb => exact fun p o => ⟨iha p o.1, ihb p o.2⟩

/-! ## Runs -/

/-- A program starts in a world with `next` nodes and no crossing; `a` is the child of `p` before which the component is
    mounted; and the containers `z.K`, of which it is known how they are nested, are not inside each other and not around `p`. -/
structure Start (z : Cfg) (w : World) (p a : Nat) : Prop where
  tree : Tree w.st w.next
  base : z.base = w.next
  reg : ∀ b, w.reg b = []
  anchor : parOf w.st a = some p
  nest : ∀ b b', z.K b → z.K b' → Below w.st b' b → b' = b
  out : ∀ b, z.K b → ¬ Below w.st b p

theorem Start.inv {a : Nat} (h : Start z w p a) : Inv z w where
  tree := h.tree
  laid b := by unfold Laid; rw [h.reg]; simp [ms]
  box b c hc := by rw [h.reg] at hc; cases hc
  leaf b c hc := by rw [h.reg] at hc; cases hc
  lt b c hc := by rw [h.reg] at hc; cases hc
  uniq b b' c c' hc := by rw [h.reg] at hc; cases hc
  boxes b hb := absurd (h.reg b) hb
  base := Nat.le_of_eq h.base
  one b _ := by rw [h.reg]; simp
  low b c hc := by rw [h.reg] at hc; cases hc
  nest b _ h1 b' _ h2 h3 := h.nest b b' h1 h2 h3
  known b c hc := by rw [h.reg] at hc; cases hc

/-- The invariant of a mounted component. -/
structure Good (z : Cfg) (p : Nat) (m : Mounted E) : Prop where
  inv : Inv z m.w
  own : Own m.w p m.i
  nodup : (nodes m.i).Nodup
  ge : ∀ x ∈ nodes m.i, z.base ≤ x
  lt : p < m.w.next
  out : Around z m.w none p
  done : m.queued = false → m.w.Sorted
  seen : ∀ v ∈ m.seen, v.Sorted

theorem mount_good {P : Answers} (hP : Fits z P) {a : Nat} (h : Start z w p a) (t : Tm E) (r : Rd) (σ : E) : Good z p (mount P t r σ a w) := by
  have hp : p < w.next := by have := h.tree.lt _ _ h.anchor; have := h.tree.lt_next h.anchor; omega
  have hA : Around z w none p := fun b _ hb hb' => absurd hb' (h.out b hb)
  have g := mk_ok hP t r none σ a w p h.inv h.anchor hA
  exact ⟨g.inv, g.own, g.nodup, fun x hx => by rw [h.base]; exact (g.mem x hx).resolve_left (by simp), Nat.lt_of_lt_of_le hp g.ext.le,
    hA.keep h.inv hp g.ext, fun e => (by cases e), fun v hv => (by cases hv)⟩

/-- The content of a component before the synchronization of a step. -/
def Mounted.before (P : Answers) (r : Rd) (m : Mounted E) : Step E → World × Inst E
  | .flush σ => upd P m.i r none σ m.w
  | .microtask => (m.w, m.i)

theorem before_good {P : Answers} (hP : Fits z P) (r : Rd) {m : Mounted E} (h : Good z p m) (s : Step E) :
    Inv z (m.before P r s).1 ∧ Own (m.before P r s).1 p (m.before P r s).2 ∧ (nodes (m.before P r s).2).Nodup ∧ (∀ x ∈ nodes (m.before P r s).2, z.base ≤ x) ∧
      p < (m.before P r s).1.next ∧ Around z (m.before P r s).1 none p := by
  cases s with
  | microtask => exact ⟨h.inv, h.own, h.nodup, h.ge, h.lt, h.out⟩
  | flush σ =>
    have g := (upd_both hP m.i).1 r none σ m.w p h.inv h.own h.nodup h.ge h.lt h.out
    exact ⟨g.inv, g.own, g.nodup, fun x hx => (g.mem x hx).elim (h.ge x) fun e => by have := h.inv.base; omega, Nat.lt_of_lt_of_le h.lt g.ext.le, h.out.keep h.inv h.lt g.ext⟩

theorem step_good {P : Answers} (hP : Fits z P) {r : Rd} {f : Nat} {m m' : Mounted E} (h : Good z p m) {s : Step E} (e : m.step P r f s = some m') :
    Good z p m' := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := before_good hP r h s
  have key : ∀ v q, settle f (m.before P r s).1 = some v → Good z p ⟨v, (m.before P r s).2, q, m.seen ++ [v]⟩ := fun v q hv => by
    obtain ⟨c1, c2, c3⟩ := settle_ok f _ _ b1 hv
    refine ⟨c1, c2.own _ _ b2, b3, b4, by dsimp only; rw [c2.next]; exact b5, fun b h1 h2 h3 => b6 b h1 h2 (h3.par c2.par), fun _ => c3, fun u hu => ?_⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact h.seen u hu
    · rw [List.mem_singleton.mp hu]; exact c3
  cases s with
  | flush σ =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    exact key v m.queued hv
  | microtask =>
    unfold Mounted.step at e
    dsimp only at e
    split at e
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
      exact key v false hv
    · rename_i hq
      cases e
      have hs := h.done (by simpa using hq)
      exact ⟨h.inv, h.own, h.nodup, h.ge, h.lt, h.out, h.done, fun u hu => (List.mem_append.mp hu).elim (h.seen u) fun hu => by rw [List.mem_singleton.mp hu]; exact hs⟩

theorem steps_good {P : Answers} (hP : Fits z P) {r : Rd} {f : Nat} : ∀ (l : List (Step E)) {m m' : Mounted E}, Good z p m → Mounted.steps P r f l m = some m' → Good z p m'
  | [], _, _, h, e => by cases e; exact h
  | s :: l, m, m', h, e => by
    obtain ⟨m1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    exact steps_good hP l (step_good hP h e1) e2

/-- The renderers name only containers that exist before the program runs: nodes below `n`. -/
def Exist (P : Answers) (n : Nat) : Prop := ∀ i g o b, (P i g o).box = some b → b < n

/-- **renderer.cross.shared-container, renderer.cross.shared-container-nested**: for every template with crossings between all
    renderers, every answer of the renderers, whichever crossings share a container and however the containers are nested, every
    sequence of updates and microtasks: whenever the synchronization has ended, which is after each microtask and in each flush
    before its user effects run, the contents of the crossings in every container are in the order of their host nodes in the host
    tree. -/
theorem shared_container {P : Answers} {a : Nat} (hT : Tree w.st w.next) (hR : ∀ b, w.reg b = []) (ha : parOf w.st a = some p) (hP : Exist P w.next)
    (t : Tm E) (r : Rd) (σ : E) (f : Nat) (l : List (Step E)) (m : Mounted E) (e : Mounted.steps P r f l (mount P t r σ a w) = some m) :
    (∀ v ∈ m.seen, v.Sorted) ∧ (m.queued = false → m.w.Sorted) := by
  have hF : Fits ⟨w.next, fun _ => False, fun _ => 0, False⟩ P := fun i g o b h => ⟨hP i g o b h, fun h => h.elim id fun ⟨_, h⟩ => h, fun _ _ h => False.elim h⟩
  have g := steps_good hF l (mount_good hF (p := p) (a := a) ⟨hT, rfl, hR, ha, fun _ _ h => False.elim h, fun _ h => False.elim h⟩ t r σ) e
  exact ⟨g.seen, g.done⟩

/-- How many worlds user effects and code after microtasks see: one for each step. -/
theorem seen_length {P : Answers} {r : Rd} {f : Nat} : ∀ (l : List (Step E)) {m m' : Mounted E}, Mounted.steps P r f l m = some m' → m'.seen.length = m.seen.length + l.length
  | [], _, _, e => by cases e; rfl
  | s :: l, m, m', e => by
    obtain ⟨m1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    rw [seen_length l e2]
    have : m1.seen.length = m.seen.length + 1 := by
      cases s with
      | flush σ => obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e1; simp
      | microtask =>
        unfold Mounted.step at e1; dsimp only at e1; split at e1
        · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e1; simp
        · cases e1; simp
    simp [this]; omega

/-! ## The contents of the crossings -/

theorem mount_zo {P : Answers} (hP : Fits z P) {a : Nat} (h : Start z w p a) (t : Tm E) (r : Rd) (σ : E) : Zo (mount P t r σ a w).w none (mount P t r σ a w).i :=
  (mk_z hP t r none σ a w p none h.inv h.anchor (fun b _ hb hb' => absurd hb' (h.out b hb)) .none fun c hc => by rw [h.reg] at hc; cases hc).2

theorem step_zo {P : Answers} (hP : Fits z P) {r : Rd} {f : Nat} {m m' : Mounted E} (h : Good z p m) (hz : Zo m.w none m.i) {s : Step E} (e : m.step P r f s = some m') :
    Zo m'.w none m'.i := by
  obtain ⟨b1, b2, _⟩ := before_good hP r h s
  have bz : Zo (m.before P r s).1 none (m.before P r s).2 := by
    cases s with
    | microtask => exact hz
    | flush σ => exact ((upd_z hP m.i).1 r none σ m.w p none h.inv h.own h.nodup h.ge h.lt h.out .none hz).2
  have key : ∀ v, settle f (m.before P r s).1 = some v → Zo v none (m.before P r s).2 := fun v hv => by
    obtain ⟨c1, c2, _⟩ := settle_ok f _ _ b1 hv
    exact bz.keep (c2.zx b1 c1) _ none .none fun x hx => ⟨b2.lt b1 _ p x hx, by simp⟩
  cases s with
  | flush σ => obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; exact key v hv
  | microtask =>
    unfold Mounted.step at e
    dsimp only at e
    split at e
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; exact key v hv
    · cases e; exact hz

/-- After a step, the last world that was seen is the current one, and the containers are in order. -/
theorem step_now {P : Answers} (hP : Fits z P) {r : Rd} {f : Nat} {m m' : Mounted E} (h : Good z p m) {s : Step E} (e : m.step P r f s = some m') :
    m'.w.Sorted ∧ m'.seen.getLast? = some m'.w := by
  have h' := step_good hP h e
  have h2 : m'.seen.getLast? = some m'.w := by
    cases s with
    | flush σ => obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; simp
    | microtask =>
      unfold Mounted.step at e
      dsimp only at e
      split at e
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; simp
      · cases e; simp
  exact ⟨h'.seen _ (List.mem_of_getLast? h2), h2⟩

theorem steps_zo {P : Answers} (hP : Fits z P) {r : Rd} {f : Nat} : ∀ (l : List (Step E)) {m m' : Mounted E}, Good z p m → Zo m.w none m.i →
    Mounted.steps P r f l m = some m' → Zo m'.w none m'.i ∧ (l ≠ [] → m'.w.Sorted ∧ m'.seen.getLast? = some m'.w)
  | [], _, _, _, hz, e => by cases e; exact ⟨hz, fun h => absurd rfl h⟩
  | s :: l, m, m', h, hz, e => by
    obtain ⟨m1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    have g := step_good hP h e1
    have ih := steps_zo hP l g (step_zo hP h hz e1) e2
    refine ⟨ih.1, fun _ => ?_⟩
    cases l with
    | nil => cases e2; exact step_now hP h e1
    | cons s' l => exact ih.2 (by simp)

/-- **The contents of the crossings of the rendered content are in the order of their host nodes** (renderer.cross.shared-container,
    renderer.cross.shared-container-nested). `m` is a component after any steps, at least one; its world is the one that code after the last microtask or the user
    effects of the last update see. For each crossing `(c, X)` that the rendered instance has at this time, `X` being the nodes of its content:

    * it is registered with its container, and all of `X` is in the container between the markers of `c`;
    * for another one, `(d, Y)`, in the same container, whose crossings have the same host renderer: when the host node of `c` is before that of `d` in the
      host tree, every node of `X` is before every node of `Y` in the container. -/
theorem shared_container_order {P : Answers} {a : Nat} (hT : Tree w.st w.next) (hR : ∀ b, w.reg b = []) (ha : parOf w.st a = some p) (hP : Exist P w.next)
    (t : Tm E) (r : Rd) (σ : E) (f : Nat) (l : List (Step E)) (hl : l ≠ []) (m : Mounted E) (e : Mounted.steps P r f l (mount P t r σ a w) = some m) :
    m.seen.getLast? = some m.w ∧ ∀ c X, (c, X) ∈ crossings m.i → (c ∈ m.w.reg c.box ∧ ∀ x ∈ X, x ∈ content (kidsOf m.w.st c.box) c) ∧
      ∀ d Y, (d, Y) ∈ crossings m.i → d.box = c.box → (∀ u ∈ m.w.reg c.box, u.host = c.host) → Precedes m.w.st c.node d.node →
        ∀ x ∈ X, ∀ y ∈ Y, [x, y].Sublist (kidsOf m.w.st c.box) := by
  have hF : Fits ⟨w.next, fun _ => False, fun _ => 0, False⟩ P := fun i g o b h => ⟨hP i g o b h, fun h => h.elim id fun ⟨_, h⟩ => h, fun _ _ h => False.elim h⟩
  have hs : Start ⟨w.next, fun _ => False, fun _ => 0, False⟩ w p a := ⟨hT, rfl, hR, ha, fun _ _ h => False.elim h, fun _ h => False.elim h⟩
  have g := steps_good hF l (mount_good hF hs t r σ) e
  obtain ⟨z1, z2⟩ := steps_zo hF l (mount_good hF hs t r σ) (mount_zo hF hs t r σ) e
  obtain ⟨z2, z3⟩ := z2 hl
  have held := crossings_held g.inv m.i p none g.own z1
  refine ⟨z3, fun c X hc => ⟨held _ hc, fun d Y hd hb hu hp x hx y hy => ?_⟩⟩
  obtain ⟨c1, c2⟩ := held _ hc
  obtain ⟨d1, d2⟩ := held _ hd
  dsimp only at c1 c2 d1 d2
  rw [hb] at d1 d2
  have hun : uniform (m.w.reg c.box) = true := by
    cases e : m.w.reg c.box with
    | nil => rfl
    | cons u us =>
      rw [e] at hu
      simp only [uniform, List.all_eq_true, decide_eq_true_eq]
      exact fun v hv => (hu v (by simp [hv])).trans (hu u (by simp)).symm
  obtain ⟨A, B, C, hk⟩ := z2 c.box hun c c1 d d1 hp
  have h1 := List.singleton_sublist.mpr (c2 x hx)
  have h2 := List.singleton_sublist.mpr (d2 y hy)
  generalize kidsOf m.w.st c.box = K at hk h1 h2 ⊢
  unfold block at hk
  generalize content K c = M at hk h1
  generalize content K d = N at hk h2
  subst hk
  have h3 : ([x] ++ [y]).Sublist (M ++ N) := h1.append h2
  refine h3.trans ?_
  have e1 : A ++ (c.start :: (M ++ [c.stop]) ++ (B ++ (d.start :: (N ++ [d.stop]) ++ C))) = (A ++ [c.start]) ++ (M ++ ((c.stop :: (B ++ [d.start])) ++ (N ++ (d.stop :: C)))) := by simp
  rw [e1]
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  exact (List.Sublist.refl M).append ((List.sublist_append_left N _).trans (List.sublist_append_right _ _))

/-! ## The repetition ends -/

/-- The containers are not nested in a cycle: they can be numbered such that a renderer that answers with the shared container `b` in
    content of the shared container `b'` finds the number of `b'` lower. -/
def Ordered (P : Answers) : Prop := ∃ ρ : Nat → Nat, ∀ i g b b', (P i g (some b')).box = some b → (∃ j h o, (P j h o).box = some b') → ρ b' < ρ b

/-- The containers that a renderer names. -/
def Names (P : Answers) (b : Nat) : Prop := ∃ i g o, (P i g o).box = some b

theorem le_sum : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.sum
  | x :: l, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum h; simp; omega

theorem Inv.acyclic (h : Inv z w) (hz : z.all) : Acyclic w := by
  refine ⟨fun b => if b < z.base then z.ρ b else (w.boxes.map z.ρ).sum + 1, fun b b' _ _ hl c hc hm => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d ∈ w.reg b' := by
    cases e : w.reg b' with
    | nil => rw [e] at hl; simp at hl
    | cons d l => exact ⟨d, by simp⟩
  have h1 : b' < z.base := by
    rcases Nat.lt_or_ge b' z.base with h1 | h1
    · exact h1
    · have := h.one b' h1; omega
  have h2 : z.K b' := ((h.known b' d hd).resolve_right fun e => by omega).2 (.inl hz)
  have h3 := path_below h.tree _ _ (List.dropLast_subset _ hm)
  dsimp only
  rw [ite_eq_left h1]
  split
  · rename_i h4
    exact h.low b c hc h4 (((h.known b c hc).resolve_right fun e => by omega).2 (.inl hz)) b' h1 h2 h3
  · have := le_sum (List.mem_map.mpr ⟨b', h.boxes b' (fun e => by rw [e] at hd; cases hd), rfl⟩ : z.ρ b' ∈ w.boxes.map z.ρ)
    omega

theorem settle_more : ∀ (f k : Nat) (w w' : World), settle f w = some w' → settle (f + k) w = some w'
  | 0, _, _, _, h => by cases h
  | f + 1, k, w, w', h => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    unfold settle at h ⊢
    dsimp only at h ⊢
    split
    · rename_i e; rw [ite_eq_left e] at h; exact settle_more f k _ _ h
    · rename_i e; rw [ite_eq_right e] at h; exact h

theorem step_more {P : Answers} {r : Rd} {f g : Nat} (hg : f ≤ g) {m m' : Mounted E} {s : Step E} (e : m.step P r f s = some m') : m.step P r g s = some m' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  cases s with
  | flush σ => obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; exact Option.map_eq_some_iff.mpr ⟨v, settle_more f k _ _ hv, rfl⟩
  | microtask =>
    unfold Mounted.step at e ⊢; dsimp only at e ⊢
    split
    · rename_i h; rw [ite_eq_left h] at e
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; exact Option.map_eq_some_iff.mpr ⟨v, settle_more f k _ _ hv, rfl⟩
    · rename_i h; rw [ite_eq_right h] at e; exact e

theorem step_ends {P : Answers} (hP : Fits z P) (hz : z.all) (r : Rd) {m : Mounted E} (h : Good z p m) (s : Step E) : ∃ f m', m.step P r f s = some m' := by
  obtain ⟨b1, _⟩ := before_good hP r h s
  obtain ⟨v, hv⟩ := settle_ends b1 (b1.acyclic hz) (Nat.lt_succ_self _)
  refine ⟨(m.before P r s).1.boxes.length + 1, ?_⟩
  cases s with
  | flush σ => exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩⟩
  | microtask =>
    unfold Mounted.step; dsimp only; split
    · exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩⟩
    · exact ⟨_, rfl⟩

theorem steps_end {P : Answers} (hP : Fits z P) (hz : z.all) (r : Rd) : ∀ (l : List (Step E)) (m : Mounted E), Good z p m →
    ∃ f m', ∀ g, f ≤ g → Mounted.steps P r g l m = some m'
  | [], m, _ => ⟨0, m, fun _ _ => rfl⟩
  | s :: l, m, h => by
    obtain ⟨f1, m1, e1⟩ := step_ends hP hz r h s
    obtain ⟨f2, m2, e2⟩ := steps_end hP hz r l m1 (step_good hP h e1)
    exact ⟨max f1 f2, m2, fun g hg => Option.bind_eq_some_iff.mpr ⟨m1, step_more (by omega) e1, e2 g (by omega)⟩⟩

/-- **The repetition of renderer.cross.shared-container-nested ends** when the shared containers are not nested in a cycle: then every
    run of updates and microtasks completes, and more rounds change nothing. -/
theorem shared_container_ends {P : Answers} {a : Nat} (hT : Tree w.st w.next) (hR : ∀ b, w.reg b = []) (ha : parOf w.st a = some p) (hP : Exist P w.next)
    (ho : Ordered P) (hn : ∀ b b', Names P b → Names P b' → Below w.st b' b → b' = b) (hp : ∀ b, Names P b → ¬ Below w.st b p)
    (t : Tm E) (r : Rd) (σ : E) (l : List (Step E)) : ∃ f m, ∀ g, f ≤ g → Mounted.steps P r g l (mount P t r σ a w) = some m := by
  obtain ⟨ρ, hρ⟩ := ho
  have hF : Fits ⟨w.next, Names P, ρ, True⟩ P := fun i g o b h => ⟨hP i g o b h, fun _ => ⟨i, g, o, h⟩, fun b' e hb => by subst e; exact hρ i g b b' h hb⟩
  exact steps_end hF trivial r l _ (mount_good hF ⟨hT, rfl, hR, ha, hn, hp⟩ t r σ)

/-- **The repetition ends whenever the shared containers are not nested in a cycle at the time of the synchronization** (renderer.cross.shared-container-nested).
    `m` is a component after any steps. When no shared container of the updated content is nested in itself (`Acyclic`: the containers around the host nodes of
    the crossings of a shared container have smaller numbers), the next step completes. Nothing is assumed about the answers that the renderers gave before,
    or can give elsewhere; compare `shared_container_ends`. -/
theorem shared_container_step_ends {P : Answers} {a : Nat} (hT : Tree w.st w.next) (hR : ∀ b, w.reg b = []) (ha : parOf w.st a = some p) (hP : Exist P w.next)
    (t : Tm E) (r : Rd) (σ : E) (f : Nat) (l : List (Step E)) (m : Mounted E) (e : Mounted.steps P r f l (mount P t r σ a w) = some m)
    (s : Step E) (hc : Acyclic (m.before P r s).1) : ∃ g m', ∀ k, g ≤ k → m.step P r k s = some m' := by
  have hF : Fits ⟨w.next, fun _ => False, fun _ => 0, False⟩ P := fun i g o b h => ⟨hP i g o b h, fun h => h.elim id fun ⟨_, h⟩ => h, fun _ _ h => False.elim h⟩
  have g := steps_good hF l (mount_good hF (p := p) (a := a) ⟨hT, rfl, hR, ha, fun _ _ h => False.elim h, fun _ h => False.elim h⟩ t r σ) e
  obtain ⟨b1, _⟩ := before_good hF r g s
  obtain ⟨v, hv⟩ := settle_ends b1 hc (Nat.lt_succ_self _)
  have : ∃ m', m.step P r ((m.before P r s).1.boxes.length + 1) s = some m' := by
    cases s with
    | flush σ => exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩⟩
    | microtask =>
      unfold Mounted.step; dsimp only; split
      · exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩⟩
      · exact ⟨_, rfl⟩
  obtain ⟨m', hm⟩ := this
  exact ⟨_, m', fun k hk => step_more hk hm⟩

/-! ## The order is not vacuous -/

/-- The host nodes of two crossings of a container in the same host tree are always ordered, one way or the other. -/
theorem precedes_total (h : Inv z w) {b : Nat} {c d : Cr} (hc : c ∈ w.reg b) (hd : d ∈ w.reg b) (hne : c ≠ d) (hr : w.root c = w.root d) :
    Precedes w.st c.node d.node ∨ Precedes w.st d.node c.node := by
  have key : ∀ c d : Cr, w.root c = w.root d → w.lt c d = true → Precedes w.st c.node d.node := by
    intro c d hr hl
    have hh := root_head w c d hr
    have p1 := path_down h.tree c.node; have p2 := path_down h.tree d.node
    have l1 := path_last (s := w.st) w.next c.node; have l2 := path_last (s := w.st) w.next d.node
    unfold World.lt World.path at hl; unfold World.path at hh
    cases e1 : path w.st w.next c.node with
    | nil => exact absurd e1 (path_ne _ _)
    | cons x xs => cases e2 : path w.st w.next d.node with
      | nil => exact absurd e2 (path_ne _ _)
      | cons y ys =>
        rw [e1] at p1 l1 hl hh; rw [e2] at p2 l2 hl hh
        obtain rfl : x = y := hh 0 0
        cases xs with
        | nil => simp [ltPath] at hl
        | cons x1 xs => cases ys with
          | nil => simp [ltPath] at hl
          | cons y1 ys =>
            unfold ltPath at hl; rw [ite_eq_left rfl] at hl
            exact precedes_of_lt h.tree _ _ _ _ _ ⟨x, rfl⟩ p1.2 p2.2 (by simpa using l1) (by simpa using l2) hl
  exact ((lt_orders h b (w.root d)).total c (List.mem_filter.mpr ⟨hc, by simp [hr]⟩) d (List.mem_filter.mpr ⟨hd, by simp⟩) hne).imp (key c d hr) (key d c hr.symm)

end SvelteElements.Pkg22CustomRenderers08
