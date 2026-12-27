/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: positions in the instances of a run, and what a
  flush leaves alone.

  * `At O P σ b path sc ns xs sc' ns' ys`: the instances `xs` of the fragment `ns` in the scope `sc` have,
    below them at `path`, the instances `ys` of the fragment `ns'` in the scope `sc'`; with `b`, the path
    stays in the template of one component;
  * `at_disjoint`: the state cells of the component instances below a position are not visible there;
  * `untouched`: a flush after assignments to such state cells keeps the position, so the fragments around it;
  * `sibling_kept`, `part_kept`: it changes nothing in the instances that do not own these state cells.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Shows

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells)

/-- Whether the fragments below a node belong to the template of the same component: not those below a
    component element, and not the content that a slot element renders, which belongs to the parent. -/
def Hd.inner {V : Type} : Hd V → Bool
  | .comp | .slot true => false
  | _ => true

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- The fragment `ns'` with the scope `sc'` and the instances `ys` is below the fragment `ns` with the scope
    `sc` and the instances `xs`, at a path of pairs: the position of a node, and the position of a fragment
    below it (the item of an each block). With `b`, all of it is in the template of one component. -/
inductive At (σ : List V) (b : Bool) : List (Nat × Nat) → Sc V → List (Nd V) → List (In V) →
    Sc V → List (Nd V) → List (In V) → Prop
  | here {sc : Sc V} {ns : List (Nd V)} {xs : List (In V)} : At σ b [] sc ns xs sc ns xs
  | step {path : List (Nat × Nat)} {i j : Nat} {sc sc1 sc' : Sc V} {ns ns1 ns' : List (Nd V)}
      {xs ks ys ps : List (In V)} {nd : Nd V} {id : Nat} {hd : Hd V} {own : List Nat}
      {parts : List (Sc V × List (Nd V))} :
      ns[i]? = some nd → xs[i]? = some (.node id hd own ps) → resolve O P σ own sc nd = .ok (hd, parts) →
      parts[j]? = some (sc1, ns1) → ps[j]? = some (.fr ks) → (b = true → hd.inner = true) →
      At σ b path sc1 ns1 ks sc' ns' ys → At σ b ((i, j) :: path) sc ns xs sc' ns' ys

variable {O P}

/-! ## Positions of lists -/

theorem owned_get : ∀ {xs : List (In V)} {i : Nat} {x : In V}, xs[i]? = some x →
    (owned x).Sublist (ownedL xs)
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by simp at h; subst h; exact List.sublist_append_left _ _
  | y :: ys, i + 1, x, h => by
    simp at h; exact (owned_get h).trans (List.sublist_append_right _ _)

theorem ids_get : ∀ {xs : List (In V)} {i : Nat} {x : In V}, xs[i]? = some x → (ids x).Sublist (idsL xs)
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by simp at h; subst h; exact List.sublist_append_left _ _
  | y :: ys, i + 1, x, h => by
    simp at h; exact (ids_get h).trans (List.sublist_append_right _ _)

/-- Two instances of a list have different state cells and different identities. -/
theorem siblings_disjoint (f : In V → List Nat) (fL : List (In V) → List Nat)
    (hc : ∀ x xs, fL (x :: xs) = f x ++ fL xs)
    (hm : ∀ {xs : List (In V)} {i : Nat} {x : In V}, xs[i]? = some x → (f x).Sublist (fL xs)) :
    ∀ {xs : List (In V)} {i j : Nat} {x y : In V}, (fL xs).Nodup → i ≠ j → xs[i]? = some x →
      xs[j]? = some y → ∀ c ∈ f x, c ∉ f y
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | z :: zs, 0, 0, _, _, _, hij, _, _ => absurd rfl hij
  | z :: zs, 0, j + 1, x, y, hn, _, h1, h2 => by
    simp at h1 h2; subst h1
    rw [hc, List.nodup_append] at hn
    exact fun c h h' => hn.2.2 c h c ((hm h2).subset h') rfl
  | z :: zs, i + 1, 0, x, y, hn, _, h1, h2 => by
    simp at h1 h2; subst h2
    rw [hc, List.nodup_append] at hn
    exact fun c h h' => hn.2.2 c h' c ((hm h1).subset h) rfl
  | z :: zs, i + 1, j + 1, x, y, hn, hij, h1, h2 => by
    simp at h1 h2
    rw [hc, List.nodup_append] at hn
    exact siblings_disjoint f fL hc hm hn.2.1 (fun e => hij (congrArg _ e)) h1 h2

theorem owned_disjoint {xs : List (In V)} {i j : Nat} {x y : In V} (hn : (ownedL xs).Nodup) (hij : i ≠ j)
    (h1 : xs[i]? = some x) (h2 : xs[j]? = some y) : ∀ c ∈ owned x, c ∉ owned y :=
  siblings_disjoint owned ownedL (fun _ _ => rfl) owned_get hn hij h1 h2

theorem ids_disjoint {xs : List (In V)} {i j : Nat} {x y : In V} (hn : (idsL xs).Nodup) (hij : i ≠ j)
    (h1 : xs[i]? = some x) (h2 : xs[j]? = some y) : ∀ c ∈ ids x, c ∉ ids y :=
  siblings_disjoint ids idsL (fun _ _ => rfl) ids_get hn hij h1 h2

theorem shL_get {σ : List V} {sc : Sc V} : ∀ {ns : List (Nd V)} {xs : List (In V)} {i : Nat} {nd : Nd V},
    shL O P σ sc ns xs → ns[i]? = some nd → ∃ x, xs[i]? = some x ∧ shN O P σ sc nd x
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp only [shL] at h
  | n :: ns, x :: xs, 0, nd, h, hi => by simp only [shL] at h; simp at hi; subst hi; exact ⟨x, rfl, h.1⟩
  | n :: ns, x :: xs, i + 1, nd, h, hi => by
    simp only [shL] at h; simp at hi
    obtain ⟨y, h1, h2⟩ := shL_get h.2 hi
    exact ⟨y, by simpa using h1, h2⟩

theorem shL_length {σ : List V} {sc : Sc V} : ∀ {ns : List (Nd V)} {xs : List (In V)},
    shL O P σ sc ns xs → ns.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [shL] at h
  | _ :: _, [], h => by simp only [shL] at h
  | _ :: ns, _ :: xs, h => by simp only [shL] at h; simp [shL_length h.2]

theorem shL_get' {σ : List V} {sc : Sc V} {ns : List (Nd V)} {xs : List (In V)} {i : Nat} {x : In V}
    (h : shL O P σ sc ns xs) (hi : xs[i]? = some x) : ∃ nd, ns[i]? = some nd ∧ shN O P σ sc nd x := by
  have hl : i < ns.length := by rw [shL_length h]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨y, h1, h2⟩ := shL_get h (List.getElem?_eq_getElem hl)
  rw [hi] at h1; cases h1; exact ⟨_, List.getElem?_eq_getElem hl, h2⟩

theorem shPs_get {σ : List V} : ∀ {parts : List (Sc V × List (Nd V))} {ps : List (In V)} {j : Nat}
    {sc : Sc V} {ns : List (Nd V)}, shPs O P σ parts ps → parts[j]? = some (sc, ns) →
    ∃ ks, ps[j]? = some (.fr ks) ∧ shL O P σ sc ns ks
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp only [shPs] at h
  | _ :: _, .node _ _ _ _ :: _, _, _, _, h, _ => by simp only [shPs] at h
  | (s, n) :: parts, .fr ks :: ps, 0, sc, ns, h, hj => by
    simp only [shPs] at h; simp at hj; obtain ⟨rfl, rfl⟩ := hj; exact ⟨ks, rfl, h.1⟩
  | (s, n) :: parts, .fr ks :: ps, j + 1, sc, ns, h, hj => by
    simp only [shPs] at h; simp at hj
    obtain ⟨ks, h1, h2⟩ := shPs_get h.2 hj
    exact ⟨ks, by simpa using h1, h2⟩

/-! ## Positions in instances that show the present values -/

theorem at_shows {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys) (hs : shL O P σ sc ns xs) :
    shL O P σ sc' ns' ys := by
  induction h with
  | here => exact hs
  | step h1 h2 h3 h4 h5 _ _ ih =>
    obtain ⟨x, e1, e2⟩ := shL_get hs h1
    rw [h2] at e1; cases e1
    simp only [shN] at e2
    obtain ⟨parts, e3, e4⟩ := e2
    rw [h3] at e3; cases e3
    obtain ⟨ks, e5, e6⟩ := shPs_get e4 h4
    rw [h5] at e5; cases e5
    exact ih e6

/-- Every path in the template of one component is a path. -/
theorem At.any {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys) :
    At O P σ false path sc ns xs sc' ns' ys := by
  induction h with
  | here => exact .here
  | step h1 h2 h3 h4 h5 _ _ ih => exact .step h1 h2 h3 h4 h5 (fun h => by cases h) ih

theorem At.trans {σ : List V} {b : Bool} {p q : List (Nat × Nat)} {sc sc1 sc2 : Sc V}
    {ns ns1 ns2 : List (Nd V)} {xs ys zs : List (In V)} (h : At O P σ b p sc ns xs sc1 ns1 ys)
    (h' : At O P σ b q sc1 ns1 ys sc2 ns2 zs) : At O P σ b (p ++ q) sc ns xs sc2 ns2 zs := by
  induction h with
  | here => exact h'
  | step h1 h2 h3 h4 h5 h6 _ ih => exact .step h1 h2 h3 h4 h5 h6 (ih h')

/-- The state cells of the component instances below a position are not visible in the scope there, and they
    are different. -/
structure Apart (sc : Sc V) (xs : List (In V)) : Prop where
  hidden : ∀ c ∈ scCells sc, c ∉ ownedL xs
  nodup : (ownedL xs).Nodup

theorem Apart.part {σ : List V} {sc sc1 : Sc V} {xs ps ks : List (In V)} {i j id : Nat} {hd : Hd V}
    {own : List Nat} {nd : Nd V} {parts : List (Sc V × List (Nd V))} {ns1 : List (Nd V)}
    (h : Apart sc xs) (h2 : xs[i]? = some (.node id hd own ps))
    (h3 : resolve O P σ own sc nd = .ok (hd, parts)) (h4 : parts[j]? = some (sc1, ns1))
    (h5 : ps[j]? = some (.fr ks)) : Apart sc1 ks ∧ (ownedL ks).Sublist (ownedL xs) := by
  have s1 := owned_get h2
  have s2 := owned_get h5
  simp only [owned] at s1 s2
  have hn := s1.nodup h.nodup
  rw [List.nodup_append] at hn
  have s3 := s2.trans ((List.sublist_append_right _ _).trans s1)
  refine ⟨⟨fun c hc h' => ?_, s2.nodup hn.2.1⟩, s3⟩
  rcases resolve_cells h3 _ (List.mem_of_getElem? h4) c hc with hc | hc
  · exact h.hidden c hc (s3.subset h')
  · exact hn.2.2 c hc c (s2.subset h') rfl

theorem at_apart {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys) (ha : Apart sc xs) :
    Apart sc' ys ∧ (ownedL ys).Sublist (ownedL xs) := by
  induction h with
  | here => exact ⟨ha, .refl _⟩
  | step _ h2 h3 h4 h5 _ _ ih =>
    obtain ⟨a, s⟩ := ha.part h2 h3 h4 h5
    obtain ⟨a', s'⟩ := ih a
    exact ⟨a', s'.trans s⟩

theorem at_ids {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys) : (idsL ys).Sublist (idsL xs) := by
  induction h with
  | here => exact .refl _
  | step _ h2 _ _ h5 _ _ ih =>
    have s1 := ids_get h2
    have s2 := ids_get h5
    simp only [ids] at s1 s2
    exact ih.trans (s2.trans ((List.sublist_cons_self _ _).trans s1))

/-- In the template of one component, every fragment has the same received content. -/
theorem at_up {σ : List V} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ true path sc ns xs sc' ns' ys) : sc'.up = sc.up := by
  induction h with
  | here => rfl
  | @step _ i j sc _ _ _ _ _ _ _ _ _ nd id hd own parts _ _ h3 h4 _ h6 _ ih =>
    rw [ih]
    have hp := List.mem_of_getElem? h4
    have hi := h6 rfl
    cases nd with
    | text s => simp only [resolve] at h3; cases h3; cases hp
    | comment s => simp only [resolve] at h3; cases h3; cases hp
    | expr e =>
      simp only [resolve] at h3
      obtain ⟨v, -, h⟩ := E.bind_ok h3; cases E.pure_ok h; cases hp
    | el tag attrs lets acts kids =>
      simp only [resolve] at h3
      obtain ⟨v, -, h⟩ := E.bind_ok h3; cases E.pure_ok h
      cases List.mem_singleton.1 hp; rfl
    | ifb t a c =>
      simp only [resolve] at h3
      obtain ⟨v, -, h⟩ := E.bind_ok h3; cases E.pure_ok h
      cases List.mem_singleton.1 hp; rfl
    | each coll ctx body =>
      simp only [resolve] at h3
      obtain ⟨v, -, h⟩ := E.bind_ok h3; cases E.pure_ok h
      obtain ⟨k, -, e⟩ := List.mem_map.1 hp; cases e; rfl
    | comp k attrs lets kids =>
      simp only [resolve] at h3
      split at h3
      · split at h3
        · cases h3; cases hi
        · cases h3
      · cases h3
    | slot attrs lets kids =>
      simp only [resolve] at h3
      split at h3
      · cases h3; cases hi
      · cases h3; cases List.mem_singleton.1 hp; rfl
    | frag attrs lets kids =>
      simp only [resolve] at h3; cases h3; cases List.mem_singleton.1 hp; rfl

theorem at_congr {σ σ' : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V}
    {ns ns' : List (Nd V)} {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys)
    (h1 : Agree σ σ' (scCells sc)) (h2 : Agree σ σ' (ownedL xs)) :
    At O P σ' b path sc ns xs sc' ns' ys := by
  induction h with
  | here => exact .here
  | step e1 e2 e3 e4 e5 e6 _ ih =>
    have s1 := owned_get e2
    have s2 := owned_get e5
    simp only [owned] at s1 s2
    refine .step e1 e2 ((resolve_congr h1 _).symm.trans e3) e4 e5 e6 (ih (fun c hc => ?_) (fun c hc => ?_))
    · exact (resolve_cells e3 _ (List.mem_of_getElem? e4) c hc).elim (h1 c)
        (fun h => h2 c (s1.subset (List.mem_append_left _ h)))
    · exact h2 c (s1.subset (List.mem_append_right _ (s2.subset hc)))

/-! ## A flush at a position -/

/-- State cells were added. -/
def Ext (a b : St V) : Prop := ∃ vs, b.cells = a.cells ++ vs

theorem Ext.refl (a : St V) : Ext a a := ⟨[], by simp⟩
theorem Ext.trans {a b c : St V} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨v, e⟩ := h1; obtain ⟨w, f⟩ := h2; exact ⟨v ++ w, by rw [f, e, List.append_assoc]⟩
theorem Ext.le {a b : St V} (h : Ext a b) : a.cells.length ≤ b.cells.length := by
  obtain ⟨v, e⟩ := h; rw [e, List.length_append]; omega
theorem Ext.agree {a b : St V} {l : List Nat} (h : Ext a b) (hl : ∀ c ∈ l, c < a.cells.length) :
    Agree a.cells b.cells l := by
  obtain ⟨v, e⟩ := h; rw [e]; exact .append hl v

/-- The flush of a fragment flushes each of its instances. -/
theorem uL_get (n : Nat) : ∀ {sc : Sc V} {ns : List (Nd V)} {xs xs' : List (In V)} {st st' : St V} {i : Nat}
    {nd : Nd V} {x : In V}, (∀ c ∈ scCells sc, c < st.cells.length) → (∀ c ∈ ownedL xs, c < st.cells.length) →
    uL O P n sc ns xs st = .ok (xs', st') → ns[i]? = some nd → xs[i]? = some x →
    ∃ m st1 st2 x', uN O P m sc nd x st1 = .ok (x', st2) ∧ xs'[i]? = some x' ∧ Ext st st1 ∧ Ext st2 st' := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp only [uL] at h; cases h
  | succ n ih =>
    intro sc ns xs xs' st st' i nd x hb ho h h1 h2
    cases ns with
    | nil => simp at h1
    | cons nd0 ns =>
      cases xs with
      | nil => simp at h2
      | cons x0 xs =>
        simp only [uL] at h
        obtain ⟨⟨x1, st1⟩, e1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, e2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [ownedL] at ho
        obtain ⟨-, w1⟩ := (flush_spec n).2.1 _ _ _ _ _ _ hb (fun c hc => ho c (List.mem_append_left _ hc)) e1
        have hb' := fun c hc => Nat.lt_of_lt_of_le (hb c hc) w1.own.le
        have ho' := fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) w1.own.le
        obtain ⟨-, w2⟩ := (flush_spec n).1 _ _ _ _ _ _ hb' ho' e2
        cases i with
        | zero => simp at h1 h2; subst h1; subst h2; exact ⟨n, st, st1, x1, e1, rfl, .refl _, w2.cells⟩
        | succ i =>
          simp at h1 h2
          obtain ⟨m, s1, s2, x', a1, a2, a3, a4⟩ := ih hb' ho' e2 h1 h2
          exact ⟨m, s1, s2, x', a1, by simpa using a2, Ext.trans w1.cells a3, a4⟩

/-- The flush of a list of fragments flushes each fragment that was there. -/
theorem uPs_get (n : Nat) : ∀ {parts : List (Sc V × List (Nd V))} {ps ps' : List (In V)} {st st' : St V}
    {j : Nat} {sc : Sc V} {ns : List (Nd V)} {ks : List (In V)},
    (∀ p ∈ parts, ∀ c ∈ scCells p.1, c < st.cells.length) → (∀ c ∈ ownedL ps, c < st.cells.length) →
    uPs O P n parts ps st = .ok (ps', st') → parts[j]? = some (sc, ns) → ps[j]? = some (.fr ks) →
    ∃ m st1 st2 ks', uL O P m sc ns ks st1 = .ok (ks', st2) ∧ ps'[j]? = some (.fr ks') ∧ Ext st st1 ∧
      Ext st2 st' := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp only [uPs] at h; cases h
  | succ n ih =>
    intro parts ps ps' st st' j sc ns ks hb ho h h1 h2
    cases parts with
    | nil => simp at h1
    | cons p parts =>
      obtain ⟨sc0, ns0⟩ := p
      cases ps with
      | nil => simp at h2
      | cons x ps =>
        cases x with
        | node _ _ _ _ => simp only [uPs] at h; cases h
        | fr ks0 =>
          simp only [uPs] at h
          obtain ⟨⟨ks1, st1⟩, e1, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, e2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [ownedL, owned] at ho
          obtain ⟨-, w1⟩ := (flush_spec n).1 _ _ _ _ _ _ (hb _ (.head _))
            (fun c hc => ho c (List.mem_append_left _ hc)) e1
          have hb' := fun p hp c hc => Nat.lt_of_lt_of_le (hb p (.tail _ hp) c hc) w1.own.le
          have ho' := fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) w1.own.le
          obtain ⟨-, w2⟩ := (flush_spec n).2.2 _ _ _ _ _ hb' ho' e2
          cases j with
          | zero =>
            simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; subst h2
            exact ⟨n, st, st1, ks1, e1, rfl, .refl _, w2.cells⟩
          | succ j =>
            simp at h1 h2
            obtain ⟨m, s1, s2, x', a1, a2, a3, a4⟩ := ih hb' ho' e2 h1 h2
            exact ⟨m, s1, s2, x', a1, by simpa using a2, Ext.trans w1.cells a3, a4⟩

/-- The flush of a node whose visible state cells have not changed keeps its head and flushes the fragments
    below it. -/
theorem uN_same {n : Nat} {sc : Sc V} {nd : Nd V} {id : Nat} {hd : Hd V} {own : List Nat}
    {ps : List (In V)} {x' : In V} {st st' : St V} {σ : List V} {parts : List (Sc V × List (Nd V))}
    (h : uN O P n sc nd (.node id hd own ps) st = .ok (x', st'))
    (hr : resolve O P σ own sc nd = .ok (hd, parts)) (ha : Agree σ st.cells (scCells sc)) :
    ∃ m ps', uPs O P m parts ps st = .ok (ps', st') ∧ x' = .node id hd own ps' := by
  cases n with
  | zero => simp only [uN] at h; cases h
  | succ n =>
    simp only [uN, ← resolve_congr ha, hr] at h
    obtain ⟨⟨hd', parts'⟩, h1, h⟩ := E.bind_ok h
    cases h1
    simp only [↓reduceIte] at h
    obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨n, ps', h2, rfl⟩

/-- **A flush keeps the position of a fragment** when only state cells of component instances below the
    fragment have changed (of the `L` ones that existed): it flushes the fragment where it is. -/
theorem untouched {σ : List V} {L : Nat} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V}
    {ns ns' : List (Nd V)} {xs ys : List (In V)} (h : At O P σ b path sc ns xs sc' ns' ys) :
    ∀ {n : Nat} {xs' : List (In V)} {st st' : St V}, Apart sc xs → L ≤ st.cells.length →
      (∀ c ∈ scCells sc, c < L) → (∀ c ∈ ownedL xs, c < L) →
      (∀ c, c < L → c ∉ ownedL ys → σ[c]? = st.cells[c]?) →
      uL O P n sc ns xs st = .ok (xs', st') →
      ∃ m st1 st2 ys', uL O P m sc' ns' ys st1 = .ok (ys', st2) ∧ Ext st st1 ∧ Ext st2 st' ∧
        (∀ c ∈ scCells sc', c < L) ∧ (∀ c ∈ ownedL ys, c < L) ∧
        At O P st'.cells b path sc ns xs' sc' ns' ys' := by
  induction h with
  | here => intro n xs' st st' _ _ hb ho _ h; exact ⟨n, st, st', xs', h, .refl _, .refl _, hb, ho, .here⟩
  | @step path i j sc sc1 sc' ns ns1 ns' xs ks ys ps nd id hd own parts e1 e2 e3 e4 e5 e6 hat ih =>
    intro n xs' st st' ha hL hb ho hw h
    have up := fun {l : List Nat} (h : ∀ c ∈ l, c < L) c hc => Nat.lt_of_lt_of_le (h c hc) hL
    obtain ⟨m, s1, s2, x', a1, a2, a3, a4⟩ := uL_get n (up hb) (up ho) h e1 e2
    obtain ⟨ha1, hs1⟩ := ha.part e2 e3 e4 e5
    obtain ⟨-, hs2⟩ := at_apart hat ha1
    have ho1 : ∀ c ∈ own ++ ownedL ps, c < L := fun c hc => ho c ((owned_get e2).subset hc)
    have hag : Agree σ s1.cells (scCells sc) := fun c hc =>
      (hw c (hb c hc) (fun h => ha.hidden c hc (hs1.subset (hs2.subset h)))).trans (a3.agree (up hb) c hc)
    obtain ⟨m1, ps', b1, rfl⟩ := uN_same a1 e3 hag
    have hbp : ∀ p ∈ parts, ∀ c ∈ scCells p.1, c < L := fun p hp c hc =>
      (resolve_cells e3 p hp c hc).elim (hb c) (fun h => ho1 c (List.mem_append_left _ h))
    have hop : ∀ c ∈ ownedL ps, c < L := fun c hc => ho1 c (List.mem_append_right _ hc)
    have l1 := Nat.le_trans hL a3.le
    have hbp1 := fun p hp c hc => Nat.lt_of_lt_of_le (hbp p hp c hc) l1
    have hop1 := fun c hc => Nat.lt_of_lt_of_le (hop c hc) l1
    obtain ⟨-, w⟩ := (flush_spec m1).2.2 _ _ _ _ _ hbp1 hop1 b1
    obtain ⟨m2, t1, t2, ks', c1, c2, c3, c4⟩ := uPs_get m1 hbp1 hop1 b1 e4 e5
    have hbk : ∀ c ∈ scCells sc1, c < L := hbp _ (List.mem_of_getElem? e4)
    have hok : ∀ c ∈ ownedL ks, c < L := fun c hc =>
      hop c ((owned_get e5).subset (by simpa only [owned] using hc))
    have hx := a3.trans c3
    have l2 := Nat.le_trans hL hx.le
    obtain ⟨m3, r1, r2, ys', d1, d2, d3, d4, d5, d6⟩ := ih ha1 l2 hbk hok (fun c hc hy =>
      (hw c hc hy).trans (hx.agree (l := [c]) (by simp; omega) c (by simp))) c1
    have hbk1 := fun c hc => Nat.lt_of_lt_of_le (hbk c hc) l2
    have hok1 := fun c hc => Nat.lt_of_lt_of_le (hok c hc) l2
    obtain ⟨-, w1⟩ := (flush_spec m2).1 _ _ _ _ _ _ hbk1 hok1 c1
    have hy : Ext t2 st' := c4.trans a4
    have hz : Ext s1 st' := Ext.trans w.cells a4
    refine ⟨m3, r1, r2, ys', d1, hx.trans d2, d3.trans hy, d4, d5, .step e1 a2 ?_ e4 c2 e6 ?_⟩
    · rw [← e3]
      exact (resolve_congr (fun c hc => (hag c hc).trans
        (hz.agree (fun c hc => Nat.lt_of_lt_of_le (hb c hc) l1) c hc)) nd).symm
    · exact at_congr d6 (hy.agree fun c hc => Nat.lt_of_lt_of_le (hbk1 c hc) w1.own.le)
        (hy.agree (w1.lt hok1))

/-! ## What is kept -/

/-- **A flush changes nothing in the other instances of a fragment** when only state cells of the component
    instances in one of them, `x`, have changed: they are the same instances, with all that is below
    them. -/
theorem sibling_kept {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V}
    {ns ns' : List (Nd V)} {xs xs' ys : List (In V)} {st st' : St V} {n : Nat}
    (h : At O P σ b path sc ns xs sc' ns' ys) (hs : shL O P σ sc ns xs) (ha : Apart sc xs)
    (hL : σ.length ≤ st.cells.length)
    (hb : ∀ c ∈ scCells sc, c < σ.length) (ho : ∀ c ∈ ownedL xs, c < σ.length)
    {i j : Nat} {x y : In V} (hx : ys[i]? = some x) (hy : ys[j]? = some y) (hij : i ≠ j)
    (hw : ∀ c, c < σ.length → c ∉ owned x → σ[c]? = st.cells[c]?)
    (hu : uL O P n sc ns xs st = .ok (xs', st')) :
    ∃ ys', At O P st'.cells b path sc ns xs' sc' ns' ys' ∧ ys'[j]? = some y := by
  obtain ⟨m, s1, s2, ys', d1, d2, d3, d4, d5, d6⟩ := untouched h ha hL hb ho
    (fun c hc hn => hw c hc (fun h => hn ((owned_get hx).subset h))) hu
  obtain ⟨ha', -⟩ := at_apart h ha
  obtain ⟨nd, e1, e2⟩ := shL_get' (at_shows h hs) hy
  have l1 := Nat.le_trans hL d2.le
  obtain ⟨m1, t1, t2, y', a1, a2, a3, a4⟩ := uL_get m (fun c hc => Nat.lt_of_lt_of_le (d4 c hc) l1)
    (fun c hc => Nat.lt_of_lt_of_le (d5 c hc) l1) d1 e1 hy
  have hz := d2.trans a3
  have key : ∀ c, c < σ.length → c ∉ owned x → σ[c]? = t1.cells[c]? := fun c hc hn =>
    (hw c hc hn).trans (hz.agree (l := [c]) (by simp; omega) c (by simp))
  have hs' : shN O P t1.cells sc' nd y := shN_congr y sc' nd
    (fun c hc => key c (d4 c hc) (fun h => ha'.hidden c hc ((owned_get hx).subset h)))
    (fun c hc => key c (d5 c ((owned_get hy).subset hc))
      (fun h => owned_disjoint ha'.nodup hij hx hy c h hc)) e2
  obtain ⟨rfl, -⟩ := (idle m1).2.1 _ _ _ _ _ _ hs' a1
  exact ⟨ys', d6, a2⟩

/-- **A flush changes nothing in the other items of an each block** (in general, in the other fragments below
    a node) when only state cells of the component instances in one of them, `p`, have changed. -/
theorem part_kept {σ : List V} {b : Bool} {path : List (Nat × Nat)} {sc sc' : Sc V}
    {ns ns' : List (Nd V)} {xs xs' ys : List (In V)} {st st' : St V} {n : Nat}
    (h : At O P σ b path sc ns xs sc' ns' ys) (hs : shL O P σ sc ns xs) (ha : Apart sc xs)
    (hL : σ.length ≤ st.cells.length)
    (hb : ∀ c ∈ scCells sc, c < σ.length) (ho : ∀ c ∈ ownedL xs, c < σ.length)
    {k i j id : Nat} {hd : Hd V} {own : List Nat} {ps : List (In V)} {p q : In V}
    (hk : ys[k]? = some (.node id hd own ps)) (hp : ps[i]? = some p) (hq : ps[j]? = some q) (hij : i ≠ j)
    (hw : ∀ c, c < σ.length → c ∉ owned p → σ[c]? = st.cells[c]?)
    (hu : uL O P n sc ns xs st = .ok (xs', st')) :
    ∃ ys' ps', At O P st'.cells b path sc ns xs' sc' ns' ys' ∧ ys'[k]? = some (.node id hd own ps') ∧
      ps'[j]? = some q := by
  have hpk : ∀ c ∈ owned p, c ∈ ownedL ys := fun c hc =>
    (owned_get hk).subset (List.mem_append_right _ ((owned_get hp).subset hc))
  obtain ⟨m, s1, s2, ys', d1, d2, d3, d4, d5, d6⟩ := untouched h ha hL hb ho
    (fun c hc hn => hw c hc (fun h => hn (hpk c h))) hu
  obtain ⟨ha', -⟩ := at_apart h ha
  obtain ⟨nd, e1, e2⟩ := shL_get' (at_shows h hs) hk
  simp only [shN] at e2
  obtain ⟨parts, f1, f2⟩ := e2
  have l1 := Nat.le_trans hL d2.le
  obtain ⟨m1, t1, t2, y', a1, a2, a3, a4⟩ := uL_get m (fun c hc => Nat.lt_of_lt_of_le (d4 c hc) l1)
    (fun c hc => Nat.lt_of_lt_of_le (d5 c hc) l1) d1 e1 hk
  have hz := d2.trans a3
  have key : ∀ (t : St V), Ext st t → ∀ c, c < σ.length → c ∉ owned p → σ[c]? = t.cells[c]? :=
    fun t hz c hc hn => (hw c hc hn).trans (hz.agree (l := [c]) (by simp; omega) c (by simp))
  obtain ⟨m2, ps', b1, rfl⟩ := uN_same a1 f1
    (fun c hc => key t1 hz c (d4 c hc) (fun h => ha'.hidden c hc (hpk c h)))
  have hn := (owned_get hk).nodup ha'.nodup
  simp only [owned] at hn
  rw [List.nodup_append] at hn
  have hown : ∀ c ∈ own ++ ownedL ps, c < σ.length := fun c hc => d5 c ((owned_get hk).subset hc)
  have hbp : ∀ r ∈ parts, ∀ c ∈ scCells r.1, c < σ.length := fun r hr c hc =>
    (resolve_cells f1 r hr c hc).elim (d4 c) (fun h => hown c (List.mem_append_left _ h))
  cases q with
  | node _ _ _ _ =>
    have : ∀ {parts : List (Sc V × List (Nd V))} {ps : List (In V)} {j : Nat}, shPs O P σ parts ps →
        ∀ {a b c d}, ps[j]? ≠ some (.node a b c d) := by
      intro parts ps
      induction ps generalizing parts with
      | nil => intro j _ a b c d h; simp at h
      | cons x ps ih =>
        intro j h a b c d hj
        cases parts with
        | nil => simp only [shPs] at h
        | cons r parts =>
          cases x with
          | node _ _ _ _ => simp only [shPs] at h
          | fr ks => cases j with
            | zero => simp at hj
            | succ j => simp only [shPs] at h; simp at hj; exact ih h.2 hj
    exact absurd hq (this f2)
  | fr ks =>
    have hlt : j < parts.length := by
      have : ∀ {parts : List (Sc V × List (Nd V))} {ps : List (In V)}, shPs O P σ parts ps →
          parts.length = ps.length := by
        intro parts ps
        induction ps generalizing parts with
        | nil => intro h; cases parts with
          | nil => rfl
          | cons _ _ => simp only [shPs] at h
        | cons x ps ih => intro h; cases parts with
          | nil => simp only [shPs] at h
          | cons r parts => cases x with
            | node _ _ _ _ => simp only [shPs] at h
            | fr ks => simp only [shPs] at h; simp [ih h.2]
      rw [this f2]; exact (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨⟨sc1, ns1⟩, hpj⟩ : ∃ r, parts[j]? = some r := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨ks1, g1, g2⟩ := shPs_get f2 hpj
    rw [hq] at g1; cases g1
    have l3 := Nat.le_trans hL hz.le
    obtain ⟨m3, r1, r2, ks', c1, c2, c3, c4⟩ := uPs_get m2
      (fun r hr c hc => Nat.lt_of_lt_of_le (hbp r hr c hc) l3)
      (fun c hc => Nat.lt_of_lt_of_le (hown c (List.mem_append_right _ hc)) l3) b1 hpj hq
    have hks : ∀ c ∈ ownedL ks, c ∈ ownedL ps := fun c hc =>
      (owned_get hq).subset (by simpa only [owned] using hc)
    have hs' : shL O P r1.cells sc1 ns1 ks := by
      refine shL_congr ks sc1 ns1 (fun c hc => ?_) (fun c hc => ?_) g2
      · refine key r1 (hz.trans c3) c (hbp _ (List.mem_of_getElem? hpj) c hc) (fun h => ?_)
        rcases resolve_cells f1 _ (List.mem_of_getElem? hpj) c hc with hc | hc
        · exact ha'.hidden c hc (hpk c h)
        · exact hn.2.2 c hc c ((owned_get hp).subset h) rfl
      · refine key r1 (hz.trans c3) c (hown c (List.mem_append_right _ (hks c hc))) (fun h => ?_)
        exact owned_disjoint hn.2.1 hij hp hq c h (by simpa only [owned] using hc)
    obtain ⟨rfl, -⟩ := (idle m3).1 _ _ _ _ _ _ hs' c1
    exact ⟨ys', ps', d6, a2, c2⟩

end

end SvelteRender.Pkg91AnnexBLegacy11
