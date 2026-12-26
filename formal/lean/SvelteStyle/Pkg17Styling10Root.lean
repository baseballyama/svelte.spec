/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: the root of a node, what AppendStyles does to the style
  elements of each node, and that nothing removes one (sec-css-output-injected-client): the lemmas for
  `Pkg17Styling10Inject.lean`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10Dom

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle

variable {ns xs : List DN} {i a r u n : Nat} {cs : List Compiled}

/-! ## The root of a node -/

/-- `n` steps to the parent lead from the node `i` to the node `r`, which has no parent. -/
def Steps (ns : List DN) : Nat → Nat → Nat → Prop
  | 0, i, r => i = r ∧ ∃ d, ns[i]? = some d ∧ d.parent = none
  | n + 1, i, r => ∃ d p, ns[i]? = some d ∧ d.parent = some p ∧ Steps ns n p r

/-- **The root of a node** (DOM, "root"; sec-css-output-injected-client step 1): `r` has no parent, and it is `i` or an ancestor of `i`. -/
def RootIs (ns : List DN) (i r : Nat) : Prop := ∃ n, Steps ns n i r

theorem steps_unique : ∀ {n m i r r'}, Steps ns n i r → Steps ns m i r' → n = m ∧ r = r'
  | 0, 0, _, _, _, h, h' => ⟨rfl, h.1.symm.trans h'.1⟩
  | 0, m + 1, _, _, _, ⟨_, d, h1, h2⟩, ⟨d', p, h3, h4, _⟩ => by simp_all
  | n + 1, 0, _, _, _, ⟨d', p, h3, h4, _⟩, ⟨_, d, h1, h2⟩ => by simp_all
  | n + 1, m + 1, _, _, _, ⟨d, p, h1, h2, h3⟩, ⟨d', p', h1', h2', h3'⟩ => by
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'; cases h2'
    obtain ⟨h, h'⟩ := steps_unique h3 h3'
    exact ⟨by omega, h'⟩

theorem root_unique {r r' : Nat} (h : RootIs ns i r) (h' : RootIs ns i r') : r = r' :=
  (steps_unique h.choose_spec h'.choose_spec).2

/-- The nodes on the way. -/
def way (ns : List DN) : Nat → Nat → List Nat
  | 0, i => [i]
  | n + 1, i => i :: way ns n ((ns[i]?.bind (·.parent)).getD 0)

theorem way_length : ∀ n i, (way ns n i).length = n + 1
  | 0, _ => rfl
  | n + 1, i => by simp [way, way_length n]

theorem way_steps : ∀ {n i}, Steps ns n i r → ∀ x ∈ way ns n i, x < ns.length ∧ ∃ j ≤ n, Steps ns j x r
  | 0, i, h, x, hx => by
    simp only [way, List.mem_singleton] at hx; subst hx
    obtain ⟨d, h1, _⟩ := h.2
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, 0, Nat.le_refl _, h⟩
  | n + 1, i, h, x, hx => by
    simp only [way, List.mem_cons] at hx
    have h' := h
    obtain ⟨d, p, h1, h2, h3⟩ := h
    rcases hx with rfl | hx
    · exact ⟨(List.getElem?_eq_some_iff.mp h1).1, n + 1, Nat.le_refl _, h'⟩
    · simp only [h1, h2, Option.bind_some, Option.getD_some] at hx
      obtain ⟨h4, j, h5, h6⟩ := way_steps h3 x hx
      exact ⟨h4, j, by omega, h6⟩

theorem way_nodup : ∀ {n i}, Steps ns n i r → (way ns n i).Nodup
  | 0, _, _ => by simp [way]
  | n + 1, i, h => by
    have h' := h
    obtain ⟨d, p, h1, h2, h3⟩ := h
    simp only [way, h1, h2, Option.bind_some, Option.getD_some, List.nodup_cons]
    refine ⟨fun hi => ?_, way_nodup h3⟩
    obtain ⟨_, j, hj, h4⟩ := way_steps h3 i hi
    have := (steps_unique h' h4).1
    omega

/-- No node is met twice on the way to a root, so the way is not longer than the list of nodes. -/
theorem steps_short (h : Steps ns n i r) : n < ns.length := by
  have := (way_nodup h).length_le_of_subset (l₂ := List.range ns.length) fun x hx =>
    List.mem_range.mpr (way_steps h x hx).1
  simp [way_length] at this
  omega

theorem climb_steps : ∀ {n i f}, Steps ns n i r → n ≤ f → climb ns f i = r
  | 0, i, 0, h, _ => h.1
  | 0, i, f + 1, ⟨h, d, h1, h2⟩, _ => by subst h; simp [climb, h1, h2]
  | n + 1, i, f + 1, ⟨d, p, h1, h2, h3⟩, hf => by
    simp only [climb, h1, h2]; exact climb_steps h3 (by omega)

/-- `rootOf` computes the root. -/
theorem rootOf_eq (h : RootIs ns i r) : rootOf ns i = r := by
  obtain ⟨n, h⟩ := h
  exact climb_steps h (Nat.le_of_lt (steps_short h))

theorem root_node (h : RootIs ns i r) : ∃ d, ns[r]? = some d ∧ d.parent = none := by
  obtain ⟨n, h⟩ := h
  induction n generalizing i with
  | zero => exact h.1 ▸ h.2
  | succ n ih => obtain ⟨_, p, _, _, h3⟩ := h; exact ih h3

theorem root_lt (h : RootIs ns i r) : i < ns.length := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => obtain ⟨_, d, h, _⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1
  | succ n => obtain ⟨d, _, h, _⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1

theorem get_append {d : DN} (h : ns[i]? = some d) : (ns ++ xs)[i]? = some d := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem root_append (xs : List DN) (h : RootIs ns i r) : RootIs (ns ++ xs) i r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  induction n generalizing i with
  | zero => obtain ⟨h1, d, h2, h3⟩ := h; exact ⟨h1, d, get_append h2, h3⟩
  | succ n ih => obtain ⟨d, p, h1, h2, h3⟩ := h; exact ⟨d, p, get_append h1, h2, ih h3⟩

/-- A new child of a node has the root of that node. -/
theorem root_child {d : DN} {p : Nat} (h : RootIs ns p r) (hd : d.parent = some p) : RootIs (ns ++ [d]) ns.length r := by
  obtain ⟨n, hn⟩ := root_append [d] h
  exact ⟨n + 1, d, p, by simp, hd, hn⟩

/-! ## The target of AppendStyles -/

/-- None of the nodes is a `head` element. -/
def NoHead (xs : List DN) : Prop := ∀ d ∈ xs, ∀ u, isHeadOf u d = false

theorem headOf_append (h : NoHead xs) (d : Nat) : headOf (ns ++ xs) d = headOf ns d := by
  have : xs.findIdx? (isHeadOf d) = none := List.findIdx?_eq_none_iff.mpr fun x hx => h x hx d
  simp [headOf, List.findIdx?_append, this]

theorem headOf_node {h : Nat} (hh : headOf ns u = some h) : ∃ d, ns[h]? = some d ∧ d.kind = .head ∧ d.parent = some u := by
  rw [headOf, List.findIdx?_eq_some_iff_getElem] at hh
  obtain ⟨hl, hp, _⟩ := hh
  refine ⟨ns[h], List.getElem?_eq_getElem hl, ?_⟩
  unfold isHeadOf at hp
  split at hp
  · rename_i hk; exact ⟨hk, by simpa using hp⟩
  · simp at hp

theorem target_append (h : RootIs ns a r) (hx : NoHead xs) : targetOf (ns ++ xs) a = targetOf ns a := by
  obtain ⟨d, hd, _⟩ := root_node h
  unfold targetOf
  rw [rootOf_eq h, rootOf_eq (root_append xs h), hd, get_append hd]
  simp only [headOf_append hx]

/-- Step 2 of AppendStyles. -/
theorem target_shadow (h : RootIs ns a r) {d : DN} {host : Nat} (hd : ns[r]? = some d) (hk : d.kind = .shadow host) :
    targetOf ns a = some r := by
  unfold targetOf; rw [rootOf_eq h, hd]; simp [hk]

/-- Step 3 of AppendStyles. -/
theorem target_doc (h : RootIs ns a r) {d : DN} (hd : ns[r]? = some d) (hk : d.kind = .doc) :
    targetOf ns a = headOf ns r := by
  unfold targetOf; rw [rootOf_eq h, hd]; simp [hk]

/-- Step 4 of AppendStyles. -/
theorem target_other (h : RootIs ns a r) {d : DN} (hd : ns[r]? = some d) (hk : d.kind ≠ .doc)
    (hs : ∀ host, d.kind ≠ .shadow host) : targetOf ns a = headOf ns d.doc := by
  unfold targetOf; rw [rootOf_eq h, hd]
  simp only

/-! ## The style elements -/

/-- Adds a style sheet to those of a node unless it is there (step 5 of AppendStyles). -/
def add (l : List Content) (x : Content) : List Content := if x ∈ l then l else l ++ [x]

/-- Adds several style sheets one after the other. -/
def adds (l xs : List Content) : List Content := xs.foldl add l

theorem adds_ext : ∀ (xs l : List Content), ∃ new, adds l xs = l ++ new ∧ new.Nodup ∧ (∀ x ∈ new, x ∉ l ∧ x ∈ xs) ∧ ∀ x ∈ xs, x ∈ adds l xs
  | [], l => ⟨[], by simp [adds], by simp, by simp, by simp⟩
  | x :: xs, l => by
    obtain ⟨new, h1, h2, h3, h4⟩ := adds_ext xs (add l x)
    have hx : adds l (x :: xs) = adds (add l x) xs := rfl
    by_cases hm : x ∈ l
    · have ha : add l x = l := by simp [add, hm]
      rw [ha] at h1 h3 h4
      refine ⟨new, by rw [hx, ha, h1], h2, fun y hy => ⟨(h3 y hy).1, List.mem_cons_of_mem _ (h3 y hy).2⟩, fun y hy => ?_⟩
      rw [hx, ha]
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [h1]; exact List.mem_append_left _ hm
      · exact h4 y hy
    · have ha : add l x = l ++ [x] := by simp [add, hm]
      rw [ha] at h1 h3 h4
      refine ⟨x :: new, by rw [hx, ha, h1]; simp, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hn => (h3 x hn).1 (by simp), h2⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hm, by simp⟩
        · exact ⟨fun hl => (h3 y hy).1 (by simp [hl]), List.mem_cons_of_mem _ (h3 y hy).2⟩
      · intro y hy
        rw [hx, ha]
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [h1]; simp
        · exact h4 y hy

/-- Nothing is added when everything is there. -/
theorem adds_same (l : List Content) : ∀ (xs : List Content), (∀ x ∈ xs, x ∈ l) → adds l xs = l
  | [], _ => rfl
  | x :: xs, h => by
    have : adds l (x :: xs) = adds (add l x) xs := rfl
    rw [this, show add l x = l by simp [add, h x (by simp)]]
    exact adds_same l xs fun y hy => h y (by simp [hy])

theorem stylesIn_append : stylesIn (ns ++ xs) u = stylesIn ns u ++ stylesIn xs u := by simp [stylesIn]

/-- What AppendStyles appends: nothing, or a style element for the target with the style sheet of the component, which the
    target does not have. -/
theorem appendTo_ext (cs : List Compiled) (ns : List DN) (a c : Nat) : ∃ ys, appendTo cs ns a c = ns ++ ys ∧ NoHead ys ∧
    ∀ u, (stylesIn (ns ++ ys) u = stylesIn ns u ∨ ∃ x, x ∉ stylesIn ns u ∧ stylesIn (ns ++ ys) u = stylesIn ns u ++ [x]) := by
  unfold appendTo
  split
  · rename_i t k ht hk
    split
    · exact ⟨[], by simp, by intro d hd; simp at hd, fun u => Or.inl (by simp)⟩
    · rename_i hn
      refine ⟨_, rfl, by intro d hd u; simp at hd; subst hd; rfl, fun u => ?_⟩
      rw [stylesIn_append]
      by_cases hu : t = u
      · subst hu
        exact Or.inr ⟨_, hn, by simp [stylesIn, styleIn]⟩
      · exact Or.inl (by simp [stylesIn, styleIn, hu])
  · exact ⟨[], by simp, by intro d hd; simp at hd, fun u => Or.inl (by simp)⟩

/-- **AppendStyles changes the style elements of the target only**, and only when it has none with the style sheet of the component
    (step 5 of sec-css-output-injected-client). -/
theorem appendTo_styles (cs : List Compiled) (ns : List DN) (a c u : Nat) : stylesIn (appendTo cs ns a c) u =
    adds (stylesIn ns u) (if targetOf ns a = some u then (cs[c]?.map (·.content)).toList else []) := by
  unfold appendTo
  split
  · rename_i t k ht hk
    simp only [ht, hk, Option.some.injEq, Option.map_some, Option.toList_some]
    by_cases hu : t = u
    · subst hu
      simp only [↓reduceIte, adds, List.foldl_cons, List.foldl_nil, add]
      split
      · rfl
      · rw [stylesIn_append]; simp [stylesIn, styleIn]
    · simp only [hu, ↓reduceIte]
      split
      · rfl
      · rw [stylesIn_append]; simp [stylesIn, styleIn, hu, adds]
  · rename_i h
    split
    · rename_i ht
      cases hk : cs[c]? with
      | none => simp [adds]
      | some k => exact absurd hk (h _ _ ht)
    · rfl

/-- The style sheets that the first effects `ps` bring to the node `u`: those of the components of the instances whose
    target is `u`, in order. -/
def due (cs : List Compiled) (ns : List DN) (ps : List Pend) (u : Nat) : List Content :=
  ps.flatMap fun q => if targetOf ns q.anchor = some u then (cs[q.comp]?.map (·.content)).toList else []

theorem adds_append (l xs ys : List Content) : adds l (xs ++ ys) = adds (adds l xs) ys := by simp [adds]

/-- **What a flush does** (sec-css-output-injected-client): the style elements of each node `u` are those before, with the style
    sheets of the components for which `u` is the target that are not there yet, each once. -/
theorem flush_styles : ∀ (ps : List Pend) (ns : List DN), (∀ q ∈ ps, ∃ r, RootIs ns q.anchor r) → ∀ u,
    stylesIn (ps.foldl (fun ns q => appendTo cs ns q.anchor q.comp) ns) u = adds (stylesIn ns u) (due cs ns ps u)
  | [], _, _, _ => rfl
  | q :: ps, ns, h, u => by
    obtain ⟨ys, h1, h2, _⟩ := appendTo_ext cs ns q.anchor q.comp
    rw [List.foldl_cons, flush_styles ps _ (fun q' hq' => ?_) u, appendTo_styles, ← adds_append]
    · congr 1
      rw [due, due, List.flatMap_cons]
      congr 1
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun q' hq' => ?_
      obtain ⟨r, hr⟩ := h q' (List.mem_cons_of_mem _ hq')
      rw [h1, target_append hr h2]
    · obtain ⟨r, hr⟩ := h q' (List.mem_cons_of_mem _ hq')
      exact ⟨r, by rw [h1]; exact root_append ys hr⟩

/-! ## The nodes of an instance -/

/-- Only elements and places of instances. -/
def AllMovable (xs : List DN) : Prop := ∀ d ∈ xs, movable d = true

theorem movable_noHead (h : AllMovable xs) : NoHead xs := by
  intro d hd u
  have := h d hd
  unfold movable at this
  unfold isHeadOf
  split at this <;> simp_all

theorem movable_styles (h : AllMovable xs) (u : Nat) : stylesIn xs u = [] := by
  rw [stylesIn, List.filterMap_eq_nil_iff]
  intro d hd
  have := h d hd
  unfold movable at this
  unfold styleIn
  split at this <;> simp_all

theorem allMovable_append {ys : List DN} (h : AllMovable xs) (h' : AllMovable ys) : AllMovable (xs ++ ys) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

mutual

/-- An instance creates elements only: no style element, no `head`. -/
theorem put_nodes (cs : List Compiled) (m : Option Nat) : ∀ (y : Out) (c p : Nat) (x : List DN × List Pend),
    ∃ xs, (put cs m c p y x).1 = x.1 ++ xs ∧ AllMovable xs
  | .el tag attrs e kids, c, p, x => by
    simp only [put]
    obtain ⟨xs, h1, h2⟩ := putL_nodes cs m kids c x.1.length (x.1 ++ [{ kind := .el tag attrs (some (c, e)), parent := some p, doc := docOf x.1 p, owner := m }], x.2)
    exact ⟨_ :: xs, by rw [h1]; simp; rfl, allMovable_append (xs := [_]) (by intro d hd; simp at hd; subst hd; rfl) h2⟩
  | .inst c' body, c, p, x => by
    simp only [put]
    obtain ⟨xs, h1, h2⟩ := putL_nodes cs m body c' p (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := m }], _)
    exact ⟨_ :: xs, by rw [h1]; simp; rfl, allMovable_append (xs := [_]) (by intro d hd; simp at hd; subst hd; rfl) h2⟩
  | .snip c' body, c, p, x => by
    simp only [put]; exact putL_nodes cs m body c' p x

theorem putL_nodes (cs : List Compiled) (m : Option Nat) : ∀ (l : List Out) (c p : Nat) (x : List DN × List Pend),
    ∃ xs, (putL cs m c p l x).1 = x.1 ++ xs ∧ AllMovable xs
  | [], c, p, x => ⟨[], by simp [putL], by intro d hd; simp at hd⟩
  | y :: ys, c, p, x => by
    obtain ⟨xs, h1, h2⟩ := put_nodes cs m y c p x
    obtain ⟨xs', h1', h2'⟩ := putL_nodes cs m ys c p (put cs m c p y x)
    exact ⟨xs ++ xs', by rw [putL, h1', h1, List.append_assoc], allMovable_append h2 h2'⟩

end

mutual

/-- Every instance that a mount creates, at any depth, whose component has an injected style sheet has a first effect, in
    the order of creation, and the node at which it is inserted is in the tree of the target. -/
theorem put_pend (cs : List Compiled) (m : Nat) : ∀ (y : Out) (c p : Nat) (x : List DN × List Pend), RootIs x.1 p r →
    ∃ ps, (put cs (some m) c p y x).2 = x.2 ++ ps ∧ ps.map (·.comp) = (instsO y).filter (injects cs) ∧
      ∀ q ∈ ps, q.mount = m ∧ RootIs (put cs (some m) c p y x).1 q.anchor r
  | .el tag attrs e kids, c, p, x, h => by
    simp only [put, instsO]
    exact putL_pend cs m kids c x.1.length _ (root_child h rfl)
  | .inst c' body, c, p, x, h => by
    simp only [put, instsO]
    have hr : RootIs (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := some m }]) x.1.length r := root_child h rfl
    obtain ⟨ps, h1, h2, h3⟩ := putL_pend cs m body c' p (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := some m }],
      if injects cs c' then x.2 ++ [⟨m, x.1.length, c'⟩] else x.2) (root_append _ h)
    cases hi : injects cs c' with
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1 h3 ⊢
      exact ⟨ps, h1, by simp [h2, hi], h3⟩
    | true =>
      simp only [hi, ↓reduceIte] at h1 h3 ⊢
      refine ⟨⟨m, x.1.length, c'⟩ :: ps, by rw [h1]; simp, by simp [h2, hi], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨xs, h4, _⟩ := putL_nodes cs (some m) body c' p (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := some m }],
          x.2 ++ [⟨m, x.1.length, c'⟩])
        exact ⟨rfl, by rw [h4]; exact root_append xs hr⟩
      · exact h3 q hq
  | .snip c' body, c, p, x, h => by
    simp only [put, instsO]; exact putL_pend cs m body c' p x h

theorem putL_pend (cs : List Compiled) (m : Nat) : ∀ (l : List Out) (c p : Nat) (x : List DN × List Pend), RootIs x.1 p r →
    ∃ ps, (putL cs (some m) c p l x).2 = x.2 ++ ps ∧ ps.map (·.comp) = (instsL l).filter (injects cs) ∧
      ∀ q ∈ ps, q.mount = m ∧ RootIs (putL cs (some m) c p l x).1 q.anchor r
  | [], c, p, x, _ => ⟨[], by simp [putL], by simp [instsL], by simp⟩
  | y :: ys, c, p, x, h => by
    obtain ⟨ps, h1, h2, h3⟩ := put_pend cs m y c p x h
    obtain ⟨xs, h4, _⟩ := put_nodes cs (some m) y c p x
    obtain ⟨ps', h1', h2', h3'⟩ := putL_pend cs m ys c p (put cs (some m) c p y x) (by rw [h4]; exact root_append xs h)
    obtain ⟨xs', h4', _⟩ := putL_nodes cs (some m) ys c p (put cs (some m) c p y x)
    rw [putL]
    refine ⟨ps ++ ps', by rw [h1', h1, List.append_assoc], by simp [h2, h2', instsL], fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨(h3 q hq).1, by rw [h4']; exact root_append xs' (h3 q hq).2⟩
    · exact h3' q hq

end

/-! ## Operations keep style elements -/

/-- Every node other than an element or a place of an instance belongs to no mount. It holds for the nodes of a page before
    anything is mounted, and is kept (`step_free`): in particular AppendStyles gives the style element to no instance. -/
def Free (ns : List DN) : Prop := ∀ d ∈ ns, movable d = false → d.owner = none

theorem free_append (h : Free ns) (h' : Free xs) : Free (ns ++ xs) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem movable_free (h : AllMovable xs) : Free xs := fun d hd hm => by rw [h d hd] at hm; simp at hm

theorem movable_kind {d d' : DN} (h : d'.kind = d.kind) : movable d' = movable d := by unfold movable; rw [h]

theorem free_mapIdx {f : Nat → DN → DN} (h : Free ns) (hf : ∀ i d, d ∈ ns → (f i d).kind = d.kind ∧ (movable d = false → (f i d).owner = d.owner)) :
    Free (ns.mapIdx f) := by
  intro d hd hm
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hd
  have hx := hf i ns[i] (List.getElem_mem hi)
  rw [movable_kind hx.1] at hm
  rw [hx.2 hm]
  exact h _ (List.getElem_mem hi) hm

theorem topOf_movable (h : Free ns) (l : List DN) (m : Nat) : ∀ d ∈ ns, topOf l m d = true → movable d = true := by
  intro d hd ht
  cases hm : movable d with
  | true => rfl
  | false =>
    rw [topOf, h d hd hm] at ht
    simp at ht

theorem stylesIn_mapIdx (u : Nat) : ∀ (ns : List DN) (f : Nat → DN → DN), (∀ i d, d ∈ ns → styleIn u (f i d) = styleIn u d) →
    stylesIn (ns.mapIdx f) u = stylesIn ns u
  | [], _, _ => by simp [stylesIn]
  | d :: ns, f, h => by
    rw [List.mapIdx_cons]
    have := stylesIn_mapIdx u ns (fun i => f (i + 1)) fun i d hd => h _ d (List.mem_cons_of_mem _ hd)
    simp only [stylesIn, List.filterMap_cons, h 0 d (List.mem_cons_self ..)] at this ⊢
    rw [this]

theorem headOf_mapIdx (u : Nat) : ∀ (ns : List DN) (f : Nat → DN → DN), (∀ i d, d ∈ ns → isHeadOf u (f i d) = isHeadOf u d) →
    headOf (ns.mapIdx f) u = headOf ns u
  | [], _, _ => by simp [headOf]
  | d :: ns, f, h => by
    rw [List.mapIdx_cons]
    have := headOf_mapIdx u ns (fun i => f (i + 1)) fun i d hd => h _ d (List.mem_cons_of_mem _ hd)
    simp only [headOf, List.findIdx?_cons, h 0 d (List.mem_cons_self ..)] at this ⊢
    rw [this]

theorem styleIn_movable {d : DN} (h : movable d = true) (u : Nat) : styleIn u d = none := by
  unfold movable at h; unfold styleIn; split at h <;> simp_all

theorem isHeadOf_movable {d : DN} (h : movable d = true) (u : Nat) : isHeadOf u d = false :=
  movable_noHead (xs := [d]) (by intro x hx; simp at hx; subst hx; exact h) d (by simp) u

/-- What an operation does to a node keeps it the same kind of node, and in its place if it is not an element or the place
    of an instance. -/
def Mild (ns : List DN) (f : Nat → DN → DN) : Prop :=
  ∀ i d, d ∈ ns → (f i d).kind = d.kind ∧ (movable d = false → (f i d).parent = d.parent ∧ (f i d).owner = d.owner)

theorem mild_styleIn {f : Nat → DN → DN} (h : Mild ns f) (u i : Nat) (d : DN) (hd : d ∈ ns) : styleIn u (f i d) = styleIn u d := by
  obtain ⟨h1, h2⟩ := h i d hd
  cases hm : movable d with
  | true => rw [styleIn_movable hm, styleIn_movable (by rw [movable_kind h1]; exact hm)]
  | false => unfold styleIn; rw [h1, (h2 hm).1]

theorem mild_isHeadOf {f : Nat → DN → DN} (h : Mild ns f) (u i : Nat) (d : DN) (hd : d ∈ ns) : isHeadOf u (f i d) = isHeadOf u d := by
  obtain ⟨h1, h2⟩ := h i d hd
  cases hm : movable d with
  | true => rw [isHeadOf_movable hm, isHeadOf_movable (by rw [movable_kind h1]; exact hm)]
  | false => unfold isHeadOf; rw [h1, (h2 hm).1]

theorem mild_reparent {f : Nat → DN → Bool} (p : Option Nat) (h : ∀ i d, d ∈ ns → f i d = true → movable d = true) :
    Mild ns fun i d => if f i d then { d with parent := p } else d := by
  intro i d hd
  dsimp only
  split
  · rename_i hf
    exact ⟨rfl, fun hm => by rw [h i d hd hf] at hm; simp at hm⟩
  · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The node `i` is the same kind of node with the same parent, if it is no element and no place of an instance. -/
def Stays (ns ns' : List DN) : Prop :=
  ∀ (i : Nat) (d : DN), ns[i]? = some d → movable d = false → ∃ d' : DN, ns'[i]? = some d' ∧ d'.kind = d.kind ∧ d'.parent = d.parent

theorem stays_refl (ns : List DN) : Stays ns ns := fun _ d h _ => ⟨d, h, rfl, rfl⟩

theorem stays_trans {a b c : List DN} (h : Stays a b) (h' : Stays b c) : Stays a c := by
  intro i d hd hm
  obtain ⟨d1, h1, h2, h3⟩ := h i d hd hm
  obtain ⟨d2, h4, h5, h6⟩ := h' i d1 h1 (by rw [movable_kind h2]; exact hm)
  exact ⟨d2, h4, h5.trans h2, h6.trans h3⟩

theorem stays_append (ns xs : List DN) : Stays ns (ns ++ xs) := fun _ d h _ => ⟨d, get_append h, rfl, rfl⟩

/-- What `later` style elements are to those before: the same ones, with new ones that are different from them and from each other. -/
def Grows (l l' : List Content) : Prop := ∃ new, l' = l ++ new ∧ new.Nodup ∧ ∀ x ∈ new, x ∉ l

theorem grows_refl (l : List Content) : Grows l l := ⟨[], by simp, by simp, by simp⟩

theorem grows_trans {a b c : List Content} (h : Grows a b) (h' : Grows b c) : Grows a c := by
  obtain ⟨n1, rfl, h1, h2⟩ := h
  obtain ⟨n2, rfl, h3, h4⟩ := h'
  refine ⟨n1 ++ n2, by simp, List.nodup_append.mpr ⟨h1, h3, fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
  · subst e; exact h4 x hy (List.mem_append_right _ hx)
  · rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact fun ha => h4 x hx (List.mem_append_left _ ha)

/-- What holds from one state to a later one. -/
structure Later (ns ns' : List DN) : Prop where
  free : Free ns'
  stays : Stays ns ns'
  head : ∀ u, headOf ns' u = headOf ns u
  grows : ∀ u, Grows (stylesIn ns u) (stylesIn ns' u)

theorem later_refl (h : Free ns) : Later ns ns := ⟨h, stays_refl _, fun _ => rfl, fun _ => grows_refl _⟩

theorem later_trans {a b c : List DN} (h : Later a b) (h' : Later b c) : Later a c :=
  ⟨h'.free, stays_trans h.stays h'.stays, fun u => (h'.head u).trans (h.head u), fun u => grows_trans (h.grows u) (h'.grows u)⟩

theorem later_mild {f : Nat → DN → DN} (h : Free ns) (hf : Mild ns f) : Later ns (ns.mapIdx f) where
  free := free_mapIdx h fun i d hd => ⟨(hf i d hd).1, fun hm => ((hf i d hd).2 hm).2⟩
  stays := fun i d hd hm =>
    have hx := hf i d (List.mem_of_getElem? hd)
    ⟨f i d, by simp [hd], hx.1, (hx.2 hm).1⟩
  head := fun u => headOf_mapIdx u ns f fun i d hd => mild_isHeadOf hf u i d hd
  grows := fun u => by rw [stylesIn_mapIdx u ns f fun i d hd => mild_styleIn hf u i d hd]; exact grows_refl _

theorem later_append (cs : List Compiled) (h : Free ns) (a c : Nat) : Later ns (appendTo cs ns a c) := by
  obtain ⟨ys, h1, h2, h3⟩ := appendTo_ext cs ns a c
  refine ⟨?_, by rw [h1]; exact stays_append _ _, fun u => by rw [h1, headOf_append h2], fun u => ?_⟩
  · unfold appendTo
    split
    · split
      · exact h
      · exact free_append h (by intro d hd _; simp at hd; subst hd; rfl)
    · exact h
  · rw [h1]
    rcases h3 u with h | ⟨x, hx, h⟩
    · rw [h]; exact grows_refl _
    · exact ⟨[x], h, by simp, by simpa using hx⟩

theorem later_flush (cs : List Compiled) : ∀ (ps : List Pend) (ns : List DN), Free ns →
    Later ns (ps.foldl (fun ns q => appendTo cs ns q.anchor q.comp) ns)
  | [], _, h => later_refl h
  | q :: ps, ns, h => by
    have h1 := later_append cs h q.anchor q.comp
    exact later_trans h1 (later_flush cs ps _ h1.free)

theorem mild_adopt (f : Nat → DN → Bool) (d' : Nat) (ns : List DN) : Mild ns fun i d => if f i d then { d with doc := d' } else d := by
  intro i d _; dsimp only; split <;> exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Every operation, on every page. -/
theorem later_step (cs : List Compiled) (s : St) (h : Free s.nodes) (op : Op) : Later s.nodes (step cs s op).nodes := by
  cases op with
  | mount t c body =>
    obtain ⟨xs, h1, h2⟩ := put_nodes cs (some s.mounts) (.inst c body) c t (s.nodes, s.pend)
    simp only [step, h1]
    exact ⟨free_append h (movable_free h2), stays_append _ _, headOf_append (movable_noHead h2), fun u => by
      rw [stylesIn_append, movable_styles h2, List.append_nil]; exact grows_refl _⟩
  | hydrate t c body =>
    refine later_mild h fun i d _ => ?_
    split
    · rename_i hf
      refine ⟨rfl, fun hm => ?_⟩
      simp [hm] at hf
    · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | destroy m => exact later_mild h (mild_reparent none fun _ d hd => topOf_movable h _ m d hd)
  | move i p =>
    simp only [step]
    split
    · exact later_refl h
    · have h1 : Later s.nodes (reparent (fun j d => j == i && movable d) (some p) s.nodes) :=
        later_mild h (mild_reparent _ fun _ d _ hf => by simp at hf; exact hf.2)
      exact later_trans h1 (later_mild h1.free (mild_adopt _ _ _))
  | remove i => exact later_mild h (mild_reparent _ fun _ d _ hf => by simp at hf; exact hf.2)
  | flush => exact later_flush cs _ _ h

/-- Every sequence of operations, on every page: nodes that are no elements stay in their place, a document keeps its `head`,
    and the style elements of each node stay, with new ones that are different from them and from each other. -/
theorem later_run (cs : List Compiled) : ∀ (ops : List Op) (s : St), Free s.nodes → Later s.nodes (run cs s ops).nodes
  | [], _, h => later_refl h
  | op :: ops, s, h => by
    have h1 := later_step cs s h op
    exact later_trans h1 (later_run cs ops (step cs s op) h1.free)

end SvelteStyle.Pkg17Styling10
