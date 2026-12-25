/-
  Annex D.5 (SvelteStatic), package 06-props-03: positions in the syntax trees. When the spans
  identify the identifiers, an identifier has one position, so that a node that contains it is one
  of its ancestors (`path_unique`). With it, "inside an argument of a call" is a statement about the
  ancestors of a reference (`InArgument`), which props.warn.referenced-locally-inspect needs for the
  callback of the `.with` form.
-/
import SvelteStatic.Pkg06Props03

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

variable {p : Prog} {f g : Frag} {n m : String} {s b : Span} {anc : List Es}

/-- The own identifier of a node. -/
def ownIdent : Es → List Span
  | .ident _ s => [s]
  | _ => []

theorem filterMap_nodesL (l : List Es) :
    (nodesL l).filterMap (fun | .ident _ s => some s | _ => none) = l.flatMap idents := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [nodesL, List.filterMap_append, ih, List.flatMap_cons]; rfl

theorem idents_eq (e : Es) : idents e = ownIdent e ++ (Es.children e).flatMap idents := by
  rw [← filterMap_nodesL, ← children_eq]
  unfold idents
  rw [nodes_eq, List.filterMap_cons]
  cases e <;> rfl

theorem mem_idents {e : Es} : s ∈ idents e ↔ ∃ n, Sub (.ident n s) e := by
  simp only [idents, List.mem_filterMap]
  constructor
  · rintro ⟨x, h1, h2⟩
    split at h2
    · cases h2; exact ⟨_, (Unified.mem_nodes_iff _ _).mp h1⟩
    · cases h2
  · rintro ⟨n, h⟩
    exact ⟨_, (Unified.mem_nodes_iff _ _).mpr h, rfl⟩

theorem flatMap_eq {α β : Type} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {a c : α}
    {x : β} (ha : a ∈ l) (hc : c ∈ l) (h1 : x ∈ g a) (h2 : x ∈ g c) : a = c :=
  flatMap_unique (h := id) (by rwa [List.map_id]) ha hc h1 h2

theorem children_nodup {e : Es} (h : (idents e).Nodup) : ((Es.children e).flatMap idents).Nodup := by
  rw [idents_eq] at h
  exact (List.nodup_append.mp h).2.1

theorem nodup_of_mem_flatMap {α β : Type} {g : α → List β} : ∀ {l : List α} {a : α},
    (l.flatMap g).Nodup → a ∈ l → (g a).Nodup
  | c :: l, a, h, ha => by
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (List.nodup_append.mp h).1
    · exact nodup_of_mem_flatMap (List.nodup_append.mp h).2.1 ha

/-- The path of a node below another starts at it. -/
theorem Under.path {e x : Es} {l m : List Es} (h : Under e l x m) :
    ∃ pre, x :: m = pre ++ e :: l := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @kid e y x anc anc' _ _ ih =>
    obtain ⟨pre, h⟩ := ih
    exact ⟨pre ++ [y], by rw [h]; simp⟩

/-- The node `a` is an element of the path `path` (a node and its ancestors) directly below its
    parent `C`. -/
def StepIn (path : List Es) (a C : Es) : Prop := ∃ pre post, path = pre ++ a :: C :: post

theorem path_unique_aux {e : Es} {l : List Es} (h : Under e l (.ident n s) anc) :
    (idents e).Nodup → ∀ {C a : Es}, Sub C e → a ∈ Es.children C → s ∈ idents a →
      StepIn (.ident n s :: anc) a C := by
  generalize hx : Es.ident n s = x at h
  induction h with
  | refl =>
    subst hx
    intro _ C a hC ha _
    cases hC with
    | refl => simp [Es.children] at ha
    | child hc _ => simp [Unified.children] at hc
  | @kid e y x l anc hy hu ih =>
    subst hx
    intro hnd C a hC ha hs
    have hcn := children_nodup hnd
    have hsy : s ∈ idents y := mem_idents.mpr ⟨n, hu.sub⟩
    cases hC with
    | refl =>
      obtain rfl := flatMap_eq hcn ha hy hs hsy
      obtain ⟨pre, h⟩ := Under.path hu
      exact ⟨pre, l, h⟩
    | child hc hC =>
      rw [children_eq] at hc
      rename_i c
      have hsc : s ∈ idents c := by
        obtain ⟨m, hm⟩ := mem_idents.mp hs
        refine mem_idents.mpr ⟨m, ?_⟩
        obtain ⟨_, h1⟩ := under_of_sub hC []
        obtain ⟨_, h2⟩ := under_of_sub hm (C :: _)
        exact (h1.trans (.kid ha h2)).sub
      obtain rfl := flatMap_eq hcn hc hy hsc hsy
      exact ih rfl (nodup_of_mem_flatMap hcn hy) hC ha hs

/-- **An identifier has one position** (sec-source-positions): if the identifier at the span `s`
    occurs with the ancestors `anc`, and some node `C` of the program has a child `a` that contains an
    identifier at `s`, then `C` is an ancestor of the occurrence, and `a` is the child on the way to
    it. -/
theorem path_unique (hnd : (p.frags.flatMap (fun f => idents f.root)).Nodup)
    (h : Occ p f (.ident n s) anc) {C a : Es} {anc' : List Es} (hC : Occ p g C anc')
    (ha : a ∈ Es.children C) (hs : Sub (.ident m s) a) : StepIn (.ident n s :: anc) a C := by
  have hsf : s ∈ idents f.root := mem_idents.mpr ⟨n, h.2.sub⟩
  have hsg : s ∈ idents g.root := by
    obtain ⟨_, h2⟩ := under_of_sub hs (C :: anc')
    exact mem_idents.mpr ⟨m, (hC.2.trans (.kid ha h2)).sub⟩
  obtain rfl := flatMap_eq hnd h.1 hC.1 hsf hsg
  exact path_unique_aux h.2 (nodup_of_mem_flatMap (g := fun f : Frag => idents f.root) hnd h.1)
    hC.2.sub ha (mem_idents.mpr ⟨m, hs⟩)

/-- The nodes of a path are occurrences of the program, each with the rest of the path as its
    ancestors. -/
theorem occ_of_path {e x : Es} {l m : List Es} (h : Under e l x m) : ∀ {pre post : List Es} {C : Es},
    x :: m = pre ++ C :: post → post.length ≥ l.length → Under e l C post ∧ (pre = [] ∨ Under C post x m) := by
  induction h with
  | @refl e l =>
    intro pre post C h hl
    cases pre with
    | nil => cases h; exact ⟨.refl _ _, .inl rfl⟩
    | cons q pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := congrArg List.length h.2
      simp at this; omega
  | @kid e y x l m hy hu ih =>
    intro pre post C h hl
    rcases Nat.lt_or_ge post.length (e :: l).length with h1 | h1
    · obtain ⟨q, hq⟩ := Under.path hu
      rw [h] at hq
      have hlen : post.length = l.length := by simp at h1; omega
      have h2 : pre ++ [C] ++ post = q ++ [y, e] ++ l := by simpa using hq
      have h3 := List.append_inj' h2 hlen
      have h4 : pre ++ [C] = (q ++ [y]) ++ [e] := by simpa using h3.1
      have h5 := List.append_inj' h4 rfl
      obtain ⟨h6, h7⟩ := h5
      cases h7
      obtain rfl := h3.2
      exact ⟨.refl _ _, .inr (.kid hy hu)⟩
    · obtain ⟨h2, h3⟩ := ih h h1
      exact ⟨.kid hy h2, h3⟩

/-- **A reference is inside an argument of a rune call `$derived(...)` or `$inspect(...)`**, said of
    its ancestors (props.warn.referenced-locally): one of the nodes of `path`, the reference itself or
    an ancestor, is an argument of such a call and has the call as its parent. -/
def InArgument (p : Prog) (path : List Es) : Prop :=
  ∃ a n s args o sp, (n = "$derived" ∨ n = "$inspect") ∧ p.runeAt s = true ∧ a ∈ args ∧
    StepIn path a (.call (.ident n s) args o sp)

theorem stepIn_occ (h : Occ p f (.ident n s) anc) {a C : Es}
    (hs : StepIn (.ident n s :: anc) a C) :
    (∃ anc', Occ p f C anc') ∧ Sub (.ident n s) a := by
  obtain ⟨pre, post, hp⟩ := hs
  constructor
  · exact ⟨post, h.1, (occ_of_path h.2 (pre := pre ++ [a]) (post := post) (C := C)
      (by simpa using hp) (by simp)).1⟩
  · rcases (occ_of_path h.2 (pre := pre) (post := C :: post) (C := a) hp (by simp)).2 with h1 | h1
    · subst h1; cases hp; exact .refl _
    · exact h1.sub

/-- The two forms of "inside an argument of `$derived` or `$inspect`" agree
    (props.warn.referenced-locally): the search of `check` finds exactly the calls among the ancestors
    of the reference. -/
theorem inArgument_iff (hnd : (p.frags.flatMap (fun f => idents f.root)).Nodup)
    (h : Occ p f (.ident n s) anc) :
    InTrackedArgument p s ↔ InArgument p (.ident n s :: anc) := by
  constructor
  · rintro ⟨g, k, s', args, o, cs, anc', a, m, hk, hr, hocc, ha, hs⟩
    exact ⟨a, k, s', args, o, cs, hk, hr, ha,
      path_unique hnd h hocc (by simp [Es.children, ha]) hs⟩
  · rintro ⟨a, k, s', args, o, cs, hk, hr, ha, hst⟩
    obtain ⟨⟨anc', hocc⟩, hs⟩ := stepIn_occ h hst
    exact ⟨f, k, s', args, o, cs, anc', a, n, hk, hr, hocc, ha, hs⟩

end SvelteStatic.Pkg06Props03
