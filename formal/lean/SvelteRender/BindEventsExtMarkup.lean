/-
  Annex D.6 (SvelteRender), bindings and events, extended: the parts of chapter 02 that the
  rendering model approximates (sec-whitespace, sec-namespaces, sec-spread-attributes) and the
  spread event handlers of chapter 12 (sec-applyspreadeventhandler).

  * White space: CleanFragmentNodes (sec-cleanfragmentnodes) exactly, steps 1 to 8, over a
    fragment whose nodes are text nodes, expression tags, other rendered nodes (elements, blocks,
    components, tags), comments and the nodes that do not render in place. In step 5, `p` is the
    previous node of `nodes` with the value that step 5 has already given it (a text node that step
    5 emptied counts with the empty value), as the reference reads it. Theorems: the code points
    that are not white space and the other nodes are kept, in order (`clean_sig`); after white
    space processing the first node is not a text node that starts with white space
    (`clean_head`); no removable single space is left (`clean_removable`); white space between two
    rendered nodes that are neither text nor expression tags is one space (`collapse_between`);
    white space next to an expression tag is kept (`expr_neighbours_kept`).
  * Namespaces: ChildNamespace, InferFragmentNamespace and ElementNamespace
    (sec-childnamespace, sec-inferfragmentnamespace, sec-elementnamespace) over the classification
    of the element names (sec-namespace-classification). Theorems: `infer_svg` (ns.root-inferred),
    `infer_html` (ns.root-inferred), `infer_inherited` (ns.option), `ns_svg_root_element`,
    `ns_nested_foreign`, `ns_foreign_object`.
  * Spread attributes: steps 1 to 3 of ApplySpreadAttributes (sec-applyspreadattributes) with the
    object semantics of property assignment (an object is a list of keys in insertion order; the
    reordering of array-index keys by ECMA-262 OrdinaryOwnPropertyKeys, which step 2.a observes
    through object spread, is not modelled); `merge_last` (attr.spread.merge), `merge_removed`
    (attr.spread.removed); and the action of step 6 for a key (`spreadAction`):
    `action_skipped` (attr.spread.skipped), `action_event` (event.spread.handler,
    event.spread.other-case, attr.runtime.event-not-attribute).
  * Spread event handlers of types that are not delegated (sec-applyspreadeventhandler): after any
    sequence of values, one managed listener exactly while the value is neither undefined nor null
    (`seh_invariant`, event.spread.update), so an event calls the handler at most once and calls
    nothing for a nullish value; the reading of the reference implementation, which tests
    truthiness in step 3, attaches two listeners after `0` and a function (`seh_ref_twice`).

  JavaScript is not formalized: values are of a type `V` with the oracle `SOracle`. See
  spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-ext.
-/

namespace SvelteRender.BindEventsExt.Markup

/-! ## White space -/

/-- White space for white space processing (sec-whitespace): U+0020, U+0009, U+000D, U+000A;
    U+00A0 is not white space (markup.whitespace.nbsp). -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- A node of a fragment for CleanFragmentNodes (sec-cleanfragmentnodes): a text node with its
    value, an expression tag, another node that renders in place (an element, block, component or
    tag, told apart by a number), a comment, or a node that does not render in place (step 1). -/
inductive WNode where
  | text (s : List Char)
  | expr
  | other (k : Nat)
  | comment
  | hidden
  deriving DecidableEq, Repr

/-- The context of a fragment (sec-whitespace, sec-cleanfragmentnodes): whether white space
    processing is preserved (`preserveWhitespace`, or inside `pre` or `textarea`), the compile
    option `preserveComments`, whether single spaces are removable (step 4), and whether the
    parent is a `pre` element (step 7). -/
structure WCtx where
  preserved : Bool
  preserveComments : Bool
  removable : Bool
  parentPre : Bool
  deriving DecidableEq, Repr

/-- Step 1 of CleanFragmentNodes. -/
def step1 (c : WCtx) (ns : List WNode) : List WNode :=
  ns.filter fun n => match n with
    | .comment => c.preserveComments
    | .hidden => false
    | _ => true

/-- A text node that consists only of white space (step 3). -/
def wsOnly : WNode → Bool
  | .text s => s.all isWs
  | _ => false

/-- The value without its white space at the start (step 3). -/
def trimStart (s : List Char) : List Char := s.dropWhile isWs

/-- The value without its white space at the end (step 3). -/
def trimEnd : List Char → List Char
  | [] => []
  | c :: cs => if trimEnd cs = [] && isWs c then [] else c :: trimEnd cs

/-- The start of step 3: the white-space-only text nodes at the start are removed, then the white
    space at the start of the first node if it is a text node. -/
def trimLead (ns : List WNode) : List WNode :=
  match ns.dropWhile wsOnly with
  | .text s :: rest => .text (trimStart s) :: rest
  | l => l

/-- The end of step 3, from the end of the nodes. -/
def trimTrail : List WNode → List WNode
  | [] => []
  | n :: rest =>
    if trimTrail rest = [] then
      (if wsOnly n then [] else match n with
        | .text s => [.text (trimEnd s)]
        | n => [n])
    else n :: trimTrail rest

/-- Whether a value starts with white space. -/
def startsWs : List Char → Bool
  | c :: _ => isWs c
  | [] => false

/-- Whether a value ends with white space. -/
def endsWs : List Char → Bool
  | [] => false
  | [c] => isWs c
  | _ :: cs => endsWs cs

/-- Whether a neighbour is an expression tag (step 5). -/
def isExpr : Option WNode → Bool
  | some .expr => true
  | _ => false

/-- Whether the previous node is a text node whose value ends with white space (step 5.a). -/
def textEndsWs : Option WNode → Bool
  | some (.text s) => endsWs s
  | _ => false

/-- Step 5.a. -/
def fixStart (p : Option WNode) (s : List Char) : List Char :=
  if isExpr p || !startsWs s then s
  else if textEndsWs p then trimStart s else ' ' :: trimStart s

/-- Step 5.b. -/
def fixEnd (n : Option WNode) (s : List Char) : List Char :=
  if isExpr n || !endsWs s then s else trimEnd s ++ [' ']

/-- Step 5.c: whether the text node is kept. -/
def keepText (removable : Bool) (s : List Char) : Bool := !(s == [] || (removable && s == [' ']))

/-- Step 5, with the previous node as step 5 left it. -/
def step5 (removable : Bool) : Option WNode → List WNode → List WNode
  | _, [] => []
  | p, .text s :: rest =>
    let s' := fixEnd rest.head? (fixStart p s)
    (if keepText removable s' then [.text s'] else []) ++ step5 removable (some (.text s')) rest
  | _, n :: rest => n :: step5 removable (some n) rest

/-- Whether a value starts with a line feed, optionally preceded by U+000D
    (sec-cleanfragmentnodes step 7, markup.whitespace.pre-newline). -/
def startsNl : List Char → Bool
  | '\n' :: _ => true
  | '\r' :: '\n' :: _ => true
  | _ => false

/-- A value without the line feed (optionally preceded by U+000D) at its start
    (sec-cleanfragmentnodes step 7, markup.whitespace.pre-newline). -/
def stripNl : List Char → List Char
  | '\n' :: r => r
  | '\r' :: '\n' :: r => r
  | s => s

/-- Step 7 (sec-cleanfragmentnodes, markup.whitespace.pre-newline): when the parent is a `pre`
    element and the first node is a text node whose value starts with a line feed (optionally
    preceded by U+000D), that line feed is removed from the value, and the node is removed when
    its value is then empty. -/
def step7 (c : WCtx) (ns : List WNode) : List WNode :=
  match ns with
  | .text s :: rest =>
    if c.parentPre && startsNl s then
      (if stripNl s = [] then rest else .text (stripNl s) :: rest)
    else ns
  | _ => ns

/-- CleanFragmentNodes (sec-cleanfragmentnodes). -/
def clean (c : WCtx) (ns : List WNode) : List WNode :=
  if c.preserved then step7 c (step1 c ns)
  else step5 c.removable none (trimTrail (trimLead (step1 c ns)))

/-- What white space processing must keep of a node: the code points of a text node that are not
    white space, and any other node. -/
def sig : WNode → List (Sum Char WNode)
  | .text s => (s.filter (fun c => !isWs c)).map Sum.inl
  | n => [Sum.inr n]

theorem filter_trimStart (s : List Char) :
    (trimStart s).filter (fun c => !isWs c) = s.filter (fun c => !isWs c) := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    unfold trimStart at *
    by_cases h : isWs c = true
    · simp [h, ih]
    · simp [h]

theorem filter_trimEnd (s : List Char) :
    (trimEnd s).filter (fun c => !isWs c) = s.filter (fun c => !isWs c) := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    simp only [trimEnd]
    by_cases h : (trimEnd cs = [] && isWs c) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [h.1, h.2, decide_true, Bool.and_self, ite_true, List.filter_nil,
        List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← ih, h.1]; rfl
    · have h' : (decide (trimEnd cs = []) && isWs c) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]

theorem all_ws_filter (s : List Char) (h : s.all isWs = true) :
    s.filter (fun c => !isWs c) = [] := by
  simp only [List.all_eq_true] at h
  simp only [List.filter_eq_nil_iff, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro c hc; simp [h c hc]

theorem sig_wsOnly (n : WNode) (h : wsOnly n = true) : sig n = [] := by
  cases n with
  | text s => simp [sig, all_ws_filter s h]
  | _ => simp [wsOnly] at h

theorem filter_fixStart (p : Option WNode) (s : List Char) :
    (fixStart p s).filter (fun c => !isWs c) = s.filter (fun c => !isWs c) := by
  unfold fixStart
  split
  · rfl
  · split
    · exact filter_trimStart s
    · rw [List.filter_cons, show isWs ' ' = true from rfl]
      exact filter_trimStart s

theorem filter_fixEnd (n : Option WNode) (s : List Char) :
    (fixEnd n s).filter (fun c => !isWs c) = s.filter (fun c => !isWs c) := by
  unfold fixEnd
  split
  · rfl
  · rw [List.filter_append, filter_trimEnd,
      show ([' '] : List Char).filter (fun c => !isWs c) = [] from rfl, List.append_nil]

theorem step5_sig (r : Bool) : ∀ (p : Option WNode) (ns : List WNode),
    (step5 r p ns).flatMap sig = ns.flatMap sig
  | _, [] => rfl
  | p, .text s :: rest => by
    simp only [step5, List.flatMap_append, List.flatMap_cons]
    rw [step5_sig r _ rest]
    have hf : (fixEnd rest.head? (fixStart p s)).filter (fun c => !isWs c) =
        s.filter (fun c => !isWs c) := by rw [filter_fixEnd, filter_fixStart]
    split
    · simp [sig, hf]
    · rename_i hk
      simp only [keepText, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true] at hk
      have : s.filter (fun c => !isWs c) = [] := by
        rw [← hf]
        rcases hk with h | ⟨_, h⟩ <;> rw [h] <;> rfl
      simp [sig, this]
  | p, .expr :: rest => by simp [step5, step5_sig r _ rest]
  | p, .other k :: rest => by simp [step5, step5_sig r _ rest]
  | p, .comment :: rest => by simp [step5, step5_sig r _ rest]
  | p, .hidden :: rest => by simp [step5, step5_sig r _ rest]

theorem dropWhile_sig (ns : List WNode) : (ns.dropWhile wsOnly).flatMap sig = ns.flatMap sig := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : wsOnly n = true
    · simp [h, ih, sig_wsOnly n h]
    · simp [h]

theorem trimLead_sig (ns : List WNode) : (trimLead ns).flatMap sig = ns.flatMap sig := by
  unfold trimLead
  rw [← dropWhile_sig ns]
  split
  · rename_i s rest h
    rw [h]; simp [sig, filter_trimStart]
  · rfl

theorem trimTrail_sig : ∀ ns : List WNode, (trimTrail ns).flatMap sig = ns.flatMap sig
  | [] => rfl
  | n :: rest => by
    have ih := trimTrail_sig rest
    simp only [trimTrail]
    split
    · rename_i h0
      rw [h0] at ih
      have hr : rest.flatMap sig = [] := by rw [← ih]; rfl
      split
      · rename_i hw
        simp [List.flatMap_cons, hr, sig_wsOnly n hw]
      · split <;> simp [sig, List.flatMap_cons, hr, filter_trimEnd]
    · simp [List.flatMap_cons, ih]

theorem step7_sig (c : WCtx) (ns : List WNode) : (step7 c ns).flatMap sig = ns.flatMap sig := by
  unfold step7
  split
  · rename_i s rest
    split
    · have hs : (s.filter (fun c => !isWs c)) = (stripNl s).filter (fun c => !isWs c) := by
        unfold stripNl
        split <;> simp [isWs]
      split
      · rename_i he
        rw [he] at hs
        simp [sig, hs]
      · simp [sig, hs]
    · rfl
  · rfl

/-- **White space processing changes only white space** (markup.whitespace.nbsp,
    markup.whitespace.interior, markup.whitespace.server): CleanFragmentNodes keeps every code
    point that is not white space (U+00A0 included) and every node other than a text node, in
    order; it only removes or collapses white space, removes comments (unless they are preserved)
    and the nodes that do not render in place. -/
theorem clean_sig (c : WCtx) (ns : List WNode) :
    (clean c ns).flatMap sig = (step1 c ns).flatMap sig := by
  unfold clean
  split
  · exact step7_sig c _
  · rw [step5_sig, trimTrail_sig, trimLead_sig]

/-- A node list whose first node, if it is a text node, starts with a code point that is not white
    space. -/
def HeadOk (ns : List WNode) : Prop :=
  ∀ s rest, ns = .text s :: rest → ∃ c cs, s = c :: cs ∧ isWs c = false

theorem dropWhile_head {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (r : List α),
    l.dropWhile p = x :: r → p x = false
  | [], _, _, h => by simp at h
  | a :: l, x, r, h => by
    by_cases ha : p a = true
    · simp only [List.dropWhile_cons, ha, ite_true] at h
      exact dropWhile_head p l x r h
    · simp only [List.dropWhile_cons, ha, Bool.false_eq_true, ite_false, List.cons.injEq] at h
      rw [← h.1]; simpa using ha

theorem dropWhile_nil {α : Type} (p : α → Bool) : ∀ (l : List α), l.dropWhile p = [] → ∀ x ∈ l, p x = true
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    by_cases ha : p a = true
    · simp only [List.dropWhile_cons, ha, ite_true] at h
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx; exact ha
      · exact dropWhile_nil p l h x hx
    · simp [ha] at h

theorem dropWhile_all_nil {α : Type} (p : α → Bool) : ∀ (l : List α), (∀ x ∈ l, p x = true) →
    l.dropWhile p = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.dropWhile_cons, h a (List.mem_cons_self ..), ite_true]
    exact dropWhile_all_nil p l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem trimLead_head (ns : List WNode) : HeadOk (trimLead ns) := by
  intro s rest h
  unfold trimLead at h
  split at h
  · rename_i s0 rest0 hd
    simp only [List.cons.injEq, WNode.text.injEq] at h
    obtain ⟨hs, _⟩ := h
    subst hs
    have hn : wsOnly (.text s0) = false := dropWhile_head wsOnly ns _ _ hd
    simp only [wsOnly, List.all_eq_false] at hn
    obtain ⟨x, hx, hxw⟩ := hn
    cases ht : trimStart s0 with
    | nil =>
      unfold trimStart at ht
      have := dropWhile_nil isWs s0 ht x hx
      simp_all
    | cons c cs =>
      refine ⟨c, cs, rfl, ?_⟩
      unfold trimStart at ht
      exact dropWhile_head isWs s0 c cs ht
  · rename_i hnot
    exact (hnot s rest h).elim

theorem trimEnd_cons (c : Char) (cs : List Char) (h : isWs c = false) :
    trimEnd (c :: cs) = c :: trimEnd cs := by
  simp [trimEnd, h]

theorem trimTrail_head (ns : List WNode) (h : HeadOk ns) : HeadOk (trimTrail ns) := by
  intro s rest hr
  cases ns with
  | nil => simp [trimTrail] at hr
  | cons n tl =>
    simp only [trimTrail] at hr
    split at hr
    · split at hr
      · simp at hr
      · split at hr
        · rename_i s0 hw
          simp only [List.cons.injEq, WNode.text.injEq] at hr
          obtain ⟨c, cs, hs, hc⟩ := h s0 tl rfl
          subst hs
          refine ⟨c, trimEnd cs, ?_, hc⟩
          rw [← hr.1, trimEnd_cons c cs hc]
        · rename_i n' hnt
          simp only [List.cons.injEq] at hr
          exact absurd hr.1 (hnt s)
    · simp only [List.cons.injEq] at hr
      obtain ⟨hn, _⟩ := hr
      subst hn
      exact h s tl rfl

theorem startsWs_false (c : Char) (cs : List Char) (h : isWs c = false) : startsWs (c :: cs) = false := by
  simp [startsWs, h]

/-- **The start of a fragment is trimmed** (markup.whitespace.trim-edges): unless white space is
    preserved, the first node that CleanFragmentNodes returns is not a text node that starts with
    white space. -/
theorem clean_head (c : WCtx) (hp : c.preserved = false) (ns : List WNode) (s : List Char)
    (rest : List WNode) (h : clean c ns = .text s :: rest) : ∃ x xs, s = x :: xs ∧ isWs x = false := by
  unfold clean at h
  simp only [hp, Bool.false_eq_true, ite_false] at h
  have hk := trimTrail_head _ (trimLead_head (step1 c ns))
  generalize trimTrail (trimLead (step1 c ns)) = L at h hk
  cases L with
  | nil => simp [step5] at h
  | cons n tl =>
    cases n with
    | text s0 =>
      obtain ⟨x, xs, hs, hx⟩ := hk s0 tl rfl
      subst hs
      have hfs : fixStart none (x :: xs) = x :: xs := by simp [fixStart, startsWs, hx]
      have hfe : ∃ ys, fixEnd tl.head? (x :: xs) = x :: ys := by
        unfold fixEnd
        split
        · exact ⟨xs, rfl⟩
        · exact ⟨trimEnd xs ++ [' '], by rw [trimEnd_cons x xs hx]; rfl⟩
      obtain ⟨ys, hys⟩ := hfe
      simp only [step5, hfs, hys] at h
      have hkeep : keepText c.removable (x :: ys) = true := by
        simp only [keepText, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
          reduceCtorEq, not_false_eq_true, true_and, Bool.and_eq_false_imp, beq_eq_false_iff_ne]
        intro _ he
        simp only [List.cons.injEq] at he
        rw [he.1] at hx; simp [isWs] at hx
      simp only [hkeep, ite_true, List.singleton_append, List.cons.injEq, WNode.text.injEq] at h
      exact ⟨x, ys, h.1.symm, hx⟩
    | expr => simp [step5] at h
    | other k => simp [step5] at h
    | comment => simp [step5] at h
    | hidden => simp [step5] at h

theorem step5_no_space : ∀ (p : Option WNode) (ns : List WNode), .text [' '] ∉ step5 true p ns
  | _, [] => by simp [step5]
  | p, .text s :: rest => by
    simp only [step5, List.mem_append, not_or]
    refine ⟨?_, step5_no_space _ rest⟩
    split
    · rename_i hk
      simp only [List.mem_singleton, WNode.text.injEq]
      intro h; rw [← h] at hk; simp [keepText] at hk
    · simp
  | p, .expr :: rest => by simp [step5, step5_no_space _ rest]
  | p, .other k :: rest => by simp [step5, step5_no_space _ rest]
  | p, .comment :: rest => by simp [step5, step5_no_space _ rest]
  | p, .hidden :: rest => by simp [step5, step5_no_space _ rest]

/-- **Removable single spaces are removed** (markup.whitespace.removable): unless white space is
    preserved, when single spaces are removable (the parent is `select`, `datalist`, `table`,
    `tbody`, `thead`, `tfoot`, `tr` or `colgroup`, or the fragment is in the SVG namespace outside
    a `text` element), no text node that is a single space is left. -/
theorem clean_removable (c : WCtx) (hp : c.preserved = false) (hr : c.removable = true)
    (ns : List WNode) : .text [' '] ∉ clean c ns := by
  unfold clean
  simp only [hp, hr, Bool.false_eq_true, ite_false]
  exact step5_no_space none _

/-- **White space between two other nodes is one space** (markup.whitespace.collapse-between,
    markup.whitespace.removable, markup.whitespace.svg-text): a non-empty white-space-only text node
    between two nodes that are neither text nodes nor expression tags becomes a single space,
    which is removed when single spaces are removable. -/
theorem collapse_between (r : Bool) (k k' : Nat) (s : List Char) (hs : s ≠ []) (hw : s.all isWs = true)
    (rest : List WNode) :
    step5 r (some (.other k)) (.text s :: .other k' :: rest) =
      (if r then [] else [.text [' ']]) ++ .other k' :: step5 r (some (.other k')) rest := by
  have hst : startsWs s = true := by
    cases s with
    | nil => exact absurd rfl hs
    | cons c cs => simp only [List.all_cons, Bool.and_eq_true] at hw; simp [startsWs, hw.1]
  have htr : trimStart s = [] := by
    unfold trimStart
    apply dropWhile_all_nil
    simpa [List.all_eq_true] using hw
  have h1 : fixStart (some (.other k)) s = [' '] := by
    simp [fixStart, isExpr, hst, textEndsWs, htr]
  have h2 : fixEnd (some (.other k')) [' '] = [' '] := by
    simp [fixEnd, isExpr, endsWs, isWs, trimEnd]
  simp only [step5, List.head?_cons, h1, h2]
  cases r <;> simp [keepText]

/-- **White space next to an expression tag is kept** (markup.whitespace.interior): a text node
    between two expression tags keeps its value, including its white space. -/
theorem expr_neighbours_kept (r : Bool) (s : List Char) (rest : List WNode) :
    step5 r (some .expr) (.text s :: .expr :: rest) =
      (if keepText r s then [.text s] else []) ++ .expr :: step5 r (some .expr) rest := by
  simp [step5, fixStart, fixEnd, isExpr]

/-! ## Namespaces -/

/-- The three namespaces (sec-namespaces). -/
inductive Ns where
  | html
  | svg
  | mathml
  deriving DecidableEq, Repr

/-- The SVG element names (sec-namespaces). -/
def svgNames : List String :=
  ["altGlyph", "altGlyphDef", "altGlyphItem", "animate", "animateColor", "animateMotion",
   "animateTransform", "circle", "clipPath", "color-profile", "cursor", "defs", "desc", "discard",
   "ellipse", "feBlend", "feColorMatrix", "feComponentTransfer", "feComposite", "feConvolveMatrix",
   "feDiffuseLighting", "feDisplacementMap", "feDistantLight", "feDropShadow", "feFlood", "feFuncA",
   "feFuncB", "feFuncG", "feFuncR", "feGaussianBlur", "feImage", "feMerge", "feMergeNode",
   "feMorphology", "feOffset", "fePointLight", "feSpecularLighting", "feSpotLight", "feTile",
   "feTurbulence", "filter", "font", "font-face", "font-face-format", "font-face-name",
   "font-face-src", "font-face-uri", "foreignObject", "g", "glyph", "glyphRef", "hatch", "hatchpath",
   "hkern", "image", "line", "linearGradient", "marker", "mask", "mesh", "meshgradient", "meshpatch",
   "meshrow", "metadata", "missing-glyph", "mpath", "path", "pattern", "polygon", "polyline",
   "radialGradient", "rect", "set", "solidcolor", "stop", "svg", "switch", "symbol", "text",
   "textPath", "tref", "tspan", "unknown", "use", "view", "vkern"]

/-- The MathML element names (sec-namespaces). -/
def mathNames : List String :=
  ["annotation", "annotation-xml", "maction", "math", "merror", "mfrac", "mi", "mmultiscripts", "mn",
   "mo", "mover", "mpadded", "mphantom", "mprescripts", "mroot", "mrow", "ms", "mspace", "msqrt",
   "mstyle", "msub", "msubsup", "msup", "mtable", "mtd", "mtext", "mtr", "munder", "munderover",
   "semantics"]

/-- The classification of a regular element (sec-namespace-classification): IsSvgElement,
    IsMathMLElement or neither. -/
inductive Cls where
  | svg
  | mathml
  | html
  deriving DecidableEq, Repr

/-- The classification by the tag name alone (ns.svg-names, ns.mathml-names); the rules for `a` and
    `title` (ns.svg-a-title, ns.svg-a-children) are not modelled. -/
def clsOfName (name : String) : Cls :=
  if svgNames.contains name then .svg else if mathNames.contains name then .mathml else .html

/-- What the walk of step 2.b of InferFragmentNamespace reaches inside a block: a regular element
    (or `svelte:element`, classified as neither), a text node, or another node. -/
inductive Leaf where
  | elem (cls : Cls)
  | text (s : List Char)
  | other
  deriving DecidableEq, Repr

/-- A node of a fragment for InferFragmentNamespace: a regular element with its tag name and
    classification, an `if`, `each`, `await` or `key` block given by the leaves that the walk
    reaches in it in document order (it descends into blocks but not into elements), a text node,
    or another node. -/
inductive NNode where
  | elem (name : String) (cls : Cls)
  | block (leaves : List Leaf)
  | text (s : List Char)
  | other
  deriving DecidableEq, Repr

/-- The parent of a fragment: a regular element (or `svelte:element`) with its tag name and
    classification, the component root or another parent of step 2 (a component, `svelte:component`,
    `svelte:fragment`, a snippet block or a slot element), or a block (step 3). -/
inductive Parent where
  | regular (name : String) (cls : Cls)
  | rootLike
  | block
  deriving DecidableEq, Repr

/-- ChildNamespace (sec-childnamespace). -/
def childNs (name : String) (cls : Cls) : Ns :=
  if name == "foreignObject" then .html
  else match cls with
    | .svg => .svg
    | .mathml => .mathml
    | .html => .html

/-- The state of the walk of step 2.b: keep, maybe-HTML, or a namespace. -/
inductive WSt where
  | keep
  | maybeHtml
  | ns (n : Ns)
  deriving DecidableEq, Repr

/-- ECMAScript WhiteSpace and LineTerminator code points, which `String.prototype.trim` removes. -/
def isEsWs (c : Char) : Bool :=
  c == '\t' || c == '\n' || c.toNat == 0x0B || c.toNat == 0x0C || c == '\r' || c == ' ' || c.toNat == 0xA0 ||
  c.toNat == 0x1680 || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x2028 || c.toNat == 0x2029 ||
  c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x3000 || c.toNat == 0xFEFF

/-- One step of the walk of step 2.b on a leaf. -/
def walkLeaf : WSt → Leaf → WSt
  | .ns .html, _ => .ns .html
  | _, .elem .html => .ns .html
  | s, .elem .svg => if s == .keep then .ns .svg else s
  | s, .elem .mathml => if s == .keep then .ns .mathml else s
  | s, .text t => if t.any (fun c => !isEsWs c) then .maybeHtml else s
  | s, .other => s

/-- The leaves that the walk reaches for a node of the fragment. -/
def leavesOf : NNode → List Leaf
  | .elem _ c => [.elem c]
  | .block ls => ls
  | .text s => [.text s]
  | .other => [.other]

/-- The walk of step 2.b over the nodes (stopping at HTML is the absorbing state). -/
def walk (nodes : List NNode) : WSt := (nodes.flatMap leavesOf).foldl walkLeaf .keep

/-- Steps 3 to 5 of InferFragmentNamespace. -/
def inferTop (inh : Ns) : Option Ns → List NNode → Ns
  | none, [] => inh
  | some r, [] => r
  | r, .elem _ .mathml :: ns =>
    inferTop inh (if r == none || r == some .mathml then some .mathml else some .html) ns
  | r, .elem _ .svg :: ns =>
    inferTop inh (if r == none || r == some .svg then some .svg else some .html) ns
  | _, .elem _ .html :: _ => .html
  | r, _ :: ns => inferTop inh r ns

/-- InferFragmentNamespace (sec-inferfragmentnamespace). -/
def inferNs (inh : Ns) (parent : Parent) (nodes : List NNode) : Ns :=
  match parent with
  | .regular name cls => childNs name cls
  | .rootLike =>
    match walk nodes with
    | .ns n => n
    | _ => inferTop inh none nodes
  | .block => inferTop inh none nodes

/-- ElementNamespace (sec-elementnamespace): `encl` says whether the element has an enclosing
    regular element in its component, `anno` whether the nearest one is an `annotation-xml` element. -/
def elementNs (name : String) (fragNs : Ns) (encl : Bool) (anno : Bool := false) : Ns :=
  if fragNs == .html || !encl then
    (if name == "svg" then .svg else if name == "math" then .mathml else fragNs)
  else if name == "svg" && anno then .svg else fragNs

theorem walkLeaf_html (l : Leaf) : walkLeaf (.ns .html) l = .ns .html := by
  cases l <;> rfl

theorem foldl_html (ls : List Leaf) : ls.foldl walkLeaf (.ns .html) = .ns .html := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [List.foldl_cons, walkLeaf_html, ih]

/-- **A fragment with an element that is neither SVG nor MathML is HTML** (ns.root-inferred): for
    the component root (and the other parents of step 2), a regular element that is neither an
    SVG nor a MathML element, anywhere among the nodes, makes the fragment HTML. -/
theorem infer_html (inh : Ns) (nodes : List NNode) (name : String) (h : .elem name .html ∈ nodes) :
    inferNs inh .rootLike nodes = .html := by
  have hw : walk nodes = .ns .html := by
    unfold walk
    have hm : Leaf.elem .html ∈ nodes.flatMap leavesOf :=
      List.mem_flatMap.mpr ⟨_, h, by simp [leavesOf]⟩
    obtain ⟨pre, post, hs⟩ := List.append_of_mem hm
    rw [hs, List.foldl_append, List.foldl_cons]
    have : walkLeaf (pre.foldl walkLeaf .keep) (.elem .html) = .ns .html := by
      generalize pre.foldl walkLeaf .keep = s
      cases s with
      | keep => rfl
      | maybeHtml => rfl
      | ns n => cases n <;> rfl
    rw [this, foldl_html]
  simp [inferNs, hw]

/-- The leaves of an SVG fragment: SVG elements, white space and other nodes. -/
def SvgLeaf : Leaf → Prop
  | .elem c => c = .svg
  | .text s => s.all isEsWs = true
  | .other => True

theorem foldl_svg_keep (ls : List Leaf) (h : ∀ l ∈ ls, SvgLeaf l) :
    ls.foldl walkLeaf .keep = .keep ∨ ls.foldl walkLeaf .keep = .ns .svg := by
  have : ∀ (ls : List Leaf) (s : WSt), (s = .keep ∨ s = .ns .svg) → (∀ l ∈ ls, SvgLeaf l) →
      (ls.foldl walkLeaf s = .keep ∨ ls.foldl walkLeaf s = .ns .svg) ∧
        (s = .ns .svg → ls.foldl walkLeaf s = .ns .svg) ∧
        ((∃ l ∈ ls, l = .elem .svg) → ls.foldl walkLeaf s = .ns .svg) := by
    intro ls
    induction ls with
    | nil => intro s hs _; simp_all
    | cons l ls ih =>
      intro s hs hl
      have hl1 := hl l (List.mem_cons_self ..)
      have hl' : ∀ l ∈ ls, SvgLeaf l := fun l h => hl l (List.mem_cons_of_mem _ h)
      cases l with
      | elem c =>
        simp only [SvgLeaf] at hl1; subst hl1
        have hs' : walkLeaf s (.elem .svg) = .ns .svg := by rcases hs with h | h <;> subst h <;> rfl
        simp only [List.foldl_cons, hs']
        have := ih (.ns .svg) (Or.inr rfl) hl'
        exact ⟨this.1, fun _ => this.2.1 rfl, fun _ => this.2.1 rfl⟩
      | text t =>
        simp only [SvgLeaf] at hl1
        have hnot : t.any (fun c => !isEsWs c) = false := by
          simp only [List.all_eq_true] at hl1
          simp only [List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
          intro c hc; exact hl1 c hc
        have hs' : walkLeaf s (.text t) = s := by
          rcases hs with h | h <;> subst h <;> simp [walkLeaf, hnot]
        simp only [List.foldl_cons, hs']
        have := ih s hs hl'
        refine ⟨this.1, this.2.1, ?_⟩
        rintro ⟨l, hm, he⟩
        simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · subst hm; simp at he
        · exact this.2.2 ⟨l, hm, he⟩
      | other =>
        have hs' : walkLeaf s .other = s := by rcases hs with h | h <;> subst h <;> rfl
        simp only [List.foldl_cons, hs']
        have := ih s hs hl'
        refine ⟨this.1, this.2.1, ?_⟩
        rintro ⟨l, hm, he⟩
        simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · subst hm; simp at he
        · exact this.2.2 ⟨l, hm, he⟩
  exact (this ls .keep (Or.inl rfl) h).1

/-- **A fragment of SVG elements is SVG** (ns.root-inferred): for the component root (and the
    other parents of step 2), when every regular element that the walk reaches is an SVG element,
    every text node is white space and there is at least one SVG element, the fragment is in the
    SVG namespace, whatever the inherited namespace. -/
theorem infer_svg (inh : Ns) (nodes : List NNode)
    (h : ∀ l ∈ nodes.flatMap leavesOf, SvgLeaf l) (he : ∃ n ∈ nodes, ∃ name, n = .elem name .svg) :
    inferNs inh .rootLike nodes = .svg := by
  have hw : walk nodes = .ns .svg := by
    unfold walk
    obtain ⟨n, hn, name, rfl⟩ := he
    have hm : Leaf.elem .svg ∈ nodes.flatMap leavesOf :=
      List.mem_flatMap.mpr ⟨_, hn, by simp [leavesOf]⟩
    obtain ⟨pre, post, hs⟩ := List.append_of_mem hm
    rw [hs] at h ⊢
    rw [List.foldl_append, List.foldl_cons]
    have hpre := foldl_svg_keep pre (fun l hl => h l (List.mem_append_left _ hl))
    have hmid : walkLeaf (pre.foldl walkLeaf .keep) (.elem .svg) = .ns .svg := by
      rcases hpre with h | h <;> rw [h] <;> rfl
    rw [hmid]
    have hpost : ∀ l ∈ post, SvgLeaf l := fun l hl =>
      h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl))
    -- from `.ns .svg`, SVG leaves keep the state
    have : ∀ (ls : List Leaf), (∀ l ∈ ls, SvgLeaf l) → ls.foldl walkLeaf (.ns .svg) = .ns .svg := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih =>
        intro hl
        have hl1 := hl l (List.mem_cons_self ..)
        have step : walkLeaf (.ns .svg) l = .ns .svg := by
          cases l with
          | elem c => simp only [SvgLeaf] at hl1; subst hl1; rfl
          | text t =>
            simp only [SvgLeaf, List.all_eq_true] at hl1
            have hnot : t.any (fun c => !isEsWs c) = false := by
              simp only [List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
              intro c hc; exact hl1 c hc
            simp [walkLeaf, hnot]
          | other => rfl
        rw [List.foldl_cons, step]
        exact ih (fun l h => hl l (List.mem_cons_of_mem _ h))
    exact this post hpost
  simp [inferNs, hw]

/-- **The namespace option decides an empty fragment** (ns.option): for the component root, when
    no regular element is reached and no node is a regular element, the fragment has the inherited
    namespace (the compile option `namespace`, HTML by default). -/
theorem infer_inherited (inh : Ns) (nodes : List NNode)
    (h : ∀ n ∈ nodes, ∀ name c, n ≠ .elem name c) (hb : ∀ l ∈ nodes.flatMap leavesOf, ∀ c, l ≠ .elem c) :
    inferNs inh .rootLike nodes = inh := by
  have hw : walk nodes = .keep ∨ walk nodes = .maybeHtml := by
    unfold walk
    have : ∀ (ls : List Leaf) (s : WSt), (s = .keep ∨ s = .maybeHtml) → (∀ l ∈ ls, ∀ c, l ≠ .elem c) →
        ls.foldl walkLeaf s = .keep ∨ ls.foldl walkLeaf s = .maybeHtml := by
      intro ls
      induction ls with
      | nil => intro s hs _; exact hs
      | cons l ls ih =>
        intro s hs hl
        rw [List.foldl_cons]
        apply ih _ _ (fun l h => hl l (List.mem_cons_of_mem _ h))
        cases l with
        | elem c => exact absurd rfl (hl _ (List.mem_cons_self ..) c)
        | text t => rcases hs with h | h <;> subst h <;> simp only [walkLeaf] <;> split <;> simp
        | other => rcases hs with h | h <;> subst h <;> simp [walkLeaf]
    exact this _ _ (Or.inl rfl) hb
  have ht : ∀ (ns : List NNode), (∀ n ∈ ns, ∀ name c, n ≠ .elem name c) → inferTop inh none ns = inh := by
    intro ns
    induction ns with
    | nil => intro _; rfl
    | cons n ns ih =>
      intro hn
      cases n with
      | elem name c => exact absurd rfl (hn _ (List.mem_cons_self ..) name c)
      | block ls => simp only [inferTop]; exact ih (fun n h => hn n (List.mem_cons_of_mem _ h))
      | text s => simp only [inferTop]; exact ih (fun n h => hn n (List.mem_cons_of_mem _ h))
      | other => simp only [inferTop]; exact ih (fun n h => hn n (List.mem_cons_of_mem _ h))
  rcases hw with hw | hw <;> simp [inferNs, hw, ht nodes h]

/-- **`svg` and `math` elements outside foreign content have their own namespace**
    (ns.svg-root-element): when the namespace of the fragment is HTML, or the element has no
    enclosing regular element in its component, an `svg` element is in the SVG namespace and a
    `math` element in the MathML namespace. -/
theorem ns_svg_root_element (fragNs : Ns) (encl anno : Bool) (h : fragNs = .html ∨ encl = false) :
    elementNs "svg" fragNs encl anno = .svg ∧ elementNs "math" fragNs encl anno = .mathml := by
  rcases h with h | h <;> subst h <;> simp [elementNs]

/-- **Nested foreign elements take the namespace of their fragment** (ns.nested-foreign): inside
    the content of an SVG (MathML) element, a `math` (`svg`) element is created in the SVG
    (MathML) namespace, but an `svg` element directly in an `annotation-xml` element in the SVG
    namespace. -/
theorem ns_nested_foreign :
    elementNs "math" (inferNs .html (.regular "g" .svg) []) true = .svg ∧
      elementNs "svg" (inferNs .html (.regular "mrow" .mathml) []) true = .mathml ∧
      elementNs "svg" (inferNs .html (.regular "annotation-xml" .mathml) []) true true = .svg := by
  decide

/-- **The content of `foreignObject` is HTML** (ns.foreign-object), and the content of another SVG
    (MathML) element is SVG (MathML) (ns.children-svg, ns.children-mathml), and that of an element
    that is neither is HTML (ns.children-html). -/
theorem ns_foreign_object (inh : Ns) (nodes : List NNode) (name : String) (c : Cls) :
    inferNs inh (.regular "foreignObject" c) nodes = .html ∧
      (name ≠ "foreignObject" → inferNs inh (.regular name .svg) nodes = .svg ∧
        inferNs inh (.regular name .mathml) nodes = .mathml ∧
        inferNs inh (.regular name .html) nodes = .html) := by
  refine ⟨by simp [inferNs, childNs], fun hn => ?_⟩
  have : (name == "foreignObject") = false := by simpa using hn
  simp [inferNs, childNs, this]

/-! ## Spread attributes -/

/-- An object as its own enumerable String-keyed properties in order (ECMA-262 OrdinaryOwnPropertyKeys
    for keys that are not array indices). -/
abbrev Obj (V : Type) := List (String × V)

variable {V : Type}

/-- Property assignment on an object: an existing key keeps its place, a new key is added last. -/
def oset : Obj V → String → V → Obj V
  | [], k, v => [(k, v)]
  | p :: o, k, v => if p.1 == k then (k, v) :: o else p :: oset o k v

/-- Steps 1 and 2 of ApplySpreadAttributes (sec-applyspreadattributes): the merged object of the
    attributes and the properties of the spread objects, in source order (`items`: for an
    attribute its name and evaluated value, for a spread object its properties in order). -/
def merge (items : List (String × V)) : Obj V := items.foldl (fun o p => oset o p.1 p.2) []

/-- Whether an object has a key. -/
def ohas (o : Obj V) (k : String) : Bool := o.any (·.1 == k)

/-- One step of step 3 for a key `k` of the previous merged object. -/
def removeStep (null : V) (next : Obj V) (o : Obj V) (k : String) : Obj V :=
  if ohas next k || k.startsWith "$$" then o else oset o k null

/-- Step 3: the keys of the previous merged object that are missing (and do not start with `$$`)
    are set to null. -/
def withRemoved (null : V) (prev next : Obj V) : Obj V :=
  (prev.map (·.1)).foldl (removeStep null next) next

/-- The value of a key in an object. -/
def oget : Obj V → String → Option V
  | [], _ => none
  | p :: o, k => if p.1 == k then some p.2 else oget o k

theorem oget_oset (o : Obj V) (k k' : String) (v : V) :
    oget (oset o k v) k' = if k == k' then some v else oget o k' := by
  induction o with
  | nil => simp [oset, oget]
  | cons p o ih =>
    simp only [oset]
    by_cases hp : p.1 = k
    · subst hp
      by_cases hk : p.1 = k'
      · subst hk; simp [oget]
      · simp [oget, hk]
    · simp only [hp, beq_iff_eq, ↓reduceIte, oget, ih]
      by_cases hk : p.1 = k'
      · subst hk; simp [Ne.symm hp]
      · simp [hk]

/-- The value of a key in the list of attributes and spread properties: the last one. -/
def lastOf (items : List (String × V)) (k : String) : Option V :=
  items.foldl (fun r p => if p.1 == k then some p.2 else r) none

/-- **The last attribute or spread property wins** (attr.spread.merge, event.spread.precedence):
    the value of a key in the merged object is the value of the last attribute or spread property
    of that name in source order. -/
theorem merge_last (items : List (String × V)) (k : String) : oget (merge items) k = lastOf items k := by
  unfold merge lastOf
  have : ∀ (items : List (String × V)) (o : Obj V) (r : Option V), oget o k = r →
      oget (items.foldl (fun o p => oset o p.1 p.2) o) k = items.foldl (fun r p => if p.1 == k then some p.2 else r) r := by
    intro items
    induction items with
    | nil => intro o r h; exact h
    | cons p items ih =>
      intro o r h
      simp only [List.foldl_cons]
      apply ih
      rw [oget_oset, h]
  exact this items [] none rfl

theorem removed_fold (null : V) (next : Obj V) (k : String) (hn : ohas next k = false)
    (hd : k.startsWith "$$" = false) : ∀ (ks : List String) (o : Obj V),
      oget (ks.foldl (removeStep null next) o) k = if ks.contains k then some null else oget o k
  | [], o => by simp
  | k0 :: ks, o => by
    rw [List.foldl_cons, removed_fold null next k hn hd ks]
    have hstep : oget (removeStep null next o k0) k = if k0 == k then some null else oget o k := by
      unfold removeStep
      by_cases h0 : k0 = k
      · subst h0; simp [hn, hd, oget_oset]
      · have : (k0 == k) = false := by simpa using h0
        split
        · simp [this]
        · rw [oget_oset, this]
    rw [hstep]
    by_cases h0 : k0 = k
    · subst h0; simp
    · have : (k0 == k) = false := by simpa using h0
      simp only [List.contains_cons, this, Bool.false_eq_true, ↓reduceIte]
      have : (k == k0) = false := by simpa using Ne.symm h0
      simp [this]

/-- **A property that disappears is removed** (attr.spread.removed, event.spread.update): a key of
    the previous merged object that is missing from the next one, and does not start with `$$`,
    gets the value null, which step 6.k applies by removing the attribute; the other keys keep
    their values. -/
theorem merge_removed (null : V) (prev next : Obj V) (k : String) (hp : ohas prev k = true)
    (hn : ohas next k = false) (hd : k.startsWith "$$" = false) :
    oget (withRemoved null prev next) k = some null := by
  unfold withRemoved
  rw [removed_fold null next k hn hd]
  have : (prev.map (·.1)).contains k = true := by
    simp only [ohas, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨q, hq, hqk⟩ := hp
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨q, hq, hqk⟩
  simp only [this, ↓reduceIte]

/-- What step 6 of ApplySpreadAttributes does with a key whose value changed. -/
inductive SAct where
  | classStyle
  | skip
  | event
  | autofocus
  | valueProp
  | optionSelected
  | optionValueNull
  | remove
  | prop
  | setAttr
  deriving DecidableEq, Repr

/-- The facts of a value and of the element that step 6 reads (an oracle: JavaScript and the DOM
    are not formalized): whether the value is a function, undefined or null, a String, whether the
    element is an `input`, an `option` or a custom element, and whether it has a property setter of
    the (normalized) name. -/
structure SFacts where
  isFn : Bool
  nullish : Bool
  isStr : Bool
  isOption : Bool
  isCustom : Bool
  hasSetter : Bool
  deriving DecidableEq, Repr

/-- Whether a key starts with `on` in another case than exactly `on` (step 6.e). -/
def otherCaseOn (k : String) : Bool :=
  match k.toList with
  | a :: b :: _ => (a == 'o' || a == 'O') && (b == 'n' || b == 'N') && !(a == 'o' && b == 'n')
  | _ => false

/-- Step 6 of ApplySpreadAttributes (sec-applyspreadattributes) for a key `k` (with the normalized
    name `name`) whose value is not SameValue to the previous one. Step 6.e makes every key that
    starts with exactly `on`, the key `on` included, an event handler, and step 6.k excludes
    `defaultValue` and `defaultChecked`. -/
def spreadAction (k name : String) (f : SFacts) : SAct :=
  if k == "class" || k == "style" then .classStyle
  else if k.startsWith "$$" then .skip
  else if k.startsWith "on" then .event
  else if k.length > 2 && otherCaseOn k then .skip
  else if k == "autofocus" then .autofocus
  else if !f.isCustom && k == "value" && !f.nullish then .valueProp
  else if f.isOption && k == "selected" then .optionSelected
  else if f.isOption && k == "value" && f.nullish then .optionValueNull
  else if f.nullish && name != "defaultValue" && name != "defaultChecked" && (!f.isCustom || !f.hasSetter) then .remove
  else if name == "defaultValue" || name == "defaultChecked" || ((f.isCustom || !f.isStr) && f.hasSetter) then .prop
  else if !f.isFn then .setAttr
  else .skip

/-- **Functions and `$$` keys are not attributes** (attr.spread.skipped): a key that starts with
    `$$`, or whose value is a function, is never set with setAttribute. -/
theorem action_skipped (k name : String) (f : SFacts) (h : k.startsWith "$$" = true ∨ f.isFn = true) :
    spreadAction k name f ≠ .setAttr := by
  unfold spreadAction
  repeat' split
  all_goals (try simp only [ne_eq, reduceCtorEq, not_false_eq_true])
  all_goals (rcases h with h | h <;> simp_all)

/-- **Event handler keys** (event.spread.handler, event.spread.other-case,
    attr.runtime.event-not-attribute): a key of more than two code points that starts with exactly
    `on` (other than `class` and `style`, and not starting with `$$`) is an event handler, and one
    that starts with `On`, `ON` or `oN` is skipped; neither is set as an attribute. -/
theorem action_event (k name : String) (f : SFacts) (hl : k.length > 2)
    (hc : (k == "class" || k == "style") = false) (hd : k.startsWith "$$" = false) :
    (k.startsWith "on" = true → spreadAction k name f = .event) ∧
      (k.startsWith "on" = false → otherCaseOn k = true → spreadAction k name f = .skip) := by
  constructor
  · intro h; simp [spreadAction, hc, hd, h]
  · intro h ho; simp [spreadAction, hc, hd, h, hl, ho]

/-! ## Spread event handlers -/

/-- The facts of a value for ApplySpreadEventHandler: undefined or null, and truthy. -/
structure SOracle (V : Type) where
  nullish : V → Bool
  truthy : V → Bool

/-- The managed listeners of a key of a type that is not delegated, and the current value of the
    key in the merged object (which the listeners call, step 5). -/
structure SEH (V : Type) where
  listeners : Nat
  cur : V

/-- ApplySpreadEventHandler (sec-applyspreadeventhandler) steps 3 to 7 for a new value of a key
    of a type that is not delegated; `ref` reads step 3 as the reference implementation does
    (previous truthy instead of neither undefined nor null). -/
def sehStep (O : SOracle V) (ref : Bool) (st : SEH V) (v : V) : SEH V :=
  let present := if ref then O.truthy st.cur else !O.nullish st.cur
  if present then
    (if !O.nullish v then ⟨st.listeners, v⟩ else ⟨st.listeners - 1, v⟩)
  else if O.nullish v then ⟨st.listeners, v⟩ else ⟨st.listeners + 1, v⟩

/-- The listeners after a sequence of values, from the first application (no listener, the
    previous value undefined). -/
def sehRun (O : SOracle V) (ref : Bool) (undef : V) (vs : List V) : SEH V :=
  vs.foldl (sehStep O ref) ⟨0, undef⟩

/-- **One listener exactly while there is a handler** (event.spread.update): after any sequence of
    values of a spread event handler of a type that is not delegated, there is one managed
    listener if the current value is neither undefined nor null and none otherwise, so an event
    calls the handler once, and calls nothing (and throws nothing) for undefined or null. -/
theorem seh_invariant (O : SOracle V) (undef : V) (hu : O.nullish undef = true) (vs : List V) :
    (sehRun O false undef vs).listeners = if O.nullish (sehRun O false undef vs).cur then 0 else 1 := by
  unfold sehRun
  have : ∀ (vs : List V) (st : SEH V), st.listeners = (if O.nullish st.cur then 0 else 1) →
      (vs.foldl (sehStep O false) st).listeners =
        if O.nullish (vs.foldl (sehStep O false) st).cur then 0 else 1 := by
    intro vs
    induction vs with
    | nil => intro st h; exact h
    | cons v vs ih =>
      intro st h
      apply ih
      unfold sehStep
      cases hc : O.nullish st.cur <;> cases hv : O.nullish v <;> simp_all
  exact this vs _ (by simp [hu])

/-- **The reference implementation attaches a second listener** (event.spread.update): with step 3
    reading truthiness, a value that is falsy but not undefined or null (such as `0`) followed by a
    function leaves two managed listeners, so the function is called twice per event. -/
theorem seh_ref_twice (O : SOracle V) (undef zero fn : V) (hu : O.nullish undef = true)
    (hut : O.truthy undef = false) (hz : O.nullish zero = false) (hzt : O.truthy zero = false)
    (hf : O.nullish fn = false) :
    (sehRun O true undef [zero, fn]).listeners = 2 ∧ (sehRun O false undef [zero, fn]).listeners = 1 := by
  simp [sehRun, sehStep, hu, hut, hz, hzt, hf]

end SvelteRender.BindEventsExt.Markup
