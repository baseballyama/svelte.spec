/-
  Annex D.6 (SvelteRender), package 02-markup-12: the requirements of sec-whitespace.

  Each theorem is about a program `P` compiled from any components with any compile options (`progCo`), any component
  of it, and any fragment of its template at any depth (`Frag`): the root, the content of an element, a branch of a
  block, the content of a component, a snippet body, the content of `svelte:head`. It says that the program has the
  fragment as the lowering of `cleaned g q c` (`Renders`), so that the DOM of every instance is made of these nodes
  (`laid_dom`, `text_dom`), and what the texts of `cleaned g q c` are. The conditions are on the nodes that enclose the
  fragment (`keeps`, `strips`), on the nodes that render in place (`placed`), and on the text itself.

  Clause references: sec-whitespace, sec-cleanfragmentnodes, sec-compile-options.
-/
import SvelteRender.Pkg02Markup12Dom

namespace SvelteRender.Pkg02Markup12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open Markup (keepText)
open SvelteRender.Pkg02Markup08 (isRun partsOf)

/-! ## The conditions -/

/-- Whether white space is preserved in a fragment (sec-whitespace): the option `preserveWhitespace` of the component is
    true, or a `pre` or `textarea` element encloses the fragment at any distance. -/
def keeps (co : Rows.CompileRun) (tmpl as : List Node) : Bool :=
  (Rows.resolveRun co tmpl).preserveWhitespace || as.any isPre

/-- Whether a fragment is the content of a `pre` or `textarea` element (sec-cleanfragmentnodes step 7). -/
def inPre (as : List Node) : Bool := (as.getLast?.map isPre).getD false

/-- Whether white-space-only texts are removed from a fragment (sec-cleanfragmentnodes step 4,
    markup.whitespace.removable): its parent is one of the listed elements, or its namespace is SVG and no `text` element
    encloses it. -/
def strips (as : List Node) (g : FCtx) (q : PKind) (c : List Node) : Bool :=
  (fragNs g.cls g.inh q c == .svg && !as.any isTextEl) || (as.getLast?.map isRemovableEl).getD false

/-- The nodes of a fragment that render in place, without comments (sec-cleanfragmentnodes step 1). -/
def placed (c : List Node) : List Node := c.filter inPlace

/-- White space collapsed to a single U+0020 (markup.whitespace.collapse-between); no white space stays none. -/
def space (w : List Char) : List Char := if w = [] then [] else [' ']

/-- The text node `t` with the value `s`. -/
def put (t : Text) (s : List Char) : Node := .text { t with data := String.ofList s }

theorem put_self (t : Text) : put t t.data.toList = .text t := by simp [put]

theorem step1_placed (w : Markup.WCtx) (hw : w.preserveComments = false) (c : List Node) : step1N w c = placed c := by
  unfold step1N placed
  apply List.filter_congr
  intro n _
  cases n with
  | text t => rfl
  | expressionTag t => rfl
  | comment t => simp only [proj, hw]; rfl
  | _ => simp only [proj]; generalize inPlace _ = b; cases b <;> rfl

/-- Step 1 keeps every text node (markup.whitespace.nbsp). -/
theorem placed_texts (c : List Node) : (placed c).filter isTextN = c.filter isTextN := by
  rw [← step1_placed ⟨false, false, false, false⟩ rfl]; exact step1_text _ c

section
variable {co : Rows.CompileRun} {renderCall : Js → Option (String × List Js × Bool)}
  {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {name : String}
  {tmpl as : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **The context in which every fragment is processed** (sec-whitespace, sec-cleanfragmentnodes steps 2, 4 and 7) is read
    off the nodes that enclose it. -/
theorem frag_ctx (h : Frag co renderCall comps P name tmpl as g q c) :
    wctx g (fragNs g.cls g.inh q c) =
      { preserved := keeps co tmpl as, preserveComments := false, removable := strips as g q c, parentPre := inPre as } := by
  have h1 := below_preserve h.below
  have h2 := below_inText h.below
  have h3 := below_parent h.below
  simp only [wctx, h1, h2, h3.1, h3.2, keeps, strips, inPre, Rows.rootCtxCo, Bool.false_or]

theorem cleaned_eq (h : Frag co renderCall comps P name tmpl as g q c) :
    cleaned g q c = cleanN
      { preserved := keeps co tmpl as, preserveComments := false, removable := strips as g q c, parentPre := inPre as } c := by
  unfold cleaned; rw [frag_ctx h]

/-- The value of a text node at any position of a fragment (`clean_text`), in the terms of the conditions. -/
theorem text_value (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false)
    {pre post : List Node} {t : Text} (hp : placed c = pre ++ .text t :: post) :
    ∃ A B v, cleaned g q c = A ++ (if keepText (strips as g q c) v then [put t v] else []) ++ B ∧
      Value (before pre) (behind post) t.data.toList v ∧
      (∀ a m, pre = a ++ [m] → isTextN m = false → ∃ A', A = A' ++ [m]) ∧
      (∀ m b, post = m :: b → isTextN m = false → ∃ B', B = m :: B') := by
  rw [cleaned_eq h]
  exact clean_text _ hk c pre post t (by rw [step1_placed _ rfl, hp])

theorem solid_kept {core : List Char} (hc : Solid core) (r : Bool) (e e' : List Char) :
    keepText r (e ++ core ++ e') = true := by
  have h := solid_ws (w := e) (w' := e') hc
  cases hk : keepText r (e ++ core ++ e')
  · exfalso
    simp only [keepText, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hk | ⟨-, hk⟩
    · exact h (by rw [hk]; intro x hx; cases hx)
    · exact h (by rw [hk]; intro x hx; rw [List.mem_singleton.mp hx]; rfl)
  · rfl

theorem side_before {a : List Node} {m : Node} (hm : isTextN m = false) : before (a ++ [m]) = nside m := by
  apply before_last
  cases e : wsOnlyN m
  · simp [e]
  · rw [wsOnly_isText m e] at hm; cases hm

theorem side_behind {b : List Node} {m : Node} (hm : isTextN m = false) : behind (m :: b) = nside m := by
  apply behind_head
  cases e : wsOnlyN m
  · simp [e]
  · rw [wsOnly_isText m e] at hm; cases hm

theorem other_not_text {m : Node} (h : nside m = .other) : isTextN m = false := by cases m <;> first | rfl | cases h
theorem expr_not_text {m : Node} (h : nside m = .expr) : isTextN m = false := by cases m <;> first | rfl | cases h

theorem ws_edge {l : Side} {w e : List Char} (hw : Ws w) (h : Edge l w e) : Ws e := by
  have sp : Ws [' '] := by intro x hx; rw [List.mem_singleton.mp hx]; rfl
  have nl : Ws [] := by intro x hx; cases hx
  cases l with
  | edge => rw [show e = [] from h]; exact nl
  | expr => rw [show e = w from h]; exact hw
  | text => rcases h.2 with h | h <;> rw [h] <;> assumption
  | other => rw [show e = if w = [] then [] else [' '] from h]; split <;> assumption

/-! ## The requirements on the client -/

/-- **White space at the start and at the end of every fragment is removed** (markup.whitespace.trim-edges), unless white
    space is preserved. The first and the last node of the fragment are not text nodes that start or end with white
    space; in particular neither is white space only or empty. A text that has only white-space-only texts before it (after
    it) loses exactly its white space at the start (at the end): the text itself is kept. -/
theorem trim_edges (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      (∀ t rest, cleaned g q c = .text t :: rest → ∃ x xs, t.data.toList = x :: xs ∧ Markup.isWs x = false) ∧
      (∀ t init, cleaned g q c = init ++ [.text t] → ∃ xs x, t.data.toList = xs ++ [x] ∧ Markup.isWs x = false) ∧
      ∀ pre t post w core w', placed c = pre ++ .text t :: post → t.data.toList = w ++ core ++ w' → Ws w → Ws w' →
        Solid core →
          (pre.all wsOnlyN = true → ∃ A B e', cleaned g q c = A ++ put t (core ++ e') :: B) ∧
          (post.all wsOnlyN = true → ∃ A B e, cleaned g q c = A ++ put t (e ++ core) :: B) := by
  refine ⟨every_fragment h, ?_, ?_, ?_⟩
  · intro t rest ht
    rw [cleaned_eq h] at ht
    exact cleanN_head _ hk c t rest ht
  · intro t init ht
    rw [cleaned_eq h] at ht
    exact clean_last _ hk c init t ht
  · intro pre t post w core w' hp hd hw hw' hc
    obtain ⟨A, B, v, h1, h2, -, -⟩ := text_value h hk hp
    obtain ⟨e, e', rfl, h3, h4⟩ := h2.1 w core w' hd hw hw' hc
    rw [solid_kept hc] at h1
    refine ⟨fun hpre => ⟨A, B, e', ?_⟩, fun hpost => ⟨A, B, e, ?_⟩⟩
    · have : e = [] := by simpa [before, hpre, Edge] using h3
      subst this; simpa using h1
    · have : e' = [] := by simpa [behind, hpost, Edge] using h4
      subst this; simpa using h1

/-- **White space at a boundary with a node that is neither a text nor an expression tag is collapsed to one space**
    (markup.whitespace.collapse-between): `m` is an element, block, component or tag before or after the text `t`. The
    white space `w` between `m` and the rest of the text becomes one U+0020 if there is any, on either side; and a text of
    white space only between two such nodes becomes one U+0020, where such texts are not removed. -/
theorem collapse_between (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      (∀ pre m t post w core w', placed c = pre ++ m :: .text t :: post → nside m = .other →
        t.data.toList = w ++ core ++ w' → Ws w → Ws w' → Solid core →
        ∃ A B e', cleaned g q c = A ++ m :: put t (space w ++ core ++ e') :: B) ∧
      (∀ pre t m post w core w', placed c = pre ++ .text t :: m :: post → nside m = .other →
        t.data.toList = w ++ core ++ w' → Ws w → Ws w' → Solid core →
        ∃ A B e, cleaned g q c = A ++ put t (e ++ core ++ space w') :: m :: B) ∧
      (strips as g q c = false → ∀ pre m t n post, placed c = pre ++ m :: .text t :: n :: post → nside m = .other →
        nside n = .other → Ws t.data.toList → t.data.toList ≠ [] →
        ∃ A B, cleaned g q c = A ++ m :: put t [' '] :: n :: B) := by
  refine ⟨every_fragment h, ?_, ?_, ?_⟩
  · intro pre m t post w core w' hp hm hd hw hw' hc
    obtain ⟨A, B, v, h1, h2, h3, -⟩ := text_value h hk (pre := pre ++ [m]) (by simpa using hp)
    obtain ⟨e, e', rfl, h4, -⟩ := h2.1 w core w' hd hw hw' hc
    rw [solid_kept hc] at h1
    obtain ⟨A', rfl⟩ := h3 _ _ rfl (other_not_text hm)
    rw [side_before (other_not_text hm), hm] at h4
    exact ⟨A', B, e', by rw [h1, show e = space w from h4]; simp⟩
  · intro pre t m post w core w' hp hm hd hw hw' hc
    obtain ⟨A, B, v, h1, h2, -, h3⟩ := text_value h hk hp
    obtain ⟨e, e', rfl, -, h4⟩ := h2.1 w core w' hd hw hw' hc
    rw [solid_kept hc] at h1
    obtain ⟨B', rfl⟩ := h3 _ _ rfl (other_not_text hm)
    rw [side_behind (other_not_text hm), hm] at h4
    exact ⟨A, B', e, by rw [h1, show e' = space w' from h4]; simp⟩
  · intro hs pre m t n post hp hm hn hw hne
    obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [m]) (by simpa using hp)
    obtain ⟨A', rfl⟩ := h3 _ _ rfl (other_not_text hm)
    obtain ⟨B', rfl⟩ := h4 _ _ rfl (other_not_text hn)
    have hv := h2.2 hw
    rw [side_before (other_not_text hm), side_behind (other_not_text hn), hm, hn] at hv
    have hv : v = [' '] := by simpa [Blank, hne] using hv
    subst hv
    rw [hs, show keepText false [' '] = true from rfl] at h1
    exact ⟨A', B', by rw [h1]; simp⟩

/-- **White space inside a text, and next to an expression tag, is unchanged** (markup.whitespace.interior). Of every text
    the part `core` between its first and its last code point that is not white space is kept as it is, with the white
    space in it; only the white space before and after `core` can change. Next to an expression tag, this white space is
    unchanged too, and a text of white space only between two expression tags is unchanged, unless it is a single U+0020
    in a fragment where such texts are removed. -/
theorem interior (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      (∀ pre t post w core w', placed c = pre ++ .text t :: post → t.data.toList = w ++ core ++ w' → Ws w → Ws w' →
        Solid core → ∃ A B e e', cleaned g q c = A ++ put t (e ++ core ++ e') :: B ∧ Ws e ∧ Ws e' ∧
          (∀ a x, pre = a ++ [.expressionTag x] → e = w ∧ ∃ A', A = A' ++ [.expressionTag x]) ∧
          (∀ x b, post = .expressionTag x :: b → e' = w' ∧ ∃ B', B = .expressionTag x :: B')) ∧
      (∀ pre x t y post, placed c = pre ++ .expressionTag x :: .text t :: .expressionTag y :: post →
        Ws t.data.toList → t.data.toList ≠ [] → (strips as g q c = false ∨ t.data.toList ≠ [' ']) →
        ∃ A B, cleaned g q c = A ++ .expressionTag x :: .text t :: .expressionTag y :: B) := by
  refine ⟨every_fragment h, ?_, ?_⟩
  · intro pre t post w core w' hp hd hw hw' hc
    obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk hp
    obtain ⟨e, e', rfl, h5, h6⟩ := h2.1 w core w' hd hw hw' hc
    rw [solid_kept hc] at h1
    refine ⟨A, B, e, e', by rw [h1]; simp, ws_edge hw h5, ws_edge hw' h6, ?_, ?_⟩
    · rintro a x rfl
      rw [side_before rfl] at h5
      exact ⟨h5, h3 _ _ rfl rfl⟩
    · rintro x b rfl
      rw [side_behind rfl] at h6
      exact ⟨h6, h4 _ _ rfl rfl⟩
  · intro pre x t y post hp hw hne hs
    obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [.expressionTag x]) (by simpa using hp)
    obtain ⟨A', rfl⟩ := h3 _ _ rfl rfl
    obtain ⟨B', rfl⟩ := h4 _ _ rfl rfl
    have hv := h2.2 hw
    rw [side_before rfl, side_behind rfl] at hv
    have hv : v = t.data.toList := by simpa [Blank, nside] using hv
    subst hv
    have hkeep : keepText (strips as g q c) t.data.toList = true := by
      rcases hs with hs | hs <;> simp [keepText, hs, hne]
    rw [hkeep, put_self] at h1
    exact ⟨A', B', by rw [h1]; simp⟩

/-- **White space between two nodes is removed in tables, selections and SVG** (markup.whitespace.removable). Where `strips`
    holds, a text `t` of white space only is not in the fragment, unless it is between two expression tags; the nodes on
    its two sides are then next to each other. Between two expression tags it is removed if it is a single U+0020, and
    kept unchanged otherwise. -/
theorem removable (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false)
    (hs : strips as g q c = true) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      (∀ pre t post, placed c = pre ++ .text t :: post → Ws t.data.toList →
        ¬ (behind post = .expr ∧ before pre = .expr) → ∃ A B, cleaned g q c = A ++ B ∧
          (∀ a m, pre = a ++ [m] → isTextN m = false → ∃ A', A = A' ++ [m]) ∧
          (∀ n b, post = n :: b → isTextN n = false → ∃ B', B = n :: B')) ∧
      (∀ pre m t n post, placed c = pre ++ m :: .text t :: n :: post → Ws t.data.toList → isTextN m = false →
        isTextN n = false → ¬ (nside m = .expr ∧ nside n = .expr) → ∃ A B, cleaned g q c = A ++ m :: n :: B) ∧
      (∀ pre x t y post, placed c = pre ++ .expressionTag x :: .text t :: .expressionTag y :: post →
        Ws t.data.toList → t.data.toList ≠ [] → ∃ A B, cleaned g q c = A ++ .expressionTag x ::
          ((if t.data.toList = [' '] then [] else [.text t]) ++ .expressionTag y :: B)) := by
  -- a removed text
  have gone : ∀ {l r : Side} {s v : List Char}, Ws s → Value l r s v → ¬ (r = .expr ∧ l = .expr) →
      keepText (strips as g q c) v = false := by
    intro l r s v hw hv hn
    have hb := hv.2 hw
    have : v = [] ∨ v = [' '] := by
      unfold Blank at hb
      split at hb
      · exact .inl hb
      · split at hb
        · rename_i h1; exact absurd h1.symm hn
        · split at hb
          · exact hb
          · split at hb
            · exact .inl hb
            · exact .inr hb
    rcases this with rfl | rfl <;> simp [keepText, hs]
  refine ⟨every_fragment h, ?_, ?_, ?_⟩
  · intro pre t post hp hw hn
    obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk hp
    rw [gone hw h2 hn] at h1
    exact ⟨A, B, by rw [h1]; simp, h3, h4⟩
  · intro pre m t n post hp hw hm hn he
    obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [m]) (by simpa using hp)
    rw [side_before hm, side_behind hn] at h2
    rw [gone hw h2 (fun h => he h.symm)] at h1
    obtain ⟨A', rfl⟩ := h3 _ _ rfl hm
    obtain ⟨B', rfl⟩ := h4 _ _ rfl hn
    exact ⟨A', B', by rw [h1]; simp⟩
  · intro pre x t y post hp hw hne
    by_cases hsp : t.data.toList = [' ']
    · obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [.expressionTag x]) (by simpa using hp)
      obtain ⟨A', rfl⟩ := h3 _ _ rfl rfl
      obtain ⟨B', rfl⟩ := h4 _ _ rfl rfl
      have hv := h2.2 hw
      rw [side_before rfl, side_behind rfl] at hv
      have hv : v = t.data.toList := by simpa [Blank, nside] using hv
      subst hv
      have : keepText (strips as g q c) t.data.toList = false := by simp [keepText, hs, hsp]
      rw [this] at h1
      exact ⟨A', B', by rw [h1]; simp [hsp]⟩
    · obtain ⟨A, B, h1⟩ := (interior h hk).2.2 pre x t y post hp hw hne (.inr hsp)
      exact ⟨A, B, by rw [h1]; simp [hsp]⟩

/-- **Inside a `text` element white space between nodes is kept** (markup.whitespace.svg-text), whatever the namespace and at
    any distance from the `text` element (in a `tspan`, in a block, in a component element): a text of white space only
    between two nodes is one U+0020, or unchanged when both are expression tags. The parent is not itself one of the
    elements of markup.whitespace.removable, which has its own rule. -/
theorem svg_text (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false)
    (ht : as.any isTextEl = true) (hr : (as.getLast?.map isRemovableEl).getD false = false) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      ∀ pre m t n post, placed c = pre ++ m :: .text t :: n :: post → Ws t.data.toList → t.data.toList ≠ [] →
        isTextN m = false → isTextN n = false → ∃ A B, cleaned g q c = A ++ m ::
          (if nside m = .expr ∧ nside n = .expr then .text t else put t [' ']) :: n :: B := by
  refine ⟨every_fragment h, ?_⟩
  intro pre m t n post hp hw hne hm hn
  have hs : strips as g q c = false := by simp [strips, ht, hr]
  obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [m]) (by simpa using hp)
  obtain ⟨A', rfl⟩ := h3 _ _ rfl hm
  obtain ⟨B', rfl⟩ := h4 _ _ rfl hn
  have hv := h2.2 hw
  rw [side_before hm, side_behind hn] at hv
  have nt : ∀ {x : Node}, isTextN x = false → nside x ≠ .edge ∧ nside x ≠ .text := by
    intro x hx; cases x <;> first | (cases hx; done) | exact ⟨by simp [nside], by simp [nside]⟩
  unfold Blank at hv
  rw [ite_eq_right (by simp [(nt hm).1, (nt hn).1])] at hv
  rw [hs] at h1
  by_cases he : nside m = .expr ∧ nside n = .expr
  · rw [ite_eq_left he] at hv
    subst hv
    rw [show keepText false t.data.toList = true by simp [keepText, hne], put_self] at h1
    exact ⟨A', B', by rw [h1, ite_eq_left he]; simp⟩
  · rw [ite_eq_right he, ite_eq_right (nt hm).2, ite_eq_right hne] at hv
    subst hv
    rw [show keepText false [' '] = true from rfl] at h1
    exact ⟨A', B', by rw [h1, ite_eq_right he]; simp⟩

/-- Preserved white space (sec-cleanfragmentnodes steps 2 and 7), for a fragment where `keeps` holds. -/
theorem kept (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = true) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      ((inPre as = false ∨ ∀ t rest, placed c = .text t :: rest → startsNl t.data.toList = false) →
        cleaned g q c = placed c ∧ (cleaned g q c).filter isTextN = c.filter isTextN) := by
  refine ⟨every_fragment h, fun hn => ?_⟩
  have h1 : cleaned g q c = placed c := by
    rw [cleaned_eq h, clean_preserved _ hk, step1_placed _ rfl]
    intro t rest hs
    rw [step1_placed _ rfl] at hs
    rcases hn with hn | hn
    · exact .inl hn
    · exact .inr (hn t rest hs)
  exact ⟨h1, by rw [h1, placed_texts]⟩

/-- **White space in `pre` is unchanged at any depth** (markup.whitespace.pre): in every fragment that a `pre` (or `textarea`)
    element encloses at any distance, through elements, blocks and components, the nodes are the nodes of the source text
    that render in place, and the text nodes are all the text nodes of the source text with their values. The only
    exception is a line feed at the start of the content of the element itself (`pre_newline`). -/
theorem pre_kept (h : Frag co renderCall comps P name tmpl as g q c) (ha : ∃ m ∈ as, isPre m = true) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      ((inPre as = false ∨ ∀ t rest, placed c = .text t :: rest → startsNl t.data.toList = false) →
        cleaned g q c = placed c ∧ (cleaned g q c).filter isTextN = c.filter isTextN) :=
  kept h (by simp only [keeps, Bool.or_eq_true, List.any_eq_true]; exact .inr ha)

/-- **The line feed at the start of `pre` and `textarea` is not content** (markup.whitespace.pre-newline): when the content of
    the element starts with a text `t` whose value is a line feed (optionally preceded by U+000D) and `s`, the text is `s`,
    or no text node when `s` is empty; exactly one line feed is removed, and everything after it is unchanged. -/
theorem pre_newline (h : Frag co renderCall comps P name tmpl as g q c) (ha : inPre as = true) {t : Text}
    {rest : List Node} {lf s : List Char} (hp : placed c = .text t :: rest) (hlf : lf = ['\n'] ∨ lf = ['\r', '\n'])
    (hs : t.data.toList = lf ++ s) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      cleaned g q c = (if s = [] then [] else [put t s]) ++ rest := by
  refine ⟨every_fragment h, ?_⟩
  have hk : keeps co tmpl as = true := by
    simp only [keeps, Bool.or_eq_true, List.any_eq_true]
    right
    unfold inPre at ha
    cases hl : as.getLast? with
    | none => rw [hl] at ha; cases ha
    | some m => rw [hl] at ha; exact ⟨m, List.mem_of_getLast? hl, ha⟩
  rw [cleaned_eq h, clean_newline _ hk ha c t rest lf s hlf hs (by rw [step1_placed _ rfl, hp])]
  rfl

/-- **A line feed at the start of a value is content** (markup.whitespace.pre-newline-value): when the content of a `pre` element
    starts with an expression tag, it is not changed, and in every scope, so after the instantiation and after every
    update, the first DOM node of the element is a `Text` node that starts with the whole String of the value; when the
    String starts with a line feed, so does the data. For the server output, see `SvelteSSR.Pkg02Markup12.pre_value_server`. -/
theorem pre_newline_value (h : Frag co renderCall comps P name tmpl as g q c) (ha : ∃ m ∈ as, isPre m = true)
    {x : ExpressionTag} {rest : List Node} (hp : placed c = .expressionTag x :: rest) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧ cleaned g q c = .expressionTag x :: rest ∧
      ∀ {V : Type} (C : RCtx V) (sc : Scope V) (ds : List (Tree V)),
        Pieces (comps.map (·.1)) renderCall P C sc (cleaned g q c) ds →
          ∃ v s r d2, C.eval sc x.expr = .ok v ∧ C.text v = .ok s ∧ ds = .text (s ++ r) :: d2 ∧
            ∀ u, s.toList = '\n' :: u → (s ++ r).toList = '\n' :: (u ++ r.toList) := by
  have h1 := (pre_kept h ha).2 (.inr (fun t rest' ht => by rw [hp] at ht; cases ht))
  refine ⟨every_fragment h, by rw [h1.1, hp], ?_⟩
  intro V C sc ds hd
  rw [h1.1, hp] at hd
  generalize hz : Node.expressionTag x :: rest = z at hd
  cases hd with
  | nil => cases hz
  | @cons nds rest' ds ds' hpc _ _ =>
    cases hpc with
    | @run _ str hne _ he =>
      cases nds with
      | nil => exact absurd rfl hne
      | cons w nds =>
        simp only [List.cons_append, List.cons.injEq] at hz
        obtain ⟨rfl, -⟩ := hz
        have he : textRun C sc (.expr x.expr :: partsOf nds) = .ok str := he
        simp only [textRun] at he
        obtain ⟨v, h2, he⟩ := E.bind_ok he
        obtain ⟨s, h3, he⟩ := E.bind_ok he
        obtain ⟨r, _, he⟩ := E.bind_ok he
        have he := E.pure_ok he
        exact ⟨v, s, r, ds', h2, h3, by rw [← he]; rfl, fun u hu => by simp [hu]⟩
    | node hn =>
      simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, -⟩ := hz
      cases hn

/-- **`preserveWhitespace` preserves white space in all fragments** (markup.whitespace.preserve-option): when the compile option
    is true and `<svelte:options>` does not set it (or when it sets it, `Rows.resolveRun_pw_record`), the nodes of every
    fragment of the component, wherever it is, are the nodes of the source text that render in place, with every text node
    as it is; only the line feed at the start of a `pre` or `textarea` element is removed (`pre_newline`). -/
theorem preserve_option (h : Frag co renderCall comps P name tmpl as g q c)
    (ho : (Rows.recordOpts tmpl).preserveWhitespace = some true ∨
      ((Rows.recordOpts tmpl).preserveWhitespace = none ∧ co.preserveWhitespace = some true)) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      ((inPre as = false ∨ ∀ t rest, placed c = .text t :: rest → startsNl t.data.toList = false) →
        cleaned g q c = placed c ∧ (cleaned g q c).filter isTextN = c.filter isTextN) := by
  refine kept h ?_
  have : (Rows.resolveRun co tmpl).preserveWhitespace = true := by
    rcases ho with ho | ⟨h1, h2⟩
    · exact Rows.resolveRun_pw_record co tmpl true ho
    · rw [Rows.resolveRun_pw_compile co tmpl h1, h2]; rfl
  simp [keeps, this]

/-- With `preserveWhitespace`, the content of a component element that has any text node is a fragment
    (markup.whitespace.preserve-option, component.props.children-preserve-whitespace): content of white space only is not
    dropped. `Child.component` asks for this condition. -/
theorem preserve_component {f : FCtx} (hf : f.preserve = true) {e : Element} {t : Text} (ht : .text t ∈ e.children)
    (ha : e.attributes.any (isAttrNamed "children") = false) : passesContent f.preserve e.attributes e.children = true := by
  unfold passesContent
  rw [ha, hf]
  simp only [Bool.not_false, Bool.and_true, List.any_eq_true]
  exact ⟨_, ht, by simp [isContentN]⟩

/-! ## The condition of markup.whitespace.removable -/

/-- The content of a regular element that is an SVG element other than `foreignObject` is in the SVG namespace
    (sec-childnamespace), so its white space is removed exactly when no `text` element encloses it, or when the element is
    one of the list. -/
theorem strips_svg {name : String} (hn : name ≠ "foreignObject") :
    strips as g (.regular name .svg) c = (!as.any isTextEl || (as.getLast?.map isRemovableEl).getD false) := by
  have : fragNs g.cls g.inh (.regular name .svg) c = .svg := by simp [fragNs, Markup.childNs, hn, ofM]
  unfold strips; rw [this]
  cases as.any isTextEl <;> rfl

/-- The content of an element that is neither an SVG nor a MathML element is in the HTML namespace, so its white space is
    removed exactly when the element is one of the list. -/
theorem strips_html {name : String} :
    strips as g (.regular name .html) c = (as.getLast?.map isRemovableEl).getD false := by
  have : fragNs g.cls g.inh (.regular name .html) c = .html := by
    simp only [fragNs, Markup.childNs]; split <;> rfl
  unfold strips; rw [this]
  simp only [show (Ns.html == Ns.svg) = false from rfl, Bool.false_and, Bool.false_or]

end

end SvelteRender.Pkg02Markup12
