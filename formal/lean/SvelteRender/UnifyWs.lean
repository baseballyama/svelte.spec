/-
  Annex D.6 (SvelteRender), render unification, part 1: white space processing of the fragments
  of `SvelteCore` as CleanFragmentNodes (sec-cleanfragmentnodes) of
  `SvelteRender/BindEventsExtMarkup.lean` (`Markup.clean`), steps 1 to 8, so that the lowering
  of `SvelteRender/UnifyLower.lean`, which the subcommand `render` uses, processes white space
  with the model of the clause and not with the approximation `Lower.cleanWs`.

  Step 7 is the one of markup.whitespace.pre-newline (`step7P`): one line feed (or CR LF) at the
  start of the first text node of a `pre` element is removed, and the node only when nothing is
  left. The text of step 7 removed only a first text node that is exactly a line feed, which
  kept the line feed of `<pre>` + LF + `x</pre>` against the requirement, the HTML parser and the
  reference (sec-annex-d-render-unify-ws); step 7 and `Markup.step7` were corrected to this.
  `cleanP` is `Markup.clean` with this step 7; `cleanP_clean` states that the two are equal at
  least when white space is not preserved or the parent is not a `pre` element.

  `cleanN c ns` runs the steps of `cleanP` on the nodes of `SvelteCore` themselves; the
  projection `proj` maps a node to the node of `Markup` that the clause sees (a text node with
  its value, an expression tag, a comment, a node that does not render in place, another node).

  * `cleanN_proj`: the projection of `cleanN c ns` is `cleanP c` of the projection of `ns`
    (the lowering's white space processing is CleanFragmentNodes, with step 7 as above);
  * `cleanN_pre_newline`, `cleanN_pre_kept`: in a fragment whose white space is preserved, the
    content is the content of step 1 without one leading line feed of the first text node of a
    `pre` element, and otherwise unchanged (markup.whitespace.pre-newline, markup.whitespace.pre,
    markup.whitespace.pre-newline-value);
  * `cleanN_others`: the nodes that are not text nodes are kept, unchanged and in order, exactly
    as step 1 keeps them (no element, block, tag or expression tag is lost, duplicated or
    reordered by white space processing, markup.whitespace.interior, markup.whitespace.nbsp);
  * `cleanN_texts_from`: every text node of the result is a text node of the input with another
    value (white space processing creates no node);
  * the theorems of `Markup` transported to `cleanN` (`cleanN_sig`, `cleanN_head`,
    `cleanN_removable`).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-unify.
-/
import SvelteRender.Lower
import SvelteRender.BindEventsExtMarkup

namespace SvelteRender.Unify

open SvelteCore

open SvelteRender.BindEventsExt

/-- Whether a node renders in place (sec-cleanfragmentnodes step 1): as `Lower.rendersInPlace`, and
    not `<svelte:options>`, which is removed from the template before it is analyzed
    (options.element.no-output). -/
def inPlace (n : Node) : Bool :=
  Lower.rendersInPlace n && !(match n with | .element e => e.form == .options | _ => false)

/-- The node of CleanFragmentNodes (sec-cleanfragmentnodes) that a node of `SvelteCore` is: a
    text node with its value, an expression tag, a comment, a node that does not render in place
    (step 1), or another node. -/
def proj : Node → Markup.WNode
  | .text t => .text t.data.toList
  | .expressionTag _ => .expr
  | .comment _ => .comment
  | n => if inPlace n then .other 0 else .hidden

/-- A text node with another value (sec-cleanfragmentnodes steps 3 and 5). -/
def setText (n : Node) (s : List Char) : Node :=
  match n with
  | .text t => .text { t with data := String.ofList s }
  | n => n

theorem proj_text (n : Node) (s : List Char) (h : proj n = .text s) :
    ∃ t, n = .text t ∧ t.data.toList = s := by
  cases n with
  | text t => exact ⟨t, rfl, by simpa [proj] using h⟩
  | expressionTag _ => simp [proj] at h
  | comment _ => simp [proj] at h
  | _ => simp only [proj] at h; split at h <;> simp at h

theorem proj_setText (n : Node) (s s' : List Char) (h : proj n = .text s) :
    proj (setText n s') = .text s' := by
  obtain ⟨t, rfl, _⟩ := proj_text n s h
  simp [setText, proj]

theorem proj_cases (n : Node) :
    (∃ t, n = .text t) ∨ ∃ w, proj n = w ∧ ∀ s, w ≠ .text s := by
  cases n with
  | text t => exact .inl ⟨t, rfl⟩
  | _ =>
    refine .inr ⟨_, rfl, ?_⟩
    intro s h
    simp only [proj] at h
    (try split at h) <;> simp at h

/-- Step 1 of CleanFragmentNodes (sec-cleanfragmentnodes). -/
def step1N (c : Markup.WCtx) (ns : List Node) : List Node :=
  ns.filter fun n => match proj n with
    | .comment => c.preserveComments
    | .hidden => false
    | _ => true

/-- Whether a node is a text node that consists only of white space (sec-cleanfragmentnodes
    step 3). -/
def wsOnlyN (n : Node) : Bool := Markup.wsOnly (proj n)

/-- The start of step 3 (sec-cleanfragmentnodes). -/
def trimLeadN (ns : List Node) : List Node :=
  match ns.dropWhile wsOnlyN with
  | n :: rest => match proj n with
    | .text s => setText n (Markup.trimStart s) :: rest
    | _ => n :: rest
  | [] => []

/-- The end of step 3 (sec-cleanfragmentnodes), from the end of the nodes. -/
def trimTrailN : List Node → List Node
  | [] => []
  | n :: rest =>
    if trimTrailN rest = [] then
      (if wsOnlyN n then [] else match proj n with
        | .text s => [setText n (Markup.trimEnd s)]
        | _ => [n])
    else n :: trimTrailN rest

/-- Step 5 of CleanFragmentNodes (sec-cleanfragmentnodes), with the previous node as step 5 left
    it (the reading of `Markup.step5`). -/
def step5N (r : Bool) : Option Markup.WNode → List Node → List Node
  | _, [] => []
  | p, n :: rest => match proj n with
    | .text s =>
      let s' := Markup.fixEnd (rest.head?.map proj) (Markup.fixStart p s)
      (if Markup.keepText r s' then [setText n s'] else []) ++ step5N r (some (.text s')) rest
    | w => n :: step5N r (some w) rest

/-- Whether a value starts with a line feed, optionally preceded by U+000D
    (markup.whitespace.pre-newline). -/
def startsNl : List Char → Bool
  | '\n' :: _ => true
  | '\r' :: '\n' :: _ => true
  | _ => false

/-- A value without the line feed (optionally preceded by U+000D) at its start
    (markup.whitespace.pre-newline). -/
def stripNl : List Char → List Char
  | '\n' :: r => r
  | '\r' :: '\n' :: r => r
  | s => s

/-- Step 7 of CleanFragmentNodes as markup.whitespace.pre-newline requires it
    (sec-cleanfragmentnodes): when the parent is a `pre` element and the first node is a text
    node whose value starts with a line feed (optionally preceded by U+000D), that line feed is
    removed from the value, and the node is removed when its value is then empty. Step 7 was
    corrected to this (it removed only a text node whose value is exactly U+000A or U+000D U+000A),
    and `Markup.step7` now follows it too; `step7P` is kept as the version on which the theorems
    below were proved. -/
def step7P (c : Markup.WCtx) (ns : List Markup.WNode) : List Markup.WNode :=
  match ns with
  | .text s :: rest =>
    if c.parentPre && startsNl s then
      (if stripNl s = [] then rest else .text (stripNl s) :: rest)
    else ns
  | _ => ns

/-- CleanFragmentNodes (sec-cleanfragmentnodes) with the step 7 of markup.whitespace.pre-newline
    (`step7P`): `Markup.clean` otherwise. -/
def cleanP (c : Markup.WCtx) (ns : List Markup.WNode) : List Markup.WNode :=
  if c.preserved then step7P c (Markup.step1 c ns) else Markup.clean c ns

/-- Step 7 of CleanFragmentNodes (sec-cleanfragmentnodes, markup.whitespace.pre-newline), as
    `step7P`, on the nodes of `SvelteCore`. -/
def step7N (c : Markup.WCtx) (ns : List Node) : List Node :=
  match ns with
  | n :: rest => match proj n with
    | .text s =>
      if c.parentPre && startsNl s then
        (if stripNl s = [] then rest else setText n (stripNl s) :: rest)
      else ns
    | _ => ns
  | [] => []

/-- CleanFragmentNodes (sec-cleanfragmentnodes) on the nodes of `SvelteCore`, with the step 7 of
    markup.whitespace.pre-newline. -/
def cleanN (c : Markup.WCtx) (ns : List Node) : List Node :=
  if c.preserved then step7N c (step1N c ns)
  else step5N c.removable none (trimTrailN (trimLeadN (step1N c ns)))

/-! ### The projection commutes with every step -/

theorem step1N_proj (c : Markup.WCtx) (ns : List Node) :
    (step1N c ns).map proj = Markup.step1 c (ns.map proj) := by
  unfold step1N Markup.step1
  rw [List.filter_map]
  rfl

theorem dropWhile_map_proj (ns : List Node) :
    (ns.dropWhile wsOnlyN).map proj = (ns.map proj).dropWhile Markup.wsOnly := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.dropWhile_cons, List.map_cons, wsOnlyN]
    split <;> simp_all

theorem trimLeadN_proj (ns : List Node) : (trimLeadN ns).map proj = Markup.trimLead (ns.map proj) := by
  unfold trimLeadN Markup.trimLead
  rw [← dropWhile_map_proj]
  cases h : ns.dropWhile wsOnlyN with
  | nil => rfl
  | cons n rest =>
    simp only [List.map_cons]
    cases hp : proj n with
    | text s => simp [proj_setText n s _ hp]
    | _ => simp [hp]

theorem trimTrail_one (n : Node) :
    (if wsOnlyN n = true then [] else match proj n with
      | .text s => [setText n (Markup.trimEnd s)]
      | _ => [n]).map proj =
    (if Markup.wsOnly (proj n) = true then [] else match proj n with
      | .text s => [Markup.WNode.text (Markup.trimEnd s)]
      | w => [w]) := by
  rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
  · by_cases h : Markup.wsOnly (.text t.data.toList) = true <;> simp [proj, wsOnlyN, setText, h]
  · simp only [wsOnlyN, hw]
    cases w with
    | text s => exact absurd rfl (hnt s)
    | _ => simp [Markup.wsOnly, hw]

theorem trimTrailN_proj : ∀ ns : List Node, (trimTrailN ns).map proj = Markup.trimTrail (ns.map proj)
  | [] => rfl
  | n :: rest => by
    have ih := trimTrailN_proj rest
    simp only [trimTrailN, List.map_cons, Markup.trimTrail]
    have he : (trimTrailN rest = []) ↔ (Markup.trimTrail (rest.map proj) = []) := by
      rw [← ih]; simp
    by_cases h0 : trimTrailN rest = []
    · have h1 : Markup.trimTrail (rest.map proj) = [] := he.mp h0
      simp only [h0, h1, ↓reduceIte]
      exact trimTrail_one n
    · have h1 : ¬ Markup.trimTrail (rest.map proj) = [] := fun h => h0 (he.mpr h)
      simp only [h0, h1, ↓reduceIte, List.map_cons, ih]

theorem step5N_proj (r : Bool) : ∀ (p : Option Markup.WNode) (ns : List Node),
    (step5N r p ns).map proj = Markup.step5 r p (ns.map proj)
  | _, [] => rfl
  | p, n :: rest => by
    have ih := fun q => step5N_proj r q rest
    simp only [step5N, List.map_cons]
    rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj, Markup.step5, List.map_append, ih, List.head?_map]
      split <;> simp [proj, setText]
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => simp [Markup.step5, ih, hw]

theorem step7N_proj (c : Markup.WCtx) (ns : List Node) :
    (step7N c ns).map proj = step7P c (ns.map proj) := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    simp only [step7N, List.map_cons, step7P]
    rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj]
      split
      · split <;> simp [proj, setText]
      · rfl
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => simp [hw]

/-- **The white space processing of the lowering is CleanFragmentNodes** (sec-cleanfragmentnodes):
    the projection of `cleanN c ns` is what `cleanP`, the model of the clause with the step 7 of
    markup.whitespace.pre-newline, gives for the projection of `ns`; the lowering that `render`
    uses (`SvelteRender/UnifyLower.lean`) applies `cleanN` to every fragment. -/
theorem cleanN_proj (c : Markup.WCtx) (ns : List Node) :
    (cleanN c ns).map proj = cleanP c (ns.map proj) := by
  unfold cleanN cleanP Markup.clean
  split
  · rw [step7N_proj, step1N_proj]
  · rw [step5N_proj, trimTrailN_proj, trimLeadN_proj, step1N_proj]

/-- `cleanP` is `Markup.clean`, the model of CleanFragmentNodes (sec-cleanfragmentnodes), unless
    white space is preserved and the parent is a `pre` element (and then too, since step 7 was
    corrected, but this is not stated here). -/
theorem cleanP_clean (c : Markup.WCtx) (ns : List Markup.WNode)
    (h : c.preserved = false ∨ c.parentPre = false) : cleanP c ns = Markup.clean c ns := by
  unfold cleanP Markup.clean
  rcases h with h | h
  · simp [h]
  · split
    · have e1 : ∀ l, step7P c l = l := by intro l; unfold step7P; split <;> simp [h]
      have e2 : ∀ l, Markup.step7 c l = l := by intro l; unfold Markup.step7; split <;> simp [h]
      rw [e1, e2]
    · rfl

/-! ### `pre` elements -/

/-- The content of a fragment as code points and other nodes (sec-whitespace): the values of
    its text nodes in order, with the other nodes between them. -/
def content (ws : List Markup.WNode) : List (Sum Char Markup.WNode) :=
  ws.flatMap fun w => match w with
    | .text s => s.map Sum.inl
    | n => [Sum.inr n]

/-- **A leading line feed of a `pre` element is not content** (markup.whitespace.pre-newline,
    sec-cleanfragmentnodes step 7): when white space is preserved, the parent is a `pre` element
    and the first node that step 1 keeps is a text node whose value is a line feed (optionally
    preceded by U+000D) followed by `s`, the content of the result is the content of the nodes
    of step 1 without that line feed. -/
theorem cleanN_pre_newline (c : Markup.WCtx) (hp : c.preserved = true) (hpre : c.parentPre = true)
    (ns : List Node) (lf s : List Char) (rest : List Markup.WNode)
    (hlf : lf = ['\n'] ∨ lf = ['\r', '\n'])
    (h : (step1N c ns).map proj = .text (lf ++ s) :: rest) :
    content ((cleanN c ns).map proj) = content (.text s :: rest) := by
  rw [cleanN_proj]
  unfold cleanP
  rw [← step1N_proj, h]
  simp only [hp, ↓reduceIte, step7P, hpre, Bool.true_and]
  have hs : startsNl (lf ++ s) = true := by rcases hlf with rfl | rfl <;> rfl
  have hst : stripNl (lf ++ s) = s := by rcases hlf with rfl | rfl <;> rfl
  simp only [hs, ↓reduceIte, hst]
  split
  · rename_i he; subst he; simp [content]
  · rfl

/-- **Preserved white space is kept** (markup.whitespace.pre, markup.whitespace.preserve-option,
    markup.whitespace.pre-newline-value, sec-cleanfragmentnodes steps 2 and 7): when white space
    is preserved and the first node that step 1 keeps is not a text node of a `pre` element that
    starts with a line feed (for example it is an expression tag, whose value is then content
    with its line feed), the result is the nodes of step 1, unchanged. -/
theorem cleanN_pre_kept (c : Markup.WCtx) (hp : c.preserved = true) (ns : List Node)
    (h : ∀ s rest, (step1N c ns).map proj = .text s :: rest →
      c.parentPre = false ∨ startsNl s = false) :
    (cleanN c ns).map proj = (step1N c ns).map proj := by
  rw [cleanN_proj]
  unfold cleanP
  rw [← step1N_proj]
  simp only [hp, ↓reduceIte]
  unfold step7P
  split
  · rename_i s rest he
    rcases h s rest he with h1 | h1 <;> simp [h1, he]
  · rfl

/-! ### Nodes other than text nodes are kept -/

/-- Whether a node is a text node (sec-cleanfragmentnodes). -/
def isTextN : Node → Bool
  | .text _ => true
  | _ => false

theorem isTextN_setText (n : Node) (s : List Char) : isTextN (setText n s) = isTextN n := by
  cases n <;> rfl

theorem proj_text_isText (n : Node) (s : List Char) (h : proj n = .text s) : isTextN n = true := by
  obtain ⟨t, rfl, _⟩ := proj_text n s h; rfl

theorem proj_not_text_isText (n : Node) (h : ∀ s, proj n ≠ .text s) : isTextN n = false := by
  cases n with
  | text t => exact absurd rfl (h t.data.toList)
  | _ => rfl

theorem wsOnly_isText (n : Node) (h : wsOnlyN n = true) : isTextN n = true := by
  unfold wsOnlyN at h
  cases hp : proj n with
  | text s => exact proj_text_isText n s hp
  | _ => simp [hp, Markup.wsOnly] at h

theorem dropWhile_others (ns : List Node) :
    (ns.dropWhile wsOnlyN).filter (fun n => !isTextN n) = ns.filter (fun n => !isTextN n) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : wsOnlyN n = true
    · simp [h, ih, wsOnly_isText n h]
    · simp [h]

theorem trimLeadN_others (ns : List Node) :
    (trimLeadN ns).filter (fun n => !isTextN n) = ns.filter (fun n => !isTextN n) := by
  rw [← dropWhile_others ns]
  unfold trimLeadN
  generalize ns.dropWhile wsOnlyN = l
  cases l with
  | nil => rfl
  | cons n rest =>
    simp only
    rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp [proj, setText, isTextN]
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => rfl

/-- The last node of step 3 at the end, as a list of zero or one node. -/
theorem trimTrail_last (n : Node) :
    (if wsOnlyN n = true then [] else match proj n with
      | .text s => [setText n (Markup.trimEnd s)]
      | _ => [n]).filter (fun n => !isTextN n) = [n].filter (fun n => !isTextN n) ∧
    ∀ x ∈ (if wsOnlyN n = true then [] else match proj n with
      | .text s => [setText n (Markup.trimEnd s)]
      | _ => [n]), (x = n ∧ isTextN n = false) ∨ ∃ s, x = setText n s ∧ isTextN n = true := by
  rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
  · by_cases h : wsOnlyN (.text t) = true
    · simp [h, isTextN]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, proj]
      refine ⟨by simp [setText, isTextN], ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      exact .inr ⟨_, hx, rfl⟩
  · have hnot : wsOnlyN n = false := by
      unfold wsOnlyN; rw [hw]; cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => rfl
    have hnt' := proj_not_text_isText n (by rw [hw]; exact hnt)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hw]
    cases w with
    | text s => exact absurd rfl (hnt s)
    | _ =>
      refine ⟨trivial, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      exact .inl ⟨hx, hnt'⟩

theorem trimTrailN_others : ∀ ns : List Node,
    (trimTrailN ns).filter (fun n => !isTextN n) = ns.filter (fun n => !isTextN n)
  | [] => rfl
  | n :: rest => by
    have ih := trimTrailN_others rest
    simp only [trimTrailN]
    split
    · rename_i h0
      rw [h0] at ih
      have hr : rest.filter (fun n => !isTextN n) = [] := by rw [← ih]; rfl
      rw [(trimTrail_last n).1, List.filter_cons, List.filter_cons, hr]
      rfl
    · rw [List.filter_cons, List.filter_cons, ih]

theorem step5N_others (r : Bool) : ∀ (p : Option Markup.WNode) (ns : List Node),
    (step5N r p ns).filter (fun n => !isTextN n) = ns.filter (fun n => !isTextN n)
  | _, [] => rfl
  | p, n :: rest => by
    have ih := fun q => step5N_others r q rest
    simp only [step5N]
    rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj, List.filter_append, ih]
      split <;> simp [setText, isTextN]
    · have hnt' := proj_not_text_isText n (by rw [hw]; exact hnt)
      rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => simp [hnt', ih]

theorem step7N_others (c : Markup.WCtx) (ns : List Node) :
    (step7N c ns).filter (fun n => !isTextN n) = ns.filter (fun n => !isTextN n) := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    simp only [step7N]
    rcases proj_cases n with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj]
      split
      · split <;> simp [isTextN, setText]
      · rfl
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => rfl

/-- **White space processing keeps every other node** (markup.whitespace.interior,
    markup.whitespace.nbsp, sec-cleanfragmentnodes): the nodes of the result that are not text
    nodes are exactly the nodes that step 1 keeps and that are not text nodes, the same nodes in
    the same order. -/
theorem cleanN_others (c : Markup.WCtx) (ns : List Node) :
    (cleanN c ns).filter (fun n => !isTextN n) = (step1N c ns).filter (fun n => !isTextN n) := by
  unfold cleanN
  split
  · exact step7N_others c _
  · rw [step5N_others, trimTrailN_others, trimLeadN_others]

/-! ### Text nodes of the result come from text nodes of the input -/

/-- Every node of `out` is a node of `ns` that is not a text node, or a text node of `ns` with
    possibly another value (sec-cleanfragmentnodes only removes nodes and changes values). -/
def From (ns out : List Node) : Prop :=
  ∀ n ∈ out, (n ∈ ns ∧ isTextN n = false) ∨ ∃ t ∈ ns, ∃ s, n = setText t s ∧ isTextN t = true

theorem setText_setText (n : Node) (s s' : List Char) : setText (setText n s) s' = setText n s' := by
  cases n <;> rfl

theorem isTextN_self (n : Node) (h : isTextN n = true) : ∃ s, n = setText n s := by
  cases n with
  | text t => exact ⟨t.data.toList, by simp [setText]⟩
  | _ => simp [isTextN] at h

theorem From_trans {a b c : List Node} (h1 : From a b) (h2 : From b c) : From a c := by
  intro n hn
  rcases h2 n hn with ⟨hb, hnt⟩ | ⟨t, ht, s, rfl, htt⟩
  · rcases h1 n hb with h | ⟨t, ht, s, rfl, htt⟩
    · exact .inl h
    · exact .inr ⟨t, ht, s, rfl, htt⟩
  · rcases h1 t ht with ⟨_, hnt⟩ | ⟨t', ht', s', rfl, htt'⟩
    · rw [hnt] at htt; cases htt
    · exact .inr ⟨t', ht', s, by rw [setText_setText], htt'⟩

theorem From_sub {a b : List Node} (h : ∀ x ∈ b, x ∈ a) : From a b := by
  intro n hn
  cases ht : isTextN n
  · exact .inl ⟨h n hn, rfl⟩
  · obtain ⟨s, hs⟩ := isTextN_self n ht
    exact .inr ⟨n, h n hn, s, hs, ht⟩

theorem From_cons {a b : List Node} (x : Node) (h : From a b) : From (x :: a) b := by
  intro n hn
  rcases h n hn with ⟨h1, h2⟩ | ⟨t, ht, s, h3, h4⟩
  · exact .inl ⟨List.mem_cons_of_mem _ h1, h2⟩
  · exact .inr ⟨t, List.mem_cons_of_mem _ ht, s, h3, h4⟩

theorem From_append {a b c : List Node} (h1 : From a b) (h2 : From a c) : From a (b ++ c) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact h1 n h
  · exact h2 n h

theorem From_head (x : Node) (rest : List Node) : From (x :: rest) [x] :=
  From_sub (fun y hy => by rw [List.mem_singleton] at hy; rw [hy]; exact List.mem_cons_self ..)

theorem From_text (x : Node) (rest : List Node) (s : List Char) (hx : isTextN x = true) :
    From (x :: rest) [setText x s] := by
  intro n hn
  rw [List.mem_singleton] at hn
  exact .inr ⟨x, List.mem_cons_self .., s, hn, hx⟩

theorem trimLeadN_from (ns : List Node) : From ns (trimLeadN ns) := by
  have hsub : ∀ x ∈ ns.dropWhile wsOnlyN, x ∈ ns := fun x hx => (List.dropWhile_sublist _).subset hx
  have hfrom : From ns (ns.dropWhile wsOnlyN) := From_sub hsub
  unfold trimLeadN
  revert hfrom
  generalize ns.dropWhile wsOnlyN = l
  intro hfrom
  cases l with
  | nil => intro n hn; cases hn
  | cons m rest =>
    simp only
    rcases proj_cases m with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj]
      have h1 : From (Node.text t :: rest) (setText (.text t) (Markup.trimStart t.data.toList) :: rest) :=
        From_append (b := [_]) (From_text (.text t) rest _ rfl) (From_cons _ (From_sub (fun x hx => hx)))
      exact From_trans hfrom h1
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => exact hfrom

theorem trimTrailN_from : ∀ ns : List Node, From ns (trimTrailN ns)
  | [] => by intro n hn; cases hn
  | m :: rest => by
    have ih := trimTrailN_from rest
    simp only [trimTrailN]
    split
    · intro n hn
      rcases (trimTrail_last m).2 n hn with ⟨rfl, h⟩ | ⟨s, rfl, h⟩
      · exact .inl ⟨List.mem_cons_self .., h⟩
      · exact .inr ⟨m, List.mem_cons_self .., s, rfl, h⟩
    · exact From_append (b := [m]) (From_head m rest) (From_cons m ih)

theorem step5N_from (r : Bool) : ∀ (p : Option Markup.WNode) (ns : List Node), From ns (step5N r p ns)
  | _, [] => by intro n hn; cases hn
  | p, m :: rest => by
    have ih := fun q => From_cons m (step5N_from r q rest)
    simp only [step5N]
    rcases proj_cases m with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj]
      apply From_append _ (ih _)
      split
      · exact From_text _ _ _ rfl
      · intro n hn; cases hn
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => exact From_append (b := [m]) (From_head m rest) (ih _)

theorem step7N_from (c : Markup.WCtx) (ns : List Node) : From ns (step7N c ns) := by
  cases ns with
  | nil => intro n hn; cases hn
  | cons m rest =>
    simp only [step7N]
    rcases proj_cases m with ⟨t, rfl⟩ | ⟨w, hw, hnt⟩
    · simp only [proj]
      split
      · split
        · exact From_cons _ (From_sub (fun x hx => hx))
        · exact From_append (b := [_]) (From_text (.text t) rest _ rfl)
            (From_cons _ (From_sub (fun x hx => hx)))
      · exact From_sub (fun x hx => hx)
    · rw [hw]
      cases w with
      | text s => exact absurd rfl (hnt s)
      | _ => exact From_sub (fun x hx => hx)

theorem step1N_from (c : Markup.WCtx) (ns : List Node) : From ns (step1N c ns) :=
  From_sub (fun _ hx => (List.mem_filter.mp hx).1)

/-- **White space processing creates no node** (sec-cleanfragmentnodes): every node of the
    result is a node of the input that is not a text node, or a text node of the input whose
    value white space processing changed (`setText`). -/
theorem cleanN_from (c : Markup.WCtx) (ns : List Node) : From ns (cleanN c ns) := by
  unfold cleanN
  split
  · exact From_trans (step1N_from c ns) (step7N_from c _)
  · exact From_trans (step1N_from c ns) (From_trans (trimLeadN_from _)
      (From_trans (trimTrailN_from _) (step5N_from _ _ _)))

/-! ### The theorems of the clause, for the nodes of `SvelteCore` -/

theorem step7P_sig (c : Markup.WCtx) (ns : List Markup.WNode) :
    (step7P c ns).flatMap Markup.sig = ns.flatMap Markup.sig := by
  unfold step7P
  split
  · rename_i s rest
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hs : (s.filter (fun c => !Markup.isWs c)) = (stripNl s).filter (fun c => !Markup.isWs c) := by
        unfold stripNl
        split <;> simp [Markup.isWs]
      split
      · rename_i he
        rw [he] at hs
        simp [Markup.sig, hs]
      · simp [Markup.sig, hs]
    · rfl
  · rfl

/-- **White space processing changes only white space** (markup.whitespace.nbsp,
    markup.whitespace.server), for the lowering: `Markup.clean_sig` through `cleanN_proj`, and the
    line feed of step 7 is white space. -/
theorem cleanN_sig (c : Markup.WCtx) (ns : List Node) :
    ((cleanN c ns).map proj).flatMap Markup.sig = ((step1N c ns).map proj).flatMap Markup.sig := by
  rw [cleanN_proj, step1N_proj]
  unfold cleanP
  split
  · exact step7P_sig c _
  · exact Markup.clean_sig c _

/-- **The start of every fragment is trimmed** (markup.whitespace.trim-edges), for the lowering. -/
theorem cleanN_head (c : Markup.WCtx) (hp : c.preserved = false) (ns : List Node) (t : Text)
    (rest : List Node) (h : cleanN c ns = .text t :: rest) :
    ∃ x xs, t.data.toList = x :: xs ∧ Markup.isWs x = false := by
  have := congrArg (List.map proj) h
  rw [cleanN_proj, cleanP_clean c _ (.inl hp)] at this
  exact Markup.clean_head c hp _ _ _ this

/-- **Removable single spaces are removed** (markup.whitespace.removable), for the lowering: no
    text node of the result is a single U+0020 when single spaces are removable. -/
theorem cleanN_removable (c : Markup.WCtx) (hp : c.preserved = false) (hr : c.removable = true)
    (ns : List Node) (t : Text) (ht : Node.text t ∈ cleanN c ns) : t.data.toList ≠ [' '] := by
  intro h
  have hm : proj (.text t) ∈ (cleanN c ns).map proj := List.mem_map_of_mem ht
  rw [cleanN_proj, cleanP_clean c _ (.inl hp)] at hm
  simp only [proj, h] at hm
  exact Markup.clean_removable c hp hr _ hm

end SvelteRender.Unify
