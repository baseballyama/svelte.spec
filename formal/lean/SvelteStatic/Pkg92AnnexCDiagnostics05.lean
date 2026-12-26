/-
  Annex D.5 (SvelteStatic), work package 92-annex-c-diagnostics-05: the accessibility diagnostics
  of a component as a whole (sec-a11y-diagnostics, sec-a11y-applicability), part 1: which
  `svelte-ignore` comments apply to a checked element (a11y.ignore).

  `Occurs` says, without the walk of the model, where an element is in the template and which
  comments apply to it or to a node that encloses it: at every node of the path from the root of
  the component to the element, the comments directly before that node (`AppliesTo`).
  `mem_checkedElements` proves that `checkedElements`, on which `a11yCheck` (the function of the
  subcommand `a11y`) is defined, lists exactly the checked elements with exactly these comments, and
  `ignore` states the requirement.
-/
import SvelteStatic.A11yTheorems
import SvelteStatic.A11yComplete

namespace SvelteStatic.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y

/-! ## The comments that apply to a node (sec-svelte-ignore-scope) -/

/-- The comment data `data` is that of a `svelte-ignore` comment that applies to the node that
    follows `pre` in its fragment (sec-svelte-ignore-scope): only comments and text nodes are between
    the comment and the node. -/
def AppliesTo (pre : List Node) (data : String) : Prop :=
  ∃ a cm b, pre = a ++ Node.comment cm :: b ∧ (∀ n ∈ b, commentOrText n = true) ∧
    isIgnoreComment cm.data = true ∧ cm.data = data

theorem applyingIgnores_append {n : Node} (hn : commentOrText n = false) (pre : List Node) :
    ∀ l, applyingIgnores (l ++ n :: pre) = applyingIgnores pre
  | [] => by
    rw [List.nil_append, applyingIgnores_cons, ignoreData_of_not n hn]; simp
  | m :: l => by
    rw [List.cons_append, applyingIgnores_cons, ite_eq_right, applyingIgnores_append hn pre l]
    simp [hn]

theorem mem_applyingIgnores {pre : List Node} {data : String} :
    data ∈ applyingIgnores pre ↔ AppliesTo pre data := by
  induction pre with
  | nil =>
    simp only [applyingIgnores, List.reverse_nil, List.takeWhile_nil, List.flatMap_nil,
      List.not_mem_nil, false_iff]
    rintro ⟨a, cm, b, h, _⟩
    cases a <;> cases h
  | cons m pre ih =>
    rw [applyingIgnores_cons]
    constructor
    · intro h
      have tail : data ∈ applyingIgnores pre → AppliesTo (m :: pre) data := fun h => by
        obtain ⟨a, cm, b, rfl, h'⟩ := ih.mp h
        exact ⟨m :: a, cm, b, rfl, h'⟩
      split at h
      · rename_i ha
        rcases List.mem_append.mp h with h | h
        · cases m with
          | comment cm =>
            simp only [ignoreData] at h
            split at h
            · rename_i hi
              rw [List.mem_singleton] at h
              exact ⟨[], cm, pre, rfl, fun n hn => List.all_eq_true.mp ha n hn, hi, h.symm⟩
            · cases h
          | _ => cases h
        · exact tail h
      · exact tail h
    · rintro ⟨a, cm, b, h, hb, hi, hd⟩
      cases a with
      | nil =>
        cases h
        rw [ite_eq_left (List.all_eq_true.mpr hb)]
        exact List.mem_append_left _ (by subst hd; simp [ignoreData, hi])
      | cons x a =>
        cases h
        have : data ∈ applyingIgnores (a ++ Node.comment cm :: b) := ih.mpr ⟨a, cm, b, rfl, hb, hi, hd⟩
        split
        · exact List.mem_append_right _ this
        · exact this

/-! ## The fragments directly inside a node, and occurrences -/

/-- The fragments directly inside a node, with the ancestors of their nodes when those of the node
    are `anc` (sec-fragments-syntax): the content of an element of any form (a regular element, a
    component, a special element), a branch or the else fragment of an `if` block, the body or the
    else fragment of an `each` block, one of the three fragments of an `await` block, and the body
    of a `key` block or of a snippet. -/
inductive Inside (anc : List Anc) : Node → List Anc → List Node → Prop where
  | element (e : Element) : Inside anc (.element e) (childAnc e anc) e.children
  | ifBranch (b : IfBlock) {br : IfBranch} : br ∈ b.branches →
      Inside anc (.ifBlock b) (Anc.block .if_ :: anc) br.body
  | ifElse (b : IfBlock) {f : List Node} : b.alternate = some f →
      Inside anc (.ifBlock b) (Anc.block .if_ :: anc) f
  | eachBody (b : EachBlock) : Inside anc (.eachBlock b) (Anc.block .each :: anc) b.body
  | eachElse (b : EachBlock) {f : List Node} : b.fallback = some f →
      Inside anc (.eachBlock b) (Anc.block .each :: anc) f
  | awaitPending (b : AwaitBlock) {f : List Node} : b.pending = some f →
      Inside anc (.awaitBlock b) (Anc.block .await :: anc) f
  | awaitThen (b : AwaitBlock) {cl : AwaitClause} : b.thenClause = some cl →
      Inside anc (.awaitBlock b) (Anc.block .await :: anc) cl.body
  | awaitCatch (b : AwaitBlock) {cl : AwaitClause} : b.catchClause = some cl →
      Inside anc (.awaitBlock b) (Anc.block .await :: anc) cl.body
  | key (b : KeyBlock) : Inside anc (.keyBlock b) (Anc.block .key :: anc) b.body
  | snippet (b : SnippetBlock) : Inside anc (.snippetBlock b) (Anc.block .snippet :: anc) b.body

/-- `Occurs anc inh ns e ancE cs` (a11y.ignore, sec-svelte-ignore-scope): the element `e` occurs in
    the fragment `ns` or, at any depth, in a fragment inside one of its nodes; `ancE` are its
    ancestors, and `cs` the data of the `svelte-ignore` comments that apply to it, when `anc` are the
    ancestors of the nodes of `ns` and `inh` the data of the comments that apply to nodes that
    enclose `ns`. At each node of the path from `ns` to the element, the comments that apply to
    that node are added; no other comment of the template is mentioned: neither those before a
    sibling, nor those in another branch of a block, nor those inside `e`. -/
inductive Occurs : List Anc → List String → List Node → Element → List Anc → List String → Prop where
  | here {anc : List Anc} {inh : List String} (pre : List Node) (e : Element) (post : List Node) :
      Occurs anc inh (pre ++ .element e :: post) e anc (inh ++ applyingIgnores pre)
  | inside {anc : List Anc} {inh : List String} (pre : List Node) (n : Node) (post : List Node)
      {anc' : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {cs : List String} :
      Inside anc n anc' ns → Occurs anc' (inh ++ applyingIgnores pre) ns e ancE cs →
      Occurs anc inh (pre ++ n :: post) e ancE cs

/-! ## The walk of the model -/

theorem mem_occBranches (anc : List Anc) (ign : List String) (o : Occ) :
    ∀ bs : List IfBranch, o ∈ occBranches anc ign bs ↔ ∃ br ∈ bs, o ∈ occNodes anc ign [] br.body
  | [] => by simp [occBranches]
  | b :: bs => by simp [occBranches, occBranch_eq, mem_occBranches anc ign o bs]

/-- The checked elements of a node: the node itself, if it is a checked element, and those of the
    fragments inside it, which receive the data `ign` of the node. -/
theorem mem_occNode (anc : List Anc) (ign : List String) (n : Node) (o : Occ) :
    o ∈ occNode anc ign n ↔
      (∃ e, n = .element e ∧ isChecked anc e = true ∧ o = ⟨⟨e, anc⟩, ign⟩) ∨
      ∃ anc' ns, Inside anc n anc' ns ∧ o ∈ occNodes anc' ign [] ns := by
  constructor
  · intro h
    cases n with
    | element e =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      simp only [occNode, occElement, List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i hc
          exact .inl ⟨_, rfl, hc, List.mem_singleton.mp h⟩
        · cases h
      · exact .inr ⟨_, _, .element _, h⟩
    | ifBlock b =>
      obtain ⟨bs, alt, sp⟩ := b
      simp only [occNode, occIf, List.mem_append, mem_occBranches] at h
      rcases h with ⟨br, hb, h⟩ | h
      · exact .inr ⟨_, _, .ifBranch _ hb, h⟩
      · cases alt with
        | none => cases h
        | some f => exact .inr ⟨_, _, .ifElse _ rfl, h⟩
    | eachBlock b =>
      obtain ⟨_, _, _, _, body, fb, _⟩ := b
      simp only [occNode, occEach, List.mem_append] at h
      rcases h with h | h
      · exact .inr ⟨_, _, .eachBody _, h⟩
      · cases fb with
        | none => cases h
        | some f => exact .inr ⟨_, _, .eachElse _ rfl, h⟩
    | awaitBlock b =>
      obtain ⟨_, p, th, ca, _⟩ := b
      simp only [occNode, occAwait, List.mem_append] at h
      rcases h with (h | h) | h
      · cases p with
        | none => cases h
        | some f => exact .inr ⟨_, _, .awaitPending _ rfl, h⟩
      · cases th with
        | none => cases h
        | some cl => cases cl; exact .inr ⟨_, _, .awaitThen _ rfl, h⟩
      · cases ca with
        | none => cases h
        | some cl => cases cl; exact .inr ⟨_, _, .awaitCatch _ rfl, h⟩
    | keyBlock b => cases b; exact .inr ⟨_, _, .key _, h⟩
    | snippetBlock b => cases b; exact .inr ⟨_, _, .snippet _, h⟩
    | _ => cases h
  · rintro (⟨e, rfl, hc, rfl⟩ | ⟨anc', ns, hi, h⟩)
    · obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      simp only [occNode, occElement, List.mem_append]
      exact .inl (by simp [hc])
    · cases hi with
      | element e =>
        obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
        simp only [occNode, occElement, List.mem_append]
        exact .inr h
      | ifBranch b hb =>
        obtain ⟨bs, alt, sp⟩ := b
        simp only [occNode, occIf, List.mem_append, mem_occBranches]
        exact .inl ⟨_, hb, h⟩
      | ifElse b hf =>
        obtain ⟨bs, alt, sp⟩ := b
        cases hf
        simp only [occNode, occIf, List.mem_append]
        exact .inr h
      | eachBody b =>
        obtain ⟨_, _, _, _, body, fb, _⟩ := b
        simp only [occNode, occEach, List.mem_append]
        exact .inl h
      | eachElse b hf =>
        obtain ⟨_, _, _, _, body, fb, _⟩ := b
        cases hf
        simp only [occNode, occEach, List.mem_append]
        exact .inr h
      | awaitPending b hf =>
        obtain ⟨_, p, th, ca, _⟩ := b
        cases hf
        simp only [occNode, occAwait, List.mem_append]
        exact .inl (.inl h)
      | awaitThen b hf =>
        rename_i cl
        obtain ⟨_, p, th, ca, _⟩ := b
        cases cl
        cases hf
        simp only [occNode, occAwait, List.mem_append]
        exact .inl (.inr h)
      | awaitCatch b hf =>
        rename_i cl
        obtain ⟨_, p, th, ca, _⟩ := b
        cases cl
        cases hf
        simp only [occNode, occAwait, List.mem_append]
        exact .inr h
      | key b => cases b; exact h
      | snippet b => cases b; exact h

/-- A list with a node that is neither a comment nor a text node, split at the first one. -/
theorem split_first : ∀ ns : List Node, ns.all commentOrText = true ∨
    ∃ pre n post, ns = pre ++ n :: post ∧ pre.all commentOrText = true ∧ commentOrText n = false
  | [] => .inl rfl
  | m :: ns => by
    cases hm : commentOrText m with
    | false => exact .inr ⟨[], m, ns, rfl, rfl, hm⟩
    | true =>
      rcases split_first ns with h | ⟨pre, n, post, rfl, h, hn⟩
      · exact .inl (by simp [hm, h])
      · exact .inr ⟨m :: pre, n, post, rfl, by simp [hm, h], hn⟩

/-- The checked elements of a fragment are those of its nodes, each with the inherited data and the
    data of the comments that apply to the node (sec-svelte-ignore-scope). -/
theorem mem_occNodes (anc : List Anc) (ign : List String) (o : Occ) : ∀ (k : Nat) (ns : List Node),
    ns.length ≤ k → (o ∈ occNodes anc ign [] ns ↔
      ∃ pre n post, ns = pre ++ n :: post ∧ o ∈ occNode anc (ign ++ applyingIgnores pre) n)
  | k, ns, hk => by
    constructor
    · intro h
      rcases split_first ns with ha | ⟨pre, n, post, rfl, _, hn⟩
      · rw [occNodes_cot anc ign ns ha] at h; cases h
      · rw [occNodes_split anc ign pre n post hn, List.mem_append, List.mem_append] at h
        rcases h with (h | h) | h
        · rw [occNodes_cot anc ign pre (by assumption)] at h; cases h
        · exact ⟨pre, n, post, rfl, h⟩
        · match k with
          | 0 => simp at hk
          | k + 1 =>
            have hl : post.length ≤ k := by simp at hk; omega
            obtain ⟨pre', n', post', rfl, h'⟩ := (mem_occNodes anc ign o k post hl).mp h
            refine ⟨pre ++ n :: pre', n', post', by simp, ?_⟩
            rw [applyingIgnores_append hn]; exact h'
    · rintro ⟨pre, n, post, rfl, h⟩
      cases hn : commentOrText n with
      | true => cases n <;> first | cases h | cases hn
      | false =>
        rw [occNodes_split anc ign pre n post hn]
        exact List.mem_append_left _ (List.mem_append_right _ h)

/-- A fragment inside a node is smaller than the node. -/
theorem inside_size {anc anc' : List Anc} {n : Node} {ns : List Node} (h : Inside anc n anc' ns) :
    sizeOf ns < sizeOf n := by
  cases h with
  | element e => cases e; simp; omega
  | ifBranch b hb =>
    rename_i br
    obtain ⟨bs, alt, sp⟩ := b
    have := List.sizeOf_lt_of_mem hb
    cases br; simp at this ⊢; omega
  | ifElse b hf => cases b; cases hf; simp; omega
  | eachBody b => cases b; simp; omega
  | eachElse b hf => cases b; cases hf; simp; omega
  | awaitPending b hf => cases b; cases hf; simp; omega
  | awaitThen b hf => rename_i cl; cases b; cases cl; cases hf; simp; omega
  | awaitCatch b hf => rename_i cl; cases b; cases cl; cases hf; simp; omega
  | key b => cases b; simp; omega
  | snippet b => cases b; simp; omega

theorem occurs_of_mem (o : Occ) : ∀ (k : Nat) (ns : List Node), sizeOf ns ≤ k →
    ∀ (anc : List Anc) (inh : List String), o ∈ occNodes anc inh [] ns →
      isChecked o.elem.anc o.elem.e = true ∧ Occurs anc inh ns o.elem.e o.elem.anc o.ignores
  | 0, ns, hk, _, _, _ => by cases ns <;> simp at hk
  | k + 1, ns, hk, anc, inh, h => by
    obtain ⟨pre, n, post, rfl, h'⟩ := (mem_occNodes anc inh o _ ns (Nat.le_refl _)).mp h
    rcases (mem_occNode _ _ _ _).mp h' with ⟨e, rfl, hc, rfl⟩ | ⟨anc', ns', hi, h⟩
    · exact ⟨hc, .here pre e post⟩
    · have h1 := inside_size hi
      have h2 := List.sizeOf_lt_of_mem (show n ∈ pre ++ n :: post by simp)
      obtain ⟨h3, h4⟩ := occurs_of_mem o k ns' (by omega) _ _ h
      exact ⟨h3, .inside pre n post hi h4⟩

theorem mem_of_occurs {anc : List Anc} {inh : List String} {ns : List Node} {e : Element}
    {ancE : List Anc} {cs : List String} (h : Occurs anc inh ns e ancE cs)
    (hc : isChecked ancE e = true) : (⟨⟨e, ancE⟩, cs⟩ : Occ) ∈ occNodes anc inh [] ns := by
  induction h with
  | here pre e post =>
    exact (mem_occNodes _ _ _ _ _ (Nat.le_refl _)).mpr ⟨pre, _, post, rfl,
      (mem_occNode _ _ _ _).mpr (.inl ⟨e, rfl, hc, rfl⟩)⟩
  | inside pre n post hi _ ih =>
    exact (mem_occNodes _ _ _ _ _ (Nat.le_refl _)).mpr ⟨pre, n, post, rfl,
      (mem_occNode _ _ _ _).mpr (.inr ⟨_, _, hi, ih hc⟩)⟩

/-- **The checked elements with the comments that apply to them** (a11y.ignore,
    sec-a11y-applicability, sec-svelte-ignore-scope): `checkedElements` lists an element with the
    comment data `cs` exactly when it is a checked element that occurs in the template and `cs` is
    the data of the comments that apply to it or to a node on the path to it (`Occurs`). -/
theorem mem_checkedElements (c : Component) (o : Occ) :
    o ∈ checkedElements c ↔ isChecked o.elem.anc o.elem.e = true ∧
      Occurs [] [] c.fragment o.elem.e o.elem.anc o.ignores :=
  ⟨occurs_of_mem o _ _ (Nat.le_refl _) _ _, fun h => mem_of_occurs h.2 h.1⟩

/-! ## a11y.ignore -/

/-- The accessibility code is among the ignored codes of the comments with the data `cs`
    (SvelteIgnoreCodes, sec-svelteignorecodes): one of the comments ignores it. -/
theorem ignored_iff (runes : Bool) (cs : List String) (code : A11yCode) :
    ignored runes cs code = true ↔ ∃ data ∈ cs, code.name ∈ Ctx.ignoreCodes runes data := by
  simp [ignored]

/-- The warnings that the checks of one checked element report (a11y.ignore): those of its rules
    whose code no comment that applies to the element ignores. -/
def reportedFor (runes : Bool) (orc : JsText) (o : Occ) : List A11yDiag :=
  (elementWarnings orc o.elem).filterMap fun w =>
    if ignored runes o.ignores w.1.code then none else some ⟨w.1.code, o.elem.e.span⟩

theorem filterMap_flatMap {α β γ : Type} (f : α → List β) (g : β → Option γ) :
    ∀ l : List α, (l.flatMap f).filterMap g = l.flatMap (fun a => (f a).filterMap g)
  | [] => rfl
  | a :: l => by simp [List.filterMap_append, filterMap_flatMap f g l]

/-- **Each warning results from the checks of one checked element** (a11y.ignore): the warnings of a
    component that is not compiled for a renderer module are, element by element in document order,
    those of `reportedFor`, which looks only at the element and the comments that apply to it. -/
theorem a11yCheck_elements (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) (h : ∀ m, rendererModule syn opt c ≠ .module m) :
    a11yCheck syn st o orc opt c =
      (checkedElements c).flatMap (reportedFor (determineMode syn st o c == .runes) orc) := by
  unfold a11yCheck a11yWarnings
  split
  · rename_i m hm; exact absurd hm (h m)
  · unfold a11yRaw
    rw [filterMap_flatMap]
    congr 1
    funext x
    simp only [reportedFor, List.filterMap_map]
    rfl

/-- **a11y.ignore**, for every component, all compile options and all answers of the oracles: a
    warning is reported exactly when the component is not compiled for a renderer module and it
    results from the checks (`Emits`: a rule `r` at a site `s`, an attribute, a token or the element
    itself) of a checked element `e` that occurs in the template, and no `svelte-ignore` comment
    that applies to `e` or to a node that encloses it (`Occurs`) has the code among its ignored
    codes. The site is not mentioned in the condition on the comments, and neither is any comment
    that applies only to another element. -/
theorem ignore (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) (d : A11yDiag) :
    d ∈ a11yCheck syn st o orc opt c ↔ (∀ m, rendererModule syn opt c ≠ .module m) ∧
      ∃ e anc cs, isChecked anc e = true ∧ Occurs [] [] c.fragment e anc cs ∧
        ∃ r s, Emits orc ⟨e, anc⟩ r s ∧
          (∀ data ∈ cs, r.code.name ∉ Ctx.ignoreCodes (determineMode syn st o c == .runes) data) ∧
          d = ⟨r.code, e.span⟩ := by
  unfold a11yCheck
  rw [mem_a11yWarnings]
  refine and_congr_right fun _ => ?_
  have hi : ∀ runes cs code, ignored runes cs code = false ↔
      ∀ data ∈ cs, A11yCode.name code ∉ Ctx.ignoreCodes runes data := by
    intro runes cs code
    rw [← Bool.not_eq_true, ignored_iff]
    simp
  constructor
  · rintro ⟨x, hx, r, s, he, hn, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_checkedElements c x).mp hx
    exact ⟨_, _, _, h1, h2, r, s, he, (hi _ _ _).mp hn, rfl⟩
  · rintro ⟨e, anc, cs, h1, h2, r, s, he, hn, rfl⟩
    exact ⟨⟨⟨e, anc⟩, cs⟩, (mem_checkedElements c _).mpr ⟨h1, h2⟩, r, s, he, (hi _ _ _).mpr hn, rfl⟩

/-- a11y.ignore ("comments that apply only to another element do not suppress it"): a comment
    anywhere inside the content of an element is not among the comments that apply to the
    element: replacing the content of the element changes none of them. -/
theorem occurs_content (anc : List Anc) (inh : List String) (pre post : List Node) (e : Element)
    (ns : List Node) :
    Occurs anc inh (pre ++ .element e :: post) e anc (inh ++ applyingIgnores pre) ∧
    Occurs anc inh (pre ++ .element { e with children := ns } :: post) { e with children := ns } anc
      (inh ++ applyingIgnores pre) := ⟨.here pre e post, .here pre _ post⟩

/-! ## The `figure` example (a11y.ignore, last sentence) -/

theorem figureChildren_comment (e : Element) (a b : List Node) (cm : Comment) :
    figureChildren { e with children := a ++ .comment cm :: b } =
      figureChildren { e with children := a ++ b } := by
  simp [figureChildren]

/-- A comment among the children of an element, wherever it is, changes nothing in the check of
    `a11y_figcaption_index` for the element (a11y.figcaption-index). -/
theorem figcaption_comment (orc : JsText) (e : Element) (anc : List Anc) (a b : List Node)
    (cm : Comment) :
    elementHolds orc ⟨{ e with children := a ++ .comment cm :: b }, anc⟩ .figcaptionIndex =
      elementHolds orc ⟨{ e with children := a ++ b }, anc⟩ .figcaptionIndex := by
  have h := figureChildren_comment e a b cm
  simp only [elementHolds, h]
  rfl

/-- **a11y.ignore, `a11y_figcaption_index`**: let the component have a `figure` element `e` after the
    nodes `pre` of the root fragment, whose checks give `a11y_figcaption_index` without the comment
    `cm` among its children. Then, with the comment placed anywhere among the children (directly
    before the `figcaption`, for example), the warning is reported unless a comment that applies to
    the `figure` ignores the code; whatever `cm` says. -/
theorem ignore_figcaption (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) (hr : ∀ m, rendererModule syn opt c ≠ .module m)
    (pre post a b : List Node) (e : Element) (cm : Comment) (hf : e.form = .regular)
    (hn : e.name = "figure")
    (hc : c.fragment = pre ++ .element { e with children := a ++ .comment cm :: b } :: post)
    (hh : elementHolds orc ⟨{ e with children := a ++ b }, []⟩ .figcaptionIndex = true)
    (hi : ∀ data, AppliesTo pre data → "a11y_figcaption_index" ∉
      Ctx.ignoreCodes (determineMode syn st o c == .runes) data) :
    (⟨.a11y_figcaption_index, e.span⟩ : A11yDiag) ∈ a11yCheck syn st o orc opt c := by
  rw [ignore]
  refine ⟨hr, { e with children := a ++ .comment cm :: b }, [], _, ?_,
    by rw [hc]; exact .here pre _ post, .figcaptionIndex, .element,
    .element (by decide) (by rw [figcaption_comment]; exact hh), ?_, rfl⟩
  · simp [isChecked, isRegular, Ctx.isSlotElement, Ctx.isTitleElement, hf, hn]
    exact .inl (by decide)
  · intro data hd
    have : A11yCode.name (Rule.code .figcaptionIndex) = "a11y_figcaption_index" := by decide +kernel
    rw [this]
    rw [List.nil_append] at hd
    exact hi data (mem_applyingIgnores.mp hd)

/-- a11y.ignore, `a11y_figcaption_index`: a comment before the `figure` that ignores the code
    suppresses the warning for that `figure`. -/
theorem ignore_figure (runes : Bool) (orc : JsText) (e : Element) (inh : List String)
    (pre : List Node) (data : String) (ha : AppliesTo pre data)
    (hi : "a11y_figcaption_index" ∈ Ctx.ignoreCodes runes data) (anc : List Anc) :
    ∀ d ∈ reportedFor runes orc ⟨⟨e, anc⟩, inh ++ applyingIgnores pre⟩,
      d.code ≠ .a11y_figcaption_index := by
  intro d hd hdc
  simp only [reportedFor, List.mem_filterMap] at hd
  obtain ⟨w, _, hw⟩ := hd
  split at hw
  · cases hw
  · rename_i hn
    cases hw
    have hname : A11yCode.name .a11y_figcaption_index = "a11y_figcaption_index" := by decide +kernel
    apply hn
    rw [ignored_iff]
    exact ⟨data, List.mem_append_right _ (mem_applyingIgnores.mpr ha), by simp only at hdc; rw [hdc, hname]; exact hi⟩

end SvelteStatic.Pkg92AnnexCDiagnostics05
