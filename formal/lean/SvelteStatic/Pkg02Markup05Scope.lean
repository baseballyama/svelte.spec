/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: which warnings the `svelte-ignore` comments
  suppress (sec-svelte-ignore-scope), stated on the template (`FragAt`), the source text and the
  syntax of the JavaScript, without the walk of the model.

  `Suppressed` is the union of four relations, one for each rule: `NodeIgnored`, `TextIgnored`,
  `ScriptIgnored`, `JsIgnored`. `mem_checkIgnores` says that `checkIgnores` reports exactly the
  diagnostics of `rawCheck` that are errors, warnings of the parser, or not `Suppressed`.
-/
import SvelteStatic.Pkg02Markup05Check

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg16SpecialElements01 (subFragments)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step FragAt Trivia IgnoreData Knows own_ignores
  fragVisits_place place_fragVisits)

/-! ## The codes of one comment -/

/-- A comment with the data `data` is a `svelte-ignore` comment (markup.ignore.syntax) and its codes
    (SvelteIgnoreCodes) contain `code`. -/
def Ignoring (runes : Bool) (data code : String) : Prop :=
  ∃ text, IgnoreText data text ∧ Ignores runes text code

theorem namesB_iff (runes : Bool) {code : String} (hc : code ∈ warningCodes) (data : String) :
    namesB runes code data = true ↔ Ignoring runes data code := by
  simp only [namesB, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨text, ht⟩ := (isIgnoreComment_iff data).mp h
    exact ⟨text, ht, (ignoreCodes_iff ht runes hc).mp hm⟩
  · rintro ⟨text, ht, hm⟩
    exact ⟨(isIgnoreComment_iff data).mpr ⟨text, ht⟩, (ignoreCodes_iff ht runes hc).mpr hm⟩

theorem Ignoring.isIgnore {runes : Bool} {data code : String} (h : Ignoring runes data code) :
    isIgnoreComment data = true :=
  let ⟨text, ht, _⟩ := h
  (isIgnoreComment_iff data).mpr ⟨text, ht⟩

theorem triviaB_iff (n : Node) : triviaB n = true ↔ Trivia n := by
  cases n <;> simp [triviaB, Trivia]

/-! ## The four rules -/

/-- **markup.ignore.suppress**: the position `sp` lies within a node of a fragment that is neither a
    comment nor a text node, and `code` is among its ignored codes (those of the comments before it with
    only comments and text nodes between) or its inherited codes (the ignored codes of an enclosing
    node; `up` lists them). -/
def NodeIgnored (c : Component) (runes : Bool) (code : String) (sp : Span) : Prop :=
  ∃ up l n r, FragAt c up (l ++ n :: r) ∧ ¬ Trivia n ∧ Within sp (nodeSpan n) ∧
    ∃ s ∈ (⟨l, n⟩ :: up : List Step), ∃ x, IgnoreData s.before x ∧ Ignoring runes x code

/-- **text.warning.bidi-ignore**: a text node of a fragment is at `sp`, and any comment before it in the
    fragment names `bidirectional_control_characters`. -/
def TextIgnored (c : Component) (runes : Bool) (code : String) (sp : Span) : Prop :=
  code = "bidirectional_control_characters" ∧
    ∃ up l t r cm, FragAt c up (l ++ .text t :: r) ∧ t.span = sp ∧ Node.comment cm ∈ l ∧
      Ignoring runes cm.data code

/-- **markup.ignore.script-element**: `sp` lies within the content of a top-level `script` element whose
    comment (`ScriptIgnoreComment`, see `scriptComment_iff`) names the code. -/
def ScriptIgnored (c : Component) (runes : Bool) (code : String) (sp : Span) : Prop :=
  ∃ s ∈ c.scripts, Within sp s.content.span ∧ ∃ data, scriptIgnoreComment c s = some data ∧
    Ignoring runes data code

/-- **markup.ignore.script**: `sp` lies within a node of the JavaScript that a comment precedes which
    names the code. -/
def JsIgnored (src : Array Char) (js : JsFacts) (runes : Bool) (code : String) (sp : Span) : Prop :=
  ∃ k ∈ js.comments, ∃ n ∈ js.targets, Precedes src js k n ∧ Within sp n ∧ Ignoring runes k.data code

/-- A `svelte-ignore` comment suppresses the warning `code` at `sp` (sec-svelte-ignore-scope). -/
def Suppressed (u : UInput) (js : JsFacts) (c : Component) (code : String) (sp : Span) : Prop :=
  NodeIgnored c (u.ctx c).runes code sp ∨ TextIgnored c (u.ctx c).runes code sp ∨
    ScriptIgnored c (u.ctx c).runes code sp ∨ JsIgnored (srcOf c) js (u.ctx c).runes code sp

/-! ## The functions of the model decide the rules -/

theorem nodeIgnores_iff (x : Ctx) {v : FragVisit} {l r : List Node} {n : Node}
    (hv : v.nodes = l ++ n :: r) {up : List Step} (hk : Knows up v) (code : String) :
    code ∈ x.nodeIgnores v l.length ↔ ∃ s ∈ (⟨l, n⟩ :: up : List Step),
      ∃ d, IgnoreData s.before d ∧ code ∈ Ctx.ignoreCodes x.runes d := by
  unfold Ctx.nodeIgnores
  dsimp only
  rw [List.mem_flatMap, hv, List.take_left' rfl]
  simp only [List.mem_append]
  constructor
  · rintro ⟨d, h | h, hc⟩
    · obtain ⟨s, hs, hd⟩ := (hk.ignores d).mp h
      exact ⟨s, List.mem_cons_of_mem _ hs, d, hd, hc⟩
    · exact ⟨_, List.mem_cons_self, d, (own_ignores l d).mp h, hc⟩
  · rintro ⟨s, hs, d, hd, hc⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨d, .inr ((own_ignores l d).mpr hd), hc⟩
    · exact ⟨d, .inl ((hk.ignores d).mpr ⟨s, hs, hd⟩), hc⟩

theorem mem_zipIdx_split {α : Type} {l : List α} {a : α} {i : Nat} :
    (a, i) ∈ l.zipIdx ↔ ∃ p q, l = p ++ a :: q ∧ p.length = i := by
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨l.take i, l.drop (i + 1), ?_, by rw [List.length_take]; simp only at hi; omega⟩
    simp only at hi he
    rw [← he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · rintro ⟨p, q, rfl, rfl⟩
    simp

theorem nodeB_iff (u : UInput) (c : Component) {code : String} (hc : code ∈ warningCodes) (sp : Span) :
    nodeB (u.ctx c) code sp = true ↔ NodeIgnored c (u.ctx c).runes code sp := by
  have key : ∀ d, isIgnoreComment d = true → (code ∈ Ctx.ignoreCodes (u.ctx c).runes d ↔
      Ignoring (u.ctx c).runes d code) := fun d hd => by
    rw [← namesB_iff _ hc]; simp [namesB, hd]
  have isI : ∀ {l x}, IgnoreData l x → isIgnoreComment x = true := by
    rintro l x ⟨_, _, _, _, _, h, rfl⟩; exact h
  unfold nodeB NodeIgnored
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', contains_iff,
    List.contains_iff_mem, Prod.exists]
  constructor
  · rintro ⟨v, hv, n, i, hm, ⟨ht, hs⟩, hi⟩
    obtain ⟨l, r, hl, rfl⟩ := mem_zipIdx_split.mp hm
    obtain ⟨up, hp, hk⟩ := fragVisits_place hv
    rw [hl] at hp
    obtain ⟨s, hs', d, hd, hcd⟩ := (nodeIgnores_iff _ hl hk code).mp hi
    refine ⟨up, l, n, r, hp, fun h => ?_, hs, s, hs', d, hd, (key d (isI hd)).mp hcd⟩
    rw [(triviaB_iff n).mpr h] at ht; cases ht
  · rintro ⟨up, l, n, r, hp, ht, hs, s, hs', d, hd, hcd⟩
    obtain ⟨v, hv, hl, hk⟩ := place_fragVisits (u.ctx c).st hp
    refine ⟨v, hv, n, l.length, by rw [hl]; exact mem_zipIdx_split.mpr ⟨l, r, rfl, rfl⟩, ⟨?_, hs⟩, ?_⟩
    · cases h : triviaB n
      · rfl
      · exact absurd ((triviaB_iff n).mp h) ht
    · exact (nodeIgnores_iff _ hl hk code).mpr ⟨s, hs', d, hd, (key d (isI hd)).mpr hcd⟩

theorem commentsBefore_iff {v : FragVisit} {l r : List Node} (hv : v.nodes = l ++ r) (d : String) :
    d ∈ XCtx.commentsBefore v l.length ↔
      ∃ cm, Node.comment cm ∈ l ∧ isIgnoreComment cm.data = true ∧ cm.data = d := by
  unfold XCtx.commentsBefore
  rw [hv, List.take_left' rfl, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n <;> simp only [reduceCtorEq] at h
    rename_i cm
    split at h
    · cases h; exact ⟨cm, hn, by assumption, rfl⟩
    · cases h
  · rintro ⟨cm, hn, hi, rfl⟩
    exact ⟨_, hn, by simp [hi]⟩

theorem textB_iff (u : UInput) (c : Component) {code : String} (hc : code ∈ warningCodes) (sp : Span) :
    textB (u.ctx c) code sp = true ↔ TextIgnored c (u.ctx c).runes code sp := by
  unfold textB TextIgnored
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Prod.exists]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨v, hv, n, i, hm, hn, d, hd, hc'⟩
    obtain ⟨l, r, hl, rfl⟩ := mem_zipIdx_split.mp hm
    obtain ⟨up, hp, _⟩ := fragVisits_place hv
    rw [hl] at hp
    cases n <;> simp only [Bool.false_eq_true] at hn
    rename_i t
    obtain ⟨cm, hcm, _, rfl⟩ := (commentsBefore_iff hl d).mp hd
    exact ⟨up, l, t, r, cm, hp, by simpa using hn, hcm, (namesB_iff _ hc _).mp hc'⟩
  · rintro ⟨up, l, t, r, cm, hp, hs, hcm, h⟩
    obtain ⟨v, hv, hl, _⟩ := place_fragVisits (u.ctx c).st hp
    exact ⟨v, hv, .text t, l.length, by rw [hl]; exact mem_zipIdx_split.mpr ⟨l, r, rfl, rfl⟩,
      by simpa using hs, cm.data, (commentsBefore_iff hl _).mpr ⟨cm, hcm, h.isIgnore, rfl⟩,
      (namesB_iff _ hc _).mpr h⟩

theorem scriptB_iff (u : UInput) (c : Component) {code : String} (hc : code ∈ warningCodes) (sp : Span) :
    scriptB (u.ctx c) code sp = true ↔ ScriptIgnored c (u.ctx c).runes code sp := by
  unfold scriptB ScriptIgnored
  simp only [List.any_eq_true, Bool.and_eq_true, contains_iff, Option.any_eq_true, namesB_iff _ hc]
  rfl

theorem jsB_iff (runes : Bool) (src : Array Char) (js : JsFacts) {code : String}
    (hc : code ∈ warningCodes) (sp : Span) :
    jsB runes src js code sp = true ↔ JsIgnored src js runes code sp := by
  unfold jsB JsIgnored
  simp only [List.any_eq_true, Bool.and_eq_true, contains_iff, namesB_iff _ hc, precedes_iff]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨h, n, hn, hs, hp⟩; exact ⟨n, hn, hp, hs, h⟩
  · rintro ⟨n, hn, hp, hs, h⟩; exact ⟨h, n, hn, hs, hp⟩

theorem suppressedB_iff (u : UInput) (js : JsFacts) (c : Component) {code : String}
    (hc : code ∈ warningCodes) (sp : Span) :
    suppressedB u js c code sp = true ↔ Suppressed u js c code sp := by
  simp only [suppressedB, Suppressed, Bool.or_eq_true, nodeB_iff u c hc, textB_iff u c hc,
    scriptB_iff u c hc, jsB_iff _ _ _ hc, or_assoc]

/-- **What `checkIgnores` reports** (sec-svelte-ignore, sec-svelte-ignore-scope): the errors; the
    warnings of the parser, whatever the comments say (markup.ignore.parse-warnings); and every other
    warning exactly when no `svelte-ignore` comment suppresses it. -/
theorem mem_checkIgnores (u : UInput) (js : JsFacts) (c : Component) (d : UDiag) :
    d ∈ checkIgnores u js c ↔ d ∈ rawCheck u js c ∧ (d.severity = .error ∨ parseCode d.code = true ∨
      ¬ Suppressed u js c (codeName d.code) d.span) := by
  unfold checkIgnores
  rw [List.mem_filter]
  refine and_congr_right (fun _ => ?_)
  unfold keptB
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', or_assoc]
  cases hs : d.severity with
  | error => simp
  | warning =>
    rw [← suppressedB_iff u js c (warning_listed d.code hs), Bool.not_eq_true]

/-! ## The comment before a `script` element (sec-scriptignorecomment) -/

/-- The nodes of the top level of the component (with its `svelte:options` elements) that end before
    the `script` element `s`, in source order: the list that ScriptIgnoreComment reads. -/
def nodesBefore (c : Component) (s : Script) : List Node :=
  ((c.fragment ++ c.options.map Node.element).filter
    (fun n => (nodeSpan n).stop ≤ s.span.start)).mergeSort
    (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)

/-- `nodesBefore` has these nodes, and only these. -/
theorem mem_nodesBefore {c : Component} {s : Script} {n : Node} : n ∈ nodesBefore c s ↔
    (n ∈ c.fragment ∨ ∃ e ∈ c.options, n = .element e) ∧ (nodeSpan n).stop ≤ s.span.start := by
  unfold nodesBefore
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter, List.mem_append, List.mem_map]
  simp [eq_comm]

/-- `nodesBefore` is in source order. -/
theorem nodesBefore_sorted (c : Component) (s : Script) :
    (nodesBefore c s).Pairwise (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start) := by
  have := List.pairwise_mergeSort (le := fun a b : Node => decide ((nodeSpan a).start ≤ (nodeSpan b).start))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((c.fragment ++ c.options.map Node.element).filter (fun n => (nodeSpan n).stop ≤ s.span.start))
  exact this.imp (fun h => by simpa using h)

/-- A text node that consists only of white space. -/
def WhiteText (n : Node) : Prop := ∃ t, n = .text t ∧ ∀ ch ∈ t.data.toList, isJsWhitespace ch = true

theorem back_iff (d : String) : ∀ l : List Node, scriptIgnoreComment.back l = some d ↔
    ∃ a cm b, l = a ++ .comment cm :: b ∧ (∀ n ∈ a, WhiteText n) ∧ cm.data = d
  | [] => by simp [scriptIgnoreComment.back]
  | n :: l => by
    have ih := back_iff d l
    have white : ∀ t : Text, WhiteText (.text t) ↔ t.data.toList.all isJsWhitespace = true := by
      intro t; simp [WhiteText]
    constructor
    · intro h
      unfold scriptIgnoreComment.back at h
      split at h
      · cases h
      · rename_i cm _ he; cases he; cases h
        exact ⟨[], cm, l, rfl, by simp, rfl⟩
      · rename_i t _ he; cases he
        split at h
        · rename_i hw
          obtain ⟨a, cm, b, rfl, ha, hd⟩ := ih.mp h
          exact ⟨.text t :: a, cm, b, rfl, by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact (white t).mpr hw
            · exact ha m hm, hd⟩
        · cases h
      · cases h
    · rintro ⟨a, cm, b, h, ha, hd⟩
      cases a with
      | nil => cases h; subst hd; rfl
      | cons m a =>
        cases h
        obtain ⟨t, rfl, hw⟩ := ha n List.mem_cons_self
        have hw' : t.data.toList.all isJsWhitespace = true := by simpa using hw
        rw [scriptIgnoreComment.back, ite_eq_left hw']
        exact ih.mpr ⟨a, cm, b, rfl, fun m hm => ha m (List.mem_cons_of_mem _ hm), hd⟩

/-- **The comment before a `script` element** (markup.ignore.script-element, sec-scriptignorecomment): it
    is the last comment among the top-level nodes before the `script` element, only white-space text
    stands between it and the start tag, and the start tag follows the last of these nodes immediately.
    A node of another kind between them, text that is not white space, and an earlier comment give
    nothing. -/
theorem scriptComment_iff (c : Component) (s : Script) (d : String) :
    scriptIgnoreComment c s = some d ↔ ∃ a cm b, nodesBefore c s = a ++ .comment cm :: b ∧
      (∀ n ∈ b, WhiteText n) ∧ cm.data = d ∧
      ∃ last, (nodesBefore c s).getLast? = some last ∧ (nodeSpan last).stop = s.span.start := by
  have hdef : scriptIgnoreComment c s = match (nodesBefore c s).getLast? with
      | none => none
      | some last => if (nodeSpan last).stop != s.span.start then none
        else scriptIgnoreComment.back (nodesBefore c s).reverse := rfl
  rw [hdef]
  have hrev : ∀ l : List Node, (∃ a cm b, l.reverse = a ++ .comment cm :: b ∧ (∀ n ∈ a, WhiteText n) ∧
      cm.data = d) ↔ ∃ a cm b, l = a ++ .comment cm :: b ∧ (∀ n ∈ b, WhiteText n) ∧ cm.data = d := by
    intro l
    constructor
    · rintro ⟨a, cm, b, h, ha, hd⟩
      refine ⟨b.reverse, cm, a.reverse, ?_, by simpa using ha, hd⟩
      rw [← List.reverse_reverse l, h]; simp
    · rintro ⟨a, cm, b, rfl, hb, hd⟩
      exact ⟨b.reverse, cm, a.reverse, by simp, by simpa using hb, hd⟩
  cases hl : (nodesBefore c s).getLast? with
  | none =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, _, _, _, _, _, _, h, _⟩; cases h
  | some last =>
    dsimp only
    by_cases hs : (nodeSpan last).stop = s.span.start
    · rw [ite_eq_right (by simp [hs]), back_iff, hrev]
      constructor
      · rintro ⟨a, cm, b, h1, h2, h3⟩; exact ⟨a, cm, b, h1, h2, h3, last, rfl, hs⟩
      · rintro ⟨a, cm, b, h1, h2, h3, _⟩; exact ⟨a, cm, b, h1, h2, h3⟩
    · rw [ite_eq_left (by simp [hs])]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, _, _, _, _, _, h, h'⟩
      cases h; exact hs h'

/-- A `script` element at the span `sp`, to state for a `style` element what `nodesBefore` says. -/
def scriptAt (sp : Span) : Script := { (default : Script) with span := sp }

theorem style_back : ∀ l : List Node, XCtx.styleIgnoreComment.back l = scriptIgnoreComment.back l
  | [] => rfl
  | n :: l => by
    cases n with
    | text t => rw [XCtx.styleIgnoreComment.back, scriptIgnoreComment.back, style_back l]
    | _ => rfl

/-- **The comment before the `style` element** (sec-svelte-ignore-evaluation, css.unused.ignore): the last
    comment among the top-level nodes before the element, with only white-space text between it and the
    start tag, which follows the last of these nodes immediately. Other text, a node of another kind and
    a later comment prevent it. -/
theorem styleComment_iff (c : Component) (s : Style) (d : String) :
    XCtx.styleIgnoreComment c s = some d ↔ ∃ a cm b,
      nodesBefore c (scriptAt s.span) = a ++ .comment cm :: b ∧ (∀ n ∈ b, WhiteText n) ∧ cm.data = d ∧
      ∃ last, (nodesBefore c (scriptAt s.span)).getLast? = some last ∧
        (nodeSpan last).stop = s.span.start := by
  have h : XCtx.styleIgnoreComment c s = scriptIgnoreComment c (scriptAt s.span) := by
    unfold XCtx.styleIgnoreComment scriptIgnoreComment
    simp only [style_back]
    rfl
  rw [h]
  exact scriptComment_iff c (scriptAt s.span) d

/-! ## The node that a comment applies to (markup.ignore.text-between, markup.ignore.not-siblings) -/

/-- **markup.ignore.text-between, markup.ignore.not-siblings, for the ignored codes**: after a node `n`
    that is neither a comment nor a text node, only the comments after `n` count. A comment before `n`
    has no effect on the nodes that follow `n`. -/
theorem ignoreData_after {n : Node} (hn : ¬ Trivia n) (a b : List Node) (x : String) :
    IgnoreData (a ++ n :: b) x ↔ IgnoreData b x := by
  constructor
  · rintro ⟨a', cm, b', h, ht, hi, hx⟩
    rcases List.append_eq_append_iff.mp h with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
    · cases m with
      | nil => cases h2; exact absurd (.inl ⟨cm, rfl⟩) hn
      | cons y m => cases h2; exact ⟨m, cm, b', rfl, ht, hi, hx⟩
    · cases m with
      | nil => cases h2; exact absurd (.inl ⟨cm, rfl⟩) hn
      | cons y m => cases h2; exact absurd (ht n (by simp)) hn
  · rintro ⟨a', cm, b', rfl, ht, hi, hx⟩
    exact ⟨a ++ n :: a', cm, b', by simp, ht, hi, hx⟩

/-- Text nodes and comments after a comment do not end its effect (markup.ignore.text-between). -/
theorem ignoreData_between {cm : Comment} (hi : isIgnoreComment cm.data = true) (a : List Node)
    {b : List Node} (hb : ∀ n ∈ b, Trivia n) : IgnoreData (a ++ .comment cm :: b) cm.data :=
  ⟨a, cm, b, rfl, hb, hi, rfl⟩

/-- **A comment applies to at most one node** (sec-svelte-ignore-scope): the first node after it that is
    neither a comment nor a text node. -/
theorem applies_unique {b b' r r' : List Node} {n n' : Node} (hb : ∀ m ∈ b, Trivia m)
    (hb' : ∀ m ∈ b', Trivia m) (hn : ¬ Trivia n) (hn' : ¬ Trivia n') (h : b ++ n :: r = b' ++ n' :: r') :
    b = b' ∧ n = n' ∧ r = r' := by
  induction b generalizing b' with
  | nil =>
    cases b' with
    | nil => cases h; exact ⟨rfl, rfl, rfl⟩
    | cons m b' => cases h; exact absurd (hb' n (by simp)) hn
  | cons m b ih =>
    cases b' with
    | nil => cases h; exact absurd (hb n' (by simp)) hn'
    | cons m' b' =>
      obtain ⟨rfl, h0⟩ := List.cons.inj h
      obtain ⟨rfl, h1⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) h0
      exact ⟨rfl, h1⟩

/-- The spans of a template are nested: a node of a fragment lies within the node that has the fragment
    (sec-tree-construction). Every component that comes from a source text has this property;
    `check-ignores` evaluates it (`spansNestedB`). -/
def SpansNested (c : Component) : Prop :=
  ∀ up ns, FragAt c up ns → ∀ n ∈ ns, ∀ ms ∈ subFragments n, ∀ m ∈ ms, Within (nodeSpan m) (nodeSpan n)

/-- `SpansNested`, decided. -/
def spansNestedB (st : JsStatic) (c : Component) : Bool :=
  (fragVisits st c).all (fun v => v.nodes.all (fun n => (subFragments n).all (fun ms =>
    ms.all (fun m => (nodeSpan n).contains (nodeSpan m)))))

theorem spansNested_iff (st : JsStatic) (c : Component) : spansNestedB st c = true ↔ SpansNested c := by
  unfold spansNestedB SpansNested
  simp only [List.all_eq_true, contains_iff]
  constructor
  · intro h up ns hp n hn
    obtain ⟨v, hv, rfl, _⟩ := place_fragVisits st hp
    exact h v hv n hn
  · intro h v hv n hn
    obtain ⟨up, hp, _⟩ := fragVisits_place hv
    exact h up _ hp n hn

theorem sub_not_trivia {n : Node} {ms : List Node} (h : ms ∈ subFragments n) : ¬ Trivia n := by
  rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp [subFragments] at h

/-- Every node around a fragment is a node of a fragment of the template, and contains it. -/
theorem fragAt_up {c : Component} (hn : SpansNested c) {up : List Step} {ns : List Node}
    (h : FragAt c up ns) : ∀ s ∈ up, (∃ up' r, FragAt c up' (s.before ++ s.node :: r)) ∧
      ¬ Trivia s.node ∧ ∀ m ∈ ns, Within (nodeSpan m) (nodeSpan s.node) := by
  induction h with
  | root => simp
  | @nested up l r ms n h hm ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨⟨up, r, h⟩, sub_not_trivia hm, hn _ _ h n (by simp) ms hm⟩
    · obtain ⟨h1, h2, h3⟩ := ih s hs
      exact ⟨h1, h2, fun m hm' => (hn _ _ h n (by simp) ms hm m hm').trans (h3 n (by simp))⟩

/-- `cm` **applies to** `n` (sec-svelte-ignore-scope): `n` is neither a comment nor a text node, `cm`
    precedes `n` in the same fragment, and only comments and text nodes lie between them. -/
def Applies (c : Component) (cm : Comment) (n : Node) : Prop :=
  ∃ up a b r, FragAt c up (a ++ .comment cm :: (b ++ n :: r)) ∧ (∀ m ∈ b, Trivia m) ∧ ¬ Trivia n

/-- **An HTML comment suppresses a warning exactly when the warning lies within the node that the comment
    applies to** (markup.ignore.suppress, markup.ignore.not-siblings): never for a node after it. -/
theorem nodeIgnored_iff {c : Component} (hn : SpansNested c) (runes : Bool) (code : String) (sp : Span) :
    NodeIgnored c runes code sp ↔
      ∃ cm n, Applies c cm n ∧ Within sp (nodeSpan n) ∧ Ignoring runes cm.data code := by
  constructor
  · rintro ⟨up, l, n, r, hp, ht, hw, s, hs, x, ⟨a, cm, b, hb, htr, _, rfl⟩, hc⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · cases hb
      exact ⟨cm, n, ⟨up, a, b, r, by simpa using hp, htr, ht⟩, hw, hc⟩
    · obtain ⟨⟨up', r', hp'⟩, ht', h3⟩ := fragAt_up hn hp s hs
      rw [hb] at hp'
      exact ⟨cm, s.node, ⟨up', a, b, r', by simpa using hp', htr, ht'⟩, hw.trans (h3 n (by simp)), hc⟩
  · rintro ⟨cm, n, ⟨up, a, b, r, hp, htr, ht⟩, hw, hc⟩
    exact ⟨up, a ++ .comment cm :: b, n, r, by simpa using hp, ht, hw, _, List.mem_cons_self, _,
      ⟨a, cm, b, rfl, htr, hc.isIgnore, rfl⟩, hc⟩

end SvelteStatic.Pkg02Markup05
