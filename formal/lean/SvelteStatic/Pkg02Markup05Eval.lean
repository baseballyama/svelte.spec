/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: for which comments SvelteIgnoreCodes is evaluated
  (sec-svelte-ignore-evaluation), and the warnings `unknown_code` and `legacy_code` of an evaluation
  (sec-svelteignorecodes, step 2).

  `Evaluated` lists the cases of the clause on the template (`FragAt`) and the JavaScript.
  `mem_wordWarnings`: the model gives the warnings of exactly these evaluations. `codeList_iff`: the words
  that an evaluation reads, in order.
-/
import SvelteStatic.Pkg02Markup05Bidi

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt Trivia fragVisits_place place_fragVisits)

/-! ## The evaluated comments -/

/-- A value contains one of the code points of text.warning.bidi. -/
def HasBidi (s : String) : Prop := ∃ ch ∈ s.toList, XCtx.isBidi ch = true

/-- The two cases of sec-svelte-ignore-evaluation for an HTML comment, given the nodes `rest` that
    follow it in its fragment: the comment applies to a node (the first one that is neither a comment nor
    a text node), or a text node follows whose value has one of the code points of text.warning.bidi. -/
def EvaluatedAfter (rest : List Node) : Prop :=
  (∃ b n r, rest = b ++ n :: r ∧ (∀ m ∈ b, Trivia m) ∧ ¬ Trivia n) ∨
    ∃ t, Node.text t ∈ rest ∧ HasBidi t.data

/-- A comment applies to a node exactly when a node that is neither a comment nor a text node follows. -/
theorem applies_exists {rest : List Node} :
    (∃ b n r, rest = b ++ n :: r ∧ (∀ m ∈ b, Trivia m) ∧ ¬ Trivia n) ↔ ∃ n ∈ rest, ¬ Trivia n := by
  constructor
  · rintro ⟨b, n, r, rfl, _, h⟩; exact ⟨n, by simp, h⟩
  · induction rest with
    | nil => rintro ⟨n, h, _⟩; cases h
    | cons m rest ih =>
      rintro ⟨n, h, hn⟩
      by_cases hm : Trivia m
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hm hn
        · obtain ⟨b, n', r, rfl, hb, hn'⟩ := ih ⟨n, h, hn⟩
          refine ⟨m :: b, n', r, rfl, fun x hx => ?_, hn'⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hm
          · exact hb x hx
      · exact ⟨[], m, rest, rfl, by simp, hm⟩

/-- **SvelteIgnoreCodes is evaluated** for a comment with the data `data`, whose warnings are reported at
    `sp` (sec-svelte-ignore-evaluation). The comment before a `script` or `style` element is reported at
    the element; positions are implementation-defined (sec-diagnostic-codes). -/
inductive Evaluated (js : JsFacts) (c : Component) : String → Span → Prop
  | html {up a rest} {cm : Comment} : FragAt c up (a ++ .comment cm :: rest) → EvaluatedAfter rest →
      Evaluated js c cm.data cm.span
  | script {s : Script} {data : String} : s ∈ c.scripts → scriptIgnoreComment c s = some data →
      Evaluated js c data s.span
  | style {s : Style} {data : String} : s ∈ c.styles.take 1 →
      XCtx.styleIgnoreComment c s = some data → Evaluated js c data s.span
  | js {k : JsComment} {n : Span} : k ∈ js.comments → n ∈ js.targets → Precedes (srcOf c) js k n →
      Evaluated js c k.data k.span

theorem mem_takeWhile_split {α : Type} {p : α → Bool} {x : α} : ∀ {k : List α},
    x ∈ k.takeWhile p ↔ ∃ b a, k = b ++ x :: a ∧ (∀ y ∈ b, p y = true) ∧ p x = true
  | [] => by simp
  | z :: k => by
    rw [List.takeWhile_cons]
    constructor
    · intro h
      split at h
      · rename_i hz
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨[], k, rfl, by simp, hz⟩
        · obtain ⟨b, a, rfl, hb, hx⟩ := mem_takeWhile_split.mp h
          exact ⟨z :: b, a, rfl, by simpa [hz] using hb, hx⟩
      · cases h
    · rintro ⟨b, a, h, hb, hx⟩
      cases b with
      | nil => cases h; rw [ite_eq_left hx]; exact List.mem_cons_self
      | cons z' b =>
        cases h
        rw [ite_eq_left (hb z List.mem_cons_self)]
        exact List.mem_cons_of_mem _ (mem_takeWhile_split.mpr
          ⟨b, a, rfl, fun y hy => hb y (List.mem_cons_of_mem _ hy), hx⟩)

/-- The nodes between a node and the last node before it that is neither a comment nor a text node. -/
def lead (l : List Node) : List Node := (l.reverse.takeWhile triviaB).reverse

theorem mem_lead {l : List Node} {x : Node} :
    x ∈ lead l ↔ ∃ a b, l = a ++ x :: b ∧ (∀ y ∈ b, Trivia y) ∧ Trivia x := by
  unfold lead
  rw [List.mem_reverse, mem_takeWhile_split]
  constructor
  · rintro ⟨b, a, h, hb, hx⟩
    refine ⟨a.reverse, b.reverse, ?_, fun y hy => (triviaB_iff y).mp (hb y (by simpa using hy)),
      (triviaB_iff x).mp hx⟩
    rw [← List.reverse_reverse l, h]; simp
  · rintro ⟨a, b, rfl, hb, hx⟩
    exact ⟨b.reverse, a.reverse, by simp, fun y hy => (triviaB_iff y).mpr (hb y (by simpa using hy)),
      (triviaB_iff x).mpr hx⟩

theorem mem_ignoreCommentsOf {l : List Node} {p : String × Span} : p ∈ XCtx.ignoreCommentsOf l ↔
    ∃ cm, Node.comment cm ∈ l ∧ isIgnoreComment cm.data = true ∧ (cm.data, cm.span) = p := by
  unfold XCtx.ignoreCommentsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n <;> simp only [reduceCtorEq] at h
    rename_i cm
    split at h
    · cases h; exact ⟨cm, hn, by assumption, rfl⟩
    · cases h
  · rintro ⟨cm, hn, hi, rfl⟩
    exact ⟨_, hn, by simp [hi]⟩

/-- The comments that the node after `l` evaluates (`XCtx.htmlIgnoreDiags`). -/
def commentsOf (l : List Node) : Node → List (String × Span)
  | .comment _ => []
  | .text t => if XCtx.bidiRuns t.data > 0 then XCtx.ignoreCommentsOf l else []
  | _ => XCtx.ignoreCommentsOf (lead l)

theorem htmlIgnoreDiags_eq (y : XCtx) (v : FragVisit) : y.htmlIgnoreDiags v =
    v.nodes.zipIdx.flatMap (fun p => (commentsOf (v.nodes.take p.2) p.1).flatMap
      (fun q => y.wordDiags q.1 q.2)) := by
  have hf : (fun | .comment _ | .text _ => true | _ => false : Node → Bool) = triviaB := by
    funext n; cases n <;> rfl
  unfold XCtx.htmlIgnoreDiags
  congr 1
  funext ⟨n, i⟩
  cases n with
  | comment _ => rfl
  | text t => simp only [commentsOf]; split <;> rfl
  | _ => simp only [commentsOf, lead, ← hf]; rfl

/-- The evaluations of the HTML comments of a fragment are those of the clause. -/
theorem mem_commentsOf {ns : List Node} {p : String × Span} :
    (∃ l n r, ns = l ++ n :: r ∧ p ∈ commentsOf l n) ↔
      ∃ a cm rest, ns = a ++ .comment cm :: rest ∧ EvaluatedAfter rest ∧
        isIgnoreComment cm.data = true ∧ (cm.data, cm.span) = p := by
  constructor
  · rintro ⟨l, n, r, rfl, hp⟩
    have applied : ¬ Trivia n → p ∈ XCtx.ignoreCommentsOf (lead l) →
        ∃ a cm rest, l ++ n :: r = a ++ .comment cm :: rest ∧ EvaluatedAfter rest ∧
          isIgnoreComment cm.data = true ∧ (cm.data, cm.span) = p := by
      intro hn hp
      obtain ⟨cm, hm, hi, he⟩ := mem_ignoreCommentsOf.mp hp
      obtain ⟨a, b, rfl, hb, _⟩ := mem_lead.mp hm
      exact ⟨a, cm, b ++ n :: r, by simp, .inl ⟨b, n, r, rfl, hb, hn⟩, hi, he⟩
    cases n with
    | comment _ => cases hp
    | text t =>
      simp only [commentsOf] at hp
      split at hp
      · rename_i hb
        obtain ⟨cm, hm, hi, he⟩ := mem_ignoreCommentsOf.mp hp
        obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
        exact ⟨a, cm, b ++ .text t :: r, by simp,
          .inr ⟨t, by simp, (bidiRuns_pos t.data).mp hb⟩, hi, he⟩
      · cases hp
    | _ => exact applied (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h) hp
  · rintro ⟨a, cm, rest, rfl, ⟨b, n, r, rfl, hb, hn⟩ | ⟨t, ht, hbd⟩, hi, he⟩
    · refine ⟨a ++ .comment cm :: b, n, r, by simp, ?_⟩
      have : p ∈ XCtx.ignoreCommentsOf (lead (a ++ .comment cm :: b)) :=
        mem_ignoreCommentsOf.mpr ⟨cm, mem_lead.mpr ⟨a, b, rfl, hb, .inl ⟨cm, rfl⟩⟩, hi, he⟩
      cases n with
      | comment x => exact absurd (.inl ⟨x, rfl⟩) hn
      | text x => exact absurd (.inr ⟨x, rfl⟩) hn
      | _ => exact this
    · obtain ⟨b, r, rfl⟩ := List.append_of_mem ht
      refine ⟨a ++ .comment cm :: b, .text t, r, by simp, ?_⟩
      simp only [commentsOf]
      rw [ite_eq_left ((bidiRuns_pos t.data).mpr hbd)]
      exact mem_ignoreCommentsOf.mpr ⟨cm, by simp, hi, he⟩

/-! ## The warnings of the evaluated comments -/

theorem sublist_flatMap {α β : Type} (f : α → List β) {a : α} : ∀ {l : List α}, a ∈ l →
    (f a).Sublist (l.flatMap f)
  | b :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap f h).trans (List.sublist_append_right _ _)

/-- The words of one evaluation, in the diagnostics of the whole check. -/
def evalDiags (u : UInput) (c : Component) (data : String) (sp : Span) : List UDiag :=
  ((wordCtx u c).wordDiags data sp).map UDiag.ofX

theorem checkIgnoreWords_eq (u : UInput) (c : Component) : (wordCtx u c).checkIgnoreWords =
    (fragVisits (stOf u) c).flatMap (wordCtx u c).htmlIgnoreDiags ++
    c.scripts.flatMap (fun s => ((scriptIgnoreComment c s).filter isIgnoreComment).toList.flatMap
      (fun d => (wordCtx u c).wordDiags d s.span)) ++
    (c.styles.take 1).flatMap (fun s => ((XCtx.styleIgnoreComment c s).filter isIgnoreComment).toList.flatMap
      (fun d => (wordCtx u c).wordDiags d s.span)) := by
  have : (wordCtx u c).x.frags.flatMap (fun f => ((wordCtx u c).jc.ignoreComments f.js).flatMap
      (fun (d, sp) => (wordCtx u c).wordDiags d sp)) = [] := by
    simp [wordCtx, mutedInput]
  unfold XCtx.checkIgnoreWords
  dsimp only
  rw [this, List.append_nil]
  rfl

/-- **Every warning about a word comes from an evaluation** (sec-svelte-ignore-evaluation,
    markup.ignore.no-node). -/
theorem evaluated_of_mem {u : UInput} {js : JsFacts} {c : Component} {d : UDiag}
    (h : d ∈ wordWarnings u js c) :
    ∃ data sp, Evaluated js c data sp ∧ isIgnoreComment data = true ∧ d ∈ evalDiags u c data sp := by
  unfold wordWarnings at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    rw [checkIgnoreWords_eq] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
        rw [htmlIgnoreDiags_eq] at hx
        obtain ⟨⟨n, i⟩, hn, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨l, r, hl, rfl⟩ := mem_zipIdx_split.mp hn
        simp only [hl, List.take_left' rfl] at hq
        obtain ⟨a, cm, rest, hs, he, hi, rfl⟩ := mem_commentsOf.mp ⟨l, n, r, rfl, hq⟩
        obtain ⟨up, hp, _⟩ := fragVisits_place hv
        rw [hl, hs] at hp
        exact ⟨_, _, .html hp he, hi, List.mem_map_of_mem hx⟩
      · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨data, hd, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨hd, hi⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
        exact ⟨_, _, .script hs hd, hi, List.mem_map_of_mem hx⟩
    · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨data, hd, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨hd, hi⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
      exact ⟨_, _, .style hs hd, hi, List.mem_map_of_mem hx⟩
  · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨hk, he⟩ := List.mem_filter.mp hk
    simp only [evaluatedB, Bool.and_eq_true, List.any_eq_true, precedes_iff] at he
    obtain ⟨hi, n, hn, hp⟩ := he
    exact ⟨_, _, .js hk hn hp, hi, hx⟩

/-- **Every evaluation gives its warnings**, all of them and in order (sec-svelte-ignore-evaluation). -/
theorem evaluated_sublist {u : UInput} {js : JsFacts} {c : Component} {data : String} {sp : Span}
    (h : Evaluated js c data sp) (hi : isIgnoreComment data = true) :
    (evalDiags u c data sp).Sublist (wordWarnings u js c) := by
  unfold wordWarnings evalDiags
  have left : ∀ {l : List XDiagnostic}, l.Sublist (wordCtx u c).checkIgnoreWords →
      (l.map UDiag.ofX).Sublist ((wordCtx u c).checkIgnoreWords.map UDiag.ofX ++
        (js.comments.filter (evaluatedB (srcOf c) js)).flatMap
          (fun k => ((wordCtx u c).wordDiags k.data k.span).map UDiag.ofX)) :=
    fun h => (h.map _).trans (List.sublist_append_left _ _)
  cases h with
  | @html up a rest cm hp he =>
    refine left ?_
    rw [checkIgnoreWords_eq]
    refine List.Sublist.trans ?_ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
    obtain ⟨v, hv, hl, _⟩ := place_fragVisits (stOf u) hp
    refine List.Sublist.trans ?_ (sublist_flatMap _ hv)
    rw [htmlIgnoreDiags_eq]
    obtain ⟨l, n, r, hs, hq⟩ := mem_commentsOf.mpr ⟨a, cm, rest, rfl, he, hi, rfl⟩
    have hn : (n, l.length) ∈ v.nodes.zipIdx := by
      rw [hl, hs]; exact mem_zipIdx_split.mpr ⟨l, r, rfl, rfl⟩
    refine List.Sublist.trans ?_ (sublist_flatMap _ hn)
    rw [hl, hs]
    simp only [List.take_left' rfl]
    exact sublist_flatMap (fun q : String × Span => (wordCtx u c).wordDiags q.1 q.2) hq
  | @script s _ hs hd =>
    refine left ?_
    rw [checkIgnoreWords_eq]
    refine List.Sublist.trans ?_ ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    refine List.Sublist.trans ?_ (sublist_flatMap _ hs)
    exact sublist_flatMap (fun d => (wordCtx u c).wordDiags d s.span)
      (Option.mem_toList.mpr (Option.filter_eq_some_iff.mpr ⟨hd, hi⟩))
  | @style s _ hs hd =>
    refine left ?_
    rw [checkIgnoreWords_eq]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.trans ?_ (sublist_flatMap _ hs)
    exact sublist_flatMap (fun d => (wordCtx u c).wordDiags d s.span)
      (Option.mem_toList.mpr (Option.filter_eq_some_iff.mpr ⟨hd, hi⟩))
  | @js k n hk hn hp =>
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine sublist_flatMap (fun k : JsComment => ((wordCtx u c).wordDiags k.data k.span).map UDiag.ofX)
      (List.mem_filter.mpr ⟨hk, ?_⟩)
    simp only [evaluatedB, Bool.and_eq_true, List.any_eq_true, precedes_iff]
    exact ⟨hi, n, hn, hp⟩

/-! ## The words of an evaluation -/

/-- `l` is **the code list in runes mode** (markup.ignore.runes-list): the words up to and including the
    first one that no `,` immediately follows, or all of them. -/
def CodeList (text : List Char) (l : List String) : Prop :=
  ∃ pre post, Words text (pre ++ post) ∧ l = pre.map (·.1) ∧
    ((post = [] ∧ ∀ p ∈ pre, p.2 = true) ∨
      ∃ pre' w, pre = pre' ++ [(w, false)] ∧ ∀ p ∈ pre', p.2 = true)

theorem upto_eq : ∀ pre post : List (String × Bool), ((post = [] ∧ ∀ p ∈ pre, p.2 = true) ∨
      ∃ pre' w, pre = pre' ++ [(w, false)] ∧ ∀ p ∈ pre', p.2 = true) →
    Ctx.ignoreCodes.upto (pre ++ post) = pre.map (·.1)
  | [], post, h => by
    rcases h with ⟨rfl, _⟩ | ⟨pre', w, h, _⟩
    · rfl
    · cases pre' <;> cases h
  | (v, b) :: pre, post, h => by
    rw [List.cons_append, Ctx.ignoreCodes.upto, List.map_cons]
    rcases h with ⟨rfl, h⟩ | ⟨pre', w, h, h'⟩
    · have hb : b = true := h (v, b) List.mem_cons_self
      subst hb
      rw [ite_eq_left rfl, upto_eq pre [] (.inl ⟨rfl, fun p hp => h p (List.mem_cons_of_mem _ hp)⟩)]
    · cases pre' with
      | nil => cases h; simp
      | cons q pre' =>
        cases h
        have hb : b = true := h' (v, b) List.mem_cons_self
        subst hb
        exact congrArg (v :: ·) (upto_eq (pre' ++ [(w, false)]) post
          (.inr ⟨pre', w, rfl, fun p hp => h' p (List.mem_cons_of_mem _ hp)⟩))

theorem upto_exists : ∀ ws : List (String × Bool), ∃ pre post, ws = pre ++ post ∧
    ((post = [] ∧ ∀ p ∈ pre, p.2 = true) ∨
      ∃ pre' w, pre = pre' ++ [(w, false)] ∧ ∀ p ∈ pre', p.2 = true)
  | [] => ⟨[], [], rfl, .inl ⟨rfl, by simp⟩⟩
  | (w, false) :: ws => ⟨[(w, false)], ws, rfl, .inr ⟨[], w, rfl, by simp⟩⟩
  | (w, true) :: ws => by
    obtain ⟨pre, post, rfl, h | ⟨pre', v, rfl, h⟩⟩ := upto_exists ws
    · exact ⟨(w, true) :: pre, post, rfl, .inl ⟨h.1, by simpa using h.2⟩⟩
    · exact ⟨(w, true) :: (pre' ++ [(v, false)]), post, rfl,
        .inr ⟨(w, true) :: pre', v, rfl, by simpa using h⟩⟩

/-- **markup.ignore.runes-list, the list**: the words that the model evaluates in runes mode, in order,
    are the code list of the comment. -/
theorem codeList_iff {data : String} {text : List Char} (h : IgnoreText data text) (l : List String) :
    CodeList text l ↔ ignoreWords data = l := by
  obtain ⟨ws, hws, he⟩ := ignoreCodes_eq h true
  rw [ignoreWords, he, ite_eq_left rfl]
  constructor
  · rintro ⟨pre, post, hw, rfl, hc⟩
    rw [words_unique hws hw, upto_eq pre post hc]
  · rintro rfl
    obtain ⟨pre, post, rfl, hc⟩ := upto_exists ws
    exact ⟨pre, post, hws, upto_eq pre post hc, hc⟩

/-- The warnings of an evaluation: in runes mode one for each word of the code list that is not a warning
    code, in order (steps 2.a.iii and 2.a.iv of SvelteIgnoreCodes); in legacy mode none. -/
theorem evalDiags_eq (u : UInput) (c : Component) (data : String) (sp : Span) : evalDiags u c data sp =
    if (u.ctx c).runes then
      (ignoreWords data).filterMap (fun w => (ignoreWordCode w).map (fun k => ⟨.ext k, sp⟩)) else [] := by
  have hx : (wordCtx u c).x.runes = (u.ctx c).runes := rfl
  unfold evalDiags XCtx.wordDiags
  rw [hx]
  cases (u.ctx c).runes
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_filterMap, Option.map_map]
    rfl

/-- The code of a listed word that is not a warning code (steps 2.a.iii and 2.a.iv of
    SvelteIgnoreCodes): `legacy_code` if its replacement is a warning code, and otherwise
    `unknown_code`. -/
theorem ignoreWordCode_iff (w : String) (k : XCode) : ignoreWordCode w = some k ↔ w ∉ warningCodes ∧
    ((ignoreReplacement w ∈ warningCodes ∧ k = .legacy_code) ∨
      (ignoreReplacement w ∉ warningCodes ∧ k = .unknown_code)) := by
  unfold ignoreWordCode
  simp only [List.contains_iff_mem]
  split
  · rename_i h; simp [h]
  · rename_i h
    split <;> rename_i h' <;> simp [h, h', eq_comm]

end SvelteStatic.Pkg02Markup05
