/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: what the construction (`Build.construct`) gives
  for the nodes of the parse tree (sec-grammar-notation-abstract-syntax): for each node of the abstract
  syntax, the match that it is constructed from (`NodeCase`), at every depth (`occurs_case`).
-/
import SvelteSyntax.Pkg02Markup03Tree

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_ref inv_seq inv_choice inv_seq_some lit_some lit1_some ref_some ws_some
  Tree cps_eq pick_none need_first need_mem need_label Occurs fragmentsOf)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName)
open SvelteSyntax.Pkg09ControlFlow01 (r14 r15 r16 r17 r18 r19 r21 r24 r25 r44 r65 r86 r117 r118 r126)

variable {X : Ext} {C : Ctx}

/-! ## The data of a node -/

/-- The span of a node (sec-grammar-notation-goal). -/
def nodeSpan : Node → Span
  | .text t => t.span
  | .comment c => c.span
  | .expressionTag t => t.span
  | .element e => e.span
  | .ifBlock b => b.span
  | .eachBlock b => b.span
  | .awaitBlock b => b.span
  | .keyBlock b => b.span
  | .snippetBlock b => b.span
  | .htmlTag t => t.span
  | .renderTag t => t.span
  | .constTag t => t.span
  | .debugTag t => t.span
  | .declarationTag t => t.span

/-- The start tag of an element, from `i` to `m` (sec-elements-syntax): `<`, the tag name `w`, and the
    attributes, which the element has. -/
structure StartAt (C : Ctx) (X : Ext) (e : Element) (i : Nat) (w : List Nat) (m : Nat) : Prop where
  tag : TagAt C.S i w
  name : e.name = cpsToString w
  nameSpan : e.nameSpan = ⟨i + 1, i + 1 + w.length⟩
  start : ∃ ts h, (∀ Δ, MatchT grammar C.S X (.ref NT.StartTag) (i + 1 + w.length) Δ
    (some (m, Δ, [.node NT.StartTag (i + 1 + w.length) m ts]))) ∧
    e.attributes = startTag C (.node NT.StartTag (i + 1 + w.length) m ts) h

/-- A list of nodes that is constructed from the matches `ts` between `a` and `b`, parts of the parse
    tree `root`, in the content of an element with the name `w` (sec-tree-construction). -/
def Listed (C : Ctx) (X : Ext) (root : PNode) (w : List Nat) (a b : Nat) (l : List Node) : Prop :=
  ∃ ts, Kids C.S X w false a b ts ∧ (∀ c ∈ ts, Part root c) ∧ l = ts.map (nodeD C)

/-- Where and why a regular element with content ends (sec-elements-syntax,
    sec-implicitly-closed-elements): its content ends at `t` and the element at `j`. (`O`: see `End`.) -/
inductive Ending (O : Prop) (S : Array Nat) (w : List Nat) (t : Nat) : Nat → ElementEnd → Prop
  /-- its own end tag, which it includes -/
  | endTag {g} : EndTagAt S t w g → Ending O S w t (g + 1) .endTag
  /-- the end tag of another element, which it does not include -/
  | otherEndTag : S[t]? = some 60 → S[t + 1]? = some 47 → endName S t ≠ w → Ending O S w t t .implicit
  /-- a start tag that closes it, which it does not include -/
  | startTag {c} : TagAt S t c → closesByStartTag w c = true → O → Ending O S w t t .implicit

/-- **A regular element after its start tag** (sec-elements-syntax, sec-void-elements,
    sec-self-closing-tags, sec-raw-text-elements, sec-implicitly-closed-elements). -/
inductive RegCase (O : Prop) (C : Ctx) (X : Ext) (root : PNode) (e : Element) (w : List Nat) (m : Nat) : Nat → Prop
  | self : C.S[m]? = some 47 → C.S[m + 1]? = some 62 → e.ending = .selfClosing → e.children = [] →
      RegCase O C X root e w m (m + 2)
  | void : isWord w voidWords = true → C.S[m]? = some 62 → e.ending = .void → e.children = [] →
      RegCase O C X root e w m (m + 1)
  | raw {t} : isWord w rawWords = true → C.S[m]? = some 62 → m + 1 ≤ t →
      litAt C.S false (rawClose w) t = true →
      (∀ x, m + 1 ≤ x → x < t → litAt C.S false (rawClose w) x = false) → e.ending = .endTag →
      e.children = [.text { raw := C.str (m + 1) t, data := C.str (m + 1) t, span := ⟨m + 1, t⟩ }] →
      RegCase O C X root e w m (t + w.length + 3)
  | area {t j ts} : w = Pkg02Markup02.textarea → C.S[m]? = some 62 → Area C.S X (m + 1) t ts →
      AreaEndAt C.S t j → e.ending = .endTag →
      (∃ h, e.children = textareaContent C (.node NT.RegularElementTextareaContent (m + 1) t ts) h) →
      RegCase O C X root e w m j
  | content {t j} : Normal w → C.S[m]? = some 62 → Listed C X root w (m + 1) t e.children →
      Ending O C.S w t j e.ending → RegCase O C X root e w m j

/-- The beginning of an element that is not regular (sec-component-elements-syntax,
    sec-special-elements-syntax-grammar, sec-svelte-options-syntax). -/
def OtherAt (C : Ctx) (e : Element) (i : Nat) : Prop :=
  (e.form ≠ .options ∧ ∃ w, TagAt C.S i w ∧ e.name = cpsToString w) ∨
    litAt C.S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] i = true

theorem OtherAt.lt {e : Element} {i : Nat} (h : OtherAt C e i) : C.S[i]? = some 60 := by
  rcases h with ⟨-, w, x, -⟩ | h
  · exact x.lt
  · exact (Pkg09ControlFlow01.litAt_cons.mp h).1

/-- **Where a node of the abstract syntax comes from**: the match of its production from `i` to `j`. -/
inductive NodeCase (C : Ctx) (X : Ext) (root : PNode) (i j : Nat) : Node → Prop
  | text : Matched C.S X NT.Text i j [] →
      NodeCase C X root i j (.text { raw := C.str i j, data := C.decoded false i j, span := ⟨i, j⟩ })
  | comment : Matched C.S X NT.Comment i j [] →
      NodeCase C X root i j (.comment { data := C.str (i + 4) (j - 3), span := ⟨i, j⟩ })
  | expressionTag {a b} : Matched C.S X NT.ExpressionTag i j [.ext .expression a b] →
      NodeCase C X root i j (.expressionTag { expr := C.jsOf .expression (.ext .expression a b), span := ⟨i, j⟩ })
  | regular {e w m} : e.form = .regular → e.span = ⟨i, j⟩ → StartAt C X e i w m → RegCase (Omits C.S X i) C X root e w m j →
      NodeCase C X root i j (.element e)
  | other {e} : e.form ≠ .regular → e.span = ⟨i, j⟩ → OtherAt C e i →
      (e.children = [] ∨ ∃ a t w g, Listed C X root [] a t e.children ∧ EndTagAt C.S t w g ∧
        e.name = cpsToString w ∧ j = g + 1 ∧ e.ending = .endTag) → NodeCase C X root i j (.element e)
  | tag {n} : nodeSpan n = ⟨i, j⟩ → fragmentsOf n = [] → C.S[i]? = some 123 →
      (∀ t, n ≠ .text t) → (∀ c, n ≠ .comment c) → (∀ e, n ≠ .element e) → (∀ t, n ≠ .expressionTag t) →
      NodeCase C X root i j n
  | block {n} : nodeSpan n = ⟨i, j⟩ → C.S[i]? = some 123 →
      (∀ t, n ≠ .text t) → (∀ c, n ≠ .comment c) → (∀ e, n ≠ .element e) → (∀ t, n ≠ .expressionTag t) →
      (∀ l ∈ fragmentsOf n, ∃ a b, Listed C X root [] a b l ∧ C.S[b]? = some 123) → NodeCase C X root i j n

/-! ## Children -/

theorem kids_labels {S : Array Nat} {w p a b ts} (h : Kids S X w p a b ts) :
    (ts.filter fun c => nodeLabels.contains c.label) = ts := by
  induction h with
  | nil => rfl
  | omitted _ _ ih =>
    rw [List.filter_cons, ite_eq_left (by simp [PNode.label, nodeLabels]), ih]
  | node _ _ _ ih =>
    rw [List.filter_cons, ite_eq_left (by simp [PNode.label, nodeLabels]), ih]

theorem kids_listed {root : PNode} {w k a b ts} (h : Kids C.S X w false a b ts) (hk : Ok (.node k a b ts))
    (hp : Part root (.node k a b ts)) : Listed C X root w a b (nodes C (.node k a b ts) hk) :=
  ⟨ts, h, fun _ hc => .child hp hc, by rw [nodes_eq, kids_labels h]⟩

/-- The list of a `Fragment` (sec-fragments-syntax). -/
theorem fragment_listed {root : PNode} {a b ts} (hm : Matched C.S X NT.Fragment a b ts)
    (hk : Ok (.node NT.Fragment a b ts)) (hp : Part root (.node NT.Fragment a b ts)) :
    Listed C X root [] a b (nodes C (.node NT.Fragment a b ts) hk) := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [r15] at hb; cases hb
  exact kids_listed (fragment_kids (by decide) hx rfl) hk hp

theorem starts_slash {m : Nat} : C.startsWith m "/>" = true ↔ C.S[m]? = some 47 ∧ C.S[m + 1]? = some 62 := by
  unfold Ctx.startsWith
  rw [show stringToCps "/>" = [47, 62] from rfl, Pkg09ControlFlow01.litAt_cons, Pkg09ControlFlow01.litAt_cons]
  simp [litAt]

theorem name_str {i : Nat} {w : List Nat} (x : TagAt C.S i w) : C.str (i + 1) (i + 1 + w.length) = cpsToString w := by
  unfold Ctx.str Ctx.cps
  congr 1
  exact Pkg02Markup02.slice_lit x.name rfl

theorem word_name {w : List Nat} {ls : List String} {ws : List (List Nat × Bool)}
    (h : ws = ls.map fun s => (stringToCps s, false)) (hf : ls.all (fun s => !s.toList.contains '\uFFFD') = true) :
    ls.contains (cpsToString w) = isWord w ws := by
  subst h
  rw [Bool.eq_iff_iff, List.contains_iff_mem, isWord_plain (by simp)]
  constructor
  · intro hm
    have := List.all_eq_true.mp hf _ hm
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact List.mem_map.mpr ⟨_, hm, by rw [← (cps_eq this).mp rfl]⟩
  · intro hm
    obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
    have := List.all_eq_true.mp hf _ hs
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    cases he
    rw [(cps_eq this).mpr rfl]; exact hs

/-- The void element names of the grammar are those of the construction (sec-void-elements). -/
theorem void_words : voidWords = ([33, 100, 111, 99, 116, 121, 112, 101], true) :: voidNames.map (fun s => (stringToCps s, false)) ∨
    voidWords = voidNames.map (fun s => (stringToCps s, false)) ++ [([33, 100, 111, 99, 116, 121, 112, 101], true)] := by
  decide +kernel

theorem raw_words : rawWords = ["script", "style"].map fun s => (stringToCps s, false) := by decide +kernel

theorem lower_string {w : List Nat} {v : List Nat} (hv : v.all (· < 128) = true) :
    (stringToCps (cpsToString w)).map lowerAscii = v ↔ w.map lowerAscii = v := by
  unfold stringToCps cpsToString
  rw [String.toList_ofList]
  induction w generalizing v with
  | nil => simp
  | cons c w ih =>
    cases v with
    | nil => simp
    | cons d v =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [List.map_cons, List.cons.injEq, ih hv.2]
      refine and_congr ?_ Iff.rfl
      split
      · exact Iff.rfl
      · rename_i hc
        have h1 : lowerAscii (Char.toNat '\uFFFD') = 65533 := by decide
        have h2 : ¬ c < 128 := fun h => hc (.inl (by omega))
        have h3 : lowerAscii c = c := by unfold lowerAscii; split <;> omega
        rw [h1, h3]
        constructor <;> intro h <;> omega

theorem isVoid_name (w : List Nat) : isVoidName (cpsToString w) = isWord w voidWords := by
  have h1 := word_name (w := w) (ls := voidNames) rfl (by decide +kernel)
  have h2 : ((stringToCps (cpsToString w)).map lowerAscii == stringToCps "!doctype") =
      isWord w [([33, 100, 111, 99, 116, 121, 112, 101], true)] := by
    rw [Bool.eq_iff_iff, beq_iff_eq, lower_string (by decide)]
    simp only [isWord, List.any_cons, List.any_nil, Bool.or_false, ite_true, beq_iff_eq]
    rw [show stringToCps "!doctype" = [33, 100, 111, 99, 116, 121, 112, 101].map lowerAscii by decide]
  unfold isVoidName
  rw [h1, h2]
  rcases void_words with h | h <;> rw [h] <;> simp only [isWord, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  rw [Bool.or_comm]

theorem isRaw_name (w : List Nat) : (cpsToString w == "script" || cpsToString w == "style") = isWord w rawWords := by
  rw [← word_name (w := w) raw_words (by decide +kernel), List.contains_cons, List.contains_cons]
  simp only [List.contains_nil, Bool.or_false]

theorem ended : ∀ {k : Nat}, contentAlts.contains (.nt k) = true →
    [Label.nt NT.EndTag, .nt NT.RegularElementTextareaEnd].contains (.nt k) = false ∧
    [Label.nt NT.ElementName].contains (.nt k) = false := by
  intro k hk
  rw [List.contains_iff_mem] at hk
  simp only [contentAlts, List.mem_cons, List.not_mem_nil, or_false, Label.nt.injEq] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem pick_skip {ls : List Label} {c : PNode} {cs : Forest} (hc : ls.contains c.label = false) :
    pick? ls (c :: cs) = (pick? ls cs).map fun r => ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩ := by
  rw [pick?, dite_eq_right (by rw [hc]; exact Bool.false_ne_true)]

theorem pick_take {ls : List Label} {c : PNode} {cs : Forest} (hc : ls.contains c.label = true) :
    pick? ls (c :: cs) = some ⟨c, List.mem_cons_self .., hc⟩ := by
  rw [pick?, dite_eq_left hc]

/-- What `Build.tagged` gives for the node of an element with the name `w` and a start tag up to `m`. -/
theorem tagged_eq {n i j m a : Nat} {ts us : Forest} {form : ElementForm}
    (h : Ok (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us))) :
    ∃ hs, tagged C (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us)) h form =
      let e : Element := ⟨form, C.str (i + 1) a, ⟨i + 1, a⟩, startTag C (.node NT.StartTag a m ts) hs, [],
        .selfClosing, ⟨i, j⟩⟩
      if C.startsWith m "/>" then e
      else if form == .regular && isVoidName e.name then { e with ending := .void }
      else if form == .regular && (e.name == "script" || e.name == "style") then
        { e with
            ending := .endTag
            children := [.text ⟨C.str (m + 1) (j - (e.name.length + 3)), C.str (m + 1) (j - (e.name.length + 3)),
              ⟨m + 1, j - (e.name.length + 3)⟩⟩] }
      else { e with
        children := content C (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: us)) h
        ending := if (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] us).isSome then .endTag
          else if form == .regular then .implicit else .endTag } := by
  refine ⟨child_ok h (by simp), ?_⟩
  rw [tagged.eq_def]
  simp only
  rw [pick_take (ls := [.nt NT.ElementName]) (by rfl), pick_skip (ls := [.nt NT.StartTag]) (by rfl),
    pick_take (ls := [.nt NT.StartTag]) (by rfl), pick_skip (ls := [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd]) (by rfl),
    pick_skip (ls := [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd]) (by rfl)]
  simp only [Option.map_some, Option.isSome_map]
  rfl

theorem content_nodes {n i j m a k t : Nat} {ts us vs : Forest} (hk : contentAlts.contains (.nt k) = true)
    (h : Ok (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts :: .node k (m + 1) t us :: vs))) :
    ∃ hc, content C (.node n i j (.node NT.ElementName (i + 1) a [] :: .node NT.StartTag a m ts ::
      .node k (m + 1) t us :: vs)) h = nodes C (.node k (m + 1) t us) hc := by
  refine ⟨child_ok h (by simp), ?_⟩
  rw [content.eq_def]
  simp only
  rw [pick_skip (ls := contentAlts) (by rfl), pick_skip (ls := contentAlts) (by rfl), pick_take (ls := contentAlts) (show contentAlts.contains (PNode.label (.node k (m + 1) t us)) = true from hk)]
  rfl

/-! ## Elements -/

variable {root : PNode}

theorem no_slash {m : Nat} (h : C.S[m]? = some 62) : C.startsWith m "/>" = false := by
  cases hh : C.startsWith m "/>" with
  | false => rfl
  | true => rw [(starts_slash.mp hh).1] at h; cases h

theorem content_area {n i j m a t t' : Nat} {ts us vs : Forest}
    (h : Ok (.node n i j [.node NT.ElementName (i + 1) a [], .node NT.StartTag a m ts,
      .node NT.RegularElementTextareaContent (m + 1) t us, .node NT.RegularElementTextareaEnd t t' vs])) :
    ∃ hc, content C (.node n i j [.node NT.ElementName (i + 1) a [], .node NT.StartTag a m ts,
      .node NT.RegularElementTextareaContent (m + 1) t us, .node NT.RegularElementTextareaEnd t t' vs]) h =
      textareaContent C (.node NT.RegularElementTextareaContent (m + 1) t us) hc := by
  refine ⟨child_ok h (by simp), ?_⟩
  rw [content.eq_def]
  simp only
  rw [pick_skip (ls := contentAlts) (by rfl), pick_skip (ls := contentAlts) (by rfl), pick_none (by rfl)]
  simp only [Option.map_none]
  rw [pick_skip (ls := [.nt NT.RegularElementTextareaContent]) (by rfl),
    pick_skip (ls := [.nt NT.RegularElementTextareaContent]) (by rfl),
    pick_take (ls := [.nt NT.RegularElementTextareaContent]) (by rfl)]
  rfl

/-- **A `RegularElement` in the abstract syntax** (sec-elements-syntax). -/
theorem regular_case {i j : Nat} {cs : Forest} (hm : Matched C.S X NT.RegularElement i j cs)
    (h : Ok (.node NT.RegularElement i j cs)) (hp : Part root (.node NT.RegularElement i j cs)) :
    NodeCase C X root i j (.element (tagged C (.node NT.RegularElement i j cs) h .regular)) := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [r25] at hb; cases hb
  obtain ⟨w, m, ts, us, x, rfl, h1, h2⟩ := regular_body hx
  clear hx
  obtain ⟨hs, he⟩ := tagged_eq (C := C) (form := .regular) h
  rw [he]
  clear he
  simp only [name_str x, isVoid_name, isRaw_name, show (ElementForm.regular == ElementForm.regular) = true from rfl,
    Bool.true_and]
  have st : ∀ ch en, StartAt C X ⟨.regular, cpsToString w, ⟨i + 1, i + 1 + w.length⟩,
      startTag C (.node NT.StartTag (i + 1 + w.length) m ts) hs, ch, en, ⟨i, j⟩⟩ i w m :=
    fun ch en => ⟨x, rfl, rfl, ts, hs, h1, rfl⟩
  have hlen : (cpsToString w).length = w.length := by simp [cpsToString]
  cases h2 with
  | self h3 h4 =>
    rw [ite_eq_left (starts_slash.mpr ⟨h3, h4⟩)]
    exact .regular rfl rfl (st _ _) (.self h3 h4 rfl rfl)
  | void h3 h4 =>
    rw [ite_eq_right (by rw [no_slash h4]; exact Bool.false_ne_true), ite_eq_left h3]
    exact .regular rfl rfl (st _ _) (.void h3 h4 rfl rfl)
  | @raw t h3 h4 h5 h6 h7 =>
    have hv : isWord w voidWords = false := by
      rw [isWord_plain (by decide +kernel)] at h3
      have := List.all_eq_true.mp (show rawWords.all (fun p => !isWord p.1 voidWords) = true by decide +kernel) _ h3
      simpa using this
    rw [ite_eq_right (by rw [no_slash h4]; exact Bool.false_ne_true), ite_eq_right (by rw [hv]; exact Bool.false_ne_true),
      ite_eq_left h3, hlen, show t + w.length + 3 - (w.length + 3) = t by omega]
    exact .regular rfl rfl (st _ _) (.raw h3 h4 h5 h6 h7 rfl rfl)
  | @area t j ts' vs h3 h4 h5 h6 =>
    have hv : isWord w voidWords = false := by subst h3; decide +kernel
    have hr : isWord w rawWords = false := by subst h3; decide +kernel
    rw [ite_eq_right (by rw [no_slash h4]; exact Bool.false_ne_true), ite_eq_right (by rw [hv]; exact Bool.false_ne_true),
      ite_eq_right (by rw [hr]; exact Bool.false_ne_true)]
    obtain ⟨hc, he⟩ := content_area (C := C) h
    rw [he]
    exact .regular rfl rfl (st _ _) (.area h3 h4 h5 h6 rfl ⟨hc, rfl⟩)
  | @content k t j ts' vs h3 h4 h5 h6 h7 =>
    obtain ⟨hc, he⟩ := content_nodes (C := C) h5 h
    rw [ite_eq_right (by rw [no_slash h4]; exact Bool.false_ne_true), ite_eq_right (by rw [h3.1]; exact Bool.false_ne_true),
      ite_eq_right (by rw [h3.2.1]; exact Bool.false_ne_true), he, pick_skip (ended h5).1, Option.isSome_map]
    have hl := kids_listed (C := C) (root := root) h6 hc (.child hp (by simp))
    refine .regular rfl rfl (st _ _) (.content h3 h4 hl ?_)
    cases h7 with
    | endTag h8 => exact .endTag h8
    | otherEndTag h8 h9 h10 => exact .otherEndTag h8 h9 h10
    | startTag h8 h9 h10 => exact .startTag h8 h9 h10

/-- **A `RegularElementOmittedEnd` in the abstract syntax** (sec-implicitly-closed-elements). -/
theorem omitted_case {i j : Nat} {cs : Forest} (hm : Matched C.S X NT.RegularElementOmittedEnd i j cs)
    (h : Ok (.node NT.RegularElementOmittedEnd i j cs)) (hp : Part root (.node NT.RegularElementOmittedEnd i j cs)) :
    ∃ e w m t, node C (.node NT.RegularElementOmittedEnd i j cs) h = .element e ∧ e.form = .regular ∧ e.span = ⟨i, j⟩ ∧
      StartAt C X e i w m ∧ Normal w ∧ C.S[m]? = some 62 ∧ Listed C X root w (m + 1) j e.children ∧
      e.ending = .implicit ∧ TagAt C.S j t ∧ closesByStartTag w t = true ∧ Omits C.S X i := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  rw [r44] at hb; cases hb
  have ho : Omits C.S X i := by
    intro Δ hn
    have h1 := ref_env (by decide) hn Γ
    have h2 := MatchT.ref r44 hx
    exact Bool.false_ne_true (congrArg Option.isSome (h1.det h2))
  obtain ⟨w, m, ts, k, ks, c, x, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := omitted_body hx
  clear hx
  obtain ⟨hc, he⟩ := content_nodes (C := C) h4 h
  have hl := kids_listed (C := C) (root := root) h5 hc (.child hp (by simp))
  refine ⟨⟨.regular, cpsToString w, ⟨i + 1, i + 1 + w.length⟩,
    startTag C (.node NT.StartTag (i + 1 + w.length) m ts) (child_ok h (by simp)),
    nodes C (.node k (m + 1) j ks) hc, .implicit, ⟨i, j⟩⟩, w, m, c, ?_, rfl, rfl,
    ⟨x, rfl, rfl, ts, child_ok h (by simp), h1, rfl⟩, h2, h3, hl, rfl, h6, h7, ho⟩
  rw [node.eq_def]
  simp only
  rw [dite_eq_right (by decide), element.eq_def]
  simp only
  rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_left trivial, he, ← name_str x]
  rfl

/-- The nodes of a match of a choice of nonterminals: the node of one of them, with the same range. -/
def refsOf : Expr → Option (List Nat)
  | .ref n => if grammar.hidden n then none else some [n]
  | .choice (.ref n) b => if grammar.hidden n then none else (refsOf b).map (n :: ·)
  | _ => none

theorem refs_some {e : Expr} : ∀ {ks i Γ j Γ' cs}, refsOf e = some ks →
    MatchT grammar C.S X e i Γ (some (j, Γ', cs)) → ∃ k us, k ∈ ks ∧ cs = [.node k i j us] := by
  have one : ∀ {n i Γ j Γ' cs}, ¬ grammar.hidden n = true → MatchT grammar C.S X (.ref n) i Γ (some (j, Γ', cs)) →
      ∃ us, cs = [.node n i j us] := fun hn h => ref_some (by simpa using hn) h
  induction e with
  | ref n =>
    intro ks i Γ j Γ' cs hk h
    unfold refsOf at hk
    split at hk
    · cases hk
    · rename_i hn; cases hk
      obtain ⟨us, rfl⟩ := one hn h; exact ⟨n, us, by simp, rfl⟩
  | choice a b _ ih =>
    intro ks i Γ j Γ' cs hk h
    cases a with
    | ref n =>
      unfold refsOf at hk
      split at hk
      · cases hk
      · rename_i hn
        obtain ⟨ks', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
        rcases inv_choice h with ⟨q, h1, hq⟩ | ⟨-, h1⟩
        · cases hq
          obtain ⟨us, rfl⟩ := one hn h1; exact ⟨n, us, by simp, rfl⟩
        · obtain ⟨k, us, hk, rfl⟩ := ih hk' h1
          exact ⟨k, us, List.mem_cons_of_mem _ hk, rfl⟩
    | _ => cases hk
  | _ => intro ks i Γ j Γ' cs hk; cases hk

/-- An element with an ordinary fragment and an end tag of its own (sec-component-elements-syntax,
    sec-special-elements-syntax-grammar). -/
theorem tagged_case {n i j : Nat} {cs : Forest} {form : ElementForm} (hf : form ≠ .regular) (ho : form ≠ .options) {Γ Γ'}
    (hx : MatchT grammar C.S X (opening (selfOr (.seq (.ref 15) (.ref 24)))) i Γ (some (j, Γ', cs)))
    (hsub : ∀ a b us, .node NT.Fragment a b us ∈ cs → Tree (Matched C.S X) (.node NT.Fragment a b us))
    (h : Ok (.node n i j cs)) (hp : Part root (.node n i j cs)) :
    NodeCase C X root i j (.element (tagged C (.node n i j cs) h form)) := by
  have hf' : (form == .regular) = false := by cases form <;> first | rfl | exact absurd rfl hf
  obtain ⟨w, m, ts, us, x, rfl, h1, h2⟩ := opening_match hx
  obtain ⟨hs, he⟩ := tagged_eq (C := C) (form := form) h
  rw [he]
  simp only [name_str x, hf', Bool.false_and, Bool.false_eq_true, ite_false]
  rcases selfOr_match h2 with ⟨h3, h4, rfl, rfl⟩ | ⟨h3, h4⟩
  · rw [ite_eq_left (starts_slash.mpr ⟨h3, h4⟩)]
    exact .other hf rfl (.inl ⟨ho, w, x, rfl⟩) (.inl rfl)
  · obtain ⟨t, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
    cases env_ref h5
    obtain ⟨ks, rfl⟩ := ref_some (by decide +kernel) h5
    obtain ⟨g, h7, rfl, vs, rfl⟩ := endTag_match x.chars h6
    obtain ⟨hc, he⟩ := content_nodes (C := C) (k := 15) (by decide +kernel) h
    rw [ite_eq_right (by rw [no_slash h3]; exact Bool.false_ne_true)]
    simp only [List.cons_append, List.nil_append]
    rw [ite_self, show ∀ h', content C (.node n i (g + 1) [.node NT.ElementName (i + 1) (i + 1 + w.length) [],
      .node NT.StartTag (i + 1 + w.length) m ts, .node 15 (m + 1) t ks, .node 24 t (g + 1) vs]) h' = _ from fun _ => he]
    have hfr := hsub _ _ ks (show PNode.node NT.Fragment (m + 1) t ks ∈ _ by simp)
    cases hfr with
    | node hq _ =>
      exact .other hf rfl (.inl ⟨ho, w, x, rfl⟩) (.inr ⟨m + 1, t, w, g, fragment_listed hq hc (.child hp (by simp)), h7, rfl, rfl, rfl⟩)

/-- The alternatives of `SpecialElement` are a lookahead for the name and `SpecialElementTag`. -/
def specialRule (n : Nat) : Bool := match grammar.rules[n]? with
  | some (.seq (.and _) (.ref m)) => m == NT.SpecialElementTag
  | _ => false

theorem special_rules : ([119, 120, 121, 122, 123, 124, 127, 128, 129, 125].all specialRule &&
    decide (refsOf rule118 = some [119, 120, 121, 122, 123, 124, 127, 128, 129, 125])) = true := by decide +kernel

theorem name_options : "svelte:options" = cpsToString (stringToCps "svelte:options") := by decide +kernel

theorem special_eq {n i j : Nat} {ws : Forest} (hn : n ∈ [119, 120, 121, 122, 123, 124, 127, 128, 129, 125])
    (h : Ok (.node NT.SpecialElement i j [.node n i j [.node NT.SpecialElementTag i j ws]])) :
    ∃ hi, element C (.node NT.SpecialElement i j [.node n i j [.node NT.SpecialElementTag i j ws]]) h =
      tagged C (.node NT.SpecialElementTag i j ws) hi (.special (specialKind n)) := by
  refine ⟨child_ok (child_ok h (List.mem_singleton.mpr rfl)) (List.mem_singleton.mpr rfl), ?_⟩
  rw [element.eq_def]
  simp only
  rw [dite_eq_right (by decide), dite_eq_left trivial]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The other elements in the abstract syntax** (sec-component-elements-syntax,
    sec-special-elements-syntax-grammar, sec-svelte-options-syntax). -/
theorem element_case {k i j : Nat} {us : Forest} (hk : k ∈ [NT.SvelteOptionsElement, NT.SpecialElement, NT.ComponentElement, NT.RegularElement])
    (ht : Tree (Matched C.S X) (.node k i j us)) (h : Ok (.node k i j us)) (hp : Part root (.node k i j us)) :
    NodeCase C X root i j (.element (element C (.node k i j us) h)) := by
  cases ht with
  | node hm hc =>
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- `<svelte:options>`
    rw [element.eq_def]
    simp only
    rw [dite_eq_left trivial]
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    rw [r14] at hb; cases hb
    unfold rule14 at hx
    obtain ⟨a, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
    obtain ⟨h1', -, -, rfl⟩ := lit_some h1
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨rfl, rfl⟩ := Pkg02Markup02.not_some h3
    obtain ⟨m, _, _, _, h5, h6, rfl⟩ := inv_seq_some h4
    obtain ⟨ts, rfl⟩ := ref_some (by decide +kernel) h5
    rcases selfOr_match h6 with ⟨h7, h8, rfl, rfl⟩ | ⟨h7, h8⟩
    · refine .other (by simp) rfl (.inr h1') (.inl ?_)
      simp only
      rw [content.eq_def]
      simp only
      rw [pick_none (by rfl), pick_none (by rfl)]
    · obtain ⟨t, _, _, _, h9, h10, rfl⟩ := inv_seq_some h8
      obtain ⟨ks, rfl⟩ := ref_some (by decide +kernel) h9
      obtain ⟨_, _, _, _, h11, h12, rfl⟩ := inv_seq_some h10
      obtain ⟨h11', rfl, -, rfl⟩ := lit_some h11
      obtain ⟨g, _, _, _, h13, h14, rfl⟩ := inv_seq_some h12
      obtain ⟨h15, rfl, rfl⟩ := lit1_some h14
      obtain ⟨rfl, -⟩ := ws_some h13
      have hws := (Pkg09ControlFlow01.ws_some h13.toMatch).1
      have hq := hc (.node 15 (m + 1) t ks) (by simp)
      have hke : Ok (.node 15 (m + 1) t ks) := child_ok h (by simp)
      cases hq with
      | node hq _ =>
      have hl := fragment_listed (C := C) (root := root) hq hke (.child hp (by simp))
      refine .other (by simp) rfl (.inr h1') (.inr ⟨m + 1, t, stringToCps "svelte:options", g, ?_, ?_, name_options, rfl, ?_⟩)
      · simp only
        rw [content.eq_def]
        simp only [List.nil_append, List.cons_append]
        rw [pick_skip (ls := contentAlts) (by rfl), pick_take (ls := contentAlts) (by rfl)]
        exact hl
      · obtain ⟨g1, g2⟩ := Pkg09ControlFlow01.litAt_cons.mp h11'
        obtain ⟨g2, g3⟩ := Pkg09ControlFlow01.litAt_cons.mp g2
        exact ⟨g1, g2, g3, by decide, hws, h15⟩
      · simp only [List.nil_append, List.cons_append]
        rw [need_first h _ (by rfl)]
        rw [show C.startsWith (PNode.node 55 _ m ts).stop "/>" = C.startsWith m "/>" from rfl, no_slash h7]
        rfl
  · -- special elements
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    rw [r118] at hb; cases hb
    have hs := special_rules
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨n, vs, hn, rfl⟩ := refs_some hs.2 hx
    have hq := hc _ (List.mem_singleton.mpr rfl)
    cases hq with
    | node hq hc' =>
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hq
    have hr := List.all_eq_true.mp hs.1 n hn
    unfold specialRule at hr
    rw [hb] at hr
    split at hr
    · rename_i m heq
      cases heq
      simp only [beq_iff_eq] at hr
      subst hr
      obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
      obtain ⟨rfl, rfl, rfl⟩ := and_some h1
      obtain ⟨ws, rfl⟩ := ref_some (by decide +kernel) h2
      have hq := hc' _ (List.mem_singleton.mpr rfl)
      cases hq with
      | node hq hc'' =>
      obtain ⟨e, Γ, Γ', hb, hx⟩ := hq
      rw [show grammar.rules[NT.SpecialElementTag]? = some rule126 from r126] at hb; cases hb
      obtain ⟨hi, he⟩ := special_eq (C := C) hn h
      simp only [List.nil_append]
      rw [he]
      have hp2 : Part root (.node n _ j [.node NT.SpecialElementTag _ j ws]) := .child hp (List.mem_singleton.mpr rfl)
      exact tagged_case (by simp) (by simp) hx (fun a b us hm => hc'' _ hm) hi (.child hp2 (List.mem_singleton.mpr rfl))
    · cases hr
  · -- components
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_left trivial]
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    rw [r117] at hb; cases hb
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := inv_seq_some hx
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := inv_seq_some h2
    obtain ⟨rfl, rfl, rfl⟩ := and_some h3
    exact tagged_case (by simp) (by simp) (MatchT.seqOk h1 h4) (fun a b us hm => hc _ hm) h hp
  · rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
    exact regular_case hm h hp

/-! ## Blocks -/

/-- A fragment of a block (sec-blocks-syntax), which ends in front of `{`. -/
def InBlock (C : Ctx) (X : Ext) (root : PNode) (l : List Node) : Prop :=
  ∃ a b, Listed C X root [] a b l ∧ C.S[b]? = some 123

/-- A parse tree whose root is not a clause of a block: every part is a match. -/
def Good (S : Array Nat) (X : Ext) (root : PNode) : Prop :=
  ∀ t, Part root t → Tree (Matched S X) t ∧ PartOk S X t

theorem inBlock_nodes (H : Good C.S X root) {n i j : Nat} {cs : Forest} (hp : Part root (.node n i j cs))
    (hn : n ∈ blockRules) {f : PNode} (hf : f ∈ cs) (hl : [Label.nt NT.Fragment].contains f.label = true)
    (hk : Ok f) : InBlock C X root (nodes C f hk) := by
  cases f with
  | ext => simp [PNode.label] at hl
  | node m a b us =>
    have hm : m = NT.Fragment := by simpa [PNode.label] using hl
    subst hm
    have hpf := Part.child hp hf
    cases (H _ hpf).1 with
    | node hq _ => exact ⟨a, b, fragment_listed hq hk hpf, block_follow (H _ hp).2 hn hf⟩

theorem pick_has {ls : List Label} {cs : Forest} (h : hasLabel ls cs = true) : ∃ r, pick? ls cs = some r := by
  cases hp : pick? ls cs with
  | some r => exact ⟨r, rfl⟩
  | none =>
    exfalso
    induction cs with
    | nil => simp [hasLabel] at h
    | cons c cs ih =>
      unfold pick? at hp
      split at hp
      · cases hp
      · rename_i hc
        simp only [Option.map_eq_none_iff] at hp
        simp only [hasLabel, List.any_cons, Bool.or_eq_true] at h
        exact ih (h.resolve_left hc) hp

theorem else_inBlock (H : Good C.S X root) {t : PNode} (hp : Part root t) (hn : t.label = .nt NT.IfBlockElse ∨ t.label = .nt NT.EachBlockElse)
    (h : Ok t) : InBlock C X root (elseFragment C t h) := by
  cases t with
  | ext => simp [PNode.label] at hn
  | node n i j cs =>
    have hb : n ∈ blockRules := by
      rcases hn with hn | hn <;> cases hn <;> decide
    have hr : [Label.nt NT.Fragment] ∈ reqs n := by
      rcases hn with hn | hn <;> cases hn <;> decide
    rw [elseFragment.eq_def]
    simp only
    obtain ⟨r, hr⟩ := pick_has (req_has h hr)
    rw [hr]
    exact inBlock_nodes H hp hb r.2.1 r.2.2 _

theorem clause_inBlock (H : Good C.S X root) {t : PNode} (hp : Part root t) (hn : t.label = .nt NT.AwaitBlockThen ∨ t.label = .nt NT.AwaitBlockCatch)
    (h : Ok t) : InBlock C X root (awaitClause C t h).body := by
  cases t with
  | ext => simp [PNode.label] at hn
  | node n i j cs =>
    have hb : n ∈ blockRules := by
      rcases hn with hn | hn <;> cases hn <;> decide
    have hr : [Label.nt NT.Fragment] ∈ reqs n := by
      rcases hn with hn | hn <;> cases hn <;> decide
    rw [awaitClause.eq_def]
    simp only
    obtain ⟨r, hr⟩ := pick_has (req_has h hr)
    rw [hr]
    exact inBlock_nodes H hp hb r.2.1 r.2.2 _

theorem alternate_inBlock (H : Good C.S X root) (t : PNode) : ∀ (h : Ok t), Part root t →
    (∀ b ∈ (ifAlternate C t h).1, InBlock C X root b.body) ∧
      ∀ l, (ifAlternate C t h).2 = some l → InBlock C X root l := by
  induction hs : sizeOf t using Nat.strongRecOn generalizing t with
  | _ s ihs =>
  subst hs
  intro h hp
  rw [ifAlternate.eq_def]
  split
  · rename_i n i j cs h
    simp only
    split
    · rename_i hn
      subst hn
      have hcl := need_label h [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide)
      have hcm := need_mem h [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by decide)
      split
      · rename_i m a b ccs _ _ _ _ _ _ _ _ _
        have hmem : PNode.node m a b ccs ∈ cs := by assumption
        have hlab : [Label.nt NT.IfBlockElseIf, .nt NT.IfBlockElse].contains (PNode.label (.node m a b ccs)) = true := by
          assumption
        have hpc := Part.child hp hmem
        split
        · rename_i hm
          subst hm
          split
          · rename_i x hx hxl heq'
            have ih := ihs _ (Nat.lt_trans (size_child hx) (size_child hmem)) x rfl (child_ok (child_ok h hmem) hx) (.child hpc hx)
            refine ⟨?_, ih.2⟩
            intro br hbr
            simp only [List.mem_cons] at hbr
            rcases hbr with rfl | hbr
            · exact inBlock_nodes H hpc (by decide) (need_mem _ _ _) (need_label _ [.nt NT.Fragment] _) _
            · exact ih.1 br hbr
          · refine ⟨?_, by simp⟩
            intro br hbr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
            subst hbr
            exact inBlock_nodes H hpc (by decide) (need_mem _ _ _) (need_label _ [.nt NT.Fragment] _) _
        · rename_i hm
          refine ⟨by simp, ?_⟩
          intro l hl; cases hl
          refine else_inBlock H hpc (.inl ?_) _
          simp [PNode.label] at hlab ⊢
          exact hlab.resolve_left hm
      · simp
    · simp
  · simp

theorem rest_inBlock (H : Good C.S X root) {t : PNode} (hp : Part root t) (hl : t.label = .nt NT.AwaitBlockRest) (h : Ok t)
    (e : Js) (i j : Nat) : nodeSpan (awaitRest C e i j t h) = ⟨i, j⟩ ∧ (∃ b, awaitRest C e i j t h = .awaitBlock b) ∧
      ∀ l ∈ fragmentsOf (awaitRest C e i j t h), InBlock C X root l := by
  cases t with
  | ext => simp [PNode.label] at hl
  | node n a b cs =>
    have hl : n = NT.AwaitBlockRest := by simpa [PNode.label] using hl
    subst hl
    rw [awaitRest.eq_def]
    simp only [dite_true]
    have op := inBlock_nodes (C := C) H hp (by decide) (need_mem h [.nt NT.Fragment] (by decide)) (need_label h [.nt NT.Fragment] (by decide))
      (child_ok h (need h [.nt NT.Fragment] (by decide)).2.1)
    let CL : Option AwaitClause → Prop := fun c => ∀ x, c = some x → InBlock C X root x.body
    have mk : ∀ (pend : Option (List Node)) (t c : Option AwaitClause),
        (∀ l, pend = some l → InBlock C X root l) → CL t → CL c →
        nodeSpan (.awaitBlock ⟨e, pend, t, c, ⟨i, j⟩⟩) = ⟨i, j⟩ ∧ (∃ b, Node.awaitBlock ⟨e, pend, t, c, ⟨i, j⟩⟩ = .awaitBlock b) ∧
          ∀ l ∈ fragmentsOf (.awaitBlock ⟨e, pend, t, c, ⟨i, j⟩⟩), InBlock C X root l := by
      intro pend t c h1 h2 h3
      refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
      intro l hl
      simp only [fragmentsOf, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hl
      rcases hl with (hl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact h1 l hl
      · exact h2 x hx
      · exact h3 x hx
    split
    · refine mk _ _ _ (by simp) (by intro x hx; cases hx; exact op) ?_
      intro x hx
      split at hx
      · rename_i hm hlb _; cases hx; exact clause_inBlock H (.child hp hm) (.inr (by simpa using hlb)) _
      · cases hx
    · split
      · refine mk _ _ _ (by simp) ?_ (by intro x hx; cases hx; exact op)
        intro x hx
        split at hx
        · rename_i hm hlb _; cases hx; exact clause_inBlock H (.child hp hm) (.inl (by simpa using hlb)) _
        · cases hx
      · refine mk _ _ _ (by intro l hl; cases hl; exact op) ?_ ?_
        · intro x hx
          split at hx
          · rename_i hm hlb _; cases hx; exact clause_inBlock H (.child hp hm) (.inl (by simpa using hlb)) _
          · cases hx
        · intro x hx
          split at hx
          · rename_i hm hlb _; cases hx; exact clause_inBlock H (.child hp hm) (.inr (by simpa using hlb)) _
          · cases hx

/-- A node that is a block. -/
def isBlock : Node → Bool
  | .ifBlock _ | .eachBlock _ | .awaitBlock _ | .keyBlock _ | .snippetBlock _ => true
  | _ => false

theorem block_case (H : Good C.S X root) {n i j : Nat} {cs : Forest} (hp : Part root (.node n i j cs))
    (hl : blockAlts.contains (.nt n) = true) (h : Ok (.node n i j cs)) :
    nodeSpan (block C (.node n i j cs) h) = ⟨i, j⟩ ∧ isBlock (block C (.node n i j cs) h) = true ∧
      ∀ l ∈ fragmentsOf (block C (.node n i j cs) h), InBlock C X root l := by
  have fr : ∀ (_ : n ∈ blockRules) (h' : [.nt NT.Fragment] ∈ reqs n), InBlock C X root
      (nodes C (need h [.nt NT.Fragment] h').1 (child_ok h (need h [.nt NT.Fragment] h').2.1)) :=
    fun hn h' => inBlock_nodes H hp hn (need_mem h _ h') (need_label h _ h') _
  rw [block.eq_def]
  simp only
  split
  · rename_i hn
    subst hn
    split
    · rename_i a hm hla _
      have ha := alternate_inBlock (C := C) H a (child_ok h hm) (.child hp hm)
      refine ⟨rfl, rfl, ?_⟩
      intro l hl
      simp only [fragmentsOf, List.map_cons, List.mem_cons, List.mem_map, List.mem_append,
        Option.mem_toList, List.cons_append] at hl
      rcases hl with rfl | ⟨b, hb, rfl⟩ | hl
      · exact fr (by decide) _
      · exact ha.1 b hb
      · exact ha.2 l hl
    · refine ⟨rfl, rfl, ?_⟩
      intro l hl
      simp only [fragmentsOf, List.map_cons, List.map_nil, Option.toList_none, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; exact fr (by decide) _
  · split
    · rename_i hn
      subst hn
      refine ⟨rfl, rfl, ?_⟩
      intro l hl
      simp only [fragmentsOf, List.mem_cons, Option.mem_toList] at hl
      rcases hl with rfl | hl
      · exact fr (by decide) _
      · split at hl
        · rename_i hm hlb _; cases hl; exact else_inBlock H (.child hp hm) (.inr (by simpa using hlb)) _
        · cases hl
    · split
      · rename_i hn
        subst hn
        refine ⟨rfl, rfl, ?_⟩
        intro l hl
        simp only [fragmentsOf, List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; exact fr (by decide) _
      · split
        · rename_i hn
          subst hn
          refine ⟨rfl, rfl, ?_⟩
          intro l hl
          simp only [fragmentsOf, List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl; exact fr (by decide) _
        · split
          · rename_i hn
            subst hn
            obtain ⟨h1, ⟨b, h2⟩, h3⟩ := rest_inBlock (C := C) (root := root) H (.child hp (need_mem h [.nt NT.AwaitBlockRest] (by decide)))
              (by simpa using need_label h [.nt NT.AwaitBlockRest] (by decide)) (child_ok h (need h [.nt NT.AwaitBlockRest] (by decide)).2.1)
              (C.jsOf .expression (need h [.ext .expression] (by decide)).1) i j
            exact ⟨h1, by rw [h2]; rfl, h3⟩
          · exfalso
            simp [blockAlts] at hl
            omega

/-- The productions that begin with `{`. -/
theorem brace_check : ((blockAlts ++ specialTagAlts).all fun l => match l with
    | .nt n => lead 0 (grammar.rules[n]?.getD .any) false
    | _ => false) = true := by decide +kernel

theorem brace_start {n i j : Nat} {cs : Forest} (hn : (blockAlts ++ specialTagAlts).contains (.nt n) = true)
    (hm : Matched C.S X n i j cs) : C.S[i]? = some 123 := by
  obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
  have := List.all_eq_true.mp brace_check _ (List.contains_iff_mem.mp hn)
  simp only [hb, Option.getD_some] at this
  exact lead_sound hx rfl (by simp) this

theorem specialTag_case {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) :
    nodeSpan (specialTag C (.node n i j cs) h) = ⟨i, j⟩ ∧ fragmentsOf (specialTag C (.node n i j cs) h) = [] ∧
    (∀ t, specialTag C (.node n i j cs) h ≠ .text t) ∧ (∀ c, specialTag C (.node n i j cs) h ≠ .comment c) ∧
    (∀ e, specialTag C (.node n i j cs) h ≠ .element e) ∧ ∀ t, specialTag C (.node n i j cs) h ≠ .expressionTag t := by
  unfold specialTag
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- The alternatives of `Node`, `Element`, `Block` and `SpecialTag`. -/
theorem node_refs : refsOf rule16 = some [17, 18, 21, 65, 86, 19] ∧ refsOf rule21 = some [14, 118, 117, 25] ∧
    refsOf rule65 = some [66, 71, 79, 77, 87] ∧ refsOf rule86 = some [90, 89, 91, 93, 92] := by decide +kernel

theorem ext_some {x : External} {i Γ j Γ' ts} (h : MatchT grammar C.S X (.ext x) i Γ (some (j, Γ', ts))) :
    ∃ a b, ts = [.ext x a b] := by
  generalize hr : some (j, Γ', ts) = r at h
  cases h with
  | ext =>
    cases hx : X x i with
    | none => rw [hx] at hr; cases hr
    | some q => rw [hx] at hr; cases hr; exact ⟨_, _, rfl⟩

/-- **The nodes of a fragment** (sec-fragments-syntax, sec-tree-construction): what the construction
    gives for a `Node` and a `RegularElementOmittedEnd` of the parse tree. -/
theorem node_case (H : Good C.S X root) {n i j : Nat} {cs : Forest} (hp : Part root (.node n i j cs))
    (hl : n = NT.Node ∨ n = NT.RegularElementOmittedEnd) (h : Ok (.node n i j cs)) :
    NodeCase C X root i j (node C (.node n i j cs) h) := by
  have ht := (H _ hp).1
  cases ht with
  | node hm hc =>
  rcases hl with rfl | rfl
  · rw [node.eq_def]
    simp only
    rw [dite_eq_left trivial]
    obtain ⟨e, Γ, Γ', hb, hx⟩ := hm
    rw [r16] at hb; cases hb
    obtain ⟨k, us, hk, rfl⟩ := refs_some node_refs.1 hx
    have hpk := Part.child hp (List.mem_singleton.mpr rfl)
    have htk := hc _ (List.mem_singleton.mpr rfl)
    have hneed : ∀ hr, need h nodeAlts hr = ⟨.node k i j us, List.mem_singleton.mpr rfl, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩ := by
      intro hr
      apply Subtype.ext
      refine need_first h hr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hneed]
    simp only
    have hok : Ok (.node k i j us) := child_ok h (List.mem_singleton.mpr rfl)
    show NodeCase C X root i j (inner C (.node k i j us) hok)
    cases htk with
    | node hmk hck =>
    rw [inner.eq_def]
    simp only
    obtain ⟨e, Δ, Δ', hb', hx'⟩ := hmk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · -- text
      rw [ite_eq_left (by decide)]
      rw [r17] at hb'
      have : us = [] := by
        cases hb'
        obtain ⟨_, _, _, _, h1, h2, h3⟩ := inv_seq_some (Pkg02Markup02.inv_plus hx')
        rw [(Pkg02Markup02.cls_some h1).2.1, (Pkg02Markup02.star_cls h2).1] at h3
        exact h3
      subst this
      exact .text ⟨_, _, _, by rw [show grammar.rules[NT.Text]? = some rule17 from r17]; exact hb', hx'⟩
    · -- a comment
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rw [r18] at hb'
      have : us = [] := by
        cases hb'
        obtain ⟨_, _, _, _, h1, h2, h3⟩ := inv_seq_some hx'
        obtain ⟨_, _, _, _, h4, h5, h6⟩ := inv_seq_some h2
        rw [h3, h6, (lit_some h1).2.2.2, (lit_some h5).2.2.2, (star_until h4 rfl).2.2.1]
        rfl
      subst this
      exact .comment ⟨_, _, _, by rw [show grammar.rules[NT.Comment]? = some rule18 from r18]; exact hb', hx'⟩
    · -- an element
      rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide)]
      rw [r21] at hb'; cases hb'
      obtain ⟨k, vs, hk, rfl⟩ := refs_some node_refs.2.1 hx'
      have hneed : ∀ hr, (need hok (elementAlts.take 4) hr).1 = .node k i j vs := by
        intro hr
        refine need_first hok hr ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> rfl
      have key : ∀ (c : PNode) (hck' : Ok c), c = .node k i j vs → NodeCase C X root i j (.element (element C c hck')) := by
        rintro c hck' rfl
        exact element_case hk (hck _ (List.mem_singleton.mpr rfl)) hck' (.child hpk (List.mem_singleton.mpr rfl))
      exact key _ _ (hneed _)
    · -- a block
      rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left (by decide)]
      rw [r65] at hb'; cases hb'
      obtain ⟨k, vs, hk, rfl⟩ := refs_some node_refs.2.2.1 hx'
      have hka : blockAlts.contains (.nt k) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
      have key : ∀ (c : PNode) (hck' : Ok c), c = .node k i j vs → NodeCase C X root i j (block C c hck') := by
        rintro c hck' rfl
        have hpc := Part.child hpk (List.mem_singleton.mpr rfl)
        obtain ⟨h1, h2, h3⟩ := block_case H hpc hka hck'
        have hs : C.S[i]? = some 123 := by
          cases (H _ hpc).1 with
          | node hq _ =>
            refine brace_start ?_ hq
            rw [List.contains_iff_mem] at hka ⊢; exact List.mem_append_left _ hka
        refine .block h1 hs ?_ ?_ ?_ ?_ h3 <;> intro t ht <;> rw [ht] at h2 <;> cases h2
      exact key _ _ (need_first hok (by decide) hka)
    · -- a special tag
      rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_left (by decide)]
      rw [r86] at hb'; cases hb'
      obtain ⟨k, vs, hk, rfl⟩ := refs_some node_refs.2.2.2 hx'
      have hka : specialTagAlts.contains (.nt k) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
      have key : ∀ (c : PNode) (hck' : Ok c), c = .node k i j vs → NodeCase C X root i j (specialTag C c hck') := by
        rintro c hck' rfl
        have hpc := Part.child hpk (List.mem_singleton.mpr rfl)
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := specialTag_case (C := C) hck'
        have hs : C.S[i]? = some 123 := by
          cases (H _ hpc).1 with
          | node hq _ =>
            refine brace_start ?_ hq
            rw [List.contains_iff_mem] at hka ⊢; exact List.mem_append_right _ hka
        exact .tag h1 h2 hs h3 h4 h5 h6
      exact key _ _ (need_first hok (by decide) hka)
    · -- an expression tag
      rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_left (by decide)]
      rw [r19] at hb'
      have : ∃ a b, us = [.ext .expression a b] := by
        cases hb'
        obtain ⟨_, _, _, _, h1, h2, h3⟩ := inv_seq_some hx'
        obtain ⟨_, _, _, _, h4, h5, h6⟩ := inv_seq_some h2
        obtain ⟨_, _, _, _, h7, h8, h9⟩ := inv_seq_some h5
        obtain ⟨_, _, _, _, h10, h11, h12⟩ := inv_seq_some h8
        obtain ⟨_, _, _, _, h13, h14, h15⟩ := inv_seq_some h11
        obtain ⟨a, b, h16⟩ := ext_some h10
        refine ⟨a, b, ?_⟩
        rw [h3, h6, h9, h12, h15, h16, (lit_some h1).2.2.2, (ws_some h4).1, (Pkg02Markup02.not_some h7).2,
          (ws_some h13).1, (lit_some h14).2.2.2]
        rfl
      obtain ⟨a, b, rfl⟩ := this
      rw [need_first hok _ (by rfl)]
      exact .expressionTag ⟨_, _, _, by rw [show grammar.rules[NT.ExpressionTag]? = some rule19 from r19]; exact hb', hx'⟩
  · obtain ⟨e, w, m, t, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := omitted_case hm h hp
    rw [he]
    exact .regular h1 h2 h3 (.content h4 h5 h6 (by rw [h7]; exact .startTag h8 h9 h10))

/-! ## Lists of nodes -/

theorem part_complete (hk : Ok root) {t : PNode} (hp : Part root t) : Ok t := by
  induction hp with
  | root => exact hk
  | child _ hc ih => exact child_ok ih hc

/-- An item of the parse tree of a list and its node. -/
theorem kids_case (H : Good C.S X root) (hk : Ok root) {w p a b ts} (h : Kids C.S X w p a b ts)
    (hp : ∀ c ∈ ts, Part root c) : ∀ c ∈ ts, ∃ i j, c.start = i ∧ c.stop = j ∧ NodeCase C X root i j (nodeD C c) := by
  induction h with
  | nil => intro c hc; cases hc
  | @omitted _ a k _ us _ _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have hq := hp _ (List.mem_cons_self ..)
      rw [nodeD_eq (part_complete hk hq)]
      exact ⟨a, k, rfl, rfl, node_case H hq (.inr rfl) _⟩
    · exact ih (fun c hc => hp c (List.mem_cons_of_mem _ hc)) c hc
  | @node _ a k _ us _ _ _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have hq := hp _ (List.mem_cons_self ..)
      rw [nodeD_eq (part_complete hk hq)]
      exact ⟨a, k, rfl, rfl, node_case H hq (.inl rfl) _⟩
    · exact ih (fun c hc => hp c (List.mem_cons_of_mem _ hc)) c hc

theorem listed_case (H : Good C.S X root) (hk : Ok root) {w a b l} (h : Listed C X root w a b l) {n : Node} (hn : n ∈ l) :
    ∃ i j, NodeCase C X root i j n := by
  obtain ⟨ts, h1, h2, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
  obtain ⟨i, j, -, -, h⟩ := kids_case H hk h1 h2 c hc
  exact ⟨i, j, h⟩

/-- A text or an expression tag directly in a raw text element or a `textarea`
    (sec-raw-text-elements), or a node that is constructed from a match of its production. -/
def Sourced (C : Ctx) (X : Ext) (root : PNode) (n : Node) : Prop :=
  (∃ i j, NodeCase C X root i j n) ∨ (fragmentsOf n = [] ∧ (∀ e, n ≠ .element e) ∧ ∀ d, n ≠ .comment d)

theorem inside_case (H : Good C.S X root) (hk : Ok root) {p n : Node} {l : List Node} (hp : Sourced C X root p)
    (hl : l ∈ fragmentsOf p) (hn : n ∈ l) : Sourced C X root n := by
  rcases hp with ⟨i, j, hp⟩ | ⟨hp, -⟩
  · cases hp with
    | text => cases hl
    | comment => cases hl
    | expressionTag => cases hl
    | tag _ h => rw [h] at hl; cases hl
    | block _ _ _ _ _ _ h =>
      obtain ⟨a, b, h, -⟩ := h l hl
      exact .inl (listed_case H hk h hn)
    | other _ _ _ h =>
      cases List.mem_singleton.mp hl
      rcases h with h | ⟨a, t, w, g, h, -⟩
      · rw [h] at hn; cases hn
      · exact .inl (listed_case H hk h hn)
    | regular _ _ _ h =>
      cases List.mem_singleton.mp hl
      cases h with
      | self _ _ _ h => rw [h] at hn; cases hn
      | void _ _ _ h => rw [h] at hn; cases hn
      | raw _ _ _ _ _ _ h =>
        rw [h] at hn
        cases List.mem_singleton.mp hn
        exact .inr ⟨rfl, by simp, by simp⟩
      | area _ _ _ _ _ h =>
        obtain ⟨h, he⟩ := h
        obtain ⟨chs, -, h2, -⟩ := Pkg02Markup02.textareaContent_ok (C := C) h
        rw [he, h2] at hn
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hn
        cases c <;> exact .inr ⟨rfl, by simp [Pkg02Markup02.chunkNode], by simp [Pkg02Markup02.chunkNode]⟩
      | content _ _ h => exact .inl (listed_case H hk h hn)
  · rw [hp] at hl; cases hl

end SvelteSyntax.Pkg02Markup03
