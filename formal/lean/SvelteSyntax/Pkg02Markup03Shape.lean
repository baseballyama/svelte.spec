/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: what the productions of regular elements match
  (sec-elements-syntax, sec-void-elements, sec-self-closing-tags, sec-raw-text-elements,
  sec-implicitly-closed-elements), read from the parse tree: for a node of `RegularElement` and
  `RegularElementOmittedEnd`, its tags, where its content ends and why (`Body`), and which nodes the
  content consists of (`Kids`).
-/
import SvelteSyntax.Pkg02Markup03

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (inv_lit inv_cls inv_any inv_ref inv_capture inv_seq inv_choice
  inv_plus inv_and inv_not inv_seq_some litAt_get slice_get NameAt nameEnds name_match end_match
  alts alts_some lit_some lit1_some cls_some not_some ref_some)
open SvelteSyntax.Pkg15Components01 (isNameEnd NameStop EndTagAt endName nameFrom)
open SvelteSyntax.Pkg00Front01 (WsRun WsAt)
open SvelteSyntax.Pkg09ControlFlow01 (r15 r16 r24 r25 r26 r27 r28 r31 r32 r33 r44 r55 r64)

variable {S : Array Nat} {X : Ext}

/-! ## The table of sec-closed-by-start-tag -/

/-- The table of the elements that are closed by a start tag (sec-closed-by-start-tag): the names of
    the elements, and the names of the start tags that close them. -/
def closingTable : List (List String × List String) :=
  [(["li"], ["li"]),
   (["dt", "dd"], ["dt", "dd"]),
   (["p"], ["address", "article", "aside", "blockquote", "div", "dl", "fieldset", "footer", "form",
      "h1", "h2", "h3", "h4", "h5", "h6", "header", "hgroup", "hr", "main", "menu", "nav", "ol", "p",
      "pre", "section", "table", "ul"]),
   (["rt", "rp"], ["rt", "rp"]),
   (["optgroup"], ["optgroup"]),
   (["option"], ["option", "optgroup"]),
   (["thead", "tbody"], ["tbody", "tfoot"]),
   (["tfoot"], ["tbody"]),
   (["tr"], ["tr", "tbody"]),
   (["td", "th"], ["td", "th", "tr"])]

/-- The names of the start tags that close an element with the name `p`, as code points
    (sec-closed-by-start-tag); empty if `p` is not closable. -/
def closers (p : List Nat) : List (List Nat) :=
  closingTable.flatMap fun r => if (r.1.map stringToCps).contains p then r.2.map stringToCps else []

/-- **ClosesByStartTag(parentName, childName)** (sec-closesbystarttag): `parentName` is a closable
    element name and `childName` is listed for it in the table. Names are compared case-sensitively. -/
def closesByStartTag (parentName childName : List Nat) : Bool := (closers parentName).contains childName

/-- Whether an element name is closable (sec-closed-by-start-tag). -/
def closable (p : List Nat) : Bool := !(closers p).isEmpty

/-! ## The alternatives of the productions -/

/-- The literal `"<"` and the literals `L` followed by the end of the name. -/
def tagGuard (L : Expr) : Expr := .seq (.lit [60] false) (.seq L (.ref 23))

/-- `"<" $tag:ElementName StartTag tail`. -/
def opening (tail : Expr) : Expr :=
  .seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) tail))

/-- `"/>" / ">" body`. -/
def selfOr (body : Expr) : Expr := .choice (.lit [47, 62] false) (.seq (.lit [62] false) body)

/-- The names of closable elements that share an alternative (sec-elements-syntax), with the
    nonterminals of their content and of the start tags that close them. -/
def fams : List (Expr × Nat × Nat) :=
  [(.lit [108, 105] false, 45, 34),
   (.choice (.lit [100, 116] false) (.lit [100, 100] false), 46, 35),
   (.lit [112] false, 47, 36),
   (.choice (.lit [114, 116] false) (.lit [114, 112] false), 48, 37),
   (.lit [111, 112, 116, 103, 114, 111, 117, 112] false, 49, 38),
   (.lit [111, 112, 116, 105, 111, 110] false, 50, 39),
   (.choice (.lit [116, 104, 101, 97, 100] false) (.lit [116, 98, 111, 100, 121] false), 51, 40),
   (.lit [116, 102, 111, 111, 116] false, 52, 41),
   (.lit [116, 114] false, 53, 42),
   (.choice (.lit [116, 100] false) (.lit [116, 104] false), 54, 43)]

/-- The end of the content of an element: its end tag, or the lookahead for the end tag of another
    element (sec-elements-syntax). -/
def plainEnd : Expr := .choice (.ref 24) (.ref 31)

/-- The alternative of `RegularElement` for the closable elements `f`. -/
def famAlt (f : Expr × Nat × Nat) : Expr :=
  .seq (.and (tagGuard f.1)) (opening (selfOr (.seq (.ref f.2.1)
    (.choice (.ref 24) (.choice (.and (.ref f.2.2)) (.ref 31))))))

/-- The alternative of `RegularElementOmittedEnd` for the closable elements `f`. -/
def omitAlt (f : Expr × Nat × Nat) : Expr :=
  .seq (.and (tagGuard f.1)) (opening (.seq (.lit [62] false) (.seq (.ref f.2.1) (.and (.ref f.2.2)))))

/-- `"</" $=tag ">"`, the end of a nested raw text element (sec-raw-text-elements). -/
def rawEnd : Expr := .seq (.lit [60, 47] false) (.seq (.backref 0) (.lit [62] false))

def voidAlt : Expr :=
  .seq (.and (.seq (.lit [60] false) (.ref 26))) (opening (.seq (.opt (.lit [47] false)) (.lit [62] false)))
def rawAlt : Expr :=
  .seq (.and (.seq (.lit [60] false) (.ref 27)))
    (opening (selfOr (.seq (.star (.seq (.not rawEnd) .any)) rawEnd)))
def areaAlt : Expr :=
  .seq (.and (tagGuard (.lit Pkg02Markup02.textarea false))) (opening (selfOr (.seq (.ref 32) (.ref 33))))
def plainAlt : Expr :=
  .seq (.lit [60] false) (.seq (.not (.ref 28)) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
    (selfOr (.seq (.ref 15) plainEnd)))))

/-- The alternatives of `RegularElement` in the grammar (sec-elements-syntax). -/
theorem regular_alts : alts rule25 = voidAlt :: rawAlt :: areaAlt :: (fams.map famAlt ++ [plainAlt]) := by
  decide +kernel

/-- The alternatives of `RegularElementOmittedEnd` in the grammar (sec-elements-syntax). -/
theorem omitted_alts : alts rule44 = fams.map omitAlt := by decide +kernel

/-- The literals of the void element names in the grammar (sec-void-elements). -/
def voidLits : Expr := match rule26 with | .seq L _ => L | e => e
def rawLits : Expr := match rule27 with | .seq L _ => L | e => e
/-- The names of `RegularElementExcludedName` that have an alternative of their own. -/
def ownLits : Expr := match rule28 with
  | .choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.seq L _))))) => L
  | e => e

def voidWords : List (List Nat × Bool) := (words voidLits).getD []
def rawWords : List (List Nat × Bool) := (words rawLits).getD []
def ownWords : List (List Nat × Bool) := (words ownLits).getD []
def litsOf (k : Nat) : Expr := match grammar.rules[k]? with
  | some (.seq _ (.seq L _)) => L
  | _ => .any

theorem void_rule : rule26 = .seq voidLits (.ref 23) ∧ words voidLits = some voidWords ∧
    wordsOk voidWords = true := by decide +kernel
theorem raw_rule : rule27 = .seq rawLits (.ref 23) ∧ words rawLits = some rawWords ∧
    wordsOk rawWords = true := by decide +kernel
theorem excluded_rule : rule28 = .choice (.lit [33, 45, 45] false) (.choice (.lit [115, 118, 101, 108,
    116, 101, 58] false) (.choice (.ref 29) (.choice (.ref 26) (.choice (.ref 27)
      (.seq ownLits (.ref 23)))))) ∧ words ownLits = some ownWords ∧ wordsOk ownWords = true := by
  decide +kernel

/-- What the kernel checks of the alternatives of the closable elements: their content and the start
    tags that close them are, for each name, those of the table (sec-closed-by-start-tag). -/
def famOk (f : Expr × Nat × Nat) : Bool :=
  match words f.1, words (litsOf f.2.2) with
  | some ps, some cs => wordsOk ps && wordsOk cs &&
      decide (grammar.rules[f.2.2]? = some (tagGuard (litsOf f.2.2))) &&
      decide (grammar.rules[f.2.1]? = some (.star (.seq (.not (.ref f.2.2)) (.seq (.star (.ref 44)) (.ref 16))))) &&
      !grammar.hidden f.2.1 && contentAlts.contains (.nt f.2.1) &&
      ps.all fun p => !p.2 && (closers p.1).all (fun c => cs.contains (c, false)) &&
        cs.all (fun c => !c.2 && (closers p.1).contains c.1)
  | _, _ => false

theorem fams_ok : fams.all famOk = true := by decide +kernel

/-- Every closable name has its own alternative, and none is void, `script`, `style` or `textarea`. -/
theorem closable_own : (closingTable.flatMap (·.1.map stringToCps)).all (fun p => isWord p ownWords) = true ∧
    fams.all (fun f => ((words f.1).getD []).all fun p =>
      !isWord p.1 voidWords && !isWord p.1 rawWords && p.1 != Pkg02Markup02.textarea) = true ∧
    ownWords.all (fun p => p.1 == Pkg02Markup02.textarea || closable p.1) = true := by
  decide +kernel

theorem isWord_plain {w : List Nat} {ls : List (List Nat × Bool)} (h : ls.all (fun l => !l.2) = true) :
    isWord w ls = true ↔ (w, false) ∈ ls := by
  constructor
  · intro hw
    obtain ⟨⟨l, ci⟩, hl, he⟩ := List.any_eq_true.mp hw
    have := List.all_eq_true.mp h _ hl
    simp only [Bool.not_eq_true'] at this
    subst this
    simp only [Bool.false_eq_true, ite_false, beq_iff_eq] at he
    subst he; exact hl
  · intro hw; exact List.any_eq_true.mpr ⟨_, hw, by simp⟩

theorem closes_closable {p c : List Nat} (h : closesByStartTag p c = true) : closable p = true := by
  unfold closesByStartTag at h
  unfold closable
  cases hc : closers p with
  | nil => rw [hc] at h; cases h
  | cons => rfl

theorem closable_isOwn {p : List Nat} (h : closable p = true) : isWord p ownWords = true := by
  apply List.all_eq_true.mp closable_own.1
  unfold closable closers at h
  apply Classical.byContradiction
  intro hn
  have : (closingTable.flatMap fun r => if (r.1.map stringToCps).contains p then r.2.map stringToCps else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro r hr
    split
    · rename_i hc
      exact absurd (List.mem_flatMap.mpr ⟨r, hr, List.contains_iff_mem.mp hc⟩) hn
    · rfl
  rw [this] at h; cases h

/-! ## Lookaheads -/

/-- **A lookahead for start tags** (sec-elements-syntax): `"<" L ElementNameEnd` matches exactly where a
    start tag begins whose name is one of the literals. -/
theorem tag_guard {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true) {a : Nat} {Γ : Env} {r}
    (h : MatchT grammar S X (tagGuard L) a Γ r) :
    r.isSome = true ↔ ∃ w, TagAt S a w ∧ isWord w ls = true := by
  unfold tagGuard at h
  rcases inv_seq h with ⟨h1, rfl⟩ | ⟨j, Γ₁, ts, r', h1, h2, rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨w, x, -⟩
    have := inv_lit h1
    rw [Pkg02Markup02.lit1, ite_eq_left x.lt] at this; cases this
  · obtain ⟨hlt, rfl, -⟩ := lit1_some h1
    rw [Option.isSome_map]
    have hg := word_guard hL hok h2
    constructor
    · intro h
      obtain ⟨e, h3, h4, h5⟩ := hg.2 h
      obtain ⟨x, -⟩ := tagAt_of_run hlt h3 h4 h5
      exact ⟨_, x, (hg.1 _ x.name x.chars x.stop).mp h⟩
    · rintro ⟨w, x, hw⟩
      exact (hg.1 _ x.name x.chars x.stop).mpr hw

theorem tag_guard_at {L : Expr} {ls} (hL : words L = some ls) (hok : wordsOk ls = true) {a : Nat} {Γ : Env} {r}
    (h : MatchT grammar S X (tagGuard L) a Γ r) {w : List Nat} (x : TagAt S a w) :
    r.isSome = true ↔ isWord w ls = true := by
  rw [tag_guard hL hok h]
  constructor
  · rintro ⟨w', y, hw⟩; rw [x.unique y]; exact hw
  · exact fun hw => ⟨w, x, hw⟩

/-- **The closing lookaheads of the grammar are ClosesByStartTag** (sec-closesbystarttag): for an
    element with a name `p` of the alternative `f`, the lookahead `RegularElementClosedBy...` matches at
    `a` exactly where a start tag begins whose name closes `p`. -/
theorem closedBy_iff {f : Expr × Nat × Nat} (hf : f ∈ fams) {p : List Nat} (hp : isWord p ((words f.1).getD []) = true)
    {a : Nat} {Γ : Env} {r} (h : MatchT grammar S X (.ref f.2.2) a Γ r) :
    r.isSome = true ↔ ∃ c, TagAt S a c ∧ closesByStartTag p c = true := by
  have hk := List.all_eq_true.mp fams_ok f hf
  unfold famOk at hk
  split at hk
  · rename_i ps cs hps hcs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, h5⟩ := hk
    obtain ⟨b, r', hb, hm, rfl⟩ := inv_ref h
    rw [h3] at hb; cases hb
    rw [Option.isSome_map, tag_guard hcs h2 hm]
    rw [hps, Option.getD_some] at hp
    have hp : (p, false) ∈ ps := (isWord_plain (List.all_eq_true.mpr fun x hx => by
      have := List.all_eq_true.mp h5 x hx; simp only [Bool.and_eq_true] at this; exact this.1.1)).mp hp
    have := List.all_eq_true.mp h5 _ hp
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨-, g1⟩, g2⟩ := this
    have hpl : cs.all (fun l => !l.2) = true := List.all_eq_true.mpr fun x hx => by
      have := List.all_eq_true.mp g2 x hx; simp only [Bool.and_eq_true] at this; exact this.1
    have key : ∀ c, isWord c cs = true ↔ closesByStartTag p c = true := by
      intro c
      rw [isWord_plain hpl]
      unfold closesByStartTag
      constructor
      · intro hc
        have := List.all_eq_true.mp g2 _ hc
        simp only [Bool.and_eq_true] at this; exact this.2
      · intro hc
        exact List.contains_iff_mem.mp (List.all_eq_true.mp g1 c (List.contains_iff_mem.mp hc))
    simp only [key]
  · cases hk

/-! ## White space and end tags -/

theorem env_ref {n i Γ j Γ' ts} (h : MatchT grammar S X (.ref n) i Γ (some (j, Γ', ts))) : Γ' = Γ := by
  obtain ⟨b, r', -, -, hr⟩ := inv_ref h
  cases r' with
  | none => cases hr
  | some p => cases hr; rfl

theorem inv_backref {x i Γ r} (h : MatchT grammar S X (.backref x) i Γ r) :
    r = (backrefStep S Γ x i).map (·, Γ, []) := by cases h; rfl

/-- `$=tag` where `tag` is `w` (sec-match step 5). -/
theorem backref_tag {i : Nat} {w : List Nat} {Γ : Env} {r}
    (h : MatchT grammar S X (.backref 0) i ((0, w) :: Γ) r) :
    (litAt S false w i = true ∧ r = some (i + w.length, (0, w) :: Γ, [])) ∨ (litAt S false w i = false ∧ r = none) := by
  have := inv_backref h
  simp only [backrefStep, List.lookup, beq_self_eq_true] at this
  subst this
  unfold litStep
  cases litAt S false w i with
  | true => exact .inl ⟨rfl, rfl⟩
  | false => exact .inr ⟨rfl, rfl⟩

/-- **The end tag of an element with the name `w`** (sec-elements-syntax, markup.element.end-tag-case,
    markup.element.end-tag-whitespace): `</`, exactly the name `w`, optional white space, `>`. -/
theorem endTag_match {t j : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) {Γ Γ' : Env} {ts}
    (h : MatchT grammar S X (.ref 24) t ((0, w) :: Γ) (some (j, Γ', ts))) :
    ∃ g, EndTagAt S t w g ∧ j = g + 1 ∧ ∃ us, ts = [.node 24 t j us] := by
  obtain ⟨g, h1, h2⟩ := ((Pkg15Components01.ref24_iff hw).mp h.toMatch).2
  exact ⟨g, h1, h2, ref_some (by decide +kernel) h⟩

/-- **The end tag of another element** (sec-elements-syntax, `RegularElementMismatchedEnd`): the
    lookahead matches exactly at `</` where the name that follows is not `w`. -/
theorem mismatch_iff {t : Nat} {w : List Nat} (hw : ∀ c ∈ w, isNameEnd c = false) {Γ : Env} {r}
    (h : MatchT grammar S X (.ref 31) t ((0, w) :: Γ) r) :
    (r.isSome = true ↔ S[t]? = some 60 ∧ S[t + 1]? = some 47 ∧ endName S t ≠ w) ∧
      ∀ p, r = some p → p = (t, (0, w) :: Γ, [.node 31 t t []]) := by
  obtain ⟨b, r', hb, hm, rfl⟩ := inv_ref h
  rw [r31] at hb; cases hb
  obtain ⟨r₁, h1, rfl⟩ := inv_and hm
  have two : litAt S false [60, 47] t = true ↔ S[t]? = some 60 ∧ S[t + 1]? = some 47 := by
    rw [Pkg09ControlFlow01.litAt_cons, Pkg09ControlFlow01.litAt_cons]; simp [litAt]
  constructor
  · rw [Option.isSome_map, Option.isSome_map]
    rcases inv_seq h1 with ⟨h2, rfl⟩ | ⟨k, Γ₁, us, r₂, h2, h3, rfl⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨h4, h5, -⟩
      have := inv_lit h2
      unfold litStep at this
      rw [two.mpr ⟨h4, h5⟩] at this; cases this
    · obtain ⟨h4, rfl, rfl, -⟩ := lit_some h2
      obtain ⟨h4, h5⟩ := two.mp h4
      rw [Option.isSome_map]
      obtain ⟨r₃, h6, rfl⟩ := inv_not h3
      have key : r₃.isSome = true ↔ endName S t = w := by
        rw [endName_iff hw]
        rcases inv_seq h6 with ⟨h7, rfl⟩ | ⟨k', Γ₂, vs, r₄, h7, h8, rfl⟩
        · rcases backref_tag h7 with ⟨-, h⟩ | ⟨h, -⟩
          · cases h
          · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
            rintro ⟨h9, -⟩
            have h9 : litAt S false w (t + 2) = true := h9
            have h : litAt S false w (t + 2) = false := h
            rw [h9] at h; cases h
        · rcases backref_tag h7 with ⟨h10, h9⟩ | ⟨-, h9⟩
          · cases h9
            rw [Option.isSome_map, end_match h8, ← nameStop_iff]
            exact ⟨fun h' => ⟨h10, h'⟩, fun h' => h'.2⟩
          · cases h9
      cases hr : r₃.isSome with
      | true => simp [h4, h5, key.mp hr]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.isSome_some, true_iff]
        exact ⟨h4, h5, fun h => by rw [key.mpr h] at hr; cases hr⟩
  · intro p hp
    cases r₁ with
    | none => cases hp
    | some q =>
      simp only [Option.map_some, Option.some.injEq] at hp
      rw [← hp]
      simp [Grammar.node, show grammar.hidden 31 = false by decide +kernel]

/-! ## Repetitions up to an end -/

/-- `(!P .)*` stops at the first place where `P` matches (sec-match step 10). -/
theorem star_until {P : Expr} {a Γ r} (h : MatchT grammar S X (.star (.seq (.not P) .any)) a Γ r) :
    ∀ {b Γ' ts}, r = some (b, Γ', ts) → a ≤ b ∧ Γ' = Γ ∧ ts = [] ∧
      ∀ x, a ≤ x → x < b → MatchT grammar S X P x Γ none := by
  generalize he : Expr.star (.seq (.not P) .any) = e at h
  induction h with
  | starDone => intro b Γ' ts hr; cases hr; exact ⟨Nat.le_refl _, rfl, rfl, fun x h1 h2 => by omega⟩
  | @starStep _ i _ _ _ _ r' h _ _ ih =>
    cases he
    intro b Γ' ts hr
    cases r' with
    | none => cases hr
    | some p =>
      obtain ⟨p1, p2, p3⟩ := p
      cases hr
      obtain ⟨h1, rfl, rfl, h2⟩ := ih rfl rfl
      obtain ⟨k, Γ₁, t₁, t₂, h3, h4, rfl⟩ := inv_seq_some h
      obtain ⟨r₁, h5, h6⟩ := inv_not h3
      cases r₁ with
      | some _ => cases h6
      | none =>
        cases h6
        have h7 := inv_any h4
        unfold anyStep at h7
        split at h7
        · cases h7
          refine ⟨by omega, rfl, rfl, fun x h8 h9 => ?_⟩
          rcases Nat.lt_or_ge i x with hk | hk
          · exact h2 x hk h9
          · rw [show x = i by omega]; exact h5
        · cases h7
  | _ => cases he

/-- The end of a nested raw text element with the name `w` (sec-raw-text-elements): `</`, the name and
    `>`, without white space. -/
def rawClose (w : List Nat) : List Nat := 60 :: 47 :: (w ++ [62])

theorem litAt_append : ∀ {a b : List Nat} {i : Nat}, litAt S false (a ++ b) i = true ↔
    litAt S false a i = true ∧ litAt S false b (i + a.length) = true := by
  intro a
  induction a with
  | nil => intro b i; simp [litAt]
  | cons c a ih =>
    intro b i
    rw [List.cons_append, Pkg09ControlFlow01.litAt_cons, Pkg09ControlFlow01.litAt_cons, ih, List.length_cons,
      show i + 1 + a.length = i + (a.length + 1) by omega, and_assoc]

theorem rawEnd_iff {t : Nat} {w : List Nat} {Γ : Env} {r} (h : MatchT grammar S X rawEnd t ((0, w) :: Γ) r) :
    (r.isSome = true ↔ litAt S false (rawClose w) t = true) ∧
      ∀ p, r = some p → p.1 = t + w.length + 3 ∧ p.2.2 = [] := by
  have split : litAt S false (rawClose w) t = true ↔
      litAt S false [60, 47] t = true ∧ litAt S false w (t + 2) = true ∧ S[t + 2 + w.length]? = some 62 := by
    rw [show rawClose w = [60, 47] ++ (w ++ [62]) from rfl, litAt_append, litAt_append,
      show litAt S false [62] (t + [60, 47].length + w.length) = true ↔ S[t + 2 + w.length]? = some 62 from by
        rw [Pkg09ControlFlow01.litAt_cons]; simp [litAt]]
    exact Iff.rfl
  rw [split]
  unfold rawEnd at h
  rcases inv_seq h with ⟨h1, rfl⟩ | ⟨k, Γ₁, us, r₂, h1, h2, rfl⟩
  · refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨h2, -⟩
    have := inv_lit h1
    unfold litStep at this; rw [h2] at this; cases this
  · obtain ⟨h3, rfl, rfl, rfl⟩ := lit_some h1
    rcases inv_seq h2 with ⟨h4, rfl⟩ | ⟨k, Γ₁, us, r₃, h4, h5, rfl⟩
    · refine ⟨?_, by simp⟩
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨-, h6, -⟩
      rcases backref_tag h4 with ⟨-, h⟩ | ⟨h, -⟩
      · cases h
      · have h : litAt S false w (t + 2) = false := h
        rw [h6] at h; cases h
    · rcases backref_tag h4 with ⟨h7, h6⟩ | ⟨-, h6⟩
      · cases h6
        have := inv_lit h5
        rw [Pkg02Markup02.lit1] at this
        have h8 : litAt S false w (t + 2) = true := h7
        rw [show t + [60, 47].length = t + 2 from rfl] at this
        by_cases hg : S[t + 2 + w.length]? = some 62
        · rw [ite_eq_left hg] at this
          subst this
          refine ⟨by simp [h3, h8, hg], ?_⟩
          rintro p hp
          simp only [Option.map_some, Option.some.injEq] at hp
          subst hp
          exact ⟨by simp only; omega, rfl⟩
        · rw [ite_eq_right hg] at this
          subst this
          exact ⟨by simp [hg], by simp⟩
      · cases h6

end SvelteSyntax.Pkg02Markup03
