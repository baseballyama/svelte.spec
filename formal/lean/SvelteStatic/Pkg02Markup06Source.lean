/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the abstract syntax of every source text
  satisfies `Closing` (sec-implicitly-closed-elements). The facts come from the theorems about the
  grammar of package 02-markup-03 (`closed_by_start_tag`, `no_closing_child`, `closed_by_end_tag`),
  here for the strings and the functions of the static semantics.
-/
import SvelteStatic.Pkg02Markup06
import SvelteSyntax.Pkg02Markup03Close
import SvelteSyntax.Pkg02Markup04Class

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx SvelteSyntax SvelteSyntax.Build SvelteSyntax.Generated
open SvelteSyntax.Pkg02Markup02 (Occurs fragmentsOf cps_eq litAt_get)
open SvelteSyntax.Pkg02Markup03 (TagAt Closed EndAt AfterTag StartAt Normal Tiles closingTable ClosedAround)
open SvelteSyntax.Pkg15Components01 (EndTagAt endName isNameEnd)

/-! ## Strings and code points -/

/-- The source text has no lone surrogate (sec-source-text-encoding): each of its code points is a
    character of a Lean string. -/
def Encoded (S : Array Nat) : Prop := ∀ c ∈ S, c.isValidChar

/-- The character of a code point, as `cpsToString` takes it. -/
def charOf (c : Nat) : Char := if h : c.isValidChar then Char.ofNatAux c h else '\uFFFD'

theorem charOf_nat {c : Nat} (h : c.isValidChar) : (charOf c).toNat = c := by
  have := cpsToString_ofValid (cps := [c]) (by simpa using h)
  simpa [stringToCps, cpsToString, charOf] using this

theorem string_inj {v w : List Nat} (hv : ∀ c ∈ v, c.isValidChar) (hw : ∀ c ∈ w, c.isValidChar)
    (h : cpsToString v = cpsToString w) : v = w := by
  rw [← cpsToString_ofValid hv, h, cpsToString_ofValid hw]

theorem white_space (c : Char) : isJsWhitespace c = isWs c.toNat := by
  have key : ∀ d : Char, (c == d) = (c.toNat == d.toNat) := by
    intro d
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, fun h => Char.toNat_inj.mp h⟩
  unfold isJsWhitespace isWs
  rw [key, key, key, key, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    show (' ' : Char).toNat = 32 from rfl, show ('\t' : Char).toNat = 9 from rfl,
    show ('\n' : Char).toNat = 10 from rfl, show ('\r' : Char).toNat = 13 from rfl]
  omega

/-- The table of sec-closed-by-start-tag for strings and that for code points are the same. -/
theorem closes_str (v q : List Nat) :
    closesByStartTag (cpsToString v) (cpsToString q) = true ↔ Pkg02Markup03.closesByStartTag v q = true := by
  constructor
  · intro h
    have h : cpsToString q ∈ closers (cpsToString v) := by simpa [closesByStartTag] using h
    unfold closers at h
    cases hl : closersTable.lookup (cpsToString v) with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.getD_some] at h
      have hall : closersTable.all (fun r => !r.1.toList.contains '\uFFFD' && r.2.all fun s =>
          !s.toList.contains '\uFFFD' && Pkg02Markup03.closesByStartTag (stringToCps r.1) (stringToCps s)) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall _ (lookup_mem _ _ _ hl)
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
      have h2 := List.all_eq_true.mp h1.2 _ h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
      rw [(cps_eq h1.1).mp rfl, (cps_eq h2.1).mp rfl]
      exact h2.2
  · intro h
    have h : q ∈ Pkg02Markup03.closers v := by simpa [Pkg02Markup03.closesByStartTag] using h
    unfold Pkg02Markup03.closers at h
    obtain ⟨r, hr, h2⟩ := List.mem_flatMap.mp h
    split at h2
    · rename_i hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hv)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      have hall : closingTable.all (fun r => r.1.all fun a => r.2.all fun b =>
          closesByStartTag (cpsToString (stringToCps a)) (cpsToString (stringToCps b))) = true := by
        decide +kernel
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall r hr) a ha) b hb
    · cases h2

/-! ## The name of an end tag -/

/-- **`endTagName` reads the name of the end tag** (sec-closed-by-end-tag, sec-elements-syntax). -/
theorem endTagName_eq {S : Array Nat} (hS : Encoded S) {t g : Nat} {w : List Nat} (x : EndTagAt S t w g) :
    endTagName (cpsToString S.toList) t = cpsToString w := by
  have hg := (Array.getElem?_eq_some_iff.mp x.gt).1
  have hsp := x.space
  -- what follows the name
  obtain ⟨c, hc, hce⟩ : ∃ c, S[t + 2 + w.length]? = some c ∧ (isWs c || c == 62) = true := by
    rcases Nat.lt_or_eq_of_le hsp.1 with h | h
    · obtain ⟨c, hc, hw⟩ := hsp.2.1 _ (Nat.le_refl _) h
      exact ⟨c, hc, by rw [(Pkg02Markup01.isWs_iff c).mpr hw]; rfl⟩
    · rw [h]; exact ⟨62, x.gt, by decide⟩
  have hget : ∀ k, S.toList[k]? = S[k]? := fun k => Array.getElem?_toList
  have hl : S.toList.drop t = 60 :: 47 :: (w ++ c :: S.toList.drop (t + 2 + w.length + 1)) := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_drop, hget]
    match k with
    | 0 => exact x.lt
    | 1 => exact x.slash
    | k + 2 =>
      simp only [List.getElem?_cons_succ]
      by_cases hk : k < w.length
      · rw [List.getElem?_append_left hk, ← litAt_get.mp x.name k hk]; congr 1; omega
      · rw [List.getElem?_append_right (by omega)]
        by_cases hk' : k = w.length
        · subst hk'; rw [show t + (w.length + 2) = t + 2 + w.length by omega, hc]; simp
        · obtain ⟨d, rfl⟩ : ∃ d, k = w.length + (d + 1) := ⟨k - w.length - 1, by omega⟩
          rw [show w.length + (d + 1) - w.length = d + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop, hget]
          congr 1; omega
  have hvalid : ∀ c ∈ S.toList, c.isValidChar := fun c h => hS c (by simpa using h)
  have hvd : ∀ d ∈ w ++ c :: S.toList.drop (t + 2 + w.length + 1), d.isValidChar := fun d hd =>
    hvalid d (List.mem_of_mem_drop (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
  have hend : ∀ d, d.isValidChar → (!(isJsWhitespace (charOf d) || charOf d == '>')) = !(isWs d || d == 62) := by
    intro d hd
    rw [white_space, charOf_nat hd]
    congr 2
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; rw [← charOf_nat hd, h]; rfl
    · rintro rfl; rfl
  have hstr : (cpsToString S.toList).toList.drop t =
      '<' :: '/' :: (w.map charOf ++ charOf c :: (S.toList.drop (t + 2 + w.length + 1)).map charOf) := by
    unfold cpsToString
    rw [String.toList_ofList, ← List.map_drop, hl]
    simp only [List.map_cons, List.map_append]
    rfl
  unfold endTagName
  simp only [hstr, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, BEq.rfl, ite_true]
  have hw : (w.map charOf ++ charOf c :: (S.toList.drop (t + 2 + w.length + 1)).map charOf).takeWhile
      (fun ch => !(isJsWhitespace ch || ch == '>')) = w.map charOf := by
    rw [List.takeWhile_append_of_pos, List.takeWhile_cons, hend c (hvd c (by simp)), hce]
    · simp
    · intro ch hch
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hch
      rw [hend d (hvd d (by simp [hd]))]
      have := x.chars d hd
      unfold isNameEnd at this
      cases h1 : isWs d <;> cases h2 : (d == 62) <;> simp_all
  rw [hw]
  rfl

/-! ## The elements of a component -/

variable {X : Ext} {C : Build.Ctx} {c : Component}

theorem fragments_eq (n : Node) : fragmentsOf n = childFragments n := by
  cases n with
  | awaitBlock b => obtain ⟨e, p, t, k, sp⟩ := b; cases t <;> cases k <;> rfl
  | _ => rfl

/-- The nodes of the fragments of `FragAt` are the nodes of the component. -/
theorem occurs_of_frag {anc : List Anc} {l : List Node} (h : FragAt c anc l) :
    ∀ n ∈ l, ∃ md, Occurs c md n := by
  induction h with
  | root => exact fun n hn => ⟨_, .template hn⟩
  | inside _ hn hf ih =>
    intro m hm
    obtain ⟨md, ho⟩ := ih _ hn
    exact ⟨_, .inside ho (by rw [fragments_eq]; exact hf) hm⟩

theorem listOf_of_frag {anc : List Anc} {l : List Node} (h : FragAt c anc l) : Pkg02Markup03.ListOf c l := by
  cases h with
  | root => exact .inl rfl
  | inside h hn hf =>
    obtain ⟨md, ho⟩ := occurs_of_frag h _ hn
    exact .inr ⟨md, _, ho, by rw [fragments_eq]; exact hf⟩

/-- The end tag that closes an element implicitly (html.autoclose.end-tag). -/
theorem around_endTag {t : Nat} {e : Element} (h : ClosedAround C c t e) : ∃ w g, EndTagAt C.S t w g := by
  induction h with
  | own _ _ _ _ h _ => exact ⟨_, _, h⟩
  | outer _ _ _ _ _ _ _ _ ih => exact ih

theorem source_eq (h : construct C X = some c) : c.source = cpsToString C.S.toList := by
  obtain ⟨ts, hts, hb⟩ := Option.bind_eq_some_iff.mp h
  have key : ∀ (t : PNode) (hk : Ok t), (Build.component C t hk).source = cpsToString C.S.toList := by
    intro t hk
    unfold Build.component
    split
    all_goals
      show cpsToString (C.S.extract 0 C.S.size).toList = _
      rw [Array.extract_size]
  unfold build at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (rw [← Option.some.inj hb]; exact key _ _)

/-- An implicitly closed element ends in front of an end tag with another name, and is then the last
    node of its fragment, or in front of a start tag that closes it. -/
theorem implicit_cases (h : construct C X = some c) (hS : Encoded C.S) {md} {e : Element}
    (ho : Occurs c md (.element e)) (hi : Implicit e) :
    (∃ w g, EndTagAt C.S e.span.stop w g ∧ endTagName c.source e.span.stop = cpsToString w ∧ e.name ≠ cpsToString w) ∨
      ∃ v q, Closed C e v q := by
  obtain ⟨w, m, h1, -, ⟨h2, h3, h4⟩ | ⟨q, h2⟩⟩ := Pkg02Markup03.implicit_end h ho hi.1 hi.2
  · obtain ⟨w', g, x⟩ := around_endTag (Pkg02Markup03.closed_by_end_tag h ho hi.1 hi.2 h2 h3).2
    refine .inl ⟨w', g, x, by rw [source_eq h, endTagName_eq hS x], ?_⟩
    rw [h1.name]
    intro he
    rw [x.endName] at h4
    have sub : ∀ {v i}, litAt C.S false v i = true → ∀ c ∈ v, c.isValidChar := by
      intro v i hv c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have := litAt_get.mp hv k hk
      rw [List.getElem?_eq_getElem hk] at this
      exact hS _ (Array.mem_of_getElem? this)
    exact h4 (string_inj (sub h1.tag.name) (sub x.name) he).symm
  · exact .inr ⟨w, q, h2⟩

theorem tagged_form (t : PNode) (h : Ok t) (f : ElementForm) : (tagged C t h f).form = f := by
  rw [tagged.eq_def]
  split
  · split
    · simp only
      repeat' split
      all_goals rfl
    · rfl
  · rfl

/-- The name of an element in the abstract syntax (sec-elements-syntax). -/
theorem options_name (t : PNode) (h : Ok t) (hf : (element C t h).form = .options) :
    (element C t h).name = "svelte:options" := by
  revert hf
  rw [element.eq_def]
  split
  · simp only
    split
    · intro _; rfl
    · split
      · split
        · split
          · intro hf; rw [tagged_form] at hf; cases hf
          · intro hf; cases hf
        · intro hf; cases hf
      · split
        · intro hf; rw [tagged_form] at hf; cases hf
        · split
          · intro hf; cases hf
          · intro hf; rw [tagged_form] at hf; cases hf
  · intro hf; cases hf

/-- What `Build.tagged` gives for the name and the span. -/
theorem tagged_name {n i j m : Nat} {w : List Nat} {vs ts us : Forest} {form : ElementForm} (x : TagAt C.S i w)
    (hv : vs = .node NT.ElementName (i + 1) (i + 1 + w.length) [] :: .node NT.StartTag (i + 1 + w.length) m ts :: us)
    (h : Ok (.node n i j vs)) :
    (tagged C (.node n i j vs) h form).name = cpsToString w ∧ TagAt C.S (tagged C (.node n i j vs) h form).span.start w := by
  subst hv
  obtain ⟨hk, heq⟩ := Pkg02Markup03.tagged_eq (C := C) (form := form) h
  rw [heq, ← Pkg02Markup03.name_str x]
  simp only
  repeat' split
  all_goals exact ⟨rfl, x⟩

/-- **The tag of an element** (sec-elements-syntax): it begins with a start tag that has its name, or
    it is a `<svelte:options>` element. -/
theorem element_name (h : construct C X = some c) {md} {e : Element} (ho : Occurs c md (.element e)) :
    (∃ w, TagAt C.S e.span.start w ∧ e.name = cpsToString w) ∨ e.name = "svelte:options" := by
  obtain ⟨root, cs, H⟩ := Pkg02Markup03.construct_source h
  by_cases hr : e.form = .regular
  · obtain ⟨w, m, h1, -⟩ := Pkg02Markup03.regular_element h ho hr
    exact .inl ⟨w, h1.tag, h1.name⟩
  by_cases hf : e.form = .options
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Pkg02Markup04.occurs_tree H ho
    exact .inr (options_name _ _ hf)
  left
  obtain ⟨k, i, j, us, hk, hp, hok, rfl⟩ := Pkg02Markup04.occurs_tree H ho
  simp only [Pkg02Markup04.elementNts, List.mem_cons, List.not_mem_nil, or_false] at hk
  cases (H.good _ hp).1 with
  | node hm hc =>
  obtain ⟨b, Γ, Γ', hb, hx⟩ := hm
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exfalso
    apply hf
    rw [element.eq_def]
    simp only
    rw [dite_eq_left trivial]
  · -- special elements
    rw [Pkg09ControlFlow01.r118] at hb; cases hb
    have hs := Pkg02Markup03.special_rules
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨n, vs, hn, rfl⟩ := Pkg02Markup03.refs_some hs.2 hx
    cases hc _ (List.mem_singleton.mpr rfl) with
    | node hq hc' =>
    obtain ⟨b, Γ, Γ', hb, hx⟩ := hq
    have hr := List.all_eq_true.mp Pkg02Markup04.svelte_rules n hn
    unfold Pkg02Markup04.svelteRule at hr
    rw [hb] at hr
    split at hr
    · rename_i w0 b0 m heq
      cases heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨-, rfl⟩ := hr
      obtain ⟨_, _, _, _, h1, h2, rfl⟩ := Pkg02Markup02.inv_seq_some hx
      obtain ⟨hj, rfl, rfl⟩ := Pkg02Markup03.and_some h1
      have hj := hj.symm
      subst hj
      obtain ⟨ws, rfl⟩ := Pkg02Markup02.ref_some (by decide +kernel) h2
      cases hc' _ (List.mem_singleton.mpr rfl) with
      | node hq _ =>
      obtain ⟨b, Γ, Γ', hb, hx⟩ := hq
      rw [show grammar.rules[NT.SpecialElementTag]? = some rule126 from Pkg09ControlFlow01.r126] at hb; cases hb
      obtain ⟨w, m, ts, us, x, rfl, -, -⟩ :=
        Pkg02Markup03.opening_match (tail := Pkg02Markup03.selfOr (.seq (.ref 15) (.ref 24))) hx
      obtain ⟨hi, he⟩ := Pkg02Markup03.special_eq (C := C) hn hok
      simp only [List.nil_append]
      rw [he]
      obtain ⟨h3, h4⟩ := tagged_name (form := .special (Build.specialKind n)) x rfl hi
      exact ⟨w, h4, h3⟩
    · cases hr
  · -- components
    rw [Pkg09ControlFlow01.r117] at hb; cases hb
    obtain ⟨_, _, _, _, h1, h2, rfl⟩ := Pkg02Markup02.inv_seq_some hx
    obtain ⟨_, _, _, _, h3, h4, rfl⟩ := Pkg02Markup02.inv_seq_some h2
    obtain ⟨hj, rfl, rfl⟩ := Pkg02Markup03.and_some h3
    have hj := hj.symm
    subst hj
    obtain ⟨w, m, ts, us, x, hcs, -, -⟩ := Pkg02Markup03.opening_match
      (tail := Pkg02Markup03.selfOr (.seq (.ref 15) (.ref 24))) (MatchT.seqOk h1 h4)
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_left trivial]
    obtain ⟨h5, h6⟩ := tagged_name (form := .component) x hcs hok
    exact ⟨w, h6, h5⟩
  · exfalso
    apply hr
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
    exact tagged_form _ _ _
  · exfalso
    apply hr
    rw [element.eq_def]
    simp only
    rw [dite_eq_right (by decide), dite_eq_right (by decide), ite_eq_right (by decide), dite_eq_left (by decide)]

/-- **What the grammar guarantees about implicitly closed elements** (sec-implicitly-closed-elements)
    holds for the abstract syntax of every source text that the grammar matches, for all answers of
    the external nonterminals. -/
theorem closing_of_construct (h : construct C X = some c) (hS : Encoded C.S) : Closing c.source c := by
  obtain ⟨root, cs, H⟩ := Pkg02Markup03.construct_source h
  have last : ∀ {p f l1 l2 e md}, Occurs c md p → f ∈ childFragments p → f = l1 ++ .element e :: l2 → Implicit e →
      (∃ w g, EndTagAt C.S e.span.stop w g) → l2 = [] ∧ ∃ q, p = .element q ∧ f = q.children ∧
        ((q.ending = .endTag ∧ ∃ v g, EndTagAt C.S e.span.stop v g ∧ q.name = cpsToString v) ∨
          (Implicit q ∧ q.span.stop = e.span.stop)) := by
    rintro p f l1 l2 e md hp hf rfl hi ⟨w0, g0, x⟩
    obtain ⟨w, a, b, h3, h4⟩ := Pkg02Markup03.list_case (Pkg02Markup03.occurs_sourced H hp)
      (by rw [fragments_eq]; exact hf) ⟨e, by simp⟩
    obtain ⟨rfl, rfl⟩ := Pkg02Markup03.last_of_closed H.good H.ok h3 (n := .element e) x.lt x.slash rfl
    simp only [Pkg02Markup03.nodeSpan] at h4
    refine ⟨rfl, ?_⟩
    rcases h4 with ⟨h4, -⟩ | ⟨q, rfl, hch, ⟨-, -, v, g, h5, h6, h7, h8⟩ | ⟨h5, h6, h7, -, h8⟩⟩
    · rw [x.lt] at h4; cases h4
    · exact ⟨q, rfl, hch, .inl ⟨h8, v, g, h5, h6⟩⟩
    · refine ⟨q, rfl, hch, ?_⟩
      generalize hj : q.span.stop = j at h8
      generalize hen : q.ending = en at h8
      cases h8 with
      | endTag h8 => exact .inl ⟨rfl, _, _, h8, h7⟩
      | startTag h8 => exact absurd x.slash h8.second
      | otherEndTag _ _ _ => exact .inr ⟨⟨h5, hen⟩, rfl⟩
  constructor
  · -- leaf
    rintro l e ⟨anc, hF⟩ hn ho
    obtain ⟨md, hocc⟩ := occurs_of_frag hF _ hn
    by_cases hr : e.form = .regular
    · obtain ⟨w, m, h1, h2⟩ := Pkg02Markup03.regular_element h hocc hr
      cases h2 with
      | self _ _ _ h3 h4 => exact ⟨fun hi => (by rw [hi.2] at h3; cases h3), by rw [h4]; simp⟩
      | void _ _ _ h3 h4 => exact ⟨fun hi => (by rw [hi.2] at h3; cases h3), by rw [h4]; simp⟩
      | raw _ _ _ _ _ _ h3 h4 => exact ⟨fun hi => (by rw [hi.2] at h3; cases h3), by rw [h4]; simp⟩
      | area _ _ _ h3 _ h4 =>
        refine ⟨fun hi => (by rw [hi.2] at h3; cases h3), ?_⟩
        rw [h4]
        intro n hn
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn
        cases k with
        | text a b sp => exact .inl ⟨_, rfl⟩
        | expression a sp => exact .inr ⟨_, rfl⟩
      | content hw _ _ h3 =>
        exfalso
        have h4 : readWhole e = false := by
          have h5 := Pkg02Markup03.isRaw_name w
          rw [hw.2.1] at h5
          have h6 : (e.name == "textarea") = false := by
            rw [beq_eq_false_iff_ne, h1.name]
            intro h6
            exact hw.2.2 ((cps_eq (by decide)).mp h6)
          rw [← h1.name] at h5
          simp only [Bool.or_eq_false_iff] at h5
          unfold readWhole
          simp only [List.contains_cons, List.contains_nil, h5.1, h5.2, h6]
          simp
        unfold opens at ho
        rcases h3.ending with h3 | h3 <;> rw [h4, h3, hr] at ho <;> exact absurd ho (by decide)
    · refine ⟨fun hi => hr hi.1, ?_⟩
      rcases Pkg02Markup03.occurs_sourced H hocc with ⟨i, j, hc⟩ | ⟨-, hc, -⟩
      · cases hc with
        | tag _ _ _ _ _ h _ => exact absurd rfl (h e)
        | block _ _ _ _ h _ _ => exact absurd rfl (h e)
        | regular h1 => exact absurd h1 hr
        | other _ _ _ h1 =>
          rcases h1 with h1 | ⟨_, _, _, _, _, _, _, _, h1⟩
          · rw [h1]; simp
          · exfalso
            have h2 : (e.form == .regular) = false := by
              cases h3 : e.form == .regular with
              | false => rfl
              | true => exact absurd (form_beq.mp h3) hr
            unfold opens readWhole at ho
            rw [h1, h2] at ho
            simp at ho
            exact absurd ho (by decide)
      · exact absurd rfl (hc e)
  · -- next
    rintro l1 e l2 ⟨anc, hF⟩ hi
    obtain ⟨md, hocc⟩ := occurs_of_frag hF (.element e) (by simp)
    rcases implicit_cases h hS hocc hi with ⟨w, g, x, -, -⟩ | ⟨v, q, x⟩
    · right
      generalize hl : l1 ++ Node.element e :: l2 = l at hF
      cases hF with
      | root => exact (Pkg02Markup03.root_noEnd H (n := .element e) (by rw [← hl]; simp) x.lt x.slash).elim
      | inside hF hn hf =>
        obtain ⟨md, hp⟩ := occurs_of_frag hF _ hn
        exact (last hp hf hl.symm hi ⟨w, g, x⟩).1
    · left
      obtain ⟨f, l3, rfl, hf, -⟩ := Pkg02Markup03.closed_by_start_tag h (listOf_of_frag hF) rfl x
      refine ⟨f, l3, rfl, ?_, ?_⟩
      · obtain ⟨w, m, h1, -⟩ := Pkg02Markup03.regular_element h hocc hi.1
        rw [hf, h1.name, h1.tag.unique x.tag]
        exact (closes_str v q).mpr x.closes
      · intro l e' hl hi'
        have hF' : FragAt c _ e.children := .inside hF (n := .element e) (by simp) List.mem_cons_self
        obtain ⟨md', hocc'⟩ := occurs_of_frag hF' (.element e') (by rw [hl]; simp)
        rcases implicit_cases h hS hocc' hi' with ⟨w, g, y, -, -⟩ | ⟨v', q', y⟩
        · obtain ⟨-, p, hp, -, ⟨h5, -⟩ | ⟨-, h5⟩⟩ := last (p := .element e) hocc List.mem_cons_self hl hi' ⟨w, g, y⟩
          · cases hp; rw [hi.2] at h5; cases h5
          · cases hp
            have := x.next.second
            rw [h5] at this
            exact this y.slash
        · obtain ⟨f', l4, h5, -, -⟩ := Pkg02Markup03.closed_by_start_tag h (listOf_of_frag hF') hl y
          cases h5
  · -- tail
    rintro l p f l1 e ⟨anc, hF⟩ hp hf hl hi
    obtain ⟨md, hocc⟩ := occurs_of_frag hF _ hp
    have hF' : FragAt c _ f := .inside hF hp hf
    obtain ⟨md', hocc'⟩ := occurs_of_frag hF' (.element e) (by rw [hl]; simp)
    rcases implicit_cases h hS hocc' hi with ⟨w, g, x, h1, h2⟩ | ⟨v, q, x⟩
    · refine ⟨by rw [h1]; exact h2, ?_⟩
      obtain ⟨-, q, rfl, -, ⟨h5, v, g', h6, h7⟩ | ⟨h5, h6⟩⟩ := last hocc hf hl hi ⟨w, g, x⟩
      · refine ⟨q, rfl, .inl ⟨h5, ?_⟩⟩
        rw [source_eq h, endTagName_eq hS h6, h7]
      · exact ⟨q, rfl, .inr ⟨h5, by rw [h6]⟩⟩
    · obtain ⟨f', l4, h5, -, -⟩ := Pkg02Markup03.closed_by_start_tag h (listOf_of_frag hF') hl x
      cases h5
  · -- root
    intro l1 e hl hi
    have hocc : Occurs c .fragment (.element e) := .template (by rw [hl]; simp)
    rcases implicit_cases h hS hocc hi with ⟨w, g, x, -, -⟩ | ⟨v, q, x⟩
    · exact Pkg02Markup03.root_noEnd H (n := .element e) (by rw [hl]; simp) x.lt x.slash
    · obtain ⟨f', l4, h5, -, -⟩ := Pkg02Markup03.closed_by_start_tag h (.inl rfl) hl x
      cases h5
  · -- inner
    rintro l p l1 f l2 ⟨anc, hF⟩ hp hr ho hl hc
    obtain ⟨md, hocc⟩ := occurs_of_frag hF _ hp
    have hF' : FragAt c _ p.children := .inside hF hp List.mem_cons_self
    obtain ⟨md', hocc'⟩ := occurs_of_frag hF' (.element f) (by rw [hl]; simp)
    have noOptions : ∀ s, closesByStartTag s "svelte:options" = false := by
      intro s
      unfold closesByStartTag closers
      cases hl : closersTable.lookup s with
      | none => rfl
      | some l =>
        have := List.all_eq_true.mp (show closersTable.all (fun r => !r.2.contains "svelte:options") = true by
          decide +kernel) _ (lookup_mem _ _ _ hl)
        simpa using this
    obtain ⟨w, m, h1, -⟩ := Pkg02Markup03.regular_element h hocc hr
    have h2 := h1.name
    have h1 := h1.tag
    obtain ⟨q, h3, h4⟩ | h4 := element_name h hocc'
    case inr => rw [h4, noOptions] at hc; cases hc
    rw [h2, h4] at hc
    obtain ⟨l3, e, v, h5, h6, -⟩ := Pkg02Markup03.no_closing_child h hocc hr h1 hl h3 ((closes_str w q).mp hc)
    exact ⟨l3, e, h5, h6.regular, h6.implicit⟩

end SvelteStatic.Pkg02Markup06
