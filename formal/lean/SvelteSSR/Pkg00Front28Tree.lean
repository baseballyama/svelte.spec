/-
  Annex D.7 (SvelteSSR), work package 00-front-28: what the tree construction does with well-nested tokens
  (conformance.profile.hydration).

  `okStart anc ns m` says, for the open elements `anc`, that a start tag for the element `m` of the namespace `ns` opens this
  element where it stands: it closes nothing, creates nothing else, and is not moved or ignored. `start_ok`: then it does so in every
  state with these open elements. `finish_ok`: the end tag closes exactly this element. `feed_text`: a character becomes text of the
  current node (`okText`).

  A state of the parser between two nodes is described by `At`: the open elements, a list of active formatting elements that are all
  open, and no waiting characters.
-/
import SvelteSSR.Pkg00Front23Base

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The conditions -/

/-- The current node. -/
def curOf (anc : List Key) : Key := anc.head?.getD (.html, [])

/-- The mode has the rules of "in body" for all but the elements of tables. -/
def Mode.bodily : Mode → Bool
  | .body | .cell | .caption => true
  | _ => false

/-- No element with the name is open in the scope. -/
def noOpen (n : String) (stop : Key → Bool) (anc : List Key) : Bool := !scan (isH n) stop anc.dropLast

/-- A start tag for an HTML element of a class in the body, for the open elements. -/
def okBody (c : Cls) (n : Str) (anc : List Key) : Bool :=
  let noP := noOpen "p" endsB anc
  match c with
  | .block | .pre | .table | .hr => noP
  | .xmp => noP
  | .heading => noP && !oneOf headings (curOf anc)
  | .form => noP && !anc.any (isH "form")
  | .li => noP && noOpen "li" endsLi anc
  | .dd => noP && !scan (oneOf ["dd", "dt"]) endsLi anc.dropLast
  | .button => noOpen "button" ends anc
  | .a => !anc.any (isH "a")
  | .nobr => noOpen "nobr" ends anc
  | .option => !isH "option" (curOf anc)
  | .rb | .rt => noOpen "ruby" ends anc || !oneOf ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"] (curOf anc)
  | .fmt | .obj | .void | .voidN | .raw | .title | .textarea | .select | .iframe => true
  | .svg | .math | .plain | .tmpl | .none => false
  | .other => !isIn n ["template", "noscript", "plaintext", "frameset", "image"]

/-- **A start tag opens the element where it stands**: for the open elements `anc`, the innermost first and the context last. -/
def okStart (anc : List Key) (ns : Ns) (m : Str) : Bool :=
  let k := curOf anc
  !isTextOnly k && decide (k ≠ (.mathml, "annotation-xml".toList)) &&
  if asHtml k [] (some (lowerS m)) then
    match ns with
    | .svg => decide (m = "svg".toList) && (modeOf anc).bodily
    | .mathml => decide (m = "math".toList) && (modeOf anc).bodily
    | .html => decide (lowerS m = m) &&
      match modeOf anc with
      | .body | .cell | .caption => okBody (clsOf m) m anc
      | .table => oneOf ["table"] k && isIn m ["caption", "colgroup", "tbody", "tfoot", "thead"]
      | .tbody => oneOf ["tbody", "tfoot", "thead"] k && isIn m ["tr"]
      | .row => oneOf ["tr"] k && isIn m ["td", "th"]
      | .colgroup => oneOf ["colgroup"] k && isIn m ["col"]
      | .select | .selectT => (isIn m ["option"] && !isH "option" k) || (isIn m ["optgroup", "hr"] && !isH "option" k && !isH "optgroup" k)
      | .tmpl => false
  else decide (ns = k.1) && decide (adjTag ns (lowerS m) = m) && !breakoutNames.contains (lowerS m)

/-- A character is text of the current node. -/
def okText (anc : List Key) : Bool :=
  let k := curOf anc
  !tabular k && !isTextOnly k && decide (k ≠ (.mathml, "annotation-xml".toList)) &&
    (!asHtml k [] none || match modeOf anc with | .body | .cell | .caption | .select | .selectT => true | _ => false)

/-- The HTML elements without an end tag, for the parser. -/
def isEmptyEl (ns : Ns) (m : Str) : Bool :=
  decide (ns = .html) && (match clsOf m with | .void | .voidN | .hr => true | _ => decide (m = "col".toList))

/-! ## Lists of active formatting elements -/

/-- The first list is the second one without some of its elements; the markers stay. -/
inductive Del : List Ent → List Ent → Prop
  | nil : Del [] []
  | keep (e : Ent) {a b : List Ent} : Del a b → Del (e :: a) (e :: b)
  | drop (i : Nat) (n : Str) (as : List (Str × Str)) {a b : List Ent} : Del a b → Del a (.fmt i n as :: b)

theorem Del.refl : ∀ l : List Ent, Del l l
  | [] => .nil
  | e :: l => .keep e (Del.refl l)

theorem Del.trans {a b c : List Ent} (h : Del a b) (k : Del b c) : Del a c := by
  induction k generalizing a with
  | nil => exact h
  | keep e _ ih => cases h with
    | keep _ h => exact .keep e (ih h)
    | drop i n as h => exact .drop i n as (ih h)
  | drop i n as _ ih => exact .drop i n as (ih h)

theorem Del.mem {a b : List Ent} (h : Del a b) {e : Ent} (he : e ∈ a) : e ∈ b := by
  induction h with
  | nil => exact he
  | keep _ _ ih => rcases List.mem_cons.mp he with rfl | he
                   · exact List.mem_cons_self
                   · exact List.mem_cons_of_mem _ (ih he)
  | drop _ _ _ _ ih => exact List.mem_cons_of_mem _ (ih he)

theorem Del.filter (i : Nat) : ∀ l : List Ent, Del (l.filter (!·.isId i)) l
  | [] => .nil
  | .mark :: l => by simpa [List.filter_cons, Ent.isId] using Del.keep .mark (Del.filter i l)
  | .fmt j n as :: l => by
    rw [List.filter_cons]
    split
    · exact .keep _ (Del.filter i l)
    · exact .drop j n as (Del.filter i l)

theorem Del.erase (i : Nat) (n : Str) (as : List (Str × Str)) : ∀ l : List Ent, Del (l.erase (.fmt i n as)) l
  | [] => .nil
  | e :: l => by
    rw [List.erase_cons]
    split
    · rename_i h
      have : e = .fmt i n as := by simpa using h
      subst this
      exact .drop i n as (Del.refl l)
    · exact .keep e (Del.erase i n as l)

/-! ## States between two nodes -/

/-- The parser is between two nodes, with the open elements `anc`. -/
structure At (anc : List Key) (b : TB) : Prop where
  keys : b.keys = anc
  ne : anc ≠ []
  pend : b.pend = []
  form : b.form.isSome = anc.any (isH "form")
  tmp : anc.any (isH "template") = false
  lt : ∀ f ∈ b.stk, f.id < b.next
  held : ∀ i n as, Ent.fmt i n as ∈ b.afl → ∃ f ∈ b.stk, f.id = i ∧ f.key = (.html, n)

/-- Adds nodes to the current node. -/
def addAll (ns : List (DNode Unit)) : List Fr → List Fr
  | [] => []
  | f :: fs => { f with kids := ns.reverse ++ f.kids } :: fs

theorem addAll_nil (s : List Fr) : addAll [] s = s := by cases s <;> rfl

theorem addAll_app (a b : List (DNode Unit)) (s : List Fr) : addAll b (addAll a s) = addAll (a ++ b) s := by
  cases s <;> simp [addAll]

theorem addTo_all (n : DNode Unit) (s : List Fr) : addTo n s = addAll [n] s := by cases s <;> rfl

/-- The state after nodes that were read as they were written. -/
structure Adds (F : List (DNode Unit)) (b b' : TB) : Prop where
  stk : b'.stk = addAll F b.stk
  afl : Del b'.afl b.afl
  next : b.next ≤ b'.next
  form : b'.form = b.form
  pend : b'.pend = b.pend

theorem Adds.refl (b : TB) : Adds [] b b := ⟨(addAll_nil _).symm, .refl _, Nat.le_refl _, rfl, rfl⟩

theorem Adds.trans {F G : List (DNode Unit)} {b b1 b2 : TB} (h : Adds F b b1) (k : Adds G b1 b2) : Adds (F ++ G) b b2 :=
  ⟨by rw [k.stk, h.stk, addAll_app], k.afl.trans h.afl, Nat.le_trans h.next k.next, k.form.trans h.form, k.pend.trans h.pend⟩

theorem mem_addAll {F : List (DNode Unit)} {s : List Fr} {f : Fr} (h : f ∈ addAll F s) : ∃ g ∈ s, g.id = f.id ∧ g.key = f.key := by
  cases s with
  | nil => cases h
  | cons g s => rcases List.mem_cons.mp h with rfl | h
                · exact ⟨g, List.mem_cons_self, rfl, rfl⟩
                · exact ⟨f, List.mem_cons_of_mem _ h, rfl, rfl⟩

theorem addAll_mem {F : List (DNode Unit)} {s : List Fr} {g : Fr} (h : g ∈ s) : ∃ f ∈ addAll F s, f.id = g.id ∧ f.key = g.key := by
  cases s with
  | nil => cases h
  | cons f s => rcases List.mem_cons.mp h with rfl | h
                · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
                · exact ⟨g, List.mem_cons_of_mem _ h, rfl, rfl⟩

theorem keys_addAll (F : List (DNode Unit)) (s : List Fr) : (addAll F s).map Fr.key = s.map Fr.key := by cases s <;> rfl

theorem At.adds {anc : List Key} {F : List (DNode Unit)} {b b' : TB} (h : At anc b) (k : Adds F b b') : At anc b' where
  keys := by rw [TB.keys, k.stk, keys_addAll]; exact h.keys
  ne := h.ne
  pend := k.pend.trans h.pend
  form := by rw [k.form]; exact h.form
  tmp := h.tmp
  lt := fun f hf => by
    rw [k.stk] at hf
    obtain ⟨g, hg, e, _⟩ := mem_addAll hf
    have := h.lt g hg; have := k.next; omega
  held := fun i n as he => by
    obtain ⟨g, hg, e, e'⟩ := h.held i n as (k.afl.mem he)
    obtain ⟨f, hf, a, b⟩ := addAll_mem (F := F) hg
    exact ⟨f, by rw [k.stk]; exact hf, a.trans e, b.trans e'⟩

theorem At.cur {anc : List Key} {b : TB} (h : At anc b) : b.cur = curOf anc := by rw [TB.cur, h.keys]; rfl

theorem At.opens {anc : List Key} {b : TB} (h : At anc b) : b.opens = anc.dropLast := by rw [TB.opens, h.keys]

theorem oneOf_tmpl (k : Key) : oneOf ["template"] k = isH "template" k := by
  simp only [oneOf, isH, isIn, names, List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
  congr 1; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]

/-- The insertion mode by the current node and the others. -/
theorem modeT_cons (t : Mode) (k : Key) {ks : List Key} (h : ks ≠ []) : modeT t (k :: ks) =
    if oneOf ["select"] k then (match modeT t ks with | .table | .caption | .tbody | .row | .cell => .selectT | _ => .select)
    else if oneOf ["td", "th"] k then .cell else if oneOf ["tr"] k then .row else if oneOf ["tbody", "thead", "tfoot"] k then .tbody
    else if oneOf ["caption"] k then .caption else if oneOf ["colgroup"] k then .colgroup else if oneOf ["table"] k then .table
    else if oneOf ["template"] k then t else modeT t ks := by
  cases ks with
  | nil => exact absurd rfl h
  | cons k' ks => rfl

/-- Without a `template` element the insertion mode does not depend on that of one. -/
theorem mode_free (t : Mode) : ∀ ks : List Key, ks.any (isH "template") = false → modeT t ks = modeOf ks
  | [], _ => rfl
  | [k], h => by
    have h : isH "template" k = false := by simpa using h
    simp only [modeOf, modeT, oneOf_tmpl, h, Bool.false_eq_true, ite_false]
  | k :: k' :: ks, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have ih := mode_free t (k' :: ks) (by simp only [List.any_cons, Bool.or_eq_false_iff]; exact h.2)
    unfold modeOf at ih ⊢
    rw [modeT_cons t k (by simp), modeT_cons .body k (by simp), ih]
    simp only [oneOf_tmpl, h.1, Bool.false_eq_true, ite_false]

theorem modeOf_cons (k : Key) {ks : List Key} (h : ks ≠ []) : modeOf (k :: ks) =
    if oneOf ["select"] k then (match modeOf ks with | .table | .caption | .tbody | .row | .cell => .selectT | _ => .select)
    else if oneOf ["td", "th"] k then .cell else if oneOf ["tr"] k then .row else if oneOf ["tbody", "thead", "tfoot"] k then .tbody
    else if oneOf ["caption"] k then .caption else if oneOf ["colgroup"] k then .colgroup else if oneOf ["table"] k then .table
    else if oneOf ["template"] k then .body else modeOf ks := modeT_cons .body k h

theorem At.mode {anc : List Key} {b : TB} (h : At anc b) : b.mode = modeOf anc := by rw [TB.mode, h.keys]; exact mode_free _ _ h.tmp

theorem any_dropLast {p : Key → Bool} {ks : List Key} (h : ks.any p = false) : ks.dropLast.any p = false := by
  rw [List.any_eq_false] at h ⊢
  exact fun x hx => h x (List.dropLast_subset _ hx)

theorem At.inTmpl {anc : List Key} {b : TB} (h : At anc b) : b.inTmpl = false := by rw [TB.inTmpl, h.opens]; exact any_dropLast h.tmp

/-- All formatting elements are open: there is nothing to reconstruct. -/
theorem At.recon {anc : List Key} {b : TB} (h : At anc b) (fo : Bool) : b.recon fo = b := by
  have h0 : b.afl.takeWhile (!b.held ·) = [] := by
    cases he : b.afl with
    | nil => rfl
    | cons e l =>
      have : b.held e = true := by
        cases e with
        | mark => rfl
        | fmt i n as =>
          obtain ⟨f, hf, e, _⟩ := h.held i n as (by rw [he]; exact List.mem_cons_self)
          simp only [TB.held, List.any_eq_true, decide_eq_true_eq]
          exact ⟨f, hf, e⟩
      simp [this]
  simp only [TB.recon, h0, TB.again, List.length_nil, List.drop_zero, List.nil_append]

theorem At.curAttrs {anc : List Key} {b : TB} (h : At anc b) (hk : curOf anc ≠ (.mathml, "annotation-xml".toList)) (n : Option Str) :
    asHtml b.cur b.curAttrs n = asHtml (curOf anc) [] n := by
  rw [h.cur]
  generalize curOf anc = k at hk
  obtain ⟨ns, m⟩ := k
  cases ns with
  | mathml =>
    have : m ≠ "annotation-xml".toList := fun e => hk (by rw [e])
    simp only [asHtml, this, decide_false, Bool.false_and]
  | _ => rfl

theorem At.shutP {anc : List Key} {b : TB} (h : At anc b) (hp : noOpen "p" endsB anc = true) : b.shutP = b := by
  simp only [noOpen, Bool.not_eq_true'] at hp
  simp only [TB.shutP, h.opens, hp, Bool.false_eq_true, ite_false]

/-! ## Characters -/

/-- A state with a character more. -/
def TB.text (c : Char) (b : TB) : TB := { b with stk := addCh c b.stk }

theorem feed_text {anc : List Key} {b : TB} (h : At anc b) (ht : okText anc = true) {c : Char} (hc : c ≠ '\x00') : feedT b (.char c) = b.text c := by
  simp only [okText, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
  simp only [feedT, char, h.cur, h1, Bool.false_and, Bool.false_eq_true, ite_false, putChar, h2]
  rw [← h.cur, h.curAttrs h3]
  cases ha : asHtml (curOf anc) [] none with
  | false => simp [hc, TB.text]
  | true =>
    simp only [ha, Bool.not_true, Bool.false_or] at h4
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, hc, h.mode]
    generalize hm : modeOf anc = md at h4
    split
    · rfl
    · rfl
    · cases h4
    · simp only [textIn, h.recon, h.cur, h1, Bool.and_false, Bool.false_eq_true, ite_false, TB.text]

/-- A character in an element with text only. -/
theorem feed_only {b : TB} (hk : isTextOnly b.cur = true) (c : Char) : feedT b (.char c) = b.text c := by
  have ht : tabular b.cur = false := by
    generalize b.cur = k at hk
    obtain ⟨ns, n⟩ := k
    cases h : tabular (ns, n) with
    | false => rfl
    | true =>
      simp only [tabular, oneOf, Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : n ∈ names ["table", "tbody", "tfoot", "thead", "tr"] := by simpa [isIn] using h.2
      have : ∀ n ∈ names ["table", "tbody", "tfoot", "thead", "tr"], isTextOnly (.html, n) = false := by decide
      rw [h.1, this n h2] at hk; cases hk
  simp only [feedT, char, ht, Bool.false_and, Bool.false_eq_true, ite_false, putChar, hk, ite_true, TB.text]

/-- The characters of a text make one text node. -/
theorem text_all : ∀ (d : Str) (b : TB) (f : Fr) (fs : List Fr) (t : Str) (ks : List (DNode Unit)), b.stk = f :: fs → f.kids = .text t :: ks →
    d.foldl (fun b c => b.text c) b = { b with stk := { f with kids := .text (t ++ d) :: ks } :: fs }
  | [], b, f, fs, t, ks, h, hk => by
    obtain ⟨stk, _⟩ := b; obtain ⟨_⟩ := f; dsimp only at h hk; subst h hk; simp
  | c :: d, b, f, fs, t, ks, h, hk => by
    rw [List.foldl_cons, text_all d (b.text c) { f with kids := .text (t ++ [c]) :: ks } fs (t ++ [c]) ks (by simp [TB.text, h, addCh, hk]) rfl]
    simp [TB.text]

/-- The last child of the current node is a text. -/
def TB.onText (b : TB) : Bool := match b.stk with
  | f :: _ => headIsText f.kids
  | [] => false

theorem text_node {d : Str} (hd : d ≠ []) {b : TB} (hs : b.stk ≠ []) (ht : b.onText = false) :
    d.foldl (fun b c => b.text c) b = { b with stk := addAll [.text d] b.stk } := by
  match d, hs' : b.stk with
  | [], _ => exact absurd rfl hd
  | _, [] => exact absurd hs' hs
  | c :: d, f :: fs =>
    have hk : headIsText f.kids = false := by simpa [TB.onText, hs'] using ht
    have h1 : (b.text c).stk = { f with kids := .text [c] :: f.kids } :: fs := by
      simp only [TB.text, hs', addCh]
      split
      · rename_i t ks e; rw [e] at hk; cases hk
      · rfl
    rw [List.foldl_cons, text_all d _ _ fs [c] f.kids h1 rfl]
    simp [TB.text, addAll]

/-! ## Names -/

theorem isIn_mem {n : Str} {ns : List String} : isIn n ns = true ↔ n ∈ names ns := by simp [isIn]

/-- The names of a class. -/
def clsNames (c : Cls) : List Str := names ((clsTable.filter (·.2 = c)).flatMap (·.1))

theorem cls_mem {n : Str} (h : clsOf n ≠ .other) : n ∈ clsNames (clsOf n) := by
  unfold clsOf at h ⊢
  cases hf : clsTable.find? fun e => isIn n e.1 with
  | none => rw [hf] at h; exact absurd rfl h
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hn := List.find?_some hf
    simp only [Option.map_some, Option.getD_some, clsNames, names, List.map_flatMap, List.mem_flatMap, List.mem_filter]
    exact ⟨e, ⟨hm, decide_eq_true rfl⟩, isIn_mem.mp hn⟩

/-- All names with a class. -/
def allNames : List Str := names (clsTable.flatMap (·.1))

set_option maxRecDepth 4000 in
theorem other_not {n : Str} (h : clsOf n = .other) : n ∉ allNames := by
  intro hm
  have : ∀ n ∈ allNames, clsOf n ≠ .other := by decide
  exact this n hm h

/-- A name of a class is in no list of names of other classes. -/
theorem isIn_no {n : Str} {ns : List String} (h : ∀ m ∈ names ns, clsOf m ≠ clsOf n) : isIn n ns = false := by
  cases hi : isIn n ns with
  | false => rfl
  | true => exact absurd rfl (h n (isIn_mem.mp hi))

end SvelteSSR.Pkg00Front28
