/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the elements that `App.reads` accepts at a place, and those that the compiler rejects with
  `node_invalid_placement` (html.placement.parent, html.placement.ancestor, conformance.profile.hydration).

  `okStart` is the condition of the parser: the start tag opens the element where it stands. `accepts` is the condition of the
  compiler, with the tables of the specification (library SvelteStatic). For HTML elements:

  * `accepted_starts`: in the content of ordinary elements, what the compiler accepts opens there, but for the names of `gaps`;
  * `accepted_rows`: the same for the children of `table`, `thead`, `tbody`, `tfoot`, `tr` and `colgroup`, but for `style`, `script` and
    `template`;
  * `rejected_child`: what the compiler rejects as a child does not open there, but for the parents `rt`, `rp`, `optgroup`, `head`,
    `html` and `frameset`.

  For each of the exceptions `Pkg00Front28Examples` has a string that shows that it is one. A rejection because of an ancestor behind
  another element can be needless (`p > button > p`), since the table of the compiler has no scopes.
-/
import SvelteSSR.Pkg00Front28Tree
import SvelteStatic.CodesBase

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteStatic

set_option autoImplicit false

/-- The compiler accepts an element `m` in the elements `as`, the innermost first (html.placement.parent, html.placement.ancestor). -/
def accepts (m : String) (as : List String) : Bool :=
  (match as with | [] => true | p :: _ => isValidChild m p) && (List.range as.length).all fun i => i = 0 || isValidDescendant m (as.take (i + 1))

/-- The open elements of the parser for the HTML elements `as` in the target. -/
def keysOf (as : List String) : List Key := as.map (fun a => (Ns.html, a.toList)) ++ [(.html, "main".toList)]

/-- The names that the compiler accepts at places where the parser does something else: elements that close a `p` but are not in the
    table, those whose rule of the parser looks further than the table, and those that the parser ignores or moves. -/
def gaps : List String :=
  ["center", "details", "dialog", "dir", "figcaption", "figure", "search", "summary", "listing", "xmp", "li", "dd", "dt", "nobr", "option",
   "optgroup", "rb", "rtc", "rt", "rp", "svg", "math", "template", "noscript", "plaintext", "image"]

theorem look {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [show k = a from eq_of_beq he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look h)

theorem scan_no {t s : Key → Bool} : ∀ {l : List Key}, (∀ k ∈ l, t k = false) → scan t s l = false
  | [], _ => rfl
  | k :: l, h => by
    unfold scan
    rw [h k List.mem_cons_self]
    simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · exact scan_no fun j hj => h j (List.mem_cons_of_mem _ hj)

/-- An ancestor whose entry forbids the element, and that nothing resets, makes the compiler reject it. -/
theorem no_ancestor {m : String} {as : List String} (h : accepts m as = true) (hm : m.contains '-' = false) {a : String} {r : ContentRule}
    (hr : contentRule a = some r) (hs : r.reset = []) (hd : r.descendant.contains m = true) (ha : a.contains '-' = false) (ht : a ≠ "template") : a ∉ as := by
  intro hmem
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 i hi with h0 | h0
  · subst h0
    cases as with
    | nil => cases hmem
    | cons p as =>
      have : p = a := he
      subst this
      have h1 := h.1
      simp only [isValidChild, hm, ha, hr, hd, Bool.or_self, Bool.false_eq_true, ite_false, beq_iff_eq, ht, Bool.or_true, ite_true] at h1
  · have hl : (as.take (i + 1)).getLast? = some a := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hi, show i.succ - 1 = i from rfl, List.getElem?_take, ite_eq_left (Nat.lt_succ_self i),
        List.getElem?_eq_getElem hi, he]
    simp only [isValidDescendant, hm, hl, hr, hs, hd, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at h0

theorem keys_not {as : List String} {a : String} (h : a ∉ as) : ∀ k ∈ (keysOf as).dropLast, isH a k = false := by
  intro k hk
  simp only [keysOf, List.dropLast_concat, List.mem_map] at hk
  obtain ⟨b, hb, rfl⟩ := hk
  have : b ≠ a := by rintro rfl; exact h hb
  simp [isH, String.toList_inj, this]

theorem keys_none {as : List String} {a : String} (h : a ∉ as) (hc : a ≠ "main") : (keysOf as).any (isH a) = false := by
  rw [List.any_eq_false]
  intro k hk
  simp only [keysOf, List.mem_append, List.mem_map, List.mem_singleton] at hk
  rcases hk with ⟨b, hb, rfl⟩ | rfl
  · have : b ≠ a := by rintro rfl; exact h hb
    simp [isH, String.toList_inj, this]
  · have : "main".toList ≠ a.toList := fun e => hc (String.toList_inj.mp e).symm
    unfold isH; rw [decide_eq_false this, Bool.and_false]; exact Bool.false_ne_true

/-- The names of a class of start tags. -/
theorem name_in {m : String} {c : Cls} (h : clsOf m.toList = c) (hc : c ≠ .other) : m ∈ (clsTable.filter (·.2 = c)).flatMap (·.1) := by
  have := cls_mem (n := m.toList) (by rw [h]; exact hc)
  rw [h] at this
  simp only [clsNames, names, List.mem_map] at this
  obtain ⟨x, hx, he⟩ := this
  rw [← String.toList_inj.mp he]; exact hx

/-- **What the compiler accepts, the parser opens** (html.placement.parent, html.placement.ancestor, conformance.profile.hydration): for every
    element with a lower case name that is not one of `gaps`, in every chain of HTML elements that ends in the target, if the
    current node is an element with content and the place is not directly in the structure of a table or in a `select`. -/
theorem accepted_starts {m : String} {as : List String} (h : accepts m as = true) (hm : m.contains '-' = false) (hl : lowerS m.toList = m.toList) (hg : m ∉ gaps) (ht : tableOnlyNames.contains m = false)
    (hk : isTextOnly (curOf (keysOf as)) = false) (hb : (modeOf (keysOf as)).bodily = true) : okStart (keysOf as) .html m.toList = true := by
  have hns : (curOf (keysOf as)).1 = .html := by cases as <;> rfl
  have hann : curOf (keysOf as) ≠ (.mathml, "annotation-xml".toList) := by intro e; rw [e] at hns; cases hns
  have has : ∀ n, asHtml (curOf (keysOf as)) [] n = true := fun n => by unfold asHtml; rw [hns]
  have body : okBody (clsOf m.toList) m.toList (keysOf as) = true := by
    have noP : m ∈ closers "p" → noOpen "p" endsB (keysOf as) = true := fun hp => by
      unfold noOpen
      rw [scan_no (keys_not (no_ancestor h hm (a := "p") (r := { descendant := closers "p" }) rfl rfl (List.contains_iff_mem.mpr hp) (by simp) (by decide)))]
      rfl
    have hin := fun c (e : clsOf m.toList = c) (hc : c ≠ .other) => name_in e hc
    cases hc : clsOf m.toList with
    | block =>
      have h1 := hin _ hc (by decide)
      refine noP ?_
      have : ∀ x ∈ (clsTable.filter (·.2 = Cls.block)).flatMap (·.1), x ∉ gaps → x ∈ closers "p" := by decide
      exact this m h1 hg
    | pre =>
      have h1 := hin _ hc (by decide)
      refine noP ?_
      have : ∀ x ∈ (clsTable.filter (·.2 = Cls.pre)).flatMap (·.1), x ∉ gaps → x ∈ closers "p" := by decide
      exact this m h1 hg
    | table =>
      have h1 := hin _ hc (by decide)
      refine noP ?_
      have : ∀ x ∈ (clsTable.filter (·.2 = Cls.table)).flatMap (·.1), x ∉ gaps → x ∈ closers "p" := by decide
      exact this m h1 hg
    | hr =>
      have h1 := hin _ hc (by decide)
      refine noP ?_
      have : ∀ x ∈ (clsTable.filter (·.2 = Cls.hr)).flatMap (·.1), x ∉ gaps → x ∈ closers "p" := by decide
      exact this m h1 hg
    | heading =>
      have h1 := hin _ hc (by decide)
      have h2 : ∀ x ∈ (clsTable.filter (·.2 = Cls.heading)).flatMap (·.1), x ∈ closers "p" ∧ x ∈ headings := by decide
      simp only [okBody, noP (h2 m h1).1, Bool.true_and, Bool.not_eq_true']
      cases ho : oneOf headings (curOf (keysOf as)) with
      | false => rfl
      | true =>
        exfalso
        cases as with
        | nil => revert ho; decide
        | cons p as =>
          simp only [oneOf, Bool.and_eq_true] at ho
          have h3 := isIn_mem.mp ho.2
          simp only [names, List.mem_map] at h3
          obtain ⟨x, hx, he⟩ := h3
          have he : x = p := String.toList_inj.mp he
          subst he
          have h4 : ∀ x ∈ headings, contentRule x = some { descendant := headings } ∧ x.contains '-' = false ∧ x ≠ "template" := by
            intro x hx
            simp only [headings, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp, by decide⟩
          obtain ⟨a1, a2, a3⟩ := h4 x hx
          exact no_ancestor h hm a1 rfl (List.contains_iff_mem.mpr (h2 m h1).2) a2 a3 List.mem_cons_self
    | form =>
      have h1 := hin _ hc (by decide)
      have h2 : ∀ x ∈ (clsTable.filter (·.2 = Cls.form)).flatMap (·.1), x = "form" := by decide
      have := h2 m h1
      subst this
      simp only [okBody, noP (by decide), Bool.true_and, Bool.not_eq_true']
      exact keys_none (no_ancestor h hm (a := "form") (r := { descendant := ["form"] }) rfl rfl (by decide) (by simp) (by decide)) (by decide)
    | button =>
      have h1 := hin _ hc (by decide)
      have h2 : ∀ x ∈ (clsTable.filter (·.2 = Cls.button)).flatMap (·.1), x = "button" := by decide
      have := h2 m h1
      subst this
      simp only [okBody, noOpen]
      rw [scan_no (keys_not (no_ancestor h hm (a := "button") (r := { descendant := ["button"] }) rfl rfl (by decide) (by simp) (by decide)))]
      rfl
    | a =>
      have h1 := hin _ hc (by decide)
      have h2 : ∀ x ∈ (clsTable.filter (·.2 = Cls.a)).flatMap (·.1), x = "a" := by decide
      have := h2 m h1
      subst this
      simp only [okBody, Bool.not_eq_true']
      exact keys_none (no_ancestor h hm (a := "a") (r := { descendant := ["a"] }) rfl rfl (by decide) (by simp) (by decide)) (by decide)
    | none =>
      exfalso
      have h1 := hin _ hc (by decide)
      have h2 : ∀ x ∈ (clsTable.filter (·.2 = Cls.none)).flatMap (·.1), tableOnlyNames.contains x = true := by decide
      rw [h2 m h1] at ht
      cases ht
    | fmt | obj | void | voidN | raw | title | textarea | select | iframe => rfl
    | other =>
      simp only [okBody, Bool.not_eq_true']
      cases hi : isIn m.toList ["template", "noscript", "plaintext", "frameset", "image"] with
      | false => rfl
      | true =>
        exfalso
        have h3 := isIn_mem.mp hi
        simp only [names, List.mem_map] at h3
        obtain ⟨x, hx, he⟩ := h3
        have he : x = m := String.toList_inj.mp he
        subst he
        have : ∀ x ∈ ["template", "noscript", "plaintext", "frameset", "image"], x ∈ gaps ∨ clsOf x.toList = .none := by decide
        rcases this x hx with h4 | h4
        · exact hg h4
        · rw [hc] at h4; cases h4
    | li | dd | nobr | option | rb | rt | svg | math | xmp | plain | tmpl =>
      exfalso
      have h1 := hin _ hc (by decide)
      have : ∀ c ∈ [Cls.li, .dd, .nobr, .option, .rb, .rt, .svg, .math, .xmp, .plain, .tmpl], ∀ x ∈ (clsTable.filter (·.2 = c)).flatMap (·.1), x ∈ gaps := by decide
      exact hg (this _ (by decide) m h1)
  unfold okStart
  simp only [hk, hann, ne_eq, not_false_eq_true, decide_true, Bool.not_false, Bool.true_and, has, hl, ite_true]
  cases hmo : modeOf (keysOf as) with
  | body | cell | caption => exact body
  | _ => rw [hmo] at hb; cases hb

/-- The children that the compiler accepts in the structure of a table, but for `style`, `script` and `template`. -/
def rowTable : List (String × List String) :=
  [("table", ["caption", "colgroup", "tbody", "tfoot", "thead"]), ("thead", ["tr"]), ("tbody", ["tr"]), ("tfoot", ["tr"]), ("tr", ["td", "th"]), ("colgroup", ["col"])]

/-- **The structure of a table** (html.placement.parent, conformance.profile.hydration): a child that the compiler accepts in `table`, `thead`,
    `tbody`, `tfoot`, `tr` or `colgroup` opens there, whatever is around it, but for `style`, `script` and `template`. -/
theorem accepted_rows {m p : String} {as : List String} (h : accepts m (p :: as) = true) (hm : m.contains '-' = false) (hp : p ∈ rowTable.map (·.1))
    (hg : m ∉ ["style", "script", "template"]) : okStart (keysOf (p :: as)) .html m.toList = true := by
  simp only [accepts, Bool.and_eq_true] at h
  have h1 := h.1
  have key : ∀ q ∈ rowTable, isValidChild m q.1 = true → m ∈ q.2 := by
    intro q hq hv
    simp only [rowTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [isValidChild, hm, contentRule, contentTable, List.lookup] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg ⊢
        simp only [hg, or_false] at hv
        first
          | exact hv
          | exact hv.2
          | exact hv.2.symm
          | (rcases hv with h | h | h | h | h <;> simp [h])
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hc := key q hq h1
  obtain ⟨x, hx, hne⟩ : ∃ x xs, keysOf as = x :: xs := by cases as <;> exact ⟨_, _, rfl⟩
  have hk : keysOf (q.1 :: as) = (.html, q.1.toList) :: x :: hx := by rw [← hne]; rfl
  rw [hk]
  simp only [rowTable, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rows_valid : ∀ q ∈ rowTable, ∀ m ∈ q.2, isValidChild m q.1 = true := by
  intro q hq m hm
  simp only [rowTable, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [isValidChild, contentRule, contentTable, List.lookup]

/-- The mode has no rules for the element `m` in the element `p`. -/
theorem no_row {m p : String} (h : isValidChild m p = false) {ps ms : List String} (hq : ∀ x ∈ ps, (x, ms) ∈ rowTable) :
    (oneOf ps (.html, p.toList) && isIn m.toList ms) = false := by
  cases h1 : oneOf ps (.html, p.toList) with
  | false => rfl
  | true =>
    cases h2 : isIn m.toList ms with
    | false => rfl
    | true =>
      exfalso
      simp only [oneOf, Bool.and_eq_true] at h1
      have h3 := isIn_mem.mp h1.2
      have h4 := isIn_mem.mp h2
      simp only [names, List.mem_map] at h3 h4
      obtain ⟨x, hx, he⟩ := h3
      obtain ⟨y, hy, he'⟩ := h4
      have he : x = p := String.toList_inj.mp he
      have he' : y = m := String.toList_inj.mp he'
      subst he he'
      rw [rows_valid _ (hq x hx) y hy] at h; cases h

/-- **What the compiler rejects as a child, the parser does not open** (html.placement.parent, conformance.profile.hydration): for every pair of
    names that `node_invalid_placement` is reported for because of the parent, but for the parents that the statement excludes,
    whatever is around them, outside `select` elements. So no component with such a pair satisfies `App.reads`. -/
theorem rejected_child {m p : String} {as : List String} (h : isValidChild m p = false) (hp : p ∉ ["rt", "rp", "optgroup", "head", "html", "frameset"])
    (hs : modeOf (keysOf (p :: as)) ≠ .select ∧ modeOf (keysOf (p :: as)) ≠ .selectT) : okStart (keysOf (p :: as)) .html m.toList = false := by
  obtain ⟨x, hx, hne⟩ : ∃ x xs, keysOf as = x :: xs := by cases as <;> exact ⟨_, _, rfl⟩
  have hk : keysOf (p :: as) = (.html, p.toList) :: x :: hx := by rw [← hne]; rfl
  rw [hk] at hs ⊢
  have body : (modeOf ((.html, p.toList) :: x :: hx)).bodily = true → okBody (clsOf m.toList) m.toList ((.html, p.toList) :: x :: hx) = false := by
    intro hb
    by_cases ht : m ∈ tableOnlyNames
    · have : ∀ y ∈ tableOnlyNames, clsOf y.toList = .none := by decide
      rw [this m ht]; rfl
    · have ht' : tableOnlyNames.contains m = false := by simpa using ht
      unfold isValidChild at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i r hr
            have hmem : (p, r) ∈ contentTable := by
              unfold contentRule at hr
              exact look hr
            simp only [contentTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first
                | (exfalso; revert hp; decide)
                | (cases hb; done)
                | (simp only [ht', Bool.not_false, closers, closersTable, List.lookup, List.contains_nil, Bool.false_or, Bool.or_false, ite_eq_left_iff, Bool.true_eq_false, imp_false, List.contains_iff_mem, beq_self_eq_true, Option.getD_some, String.reduceBEq] at h
                   try simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                   replace h := Classical.not_not.mp h
                   rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd (by decide) ht | exact Bool.and_false (noOpen "p" endsB _))
          · rw [ht'] at h; cases h
  unfold okStart
  cases hmo : modeOf ((.html, p.toList) :: x :: hx) with
  | body | cell | caption =>
    have := body (by rw [hmo]; rfl)
    simp only [this, Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]
  | table => simp only [no_row h (ps := ["table"]) (ms := ["caption", "colgroup", "tbody", "tfoot", "thead"]) (by decide), Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]
  | tbody => simp only [no_row h (ps := ["tbody", "tfoot", "thead"]) (ms := ["tr"]) (by decide), Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]
  | row => simp only [no_row h (ps := ["tr"]) (ms := ["td", "th"]) (by decide), Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]
  | colgroup => simp only [no_row h (ps := ["colgroup"]) (ms := ["col"]) (by decide), Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]
  | select => exact absurd hmo hs.1
  | selectT => exact absurd hmo hs.2
  | tmpl => simp only [Bool.and_false, asHtml, curOf, List.head?_cons, Option.getD_some, ite_true]

end SvelteSSR.Pkg00Front28
