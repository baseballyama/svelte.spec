/-
  Annex D.7 (SvelteSSR), work package 00-front-28: the end tag of an element that stands where it may closes exactly this element
  (conformance.profile.hydration).
-/
import SvelteSSR.Pkg00Front28Start

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The state in an element -/

/-- What opening an element does to the list of active formatting elements. -/
def openAfl (ns : Ns) (m : Str) (as : List (Str × Str)) (b : TB) : List Ent := (opened ns m as b).afl

theorem opened_stk (ns : Ns) (m : Str) (as : List (Str × Str)) (b : TB) :
    (opened ns m as b).stk = ⟨b.next, ns, m, as, [], false, [], []⟩ :: b.stk ∧ (opened ns m as b).next = b.next + 1 ∧
      (opened ns m as b).pend = b.pend := by
  unfold opened
  by_cases hn : ns = .html
  · subst hn
    simp only [ite_true]
    cases clsOf m <;> simp only [TB.active, TB.push, TB.marked, Bool.false_and, and_self] <;> split <;> simp
  · simp [hn, TB.push]

theorem ark (l old : List Ent) (h : Ent.mark ∉ old) :
    Del (if old.length < 3 then l else match old.getLast? with | some e => l.erase e | none => l) l := by
  split
  · exact .refl _
  · split
    · rename_i e he
      cases e with
      | mark => exact absurd (List.mem_of_getLast? he) h
      | fmt i n as' => exact .erase i n as' _
    · exact .refl _

/-- The list after opening an element: the same, or with a marker or the element more, without one of four equal elements. -/
theorem opened_afl (ns : Ns) (m : Str) (as : List (Str × Str)) (b : TB) :
    (openAfl ns m as b = b.afl) ∨ (openAfl ns m as b = .mark :: b.afl) ∨
      (ns = .html ∧ (clsOf m = .fmt ∨ clsOf m = .a ∨ clsOf m = .nobr) ∧ ∃ A, Del A b.afl ∧ openAfl ns m as b = .fmt b.next m as :: A) := by
  have hf : ∃ A, Del A b.afl ∧ ((b.push false .html m as).active).afl = .fmt b.next m as :: A := by
    simp only [TB.active, TB.push]
    refine ⟨_, ?_, rfl⟩
    refine ark _ _ fun hm => ?_
    simp [List.mem_filter] at hm
  unfold openAfl opened
  by_cases hn : ns = .html
  · subst hn
    simp only [ite_true, true_and]
    cases hc : clsOf m <;> simp only [reduceCtorEq, or_false, or_true, true_and, false_and] <;>
      first | exact .inr (.inr hf) | exact .inl rfl | (split <;> first | exact .inl rfl | exact .inr rfl) | exact .inr rfl
  · simp [hn, TB.push]

theorem form_name {m : Str} : clsOf m = .form ↔ m = "form".toList := by
  constructor
  · intro h
    have := cls_mem (n := m) (by rw [h]; decide)
    rw [h] at this
    have h2 : clsNames .form = ["form".toList] := by decide
    rw [h2] at this; simpa using this
  · rintro rfl; decide

theorem opened_form (ns : Ns) (m : Str) (as : List (Str × Str)) (b : TB) :
    (opened ns m as b).form = if isH "form" (ns, m) then some b.next else b.form := by
  unfold opened
  by_cases hn : ns = .html
  · subst hn
    simp only [ite_true, isH, decide_true, Bool.true_and]
    by_cases hm : m = "form".toList
    · have hc := form_name.mpr hm
      simp only [hm, decide_true, ite_true]
      rw [← hm, hc]
    · have hc : clsOf m ≠ .form := fun e => hm (form_name.mp e)
      simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      cases hk : clsOf m <;> simp only [TB.active, TB.push, TB.marked] <;> first | rfl | exact absurd hk hc | (split <;> rfl)
  · simp [hn, TB.push, isH]

theorem okStart_tmpl {anc : List Key} {ns : Ns} {m : Str} (hs : okStart anc ns m = true) : isH "template" (ns, m) = false := by
  cases hq : isH "template" (ns, m) with
  | false => rfl
  | true =>
    exfalso
    simp only [isH, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have hc : clsOf "template".toList = .tmpl := by decide
    simp only [okStart, Bool.and_eq_true] at hs
    have h3 := hs.2
    split at h3
    · simp only [Bool.and_eq_true] at h3
      have h4 := h3.2
      cases hm : modeOf anc <;> simp only [hm, hc, okBody, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h4
      · exact absurd h4.2 (by decide)
      · exact absurd h4.2 (by decide)
      · exact absurd h4.2 (by decide)
      · exact absurd h4.2 (by decide)
      all_goals
        rcases h4 with h4 | h4
        · exact absurd h4.1 (by decide)
        · exact absurd h4.1.1 (by decide)
    · rename_i ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact ha (by simp only [asHtml, ← h3.1.1])

theorem open_at {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) (as : List (Str × Str)) : At ((ns, m) :: anc) (opened ns m as b) := by
  obtain ⟨h1, h2, h3⟩ := opened_stk ns m as b
  refine ⟨?_, by simp, h3.trans h.pend, ?_, by rw [List.any_cons, okStart_tmpl hs, h.tmp]; rfl, ?_, ?_⟩
  · rw [TB.keys, h1, List.map_cons]; exact congrArg _ h.keys
  · rw [opened_form, List.any_cons]
    cases isH "form" (ns, m) with
    | true => rfl
    | false => exact h.form
  · intro f hf
    rw [h1] at hf; rw [h2]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Nat.lt_succ_self _
    · have := h.lt f hf; omega
  · intro i n as' he
    rw [h1]
    have old : Ent.fmt i n as' ∈ b.afl → ∃ f ∈ (⟨b.next, ns, m, as, [], false, [], []⟩ :: b.stk : List Fr), f.id = i ∧ f.key = (.html, n) := fun he => by
      obtain ⟨f, hf, e⟩ := h.held i n as' he
      exact ⟨f, List.mem_cons_of_mem _ hf, e⟩
    change _ ∈ openAfl ns m as b at he
    rcases opened_afl ns m as b with e | e | ⟨hn, -, A, hA, e⟩ <;> rw [e] at he
    · exact old he
    · rcases List.mem_cons.mp he with he | he
      · cases he
      · exact old he
    · rcases List.mem_cons.mp he with he | he
      · cases he; exact ⟨_, List.mem_cons_self, rfl, by simp [Fr.key, hn]⟩
      · exact old (hA.mem he)

/-! ## Closing the current node -/

theorem scan_head {p q : Key → Bool} {k : Key} {ks : List Key} (h : p k = true) : scan p q (k :: ks) = true := by simp [scan, h]

theorem popTo_head {b : TB} {q : Key → Bool} {k : Key} {ks : List Key} (h : b.opens = k :: ks) (hq : q k = true) :
    b.popTo q = b.pop := by
  simp [TB.popTo, h, List.findIdx?_cons, hq, popN, TB.pop]

theorem shut_head {b : TB} {n : Str} {ks : List Key} (h : b.opens = (.html, n) :: ks) : b.shut n = b.pop := by
  have : b.implied n = b := popUp_id h (by simp)
  rw [TB.shut, this, popTo_head h (by simp)]

theorem bodily_cons {k : Key} {anc : List Key} (hne : anc ≠ []) (hk : k.1 = .html → isIn k.2 ["select", "td", "th", "tr", "tbody", "thead",
    "tfoot", "caption", "colgroup", "table", "template"] = false) : modeOf (k :: anc) = modeOf anc := by
  have hh : ∀ ns, (∀ n ∈ names ns, n ∈ names ["select", "td", "th", "tr", "tbody", "thead", "tfoot", "caption", "colgroup", "table", "template"]) →
      oneOf ns k = false := fun ns hs => by
    cases ho : oneOf ns k with
    | false => rfl
    | true =>
      simp only [oneOf, Bool.and_eq_true, decide_eq_true_eq] at ho
      have := hk ho.1
      rw [isIn_mem.mpr (hs _ (isIn_mem.mp ho.2))] at this
      cases this
  match anc, hne with
  | a :: anc, _ =>
    rw [modeOf_cons _ (by simp)]
    · rw [hh _ (by decide), hh _ (by decide), hh _ (by decide), hh _ (by decide), hh _ (by decide), hh _ (by decide), hh _ (by decide),
        hh _ (by decide)]
      simp only [Bool.false_eq_true, ite_false]

/-- The end tag of an element in the body. -/
theorem body_end {b : TB} {n : Str} {ks : List Key} (ho : b.opens = (.html, n) :: ks) (hc : clsOf n ≠ .none) (he : isEmptyEl .html n = false)
    (hf : clsOf n ≠ .fmt ∧ clsOf n ≠ .a ∧ clsOf n ≠ .nobr ∧ clsOf n ≠ .obj ∧ clsOf n ≠ .form ∧ clsOf n ≠ .tmpl) : bodyEnd false n b = b.pop := by
  have hh : (fun k : Key => k.1 = .html && k.2 = n) (.html, n) = true := by simp
  have hs : ∀ q, scan (fun k : Key => k.1 = .html && k.2 = n) q b.opens = true := fun q => by rw [ho]; exact scan_head hh
  have ha : b.anyEnd n = b.pop := by rw [TB.anyEnd, hs]; exact shut_head ho
  unfold bodyEnd
  have ht : clsOf n ≠ .tmpl := hf.2.2.2.2.2
  cases hk : clsOf n <;> simp only [hk, ne_eq, not_true_eq_false, false_and, and_false, isEmptyEl, decide_true, Bool.true_and, Bool.true_eq_false] at hc hf he <;>
    first | exact ha | skip
  case heading =>
    have h1 : ∀ m ∈ clsNames .heading, oneOf headings (.html, m) = true ∧
        oneOf ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"] (.html, m) = false := by decide
    have := cls_mem (n := n) (by rw [hk]; decide)
    rw [hk] at this
    obtain ⟨h1, h2⟩ := h1 n this
    have hi : b.implied [] = b := popUp_id ho (by simp [h2])
    simp only [hi, ho, scan_head h1, ite_true]
    exact popTo_head ho h1
  case li =>
    have h1 : n = "li".toList := by
      have := cls_mem (n := n) (by rw [hk]; decide)
      rw [hk] at this
      have h2 : clsNames .li = ["li".toList] := by decide
      rw [h2] at this; simpa using this
    subst h1
    simp only [ho, scan_head (p := isH "li") (k := (.html, "li".toList)) (by decide), ite_true]
    exact shut_head ho
  case dd => simp only [hs, ite_true]; exact shut_head ho
  all_goals
    dsimp only
    split
    · rename_i hp
      subst hp
      simp only [ho, scan_head (p := isH "p") (k := (.html, "p".toList)) (by decide), ite_true]
      exact shut_head ho
    · simp only [hs, ite_true]; exact shut_head ho

theorem isId_no {b : TB} {A : List Ent} (hA : ∀ e ∈ A, e ∈ b.afl) {anc : List Key} (h : At anc b) : A.any (·.isId b.next) = false := by
  rw [List.any_eq_false]
  intro e he
  cases e with
  | mark => simp [Ent.isId]
  | fmt i n as =>
    obtain ⟨f, hf, e, _⟩ := h.held i n as (hA _ he)
    have := h.lt f hf
    simp only [Ent.isId, decide_eq_true_eq]; omega

/-- The state in an element after its content. -/
structure Inside (ns : Ns) (m : Str) (as : List (Str × Str)) (kids : List (DNode Unit)) (b b1 : TB) : Prop where
  stk : b1.stk = ⟨b.next, ns, m, as, kids, false, [], []⟩ :: b.stk
  afl : Del b1.afl (openAfl ns m as b)
  next : b.next ≤ b1.next
  form : b1.form = (opened ns m as b).form
  pend : b1.pend = b.pend

theorem inside_of {ns : Ns} {m : Str} {as : List (Str × Str)} {F : List (DNode Unit)} {b b1 : TB} (h : Adds F (opened ns m as b) b1) :
    Inside ns m as F.reverse b b1 := by
  obtain ⟨h1, h2, h3⟩ := opened_stk ns m as b
  exact ⟨by rw [h.stk, h1]; simp [addAll], h.afl, by have := h.next; omega, h.form, h.pend.trans h3⟩

/-- What closing gives: the element is the next child of the node around it. -/
def Closed (ns : Ns) (m : Str) (as : List (Str × Str)) (kids : List (DNode Unit)) (b b2 : TB) : Prop :=
  Adds [.element ns m as [] kids.reverse] b b2

theorem pop_stk {ns : Ns} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : Inside ns m as kids b b1) (hs : b.stk ≠ []) :
    b1.pop.stk = addAll [.element ns m as [] kids.reverse] b.stk := by
  rw [TB.pop, h.stk]
  match hb : b.stk, hs with
  | p :: fs, _ => simp [Pkg00Front28.pop, addTo_all, Fr.node, wrapped, addAft, addAll]

theorem at_stk {anc : List Key} {b : TB} (h : At anc b) : b.stk ≠ [] := fun e => h.ne (by rw [← h.keys, TB.keys, e]; rfl)

theorem inside_opens {anc : List Key} {ns : Ns} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : At anc b)
    (hi : Inside ns m as kids b b1) : b1.keys = (ns, m) :: anc ∧ b1.opens = (ns, m) :: anc.dropLast ∧ b1.cur = (ns, m) := by
  have hk : b1.keys = (ns, m) :: anc := by rw [TB.keys, hi.stk, List.map_cons]; exact congrArg _ h.keys
  refine ⟨hk, ?_, by rw [TB.cur, hk]; rfl⟩
  rw [TB.opens, hk]
  match anc, h.ne with
  | a :: anc, _ => rfl

/-- An element that puts nothing into the list of active formatting elements is closed by `pop`. -/
theorem closed_plain {anc : List Key} {ns : Ns} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : At anc b)
    (hi : Inside ns m as kids b b1) (ha : openAfl ns m as b = b.afl) (hf : isH "form" (ns, m) = false) : Closed ns m as kids b b1.pop :=
  ⟨pop_stk hi (at_stk h), by rw [← ha]; exact hi.afl, hi.next, by have := hi.form; rw [opened_form, hf] at this; exact this, hi.pend⟩

theorem del_mark {a b : List Ent} (h : Del a (.mark :: b)) : ∃ c, a = .mark :: c ∧ Del c b := by
  cases h with
  | keep _ h => exact ⟨_, rfl, h⟩

/-- An element with a marker: the end tag also removes the marker. -/
theorem closed_mark {anc : List Key} {ns : Ns} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : At anc b)
    (hi : Inside ns m as kids b b1) (ha : openAfl ns m as b = .mark :: b.afl) (hf : isH "form" (ns, m) = false) :
    Closed ns m as kids b { b1.pop with afl := clearMark b1.pop.afl } := by
  have h2 := hi.afl
  rw [ha] at h2
  obtain ⟨c, hc, hd⟩ := del_mark h2
  refine ⟨pop_stk hi (at_stk h), ?_, hi.next, by have := hi.form; rw [opened_form, hf] at this; exact this, hi.pend⟩
  have : b1.pop.afl = b1.afl := rfl
  rw [this, hc]
  exact hd

/-- A formatting element: its entry goes with it. -/
theorem closed_fmt {anc : List Key} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : At anc b)
    (hi : Inside .html m as kids b b1) {A : List Ent} (hA : Del A b.afl) (ha : openAfl .html m as b = .fmt b.next m as :: A)
    (hf : isH "form" (.html, m) = false) : Closed .html m as kids b (b1.adopt m) := by
  have hform : b1.form = b.form := by have := hi.form; rw [opened_form, hf] at this; exact this
  have h2 := hi.afl
  rw [ha] at h2
  obtain ⟨p, fs, hp⟩ : ∃ p fs, b.stk = p :: fs := by
    cases hb : b.stk with
    | nil => exact absurd hb (at_stk h)
    | cons p fs => exact ⟨p, fs, rfl⟩
  have hs := hi.stk
  rw [hp] at hs
  have hp1 := pop_stk hi (at_stk h)
  unfold TB.adopt
  rw [hs]
  simp only [decide_true, Bool.true_and]
  generalize hq : b1.afl = q at h2
  cases h2 with
  | drop _ _ _ h2 =>
    rw [isId_no (b := b) (fun e he => (h2.trans hA).mem he) h]
    simp only [Bool.not_false, ite_true]
    exact ⟨hp1, by rw [show b1.pop.afl = q from hq]; exact h2.trans hA, hi.next, hform, hi.pend⟩
  | @keep _ a _ h2 =>
    have he := hq
    simp only [List.any_cons, Ent.isId, decide_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false]
    have hr : (recent (.fmt b.next m as :: a)).find? (·.named m) = some (.fmt b.next m as) := by
      simp [recent, Ent.named]
    have hx : (b1.stk.dropLast).findIdx? (fun f => decide (f.id = b.next)) = some 0 := by
      rw [hs]; simp [List.dropLast, List.findIdx?_cons]
    rw [show (8 : Nat) = 7 + 1 from rfl, adoption, he, hr]
    simp only [hx, List.take_zero, List.map_nil, List.any_nil, Bool.false_eq_true, ite_false, List.reverse_nil, List.findIdx?_nil, Nat.zero_add]
    refine ⟨?_, ?_, hi.next, hform, hi.pend⟩
    · exact hp1
    · have : (Ent.fmt b.next m as :: a).filter (!·.isId b.next) = a.filter (!·.isId b.next) := by simp [Ent.isId]
      rw [this]
      exact (Del.filter _ _).trans (h2.trans hA)

/-- A name that is allowed at a place, and the mode there. -/
theorem okStart_html {anc : List Key} {m : Str} (hs : okStart anc .html m = true) : lowerS m = m ∧
    (((modeOf anc).bodily = true ∧ okBody (clsOf m) m anc = true) ∨
     (modeOf anc = .table ∧ isIn m ["caption", "colgroup", "tbody", "tfoot", "thead"] = true) ∨ (modeOf anc = .tbody ∧ m = "tr".toList) ∨
     (modeOf anc = .row ∧ isIn m ["td", "th"] = true) ∨ (modeOf anc = .colgroup ∧ m = "col".toList) ∨
     ((modeOf anc = .select ∨ modeOf anc = .selectT) ∧ isIn m ["option", "optgroup", "hr"] = true)) := by
  simp only [okStart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  split at h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    refine ⟨h3.1, ?_⟩
    have h3 := h3.2
    have one : ∀ {s : String}, isIn m [s] = true → m = s.toList := fun h => by simpa [isIn, names] using h
    cases hm : modeOf anc <;> simp only [hm, Bool.and_eq_true] at h3 <;> simp only [Mode.bodily, reduceCtorEq, false_and, true_and, or_false, false_or, Bool.false_eq_true]
    · exact h3
    · exact h3.2
    · exact h3
    · exact one h3.2
    · exact one h3.2
    · exact h3.2
    · exact h3
    rotate_left 2
    · cases h3
    all_goals
      have h4 : m ∈ names ["option", "optgroup", "hr"] := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3
        rcases h3 with ⟨g, -⟩ | ⟨⟨g, -⟩, -⟩
        · rw [one g]; decide
        · have : ∀ m ∈ names ["optgroup", "hr"], m ∈ names ["option", "optgroup", "hr"] := by decide
          exact this _ (isIn_mem.mp g)
      simpa using isIn_mem.mpr h4
  · rename_i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact absurd (by simp only [asHtml, ← h3.1.1]) ha

theorem scan_sel (anc : List Key) (hne : anc ≠ []) : modeOf ((.html, "select".toList) :: anc) = .select ∨ modeOf ((.html, "select".toList) :: anc) = .selectT := by
  match anc, hne with
  | a :: anc, _ =>
    have : oneOf ["select"] (.html, "select".toList) = true := by decide
    rw [modeOf_cons _ (by simp), this]
    simp only [ite_true]
    cases modeOf (a :: anc) <;> simp

/-- **The end tag closes the element, and nothing else**: after its content (`Inside`) the element is the next child of the node in which
    its start tag was. -/
theorem finish_ok {anc : List Key} {ns : Ns} {m : Str} {as : List (Str × Str)} {kids : List (DNode Unit)} {b b1 : TB} (h : At anc b)
    (hs : okStart anc ns m = true) (he : isEmptyEl ns m = false) (hi : Inside ns m as kids b b1) (k : Nat) :
    Closed ns m as kids b (finish (lowerS m) (k + 1) b1) := by
  obtain ⟨hk, ho, hc⟩ := inside_opens h hi
  have hmd : b1.mode = modeOf ((ns, m) :: anc) := by
    rw [TB.mode, hk]; exact mode_free _ _ (by rw [List.any_cons, okStart_tmpl hs, h.tmp]; rfl)
  by_cases hn : ns = .html
  · subst hn
    obtain ⟨hl, hm⟩ := okStart_html hs
    rw [hl]
    simp only [finish, hc]
    by_cases ht : isTextOnly (.html, m) = true
    · -- text only
      simp only [ht, ite_true]
      have hcl : clsOf m = .raw ∨ clsOf m = .iframe ∨ clsOf m = .xmp ∨ clsOf m = .title ∨ clsOf m = .textarea := by
        simp only [isTextOnly, decide_true, Bool.true_and] at ht
        cases hx : clsOf m <;> simp [hx] at ht ⊢
      have htd : isIn m ["td", "th", "caption"] = false := isIn_no fun n hn => by
        have : ∀ n ∈ names ["td", "th", "caption"], clsOf n = .none := by decide
        rw [this n hn]; intro e; rw [← e] at hcl; simp at hcl
      refine closed_plain h hi ?_ ?_
      · unfold openAfl opened
        rcases hcl with e | e | e | e | e <;> simp only [ite_true, e, htd, Bool.false_eq_true, ite_false] <;> rfl
      · cases hx : isH "form" (.html, m) with
        | false => rfl
        | true =>
          simp only [isH, decide_true, Bool.true_and, decide_eq_true_eq] at hx
          rw [form_name.mpr hx] at hcl; simp at hcl
    · simp only [ht, Bool.false_eq_true, ite_false, ite_true]
      rcases hm with ⟨hb, hc'⟩ | ⟨hm, hx⟩ | ⟨hm, rfl⟩ | ⟨hm, hx⟩ | ⟨hm, rfl⟩ | ⟨hm, hx⟩
      · have hnn : clsOf m ≠ .none := by intro e; rw [e] at hc'; cases hc'
        have htd : isIn m ["td", "th", "caption"] = false := isIn_no fun n hn => by
          have : ∀ n ∈ names ["td", "th", "caption"], clsOf n = .none := by decide
          rw [this n hn]; exact fun e => hnn e.symm
        by_cases hsel : m = "select".toList
        · subst hsel
          have hq : Closed .html "select".toList as kids b b1.pop := closed_plain h hi rfl (by decide)
          have e2 : scan (isH "select") endsS b1.opens = true := by rw [ho]; exact scan_head (by decide)
          have e3 : b1.popTo (isH "select") = b1.pop := popTo_head ho (by decide)
          have e4 : isIn "select".toList ["caption", "table", "tbody", "tfoot", "thead", "tr", "td", "th"] = false := by decide
          have e5 : isIn "select".toList ["option"] = false := by decide
          have e6 : isIn "select".toList ["optgroup"] = false := by decide
          have e7 : isIn "select".toList ["select"] = true := by decide
          rcases scan_sel anc h.ne with hq' | hq' <;>
            simp only [htmlEnd, hmd, hq', e2, e3, e4, e5, e6, e7, Bool.and_false, Bool.false_eq_true, ite_false, ite_true] <;> exact hq
        by_cases htab : m = "table".toList
        · subst htab
          have hq : Closed .html "table".toList as kids b b1.pop := closed_plain h hi rfl (by decide)
          have hq' : modeOf ((.html, "table".toList) :: anc) = .table := by
            match anc, h.ne with
            | a :: anc, _ => rw [modeOf_cons _ (by simp)]; rfl
          have e2 : scan (isH "table") endsT b1.opens = true := by rw [ho]; exact scan_head (by decide)
          have e3 : b1.popTo (isH "table") = b1.pop := popTo_head ho (by decide)
          have e4 : isIn "table".toList ["table"] = true := by decide
          simp only [htmlEnd, hmd, hq', tableEnd, e2, e3, e4, ite_true]; exact hq
        have hmode : modeOf ((.html, m) :: anc) = modeOf anc := bodily_cons h.ne fun _ => by
          cases hq : isIn m ["select", "td", "th", "tr", "tbody", "thead", "tfoot", "caption", "colgroup", "table", "template"] with
          | false => rfl
          | true =>
            have h1 : ∀ n ∈ names ["select", "td", "th", "tr", "tbody", "thead", "tfoot", "caption", "colgroup", "table", "template"],
              clsOf n = .none ∨ n = "select".toList ∨ n = "table".toList ∨ n = "template".toList := by decide
            rcases h1 m (isIn_mem.mp hq) with e | e | e | e
            · exact absurd e hnn
            · exact absurd e hsel
            · exact absurd e htab
            · subst e
              have h5 : clsOf "template".toList = .tmpl := by decide
              rw [h5] at hc'; cases hc'
        have hend : htmlEnd m b1 = .done (bodyEnd false m b1) := by
          have hno : ∀ ns : List String, (∀ n ∈ names ns, clsOf n = .none ∨ n = "table".toList) → isIn m ns = false := fun ns hh => by
            cases hq : isIn m ns with
            | false => rfl
            | true => rcases hh m (isIn_mem.mp hq) with e | e
                      · exact absurd e hnn
                      · exact absurd e htab
          unfold htmlEnd
          rw [hmd, hmode]
          cases hq : modeOf anc <;> simp only [hq, Mode.bodily, Bool.false_eq_true] at hb <;> simp only []
          · rw [hno _ (by decide), hno _ (by decide), hno _ (by decide)]; rfl
          · rw [hno _ (by decide), hno _ (by decide), hno _ (by decide)]; rfl
        simp only [hend]
        by_cases hff : clsOf m = .form
        · have hmf := form_name.mp hff
          subst hmf
          have hisf : b1.form = some b.next := by rw [hi.form, opened_form]; rfl
          have hnt : b1.inTmpl = false := by
            rw [TB.inTmpl, ho, List.any_cons, okStart_tmpl hs, any_dropLast h.tmp]; rfl
          have him : ({ b1 with form := none } : TB).implied [] = { b1 with form := none } := popUp_id (ks := anc.dropLast) ho (by decide)
          obtain ⟨p, fs, hp⟩ : ∃ p fs, b.stk = p :: fs := by
            cases hb : b.stk with
            | nil => exact absurd hb (at_stk h)
            | cons p fs => exact ⟨p, fs, rfl⟩
          have hsc : idScope b.next b1.stk.dropLast = true := by rw [hi.stk, hp]; simp [List.dropLast, idScope]
          have hrm : removeFr b.next b1.stk = b1.pop.stk := by rw [TB.pop, hi.stk, hp]; simp [removeFr]
          simp only [bodyEnd, hff, hnt, hisf, hsc, him, hrm, Bool.false_eq_true, ite_false, ite_true]
          have hfn : b.form = none := by
            have := h.form
            simp only [okBody, hff, Bool.and_eq_true, Bool.not_eq_true'] at hc'
            rw [hc'.2] at this
            simpa using this
          exact ⟨(pop_stk hi (at_stk h) : b1.pop.stk = _), hi.afl, hi.next, hfn.symm, hi.pend⟩
        have hform : isH "form" (.html, m) = false := by
          cases hx : isH "form" (.html, m) with
          | false => rfl
          | true =>
            simp only [isH, decide_true, Bool.true_and, decide_eq_true_eq] at hx
            exact absurd (form_name.mpr hx) hff
        by_cases hfm : clsOf m = .fmt ∨ clsOf m = .a ∨ clsOf m = .nobr
        · have hae : bodyEnd false m b1 = b1.adopt m := by rcases hfm with e | e | e <;> simp only [bodyEnd, e]
          rw [hae]
          have : ∃ A, Del A b.afl ∧ openAfl .html m as b = .fmt b.next m as :: A := by
            rcases opened_afl .html m as b with e | e | ⟨-, -, A, hA, e⟩
            · exfalso
              have : openAfl .html m as b = ((b.push false .html m as).active).afl := by
                rcases hfm with e | e | e <;> simp only [openAfl, opened, ite_true, e]
              rw [this] at e
              have hm : (Ent.fmt b.next m as) ∈ b.afl := by
                rw [← e]; simp only [TB.active, TB.push]; exact List.mem_cons_self
              obtain ⟨f, hf, e1, _⟩ := h.held _ _ _ hm
              have := h.lt f hf; omega
            · exfalso
              have : openAfl .html m as b = ((b.push false .html m as).active).afl := by
                rcases hfm with e | e | e <;> simp only [openAfl, opened, ite_true, e]
              rw [this] at e
              simp only [TB.active, TB.push] at e
              cases (List.cons.inj e).1
            · exact ⟨A, hA, e⟩
          obtain ⟨A, hA, e⟩ := this
          exact closed_fmt h hi hA e hform
        by_cases hob : clsOf m = .obj
        · have hae : bodyEnd false m b1 = { b1.pop with afl := clearMark b1.pop.afl } := by
            simp only [bodyEnd, hob]
            rw [ho, scan_head (by simp), shut_head ho]; rfl
          rw [hae]
          exact closed_mark h hi (by simp only [openAfl, opened, ite_true, hob]; rfl) hform
        simp only [not_or] at hfm
        rw [body_end ho hnn he ⟨hfm.1, hfm.2.1, hfm.2.2, hob, hff, fun e => by rw [e] at hc'; cases hc'⟩]
        refine closed_plain h hi ?_ hform
        unfold openAfl opened
        cases hx : clsOf m <;> simp only [hx, not_true_eq_false, false_and, and_false] at hfm hob hff <;>
          simp only [ite_true, htd, Bool.false_eq_true, ite_false] <;> rfl
      · -- in a table
        have hx := isIn_mem.mp hx
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        match anc, h.ne with
        | a :: anc', _ =>
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · have e1 : modeOf ((.html, "caption".toList) :: a :: anc') = .caption := by rw [modeOf_cons _ (by simp)]; rfl
          have e2 : scan (isH "caption") endsT b1.opens = true := by rw [ho]; exact scan_head (by decide)
          have e3 : b1.shutCell (isH "caption") = { b1.pop with afl := clearMark b1.pop.afl } := by
            rw [TB.shutCell, show b1.implied [] = b1 from popUp_id ho (by decide), popTo_head ho (by decide)]
          simp only [htmlEnd, hmd, e1, e2, e3, ite_true, show isIn "caption".toList ["caption", "table"] = true by decide,
            show isIn "caption".toList ["table"] = false by decide, Bool.false_eq_true, ite_false]
          exact closed_mark h hi rfl (by decide)
        · have e1 : modeOf ((.html, "colgroup".toList) :: a :: anc') = .colgroup := by rw [modeOf_cons _ (by simp)]; rfl
          simp only [htmlEnd, hmd, e1, hc, show isIn "colgroup".toList ["colgroup"] = true by decide,
            show isH "colgroup" (.html, "colgroup".toList) = true by decide, ite_true]
          exact closed_plain h hi rfl (by decide)
        all_goals
          have e2 : b1.popUp (oneOf ["tbody", "tfoot", "thead", "template"]) = b1 := popUp_id ho (by decide)
          have e4 := closed_plain h hi rfl (by decide)
        · have e1 : modeOf ((.html, "tbody".toList) :: a :: anc') = .tbody := by rw [modeOf_cons _ (by simp)]; rfl
          simp only [htmlEnd, hmd, e1, e2, show isIn "tbody".toList ["tbody", "tfoot", "thead"] = true by decide, ite_true, ho]
          rw [scan_head (by decide)]; exact e4
        · have e1 : modeOf ((.html, "tfoot".toList) :: a :: anc') = .tbody := by rw [modeOf_cons _ (by simp)]; rfl
          simp only [htmlEnd, hmd, e1, e2, show isIn "tfoot".toList ["tbody", "tfoot", "thead"] = true by decide, ite_true, ho]
          rw [scan_head (by decide)]; exact e4
        · have e1 : modeOf ((.html, "thead".toList) :: a :: anc') = .tbody := by rw [modeOf_cons _ (by simp)]; rfl
          simp only [htmlEnd, hmd, e1, e2, show isIn "thead".toList ["tbody", "tfoot", "thead"] = true by decide, ite_true, ho]
          rw [scan_head (by decide)]; exact e4
      · match anc, h.ne with
        | a :: anc', _ =>
        have e1 : modeOf ((.html, "tr".toList) :: a :: anc') = .row := by rw [modeOf_cons _ (by simp)]; rfl
        have e2 : b1.popUp (oneOf ["tr", "template"]) = b1 := popUp_id ho (by decide)
        simp only [htmlEnd, hmd, e1, e2, show isIn "tr".toList ["tr"] = true by decide, ite_true, ho,
          scan_head (p := isH "tr") (k := (.html, "tr".toList)) (by decide)]
        exact closed_plain h hi rfl (by decide)
      · have hx := isIn_mem.mp hx
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        match anc, h.ne with
        | a :: anc', _ =>
        rcases hx with rfl | rfl
        · have e1 : modeOf ((.html, "td".toList) :: a :: anc') = .cell := by rw [modeOf_cons _ (by simp)]; rfl
          have e3 : b1.shutCell (fun k => k.1 = .html && k.2 = "td".toList) = { b1.pop with afl := clearMark b1.pop.afl } := by
            rw [TB.shutCell, show b1.implied [] = b1 from popUp_id ho (by decide), popTo_head ho (by decide)]
          simp only [htmlEnd, hmd, e1, e3, show isIn "td".toList ["td", "th"] = true by decide, ite_true, ho]
          rw [scan_head (by decide)]
          exact closed_mark h hi rfl (by decide)
        · have e1 : modeOf ((.html, "th".toList) :: a :: anc') = .cell := by rw [modeOf_cons _ (by simp)]; rfl
          have e3 : b1.shutCell (fun k => k.1 = .html && k.2 = "th".toList) = { b1.pop with afl := clearMark b1.pop.afl } := by
            rw [TB.shutCell, show b1.implied [] = b1 from popUp_id ho (by decide), popTo_head ho (by decide)]
          simp only [htmlEnd, hmd, e1, e3, show isIn "th".toList ["td", "th"] = true by decide, ite_true, ho]
          rw [scan_head (by decide)]
          exact closed_mark h hi rfl (by decide)
      · exact absurd he (by decide)
      · have hx := isIn_mem.mp hx
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hsame : ∀ n, isIn n ["select", "td", "th", "tr", "tbody", "thead", "tfoot", "caption", "colgroup", "table", "template"] = false →
            modeOf ((.html, n) :: anc) = modeOf anc := fun n hn => bodily_cons h.ne fun _ => hn
        rcases hx with rfl | rfl | rfl
        · have hq : Closed .html "option".toList as kids b b1.pop := closed_plain h hi rfl (by decide)
          have e4 : isIn "option".toList ["caption", "table", "tbody", "tfoot", "thead", "tr", "td", "th"] = false := by decide
          rcases hm with hm | hm <;>
            simp only [htmlEnd, hmd, hsame _ (show isIn "option".toList _ = false by decide), hm, e4, hc, Bool.and_false, Bool.false_eq_true, ite_false,
              show isIn "option".toList ["option"] = true by decide, show isH "option" (.html, "option".toList) = true by decide, ite_true] <;> exact hq
        · have hq : Closed .html "optgroup".toList as kids b b1.pop := closed_plain h hi rfl (by decide)
          have e4 : isIn "optgroup".toList ["caption", "table", "tbody", "tfoot", "thead", "tr", "td", "th"] = false := by decide
          rcases hm with hm | hm <;>
            simp only [htmlEnd, hmd, hsame _ (show isIn "optgroup".toList _ = false by decide), hm, e4, hc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
              show isIn "optgroup".toList ["option"] = false by decide, show isIn "optgroup".toList ["optgroup"] = true by decide,
              show isH "option" (.html, "optgroup".toList) = false by decide, show isH "optgroup" (.html, "optgroup".toList) = true by decide, ite_true] <;> exact hq
        · exact absurd he (by decide)
  · have ht : isTextOnly (ns, m) = false := by simp [isTextOnly, hn]
    have hf : isH "form" (ns, m) = false := by simp [isH, hn]
    have hq : Closed ns m as kids b b1.pop := closed_plain h hi (by simp only [openAfl, opened, hn, ite_false]; rfl) hf
    have hpb : isIn (lowerS m) ["p", "br"] = false := by
      simp only [okStart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
      obtain ⟨-, h3⟩ := hs
      split at h3
      · cases ns with
        | html => exact absurd rfl hn
        | svg => simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [h3.1]; decide
        | mathml => simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; rw [h3.1]; decide
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
        cases hx : isIn (lowerS m) ["p", "br"] with
        | false => rfl
        | true =>
          have : ∀ n ∈ names ["p", "br"], breakoutNames.contains n = true := by decide
          rw [this _ (isIn_mem.mp hx)] at h3; exact absurd h3.2 (by decide)
    have hfe : foreignEnd (lowerS m) 0 b1.stk.dropLast = some 1 := by
      rw [hi.stk]
      match hb : b.stk, at_stk h with
      | p :: fs, _ => simp [List.dropLast, foreignEnd, hn]
    simp only [finish, hc, ht, hn, hpb, hfe, Bool.false_eq_true, ite_false]
    exact hq

end SvelteSSR.Pkg00Front28
