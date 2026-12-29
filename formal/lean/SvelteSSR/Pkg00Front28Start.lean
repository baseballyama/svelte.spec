/-
  Annex D.7 (SvelteSSR), work package 00-front-28: a start tag opens an element, its end tag closes it (conformance.profile.hydration).
-/
import SvelteSSR.Pkg00Front28Tree

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-- The state in which an element has just been opened. -/
def opened (ns : Ns) (m : Str) (as : List (Str × Str)) (b : TB) : TB :=
  if ns = .html then match clsOf m with
    | .fmt | .a | .nobr => (b.push false .html m as).active
    | .obj => b.marked m as
    | .form => { b.push false .html m as with form := some b.next }
    | _ => if isIn m ["td", "th", "caption"] then b.marked m as else b.push false .html m as
  else b.push false ns m as

theorem At.push_name {anc : List Key} {b : TB} (h : At anc b) (hp : noOpen "p" endsB anc = true) : b.shutP = b := h.shutP hp

theorem scan_none {p : Key → Bool} : ∀ {ks : List Key}, ks.any p = false → ∀ q, scan p q ks = false
  | [], _, _ => rfl
  | k :: ks, h, q => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [scan, h.1, Bool.false_eq_true, ite_false, scan_none h.2 q, ite_self]

theorem At.find_none {anc : List Key} {b : TB} (h : At anc b) {n : String} (ha : anc.any (isH n) = false) :
    (recent b.afl).find? (·.named n.toList) = none := by
  rw [List.find?_eq_none]
  intro e he
  have he : e ∈ b.afl := (List.takeWhile_sublist _).subset he
  cases e with
  | mark => simp [Ent.named]
  | fmt i m as =>
    intro hn
    have hn : m = n.toList := by simpa [Ent.named] using hn
    subst hn
    obtain ⟨f, hf, _, hk⟩ := h.held i _ as he
    have : f.key ∈ anc := by rw [← h.keys]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
    have := List.any_eq_false.mp ha _ this
    rw [hk] at this
    simp [isH] at this

theorem popUp_id {b : TB} {q : Key → Bool} {k : Key} {ks : List Key} (h : b.opens = k :: ks) (hq : q k = true) : b.popUp q = b := by
  simp [TB.popUp, h, hq, popN]

theorem popUp_nil {b : TB} {q : Key → Bool} (h : b.opens = []) : b.popUp q = b := by simp [TB.popUp, h, popN]

/-- The current node stays, whether it is the context or not. -/
theorem At.popUp {anc : List Key} {b : TB} (h : At anc b) {q : Key → Bool} (hq : q (curOf anc) = true) : b.popUp q = b := by
  match anc, h with
  | [], h => exact absurd rfl h.ne
  | [k], h => exact popUp_nil (by rw [h.opens]; rfl)
  | k :: k' :: ks, h => exact popUp_id (k := k) (ks := (k' :: ks).dropLast) (by rw [h.opens]; rfl) hq

theorem At.implied {anc : List Key} {b : TB} (h : At anc b)
    (hk : oneOf ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"] (curOf anc) = false) (ex : Str) : b.implied ex = b :=
  h.popUp (by simp [hk])

/-- The names that the insertion modes of cells and captions treat on their own. -/
theorem table_names : ∀ n ∈ names tableNames, clsOf n = .none := by decide

theorem body_start {anc : List Key} {b : TB} (h : At anc b) (hm : (modeOf anc).bodily = true) {n : Str} (hc : clsOf n ≠ .none)
    (as : List (Str × Str)) (sc : Bool) : htmlStart n as sc b = .done (bodyStart false n as sc b) := by
  have ht : isIn n tableNames = false := by
    cases hi : isIn n tableNames with
    | false => rfl
    | true => exact absurd (table_names n (isIn_mem.mp hi)) hc
  unfold htmlStart
  rw [h.mode]
  cases hm' : modeOf anc <;> simp only [hm', Mode.bodily, Bool.false_eq_true] at hm <;> simp [ht]

/-- The result of the rules of "in body" for a start tag. -/
theorem body_ok {anc : List Key} {b : TB} (h : At anc b) {n : Str} (hc : okBody (clsOf n) n anc = true) (as : List (Str × Str)) (sc : Bool) :
    bodyStart false n as sc b = if isEmptyEl .html n then b.leaf false (voidEl n as) else opened .html n as b := by
  have hcol : clsOf n ≠ .none → decide (n = "col".toList) = false := fun hn => by
    have : clsOf "col".toList = .none := by decide
    simp only [decide_eq_false_iff_not]; rintro rfl; exact hn this
  have htd : clsOf n ≠ .none → isIn n ["td", "th", "caption"] = false := fun hn =>
    isIn_no fun m hm => by
      have : ∀ m ∈ names ["td", "th", "caption"], clsOf m = .none := by decide
      rw [this m hm]; exact fun e => hn e.symm
  unfold bodyStart
  cases hk : clsOf n <;> simp only [hk, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, false_implies] at hc hcol htd <;>
    simp only [okBody, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Bool.false_eq_true] at hc <;>
    simp only [isEmptyEl, opened, hk, hcol, htd, decide_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, h.recon]
  case block => rw [h.shutP hc]
  case pre => rw [h.shutP hc]
  case heading => rw [h.shutP hc.1, h.cur, hc.2]; rfl
  case form =>
    have hf : b.form.isSome = false := by rw [h.form]; exact hc.2
    rw [hf, h.shutP hc.1, h.inTmpl]; rfl
  case li =>
    have := hc.2
    simp only [noOpen, Bool.not_eq_true'] at this
    rw [h.opens, this]; simp only [Bool.false_eq_true, ite_false]; rw [h.shutP hc.1]
  case dd => rw [h.opens, hc.2]; simp only [Bool.false_eq_true, ite_false]; rw [h.shutP hc.1]
  case button =>
    simp only [noOpen, Bool.not_eq_true'] at hc
    rw [h.opens, hc]; simp only [Bool.false_eq_true, ite_false, h.recon]
  case a =>
    have hn : n = "a".toList := by
      have := cls_mem (n := n) (by rw [hk]; decide)
      rw [hk] at this
      have h2 : clsNames .a = ["a".toList] := by decide
      rw [h2] at this; simpa using this
    subst hn
    rw [h.find_none hc]; simp only [h.recon]
  case nobr =>
    simp only [noOpen, Bool.not_eq_true'] at hc
    rw [h.opens, hc]; rfl
  case obj => rfl
  case table => rw [h.shutP hc]
  case hr => rw [h.shutP hc]
  case xmp => rw [h.shutP hc]; simp only [h.recon]
  case option =>
    rw [h.cur, hc]; simp only [Bool.false_eq_true, ite_false, h.recon]
  case rb =>
    rw [h.opens]
    split
    · rename_i hs
      rw [h.implied (by rcases hc with hc | hc
                        · simp only [noOpen, hs, Bool.not_true, Bool.false_eq_true] at hc
                        · exact hc)]
    · rfl
  case rt =>
    rw [h.opens]
    split
    · rename_i hs
      rw [h.implied (by rcases hc with hc | hc
                        · simp only [noOpen, hs, Bool.not_true, Bool.false_eq_true] at hc
                        · exact hc)]
    · rfl

theorem lower_svg : lowerS "svg".toList = "svg".toList := by decide
theorem lower_math : lowerS "math".toList = "math".toList := by decide

/-- **A start tag opens the element where it stands** (`okStart`), and an element without an end tag is there with its attributes. -/
theorem start_ok {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) (as : List (Str × Str)) (sc : Bool)
    (hsc : sc = true → ns = .html) (k : Nat) : start (lowerS m) as sc (k + 1) b =
      if isEmptyEl ns m then b.leaf false (voidEl m as) else opened ns m (adjAttrs ns as) b := by
  simp only [okStart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  have hid : adjAttrs .html as = as := by simp [adjAttrs, adjAttr]
  simp only [start, h.curAttrs h2]
  split at h3
  · rename_i ha
    simp only [ha, ite_true]
    cases ns with
    | svg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨rfl, hm⟩ := h3
      have hc : clsOf "svg".toList = .svg := by decide
      cases sc with
      | true => exact absurd (hsc rfl) (by decide)
      | false =>
        rw [lower_svg, body_start h hm (by rw [hc]; decide)]
        have ha : adjTag .svg "svg".toList = "svg".toList := by decide
        have he : isEmptyEl .svg "svg".toList = false := by decide
        simp only [bodyStart, hc, h.recon, TB.foreign, ha, he, opened]; rfl
    | mathml =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨rfl, hm⟩ := h3
      have hc : clsOf "math".toList = .math := by decide
      cases sc with
      | true => exact absurd (hsc rfl) (by decide)
      | false =>
        rw [lower_math, body_start h hm (by rw [hc]; decide)]
        have he : isEmptyEl .mathml "math".toList = false := by decide
        simp only [bodyStart, hc, h.recon, TB.foreign, adjTag, he, opened]; rfl
    | html =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨hl, h3⟩ := h3
      rw [hl, hid]
      have hbody : (modeOf anc).bodily = true → okBody (clsOf m) m anc = true → (match htmlStart m as sc b with
          | .done b => b | .again b => start m as sc k b) =
          if isEmptyEl .html m then b.leaf false (voidEl m as) else opened .html m as b := fun hm hc => by
        rw [body_start h hm (by intro e; rw [e] at hc; cases hc)]
        exact body_ok h hc as sc
      have hmem : ∀ {ns : List String}, isIn m ns = true → m ∈ names ns := isIn_mem.mp
      cases hm : modeOf anc <;> simp only [hm, Bool.and_eq_true] at h3
      · exact hbody (by rw [hm]; rfl) h3
      · obtain ⟨g1, g2⟩ := h3
        have hu : b.popUp endsT = b := h.popUp (by
          simp only [oneOf, Bool.and_eq_true, decide_eq_true_eq] at g1
          simp only [endsT, oneOf, Bool.and_eq_true, decide_eq_true_eq, g1.1, true_and]
          have : ∀ n ∈ names ["table"], isIn n ["html", "table", "template"] = true := by decide
          exact this _ (isIn_mem.mp g1.2))
        have g2 := hmem g2
        simp only [htmlStart, h.mode, hm, tableStart, hu]
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g2
        rcases g2 with rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact hbody (by rw [hm]; rfl) h3
      · obtain ⟨g1, g2⟩ := h3
        have g2 := hmem g2
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g2
        subst g2
        simp only [htmlStart, h.mode, hm]; rfl
      · obtain ⟨g1, g2⟩ := h3
        have hu : b.popUp (oneOf ["tbody", "tfoot", "thead", "template"]) = b := h.popUp (by
          simp only [oneOf, Bool.and_eq_true, decide_eq_true_eq] at g1 ⊢
          have : ∀ n ∈ names ["tbody", "tfoot", "thead"], isIn n ["tbody", "tfoot", "thead", "template"] = true := by decide
          exact ⟨g1.1, this _ (isIn_mem.mp g1.2)⟩)
        have g2 := hmem g2
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g2
        subst g2
        simp only [htmlStart, h.mode, hm, hu]; rfl
      · obtain ⟨g1, g2⟩ := h3
        have hu : b.popUp (oneOf ["tr", "template"]) = b := h.popUp (by
          simp only [oneOf, Bool.and_eq_true, decide_eq_true_eq] at g1 ⊢
          have : ∀ n ∈ names ["tr"], isIn n ["tr", "template"] = true := by decide
          exact ⟨g1.1, this _ (isIn_mem.mp g1.2)⟩)
        have g2 := hmem g2
        simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g2
        simp only [htmlStart, h.mode, hm, hu]
        rcases g2 with rfl | rfl <;> rfl
      · exact hbody (by rw [hm]; rfl) h3
      all_goals try cases h3
      all_goals
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3
        rcases h3 with ⟨g, g1⟩ | ⟨⟨g, g1⟩, g2⟩
        · have g := hmem g
          simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g
          subst g
          simp only [htmlStart, h.mode, hm, h.cur, g1]; rfl
        · have g := hmem g
          simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at g
          simp only [htmlStart, h.mode, hm, h.cur, g1]
          rcases g with rfl | rfl
          · simp only [Bool.false_eq_true, ite_false, h.cur, g2]; rfl
          · simp only [Bool.false_eq_true, ite_false, h.cur, g2]; rfl
  · rename_i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
    obtain ⟨⟨rfl, g1⟩, g2⟩ := h3
    have hns : (curOf anc).1 ≠ .html := fun e => ha (by simp only [asHtml, e])
    have hb : breaksOut (lowerS m) as = false := by simp only [breaksOut, g2, Bool.false_and]
    cases sc with
    | true => exact absurd (hsc rfl) hns
    | false =>
      have he : isEmptyEl (curOf anc).1 m = false := by simp [isEmptyEl, hns]
      simp only [ha, Bool.false_eq_true, ite_false, hb, TB.foreign, h.cur, g1, he, opened, hns]

/-- A self-closing tag in foreign content opens and closes the element. -/
theorem start_self {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) (hns : ns ≠ .html)
    (as : List (Str × Str)) (k : Nat) : start (lowerS m) as true (k + 1) b = (opened ns m (adjAttrs ns as) b).pop := by
  simp only [okStart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  simp only [start, h.curAttrs h2]
  split at h3
  · rename_i ha
    simp only [ha, ite_true]
    cases ns with
    | html => exact absurd rfl hns
    | svg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨rfl, hm⟩ := h3
      have hc : clsOf "svg".toList = .svg := by decide
      rw [lower_svg, body_start h hm (by rw [hc]; decide)]
      have ha : adjTag .svg "svg".toList = "svg".toList := by decide
      simp only [bodyStart, hc, h.recon, TB.foreign, ha, opened]; rfl
    | mathml =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨rfl, hm⟩ := h3
      have hc : clsOf "math".toList = .math := by decide
      rw [lower_math, body_start h hm (by rw [hc]; decide)]
      simp only [bodyStart, hc, h.recon, TB.foreign, adjTag, opened]; rfl
  · rename_i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
    obtain ⟨⟨rfl, g1⟩, g2⟩ := h3
    have hb : breaksOut (lowerS m) as = false := by simp only [breaksOut, g2, Bool.false_and]
    simp only [ha, Bool.false_eq_true, ite_false, ite_true, hb, TB.foreign, h.cur, g1, opened, hns]

end SvelteSSR.Pkg00Front28
