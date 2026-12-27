/-
  Annex D.6 (SvelteRender), package 02-markup-12: white space that is not in one text node with the rest of its text.

  `collapse_between` (`SvelteRender/Pkg02Markup12Reqs.lean`) is about one text node. Two more cases of the boundary of
  markup.whitespace.collapse-between:

  - `collapse_blank`: a text of white space only between two nodes, of which one is an expression tag and the other is
    not, is one U+0020 too;
  - `collapse_comment`: a comment separates a text of white space only from the rest of the text. The white space
    of both sides of the comment together is one U+0020: exactly one, not none and not two.

  Clause references: sec-whitespace, sec-cleanfragmentnodes.
-/
import SvelteRender.Pkg02Markup12Examples

namespace SvelteRender.Pkg02Markup12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender.Lower hiding startsWs endsWs isWs
open Markup (isWs trimStart trimEnd startsWs endsWs fixStart fixEnd keepText isExpr textEndsWs)

/-! ## Step 5 next to a node that is no expression tag -/

theorem ws_space (w : List Char) : Ws (space w) := by
  unfold space
  split
  · intro x hx; cases hx
  · intro x hx; rw [List.mem_singleton.mp hx]; rfl

theorem fixEnd_space {n : Option Markup.WNode} (hn : isExpr n = false) {w core : List Char} (hw : Ws w)
    (hc : Solid core) (u : List Char) : fixEnd n (u ++ core ++ w) = u ++ core ++ space w := by
  have he : endsWs (u ++ core ++ w) = !w.isEmpty := by
    obtain ⟨_, ys, b, rfl, hb⟩ := hc
    rw [show u ++ (ys ++ [b]) ++ w = (u ++ ys) ++ b :: w by simp, endsWs_append]
    cases w with
    | nil => exact hb
    | cons c w => simp only [endsWs]; exact endsWs_all hw (by simp)
  unfold fixEnd
  rw [he, hn, trimEnd_core hw hc]
  cases w <;> simp [space]

/-- White space only, after a text that ends with white space or after another node, and before a node that is no
    expression tag (sec-cleanfragmentnodes step 5). -/
theorem fix_blank {p n : Option Markup.WNode} (hp : isExpr p = false) (hn : isExpr n = false) {u : List Char}
    (hu : Ws u) (h0 : u ≠ []) : fixEnd n (fixStart p u) = if textEndsWs p then [] else [' '] := by
  have h1 : trimStart u = [] := by simpa [trimStart] using trimStart_ws hu []
  have h2 : trimEnd [' '] = [] := by decide
  have h3 : endsWs [' '] = true := by decide
  unfold fixStart
  rw [hp, startsWs_all hu h0, h1]
  cases textEndsWs p <;> simp [fixEnd, hn, h2, h3, endsWs]

theorem fixStart_after {w core : List Char} (hw : Ws w) (hc : Solid core) (v z : List Char) (hv : endsWs v = true) :
    fixStart (some (.text v)) (w ++ core ++ z) = core ++ z := by
  have ht := trimStart_solid hw hc z
  unfold fixStart
  cases w with
  | nil =>
    obtain ⟨⟨a, xs, rfl, ha⟩, _⟩ := hc
    simp [isExpr, startsWs, ha]
  | cons c w =>
    rw [ht, show startsWs ((c :: w) ++ core ++ z) = true from hw c (List.mem_cons_self ..)]
    simp [isExpr, textEndsWs, hv]

theorem notWs_all {t : Text} (ht : ¬ Ws t.data.toList) (l : List Node) : (Node.text t :: l).all wsOnlyN = false := by
  have : wsOnlyN (.text t) = false := by
    cases e : wsOnlyN (.text t)
    · rfl
    · exact absurd ((wsOnly_text t).mp e) ht
  simp [this]

theorem notText_all {m : Node} (hm : isTextN m = false) (l : List Node) : (m :: l).all wsOnlyN = false := by
  have : wsOnlyN m = false := by
    cases e : wsOnlyN m
    · rfl
    · rw [wsOnly_isText m e] at hm; cases hm
  simp [this]

theorem expr_side {m : Node} (h : nside m = .other) : isExpr (some (proj m)) = false := by
  rw [pside_isExpr, pside_proj, h]; rfl

/-! ## The lists of nodes -/

/-- White space only, then a comment, then the rest of the text, after a node that is no expression tag. -/
theorem clean_blank_text (c : Markup.WCtx) (hp : c.preserved = false) (hr : c.removable = false)
    {ns pre post : List Node} {m : Node} {u t : Text} (h : step1N c ns = pre ++ m :: .text u :: .text t :: post)
    (hm : nside m = .other) (hu : Ws u.data.toList) (h0 : u.data.toList ≠ []) {w core w' : List Char}
    (ht : t.data.toList = w ++ core ++ w') (hw : Ws w) (hw' : Ws w') (hc : Solid core) :
    ∃ A B e', cleanN c ns = A ++ m :: put u [' '] :: put t (core ++ e') :: B := by
  have hmt := other_not_text hm
  have hns : ¬ Ws t.data.toList := by rw [ht]; exact solid_ws hc
  -- step 3
  obtain ⟨X, hX⟩ : ∃ X, trimLeadN (step1N c ns) = X ++ m :: .text u :: .text t :: post := by
    have ha : (pre ++ [m]).all wsOnlyN = false := by
      have := notText_all hmt []
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      simp [this]
    obtain ⟨a', m', h1, -, h2⟩ := lead_last ha
    refine ⟨a', ?_⟩
    rw [h, show pre ++ m :: .text u :: .text t :: post = (pre ++ [m]) ++ .text u :: .text t :: post by simp,
      lead_anchor ha, h1, h2 hmt]
    simp
  obtain ⟨z, Q, hz, hQ, hQe⟩ : ∃ z Q, Ws z ∧ trimTrailN (.text t :: post) = put t (w ++ core ++ z) :: Q ∧
      (Q.head?.map proj = none → z = []) := by
    by_cases hpost : post.all wsOnlyN = true
    · refine ⟨[], [], (fun _ hx => by cases hx), ?_, fun _ => rfl⟩
      have := trail_text (a := []) hpost hns
      rw [List.nil_append, ht, trimEnd_core hw' hc] at this
      simpa [put, setText] using this
    · have hpost : post.all wsOnlyN = false := by simpa using hpost
      refine ⟨w', trimTrailN post, hw', ?_, fun hq => ?_⟩
      · have := trail_anchor hpost [.text t]
        rw [List.singleton_append] at this
        rw [this, ← ht, put_self]; rfl
      · exact absurd (by simpa using hq) (trail_ne hpost)
  have hT : trimTrailN (trimLeadN (step1N c ns)) = X ++ m :: .text u :: put t (w ++ core ++ z) :: Q := by
    rw [hX, show X ++ m :: .text u :: .text t :: post = (X ++ [m, .text u]) ++ .text t :: post by simp,
      trail_anchor (notWs_all hns _), hQ]
    simp
  -- step 5
  unfold cleanN
  rw [ite_eq_right (by simp [hp]), hT, hr]
  obtain ⟨A, q, h1, -, -⟩ := step5_split false m (.text u :: put t (w ++ core ++ z) :: Q) X none
  rw [h1]
  have h2 : step5N false q (m :: .text u :: put t (w ++ core ++ z) :: Q) =
      m :: step5N false (some (proj m)) (.text u :: put t (w ++ core ++ z) :: Q) := by
    simp only [step5N]
    cases hpm : proj m with
    | text s => rw [proj_text_isText m s hpm] at hmt; cases hmt
    | _ => rfl
  have h3 : fixEnd (some (proj (put t (w ++ core ++ z)))) (fixStart (some (proj m)) u.data.toList) = [' '] := by
    rw [fix_blank (expr_side hm) rfl hu h0, pside_text _ (by rw [pside_proj, hm]; decide)]; rfl
  obtain ⟨e', h4, -⟩ := fixEnd_solid (Q.head?.map proj) hz hc [] (fun h => hQe (by
    cases hq : Q.head?.map proj with
    | none => rfl
    | some x =>
      rw [hq] at h
      cases x <;> cases h))
  have h5 : step5N false (some (proj m)) (.text u :: put t (w ++ core ++ z) :: Q) =
      put u [' '] :: put t (core ++ e') :: step5N false (some (.text (core ++ e'))) Q := by
    have h6 : proj (.text u) = .text u.data.toList := rfl
    have h7 : proj (put t (w ++ core ++ z)) = .text (w ++ core ++ z) := by simp [put, proj]
    have h8 : fixEnd (Q.head?.map proj) (fixStart (some (.text [' '])) (w ++ core ++ z)) = core ++ e' := by
      rw [fixStart_after hw hc _ _ (by decide)]; simpa using h4
    have h9 : keepText false (core ++ e') = true := solid_kept hc false [] e'
    rw [step5N, h6]
    simp only [List.head?_cons, Option.map_some, h3]
    rw [step5N, h7]
    simp only [h8, h9, show keepText false [' '] = true by decide, ite_true]
    simp [put, setText]
  rw [h2, h5]
  exact ⟨A, _, e', rfl⟩

/-- The end of a text, then a comment, then white space only, before a node that is no expression tag. -/
theorem clean_text_blank (c : Markup.WCtx) (hp : c.preserved = false) (hr : c.removable = false)
    {ns pre post : List Node} {m : Node} {u t : Text} (h : step1N c ns = pre ++ .text t :: .text u :: m :: post)
    (hm : nside m = .other) (hu : Ws u.data.toList) (h0 : u.data.toList ≠ []) {w core w' : List Char}
    (ht : t.data.toList = w ++ core ++ w') (hw : Ws w) (hw' : Ws w') (hc : Solid core) :
    ∃ A B e, cleanN c ns =
      A ++ put t (e ++ core ++ space w') :: ((if w' = [] then [put u [' ']] else []) ++ m :: B) := by
  have hmt := other_not_text hm
  have hns : ¬ Ws t.data.toList := by rw [ht]; exact solid_ws hc
  -- step 3
  obtain ⟨X, z, hz, hX, hXe⟩ : ∃ X z, Ws z ∧
      trimLeadN (step1N c ns) = X ++ put t (z ++ core ++ w') :: .text u :: m :: post ∧ (X = [] → z = []) := by
    rw [h]
    by_cases hpre : pre.all wsOnlyN = true
    · refine ⟨[], [], (fun _ hx => by cases hx), ?_, fun _ => rfl⟩
      rw [lead_text hpre hns, ht, trimStart_solid hw hc]
      simp [put, setText]
    · have hpre : pre.all wsOnlyN = false := by simpa using hpre
      obtain ⟨a, m1, rfl⟩ := all_getLast hpre
      obtain ⟨a', m', h1, -, -⟩ := lead_last hpre
      refine ⟨a' ++ [m'], w, hw, ?_, fun hx => by simp at hx⟩
      rw [lead_anchor hpre, h1, ← ht, put_self]
  obtain ⟨P, hP⟩ : ∃ P, trimTrailN (m :: post) = m :: P := by
    obtain ⟨m', b', h1, -, h2⟩ := trail_head (notText_all hmt post)
    exact ⟨b', by rw [h1, h2 hmt]⟩
  have hT : trimTrailN (trimLeadN (step1N c ns)) = X ++ put t (z ++ core ++ w') :: .text u :: m :: P := by
    rw [hX, show X ++ put t (z ++ core ++ w') :: .text u :: m :: post =
        (X ++ [put t (z ++ core ++ w'), .text u]) ++ m :: post by simp, trail_anchor (notText_all hmt _), hP]
    simp
  -- step 5
  unfold cleanN
  rw [ite_eq_right (by simp [hp]), hT, hr]
  obtain ⟨A, q, h1, hq, hq'⟩ := step5_split false (put t (z ++ core ++ w')) (.text u :: m :: P) X none
  rw [h1]
  obtain ⟨e, h2, -⟩ := fixStart_solid q hz hc w' (fun he => by
    rcases List.eq_nil_or_concat X with hx | ⟨X', x, hx⟩
    · exact hXe hx
    · rw [List.concat_eq_append] at hx
      rw [(hq' X' x hx).1] at he
      cases x <;> cases he)
  have h3 : fixEnd (some (proj (.text u))) (fixStart q (z ++ core ++ w')) = e ++ core ++ space w' := by
    rw [h2, fixEnd_space rfl hw' hc]
  have h4 : fixEnd (some (proj m)) (fixStart (some (.text (e ++ core ++ space w'))) u.data.toList) =
      if w' = [] then [' '] else [] := by
    have : textEndsWs (some (.text (e ++ core ++ space w'))) = !w'.isEmpty := by
      obtain ⟨_, ys, b, rfl, hb⟩ := hc
      simp only [textEndsWs]
      rw [show e ++ (ys ++ [b]) ++ space w' = (e ++ ys) ++ b :: space w' by simp, endsWs_append]
      cases w' with
      | nil => exact hb
      | cons c w' =>
        rw [show space (c :: w') = [' '] by simp [space]]
        rfl
    rw [fix_blank rfl (expr_side hm) hu h0, this]
    cases w' <;> simp
  have h5 : proj (put t (z ++ core ++ w')) = .text (z ++ core ++ w') := by simp [put, proj]
  have h6 : proj (.text u) = .text u.data.toList := rfl
  obtain ⟨B, h7⟩ := step5_other false (some (.text (if w' = [] then [' '] else []))) hmt P
  refine ⟨A, B, e, ?_⟩
  rw [step5N, h5]
  simp only [List.head?_cons, Option.map_some, h3, solid_kept hc false e (space w'), ite_true]
  rw [step5N, h6]
  simp only [List.head?_cons, Option.map_some, h4, h7]
  by_cases hwe : w' = []
  · simp [hwe, keepText, put, setText]
  · simp [hwe, keepText, put, setText]

section
variable {co : Rows.CompileRun} {renderCall : Js → Option (String × List Js × Bool)}
  {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {name : String}
  {tmpl as : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **White space only between two nodes, at least one of which is not an expression tag, is one space**
    (markup.whitespace.collapse-between), where such texts are not removed: between an expression tag and an element,
    block, component or tag too, on either side. -/
theorem collapse_blank (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false)
    (hs : strips as g q c = false) {pre post : List Node} {m n : Node} {t : Text}
    (hp : placed c = pre ++ m :: .text t :: n :: post) (hm : isTextN m = false) (hn : isTextN n = false)
    (he : nside m = .other ∨ nside n = .other) (hw : Ws t.data.toList) (hne : t.data.toList ≠ []) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      ∃ A B, cleaned g q c = A ++ m :: put t [' '] :: n :: B := by
  refine ⟨every_fragment h, ?_⟩
  obtain ⟨A, B, v, h1, h2, h3, h4⟩ := text_value h hk (pre := pre ++ [m]) (by simpa using hp)
  obtain ⟨A', rfl⟩ := h3 _ _ rfl hm
  obtain ⟨B', rfl⟩ := h4 _ _ rfl hn
  have hv := h2.2 hw
  rw [side_before hm, side_behind hn] at hv
  have nt : ∀ {x : Node}, isTextN x = false → nside x ≠ .edge ∧ nside x ≠ .text := by
    intro x hx; cases x <;> first | (cases hx; done) | exact ⟨by simp [nside], by simp [nside]⟩
  unfold Blank at hv
  rw [ite_eq_right (by simp [(nt hm).1, (nt hn).1]),
    ite_eq_right (by rintro ⟨h5, h6⟩; rcases he with he | he <;> simp_all), ite_eq_right (nt hm).2,
    ite_eq_right hne] at hv
  subst hv
  rw [hs, show keepText false [' '] = true from rfl] at h1
  exact ⟨A', B', by rw [h1]; simp⟩

/-- **A comment in the white space at a boundary does not double or drop the space** (markup.whitespace.collapse-between,
    markup.comment.removed): `u` is a text of white space only, `t` the text on the other side of a comment (or of a node
    that does not render in place), and `m` an element, block, component or tag. After `m` the two texts are one
    U+0020 and `t` without its white space at the start; before `m` they are `t` with one U+0020 after it, from `t` if it
    has white space at the end, else from `u`. -/
theorem collapse_comment (h : Frag co renderCall comps P name tmpl as g q c) (hk : keeps co tmpl as = false)
    (hs : strips as g q c = false) {m : Node} {u t : Text} {w core w' : List Char} (hm : nside m = .other)
    (hu : Ws u.data.toList) (h0 : u.data.toList ≠ []) (ht : t.data.toList = w ++ core ++ w') (hw : Ws w) (hw' : Ws w')
    (hc : Solid core) :
    Renders (comps.map (·.1)) renderCall P name (cleaned g q c) ∧
      (∀ pre post, placed c = pre ++ m :: .text u :: .text t :: post →
        ∃ A B e', cleaned g q c = A ++ m :: put u [' '] :: put t (core ++ e') :: B) ∧
      (∀ pre post, placed c = pre ++ .text t :: .text u :: m :: post →
        ∃ A B e, cleaned g q c =
          A ++ put t (e ++ core ++ space w') :: ((if w' = [] then [put u [' ']] else []) ++ m :: B)) := by
  refine ⟨every_fragment h, fun pre post hp => ?_, fun pre post hp => ?_⟩
  · rw [cleaned_eq h]
    exact clean_blank_text _ hk hs (by rw [step1_placed _ rfl, hp]) hm hu h0 ht hw hw' hc
  · rw [cleaned_eq h]
    exact clean_text_blank _ hk hs (by rw [step1_placed _ rfl, hp]) hm hu h0 ht hw hw' hc

end

/-! ## Examples -/

namespace Examples

open SvelteRender.Pkg02Markup08.Examples (tx ex)

def cm : Node := .comment { data := "c", span := SvelteRender.Pkg02Markup08.Examples.sp }

/-- `collapse_blank`: white space only between an expression tag and an element. -/
example : ∃ tmpl g q c x t, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl [] g q c ∧
    keeps {} tmpl [] = false ∧ strips [] g q c = false ∧ placed c = [.expressionTag x, .text t, b] ∧
    nside b = .other ∧ Ws t.data.toList ∧ t.data.toList ≠ [] :=
  ⟨[ex "x", tx "\n", b], _, _, _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel, by decide +kernel, rfl,
    rfl, by rw [show ("\n" : String).toList = ['\n'] by decide]; exact ws_nl, by decide +kernel⟩

/-- `collapse_comment`: white space, a comment and a text between two elements. -/
example : ∃ tmpl g q c u t, Frag {} (fun _ => none) (one tmpl) (prog {} tmpl) "Main" tmpl [] g q c ∧
    keeps {} tmpl [] = false ∧ strips [] g q c = false ∧ placed c = [b, .text u, .text t, .text u, b] ∧
    nside b = .other ∧ Ws u.data.toList ∧ u.data.toList ≠ [] ∧ t.data.toList = [' '] ++ ['a'] ++ ['\n'] :=
  ⟨[b, tx " ", cm, tx " a\n", cm, tx " ", b], _, _, _, _, _, frag (by decide +kernel) (.here ..), by decide +kernel,
    by decide +kernel, rfl, rfl, by rw [show (" " : String).toList = [' '] by decide]; exact ws_sp, by decide +kernel,
    by decide +kernel⟩

example : dom {} [b, tx " ", cm, tx " a\n", cm, tx " ", b, tx "\n", ex "x", tx "\n", b] =
    some "b[(k)]( a )b[(k)]( \nv )b[(k)]" := by decide +kernel

/-- **Two comments** give two spaces: step 5 collapses each text node, and the second one of white space only, which is
    empty then, is the previous node of the third. The reference does the same (test `collapse-between`). -/
example : dom {} [b, tx " ", cm, tx " ", cm, tx " a", b] = some "b[(k)](  a)b[(k)]" := by decide +kernel

end Examples

end SvelteRender.Pkg02Markup12
