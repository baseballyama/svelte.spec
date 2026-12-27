/-
  Annex D.6 (SvelteRender), package 02-markup-12: what white space processing (sec-whitespace) makes of
  each text node of a fragment.

  `cleanN` (`SvelteRender/UnifyWs.lean`) is CleanFragmentNodes on the nodes of a fragment, the function that
  the lowering of `render`, `render-options` and `whitespace` applies to every fragment. `clean_text` gives,
  for every fragment and every text node of it at any position, the value that the text node has in the result,
  or that it is not there. The value is described by a relation (`Value`) on the white space at the start of
  the text, at its end, and between them, and on what the text is next to (`Side`): the edge of the fragment,
  an expression tag, a text node, or any other node. The steps of the algorithm do not occur in the relation.

  Clause references: sec-whitespace, sec-cleanfragmentnodes.
-/
import SvelteRender.UnifyWs

namespace SvelteRender.Pkg02Markup12

open SvelteCore SvelteRender.Unify SvelteRender.BindEventsExt

open Markup (isWs wsOnly trimStart trimEnd startsWs endsWs fixStart fixEnd keepText isExpr textEndsWs)

/-! ## The white space of a text -/

/-- White space only (sec-whitespace). -/
def Ws (w : List Char) : Prop := ∀ c ∈ w, isWs c = true

/-- A text that starts and ends with a code point that is not white space (sec-whitespace). -/
def Solid (core : List Char) : Prop :=
  (∃ a xs, core = a :: xs ∧ isWs a = false) ∧ ∃ ys b, core = ys ++ [b] ∧ isWs b = false

theorem ws_all {s : List Char} : s.all isWs = true ↔ Ws s := by simp [Ws, List.all_eq_true]

theorem trimStart_ws {w : List Char} (h : Ws w) (u : List Char) : trimStart (w ++ u) = trimStart u := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    unfold trimStart at *
    simp only [List.cons_append, List.dropWhile_cons, h c (List.mem_cons_self ..), ite_true]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem trimEnd_all {w : List Char} (h : Ws w) : trimEnd w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp [trimEnd, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h c (List.mem_cons_self ..)]

theorem trimEnd_solid (u : List Char) {b : Char} (hb : isWs b = false) {w : List Char} (h : Ws w) :
    trimEnd (u ++ b :: w) = u ++ [b] := by
  induction u with
  | nil => simp [trimEnd, trimEnd_all h, hb]
  | cons c u ih => simp [trimEnd, ih]

theorem endsWs_append (u : List Char) (c : Char) (w : List Char) : endsWs (u ++ c :: w) = endsWs (c :: w) := by
  induction u with
  | nil => rfl
  | cons a u ih => cases u <;> simp_all [endsWs]

theorem endsWs_all : ∀ {w : List Char}, Ws w → w ≠ [] → endsWs w = true
  | [], _, h => absurd rfl h
  | [c], h, _ => h c (List.mem_cons_self ..)
  | _ :: c :: w, h, _ => by
    simp only [endsWs]
    exact endsWs_all (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp)

theorem startsWs_all {w : List Char} (h : Ws w) (hn : w ≠ []) : startsWs w = true := by
  cases w with
  | nil => exact absurd rfl hn
  | cons c w => exact h c (List.mem_cons_self ..)

/-- Every text that is not only white space is white space, a solid text, and white space
    (sec-whitespace). -/
theorem split_exists {s : List Char} (h : ¬ Ws s) :
    ∃ w core w', s = w ++ core ++ w' ∧ Ws w ∧ Ws w' ∧ Solid core := by
  have left : ∀ s : List Char, ¬ Ws s → ∃ w a xs, s = w ++ a :: xs ∧ Ws w ∧ isWs a = false := by
    intro s
    induction s with
    | nil => intro h; exact absurd (fun _ hx => by cases hx) h
    | cons c s ih =>
      intro h
      by_cases hc : isWs c = true
      · obtain ⟨w, a, xs, rfl, hw, ha⟩ := ih (fun hs => h (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hs x hx))
        exact ⟨c :: w, a, xs, rfl, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hw x hx, ha⟩
      · exact ⟨[], c, s, rfl, ⟨(fun _ hx => by cases hx), by simpa using hc⟩⟩
  obtain ⟨w, a, xs, rfl, hw, ha⟩ := left s h
  have hr : ¬ Ws (a :: xs).reverse := fun hs => by
    have := hs a (by simp)
    rw [ha] at this; cases this
  obtain ⟨w', b, ys, he, hw', hb⟩ := left _ hr
  have he : a :: xs = ys.reverse ++ [b] ++ w'.reverse := by
    have := congrArg List.reverse he
    simpa using this
  refine ⟨w, ys.reverse ++ [b], w'.reverse, by rw [he]; simp, hw, fun x hx => hw' x (by simpa using hx), ?_, _, _, rfl, hb⟩
  cases hy : ys.reverse with
  | nil => rw [hy] at he; simp at he; exact ⟨b, [], by simp, hb⟩
  | cons y l => rw [hy] at he; simp at he; exact ⟨y, l ++ [b], by simp, he.1 ▸ ha⟩

/-! ## What a text node is next to -/

/-- What a text node is next to, on one side (sec-whitespace): nothing but white space up to the edge of the
    fragment, an expression tag, a text node (the two were separated by a comment or a node that does not
    render in place), or any other node. -/
inductive Side where
  | edge
  | expr
  | text
  | other
  deriving DecidableEq, Repr

/-- The side that a node is (sec-whitespace). -/
def nside : Node → Side
  | .text _ => .text
  | .expressionTag _ => .expr
  | _ => .other

/-- What a text node is next to on its left, from the nodes before it (markup.whitespace.trim-edges). -/
def before (pre : List Node) : Side :=
  if pre.all wsOnlyN then .edge else (pre.getLast?.map nside).getD .edge

/-- What a text node is next to on its right, from the nodes after it (markup.whitespace.trim-edges). -/
def behind (post : List Node) : Side :=
  if post.all wsOnlyN then .edge else (post.head?.map nside).getD .edge

/-- What the white space `w` at one end of a text becomes (sec-whitespace): nothing at the edge of the fragment
    (markup.whitespace.trim-edges), itself next to an expression tag (markup.whitespace.interior), one U+0020
    next to a node that is neither (markup.whitespace.collapse-between), and at most one U+0020 next to a text
    node. No white space becomes none. -/
def Edge : Side → List Char → List Char → Prop
  | .edge, _, e => e = []
  | .expr, w, e => e = w
  | .text, w, e => (w = [] → e = []) ∧ (e = [] ∨ e = [' '])
  | .other, w, e => e = if w = [] then [] else [' ']

/-- What a text `s` that is white space only becomes (sec-whitespace). -/
def Blank (l r : Side) (s v : List Char) : Prop :=
  if l = .edge ∨ r = .edge then v = []
  else if l = .expr ∧ r = .expr then v = s
  else if l = .text then v = [] ∨ v = [' ']
  else v = if s = [] then [] else [' ']

/-- What a text `s` becomes between the sides `l` and `r` (sec-whitespace): its white space at the start and at
    the end as `Edge` says and everything between them unchanged, or, when it is white space only, `Blank`. -/
def Value (l r : Side) (s v : List Char) : Prop :=
  (∀ w core w', s = w ++ core ++ w' → Ws w → Ws w' → Solid core →
    ∃ e e', v = e ++ core ++ e' ∧ Edge l w e ∧ Edge r w' e') ∧
  (Ws s → Blank l r s v)

/-! ## Step 5 -/

/-- The previous node of step 5 (sec-cleanfragmentnodes) as a side: `none` at the start of the trimmed nodes. -/
def pside : Option Markup.WNode → Side
  | none => .edge
  | some .expr => .expr
  | some (.text _) => .text
  | _ => .other

theorem pside_isExpr (p : Option Markup.WNode) : isExpr p = decide (pside p = .expr) := by
  cases p with
  | none => rfl
  | some w => cases w <;> rfl

theorem pside_text (p : Option Markup.WNode) (h : pside p ≠ .text) : textEndsWs p = false := by
  cases p with
  | none => rfl
  | some w => cases w <;> first | rfl | exact absurd rfl h

theorem fixStart_solid (p : Option Markup.WNode) {w core : List Char} (hw : Ws w) (hc : Solid core) (u : List Char)
    (h0 : pside p = .edge → w = []) :
    ∃ e, fixStart p (w ++ core ++ u) = e ++ core ++ u ∧ Edge (pside p) w e := by
  obtain ⟨⟨a, xs, rfl, ha⟩, _⟩ := hc
  have htr : trimStart (w ++ (a :: xs) ++ u) = (a :: xs) ++ u := by
    rw [List.append_assoc, trimStart_ws hw]; simp [trimStart, ha]
  cases w with
  | nil =>
    refine ⟨[], by simp [fixStart, startsWs, ha], ?_⟩
    cases pside p <;> simp [Edge]
  | cons c w =>
    have hs : startsWs ((c :: w) ++ (a :: xs) ++ u) = true := hw c (List.mem_cons_self ..)
    unfold fixStart
    rw [hs, htr, pside_isExpr]
    cases hp : pside p with
    | edge => exact absurd (h0 hp) (by simp)
    | expr => exact ⟨c :: w, by simp, rfl⟩
    | text =>
      cases ht : textEndsWs p
      · exact ⟨[' '], by simp, by simp [Edge]⟩
      · exact ⟨[], by simp, by simp [Edge]⟩
    | other =>
      rw [pside_text p (by simp [hp])]
      exact ⟨[' '], by simp, by simp [Edge]⟩

theorem fixEnd_solid (n : Option Markup.WNode) {w core : List Char} (hw : Ws w) (hc : Solid core) (u : List Char)
    (h0 : pside n = .edge → w = []) :
    ∃ e, fixEnd n (u ++ core ++ w) = u ++ core ++ e ∧ Edge (pside n) w e := by
  obtain ⟨_, ys, b, rfl, hb⟩ := hc
  have he : u ++ (ys ++ [b]) ++ w = (u ++ ys) ++ b :: w := by simp
  cases w with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · have : endsWs (u ++ (ys ++ [b]) ++ []) = false := by rw [he, endsWs_append]; exact hb
      simp only [fixEnd, this, Bool.not_false, Bool.or_true, ite_true]
    · cases pside n <;> simp [Edge]
  | cons c w =>
    have hs : endsWs (u ++ (ys ++ [b]) ++ c :: w) = true := by
      rw [he, endsWs_append]
      simp only [endsWs]
      exact endsWs_all hw (by simp)
    unfold fixEnd
    rw [hs, he, trimEnd_solid _ hb hw, pside_isExpr]
    cases hp : pside n with
    | edge => exact absurd (h0 hp) (by simp)
    | expr => exact ⟨c :: w, by simp, rfl⟩
    | text => exact ⟨[' '], by simp, by simp [Edge]⟩
    | other => exact ⟨[' '], by simp, by simp [Edge]⟩

/-- The value that step 5 gives to a text node (sec-cleanfragmentnodes) is the one that `Value` describes. -/
theorem fix_value (p n : Option Markup.WNode) (s : List Char) (hl : pside p = .edge → startsWs s = false)
    (hr : pside n = .edge → endsWs s = false) :
    Value (pside p) (pside n) s (fixEnd n (fixStart p s)) := by
  refine ⟨?_, fun hw => ?_⟩
  · rintro w core w' rfl hw hw' hc
    obtain ⟨e, h1, h2⟩ := fixStart_solid p hw hc w' (fun h => by
      have := hl h
      cases w with
      | nil => rfl
      | cons c w => rw [show startsWs ((c :: w) ++ core ++ w') = isWs c from rfl, hw c (List.mem_cons_self ..)] at this; cases this)
    obtain ⟨e', h3, h4⟩ := fixEnd_solid n hw' hc e (fun h => by
      have := hr h
      cases w' with
      | nil => rfl
      | cons c w' =>
        rw [endsWs_append, endsWs_all hw' (by simp)] at this; cases this)
    exact ⟨e, e', by rw [h1, h3], h2, h4⟩
  · unfold Blank
    by_cases h0 : s = []
    · subst h0
      have : fixEnd n (fixStart p []) = [] := by simp [fixEnd, fixStart, startsWs, endsWs]
      rw [this]
      simp
    · have hsw := startsWs_all hw h0
      have hew := endsWs_all hw h0
      have hlt : pside p ≠ .edge := fun h => by rw [hl h] at hsw; cases hsw
      have hrt : pside n ≠ .edge := fun h => by rw [hr h] at hew; cases hew
      have hts : trimStart s = [] := by simpa [trimStart] using trimStart_ws hw []
      have hsp : trimEnd [' '] = [] := by decide
      have hes : endsWs [' '] = true := by decide
      simp only [hlt, hrt, or_self, ite_false, h0]
      unfold fixStart
      rw [hsw, hts]
      simp only [Bool.not_true, Bool.or_false, pside_isExpr]
      by_cases hpe : pside p = .expr
      · simp only [hpe, decide_true, ite_true, true_and]
        unfold fixEnd
        rw [hew, trimEnd_all hw]
        simp only [Bool.not_true, Bool.or_false, pside_isExpr]
        by_cases hne : pside n = .expr <;> simp [hne]
      · simp only [hpe, decide_false, Bool.false_eq_true, ite_false, false_and]
        by_cases hpt : pside p = .text
        · simp only [hpt, ite_true]
          split
          · left; simp [fixEnd, endsWs]
          · right; simp [fixEnd, hes, hsp]
        · simp only [hpt, ite_false, pside_text p hpt, Bool.false_eq_true]
          simp [fixEnd, hes, hsp]

theorem proj_text_iff (n : Node) : isTextN n = true ↔ ∃ s, proj n = .text s := by
  constructor
  · intro h
    cases n with
    | text t => exact ⟨_, rfl⟩
    | _ => simp [isTextN] at h
  · rintro ⟨s, h⟩; exact proj_text_isText n s h

theorem pside_proj (n : Node) : pside (some (proj n)) = nside n := by
  cases n <;> first | rfl | (simp only [proj]; split <;> rfl)

/-- Step 5 (sec-cleanfragmentnodes) on the nodes from `n` on, after the nodes `pre`: what the nodes before `n`
    became does not depend on more than `n`, a node that is not a text node stays where it is, and the previous
    node that step 5 sees at `n` is the last node of `pre`. -/
theorem step5_split (r : Bool) (n : Node) (post : List Node) : ∀ (pre : List Node) (p : Option Markup.WNode),
    ∃ A q, step5N r p (pre ++ n :: post) = A ++ step5N r q (n :: post) ∧
      (pre = [] → A = [] ∧ q = p) ∧
      ∀ pre' m, pre = pre' ++ [m] → pside q = nside m ∧ (isTextN m = false → ∃ A', A = A' ++ [m])
  | [], p => ⟨[], p, rfl, fun _ => ⟨rfl, rfl⟩, fun pre' m h => by cases pre' <;> cases h⟩
  | x :: pre, p => by
    by_cases hx : isTextN x = true
    · obtain ⟨s, hs⟩ := (proj_text_iff x).mp hx
      obtain ⟨A, q, h1, h2, h3⟩ := step5_split r n post pre
        (some (.text (fixEnd ((pre ++ n :: post).head?.map proj) (fixStart p s))))
      refine ⟨(if keepText r (fixEnd ((pre ++ n :: post).head?.map proj) (fixStart p s)) then
          [setText x (fixEnd ((pre ++ n :: post).head?.map proj) (fixStart p s))] else []) ++ A, q, ?_, by simp, ?_⟩
      · rw [List.append_assoc, ← h1]; simp only [List.cons_append, step5N, hs]
      intro pre' m hm
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hm
        obtain ⟨rfl, hp⟩ := hm
        rw [(h2 hp).2]
        refine ⟨?_, fun h => by rw [h] at hx; cases hx⟩
        cases x <;> first | rfl | simp [isTextN] at hx
      | cons y pre' =>
        simp only [List.cons_append, List.cons.injEq] at hm
        obtain ⟨h4, h5⟩ := h3 pre' m hm.2
        refine ⟨h4, fun h => ?_⟩
        obtain ⟨A', rfl⟩ := h5 h
        exact ⟨_ ++ A', by rw [List.append_assoc]⟩
    · have hx : isTextN x = false := by simpa using hx
      have hw : ∀ s, proj x ≠ .text s := fun s h => by rw [proj_text_isText x s h] at hx; cases hx
      obtain ⟨A, q, h1, h2, h3⟩ := step5_split r n post pre (some (proj x))
      have he : step5N r p (x :: (pre ++ n :: post)) = x :: step5N r (some (proj x)) (pre ++ n :: post) := by
        simp only [step5N]
      refine ⟨x :: A, q, by rw [List.cons_append, he, h1]; rfl, by simp, ?_⟩
      intro pre' m hm
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hm
        obtain ⟨rfl, hp⟩ := hm
        rw [(h2 hp).2, (h2 hp).1]
        exact ⟨pside_proj x, fun _ => ⟨[], rfl⟩⟩
      | cons y pre' =>
        simp only [List.cons_append, List.cons.injEq] at hm
        obtain ⟨h4, h5⟩ := h3 pre' m hm.2
        refine ⟨h4, fun h => ?_⟩
        obtain ⟨A', rfl⟩ := h5 h
        exact ⟨x :: A', rfl⟩

theorem step5_other (r : Bool) (p : Option Markup.WNode) {n : Node} (h : isTextN n = false) (post : List Node) :
    ∃ B, step5N r p (n :: post) = n :: B := by
  simp only [step5N]
  cases hp : proj n with
  | text s => rw [proj_text_isText n s hp] at h; cases h
  | _ => exact ⟨_, rfl⟩

/-! ## Step 3 -/

theorem wsOnly_text (t : Text) : wsOnlyN (.text t) = true ↔ Ws t.data.toList := by
  simp [wsOnlyN, proj, wsOnly, Ws]

theorem lead_all {a : List Node} (h : a.all wsOnlyN = true) (b : List Node) : trimLeadN (a ++ b) = trimLeadN b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    unfold trimLeadN at *
    simp only [List.cons_append, List.dropWhile_cons, h.1, ite_true]
    exact this

theorem lead_anchor {a : List Node} (h : a.all wsOnlyN = false) (b : List Node) :
    trimLeadN (a ++ b) = trimLeadN a ++ b := by
  induction a with
  | nil => simp at h
  | cons x a ih =>
    by_cases hx : wsOnlyN x = true
    · have := ih (by simpa [hx] using h)
      unfold trimLeadN at *
      simp only [List.cons_append, List.dropWhile_cons, hx, ite_true]
      exact this
    · unfold trimLeadN
      simp only [List.cons_append, List.dropWhile_cons, hx, Bool.false_eq_true, ite_false]
      cases proj x <;> rfl

theorem nside_setText (n : Node) (s : List Char) : nside (setText n s) = nside n := by cases n <;> rfl

theorem lead_last {a : List Node} {m : Node} (h : (a ++ [m]).all wsOnlyN = false) :
    ∃ a' m', trimLeadN (a ++ [m]) = a' ++ [m'] ∧ nside m' = nside m ∧ (isTextN m = false → m' = m) := by
  by_cases ha : a.all wsOnlyN = true
  · rw [lead_all ha]
    have hm : wsOnlyN m = false := by simpa [ha] using h
    unfold trimLeadN
    simp only [List.dropWhile_cons, hm, Bool.false_eq_true, ite_false]
    cases hp : proj m with
    | text s =>
      exact ⟨[], _, rfl, nside_setText _ _, fun h => by rw [proj_text_isText m s hp] at h; cases h⟩
    | _ => exact ⟨[], m, rfl, rfl, fun _ => rfl⟩
  · rw [lead_anchor (by simpa using ha)]
    exact ⟨_, m, rfl, rfl, fun _ => rfl⟩

theorem trail_all {b : List Node} (h : b.all wsOnlyN = true) : trimTrailN b = [] := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [trimTrailN, ih h.2, h.1]

theorem trail_ne {b : List Node} (h : b.all wsOnlyN = false) : trimTrailN b ≠ [] := by
  induction b with
  | nil => simp at h
  | cons x b ih =>
    unfold trimTrailN
    split
    · rename_i h0
      have hb : b.all wsOnlyN = true := by
        cases e : b.all wsOnlyN
        · exact absurd h0 (ih e)
        · rfl
      have hx : wsOnlyN x = false := by simpa [hb] using h
      simp only [hx, Bool.false_eq_true, ite_false]
      split <;> simp
    · simp

theorem trail_anchor {b : List Node} (h : b.all wsOnlyN = false) (a : List Node) :
    trimTrailN (a ++ b) = a ++ trimTrailN b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, trimTrailN, ih]
    rw [ite_eq_right (by simp [trail_ne h])]

theorem trail_head {b : List Node} {m : Node} (h : (m :: b).all wsOnlyN = false) :
    ∃ m' b', trimTrailN (m :: b) = m' :: b' ∧ nside m' = nside m ∧ (isTextN m = false → m' = m) := by
  unfold trimTrailN
  split
  · rename_i h0
    have hb : b.all wsOnlyN = true := by
      cases e : b.all wsOnlyN
      · exact absurd h0 (trail_ne e)
      · rfl
    have hm : wsOnlyN m = false := by simpa [hb] using h
    simp only [hm, Bool.false_eq_true, ite_false]
    cases hp : proj m with
    | text s =>
      exact ⟨_, [], rfl, nside_setText _ _, fun h => by rw [proj_text_isText m s hp] at h; cases h⟩
    | _ => exact ⟨m, [], rfl, rfl, fun _ => rfl⟩
  · exact ⟨m, _, rfl, rfl, fun _ => rfl⟩

theorem trail_text {a b : List Node} (hb : b.all wsOnlyN = true) {t : Text} (ht : ¬ Ws t.data.toList) :
    trimTrailN (a ++ .text t :: b) = a ++ [setText (.text t) (trimEnd t.data.toList)] := by
  have hw : wsOnlyN (.text t) = false := by
    cases e : wsOnlyN (.text t)
    · rfl
    · exact absurd ((wsOnly_text t).mp e) ht
  rw [trail_anchor (by simp [hw])]
  simp [trimTrailN, trail_all hb, hw, proj]

theorem lead_text {a : List Node} (ha : a.all wsOnlyN = true) {t : Text} (ht : ¬ Ws t.data.toList) (b : List Node) :
    trimLeadN (a ++ .text t :: b) = setText (.text t) (trimStart t.data.toList) :: b := by
  have hw : wsOnlyN (.text t) = false := by
    cases e : wsOnlyN (.text t)
    · rfl
    · exact absurd ((wsOnly_text t).mp e) ht
  rw [lead_all ha]
  simp [trimLeadN, hw, proj]

theorem trimStart_solid {w core : List Char} (hw : Ws w) (hc : Solid core) (u : List Char) :
    trimStart (w ++ core ++ u) = core ++ u := by
  obtain ⟨⟨a, xs, rfl, ha⟩, _⟩ := hc
  rw [List.append_assoc, trimStart_ws hw]; simp [trimStart, ha]

theorem trimEnd_core {w core : List Char} (hw : Ws w) (hc : Solid core) (u : List Char) :
    trimEnd (u ++ core ++ w) = u ++ core := by
  obtain ⟨_, ys, b, rfl, hb⟩ := hc
  rw [show u ++ (ys ++ [b]) ++ w = (u ++ ys) ++ b :: w by simp, trimEnd_solid _ hb hw]; simp

theorem solid_not_ws {core : List Char} (h : Solid core) : ¬ Ws core := by
  obtain ⟨⟨a, xs, rfl, ha⟩, _⟩ := h
  intro hw; rw [hw a (List.mem_cons_self ..)] at ha; cases ha

theorem solid_ws {w core w' : List Char} (h : Solid core) : ¬ Ws (w ++ core ++ w') := fun hw =>
  solid_not_ws h (fun c hc => hw c (by simp [hc]))

theorem split_unique {w core w' v dore v' : List Char} (h : w ++ core ++ w' = v ++ dore ++ v') (hw : Ws w) (hw' : Ws w')
    (hv : Ws v) (hv' : Ws v') (hc : Solid core) (hd : Solid dore) : w = v ∧ core = dore ∧ w' = v' := by
  have h1 : core ++ w' = dore ++ v' := by rw [← trimStart_solid hw hc, h, trimStart_solid hv hd]
  have h2 : core = dore := by
    have a := trimEnd_core hw' hc []
    have b := trimEnd_core hv' hd []
    simp only [List.nil_append] at a b
    rw [← a, h1, b]
  subst h2
  have h3 := List.append_cancel_left h1
  subst h3
  exact ⟨List.append_cancel_right (List.append_cancel_right h), rfl, rfl⟩

/-! ## The value of every text node -/

/-- A text whose parts are given (`split_unique`: they are the only ones) has the value `Value` when it has it for
    these parts. -/
theorem value_of {l r : Side} {w core w' v : List Char} (hw : Ws w) (hw' : Ws w') (hc : Solid core)
    (h : ∃ e e', v = e ++ core ++ e' ∧ Edge l w e ∧ Edge r w' e') : Value l r (w ++ core ++ w') v := by
  refine ⟨fun x dore x' he hx hx' hd => ?_, fun hs => absurd hs (solid_ws hc)⟩
  obtain ⟨rfl, rfl, rfl⟩ := split_unique he hw hw' hx hx' hc hd
  exact h

theorem pside_none : pside none = .edge := rfl

theorem all_getLast {l : List Node} (h : l.all wsOnlyN = false) : ∃ a m, l = a ++ [m] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨a, m, rfl⟩
  · simp at h
  · exact ⟨a, m, by simp⟩

theorem before_last {a : List Node} {m : Node} (h : (a ++ [m]).all wsOnlyN = false) : before (a ++ [m]) = nside m := by
  unfold before; rw [ite_eq_right (by simp [h])]; simp

theorem behind_head {b : List Node} {m : Node} (h : (m :: b).all wsOnlyN = false) : behind (m :: b) = nside m := by
  unfold behind; rw [ite_eq_right (by simp [h])]; simp

/-- **The value of every text node of a fragment whose white space is not preserved**
    (sec-cleanfragmentnodes). For the text node `t` at any position among the nodes that step 1 keeps: after
    white space processing its value `v` is as `Value` says between what it is next to; it is not in the result
    exactly when `v` is empty or a single U+0020 that is removable; and a node next to it that is not a text node
    is still next to it. -/
theorem clean_text (c : Markup.WCtx) (hp : c.preserved = false) (ns pre post : List Node) (t : Text)
    (h : step1N c ns = pre ++ .text t :: post) :
    ∃ A B v, cleanN c ns = A ++ (if keepText c.removable v then [setText (.text t) v] else []) ++ B ∧
      Value (before pre) (behind post) t.data.toList v ∧
      (∀ a m, pre = a ++ [m] → isTextN m = false → ∃ A', A = A' ++ [m]) ∧
      (∀ m b, post = m :: b → isTextN m = false → ∃ B', B = m :: B') := by
  have hk0 : ∀ r, keepText r [] = false := by intro r; simp [keepText]
  -- what step 5 makes of the text node with the value `x`, after `pre1` and before `post1`
  have core : ∀ (pre1 post1 : List Node) (x : List Char),
      cleanN c ns = step5N c.removable none (pre1 ++ setText (.text t) x :: post1) →
      ∃ A B q, cleanN c ns =
          A ++ (if keepText c.removable (fixEnd (post1.head?.map proj) (fixStart q x)) then
            [setText (.text t) (fixEnd (post1.head?.map proj) (fixStart q x))] else []) ++ B ∧
        (pre1 = [] → q = none) ∧
        (∀ a m, pre1 = a ++ [m] → pside q = nside m ∧ (isTextN m = false → ∃ A', A = A' ++ [m])) ∧
        (∀ m b, post1 = m :: b → isTextN m = false → ∃ B', B = m :: B') := by
    intro pre1 post1 x he
    obtain ⟨A, q, h1, h2, h3⟩ := step5_split c.removable (setText (.text t) x) post1 pre1 none
    refine ⟨A, step5N c.removable (some (.text (fixEnd (post1.head?.map proj) (fixStart q x)))) post1, q, ?_,
      fun h => (h2 h).2, h3, fun m b hb hm => ?_⟩
    · rw [he, h1, List.append_assoc]
      congr 1
      simp [step5N, setText, proj]
    · subst hb; exact step5_other _ _ hm b
  have hcl : cleanN c ns = step5N c.removable none (trimTrailN (trimLeadN (pre ++ .text t :: post))) := by
    unfold cleanN; rw [ite_eq_right (by simp [hp]), h]
  have hnt : ∀ {m : Node}, isTextN m = false → wsOnlyN m = false := by
    intro m hm
    cases e : wsOnlyN m
    · rfl
    · rw [wsOnly_isText m e] at hm; cases hm
  have hself : setText (.text t) t.data.toList = .text t := by simp [setText]
  -- the nodes before and after the text node, once trimmed
  have psideP := pside_proj
  by_cases hw : Ws t.data.toList
  · -- the text node is white space only
    by_cases hpre : pre.all wsOnlyN = true
    · -- it is at the start: it is removed
      have hb : before pre = .edge := by simp [before, hpre]
      refine ⟨[], cleanN c ns, [], by simp [hk0], ?_, ?_, ?_⟩
      · exact ⟨fun w core w' he _ _ hc => absurd (he ▸ hw) (solid_ws hc), fun _ => by simp [Blank, hb]⟩
      · intro a m ha hm
        subst ha
        simp [hnt hm] at hpre
      · intro m b hm hmt
        subst hm
        have hd : trimLeadN (pre ++ .text t :: m :: b) = m :: b := by
          rw [show pre ++ Node.text t :: m :: b = (pre ++ [.text t]) ++ m :: b by simp,
            lead_all (by simp only [List.all_append, hpre, List.all_cons, (wsOnly_text t).mpr hw, List.all_nil, Bool.and_self])]
          have hw := hnt hmt
          unfold trimLeadN
          simp only [List.dropWhile_cons, hw, Bool.false_eq_true, ite_false]
          cases hp : proj m with
          | text s => rw [proj_text_isText m s hp] at hmt; cases hmt
          | _ => rfl
        obtain ⟨m', b', h1, -, h3⟩ := trail_head (b := b) (m := m) (by simp [hnt hmt])
        rw [hcl, hd, h1, h3 hmt]
        exact step5_other _ _ hmt _
    · have hpre : pre.all wsOnlyN = false := by simpa using hpre
      obtain ⟨a, m, rfl⟩ := all_getLast hpre
      obtain ⟨a', m', h1, h2, h3⟩ := lead_last hpre
      by_cases hpost : post.all wsOnlyN = true
      · -- it is at the end: it is removed
        have hb : behind post = .edge := by simp [behind, hpost]
        refine ⟨cleanN c ns, [], [], by simp [hk0], ?_, ?_, ?_⟩
        · exact ⟨fun w core w' he _ _ hc => absurd (he ▸ hw) (solid_ws hc), fun _ => by simp [Blank, hb]⟩
        · intro a1 m1 he hm
          obtain ⟨-, he⟩ := List.append_inj' he rfl
          cases he
          rw [hcl, lead_anchor hpre, h1, h3 hm, List.append_assoc]
          have ht : trimTrailN (a' ++ [m] ++ .text t :: post) = a' ++ [m] := by
            rw [List.append_assoc, trail_anchor (by simp [hnt hm])]
            have : trimTrailN (.text t :: post) = [] :=
              trail_all (by simp only [List.all_cons, (wsOnly_text t).mpr hw, hpost, Bool.and_self])
            simp only [List.singleton_append]
            unfold trimTrailN
            rw [this]
            simp only [ite_true, hnt hm, Bool.false_eq_true, ite_false]
            cases hp : proj m with
            | text s => rw [proj_text_isText m s hp] at hm; cases hm
            | _ => rfl
          rw [← List.append_assoc, ht]
          obtain ⟨A, q, h4, -, -⟩ := step5_split c.removable m [] a' none
          obtain ⟨B, h5⟩ := step5_other c.removable q hm []
          have h6 : B = [] := by
            have := step5N.eq_2 c.removable q m []
            rw [h5] at this
            cases hp : proj m with
            | text s => rw [proj_text_isText m s hp] at hm; cases hm
            | _ => simpa [hp, step5N] using this
          exact ⟨A, by rw [h4, h5, h6]⟩
        · intro m1 b he hm; subst he; simp [hnt hm] at hpost
      · -- it is between two nodes: step 5 decides
        have hpost : post.all wsOnlyN = false := by simpa using hpost
        obtain ⟨n, b, rfl⟩ : ∃ n b, post = n :: b := by
          cases post with
          | nil => simp at hpost
          | cons n b => exact ⟨n, b, rfl⟩
        obtain ⟨n', b', h4, h5, h6⟩ := trail_head hpost
        have he : cleanN c ns = step5N c.removable none ((a' ++ [m']) ++ setText (.text t) t.data.toList :: n' :: b') := by
          rw [hcl, lead_anchor hpre, h1, hself,
            show (a' ++ [m']) ++ Node.text t :: n :: b = (a' ++ [m'] ++ [.text t]) ++ n :: b by simp,
            trail_anchor hpost, h4]
          simp
        obtain ⟨A, B, q, g1, -, g3, g4⟩ := core _ _ _ he
        obtain ⟨g5, g6⟩ := g3 a' m' rfl
        refine ⟨A, B, _, g1, ?_, ?_, ?_⟩
        · rw [before_last hpre, behind_head hpost, ← h2, ← g5, ← h5, ← psideP n']
          refine fix_value q _ _ (fun e => ?_) (fun e => ?_)
          · rw [g5] at e; cases m' <;> cases e
          · replace e : pside (some (proj n')) = .edge := e
            rw [psideP] at e
            cases n' <;> cases e
        · intro a1 m1 he hm
          obtain ⟨-, he⟩ := List.append_inj' he rfl
          cases he
          have := h3 hm; subst this
          exact g6 hm
        · intro m1 b1 he hm
          cases he
          have := h6 hm; subst this
          exact g4 _ _ rfl hm
  · -- the text node has another code point: `x` is its value after step 3
    obtain ⟨w, co, w', hs, hw1, hw2, hc⟩ := split_exists hw
    -- the nodes before it and the start of its value
    obtain ⟨pre1, w1, hl, hl0, hl1, hl2⟩ : ∃ pre1 w1, trimLeadN (pre ++ .text t :: post) =
          pre1 ++ setText (.text t) (w1 ++ co ++ w') :: post ∧ Ws w1 ∧
        ((pre1 = [] ∧ w1 = [] ∧ before pre = .edge) ∨
          (w1 = w ∧ ∃ a m, pre1 = a ++ [m] ∧ before pre = nside m)) ∧
        (∀ a m, pre = a ++ [m] → isTextN m = false → ∃ a', pre1 = a' ++ [m]) := by
      by_cases hpre : pre.all wsOnlyN = true
      · refine ⟨[], [], ?_, (fun _ h => by cases h), .inl ⟨rfl, rfl, by simp [before, hpre]⟩, ?_⟩
        · rw [lead_text hpre hw, hs, trimStart_solid hw1 hc]; rfl
        · intro a m he hm; subst he; simp [hnt hm] at hpre
      · have hpre : pre.all wsOnlyN = false := by simpa using hpre
        obtain ⟨a, m, rfl⟩ := all_getLast hpre
        obtain ⟨a', m', h1, h2, h3⟩ := lead_last hpre
        refine ⟨a' ++ [m'], w, ?_, hw1, .inr ⟨rfl, a', m', rfl, by rw [before_last hpre, h2]⟩, ?_⟩
        · rw [lead_anchor hpre, h1, ← hs, hself]
        · intro a1 m1 he hm
          obtain ⟨-, he⟩ := List.append_inj' he rfl
          cases he
          exact ⟨a', by rw [h3 hm]⟩
    obtain ⟨post1, w2, hr, hr0, hr1, hr2⟩ : ∃ post1 w2, trimTrailN (pre1 ++ setText (.text t) (w1 ++ co ++ w') :: post) =
          pre1 ++ setText (.text t) (w1 ++ co ++ w2) :: post1 ∧ Ws w2 ∧
        ((post1 = [] ∧ w2 = [] ∧ behind post = .edge) ∨
          (w2 = w' ∧ ∃ m b, post1 = m :: b ∧ behind post = nside m)) ∧
        (∀ m b, post = m :: b → isTextN m = false → ∃ b', post1 = m :: b') := by
      by_cases hpost : post.all wsOnlyN = true
      · refine ⟨[], [], ?_, (fun _ h => by cases h), .inl ⟨rfl, rfl, by simp [behind, hpost]⟩, ?_⟩
        · have := trail_text (a := pre1) hpost (t := { t with data := String.ofList (w1 ++ co ++ w') })
            (by simpa using solid_ws (w := w1) (w' := w') hc)
          simp only [String.toList_ofList] at this
          rw [trimEnd_core hw2 hc] at this
          simpa [setText] using this
        · intro m b he hm; subst he; simp [hnt hm] at hpost
      · have hpost : post.all wsOnlyN = false := by simpa using hpost
        obtain ⟨n, b, rfl⟩ : ∃ n b, post = n :: b := by
          cases post with
          | nil => simp at hpost
          | cons n b => exact ⟨n, b, rfl⟩
        obtain ⟨n', b', h4, h5, h6⟩ := trail_head hpost
        refine ⟨n' :: b', w', ?_, hw2, .inr ⟨rfl, n', b', rfl, by rw [behind_head hpost, h5]⟩, ?_⟩
        · rw [show pre1 ++ setText (.text t) (w1 ++ co ++ w') :: n :: b =
              (pre1 ++ [setText (.text t) (w1 ++ co ++ w')]) ++ n :: b by simp, trail_anchor hpost, h4]
          simp
        · intro m1 b1 he hm; cases he; exact ⟨b', by rw [h6 hm]⟩
    obtain ⟨A, B, q, g1, g2, g3, g4⟩ := core pre1 post1 (w1 ++ co ++ w2) (by rw [hcl, hl, hr])
    refine ⟨A, B, _, g1, ?_, ?_, ?_⟩
    · -- the sides of step 5 are those of the fragment, or an edge with no white space left
      have hv := fix_value q (post1.head?.map proj) (w1 ++ co ++ w2)
        (fun e => by
          rcases hl1 with ⟨-, rfl, -⟩ | ⟨-, a, m, h1, -⟩
          · obtain ⟨⟨a, xs, rfl, ha⟩, _⟩ := hc; exact ha
          · rw [(g3 a m h1).1] at e; cases m <;> cases e)
        (fun e => by
          rcases hr1 with ⟨-, rfl, -⟩ | ⟨-, m, b, rfl, -⟩
          · obtain ⟨_, ys, b, rfl, hb⟩ := hc
            rw [show w1 ++ (ys ++ [b]) ++ [] = (w1 ++ ys) ++ b :: [] by simp, endsWs_append]; exact hb
          · replace e : pside (some (proj m)) = .edge := e
            rw [psideP] at e
            cases m <;> cases e)
      obtain ⟨e, e', h1, h2, h3⟩ := hv.1 w1 co w2 rfl hl0 hr0 hc
      rw [hs]
      refine value_of hw1 hw2 hc ⟨e, e', h1, ?_, ?_⟩
      · rcases hl1 with ⟨h4, h5, h6⟩ | ⟨h4, a, m, h5, h6⟩
        · rw [h6]; subst h5
          rw [g2 h4] at h2; exact h2
        · rw [h6, ← (g3 a m h5).1, ← h4]; exact h2
      · rcases hr1 with ⟨h4, h5, h6⟩ | ⟨h4, m, b, h5, h6⟩
        · rw [h6]; subst h4; exact h3
        · subst h5
          rw [h6, ← psideP m, ← h4]; exact h3
    · intro a m he hm
      obtain ⟨a', h1⟩ := hl2 a m he hm
      exact (g3 a' m h1).2 hm
    · intro m b he hm
      obtain ⟨b', h1⟩ := hr2 m b he hm
      exact g4 m b' h1 hm

/-! ## The edges of a fragment -/

theorem trail_end (r : Bool) : ∀ (ns : List Node) (p : Option Markup.WNode) (A : List Node) (t : Text),
    step5N r p (trimTrailN ns) = A ++ [.text t] → ∃ xs x, t.data.toList = xs ++ [x] ∧ isWs x = false := by
  intro ns p A t h
  -- the last node of the trimmed nodes
  rcases List.eq_nil_or_concat (trimTrailN ns) with he | ⟨T, n, he⟩
  · rw [he] at h; simp [step5N] at h
  rw [List.concat_eq_append] at he
  have hlast : ∀ s, proj n = .text s → ∃ ys b, s = ys ++ [b] ∧ isWs b = false := by
    clear h
    induction ns generalizing T with
    | nil => simp [trimTrailN] at he
    | cons x ns ih =>
      unfold trimTrailN at he
      split at he
      · split at he
        · simp at he
        · rename_i hw
          intro s hs
          cases hp : proj x with
          | text s0 =>
            rw [hp] at he
            have he : T = [] ∧ setText x (trimEnd s0) = n := by
              cases T with
              | nil => simpa using he
              | cons y T => simp at he
            obtain ⟨-, rfl⟩ := he
            rw [proj_setText x s0 _ hp] at hs
            cases hs
            have hnw : ¬ Ws s0 := fun h => hw (by simp only [wsOnlyN, hp, wsOnly]; exact ws_all.mpr h)
            obtain ⟨w, co, w', rfl, hw1, hw2, hc⟩ := split_exists hnw
            rw [trimEnd_core hw2 hc]
            obtain ⟨_, ys, b, rfl, hb⟩ := hc
            exact ⟨w ++ ys, b, by simp, hb⟩
          | _ =>
            rw [hp] at he
            have he : T = [] ∧ x = n := by
              cases T with
              | nil => simpa using he
              | cons y T => simp at he
            obtain ⟨-, rfl⟩ := he
            rw [hp] at hs; cases hs
      · cases T with
        | nil =>
          rename_i h0
          simp only [List.nil_append, List.cons.injEq] at he
          exact absurd he.2 h0
        | cons y T =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact ih T he.2
  rw [he] at h
  obtain ⟨A1, q, h1, -, -⟩ := step5_split r n [] T p
  rw [h1] at h
  by_cases hn : isTextN n = true
  · obtain ⟨s, hs⟩ := (proj_text_iff n).mp hn
    obtain ⟨ys, b, rfl, hb⟩ := hlast s hs
    have hx : ∃ zs, fixStart q (ys ++ [b]) = zs ++ [b] := by
      unfold fixStart
      split
      · exact ⟨ys, rfl⟩
      · rename_i hcond
        clear hcond
        have : ∃ zs, trimStart (ys ++ [b]) = zs ++ [b] := by
          clear h hlast hs he h1
          induction ys with
          | nil => exact ⟨[], by simp [trimStart, hb]⟩
          | cons y ys ih =>
            unfold trimStart at *
            simp only [List.cons_append, List.dropWhile_cons]
            split
            · exact ih
            · exact ⟨y :: ys, rfl⟩
        obtain ⟨zs, hz⟩ := this
        rw [hz]
        split
        · exact ⟨zs, rfl⟩
        · exact ⟨' ' :: zs, rfl⟩
    obtain ⟨zs, hz⟩ := hx
    have hf : fixEnd none (zs ++ [b]) = zs ++ [b] := by
      have : endsWs (zs ++ [b]) = false := by rw [endsWs_append]; exact hb
      simp [fixEnd, this]
    have hk : keepText r (zs ++ [b]) = true := by
      simp only [keepText, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_imp]
      refine ⟨by simp, fun _ => ?_⟩
      apply beq_eq_false_iff_ne.mpr
      intro e
      have : endsWs (zs ++ [b]) = true := by rw [e]; decide
      rw [endsWs_append] at this
      rw [show endsWs [b] = isWs b from rfl, hb] at this; cases this
    simp only [step5N, hs, List.head?_nil, Option.map_none, hz, hf, hk, ite_true, List.append_nil] at h
    obtain ⟨-, h⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨t0, rfl, -⟩ := proj_text n _ hs
    simp only [setText, Node.text.injEq] at h
    subst h
    exact ⟨zs, b, by simp, hb⟩
  · have hn : isTextN n = false := by simpa using hn
    have : step5N r q [n] = [n] := by
      simp only [step5N]
      cases hp : proj n with
      | text s => rw [proj_text_isText n s hp] at hn; cases hn
      | _ => rfl
    rw [this] at h
    obtain ⟨-, h⟩ := List.append_inj' h rfl
    cases h; cases hn

/-- **The end of every fragment is trimmed** (markup.whitespace.trim-edges), the mirror of `Unify.cleanN_head`: the last
    node of the result, if it is a text node, ends with a code point that is not white space. -/
theorem clean_last (c : Markup.WCtx) (hp : c.preserved = false) (ns : List Node) (A : List Node) (t : Text)
    (h : cleanN c ns = A ++ [.text t]) : ∃ xs x, t.data.toList = xs ++ [x] ∧ isWs x = false := by
  unfold cleanN at h
  rw [ite_eq_right (by simp [hp])] at h
  exact trail_end _ _ _ _ _ h

/-! ## Preserved white space -/

/-- A node of a list as step 1 sees it (sec-cleanfragmentnodes step 1): kept, unless it is a comment that is not
    preserved or a node that does not render in place. -/
theorem step1_text (c : Markup.WCtx) (ns : List Node) :
    (step1N c ns).filter isTextN = ns.filter isTextN := by
  unfold step1N
  rw [List.filter_filter]
  apply List.filter_congr
  intro n _
  cases n <;> simp [isTextN, proj]

/-- **Preserved white space is not changed** (markup.whitespace.pre, markup.whitespace.preserve-option): when the first
    node that step 1 keeps is not a text node of a `pre` or `textarea` element that starts with a line feed, the
    result is the nodes that step 1 keeps: every text node with the value that it has in the source text. -/
theorem clean_preserved (c : Markup.WCtx) (hp : c.preserved = true) (ns : List Node)
    (h : ∀ t rest, step1N c ns = .text t :: rest → c.parentPre = false ∨ startsNl t.data.toList = false) :
    cleanN c ns = step1N c ns := by
  unfold cleanN
  rw [ite_eq_left hp]
  cases hs : step1N c ns with
  | nil => rfl
  | cons n rest =>
    simp only [step7N]
    cases n with
    | text t => rcases h t rest hs with h | h <;> simp [proj, h]
    | _ => rename_i x; cases e : proj _ <;> first | rfl | (simp only [proj] at e; first | cases e | (split at e <;> cases e))

/-- **The line feed at the start of `pre` and `textarea`** (markup.whitespace.pre-newline): when the first node that step 1
    keeps is a text node whose value is a line feed, optionally preceded by U+000D, and `s`, the result has `s` in its
    place, or no text node when `s` is empty; the other nodes are unchanged. -/
theorem clean_newline (c : Markup.WCtx) (hp : c.preserved = true) (hpre : c.parentPre = true) (ns : List Node) (t : Text)
    (rest : List Node) (lf s : List Char) (hlf : lf = ['\n'] ∨ lf = ['\r', '\n']) (hs : t.data.toList = lf ++ s)
    (h : step1N c ns = .text t :: rest) :
    cleanN c ns = (if s = [] then [] else [setText (.text t) s]) ++ rest := by
  unfold cleanN
  rw [ite_eq_left hp, h]
  have h1 : startsNl (lf ++ s) = true := by rcases hlf with rfl | rfl <;> rfl
  have h2 : stripNl (lf ++ s) = s := by rcases hlf with rfl | rfl <;> rfl
  simp only [step7N, proj, hs, hpre, h1, h2, Bool.and_self, ite_true]
  split <;> rfl

end SvelteRender.Pkg02Markup12
