/-
  Annex D.8 (SvelteStyle): with step 2.a.i of PossibleElementSiblings as corrected for `slot`
  attributes and the same correction in step 4.b of NestedSiblings (`possibleSiblingsS`,
  `IntegAnalysis.lean`), the search over-approximates the preceding siblings of every element
  instance of every render of `RendI` (`IntegRender.lean`): templates with `slot` attributes
  anywhere, `{@html ...}` tags, and components that render their own markup around their
  children, at most once (sec-possibleelementsiblings, css.analysis.sibling). The proof follows
  that of `ExtZeroSiblings.lean`; the elements that are not element instances (the markup of
  components and the content of `{@html ...}`) are neither found nor required.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegRender

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## The scans of NestedSiblings on a render target -/

/-- The backward scan of step 4.b of NestedSiblings (sec-possibleelementsiblings) that
    corresponds to a render target. -/
def scanTS (adj : Bool) : RTarget → List Entry × Bool
  | .node c m => scanOneS .bwd adj c m
  | .frag o fi c j ns => scanBwdS .bwd adj o fi c j ns
  | .iter c n b => scanBwdS .bwd adj n 0 c 0 b

theorem scanOneS_el (adj : Bool) (c : List TFrame) (id : Nat) (tag : String) (as : List Attr)
    (k : List Node) :
    scanOneS .bwd adj c (.el id tag as k) =
      if slotSkip c as then ([(.el ⟨.el id tag as k, c⟩, false)], false)
      else ([(.el ⟨.el id tag as k, c⟩, true)], adj) := by
  rw [scanOneS]

theorem scanOneS_dyn (adj : Bool) (c : List TFrame) (id : Nat) (rt : Option String)
    (as : List Attr) (k : List Node) :
    scanOneS .bwd adj c (.dyn id rt as k) = ([(.el ⟨.dyn id rt as k, c⟩, false)], false) := by
  rw [scanOneS]

theorem scanOneS_cond (adj : Bool) (c : List TFrame) (fs : List (Option (List Node))) (pk : Nat) :
    scanOneS .bwd adj c (.cond fs pk) =
      ((if (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).2 then (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).1
        else allProbably (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).1),
       adj && hasDef (if (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).2 then (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).1
        else allProbably (nestedFragsS .bwd adj (.cond fs pk) c 0 fs).1)) := by
  rw [scanOneS]

theorem scanOneS_each (adj : Bool) (c : List TFrame) (b : List Node) (a : Option (List Node)) (pk : Nat) :
    scanOneS .bwd adj c (.each b a pk) =
      ((if hasDef (scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 && (nestedOptS .bwd adj (.each b a pk) c 1 a).2
        then (scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptS .bwd adj (.each b a pk) c 1 a).1
        else allProbably ((scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptS .bwd adj (.each b a pk) c 1 a).1)),
       adj && hasDef (if hasDef (scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 && (nestedOptS .bwd adj (.each b a pk) c 1 a).2
        then (scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptS .bwd adj (.each b a pk) c 1 a).1
        else allProbably ((scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptS .bwd adj (.each b a pk) c 1 a).1))) := by
  rw [scanOneS]

theorem scanOneS_comp (adj : Bool) (c : List TFrame) (k : List Node) :
    scanOneS .bwd adj c (.comp k) =
      ((.comp, false) :: allProbably (scanBwdS .bwd adj (.comp k) 0 c 0 k).1, false) := by
  rw [scanOneS]

theorem scanOneS_text (adj : Bool) (c : List TFrame) : scanOneS .bwd adj c .text = ([], false) := by
  rw [scanOneS] <;> simp

theorem scanOneS_html (adj : Bool) (c : List TFrame) : scanOneS .bwd adj c .html = ([(.comp, false)], false) := by
  rw [scanOneS] <;> simp

theorem scanBwdS_nil (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    scanBwdS .bwd adj o fi c j [] = ([], false) := by
  rw [scanBwdS]

theorem scanBwdS_cons (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (j : Nat) (m : Node)
    (ms : List Node) :
    scanBwdS .bwd adj o fi c j (m :: ms) =
      (if (scanBwdS .bwd adj o fi c (j + 1) ms).2 then ((scanBwdS .bwd adj o fi c (j + 1) ms).1, true)
       else ((scanBwdS .bwd adj o fi c (j + 1) ms).1 ++ (scanOneS .bwd adj (⟨o, fi, j⟩ :: c) m).1,
         (scanOneS .bwd adj (⟨o, fi, j⟩ :: c) m).2)) := by
  rw [scanBwdS]

theorem nestedOptS_none (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    nestedOptS .bwd adj n c i none = ([], false) := by
  rw [nestedOptS]

theorem nestedOptS_some (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) (f : List Node) :
    nestedOptS .bwd adj n c i (some f) =
      ((scanBwdS .bwd adj n i c 0 f).1, hasDef (scanBwdS .bwd adj n i c 0 f).1) := by
  rw [nestedOptS]

theorem nestedFragsS_cons (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) (f : Option (List Node))
    (fs : List (Option (List Node))) :
    nestedFragsS .bwd adj n c i (f :: fs) =
      ((nestedOptS .bwd adj n c i f).1 ++ (nestedFragsS .bwd adj n c (i + 1) fs).1,
       (nestedOptS .bwd adj n c i f).2 && (nestedFragsS .bwd adj n c (i + 1) fs).2) := by
  rw [nestedFragsS]

theorem nestedFragsS_none (adj : Bool) (n : Node) (c : List TFrame) :
    ∀ (fs : List (Option (List Node))) (i : Nat), none ∈ fs → (nestedFragsS .bwd adj n c i fs).2 = false
  | [], _, h => by simp at h
  | f :: fs, i, h => by
    rw [nestedFragsS_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [nestedOptS_none]
    · simp [nestedFragsS_none adj n c fs (i + 1) h]

theorem nestedFragsS_get (adj : Bool) (n : Node) (c : List TFrame) :
    ∀ (fs : List (Option (List Node))) (i k : Nat) (f : List Node), fs[k]? = some (some f) →
      ((nestedFragsS .bwd adj n c i fs).2 = true → hasDef (scanBwdS .bwd adj n (i + k) c 0 f).1 = true) ∧
      ∀ x, x ∈ (scanBwdS .bwd adj n (i + k) c 0 f).1 → x ∈ (nestedFragsS .bwd adj n c i fs).1
  | [], _, _, _, h => by simp at h
  | g :: fs, i, k, f, h => by
    rw [nestedFragsS_cons]
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [nestedOptS_some, Nat.add_zero, Bool.and_eq_true, List.mem_append]
      exact ⟨fun h => h.1, fun x hx => Or.inl hx⟩
    · simp only [List.getElem?_cons_succ] at h
      have ih := nestedFragsS_get adj n c fs (i + 1) k f h
      rw [show i + 1 + k = i + (k + 1) by omega] at ih
      simp only [Bool.and_eq_true, List.mem_append]
      exact ⟨fun h => ih.1 h.2, fun x hx => Or.inr (ih.2 x hx)⟩

theorem scanOneS_stop_def (adj : Bool) (c : List TFrame) (m : Node) :
    (scanOneS .bwd adj c m).2 = true → hasDef (scanOneS .bwd adj c m).1 = true := by
  cases m with
  | el => rw [scanOneS_el]; split <;> simp [hasDef]
  | dyn => rw [scanOneS_dyn]; simp
  | cond fs pk => rw [scanOneS_cond]; simp only [Bool.and_eq_true]; exact fun h => h.2
  | each b a pk => rw [scanOneS_each]; simp only [Bool.and_eq_true]; exact fun h => h.2
  | comp k => rw [scanOneS_comp]; simp
  | html => rw [scanOneS_html]; simp
  | text => rw [scanOneS_text]; simp
  | root k => rw [scanOneS] <;> simp

theorem scanBwdS_stop_def (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ns : List Node) (j : Nat), (scanBwdS .bwd adj o fi c j ns).2 = true →
      hasDef (scanBwdS .bwd adj o fi c j ns).1 = true
  | [], j => by simp [scanBwdS_nil]
  | m :: ms, j => by
    rw [scanBwdS_cons]
    have ih := scanBwdS_stop_def adj o fi c ms (j + 1)
    split
    · rename_i h; simp only; exact fun _ => ih h
    · simp only [hasDef_append]
      intro h
      simp [scanOneS_stop_def adj _ m h]

theorem scanOneS_nostop (c : List TFrame) (m : Node) : (scanOneS .bwd false c m).2 = false := by
  cases m with
  | el => rw [scanOneS_el]; split <;> rfl
  | dyn => rw [scanOneS_dyn]
  | cond fs pk => rw [scanOneS_cond]; simp
  | each b a pk => rw [scanOneS_each]; simp
  | comp k => rw [scanOneS_comp]
  | html => rw [scanOneS_html]
  | text => rw [scanOneS_text]
  | root k => rw [scanOneS] <;> simp

theorem scanBwdS_nostop (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ns : List Node) (j : Nat), (scanBwdS .bwd false o fi c j ns).2 = false
  | [], j => by simp [scanBwdS_nil]
  | m :: ms, j => by
    rw [scanBwdS_cons, scanBwdS_nostop o fi c ms (j + 1)]
    simp [scanOneS_nostop]

/-! ## Lists of trees with elements that are not element instances -/

/-- No tree of the list is an element instance (sec-styling-terms). -/
def NoSrc (L : List (Tree TRef)) : Prop := ∀ t ∈ L, t.info.src = none

theorem foreign_src {t : Tree TRef} (h : Foreign t) : t.info.src = none := by
  cases h with
  | mk hs _ _ => exact hs

theorem around_split {ts G : List (Tree TRef)} (h : Around ts G) :
    (∃ P Q, G = P ++ ts ++ Q ∧ NoSrc P ∧ NoSrc Q) ∨ NoSrc G := by
  induction h with
  | here => exact Or.inl ⟨[], [], by simp, by simp [NoSrc], by simp [NoSrc]⟩
  | @pad G P Q hP hQ _ ih =>
    rcases ih with ⟨P', Q', rfl, hP', hQ'⟩ | hG
    · refine Or.inl ⟨P ++ P', Q' ++ Q, by simp, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact foreign_src (hP t ht)
        · exact hP' t ht
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hQ' t ht
        · exact foreign_src (hQ t ht)
    · refine Or.inr fun t ht => ?_
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact foreign_src (hP t ht)
      · exact hG t ht
      · exact foreign_src (hQ t ht)
  | @wrap G w hs _ _ _ =>
    refine Or.inr fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact hs

theorem nosrc_mem {L : List (Tree TRef)} (h : NoSrc L) {x : Tree TRef} (hx : x ∈ L)
    (hs : x.info.src.isSome = true) : False := by
  rw [h x hx] at hs; cases hs

/-- A tree of `P ++ R ++ Q` that is an element instance, `P` and `Q` having none, is in `R`. -/
theorem mem_mid {P R Q A B : List (Tree TRef)} {x : Tree TRef} (hP : NoSrc P) (hQ : NoSrc Q)
    (hx : x.info.src.isSome = true) (h : P ++ R ++ Q = A ++ x :: B) :
    ∃ A' B', R = A' ++ x :: B' ∧ A = P ++ A' ∧ B = B' ++ Q := by
  rcases split_app h with ⟨A'', hQ', _⟩ | ⟨B1, h1, hB⟩
  · exact (nosrc_mem hQ (by rw [hQ']; simp) hx).elim
  · rcases split_app h1 with ⟨A', hR, hA⟩ | ⟨B2, hP', _⟩
    · exact ⟨A', B1, hR, hA, hB⟩
    · exact (nosrc_mem hP (by rw [hP']; simp) hx).elim

/-- Two element instances of `P ++ R ++ Q`, `P` and `Q` having none, are in `R`, with what is
    between them. -/
theorem mem_mid2 {P R Q A B C : List (Tree TRef)} {x y : Tree TRef} (hP : NoSrc P) (hQ : NoSrc Q)
    (hx : x.info.src.isSome = true) (hy : y.info.src.isSome = true)
    (h : P ++ R ++ Q = A ++ x :: (B ++ y :: C)) :
    ∃ A' C', R = A' ++ x :: (B ++ y :: C') := by
  obtain ⟨A', B', hR, _, hB⟩ := mem_mid hP hQ hx h
  rcases split_app hB.symm with ⟨A'', hQ', _⟩ | ⟨C', hB', _⟩
  · exact (nosrc_mem hQ (by rw [hQ']; simp) hy).elim
  · exact ⟨A', C', by rw [hR, hB']⟩

/-! ## A definitely entry means a nonempty render -/

theorem rendI_def {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendI O T L) :
    hasDef (scanTS true T).1 = true → L ≠ [] := by
  induction h with
  | el => intro _; simp
  | @slotNone c id tag as k hs => simp [scanTS, scanOneS_el, hs, hasDef]
  | slotIn => intro _; simp
  | dynNone => simp [scanTS, scanOneS_dyn, hasDef]
  | dyn => intro _; simp
  | @condNone c fs pk hn =>
    simp only [scanTS, scanOneS_cond, nestedFragsS_none true _ c fs 0 hn]
    simp [hasDef_allProbably]
  | @cond c fs pk i f ts hi _ ih =>
    simp only [scanTS, scanOneS_cond]
    intro hd
    split at hd
    · rename_i hex
      have := (nestedFragsS_get true (.cond fs pk) c fs 0 i f hi).1 hex
      rw [Nat.zero_add] at this
      exact ih this
    · simp [hasDef_allProbably] at hd
  | eachNone => simp [scanTS, scanOneS_each, nestedOptS_none, hasDef_allProbably]
  | @eachAlt c b a pk ts _ ih =>
    simp only [scanTS, scanOneS_each, nestedOptS_some]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih hex.2
    · simp [hasDef_allProbably] at hd
  | @eachIter c b a pk ts _ ih =>
    simp only [scanTS, scanOneS_each]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih hex.1
    · simp [hasDef_allProbably] at hd
  | compOwn => simp [scanTS, scanOneS_comp, hasDef, allProbably]
  | comp => simp [scanTS, scanOneS_comp, hasDef, allProbably]
  | html => simp [scanTS, scanOneS_html, hasDef]
  | iterOne _ ih => exact ih
  | @iterMore c n b ts ts' _ _ ih1 _ =>
    intro hd
    have := ih1 hd
    simp [this]
  | text => simp [scanTS, scanOneS_text, hasDef]
  | nil => simp [scanTS, scanBwdS_nil, hasDef]
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    simp only [scanTS, scanBwdS_cons]
    intro hd
    split at hd
    · have := ih2 hd; simp [this]
    · simp only [hasDef_append, Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · have := ih2 hd; simp [this]
      · have := ih1 hd; simp [this]

theorem rendI_stop {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendI O T L) :
    (scanTS true T).2 = true → L ≠ [] := by
  intro hs
  apply rendI_def h
  cases T with
  | node c m => exact scanOneS_stop_def true c m hs
  | frag o fi c j ns => exact scanBwdS_stop_def true o fi c ns j hs
  | iter c n b => exact scanBwdS_stop_def true n 0 c b 0 hs

/-! ## The last element instances of a render are found by the scan -/

theorem foreign_all_src {G : List (Tree TRef)} (h : ∀ t ∈ G, Foreign t) {A B : List (Tree TRef)}
    {x : Tree TRef} (hL : G = A ++ x :: B) {e' : TRef} (he : x.info.src = some e') : False := by
  have := foreign_src (h x (by rw [hL]; simp))
  rw [this] at he; cases he

/-- **The scan finds the last element instances of a render** (sec-possibleelementsiblings,
    step 4.b of NestedSiblings). -/
theorem rendI_last {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendI O T L)
    (adj : Bool) : ∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)), L = A ++ x :: B →
      ∀ e', x.info.src = some e' → (adj = true → B = []) → ∃ b, (Sib.el e', b) ∈ (scanTS adj T).1 := by
  induction h with
  | @el c id tag as k d ts b hs _ _ _ =>
    intro A x B hL e' he _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨true, by simp [scanTS, scanOneS_el, hs]⟩
  | slotNone => intro A x B hL; simp at hL
  | @slotIn c id tag as k d ts G b w _ hws _ _ _ _ _ =>
    intro A x B hL e' he _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp [Tree.info, hws] at he
  | dynNone => intro A x B hL; simp at hL
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro A x B hL e' he _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨false, by simp [scanTS, scanOneS_dyn]⟩
  | condNone => intro A x B hL; simp at hL
  | @cond c fs pk i f ts hi _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b, hb⟩ := ih A x B hL e' he hB
    have hm := (nestedFragsS_get adj (.cond fs pk) c fs 0 i f hi).2 _ (by rw [Nat.zero_add]; exact hb)
    simp only [scanTS, scanOneS_cond]
    exact mem_ite_allProbably hm _
  | eachNone => intro A x B hL; simp at hL
  | @eachAlt c b a pk ts _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b', hb⟩ := ih A x B hL e' he hB
    simp only [scanTS] at hb
    simp only [scanTS, scanOneS_each, nestedOptS_some]
    split
    · exact ⟨b', List.mem_append_right _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_right _ hb)⟩
  | @eachIter c b a pk ts _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b', hb⟩ := ih A x B hL e' he hB
    simp only [scanTS, scanOneS_each]
    split
    · exact ⟨b', List.mem_append_left _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_left _ hb)⟩
  | compOwn hG => intro A x B hL e' he; exact (foreign_all_src hG hL he).elim
  | @comp c k ts G _ hG ih =>
    intro A x B hL e' he hB
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · obtain ⟨A', B', hts, _, hB'⟩ := mem_mid hP hQ (by simp [he]) hL
      obtain ⟨b', hb⟩ := ih A' x B' hts e' he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.1)
      simp only [scanTS, scanOneS_comp]
      exact ⟨false, List.mem_cons_of_mem _ (mem_allProbably hb)⟩
    · exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he])).elim
  | html hG => intro A x B hL e' he; exact (foreign_all_src hG hL he).elim
  | iterOne _ ih => exact ih
  | @iterMore c n b ts ts' _ _ ih1 ih2 =>
    intro A x B hL e' he hB
    rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1, hB1⟩
    · exact ih2 A' x B h2 e' he hB
    · exact ih1 A x B1 h1 e' he (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
  | text => intro A x B hL; simp at hL
  | nil => intro A x B hL; simp at hL
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro A x B hL e' he hB
    simp only [scanTS, scanBwdS_cons]
    rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
    · obtain ⟨b', hb⟩ := ih2 A' x B h2' e' he hB
      split
      · exact ⟨b', hb⟩
      · exact ⟨b', List.mem_append_left _ hb⟩
    · have hs2 : (scanBwdS .bwd adj o fi c (j + 1) ms).2 = false := by
        cases adj
        · exact scanBwdS_nostop o fi c ms (j + 1)
        · have hts2 : ts2 = [] := by have := hB rfl; rw [hB1] at this; simp at this; exact this.2
          cases hx : (scanBwdS .bwd true o fi c (j + 1) ms).2
          · rfl
          · exact absurd hts2 (rendI_stop h2 (by simpa [scanTS] using hx))
      obtain ⟨b', hb⟩ := ih1 A x B1 h1' e' he
        (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
      rw [hs2]
      exact ⟨b', List.mem_append_right _ hb⟩

/-! ## Step 2 of PossibleElementSiblings, frame by frame -/

/-- What PossibleElementSiblings adds after the scan of step 2.a of the frame `f` when the scan
    does not return: steps 2.b-2.f (sec-possibleelementsiblings). -/
def contOfS (adj : Bool) (f : TFrame) (rest : List TFrame) : List Entry :=
  match f.owner with
  | .comp _ => possibleSiblingsS .bwd adj rest
  | .cond .. => possibleSiblingsS .bwd adj rest
  | o@(.each ..) =>
    (if f.fi = 0 then nestedS .bwd adj rest o else []) ++ possibleSiblingsS .bwd adj rest
  | _ => []

theorem psS_cons (adj : Bool) (f : TFrame) (rest : List TFrame) :
    possibleSiblingsS .bwd adj (f :: rest) =
      (if (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).2
       then (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1
       else (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1 ++ contOfS adj f rest) := by
  rw [possibleSiblingsS, possibleSiblingsG]
  simp only [contOfS, possibleSiblingsS]
  rcases sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before with ⟨m, stop⟩
  simp only
  split
  · rfl
  · rcases f with ⟨o, fi, idx⟩
    cases o <;> simp

/-- The step of 2.a of PossibleElementSiblings for one node (sec-possibleelementsiblings), with
    step 2.a.i as corrected for `slot` attributes. -/
def sibNodeS (adj : Bool) (c : List TFrame) (n : Node) : List Entry × Bool :=
  match n with
  | .el _ _ as _ => if slotSkip c as then ([], false) else ([(.el ⟨n, c⟩, true)], adj)
  | .dyn .. => ([(.el ⟨n, c⟩, false)], false)
  | .comp _ => ((.comp, false) :: nestedS .bwd adj c n, false)
  | .cond .. | .each .. => (nestedS .bwd adj c n, adj && hasDef (nestedS .bwd adj c n))
  | .html => ([(.comp, false)], false)
  | _ => ([], false)

theorem sibScanS_cons (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) (k : Nat)
    (n : Node) (ns : List Node) :
    sibScanG nestedS .bwd adj f rest ix k (n :: ns) =
      (if (sibNodeS adj ({ f with idx := ix k } :: rest) n).2
       then ((sibNodeS adj ({ f with idx := ix k } :: rest) n).1, true)
       else ((sibNodeS adj ({ f with idx := ix k } :: rest) n).1 ++ (sibScanG nestedS .bwd adj f rest ix (k + 1) ns).1,
         (sibScanG nestedS .bwd adj f rest ix (k + 1) ns).2)) := by
  cases n with
  | el id tag as kk =>
    cases hs : slotSkip ({ f with idx := ix k } :: rest) as <;> cases adj <;>
      simp [sibScanG, sibNodeS, hs]
  | cond fs pk =>
    simp only [sibScanG, sibNodeS]
    rfl
  | each b a pk =>
    simp only [sibScanG, sibNodeS]
    rfl
  | _ => simp [sibScanG, sibNodeS]

theorem sibNodeS_mem (adj : Bool) (c : List TFrame) (m : Node)
    (hsl : ∀ id tag as k, m = .el id tag as k → slotSkip c as = false) (e' : TRef) (b : Bool)
    (hm : (Sib.el e', b) ∈ (scanOneS .bwd adj c m).1) : ∃ b', (Sib.el e', b') ∈ (sibNodeS adj c m).1 := by
  cases m with
  | el id tag as k =>
    have hs := hsl id tag as k rfl
    simp only [sibNodeS, scanOneS_el, hs] at hm ⊢
    exact ⟨b, by simpa using hm⟩
  | dyn => exact ⟨b, by simpa [sibNodeS, scanOneS_dyn] using hm⟩
  | cond fs pk => exact ⟨b, by simpa only [sibNodeS, nestedS, scanOneS_cond] using hm⟩
  | each b' a pk => exact ⟨b, by simpa only [sibNodeS, nestedS, scanOneS_each] using hm⟩
  | comp k =>
    simp only [scanOneS_comp, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm
    simp only [allProbably, List.mem_map] at hm
    obtain ⟨⟨s', b''⟩, hs, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simp only [sibNodeS, nestedS, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or]
    exact mem_ite_allProbably hs _
  | html => simp [scanOneS_html] at hm
  | text => simp [scanOneS_text] at hm
  | root k => simp only [scanOneS] at hm; simp at hm

theorem sibNodeS_stop (adj : Bool) (c : List TFrame) (m : Node) :
    (sibNodeS adj c m).2 = true → (scanOneS .bwd adj c m).2 = true := by
  cases m with
  | el id tag as k => simp only [sibNodeS, scanOneS_el]; split <;> simp
  | dyn => simp [sibNodeS]
  | cond fs pk => simp only [sibNodeS, nestedS, scanOneS_cond]; exact id
  | each b a pk => simp only [sibNodeS, nestedS, scanOneS_each]; exact id
  | comp k => simp [sibNodeS]
  | html => simp [sibNodeS]
  | text => simp [sibNodeS]
  | root k => simp [sibNodeS]

theorem sibNodeS_nostop (c : List TFrame) (m : Node) : (sibNodeS false c m).2 = false := by
  cases m with
  | el id tag as k => simp only [sibNodeS]; split <;> rfl
  | _ => simp [sibNodeS]

theorem sibScanS_shift (adj : Bool) (f f' : TFrame) (rest : List TFrame) (ix ix' : Nat → Nat)
    (ho : f.owner = f'.owner) (hfi : f.fi = f'.fi) :
    ∀ (ns : List Node) (k k' : Nat), (∀ i, ix (k + i) = ix' (k' + i)) →
      sibScanG nestedS .bwd adj f rest ix k ns = sibScanG nestedS .bwd adj f' rest ix' k' ns
  | [], k, k', _ => by simp [sibScanG]
  | n :: ns, k, k', h => by
    have hf : ({ f with idx := ix k } : TFrame) = { f' with idx := ix' k' } := by
      have := h 0
      simp only [Nat.add_zero] at this
      rcases f with ⟨o, fi, i⟩; rcases f' with ⟨o', fi', i'⟩
      simp only at ho hfi; subst ho; subst hfi
      simp [this]
    rw [sibScanS_cons, sibScanS_cons, hf,
      sibScanS_shift adj f f' rest ix ix' ho hfi ns (k + 1) (k' + 1)
        (fun i => by have := h (i + 1); rw [show k + 1 + i = k + (i + 1) by omega,
          show k' + 1 + i = k' + (i + 1) by omega]; exact this)]

theorem psS_zero (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) :
    possibleSiblingsS .bwd adj (⟨o, fi, 0⟩ :: c) = contOfS adj ⟨o, fi, 0⟩ c := by
  rw [psS_cons, before_zero]
  simp [sibScanG]

/-- The entries of the node just before `⟨o, fi, j + 1⟩` are found (step 2.a). -/
theorem psS_first (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) :
    ∀ z ∈ (sibNodeS adj (⟨o, fi, j⟩ :: c) m).1, z ∈ possibleSiblingsS .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [psS_cons, before_succ o fi j m ms h, sibScanS_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  rcases hA : sibNodeS adj (⟨o, fi, j⟩ :: c) m with ⟨e1, s1⟩
  rw [hA] at hz
  cases s1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp [hz]
  · simp [hz]

/-- If the node before `⟨o, fi, j + 1⟩` does not end the search, the search from
    `⟨o, fi, j + 1⟩` contains the search from `⟨o, fi, j⟩` (step 2.a). -/
theorem psS_shift (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) (hs : (sibNodeS adj (⟨o, fi, j⟩ :: c) m).2 = false) :
    ∀ z ∈ possibleSiblingsS .bwd adj (⟨o, fi, j⟩ :: c),
      z ∈ possibleSiblingsS .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [psS_cons] at hz
  rw [psS_cons, before_succ o fi j m ms h, sibScanS_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  have hsh := sibScanS_shift adj ⟨o, fi, j + 1⟩ ⟨o, fi, j⟩ c (fun k => j - k) (fun k => j - 1 - k)
    rfl rfl (⟨o, fi, j⟩ : TFrame).before 1 0 (fun i => by omega)
  rw [hsh]
  have hc : contOfS adj ⟨o, fi, j + 1⟩ c = contOfS adj ⟨o, fi, j⟩ c := rfl
  rw [hc]
  rcases hA : sibNodeS adj (⟨o, fi, j⟩ :: c) m with ⟨e1, s1⟩
  rw [hA] at hs
  simp only at hs
  subst hs
  rcases hB : sibScanG nestedS .bwd adj ⟨o, fi, j⟩ c (fun k => j - 1 - k) 0 (⟨o, fi, j⟩ : TFrame).before with ⟨e2, s2⟩
  rw [hB] at hz
  cases s2 <;> simp_all

/-! ## The search from an element instance -/

/-- What the search from an element instance of a render target finds outside the target
    (sec-possibleelementsiblings). -/
def psExtS (adj : Bool) : RTarget → List Entry
  | .node c _ => possibleSiblingsS .bwd adj c
  | .frag o fi c j _ => possibleSiblingsS .bwd adj (⟨o, fi, j⟩ :: c)
  | .iter c n _ => possibleSiblingsS .bwd adj (⟨n, 0, 0⟩ :: c)

theorem mem_nestedS_each (adj : Bool) (c : List TFrame) (b : List Node) (a : Option (List Node))
    (pk : Nat) (e' : TRef) (bb : Bool)
    (h : (Sib.el e', bb) ∈ (scanBwdS .bwd adj (.each b a pk) 0 c 0 b).1) :
    ∃ b', (Sib.el e', b') ∈ nestedS .bwd adj c (.each b a pk) := by
  simp only [nestedS]
  split
  · exact ⟨bb, List.mem_append_left _ h⟩
  · exact ⟨false, mem_allProbably (List.mem_append_left _ h)⟩

/-- An element with a `slot` attribute in the children of a component renders no element
    instance in place (legacy.slot-attr.early.placement). -/
theorem rendI_slot_nosrc {O : AttrOracle} {c : List TFrame} {m : Node} {ts : List (Tree TRef)}
    (h : RendI O (.node c m) ts) : ∀ id tag as k, m = .el id tag as k → slotSkip c as = true →
      NoSrc ts := by
  intro id tag as k hm hs
  subst hm
  cases h with
  | el _ hs' _ _ => rw [hs] at hs'; cases hs'
  | slotNone _ => intro t ht; simp at ht
  | slotIn _ w _ hws _ _ _ _ =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact hws

/-- **The search from an element instance** (sec-possibleelementsiblings, step 2): for every
    render of `RendI` of a target, (1) when nothing precedes an element instance in the render
    (`+`) or always (`~`), the search from its source contains what the search finds outside the
    target, and (2) the source of every preceding element instance (`~`), and of the previous
    one (`+`), is found by the search from its source. Elements with a `slot` attribute need no
    hypothesis: those the search skips are not rendered in place. -/
theorem rendI_walk {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendI O T L)
    (adj : Bool) : ZeroFix.TOK T →
    (∀ (B : List (Tree TRef)) (y : Tree TRef) (C : List (Tree TRef)), L = B ++ y :: C →
      ∀ e, y.info.src = some e → (adj = true → B = []) →
        ∀ z ∈ psExtS adj T, z ∈ possibleSiblingsS .bwd adj e.ctx) ∧
    (∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)) (y : Tree TRef)
      (C : List (Tree TRef)), L = A ++ x :: (B ++ y :: C) →
      ∀ e e', y.info.src = some e → x.info.src = some e' → (adj = true → B = []) →
        ∃ b, (Sib.el e', b) ∈ possibleSiblingsS .bwd adj e.ctx) := by
  induction h with
  | @el c id tag as k d ts b _ _ _ _ =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | slotNone => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @slotIn c id tag as k d ts G b w _ hws _ _ _ _ _ =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp [Tree.info, hws] at he
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | dynNone => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | condNone => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cond c fs pk i f ts hi _ ih =>
    intro _
    have hT : ZeroFix.TOK (.frag (.cond fs pk) i c 0 f) := by
      simp [ZeroFix.TOK, Node.frag, Node.frags, hi]
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hB
    simp only [psExtS, psS_zero, contOfS]
    exact hz
  | eachNone => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @eachAlt c b a pk ts _ ih =>
    intro _
    have hT : ZeroFix.TOK (.frag (.each b (some a) pk) 1 c 0 a) := by
      simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hB
    simp only [psExtS, psS_zero, contOfS]
    simpa using hz
  | @eachIter c b a pk ts _ ih =>
    intro _
    have hT : ZeroFix.TOK (.iter c (.each b a pk) b) := ⟨a, pk, rfl⟩
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtS] at hz
    apply ihX B y C hL e he hB
    simp only [psExtS, psS_zero, contOfS]
    simp [hz]
  | compOwn hG =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he; exact (foreign_all_src hG hL he).elim
    · intro A x B y C hL e e' _ he'; exact (foreign_all_src hG hL he').elim
  | @comp c k ts G _ hG ih =>
    intro _
    have hT : ZeroFix.TOK (.frag (.comp k) 0 c 0 k) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ih hT
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hB z hz
        obtain ⟨A', B', hts, hA', _⟩ := mem_mid hP hQ (by simp [he]) hL
        apply ihX A' y B' hts e he (fun ha => by have := hB ha; rw [hA'] at this; simp at this; exact this.2)
        simp only [psExtS, psS_zero, contOfS]
        exact hz
      · intro A x B y C hL e e' he he' hB
        obtain ⟨A', C', hts⟩ := mem_mid2 hP hQ (by simp [he']) (by simp [he]) hL
        exact ihW A' x B y C' hts e e' he he' hB
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he; exact (nosrc_mem hN (x := y) (by rw [hL]; simp) (by simp [he])).elim
      · intro A x B y C hL e e' _ he'
        exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he'])).elim
  | html hG =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he; exact (foreign_all_src hG hL he).elim
    · intro A x B y C hL e e' _ he'; exact (foreign_all_src hG hL he').elim
  | @iterOne c n b ts _ ih =>
    intro hT
    obtain ⟨a, pk, rfl⟩ := hT
    have hT' : ZeroFix.TOK (.frag (.each b a pk) 0 c 0 b) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    exact ih hT'
  | @iterMore c n b ts ts' h1 _ ih1 ih2 =>
    intro hT
    obtain ⟨a, pk, rfl⟩ := hT
    have hT' : ZeroFix.TOK (.frag (.each b a pk) 0 c 0 b) := by simp [ZeroFix.TOK, Node.frag, Node.frags]
    obtain ⟨ihX1, ihW1⟩ := ih1 hT'
    obtain ⟨ihX2, ihW2⟩ := ih2 ⟨a, pk, rfl⟩
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2, hB'⟩ | ⟨C1, h1', _⟩
      · exact ihX2 B' y C h2 e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2 e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendI_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          obtain ⟨b', hb'⟩ := mem_nestedS_each adj c b a pk e' bb (by simpa [scanTS] using hbb)
          refine ⟨b', hx _ ?_⟩
          simp only [psExtS, psS_zero, contOfS, ↓reduceIte, List.mem_append]
          exact Or.inl hb'
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB
  | text => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | nil => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro hT
    have hT2 : ZeroFix.TOK (.frag o fi c (j + 1) ms) := by
      simp only [ZeroFix.TOK] at hT ⊢
      rw [← List.drop_drop, hT]; rfl
    obtain ⟨ihX1, ihW1⟩ := ih1 trivial
    obtain ⟨ihX2, ihW2⟩ := ih2 hT2
    have hnostop : (adj = true → ts1 = []) → (sibNodeS adj (⟨o, fi, j⟩ :: c) m).2 = false := by
      intro h0
      cases adj
      · exact sibNodeS_nostop _ m
      · cases hx : (sibNodeS true (⟨o, fi, j⟩ :: c) m).2
        · rfl
        · exact absurd (h0 rfl) (rendI_stop h1 (by simpa [scanTS] using sibNodeS_stop true _ m hx))
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2', hB'⟩ | ⟨C1, h1', _⟩
      · have hB0 : adj = true → ts1 = [] := fun ha => by
          have := hB ha; rw [hB'] at this; simp at this; exact this.1
        apply ihX2 B' y C h2' e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2)
        exact psS_shift adj o fi j c m ms hT (hnostop hB0) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2' e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendI_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          have hsl : ∀ id tag as k, m = .el id tag as k → slotSkip (⟨o, fi, j⟩ :: c) as = false := by
            intro id tag as k hm
            cases hsk : slotSkip (⟨o, fi, j⟩ :: c) as
            · rfl
            · exact (nosrc_mem (rendI_slot_nosrc h1 id tag as k hm hsk) (x := x)
                (by rw [h1']; simp) (by simp [he'])).elim
          obtain ⟨bb', hsn⟩ := sibNodeS_mem adj (⟨o, fi, j⟩ :: c) m hsl e' bb (by simpa [scanTS] using hbb)
          refine ⟨bb', hx _ ?_⟩
          simp only [psExtS]
          exact psS_first adj o fi j c m ms hT _ hsn
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB

/-! ## The document -/

/-- No two trees of the list are element instances (sec-styling-terms). -/
def Sparse (L : List (Tree TRef)) : Prop :=
  ∀ A x B y C, L = A ++ x :: (B ++ y :: C) → x.info.src = none ∨ y.info.src = none

/-- The children of an element of the document: a render of the fragment of an element, of the
    root or of the children of a component, with elements of a component's own markup before and
    after it, or a list with at most one element instance (sec-css-analysis-template). -/
def KidsOK (O : AttrOracle) (L : List (Tree TRef)) : Prop :=
  (∃ (o : Node) (fi : Nat) (c : List TFrame) (P R Q : List (Tree TRef)), L = P ++ R ++ Q ∧ NoSrc P ∧
    NoSrc Q ∧ RendI O (.frag o fi c 0 (o.frag fi)) R) ∨ Sparse L

/-- A tree whose children, at every level, satisfy `KidsOK` (sec-css-analysis-template). -/
inductive FTI (O : AttrOracle) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} : KidsOK O kids → (∀ k ∈ kids, FTI O k) →
      FTI O (.mk i kids)

theorem nosrc_sparse {L : List (Tree TRef)} (h : NoSrc L) : Sparse L := by
  intro A x B y C hL
  exact Or.inl (h x (by rw [hL]; simp))

theorem sparse_single {P Q : List (Tree TRef)} (z : Tree TRef) (hP : NoSrc P) (hQ : NoSrc Q) :
    Sparse (P ++ [z] ++ Q) := by
  intro A x B y C hL
  by_cases hx : x.info.src = none
  · exact Or.inl hx
  · right
    have hx' : x.info.src.isSome = true := by
      rcases h : x.info.src with _ | e
      · exact absurd h hx
      · rfl
    obtain ⟨A', B', hz, _, hB⟩ := mem_mid hP hQ hx' hL
    have hB'' : B' = [] := by
      rcases A' with _ | ⟨a, A'⟩
      · simp only [List.nil_append, List.cons.injEq] at hz; exact hz.2.symm
      · simp at hz
    rw [hB'', List.nil_append] at hB
    exact hQ y (by rw [← hB]; simp)

theorem foreign_fti (O : AttrOracle) {t : Tree TRef} (h : Foreign t) : FTI O t := by
  induction h with
  | @mk i kids _ _ hk ih =>
    exact FTI.mk (Or.inr (nosrc_sparse fun k hk' => foreign_src (hk k hk'))) ih

theorem around_fti (O : AttrOracle) {ts G : List (Tree TRef)} (h : Around ts G)
    (hts : ∀ t ∈ ts, FTI O t)
    (hK : ∀ P Q, NoSrc P → NoSrc Q → KidsOK O (P ++ ts ++ Q)) : ∀ t ∈ G, FTI O t := by
  induction h with
  | here => exact hts
  | @pad G P Q hP hQ _ ih =>
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact foreign_fti O (hP t ht)
    · exact ih t ht
    · exact foreign_fti O (hQ t ht)
  | @wrap G w _ _ hG ih =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine FTI.mk ?_ ih
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact hK P Q hP hQ
    · exact Or.inr (nosrc_sparse hN)

theorem rendI_fti (O : AttrOracle) {tgt : RTarget} {ts : List (Tree TRef)} (h : RendI O tgt ts) :
    ∀ T ∈ ts, FTI O T := by
  induction h with
  | @el c id tag as k d ts b _ _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTI.mk (Or.inl ⟨.el id tag as k, 0, c, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by rw [hk]; exact hR⟩) ih
  | slotNone => intro T hT; simp at hT
  | @slotIn c id tag as k d ts G b w _ _ _ _ hR hG ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hinst : FTI O (.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts) :=
      FTI.mk (Or.inl ⟨.el id tag as k, 0, c, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
        by rw [hk]; exact hR⟩) ih
    have hG' := around_fti O hG (by simpa using hinst)
      (fun P Q hP hQ => Or.inr (sparse_single _ hP hQ))
    refine FTI.mk ?_ hG'
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact Or.inr (sparse_single _ hP hQ)
    · exact Or.inr (nosrc_sparse hN)
  | dynNone => intro T hT; simp at hT
  | @dyn c id rt as k d ts tag b _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.dyn id rt as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTI.mk (Or.inl ⟨.dyn id rt as k, 0, c, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by rw [hk]; exact hR⟩) ih
  | condNone => intro T hT; simp at hT
  | cond _ _ ih => exact ih
  | eachNone => intro T hT; simp at hT
  | eachAlt _ ih => exact ih
  | eachIter _ ih => exact ih
  | compOwn hG => intro T hT; exact foreign_fti O (hG T hT)
  | @comp c k ts G hR hG ih =>
    have hk : (Node.comp k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact around_fti O hG ih (fun P Q hP hQ =>
      Or.inl ⟨.comp k, 0, c, P, ts, Q, rfl, hP, hQ, by rw [hk]; exact hR⟩)
  | html hG => intro T hT; exact foreign_fti O (hG T hT)
  | iterOne _ ih => exact ih
  | iterMore _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT
  | text => intro T hT; simp at hT
  | nil => intro T hT; simp at hT
  | cons _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT

/-- The children of the parent of a position, with the position's element among them, satisfy
    `KidsOK` (sec-css-analysis-template). -/
def ParentOKI (O : AttrOracle) (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ KidsOK O (f.before.reverse ++ q.t :: f.after)

mutual

theorem treePos_parentOKI (O : AttrOracle) : ∀ (T : Tree TRef), FTI O T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOKI O q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk hK hk =>
        exact kidsPos_parentOKI O i ctx [] kids (by simpa using hK) hk q hq

theorem kidsPos_parentOKI (O : AttrOracle) : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)), KidsOK O (before.reverse ++ ks) →
    (∀ k ∈ ks, FTI O k) → ∀ q ∈ kidsPos i ctx before ks, ParentOKI O q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hK, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_parentOKI O k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hK⟩
      · exact h
    · exact kidsPos_parentOKI O i ctx (k :: before) ks (by simpa using hK)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-- **Theorem (PossibleElementSiblings over-approximates the preceding siblings, with `slot`
    attributes, `{@html ...}` and the markup of components; sec-possibleelementsiblings,
    css.analysis.sibling).** For every template and every possible render `F` of it in `RendI`
    (components render their children at most once, with their own markup around them; an
    element with a `slot` attribute in the children of a component is rendered nowhere or inside
    an element of the component's markup; `{@html ...}` renders elements that are not element
    instances), placed under an element `top`, the hypothesis `SibHypDoc` holds for the analysis
    with step 2.a.i as corrected and the same correction in step 4.b (`slotP`). -/
theorem sibHypDoc_integ (O : AttrOracle) (t : List Node)
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none) :
    SibHypDoc slotP (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hroot : (Node.root t).frag 0 = t := by simp [Node.frag, Node.frags]
  have hFT : FTI O (.mk top F) :=
    FTI.mk (Or.inl ⟨.root t, 0, [], [], F, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by rw [hroot]; exact hF⟩) (rendI_fti O hF)
  rcases treePos_parentOKI O _ hFT [] p hp with rfl | ⟨f, rest, hctx, hK⟩
  · simp [Pos.info, Tree.info, htop] at he
  rcases p with ⟨pt, pctx⟩
  simp only at hctx hK
  subst hctx
  have hq' : q ∈ prevAux pt f rest f.before [] ∧
      (cb = .next → q ∈ (prevAux pt f rest f.before []).take 1) := by
    rcases hcb with rfl | rfl
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨List.mem_of_mem_take hq, fun _ => hq⟩
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨hq, fun h => by cases h⟩
  obtain ⟨xs, s, ss, X, hl, rfl, h1⟩ := prevAux_mem pt f rest f.before [] q hq'.1
  have hK' : f.before.reverse ++ pt :: f.after = ss.reverse ++ s :: (xs.reverse ++ pt :: f.after) := by
    rw [hl]; simp
  rw [hK'] at hK
  have hs : s.info.src = some e' := by simpa [Pos.info] using he'
  have hpt : pt.info.src = some e := by simpa [Pos.info] using he
  rcases hK with ⟨o, fi, c, P, R, Q, hL, hP, hQ, hR⟩ | hS
  · obtain ⟨A', C', hR'⟩ := mem_mid2 hP hQ (by simp [hs]) (by simp [hpt]) hL.symm
    rw [hR'] at hR
    have hT : ZeroFix.TOK (.frag o fi c 0 (o.frag fi)) := by simp [ZeroFix.TOK]
    exact (rendI_walk hR (some cb == some Comb.next) hT).2 A' s xs.reverse pt C' rfl
      e e' hpt hs (fun ha => by
        rcases hcb with rfl | rfl
        · simp [h1 (hq'.2 rfl)]
        · exact absurd ha (by decide))
  · rcases hS _ _ _ _ _ rfl with h | h
    · rw [h] at hs; cases hs
    · rw [h] at hpt; cases hpt

end SvelteStyle.Integ
