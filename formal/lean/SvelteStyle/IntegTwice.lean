/-
  Annex D.8 (SvelteStyle): components that render their children more than once
  (sec-possibleelementsiblings, sec-css-selector-analysis NOTE). `RendT` is `RendI` in which a
  component renders its children one or more times, with its own markup around, between and
  inside the renders (`iterAround`, `iterApp`), each render being a contiguous forest. For such
  renders:

  - pruning keeps every complex selector of the extended fragment without sibling combinators
    (`prune_sound_twice_nosib`, with the analysis of the specification);
  - PossibleElementSiblings as specified misses only preceding siblings that NestedSiblings of a
    component enclosing the element finds (`sibHypDoc_twice_spec`). This is an upper bound on
    what is missed, not a characterization: the theorem does not say that every such element is
    missed, or that it precedes the element in some render, and with `~` the bound contains
    almost every element of the enclosing component's children;
  - with step 2.c changed like step 2.f (when the search leaves the children of a component,
    merge NestedSiblings of the component, `possibleSiblingsT`), the search over-approximates the
    preceding siblings (`sibHypDoc_twice`) and pruning is sound with sibling combinators
    (`prune_sound_twice`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegPrune

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## Possible renders in which components render their children one or more times -/

/-- The possible renders of a template in which every component renders its children nothing,
    once or more than once, with its own markup around them (sec-css-analysis-template, the NOTE
    of sec-css-selector-analysis): `RendI` with `.iter` for the children of a component. The
    renders of the children are consecutive (`iterMore`, `iterApp`), or separated and surrounded
    by elements of the component's markup at any depth (`iterAround` for the iterations of a
    component, for example `{@render children()}<hr>{@render children()}` or
    `<div>{@render children()}</div>{@render children()}`). -/
inductive RendT (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      slotSkip c as = false → AttrsOK O as d → RendT O (.frag (.el id tag as k) 0 c 0 k) ts →
      RendT O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | slotNone {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node} :
      slotSkip c as = true → RendT O (.node c (.el id tag as k)) []
  | slotIn {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts G : List (Tree TRef)} (b : Bool) (w : Info TRef) :
      slotSkip c as = true → w.src = none → w.bears = false → AttrsOK O as d →
      RendT O (.frag (.el id tag as k) 0 c 0 k) ts →
      Around [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts] G →
      RendT O (.node c (.el id tag as k)) [.mk w G]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendT O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendT O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      RendT O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendT O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendT O (.frag (.cond fs pk) i c 0 f) ts →
      RendT O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendT O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendT O (.frag (.each b (some a) pk) 1 c 0 a) ts → RendT O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendT O (.iter c (.each b a pk) b) ts → RendT O (.node c (.each b a pk)) ts
  | compOwn {c : List TFrame} {k : List Node} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendT O (.node c (.comp k)) G
  | comp {c : List TFrame} {k : List Node} {ts G : List (Tree TRef)} :
      RendT O (.iter c (.comp k) k) ts → Around ts G → RendT O (.node c (.comp k)) G
  | html {c : List TFrame} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendT O (.node c .html) G
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendT O (.frag n 0 c 0 b) ts → RendT O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendT O (.frag n 0 c 0 b) ts → RendT O (.iter c n b) ts' → RendT O (.iter c n b) (ts ++ ts')
  | iterApp {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendT O (.iter c n b) ts → RendT O (.iter c n b) ts' → RendT O (.iter c n b) (ts ++ ts')
  | iterAround {c : List TFrame} {k : List Node} {ts G : List (Tree TRef)} :
      RendT O (.iter c (.comp k) k) ts → Around ts G → RendT O (.iter c (.comp k) k) G
  | text {c : List TFrame} : RendT O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendT O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendT O (.node (⟨o, fi, j⟩ :: c) m) ts1 → RendT O (.frag o fi c (j + 1) ms) ts2 →
      RendT O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)


/-- The possible renders of a template in which components render their children any number of
    times (sec-css-analysis-template). -/
def RendersT (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  RendT O (.frag (.root t) 0 [] 0 t) F

/-- Every render of `RendI` is a render of `RendT`. -/
theorem rendT_of_rendI {O : AttrOracle} {tgt : RTarget} {ts : List (Tree TRef)} (h : RendI O tgt ts) :
    RendT O tgt ts := by
  induction h with
  | el b hs hA _ ih => exact .el b hs hA ih
  | slotNone hs => exact .slotNone hs
  | slotIn b w hs hws hwb hA _ hG ih => exact .slotIn b w hs hws hwb hA ih hG
  | dynNone => exact .dynNone
  | dyn tag b hA _ ih => exact .dyn tag b hA ih
  | condNone h => exact .condNone h
  | cond hi _ ih => exact .cond hi ih
  | eachNone => exact .eachNone
  | eachAlt _ ih => exact .eachAlt ih
  | eachIter _ ih => exact .eachIter ih
  | compOwn hG => exact .compOwn hG
  | comp _ hG ih => exact .comp (.iterOne ih) hG
  | html hG => exact .html hG
  | iterOne _ ih => exact .iterOne ih
  | iterMore _ _ ih1 ih2 => exact .iterMore ih1 ih2
  | text => exact .text
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-! ## Step 2.c like step 2.f -/

/-- PossibleElementSiblings with step 2.a.i as corrected, the correction of step 4.b, and step
    2.c changed like step 2.f (sec-possibleelementsiblings): when the search leaves the children
    of a component, it merges NestedSiblings of the component, since an element of a later render
    of the children can follow an element of an earlier one. -/
def possibleSiblingsT (dir : Dir) (adj : Bool) : List TFrame → List Entry
  | [] => []
  | f :: rest =>
    let ns := match dir with | .fwd => f.after | .bwd => f.before
    let ix : Nat → Nat := match dir with | .fwd => fun k => f.idx + 1 + k | .bwd => fun k => f.idx - 1 - k
    let (m, stop) := sibScanG nestedS dir adj f rest ix 0 ns
    if stop then m
    else
      match f.owner with
      | o@(.comp _) => m ++ nestedS dir adj rest o ++ possibleSiblingsT dir adj rest
      | .cond .. => m ++ possibleSiblingsT dir adj rest
      | o@(.each ..) =>
        m ++ (if f.fi = 0 then nestedS dir adj rest o else []) ++ possibleSiblingsT dir adj rest
      | _ => m

/-- The analysis with step 2.c changed like step 2.f (sec-css-selector-analysis). -/
def twiceP : AParams := ⟨possibleSiblingsT, possibleValuesFix⟩

/-- PruneStyleSheet with `twiceP` (sec-prunestylesheet). -/
def pruneTwice (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP twiceP sheet t fuel sx

/-- The render targets that occur in a render of `RendT`: iterations are those of an each block or
    of the children of a component (sec-css-analysis-template). -/
def TOKT : RTarget → Prop
  | .node _ _ => True
  | .frag o fi _ j ns => (o.frag fi).drop j = ns
  | .iter _ n b => (∃ a pk, n = .each b a pk) ∨ n = .comp b

theorem around_ne {ts G : List (Tree TRef)} (h : Around ts G) : ts ≠ [] → G ≠ [] := by
  induction h with
  | here => exact id
  | pad _ _ _ ih => intro h; simp [ih h]
  | wrap => intro _; simp

theorem rendT_def {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendT O T L) :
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
  | @iterApp c n b ts ts' _ _ ih1 _ =>
    intro hd
    have := ih1 hd
    simp [this]
  | @iterAround c k ts G _ hG ih =>
    intro hd
    exact around_ne hG (ih hd)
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

theorem rendT_stop {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendT O T L) :
    (scanTS true T).2 = true → L ≠ [] := by
  intro hs
  apply rendT_def h
  cases T with
  | node c m => exact scanOneS_stop_def true c m hs
  | frag o fi c j ns => exact scanBwdS_stop_def true o fi c ns j hs
  | iter c n b => exact scanBwdS_stop_def true n 0 c b 0 hs

/-! ## The last element instances of a render are found by the scan -/

/-- **The scan finds the last element instances of a render** (sec-possibleelementsiblings,
    step 4.b of NestedSiblings). -/
theorem rendT_last {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendT O T L)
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
  | @iterApp c n b ts ts' _ _ ih1 ih2 =>
    intro A x B hL e' he hB
    rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1, hB1⟩
    · exact ih2 A' x B h2 e' he hB
    · exact ih1 A x B1 h1 e' he (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
  | @iterAround c k ts G _ hG ih =>
    intro A x B hL e' he hB
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · obtain ⟨A', B', hts, _, hB'⟩ := mem_mid hP hQ (by simp [he]) hL
      exact ih A' x B' hts e' he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.1)
    · exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he])).elim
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
          · exact absurd hts2 (rendT_stop h2 (by simpa [scanTS] using hx))
      obtain ⟨b', hb⟩ := ih1 A x B1 h1' e' he
        (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
      rw [hs2]
      exact ⟨b', List.mem_append_right _ hb⟩

/-! ## Step 2 of PossibleElementSiblings, frame by frame -/

/-- What PossibleElementSiblings adds after the scan of step 2.a of the frame `f` when the scan
    does not return: steps 2.b-2.f (sec-possibleelementsiblings). -/

def contOfT (adj : Bool) (f : TFrame) (rest : List TFrame) : List Entry :=
  match f.owner with
  | o@(.comp _) => nestedS .bwd adj rest o ++ possibleSiblingsT .bwd adj rest
  | .cond .. => possibleSiblingsT .bwd adj rest
  | o@(.each ..) =>
    (if f.fi = 0 then nestedS .bwd adj rest o else []) ++ possibleSiblingsT .bwd adj rest
  | _ => []

theorem psT_cons (adj : Bool) (f : TFrame) (rest : List TFrame) :
    possibleSiblingsT .bwd adj (f :: rest) =
      (if (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).2
       then (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1
       else (sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1 ++ contOfT adj f rest) := by
  rw [possibleSiblingsT]
  simp only [contOfT]
  rcases sibScanG nestedS .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before with ⟨m, stop⟩
  simp only
  split
  · rfl
  · rcases f with ⟨o, fi, idx⟩
    cases o <;> simp

/-- The step of 2.a of PossibleElementSiblings for one node (sec-possibleelementsiblings), with
    step 2.a.i as corrected for `slot` attributes. -/
theorem psT_zero (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) :
    possibleSiblingsT .bwd adj (⟨o, fi, 0⟩ :: c) = contOfT adj ⟨o, fi, 0⟩ c := by
  rw [psT_cons, before_zero]
  simp [sibScanG]

/-- The entries of the node just before `⟨o, fi, j + 1⟩` are found (step 2.a). -/
theorem psT_first (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) :
    ∀ z ∈ (sibNodeS adj (⟨o, fi, j⟩ :: c) m).1, z ∈ possibleSiblingsT .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [psT_cons, before_succ o fi j m ms h, sibScanS_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  rcases hA : sibNodeS adj (⟨o, fi, j⟩ :: c) m with ⟨e1, s1⟩
  rw [hA] at hz
  cases s1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp [hz]
  · simp [hz]

/-- If the node before `⟨o, fi, j + 1⟩` does not end the search, the search from
    `⟨o, fi, j + 1⟩` contains the search from `⟨o, fi, j⟩` (step 2.a). -/
theorem psT_shift (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) (hs : (sibNodeS adj (⟨o, fi, j⟩ :: c) m).2 = false) :
    ∀ z ∈ possibleSiblingsT .bwd adj (⟨o, fi, j⟩ :: c),
      z ∈ possibleSiblingsT .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [psT_cons] at hz
  rw [psT_cons, before_succ o fi j m ms h, sibScanS_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  have hsh := sibScanS_shift adj ⟨o, fi, j + 1⟩ ⟨o, fi, j⟩ c (fun k => j - k) (fun k => j - 1 - k)
    rfl rfl (⟨o, fi, j⟩ : TFrame).before 1 0 (fun i => by omega)
  rw [hsh]
  have hc : contOfT adj ⟨o, fi, j + 1⟩ c = contOfT adj ⟨o, fi, j⟩ c := rfl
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
def psExtT (adj : Bool) : RTarget → List Entry
  | .node c _ => possibleSiblingsT .bwd adj c
  | .frag o fi c j _ => possibleSiblingsT .bwd adj (⟨o, fi, j⟩ :: c)
  | .iter c n _ => possibleSiblingsT .bwd adj (⟨n, 0, 0⟩ :: c)

theorem mem_nestedS_comp (adj : Bool) (c : List TFrame) (k : List Node) (e' : TRef) (bb : Bool)
    (h : (Sib.el e', bb) ∈ (scanBwdS .bwd adj (.comp k) 0 c 0 k).1) :
    ∃ b', (Sib.el e', b') ∈ nestedS .bwd adj c (.comp k) := by
  simp only [nestedS]
  exact mem_ite_allProbably h _

/-- An element with a `slot` attribute in the children of a component renders no element
    instance in place (legacy.slot-attr.early.placement). -/

theorem rendT_slot_nosrc {O : AttrOracle} {c : List TFrame} {m : Node} {ts : List (Tree TRef)}
    (h : RendT O (.node c m) ts) : ∀ id tag as k, m = .el id tag as k → slotSkip c as = true →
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
    render of `RendT` of a target, (1) when nothing precedes an element instance in the render
    (`+`) or always (`~`), the search from its source contains what the search finds outside the
    target, and (2) the source of every preceding element instance (`~`), and of the previous
    one (`+`), is found by the search from its source. Elements with a `slot` attribute need no
    hypothesis: those the search skips are not rendered in place. -/
theorem rendT_walk {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendT O T L)
    (adj : Bool) : TOKT T →
    (∀ (B : List (Tree TRef)) (y : Tree TRef) (C : List (Tree TRef)), L = B ++ y :: C →
      ∀ e, y.info.src = some e → (adj = true → B = []) →
        ∀ z ∈ psExtT adj T, z ∈ possibleSiblingsT .bwd adj e.ctx) ∧
    (∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)) (y : Tree TRef)
      (C : List (Tree TRef)), L = A ++ x :: (B ++ y :: C) →
      ∀ e e', y.info.src = some e → x.info.src = some e' → (adj = true → B = []) →
        ∃ b, (Sib.el e', b) ∈ possibleSiblingsT .bwd adj e.ctx) := by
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
    have hT : TOKT (.frag (.cond fs pk) i c 0 f) := by
      simp [TOKT, Node.frag, Node.frags, hi]
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtT] at hz
    apply ihX B y C hL e he hB
    simp only [psExtT, psT_zero, contOfT]
    exact hz
  | eachNone => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @eachAlt c b a pk ts _ ih =>
    intro _
    have hT : TOKT (.frag (.each b (some a) pk) 1 c 0 a) := by
      simp [TOKT, Node.frag, Node.frags]
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtT] at hz
    apply ihX B y C hL e he hB
    simp only [psExtT, psT_zero, contOfT]
    simpa using hz
  | @eachIter c b a pk ts _ ih =>
    intro _
    have hT : TOKT (.iter c (.each b a pk) b) := Or.inl ⟨a, pk, rfl⟩
    obtain ⟨ihX, ihW⟩ := ih hT
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExtT] at hz
    apply ihX B y C hL e he hB
    simp only [psExtT, psT_zero, contOfT]
    simp [hz]
  | compOwn hG =>
    intro _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he; exact (foreign_all_src hG hL he).elim
    · intro A x B y C hL e e' _ he'; exact (foreign_all_src hG hL he').elim
  | @comp c k ts G _ hG ih =>
    intro _
    have hT : TOKT (.iter c (.comp k) k) := Or.inr rfl
    obtain ⟨ihX, ihW⟩ := ih hT
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hB z hz
        obtain ⟨A', B', hts, hA', _⟩ := mem_mid hP hQ (by simp [he]) hL
        apply ihX A' y B' hts e he (fun ha => by have := hB ha; rw [hA'] at this; simp at this; exact this.2)
        simp only [psExtT, psT_zero, contOfT]
        exact List.mem_append_right _ hz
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
    have hT' : TOKT (.frag n 0 c 0 b) := by
      rcases hT with ⟨a, pk, rfl⟩ | rfl <;> simp [TOKT, Node.frag, Node.frags]
    exact ih hT'
  | @iterMore c n b ts ts' h1 _ ih1 ih2 =>
    intro hT
    have hT' : TOKT (.frag n 0 c 0 b) := by
      rcases hT with ⟨a, pk, rfl⟩ | rfl <;> simp [TOKT, Node.frag, Node.frags]
    obtain ⟨ihX1, ihW1⟩ := ih1 hT'
    obtain ⟨ihX2, ihW2⟩ := ih2 hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2, hB'⟩ | ⟨C1, h1', _⟩
      · exact ihX2 B' y C h2 e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2 e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · -- `x` in a render of the body, `y` in a later one
          have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendT_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          rcases hT with ⟨a, pk, rfl⟩ | rfl
          · obtain ⟨b', hb'⟩ := mem_nestedS_each adj c b a pk e' bb (by simpa [scanTS] using hbb)
            refine ⟨b', hx _ ?_⟩
            simp only [psExtT, psT_zero, contOfT, ↓reduceIte, List.mem_append]
            exact Or.inl hb'
          · obtain ⟨b', hb'⟩ := mem_nestedS_comp adj c b e' bb (by simpa [scanTS] using hbb)
            refine ⟨b', hx _ ?_⟩
            simp only [psExtT, psT_zero, contOfT, List.mem_append]
            exact Or.inl hb'
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB
  | @iterApp c n b ts ts' h1 _ ih1 ih2 =>
    intro hT
    obtain ⟨ihX1, ihW1⟩ := ih1 hT
    obtain ⟨ihX2, ihW2⟩ := ih2 hT
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2, hB'⟩ | ⟨C1, h1', _⟩
      · exact ihX2 B' y C h2 e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2 e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · -- `x` in a render of the body, `y` in a later one
          have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendT_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          rcases hT with ⟨a, pk, rfl⟩ | rfl
          · obtain ⟨b', hb'⟩ := mem_nestedS_each adj c b a pk e' bb (by simpa [scanTS] using hbb)
            refine ⟨b', hx _ ?_⟩
            simp only [psExtT, psT_zero, contOfT, ↓reduceIte, List.mem_append]
            exact Or.inl hb'
          · obtain ⟨b', hb'⟩ := mem_nestedS_comp adj c b e' bb (by simpa [scanTS] using hbb)
            refine ⟨b', hx _ ?_⟩
            simp only [psExtT, psT_zero, contOfT, List.mem_append]
            exact Or.inl hb'
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB
  | @iterAround c k ts G _ hG ih =>
    intro hT
    obtain ⟨ihX, ihW⟩ := ih hT
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he hB z hz
        obtain ⟨A', B', hts, hA', _⟩ := mem_mid hP hQ (by simp [he]) hL
        exact ihX A' y B' hts e he (fun ha => by have := hB ha; rw [hA'] at this; simp at this; exact this.2) z hz
      · intro A x B y C hL e e' he he' hB
        obtain ⟨A', C', hts⟩ := mem_mid2 hP hQ (by simp [he']) (by simp [he]) hL
        exact ihW A' x B y C' hts e e' he he' hB
    · refine ⟨?_, ?_⟩
      · intro B y C hL e he; exact (nosrc_mem hN (x := y) (by rw [hL]; simp) (by simp [he])).elim
      · intro A x B y C hL e e' _ he'
        exact (nosrc_mem hN (x := x) (by rw [hL]; simp) (by simp [he'])).elim
  | text => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | nil => intro _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro hT
    have hT2 : TOKT (.frag o fi c (j + 1) ms) := by
      simp only [TOKT] at hT ⊢
      rw [← List.drop_drop, hT]; rfl
    obtain ⟨ihX1, ihW1⟩ := ih1 trivial
    obtain ⟨ihX2, ihW2⟩ := ih2 hT2
    have hnostop : (adj = true → ts1 = []) → (sibNodeS adj (⟨o, fi, j⟩ :: c) m).2 = false := by
      intro h0
      cases adj
      · exact sibNodeS_nostop _ m
      · cases hx : (sibNodeS true (⟨o, fi, j⟩ :: c) m).2
        · rfl
        · exact absurd (h0 rfl) (rendT_stop h1 (by simpa [scanTS] using sibNodeS_stop true _ m hx))
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2', hB'⟩ | ⟨C1, h1', _⟩
      · have hB0 : adj = true → ts1 = [] := fun ha => by
          have := hB ha; rw [hB'] at this; simp at this; exact this.1
        apply ihX2 B' y C h2' e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2)
        exact psT_shift adj o fi j c m ms hT (hnostop hB0) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2' e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendT_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          have hsl : ∀ id tag as k, m = .el id tag as k → slotSkip (⟨o, fi, j⟩ :: c) as = false := by
            intro id tag as k hm
            cases hsk : slotSkip (⟨o, fi, j⟩ :: c) as
            · rfl
            · exact (nosrc_mem (rendT_slot_nosrc h1 id tag as k hm hsk) (x := x)
                (by rw [h1']; simp) (by simp [he'])).elim
          obtain ⟨bb', hsn⟩ := sibNodeS_mem adj (⟨o, fi, j⟩ :: c) m hsl e' bb (by simpa [scanTS] using hbb)
          refine ⟨bb', hx _ ?_⟩
          simp only [psExtT]
          exact psT_first adj o fi j c m ms hT _ hsn
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB

/-! ## The document -/

/-- The children of an element of the document: a render of the fragment of an element, of the
    root or of the children of a component, with elements of a component's own markup before and
    after it, or a list with at most one element instance (sec-css-analysis-template). -/
def KidsOKT (O : AttrOracle) (L : List (Tree TRef)) : Prop :=
  (∃ (T : RTarget) (P R Q : List (Tree TRef)), L = P ++ R ++ Q ∧ NoSrc P ∧ NoSrc Q ∧ TOKT T ∧
    RendT O T R) ∨ Sparse L

/-- A tree whose children, at every level, satisfy `KidsOKT` (sec-css-analysis-template). -/
inductive FTT (O : AttrOracle) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} : KidsOKT O kids → (∀ k ∈ kids, FTT O k) →
      FTT O (.mk i kids)

theorem foreign_ftt (O : AttrOracle) {t : Tree TRef} (h : Foreign t) : FTT O t := by
  induction h with
  | @mk i kids _ _ hk ih =>
    exact FTT.mk (Or.inr (nosrc_sparse fun k hk' => foreign_src (hk k hk'))) ih

theorem around_ftt (O : AttrOracle) {ts G : List (Tree TRef)} (h : Around ts G)
    (hts : ∀ t ∈ ts, FTT O t)
    (hK : ∀ P Q, NoSrc P → NoSrc Q → KidsOKT O (P ++ ts ++ Q)) : ∀ t ∈ G, FTT O t := by
  induction h with
  | here => exact hts
  | @pad G P Q hP hQ _ ih =>
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact foreign_ftt O (hP t ht)
    · exact ih t ht
    · exact foreign_ftt O (hQ t ht)
  | @wrap G w _ _ hG ih =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine FTT.mk ?_ ih
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact hK P Q hP hQ
    · exact Or.inr (nosrc_sparse hN)

theorem rendT_ftt (O : AttrOracle) {tgt : RTarget} {ts : List (Tree TRef)} (h : RendT O tgt ts) :
    ∀ T ∈ ts, FTT O T := by
  induction h with
  | @el c id tag as k d ts b _ _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTT.mk (Or.inl ⟨.frag (.el id tag as k) 0 c 0 k, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by simp [TOKT, hk], hR⟩) ih
  | slotNone => intro T hT; simp at hT
  | @slotIn c id tag as k d ts G b w _ _ _ _ hR hG ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hinst : FTT O (.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts) :=
      FTT.mk (Or.inl ⟨.frag (.el id tag as k) 0 c 0 k, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
        by simp [TOKT, hk], hR⟩) ih
    have hG' := around_ftt O hG (by simpa using hinst)
      (fun P Q hP hQ => Or.inr (sparse_single _ hP hQ))
    refine FTT.mk ?_ hG'
    rcases around_split hG with ⟨P, Q, rfl, hP, hQ⟩ | hN
    · exact Or.inr (sparse_single _ hP hQ)
    · exact Or.inr (nosrc_sparse hN)
  | dynNone => intro T hT; simp at hT
  | @dyn c id rt as k d ts tag b _ hR ih =>
    intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.dyn id rt as k).frag 0 = k := by simp [Node.frag, Node.frags]
    exact FTT.mk (Or.inl ⟨.frag (.dyn id rt as k) 0 c 0 k, [], ts, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by simp [TOKT, hk], hR⟩) ih
  | condNone => intro T hT; simp at hT
  | cond _ _ ih => exact ih
  | eachNone => intro T hT; simp at hT
  | eachAlt _ ih => exact ih
  | eachIter _ ih => exact ih
  | compOwn hG => intro T hT; exact foreign_ftt O (hG T hT)
  | @comp c k ts G hR hG ih =>
    exact around_ftt O hG ih (fun P Q hP hQ =>
      Or.inl ⟨.iter c (.comp k) k, P, ts, Q, rfl, hP, hQ, Or.inr rfl, hR⟩)
  | html hG => intro T hT; exact foreign_ftt O (hG T hT)
  | iterOne _ ih => exact ih
  | iterMore _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT
  | iterApp _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT
  | @iterAround c k ts G hR hG ih =>
    exact around_ftt O hG ih (fun P Q hP hQ =>
      Or.inl ⟨.iter c (.comp k) k, P, ts, Q, rfl, hP, hQ, Or.inr rfl, hR⟩)
  | text => intro T hT; simp at hT
  | nil => intro T hT; simp at hT
  | cons _ _ ih1 ih2 =>
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 T hT
    · exact ih2 T hT

/-- The children of the parent of a position, with the position's element among them, satisfy
    `KidsOKT` (sec-css-analysis-template). -/
def ParentOKT (O : AttrOracle) (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ KidsOKT O (f.before.reverse ++ q.t :: f.after)

mutual

theorem treePos_parentOKT (O : AttrOracle) : ∀ (T : Tree TRef), FTT O T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOKT O q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk hK hk =>
        exact kidsPos_parentOKT O i ctx [] kids (by simpa using hK) hk q hq

theorem kidsPos_parentOKT (O : AttrOracle) : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)), KidsOKT O (before.reverse ++ ks) →
    (∀ k ∈ ks, FTT O k) → ∀ q ∈ kidsPos i ctx before ks, ParentOKT O q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hK, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_parentOKT O k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hK⟩
      · exact h
    · exact kidsPos_parentOKT O i ctx (k :: before) ks (by simpa using hK)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-- **Theorem (PossibleElementSiblings over-approximates the preceding siblings, with `slot`
    attributes, `{@html ...}` and the markup of components; sec-possibleelementsiblings,
    css.analysis.sibling).** For every template and every possible render `F` of it in `RendT`
    (components render their children any number of times, with their own markup around,
    between and inside the renders;
    an element with a `slot` attribute in the children of a component is rendered nowhere or
    inside an element of the component's markup; `{@html ...}` renders elements that are not
    element instances), placed under an element `top`, the hypothesis `SibHypDoc` holds for the
    analysis with step 2.c changed like step 2.f (`twiceP`). -/
theorem sibHypDoc_twice (O : AttrOracle) (t : List Node)
    (F : List (Tree TRef)) (hF : RendersT O t F) (top : Info TRef) (htop : top.src = none) :
    SibHypDoc twiceP (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hroot : (Node.root t).frag 0 = t := by simp [Node.frag, Node.frags]
  have hFT : FTT O (.mk top F) :=
    FTT.mk (Or.inl ⟨.frag (.root t) 0 [] 0 t, [], F, [], by simp, by simp [NoSrc], by simp [NoSrc],
      by simp [TOKT, hroot], hF⟩) (rendT_ftt O hF)
  rcases treePos_parentOKT O _ hFT [] p hp with rfl | ⟨f, rest, hctx, hK⟩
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
  rcases hK with ⟨T, P, R, Q, hL, hP, hQ, hT, hR⟩ | hS
  · obtain ⟨A', C', hR'⟩ := mem_mid2 hP hQ (by simp [hs]) (by simp [hpt]) hL.symm
    rw [hR'] at hR
    exact (rendT_walk hR (some cb == some Comb.next) hT).2 A' s xs.reverse pt C' rfl
      e e' hpt hs (fun ha => by
        rcases hcb with rfl | rfl
        · simp [h1 (hq'.2 rfl)]
        · exact absurd ha (by decide))
  · rcases hS _ _ _ _ _ rfl with h | h
    · rw [h] at hs; cases hs
    · rw [h] at hpt; cases hpt

/-! ## The document and pruning -/

/-- **The element instances of a render and their ancestors** (sec-ancestorelements): every tree
    of a render of a target satisfies `TA` with the element ancestors of the target. -/
theorem rendT_ta (O : AttrOracle) (S : List TRef) {tgt : RTarget} {ts : List (Tree TRef)}
    (h : RendT O tgt ts) : (∀ x ∈ elemsOf tgt, x ∈ S) → ∀ t ∈ ts, TA O S (baseOf tgt false) t := by
  induction h with
  | @el c id tag as k d ts b _ hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact inst_ta O S b (hS _ (by simp [elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
  | slotNone => intro _ t ht; simp at ht
  | @slotIn c id tag as k d ts G b w _ hws hwb hA _ hG ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hi := inst_ta O S b (hS _ (by simp [elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hG' := around_ta O S hG _ (by simpa using hi)
    refine TA.mk (fun h => by simp [hwb] at h) (fun e he => by simp [hws] at he)
      (fun e he => by simp [hws] at he) (fun k hk => ?_)
    simp only [hws]
    exact hG' k hk
  | dynNone => intro _ t ht; simp at ht
  | @dyn c id rt as k d ts tag b hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hmem : (⟨.dyn id rt as k, c⟩ : TRef) ∈ S := hS _ (by simp [elemsOf, nodeElems])
    have hk := ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx)
    refine TA.mk (fun _ => rfl) ?_ (fun e he => by simp only [Option.some.injEq] at he; subst he; rfl)
      (fun t ht => ?_)
    · intro e he
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨hmem, hA, Or.inr rfl⟩
    · have := hk t ht
      simpa [baseOf, ancestorElements, Node.isElement] using this
  | condNone => intro _ t ht; simp at ht
  | @cond c fs pk i f ts hi _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
        simp only [elemsOf, nodeElems]
        exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx))) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | eachNone => intro _ t ht; simp at ht
  | @eachAlt c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
      simp [elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | @eachIter c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inl hx)) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | compOwn hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | @comp c k ts G _ hG ih =>
    intro hS
    have hts := ih (fun x hx => hS x (by simpa [elemsOf, nodeElems] using hx))
    refine around_ta O S hG _ (fun t ht => ?_)
    have := hts t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | html hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | iterOne _ ih => intro hS t ht; exact ih hS t ht
  | iterMore _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 hS t ht
    · exact ih2 hS t ht
  | iterApp _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 hS t ht
    · exact ih2 hS t ht
  | iterAround _ hG ih =>
    intro hS
    exact around_ta O S hG _ (ih hS)
  | text => intro _ t ht; simp at ht
  | nil => intro _ t ht; simp at ht
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)) t ht
    · have := ih2 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)) t ht
      simp only [baseOf] at this ⊢
      rwa [ancestorElements_frame o fi (j + 1) fi j c false] at this

/-- **The document of a render satisfies `GoodI` at every position**
    (sec-css-analysis-template, sec-ancestorelements). -/
theorem goodI_of_rendersT (O : AttrOracle) (t : List Node) (F : List (Tree TRef))
    (hF : RendersT O t F) (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (.mk top F), GoodI O (elements t) p.t p.ctx := by
  have hS : ∀ x ∈ elemsOf (.frag (.root t) 0 [] 0 t), x ∈ elements t := fun x hx => by
    simpa [elemsOf, elements, nodeElems] using hx
  have hR := rendT_ta O (elements t) hF hS
  have hta : TA O (elements t) [] (.mk top F) := by
    refine TA.mk (fun h => by simp [htopb] at h) (fun e he => by simp [htop] at he)
      (fun e he => by simp [htop] at he) (fun k hk => ?_)
    simp only [htop]
    have := hR k hk
    simpa [baseOf, ancestorElements, Node.isElement] using this
  exact ta_treePos O _ hta [] rfl


/-- **Theorem (pruning is sound for components that render their children more than once,
    without sibling combinators; sec-prunestylesheet, the NOTE of sec-css-selector-analysis).**
    For every render of `RendT` (components render their children any number of times, with
    their own markup around, between and inside the renders), the analysis of the specification
    (`pruneSlot`) keeps every
    complex selector of the extended fragment without `+` and `~` that matches an element, each
    of its relative selectors matching an element instance. -/
theorem prune_sound_twice_nosib (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels) (hnosib : ¬ SibsIn c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersT O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_doc slotP O o t sheet sel block hrule c hc hne hok hab hT (.mk top F)
    (goodI_of_rendersT O t F hF top htop htopb) req hreq (fun h => absurd h hnosib) p hp hm fuel sx

/-- **Theorem (pruning with step 2.c changed like step 2.f is sound for components that render
    their children more than once, sec-prunestylesheet).** With `twiceP`, PruneStyleSheet keeps
    every complex selector of the extended fragment, sibling combinators included, that matches an
    element of a render of `RendT`. -/
theorem prune_sound_twice (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersT O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneTwice sheet t fuel sx).used :=
  prune_sound_doc twiceP O o t sheet sel block hrule c hc hne hok hab hT (.mk top F)
    (goodI_of_rendersT O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_twice O t F hF top htop) p hp hm fuel sx

/-! ## What the search of the specification misses -/

/-- Everything `possibleSiblingsT` finds is found by the search of the specification
    (`possibleSiblingsS`) or by NestedSiblings of a component whose children contain the start of
    the search (sec-possibleelementsiblings step 2.c). Only this inclusion is proved: the converse
    does not hold in general (the search can return before it reaches the frame of a component). -/
theorem psT_sub (adj : Bool) : ∀ (c : List TFrame) (z : Entry), z ∈ possibleSiblingsT .bwd adj c →
    z ∈ possibleSiblingsS .bwd adj c ∨
    ∃ pre f rest k, c = pre ++ f :: rest ∧ f.owner = .comp k ∧ z ∈ nestedS .bwd adj rest (.comp k)
  | [], z, h => by simp [possibleSiblingsT] at h
  | f :: rest, z, h => by
    rw [psT_cons] at h
    rw [psS_cons]
    split at h
    · rename_i hs
      simp only [hs, ↓reduceIte]
      exact Or.inl h
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases f with ⟨o, fi, idx⟩
        have lift : z ∈ possibleSiblingsT .bwd adj rest →
            z ∈ possibleSiblingsS .bwd adj rest ∨ ∃ pre f' rest' k,
              (⟨o, fi, idx⟩ :: rest : List TFrame) = pre ++ f' :: rest' ∧ f'.owner = .comp k ∧
                z ∈ nestedS .bwd adj rest' (.comp k) := by
          intro hz
          rcases psT_sub adj rest z hz with hz | ⟨pre, f', rest', k, hc, hk, hn⟩
          · exact Or.inl hz
          · exact Or.inr ⟨⟨o, fi, idx⟩ :: pre, f', rest', k, by simp [hc], hk, hn⟩
        cases o with
        | comp k =>
          simp only [contOfT, contOfS, List.mem_append] at h ⊢
          rcases h with h | h
          · exact Or.inr ⟨[], ⟨.comp k, fi, idx⟩, rest, k, rfl, rfl, h⟩
          · rcases lift h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        | cond fs pk =>
          simp only [contOfT, contOfS] at h ⊢
          rcases lift h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        | each b a pk =>
          simp only [contOfT, contOfS, List.mem_append] at h ⊢
          rcases h with h | h
          · exact Or.inl (Or.inr (Or.inl h))
          · rcases lift h with h | h
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr h
        | _ => simp [contOfT] at h

/-- **Theorem (what the search of the specification finds when components render their children
    more than once, sec-possibleelementsiblings).** For every render of `RendT`, the source of the
    previous sibling (`+`) and of every preceding sibling (`~`) of an element instance is found
    by PossibleElementSiblings as the specification states it, with step 2.a.i corrected and the
    correction of step 4.b (`possibleSiblingsS`), or else by NestedSiblings of a component whose
    children contain the element's source (`f` in its context). This bounds what the specified
    search can miss: only elements that NestedSiblings of an enclosing component finds. It does
    not characterize what is missed (the second disjunct can hold for elements the search also
    finds, and with `~` it holds for almost every element of the enclosing component's
    children). -/
theorem sibHypDoc_twice_spec (O : AttrOracle) (t : List Node)
    (F : List (Tree TRef)) (hF : RendersT O t F) (top : Info TRef) (htop : top.src = none) :
    ∀ p ∈ treePos [] (.mk top F), ∀ e, p.info.src = some e →
      ∀ cb : Comb, (cb = .next ∨ cb = .sub) → ∀ q ∈ combCands (some cb) p, ∀ e', q.info.src = some e' →
        (∃ b, (Sib.el e', b) ∈ possibleSiblingsS .bwd (some cb == some Comb.next) e.ctx) ∨
        ∃ pre f rest k b, e.ctx = pre ++ f :: rest ∧ f.owner = .comp k ∧
          (Sib.el e', b) ∈ nestedS .bwd (some cb == some Comb.next) rest (.comp k) := by
  intro p hp e he cb hcb q hq e' he'
  obtain ⟨b, hb⟩ := sibHypDoc_twice O t F hF top htop p hp e he cb hcb q hq e' he'
  rcases psT_sub _ e.ctx _ hb with h | ⟨pre, f, rest, k, hc, hk, hn⟩
  · exact Or.inl ⟨b, h⟩
  · exact Or.inr ⟨pre, f, rest, k, b, hc, hk, hn⟩

/-! ## `<C><i></i></C>` with `i + i` -/

/-- `ExtCounter.twice_counter`: with step 2.c changed like step 2.f, `i + i` is kept for
    `<C><i></i></C>` in the render `<i></i><i></i>` (`prune_sound_twice`, every hypothesis
    discharged), while the specification removes it. -/
theorem tTwice_kept (fuel : Nat) (sx : Bool) :
    (ExtCounter.nextSel "i" "i").id ∈ (pruneTwice (ExtCounter.nextSheet "i" "i") ExtCounter.tTwice fuel sx).used := by
  open ExtCounter in
  have hi : RendT noJs (.node [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩] iEl) [iInstC] :=
    RendT.el true (by simp [slotSkip, hasSlotAttr]) (fun _ _ h => by simp at h) RendT.nil
  open ExtCounter in
  have hf : RendT noJs (.frag compI 0 [⟨.root tTwice, 0, 0⟩] 0 [iEl]) [iInstC] := by
    simpa using RendT.cons hi (RendT.nil (o := compI) (fi := 0) (c := [⟨.root tTwice, 0, 0⟩]) (j := 1))
  open ExtCounter in
  have hc : RendT noJs (.node [⟨.root tTwice, 0, 0⟩] compI) [iInstC, iInstC] :=
    RendT.comp (RendT.iterMore hf (RendT.iterOne hf)) Around.here
  open ExtCounter in
  have hR : RendersT noJs tTwice [iInstC, iInstC] := by
    simpa [RendersT, tTwice] using RendT.cons hc (RendT.nil (o := .root tTwice) (fi := 0) (c := []) (j := 1))
  open ExtCounter in
  refine prune_sound_twice noJs Opq.none tTwice (nextSheet "i" "i") [nextSel "i" "i"] [.decl "color" "red"]
    (by simp [nextSheet]) (nextSel "i" "i") (by simp) (by simp [nextSel]) ?hok ?hab ?hT [iInstC, iInstC]
    hR topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨iInstC, [⟨topI, [iInstC], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [ExtCounter.nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, ExtCounter.nextSheet, ExtCounter.nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, ExtCounter.tTwice, ExtCounter.compI, ExtCounter.iEl] at hx
    subst hx
    exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, ExtCounter.iInstC, ExtCounter.topI]
  case hm =>
    simp [matchesWith, ExtCounter.nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, ExtCounter.iInstC, ciEq]

#guard (pruneTwice (ExtCounter.nextSheet "i" "i") ExtCounter.tTwice).used.contains 10
#guard (pruneSlot (ExtCounter.nextSheet "i" "i") ExtCounter.tTwice).used == []

end SvelteStyle.Integ
