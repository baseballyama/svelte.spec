/-
  Annex D.8 (SvelteStyle): the corrected PossibleElementSiblings over-approximates the preceding
  siblings of the possible renders of every template whose elements have no `slot` attribute and
  whose components render their children exactly once, in place: templates with if, each, await
  and key blocks, `svelte:element` and components (sec-possibleelementsiblings,
  sec-css-analysis-template). So pruning is sound with sibling combinators on such templates
  without a hypothesis on the analysis (`prune_sound_sib`). The three ways in which the hypotheses
  are needed are shown by counterexamples in `ExtCounter.lean`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullLiterals

namespace SvelteStyle

/-! ## Possible renders in which components render their children exactly once -/

/-- The possible renders of a template in which every component renders its children exactly
    once, in place (sec-css-analysis-template; the assumption that the NOTE of
    sec-css-selector-analysis states for PossibleElementSiblings: "a component ... renders its
    children once, in place"). It is `RendC` without the renders in which a component renders
    nothing (`compNone`) or its children more than once. -/
inductive RendE (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      AttrsOK O as d → RendE O (.frag (.el id tag as k) 0 c 0 k) ts →
      RendE O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendE O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendE O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      RendE O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendE O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendE O (.frag (.cond fs pk) i c 0 f) ts →
      RendE O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendE O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendE O (.frag (.each b (some a) pk) 1 c 0 a) ts → RendE O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendE O (.iter c (.each b a pk) b) ts → RendE O (.node c (.each b a pk)) ts
  | comp {c : List TFrame} {k : List Node} {ts : List (Tree TRef)} :
      RendE O (.frag (.comp k) 0 c 0 k) ts → RendE O (.node c (.comp k)) ts
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendE O (.frag n 0 c 0 b) ts → RendE O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendE O (.frag n 0 c 0 b) ts → RendE O (.iter c n b) ts' → RendE O (.iter c n b) (ts ++ ts')
  | text {c : List TFrame} : RendE O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendE O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendE O (.node (⟨o, fi, j⟩ :: c) m) ts1 → RendE O (.frag o fi c (j + 1) ms) ts2 →
      RendE O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)

/-- The possible renders of a template in which every component renders its children exactly
    once (sec-css-analysis-template). -/
def RendersE (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  RendE O (.frag (.root t) 0 [] 0 t) F

/-- Every such render is a possible render with components (`RendC`). -/
theorem rendE_rendC {O : AttrOracle} {tgt : RTarget} {ts : List (Tree TRef)} (h : RendE O tgt ts) :
    RendC O tgt ts := by
  induction h with
  | el b hA _ ih => exact .el b hA ih
  | dynNone => exact .dynNone
  | dyn tag b hA _ ih => exact .dyn tag b hA ih
  | condNone h => exact .condNone h
  | cond hi _ ih => exact .cond hi ih
  | eachNone => exact .eachNone
  | eachAlt _ ih => exact .eachAlt ih
  | eachIter _ ih => exact .eachIter ih
  | comp _ ih => exact .comp (.iterOne ih)
  | iterOne _ ih => exact .iterOne ih
  | iterMore _ _ ih1 ih2 => exact .iterMore ih1 ih2
  | text => exact .text
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-! ## The scans of NestedSiblings on a render target -/

/-- The backward scan of step 4.b of NestedSiblings (sec-possibleelementsiblings) that
    corresponds to a render target: a node, the nodes of a fragment from an index, the body of an
    each block. -/
def scanT (adj : Bool) : RTarget → List Entry × Bool
  | .node c m => scanOneFix .bwd adj c m
  | .frag o fi c j ns => scanBwdFix .bwd adj o fi c j ns
  | .iter c n b => scanBwdFix .bwd adj n 0 c 0 b

theorem hasDef_allProbably (m : List Entry) : hasDef (allProbably m) = false := by
  simp [hasDef, allProbably]

theorem hasDef_append (a b : List Entry) : hasDef (a ++ b) = (hasDef a || hasDef b) := by
  simp [hasDef]

theorem mem_allProbably {m : List Entry} {s : Sib} {b : Bool} (h : (s, b) ∈ m) :
    (s, false) ∈ allProbably m := by
  simp only [allProbably, List.mem_map]
  exact ⟨(s, b), h, rfl⟩

/-- An entry of `m` stays in the mapping after step 5 of NestedSiblings, as probably. -/
theorem mem_ite_allProbably {m : List Entry} {s : Sib} {b : Bool} (h : (s, b) ∈ m) (x : Bool) :
    ∃ b', (s, b') ∈ (if x then m else allProbably m) := by
  cases x
  · exact ⟨false, by simpa using mem_allProbably h⟩
  · exact ⟨b, by simpa using h⟩

theorem scanOneFix_el (adj : Bool) (c : List TFrame) (id : Nat) (tag : String) (as : List Attr)
    (k : List Node) :
    scanOneFix .bwd adj c (.el id tag as k) = ([(.el ⟨.el id tag as k, c⟩, true)], adj) := by
  rw [scanOneFix]

theorem scanOneFix_dyn (adj : Bool) (c : List TFrame) (id : Nat) (rt : Option String)
    (as : List Attr) (k : List Node) :
    scanOneFix .bwd adj c (.dyn id rt as k) = ([(.el ⟨.dyn id rt as k, c⟩, false)], false) := by
  rw [scanOneFix]

theorem scanOneFix_cond (adj : Bool) (c : List TFrame) (fs : List (Option (List Node))) (pk : Nat) :
    scanOneFix .bwd adj c (.cond fs pk) =
      ((if (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).2 then (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).1
        else allProbably (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).1),
       adj && hasDef (if (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).2 then (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).1
        else allProbably (nestedFragsFix .bwd adj (.cond fs pk) c 0 fs).1)) := by
  rw [scanOneFix]

theorem scanOneFix_each (adj : Bool) (c : List TFrame) (b : List Node) (a : Option (List Node)) (pk : Nat) :
    scanOneFix .bwd adj c (.each b a pk) =
      ((if hasDef (scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 && (nestedOptFix .bwd adj (.each b a pk) c 1 a).2
        then (scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptFix .bwd adj (.each b a pk) c 1 a).1
        else allProbably ((scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptFix .bwd adj (.each b a pk) c 1 a).1)),
       adj && hasDef (if hasDef (scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 && (nestedOptFix .bwd adj (.each b a pk) c 1 a).2
        then (scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptFix .bwd adj (.each b a pk) c 1 a).1
        else allProbably ((scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1 ++ (nestedOptFix .bwd adj (.each b a pk) c 1 a).1))) := by
  rw [scanOneFix]

theorem scanOneFix_comp (adj : Bool) (c : List TFrame) (k : List Node) :
    scanOneFix .bwd adj c (.comp k) =
      ((.comp, false) :: (if hasDef (scanBwdFix .bwd adj (.comp k) 0 c 0 k).1 then (scanBwdFix .bwd adj (.comp k) 0 c 0 k).1
        else allProbably (scanBwdFix .bwd adj (.comp k) 0 c 0 k).1), false) := by
  rw [scanOneFix]

theorem scanOneFix_text (adj : Bool) (c : List TFrame) : scanOneFix .bwd adj c .text = ([], false) := by
  rw [scanOneFix] <;> simp

theorem scanBwdFix_nil (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (j : Nat) :
    scanBwdFix .bwd adj o fi c j [] = ([], false) := by
  rw [scanBwdFix]

theorem scanBwdFix_cons (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) (j : Nat) (m : Node)
    (ms : List Node) :
    scanBwdFix .bwd adj o fi c j (m :: ms) =
      (if (scanBwdFix .bwd adj o fi c (j + 1) ms).2 then ((scanBwdFix .bwd adj o fi c (j + 1) ms).1, true)
       else ((scanBwdFix .bwd adj o fi c (j + 1) ms).1 ++ (scanOneFix .bwd adj (⟨o, fi, j⟩ :: c) m).1,
         (scanOneFix .bwd adj (⟨o, fi, j⟩ :: c) m).2)) := by
  rw [scanBwdFix]

theorem nestedOptFix_none (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    nestedOptFix .bwd adj n c i none = ([], false) := by
  rw [nestedOptFix]

theorem nestedOptFix_some (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) (f : List Node) :
    nestedOptFix .bwd adj n c i (some f) =
      ((scanBwdFix .bwd adj n i c 0 f).1, hasDef (scanBwdFix .bwd adj n i c 0 f).1) := by
  rw [nestedOptFix]

theorem nestedFragsFix_nil (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) :
    nestedFragsFix .bwd adj n c i [] = ([], true) := by
  rw [nestedFragsFix]

theorem nestedFragsFix_cons (adj : Bool) (n : Node) (c : List TFrame) (i : Nat) (f : Option (List Node))
    (fs : List (Option (List Node))) :
    nestedFragsFix .bwd adj n c i (f :: fs) =
      ((nestedOptFix .bwd adj n c i f).1 ++ (nestedFragsFix .bwd adj n c (i + 1) fs).1,
       (nestedOptFix .bwd adj n c i f).2 && (nestedFragsFix .bwd adj n c (i + 1) fs).2) := by
  rw [nestedFragsFix]

/-! ## Facts about the scans -/

theorem nestedFragsFix_none (adj : Bool) (n : Node) (c : List TFrame) :
    ∀ (fs : List (Option (List Node))) (i : Nat), none ∈ fs → (nestedFragsFix .bwd adj n c i fs).2 = false
  | [], _, h => by simp at h
  | f :: fs, i, h => by
    rw [nestedFragsFix_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [nestedOptFix_none]
    · simp [nestedFragsFix_none adj n c fs (i + 1) h]

theorem nestedFragsFix_get (adj : Bool) (n : Node) (c : List TFrame) :
    ∀ (fs : List (Option (List Node))) (i k : Nat) (f : List Node), fs[k]? = some (some f) →
      ((nestedFragsFix .bwd adj n c i fs).2 = true → hasDef (scanBwdFix .bwd adj n (i + k) c 0 f).1 = true) ∧
      ∀ x, x ∈ (scanBwdFix .bwd adj n (i + k) c 0 f).1 → x ∈ (nestedFragsFix .bwd adj n c i fs).1
  | [], _, _, _, h => by simp at h
  | g :: fs, i, k, f, h => by
    rw [nestedFragsFix_cons]
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [nestedOptFix_some, Nat.add_zero, Bool.and_eq_true, List.mem_append]
      exact ⟨fun h => h.1, fun x hx => Or.inl hx⟩
    · simp only [List.getElem?_cons_succ] at h
      have ih := nestedFragsFix_get adj n c fs (i + 1) k f h
      rw [show i + 1 + k = i + (k + 1) by omega] at ih
      simp only [Bool.and_eq_true, List.mem_append]
      exact ⟨fun h => ih.1 h.2, fun x hx => Or.inr (ih.2 x hx)⟩

theorem scanOneFix_stop_def (adj : Bool) (c : List TFrame) (m : Node) :
    (scanOneFix .bwd adj c m).2 = true → hasDef (scanOneFix .bwd adj c m).1 = true := by
  cases m with
  | el => rw [scanOneFix_el]; simp [hasDef]
  | dyn => rw [scanOneFix_dyn]; simp
  | cond fs pk => rw [scanOneFix_cond]; simp only [Bool.and_eq_true]; exact fun h => h.2
  | each b a pk => rw [scanOneFix_each]; simp only [Bool.and_eq_true]; exact fun h => h.2
  | comp k => rw [scanOneFix_comp]; simp
  | html => rw [scanOneFix] <;> simp
  | text => rw [scanOneFix_text]; simp
  | root k => rw [scanOneFix] <;> simp

theorem scanBwdFix_stop_def (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ns : List Node) (j : Nat), (scanBwdFix .bwd adj o fi c j ns).2 = true →
      hasDef (scanBwdFix .bwd adj o fi c j ns).1 = true
  | [], j => by simp [scanBwdFix_nil]
  | m :: ms, j => by
    rw [scanBwdFix_cons]
    have ih := scanBwdFix_stop_def adj o fi c ms (j + 1)
    split
    · rename_i h; simp only; exact fun _ => ih h
    · simp only [hasDef_append]
      intro h
      simp [scanOneFix_stop_def adj _ m h]

theorem scanOneFix_nostop (c : List TFrame) (m : Node) : (scanOneFix .bwd false c m).2 = false := by
  cases m with
  | el => rw [scanOneFix_el]
  | dyn => rw [scanOneFix_dyn]
  | cond fs pk => rw [scanOneFix_cond]; simp
  | each b a pk => rw [scanOneFix_each]; simp
  | comp k => rw [scanOneFix_comp]
  | html => rw [scanOneFix] <;> simp
  | text => rw [scanOneFix_text]
  | root k => rw [scanOneFix] <;> simp

theorem scanBwdFix_nostop (o : Node) (fi : Nat) (c : List TFrame) :
    ∀ (ns : List Node) (j : Nat), (scanBwdFix .bwd false o fi c j ns).2 = false
  | [], j => by simp [scanBwdFix_nil]
  | m :: ms, j => by
    rw [scanBwdFix_cons, scanBwdFix_nostop o fi c ms (j + 1)]
    simp [scanOneFix_nostop]

theorem scanT_nostop (T : RTarget) : (scanT false T).2 = false := by
  cases T with
  | node c m => exact scanOneFix_nostop c m
  | frag o fi c j ns => exact scanBwdFix_nostop o fi c ns j
  | iter c n b => exact scanBwdFix_nostop n 0 c b 0

/-! ## A definitely entry means a nonempty render -/

/-- **A definitely entry of a scan means that every render of the target is nonempty**
    (sec-possibleelementsiblings, step 2.a.ii.3 and step 4.b of NestedSiblings): this is what
    makes it sound for the adjacent search to stop at it, when components render their children. -/
theorem rendE_def {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendE O T L) :
    hasDef (scanT true T).1 = true → L ≠ [] := by
  induction h with
  | el => intro _; simp
  | dynNone => simp [scanT, scanOneFix_dyn, hasDef]
  | dyn => intro _; simp
  | @condNone c fs pk hn =>
    simp only [scanT, scanOneFix_cond, nestedFragsFix_none true _ c fs 0 hn]
    simp [hasDef_allProbably]
  | @cond c fs pk i f ts hi _ ih =>
    simp only [scanT, scanOneFix_cond]
    intro hd
    split at hd
    · rename_i hex
      have := (nestedFragsFix_get true (.cond fs pk) c fs 0 i f hi).1 hex
      rw [Nat.zero_add] at this
      exact ih this
    · simp [hasDef_allProbably] at hd
  | eachNone => simp [scanT, scanOneFix_each, nestedOptFix_none, hasDef_allProbably]
  | @eachAlt c b a pk ts _ ih =>
    simp only [scanT, scanOneFix_each, nestedOptFix_some]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih hex.2
    · simp [hasDef_allProbably] at hd
  | @eachIter c b a pk ts _ ih =>
    simp only [scanT, scanOneFix_each]
    intro hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true] at hex
      exact ih hex.1
    · simp [hasDef_allProbably] at hd
  | @comp c k ts _ ih =>
    simp only [scanT, scanOneFix_comp]
    intro hd
    split at hd
    · rename_i hex; exact ih hex
    · simp [hasDef, allProbably] at hd
  | iterOne _ ih => exact ih
  | @iterMore c n b ts ts' _ _ ih1 _ =>
    intro hd
    have := ih1 hd
    simp [this]
  | text => simp [scanT, scanOneFix_text, hasDef]
  | nil => simp [scanT, scanBwdFix_nil, hasDef]
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    simp only [scanT, scanBwdFix_cons]
    intro hd
    split at hd
    · have := ih2 hd; simp [this]
    · simp only [hasDef_append, Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · have := ih2 hd; simp [this]
      · have := ih1 hd; simp [this]

theorem rendE_stop {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendE O T L) :
    (scanT true T).2 = true → L ≠ [] := by
  intro hs
  apply rendE_def h
  cases T with
  | node c m => exact scanOneFix_stop_def true c m hs
  | frag o fi c j ns => exact scanBwdFix_stop_def true o fi c ns j hs
  | iter c n b => exact scanBwdFix_stop_def true n 0 c b 0 hs

/-! ## The last elements of a render are found by the scan -/

theorem split_app {α : Type} {ts1 ts2 A B : List α} {x : α} (h : ts1 ++ ts2 = A ++ x :: B) :
    (∃ A', ts2 = A' ++ x :: B ∧ A = ts1 ++ A') ∨ (∃ B1, ts1 = A ++ x :: B1 ∧ B = B1 ++ ts2) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact Or.inl ⟨a', h2, h1⟩
  · rcases c' with _ | ⟨y, c''⟩
    · exact Or.inl ⟨[], by simpa using h2.symm, by simpa using h1.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr ⟨c'', h1, rfl⟩

theorem single_split {α : Type} {t x : α} {A B : List α} (h : [t] = A ++ x :: B) :
    x = t ∧ A = [] ∧ B = [] := by
  rcases A with _ | ⟨a, A⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨h.1.symm, rfl, h.2.symm⟩
  · simp at h

/-- **The scan finds the last elements of a render** (sec-possibleelementsiblings, step 4.b of
    NestedSiblings): for every render of a target, the source of each of its element instances
    (`~`), and of the last one (`+`), is among the entries of the scan of the target. -/
theorem rendE_last {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendE O T L)
    (adj : Bool) : ∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)), L = A ++ x :: B →
      ∀ e', x.info.src = some e' → (adj = true → B = []) → ∃ b, (Sib.el e', b) ∈ (scanT adj T).1 := by
  induction h with
  | @el c id tag as k d ts b _ _ _ =>
    intro A x B hL e' he _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨true, by simp [scanT, scanOneFix_el]⟩
  | dynNone => intro A x B hL; simp at hL
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro A x B hL e' he _
    obtain ⟨rfl, -, -⟩ := single_split hL
    simp only [Tree.info, Option.some.injEq] at he
    subst he
    exact ⟨false, by simp [scanT, scanOneFix_dyn]⟩
  | condNone => intro A x B hL; simp at hL
  | @cond c fs pk i f ts hi _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b, hb⟩ := ih A x B hL e' he hB
    have hm := (nestedFragsFix_get adj (.cond fs pk) c fs 0 i f hi).2 _ (by rw [Nat.zero_add]; exact hb)
    simp only [scanT, scanOneFix_cond]
    exact mem_ite_allProbably hm _
  | eachNone => intro A x B hL; simp at hL
  | @eachAlt c b a pk ts _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b', hb⟩ := ih A x B hL e' he hB
    simp only [scanT] at hb
    simp only [scanT, scanOneFix_each, nestedOptFix_some]
    split
    · exact ⟨b', List.mem_append_right _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_right _ hb)⟩
  | @eachIter c b a pk ts _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b', hb⟩ := ih A x B hL e' he hB
    simp only [scanT, scanOneFix_each]
    split
    · exact ⟨b', List.mem_append_left _ hb⟩
    · exact ⟨false, mem_allProbably (List.mem_append_left _ hb)⟩
  | @comp c k ts _ ih =>
    intro A x B hL e' he hB
    obtain ⟨b', hb⟩ := ih A x B hL e' he hB
    simp only [scanT, scanOneFix_comp]
    obtain ⟨b'', h⟩ := mem_ite_allProbably hb (hasDef (scanBwdFix .bwd adj (.comp k) 0 c 0 k).1)
    exact ⟨b'', List.mem_cons_of_mem _ h⟩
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
    simp only [scanT, scanBwdFix_cons]
    rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
    · obtain ⟨b', hb⟩ := ih2 A' x B h2' e' he hB
      split
      · exact ⟨b', hb⟩
      · exact ⟨b', List.mem_append_left _ hb⟩
    · have hs2 : (scanBwdFix .bwd adj o fi c (j + 1) ms).2 = false := by
        cases adj
        · exact scanBwdFix_nostop o fi c ms (j + 1)
        · have hts2 : ts2 = [] := by have := hB rfl; rw [hB1] at this; simp at this; exact this.2
          cases hx : (scanBwdFix .bwd true o fi c (j + 1) ms).2
          · rfl
          · exact absurd hts2 (rendE_stop h2 (by simpa [scanT] using hx))
      obtain ⟨b', hb⟩ := ih1 A x B1 h1' e' he
        (fun ha => by have := hB ha; rw [hB1] at this; simp at this; exact this.1)
      rw [hs2]
      exact ⟨b', List.mem_append_right _ hb⟩

/-! ## Step 2 of PossibleElementSiblings, frame by frame -/

/-- What PossibleElementSiblings adds after the scan of step 2.a of the frame `f` when the scan
    does not return: steps 2.b-2.f (sec-possibleelementsiblings). -/
def contOf (adj : Bool) (f : TFrame) (rest : List TFrame) : List Entry :=
  match f.owner with
  | .comp _ => possibleSiblingsFix .bwd adj rest
  | .cond .. => possibleSiblingsFix .bwd adj rest
  | o@(.each ..) =>
    (if f.fi = 0 then nestedFix .bwd adj rest o else []) ++ possibleSiblingsFix .bwd adj rest
  | _ => []

theorem ps_cons (adj : Bool) (f : TFrame) (rest : List TFrame) :
    possibleSiblingsFix .bwd adj (f :: rest) =
      (if (sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).2
       then (sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1
       else (sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before).1 ++ contOf adj f rest) := by
  rw [possibleSiblingsFix]
  simp only [contOf]
  rcases sibScanFix .bwd adj f rest (fun k => f.idx - 1 - k) 0 f.before with ⟨m, stop⟩
  simp only
  split
  · rfl
  · rcases f with ⟨o, fi, idx⟩
    cases o <;> simp

/-- The step of 2.a of PossibleElementSiblings for one node (sec-possibleelementsiblings). -/
def sibNode (adj : Bool) (c : List TFrame) (n : Node) : List Entry × Bool :=
  match n with
  | .el _ _ as _ => if hasSlotAttr as then ([], false) else ([(.el ⟨n, c⟩, true)], adj)
  | .dyn .. => ([(.el ⟨n, c⟩, false)], false)
  | .comp _ => ((.comp, false) :: nestedFix .bwd adj c n, false)
  | .cond .. | .each .. => (nestedFix .bwd adj c n, adj && hasDef (nestedFix .bwd adj c n))
  | .html => ([(.comp, false)], false)
  | _ => ([], false)

theorem sibScan_cons (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat) (k : Nat)
    (n : Node) (ns : List Node) :
    sibScanFix .bwd adj f rest ix k (n :: ns) =
      (if (sibNode adj ({ f with idx := ix k } :: rest) n).2
       then ((sibNode adj ({ f with idx := ix k } :: rest) n).1, true)
       else ((sibNode adj ({ f with idx := ix k } :: rest) n).1 ++ (sibScanFix .bwd adj f rest ix (k + 1) ns).1,
         (sibScanFix .bwd adj f rest ix (k + 1) ns).2)) := by
  cases n with
  | el id tag as k => cases hs : hasSlotAttr as <;> cases adj <;> simp [sibScanFix, sibNode, hs]
  | cond fs pk =>
    simp only [sibScanFix, sibNode]
    rfl
  | each b a pk =>
    simp only [sibScanFix, sibNode]
    rfl
  | _ => simp [sibScanFix, sibNode]

theorem sibNode_eq (adj : Bool) (c : List TFrame) (m : Node)
    (h : ∀ x ∈ nodeElems c m, hasSlotAttr x.node.attrs = false) :
    sibNode adj c m = scanOneFix .bwd adj c m := by
  cases m with
  | el id tag as k =>
    have : hasSlotAttr as = false := h ⟨.el id tag as k, c⟩ (by simp [nodeElems])
    simp [sibNode, this, scanOneFix_el]
  | dyn => simp [sibNode, scanOneFix_dyn]
  | cond fs pk => simp only [sibNode, nestedFix, scanOneFix_cond]
  | each b a pk => simp only [sibNode, nestedFix, scanOneFix_each]
  | comp k => simp only [sibNode, nestedFix, scanOneFix_comp]
  | html => simp only [sibNode]; rw [scanOneFix] <;> simp
  | text => simp [sibNode, scanOneFix_text]
  | root k => simp only [sibNode]; rw [scanOneFix] <;> simp

theorem sibNode_stop (adj : Bool) (c : List TFrame) (m : Node) :
    (sibNode adj c m).2 = true → (scanOneFix .bwd adj c m).2 = true := by
  cases m with
  | el id tag as k => simp only [sibNode, scanOneFix_el]; split <;> simp
  | dyn => simp [sibNode]
  | cond fs pk => simp only [sibNode, nestedFix, scanOneFix_cond]; exact id
  | each b a pk => simp only [sibNode, nestedFix, scanOneFix_each]; exact id
  | comp k => simp [sibNode]
  | html => simp [sibNode]
  | text => simp [sibNode]
  | root k => simp [sibNode]

theorem sibNode_nostop (c : List TFrame) (m : Node) : (sibNode false c m).2 = false := by
  cases m with
  | el id tag as k => simp only [sibNode]; split <;> rfl
  | _ => simp [sibNode]

theorem sibScan_shift (adj : Bool) (f f' : TFrame) (rest : List TFrame) (ix ix' : Nat → Nat)
    (ho : f.owner = f'.owner) (hfi : f.fi = f'.fi) :
    ∀ (ns : List Node) (k k' : Nat), (∀ i, ix (k + i) = ix' (k' + i)) →
      sibScanFix .bwd adj f rest ix k ns = sibScanFix .bwd adj f' rest ix' k' ns
  | [], k, k', _ => by simp [sibScanFix]
  | n :: ns, k, k', h => by
    have hf : ({ f with idx := ix k } : TFrame) = { f' with idx := ix' k' } := by
      have := h 0
      simp only [Nat.add_zero] at this
      rcases f with ⟨o, fi, i⟩; rcases f' with ⟨o', fi', i'⟩
      simp only at ho hfi; subst ho; subst hfi
      simp [this]
    rw [sibScan_cons, sibScan_cons, hf,
      sibScan_shift adj f f' rest ix ix' ho hfi ns (k + 1) (k' + 1)
        (fun i => by have := h (i + 1); rw [show k + 1 + i = k + (i + 1) by omega,
          show k' + 1 + i = k' + (i + 1) by omega]; exact this)]

theorem before_succ (o : Node) (fi j : Nat) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) :
    (⟨o, fi, j + 1⟩ : TFrame).before = m :: (⟨o, fi, j⟩ : TFrame).before := by
  have hj : (o.frag fi)[j]? = some m := by
    have := congrArg (fun l => l[0]?) h
    simpa [List.getElem?_drop] using this
  simp only [TFrame.before, TFrame.nodes]
  rw [List.take_add_one, hj]
  simp

theorem before_zero (o : Node) (fi : Nat) : (⟨o, fi, 0⟩ : TFrame).before = [] := by
  simp [TFrame.before]

theorem ps_zero (adj : Bool) (o : Node) (fi : Nat) (c : List TFrame) :
    possibleSiblingsFix .bwd adj (⟨o, fi, 0⟩ :: c) = contOf adj ⟨o, fi, 0⟩ c := by
  rw [ps_cons, before_zero]
  simp [sibScanFix]

/-- The entries of the node just before `⟨o, fi, j + 1⟩` are found (step 2.a). -/
theorem ps_first (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) :
    ∀ z ∈ (sibNode adj (⟨o, fi, j⟩ :: c) m).1, z ∈ possibleSiblingsFix .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [ps_cons, before_succ o fi j m ms h, sibScan_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  rcases hA : sibNode adj (⟨o, fi, j⟩ :: c) m with ⟨e1, s1⟩
  rw [hA] at hz
  cases s1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp [hz]
  · simp [hz]

/-- If the node before `⟨o, fi, j + 1⟩` does not end the search, the search from
    `⟨o, fi, j + 1⟩` contains the search from `⟨o, fi, j⟩` (step 2.a). -/
theorem ps_shift (adj : Bool) (o : Node) (fi j : Nat) (c : List TFrame) (m : Node) (ms : List Node)
    (h : (o.frag fi).drop j = m :: ms) (hs : (sibNode adj (⟨o, fi, j⟩ :: c) m).2 = false) :
    ∀ z ∈ possibleSiblingsFix .bwd adj (⟨o, fi, j⟩ :: c),
      z ∈ possibleSiblingsFix .bwd adj (⟨o, fi, j + 1⟩ :: c) := by
  intro z hz
  rw [ps_cons] at hz
  rw [ps_cons, before_succ o fi j m ms h, sibScan_cons]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  have hsh := sibScan_shift adj ⟨o, fi, j + 1⟩ ⟨o, fi, j⟩ c (fun k => j - k) (fun k => j - 1 - k)
    rfl rfl (⟨o, fi, j⟩ : TFrame).before 1 0 (fun i => by omega)
  rw [hsh]
  have hc : contOf adj ⟨o, fi, j + 1⟩ c = contOf adj ⟨o, fi, j⟩ c := rfl
  rw [hc]
  rcases hA : sibNode adj (⟨o, fi, j⟩ :: c) m with ⟨e1, s1⟩
  rw [hA] at hs
  simp only at hs
  subst hs
  rcases hB : sibScanFix .bwd adj ⟨o, fi, j⟩ c (fun k => j - 1 - k) 0 (⟨o, fi, j⟩ : TFrame).before with ⟨e2, s2⟩
  rw [hB] at hz
  cases s2 <;> simp_all

/-! ## The search from an element instance -/

/-- What the search from an element instance of a render target finds outside the target
    (sec-possibleelementsiblings): for a node, the search from the node; for the nodes of a
    fragment from index `j`, the search from index `j` of the fragment; for iterations of an each
    block, the search from the start of its body. -/
def psExt (adj : Bool) : RTarget → List Entry
  | .node c _ => possibleSiblingsFix .bwd adj c
  | .frag o fi c j _ => possibleSiblingsFix .bwd adj (⟨o, fi, j⟩ :: c)
  | .iter c n _ => possibleSiblingsFix .bwd adj (⟨n, 0, 0⟩ :: c)

/-- The render targets that occur in a render of a template: the nodes of a fragment from `j` are
    the end of the fragment, and iterations are those of an each block over its body
    (sec-css-analysis-template). -/
def TOK : RTarget → Prop
  | .node _ _ => True
  | .frag o fi _ j ns => (o.frag fi).drop j = ns
  | .iter _ n b => ∃ a pk, n = .each b a pk

/-- The elements of a render target have no `slot` attribute (sec-possibleelementsiblings
    step 2.a.i). -/
def NoSlot (T : RTarget) : Prop := ∀ x ∈ elemsOf T, hasSlotAttr x.node.attrs = false

theorem mem_nestedFix_each (adj : Bool) (c : List TFrame) (b : List Node) (a : Option (List Node))
    (pk : Nat) (e' : TRef) (bb : Bool)
    (h : (Sib.el e', bb) ∈ (scanBwdFix .bwd adj (.each b a pk) 0 c 0 b).1) :
    ∃ b', (Sib.el e', b') ∈ nestedFix .bwd adj c (.each b a pk) := by
  simp only [nestedFix]
  split
  · exact ⟨bb, List.mem_append_left _ h⟩
  · exact ⟨false, mem_allProbably (List.mem_append_left _ h)⟩

/-- **The search from an element instance** (sec-possibleelementsiblings, step 2): for every
    render of a target of a template without `slot` attributes in which components render their
    children once, (1) when nothing precedes an element instance in the render (`+`) or always
    (`~`), the search from its source contains what the search finds outside the target, and
    (2) the source of every preceding element instance (`~`), and of the previous one (`+`), is
    found by the search from its source. -/
theorem rendE_walk {O : AttrOracle} {T : RTarget} {L : List (Tree TRef)} (h : RendE O T L)
    (adj : Bool) : TOK T → NoSlot T →
    (∀ (B : List (Tree TRef)) (y : Tree TRef) (C : List (Tree TRef)), L = B ++ y :: C →
      ∀ e, y.info.src = some e → (adj = true → B = []) →
        ∀ z ∈ psExt adj T, z ∈ possibleSiblingsFix .bwd adj e.ctx) ∧
    (∀ (A : List (Tree TRef)) (x : Tree TRef) (B : List (Tree TRef)) (y : Tree TRef)
      (C : List (Tree TRef)), L = A ++ x :: (B ++ y :: C) →
      ∀ e e', y.info.src = some e → x.info.src = some e' → (adj = true → B = []) →
        ∃ b, (Sib.el e', b) ∈ possibleSiblingsFix .bwd adj e.ctx) := by
  induction h with
  | @el c id tag as k d ts b _ _ _ =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | dynNone => intro _ _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @dyn c id rt as k d ts tag b _ _ _ =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro B y C hL e he _ z hz
      obtain ⟨rfl, -, -⟩ := single_split hL
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact hz
    · intro A x B y C hL
      have := (single_split hL).2.2
      simp at this
  | condNone => intro _ _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cond c fs pk i f ts hi _ ih =>
    intro _ hns
    have hT : TOK (.frag (.cond fs pk) i c 0 f) := by simp [TOK, Node.frag, Node.frags, hi]
    have hN : NoSlot (.frag (.cond fs pk) i c 0 f) := fun x hx => hns x (by
      simp only [elemsOf, nodeElems]
      exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx))
    obtain ⟨ihX, ihW⟩ := ih hT hN
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExt] at hz
    apply ihX B y C hL e he hB
    simp only [psExt, ps_zero, contOf]
    exact hz
  | eachNone => intro _ _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @eachAlt c b a pk ts _ ih =>
    intro _ hns
    have hT : TOK (.frag (.each b (some a) pk) 1 c 0 a) := by simp [TOK, Node.frag, Node.frags]
    have hN : NoSlot (.frag (.each b (some a) pk) 1 c 0 a) := fun x hx => hns x (by
      simp only [elemsOf, nodeElems, optElems, List.mem_append]; exact Or.inr hx)
    obtain ⟨ihX, ihW⟩ := ih hT hN
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExt] at hz
    apply ihX B y C hL e he hB
    simp only [psExt, ps_zero, contOf]
    simpa using hz
  | @eachIter c b a pk ts _ ih =>
    intro _ hns
    have hT : TOK (.iter c (.each b a pk) b) := ⟨a, pk, rfl⟩
    have hN : NoSlot (.iter c (.each b a pk) b) := fun x hx => hns x (by
      simp only [elemsOf, nodeElems, List.mem_append]; exact Or.inl hx)
    obtain ⟨ihX, ihW⟩ := ih hT hN
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExt] at hz
    apply ihX B y C hL e he hB
    simp only [psExt, ps_zero, contOf]
    simp [hz]
  | @comp c k ts _ ih =>
    intro _ hns
    have hT : TOK (.frag (.comp k) 0 c 0 k) := by simp [TOK, Node.frag, Node.frags]
    have hN : NoSlot (.frag (.comp k) 0 c 0 k) := fun x hx => hns x (by
      simpa [elemsOf, nodeElems] using hx)
    obtain ⟨ihX, ihW⟩ := ih hT hN
    refine ⟨?_, ihW⟩
    intro B y C hL e he hB z hz
    simp only [psExt] at hz
    apply ihX B y C hL e he hB
    simp only [psExt, ps_zero, contOf]
    exact hz
  | @iterOne c n b ts _ ih =>
    intro hT hns
    obtain ⟨a, pk, rfl⟩ := hT
    have hT' : TOK (.frag (.each b a pk) 0 c 0 b) := by simp [TOK, Node.frag, Node.frags]
    exact ih hT' hns
  | @iterMore c n b ts ts' h1 _ ih1 ih2 =>
    intro hT hns
    obtain ⟨a, pk, rfl⟩ := hT
    have hT' : TOK (.frag (.each b a pk) 0 c 0 b) := by simp [TOK, Node.frag, Node.frags]
    obtain ⟨ihX1, ihW1⟩ := ih1 hT' hns
    obtain ⟨ihX2, ihW2⟩ := ih2 ⟨a, pk, rfl⟩ hns
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2, hB'⟩ | ⟨C1, h1', _⟩
      · exact ihX2 B' y C h2 e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2, -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2 e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · -- `x` in an iteration, `y` in a later one
          have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendE_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          obtain ⟨b', hb'⟩ := mem_nestedFix_each adj c b a pk e' bb (by simpa [scanT] using hbb)
          refine ⟨b', hx _ ?_⟩
          simp only [psExt, ps_zero, contOf, ↓reduceIte, List.mem_append]
          exact Or.inl hb'
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB
  | text => intro _ _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | nil => intro _ _; refine ⟨?_, ?_⟩ <;> intros <;> simp_all
  | @cons o fi c j m ms ts1 ts2 h1 h2 ih1 ih2 =>
    intro hT hns
    have hT2 : TOK (.frag o fi c (j + 1) ms) := by
      simp only [TOK] at hT ⊢
      rw [← List.drop_drop, hT]; rfl
    have hN1 : NoSlot (.node (⟨o, fi, j⟩ :: c) m) := fun x hx => hns x (by
      simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)
    have hN2 : NoSlot (.frag o fi c (j + 1) ms) := fun x hx => hns x (by
      simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)
    obtain ⟨ihX1, ihW1⟩ := ih1 trivial hN1
    obtain ⟨ihX2, ihW2⟩ := ih2 hT2 hN2
    -- the node `m` does not end the search when nothing it renders precedes
    have hnostop : (adj = true → ts1 = []) → (sibNode adj (⟨o, fi, j⟩ :: c) m).2 = false := by
      intro h0
      cases adj
      · exact sibNode_nostop _ m
      · cases hx : (sibNode true (⟨o, fi, j⟩ :: c) m).2
        · rfl
        · exact absurd (h0 rfl) (rendE_stop h1 (by simpa [scanT] using sibNode_stop true _ m hx))
    refine ⟨?_, ?_⟩
    · intro B y C hL e he hB z hz
      rcases split_app hL with ⟨B', h2', hB'⟩ | ⟨C1, h1', _⟩
      · have hB0 : adj = true → ts1 = [] := fun ha => by
          have := hB ha; rw [hB'] at this; simp at this; exact this.1
        apply ihX2 B' y C h2' e he (fun ha => by have := hB ha; rw [hB'] at this; simp at this; exact this.2)
        exact ps_shift adj o fi j c m ms hT (hnostop hB0) z hz
      · exact ihX1 B y C1 h1' e he hB z hz
    · intro A x B y C hL e e' he he' hB
      rcases split_app hL with ⟨A', h2', -⟩ | ⟨B1, h1', hB1⟩
      · exact ihW2 A' x B y C h2' e e' he he' hB
      · rcases split_app hB1.symm with ⟨B2, h2', hB2⟩ | ⟨C1, hC1, -⟩
        · -- `x` rendered by `m`, `y` by a later node
          have hx := ihX2 B2 y C h2' e he (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.2)
          obtain ⟨bb, hbb⟩ := rendE_last h1 adj A x B1 h1' e' he'
            (fun ha => by have := hB ha; rw [hB2] at this; simp at this; exact this.1)
          have hsn := sibNode_eq adj (⟨o, fi, j⟩ :: c) m (fun x hx => hns x (by
            simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx))
          refine ⟨bb, hx _ ?_⟩
          simp only [psExt]
          apply ps_first adj o fi j c m ms hT
          rw [hsn]; simpa [scanT] using hbb
        · rw [hC1] at h1'
          exact ihW1 A x B y C1 (by simpa using h1') e e' he he' hB

/-! ## The document -/

/-- A tree of a document whose children, at every level, are a render of the fragment of an
    element or of the root, without `slot` attributes, with components rendering their children
    once (sec-css-analysis-template). -/
inductive FTE (O : AttrOracle) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} (o : Node) (fi : Nat) (c : List TFrame) :
      RendE O (.frag o fi c 0 (o.frag fi)) kids → NoSlot (.frag o fi c 0 (o.frag fi)) →
      (∀ k ∈ kids, FTE O k) → FTE O (.mk i kids)

theorem rendE_FTE (O : AttrOracle) {tgt : RTarget} {ts : List (Tree TRef)} (h : RendE O tgt ts) :
    NoSlot tgt → ∀ T ∈ ts, FTE O T := by
  induction h with
  | @el c id tag as k d ts b _ hR ih =>
    intro hns T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.el id tag as k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hN : NoSlot (.frag (.el id tag as k) 0 c 0 k) := fun x hx => hns x (by
      simp only [elemsOf, nodeElems, List.mem_cons]; exact Or.inr hx)
    exact FTE.mk (.el id tag as k) 0 c (by rw [hk]; exact hR) (by rw [hk]; exact hN) (ih hN)
  | dynNone => intro _ T hT; simp at hT
  | @dyn c id rt as k d ts tag b _ hR ih =>
    intro hns T hT
    simp only [List.mem_singleton] at hT
    subst hT
    have hk : (Node.dyn id rt as k).frag 0 = k := by simp [Node.frag, Node.frags]
    have hN : NoSlot (.frag (.dyn id rt as k) 0 c 0 k) := fun x hx => hns x (by
      simp only [elemsOf, nodeElems, List.mem_cons]; exact Or.inr hx)
    exact FTE.mk (.dyn id rt as k) 0 c (by rw [hk]; exact hR) (by rw [hk]; exact hN) (ih hN)
  | condNone => intro _ T hT; simp at hT
  | @cond c fs pk i f ts hi _ ih =>
    intro hns
    exact ih (fun x hx => hns x (by
      simp only [elemsOf, nodeElems]
      exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx)))
  | eachNone => intro _ T hT; simp at hT
  | eachAlt _ ih =>
    intro hns
    exact ih (fun x hx => hns x (by
      simp only [elemsOf, nodeElems, optElems, List.mem_append]; exact Or.inr hx))
  | eachIter _ ih =>
    intro hns
    exact ih (fun x hx => hns x (by
      simp only [elemsOf, nodeElems, List.mem_append]; exact Or.inl hx))
  | comp _ ih =>
    intro hns
    exact ih (fun x hx => hns x (by simpa [elemsOf, nodeElems] using hx))
  | iterOne _ ih => exact ih
  | iterMore _ _ ih1 ih2 =>
    intro hns T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 hns T hT
    · exact ih2 hns T hT
  | text => intro _ T hT; simp at hT
  | nil => intro _ T hT; simp at hT
  | cons _ _ ih1 ih2 =>
    intro hns T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact ih1 (fun x hx => hns x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)) T hT
    · exact ih2 (fun x hx => hns x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)) T hT

/-- The children of the parent of a position, with the position's element among them, are a
    render of the fragment of an element or of the root (sec-css-analysis-template). -/
def ParentOKE (O : AttrOracle) (q : Pos TRef) : Prop :=
  ∃ f rest, q.ctx = f :: rest ∧ ∃ (o : Node) (fi : Nat) (c : List TFrame),
    RendE O (.frag o fi c 0 (o.frag fi)) (f.before.reverse ++ q.t :: f.after) ∧
    NoSlot (.frag o fi c 0 (o.frag fi))

mutual

theorem treePos_parentOKE (O : AttrOracle) : ∀ (T : Tree TRef), FTE O T →
    ∀ (ctx : List (Frame TRef)) (q : Pos TRef), q ∈ treePos ctx T → q = ⟨T, ctx⟩ ∨ ParentOKE O q
  | .mk i kids, hT, ctx, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · right
      cases hT with
      | mk o fi c hR hN hk =>
        exact kidsPos_parentOKE O i ctx [] kids ⟨o, fi, c, by simpa using hR, hN⟩ hk q hq

theorem kidsPos_parentOKE (O : AttrOracle) : ∀ (i : Info TRef) (ctx : List (Frame TRef))
    (before ks : List (Tree TRef)),
    (∃ (o : Node) (fi : Nat) (c : List TFrame),
      RendE O (.frag o fi c 0 (o.frag fi)) (before.reverse ++ ks) ∧ NoSlot (.frag o fi c 0 (o.frag fi))) →
    (∀ k ∈ ks, FTE O k) → ∀ q ∈ kidsPos i ctx before ks, ParentOKE O q
  | _, _, _, [], _, _, q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, hR, hk, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rcases treePos_parentOKE O k (hk k (List.mem_cons_self ..)) _ q hq with rfl | h
      · exact ⟨_, _, rfl, by simpa using hR⟩
      · exact h
    · exact kidsPos_parentOKE O i ctx (k :: before) ks (by simpa using hR)
        (fun x hx => hk x (List.mem_cons_of_mem _ hx)) q hq

end

/-- **Theorem (the corrected PossibleElementSiblings over-approximates the preceding siblings,
    sec-possibleelementsiblings).** For every template whose elements have no `slot` attribute and
    every possible render `F` of it in which each component renders its children exactly once, in
    place (with if, each, await and key blocks, `svelte:element`, components, text), placed under
    an element `top`, the hypothesis `SibHypDoc` holds for the corrected analysis: the source of
    the previous sibling (`+`) and of every preceding sibling (`~`) of an element instance is
    among the possible siblings that PossibleElementSiblings finds for the source of that
    instance. -/
theorem sibHypDoc_sib (O : AttrOracle) (t : List Node)
    (hslot : ∀ x ∈ elements t, hasSlotAttr x.node.attrs = false)
    (F : List (Tree TRef)) (hF : RendersE O t F) (top : Info TRef) (htop : top.src = none) :
    SibHypDoc AParams.fix (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hroot : (Node.root t).frag 0 = t := by simp [Node.frag, Node.frags]
  have hN0 : NoSlot (.frag (.root t) 0 [] 0 t) := fun x hx => hslot x (by
    simpa [elemsOf, elements, nodeElems] using hx)
  have hFT : FTE O (.mk top F) :=
    FTE.mk (.root t) 0 [] (by rw [hroot]; exact hF) (by rw [hroot]; exact hN0) (rendE_FTE O hF hN0)
  rcases treePos_parentOKE O _ hFT [] p hp with rfl | ⟨f, rest, hctx, o, fi, c, hR, hN⟩
  · simp [Pos.info, Tree.info, htop] at he
  rcases p with ⟨pt, pctx⟩
  simp only at hctx hR
  subst hctx
  have hq' : q ∈ prevAux pt f rest f.before [] ∧
      (cb = .next → q ∈ (prevAux pt f rest f.before []).take 1) := by
    rcases hcb with rfl | rfl
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨List.mem_of_mem_take hq, fun _ => hq⟩
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨hq, fun h => by cases h⟩
  obtain ⟨xs, s, ss, X, hl, rfl, h1⟩ := prevAux_mem pt f rest f.before [] q hq'.1
  have hK : f.before.reverse ++ pt :: f.after = ss.reverse ++ s :: (xs.reverse ++ pt :: f.after) := by
    rw [hl]; simp
  rw [hK] at hR
  have hT : TOK (.frag o fi c 0 (o.frag fi)) := by simp [TOK]
  have hW := (rendE_walk hR (some cb == some Comb.next) hT hN).2 ss.reverse s xs.reverse pt f.after rfl
    e e' he (by simpa [Pos.info] using he') (fun ha => by
      rcases hcb with rfl | rfl
      · simp [h1 (hq'.2 rfl)]
      · exact absurd ha (by decide))
  exact hW

/-- **Theorem (pruning is sound with sibling combinators on templates with blocks,
    `svelte:element` and components, sec-prunestylesheet).** `prune_sound_ext_fix` without the
    hypothesis on PossibleElementSiblings, for templates whose elements have no `slot` attribute
    and for renders in which each component renders its children exactly once, in place. -/
theorem prune_sound_sib (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (hslot : ∀ x ∈ elements t, hasSlotAttr x.node.attrs = false)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersE O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFix sheet t fuel sx).used :=
  prune_sound_ext_fix O o t sheet sel block hrule c hc hne hok hab hT F (rendE_rendC hF) top htop htopb
    req hreq (fun _ => sibHypDoc_sib O t hslot F hF top htop) p hp hm fuel sx

/-- **Theorem (pruning is sound under ECMAScript on templates with blocks, `svelte:element` and
    components, sec-prunestylesheet).** For a template whose elements have no `slot` attribute and
    whose attribute expressions, outside `class`, are single expressions, an oracle faithful to
    ECMAScript with the literals of `lits`, and a render in which each component renders its
    children exactly once, every complex selector of the extended fragment (sibling combinators
    included) that matches an element of the document is kept by the corrected analysis: no
    hypothesis on the analysis remains. -/
theorem prune_sound_sib_js (lits : List (String × JsPrim)) (O : AttrOracle)
    (hJ : JsFaithfulWith lits O) (o : Opq TRef) (t : List Node)
    (hslot : ∀ x ∈ elements t, hasSlotAttr x.node.attrs = false)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧ ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
      ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt])
    (F : List (Tree TRef)) (hF : RendersE O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFixWith lits sheet t fuel sx).used :=
  prune_sound_ext (AParams.fixWith lits) O o t sheet sel block hrule c hc hne hok hab
    (fun x hx => ⟨(hA x hx).1, pavSoundFixWith_single lits O hJ _ (hA x hx).2⟩) F (rendE_rendC hF)
    top htop htopb req hreq (fun _ => sibHypDoc_sib O t hslot F hF top htop) p hp hm fuel sx

end SvelteStyle
