/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: what PruneStyleSheet marks
  (sec-prunestylesheet) for the rules of a style sheet whose selectors are single compound selectors of
  type, class, id and attribute selectors, ordinary pseudo-classes and pseudo-elements: a selector is
  used, and an element scoped, exactly when the simple selectors might match an element (`Might`).
  This carries the requirements of `Pkg17Styling04.lean` to what can be observed: the warning
  `css_unused_selector`, the rules that are kept, and the elements that bear the scope.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling04Gather
import SvelteStyle.R17Sheet

namespace SvelteStyle.Pkg17Styling04

open SvelteStyle SvelteStyle.Integ

/-! ## Style sheets of single compound selectors -/

/-- A type, class, id or attribute selector, an An+B selector or a percentage, a pseudo-element other
    than the view-transition ones (which are global-like, sec-isgloballikerelativeselector), or a
    pseudo-class other than those of css.analysis.pseudo, with or without arguments. -/
def plainSimple : Simple → Bool
  | .type .. | .id _ | .cls _ | .attr .. | .nth _ | .pct _ => true
  | .pe n _ => !viewTransitionNames.contains n
  | .pc n a => ordinaryPseudo (.pc n a)
  | _ => false

/-- A complex selector of one compound selector of `plainSimple`, without combinator. -/
def plainCx : Cx → Bool
  | ⟨_, [⟨_, none, sels⟩]⟩ => sels.all plainSimple
  | _ => false

/-- The item is a declaration. -/
def isDecl : Item → Bool
  | .decl .. => true
  | _ => false

/-- A style sheet of rules with selectors of `plainCx` and declarations, also inside at-rules such as
    `@media` (sec-style-sheet-abstract-syntax). -/
def plainSheet : List Item → Bool
  | [] => true
  | .rule sel block :: is => sel.all plainCx && block.all isDecl && plainSheet is
  | .at _ _ (some b) :: is => plainSheet b && plainSheet is
  | .at _ _ none :: is => plainSheet is
  | .decl _ _ :: is => plainSheet is

/-- The complex selectors of the rules of the style sheet, also inside at-rules. -/
def selectorsOf : List Item → List Cx
  | [] => []
  | .rule sel _ :: is => sel ++ selectorsOf is
  | .at _ _ (some b) :: is => selectorsOf b ++ selectorsOf is
  | .at _ _ none :: is => selectorsOf is
  | .decl _ _ :: is => selectorsOf is

/-- The simple selectors of a complex selector of one compound selector. -/
def simples (c : Cx) : List Simple := c.rels.flatMap (·.sels)

/-! ## The compound selector -/

theorem ordinary_ne {n : String} {a : Option (List Cx)} (h : ordinaryPseudo (.pc n a) = true) :
    n ≠ "global" ∧ n ≠ "has" ∧ n ≠ "is" ∧ n ≠ "where" ∧ n ≠ "not" ∧ n ≠ "root" ∧ n ≠ "host" := by
  simpa [ordinaryPseudo, not_or] using h

theorem plain_not_global (r : Rel) (h : ∀ s ∈ r.sels, plainSimple s = true) :
    r.isGlobal = false ∧ r.globalLikeOwn = false ∧ r.startsBlock = false ∧ r.isOuterGlobal = false ∧
      r.sels.any (Simple.isPC "root") = false := by
  have hroot : r.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro s hs
    have := h s hs
    cases s with
    | pc n a => simpa [Simple.isPC] using (ordinary_ne (a := a) this).2.2.2.2.2.1
    | _ => simp [Simple.isPC]
  obtain ⟨id, comb, sels⟩ := r
  cases sels with
  | nil => simp [Rel.isGlobal, selsGlobal, Rel.globalLikeOwn, Rel.startsBlock, Rel.isOuterGlobal]
  | cons s ss =>
    have hs := h s (by simp)
    simp only at hroot
    refine ⟨?_, ?_, ?_, ?_, hroot⟩
    · simp only [Rel.isGlobal]
      cases s with
      | pc n a =>
        have hg := (ordinary_ne (a := a) hs).1
        unfold selsGlobal
        split
        all_goals first | rfl | (rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hg)
      | _ => rfl
    · simp only [Rel.globalLikeOwn, hroot, Bool.false_and, Bool.or_false]
      cases s with
      | pc n a =>
        have hh := (ordinary_ne (a := a) hs).2.2.2.2.2.2
        rw [Bool.and_eq_false_iff]
        right
        split
        · rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hh
        · rename_i heq; simp at heq
        · rfl
      | pe n a =>
        simp only [plainSimple, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
        simp only [hs, Bool.and_false]
      | _ => simp
    · simp only [Rel.startsBlock]
      cases s with
      | pc n a =>
        have hg := (ordinary_ne (a := a) hs).1
        simp only [Simple.isBareGlobal]
        split
        · rename_i heq; simp only [Simple.pc.injEq] at heq; exact absurd heq.1 hg
        · rfl
      | _ => rfl
    · simp only [Rel.isOuterGlobal]
      cases s with
      | pc n a =>
        have hg := (ordinary_ne (a := a) hs).1
        split
        · rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hg
        · rfl
      | _ => rfl

theorem plain_not_globalFM (env : Env) (f : Nat) (r : Rel) (rc : RCtx)
    (h : ∀ s ∈ r.sels, plainSimple s = true) (hab : env.afterBlock.contains r.id = false) :
    isGlobalFM env (f + 1) r rc = false := by
  obtain ⟨hg, hl, _, _, _⟩ := plain_not_global r h
  unfold isGlobalFM
  simp only [hg, Env.globalLike, hab, hl, Bool.or_false, Bool.false_or]
  split
  · rfl
  · rename_i gs heq
    refine mapM_noneOrFalse _ r.sels ?_ gs heq
    intro s hs
    have := h s hs
    cases s with
    | pc n a =>
      have hn := ordinary_ne (a := a) this
      cases a with
      | none => right; simp [Simple.unscopedPC]
      | some a =>
        simp only [beq_eq_false_iff_ne.mpr hn.2.2.1, beq_eq_false_iff_ne.mpr hn.2.2.2.1, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        cases Simple.unscopedPC (.pc n (some a)) <;> simp
    | _ => first | (left; simp; done) | simp [plainSimple] at this

/-- Step 1 of RelativeSelectorMightApply on a compound selector of `plainSimple`: true exactly when each
    simple selector might match the element, without marks (sec-relativeselectormightapply). -/
theorem plain_apply (P : AParams) (lits : List (String × JsPrim)) (hP : P.pav = possibleValuesFixWith lits)
    (env : Env) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) : ∀ (ss : List Simple),
    (∀ s ∈ ss, plainSimple s = true) → ∀ fuel, ss.length ≤ fuel →
      ((simplesApplyP P env fuel r rc e dir ss).1 = true ↔ ∀ s ∈ ss, Raw lits e s) ∧
      (simplesApplyP P env fuel r rc e dir ss).2 = {} := by
  intro ss
  induction ss with
  | nil => intro _ fuel _; cases fuel <;> simp [simplesApplyP]
  | cons s ss ih =>
    intro hf fuel hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    have hs := hf s (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hf x (by simp [hx])) f (by simp at hl; omega)
    simp only [List.forall_mem_cons]
    by_cases hp : ordinaryPseudo s = true
    · rw [pseudo_skip P env f r rc _ dir s ss hp, h1]
      refine ⟨?_, h2⟩
      have : Raw lits e s := by cases s <;> simp [ordinaryPseudo] at hp <;> simp [Raw, Integ.flatMight]
      simp [this]
    · by_cases ho : onElement s = true
      · refine ⟨by rw [raw_step P lits hP env f r rc e dir ss s ho, h1], ?_⟩
        have h0 : ({} : Marks) ++ {} = {} := rfl
        cases s with
        | type n ns => simp only [simplesApplyP]; split <;> simp [h2, h0]
        | cls x => simp only [simplesApplyP]; split <;> simp [h2, h0]
        | id x => simp only [simplesApplyP]; split <;> simp [h2, h0]
        | attr n m v f =>
          simp only [simplesApplyP]
          split
          · simp [h2, h0]
          · split <;> simp [h2, h0]
        | _ => simp [onElement] at ho
      · have h0 : ({} : Marks) ++ {} = {} := rfl
        cases s with
        | nth t => simp only [simplesApplyP]; exact ⟨by simp [h1, Raw, Integ.flatMight], by simp [h2, h0]⟩
        | pct t => simp only [simplesApplyP]; exact ⟨by simp [h1, Raw, Integ.flatMight], by simp [h2, h0]⟩
        | pc n a => exact absurd hs hp
        | pe n a => exact absurd rfl hp
        | nest => simp [plainSimple] at hs
        | scope => simp [plainSimple] at hs
        | _ => exact absurd rfl ho

/-- ApplySelector of a lone compound selector of `plainSimple` (sec-applyselector): true exactly when
    each simple selector might match the element, and then it marks the element and the relative
    selector as scoped. -/
theorem plain_applySelector (P : AParams) (lits : List (String × JsPrim))
    (hP : P.pav = possibleValuesFixWith lits) (env : Env) (i : Nat) (sels : List Simple)
    (hf : ∀ s ∈ sels, plainSimple s = true) (rc : RCtx) (e : TRef) (fuel : Nat) (hl : sels.length + 2 ≤ fuel) :
    ((applySelectorP P env fuel [⟨i, none, sels⟩] rc e .bwd 0 1).1 = true ↔ ∀ s ∈ sels, Raw lits e s) ∧
    (applySelectorP P env fuel [⟨i, none, sels⟩] rc e .bwd 0 1).2.els =
      (if (applySelectorP P env fuel [⟨i, none, sels⟩] rc e .bwd 0 1).1 then [e.id] else []) ∧
    (applySelectorP P env fuel [⟨i, none, sels⟩] rc e .bwd 0 1).2.used = [] := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 + 1 := ⟨fuel - 2, by omega⟩
  obtain ⟨h1, h2⟩ := plain_apply P lits hP env ⟨i, none, sels⟩ rc e .bwd sels hf F (by omega)
  rw [applySelectorP]
  simp only [show ¬ (1 ≤ 0) from by omega, ↓reduceIte, show (1 : Nat) - 1 = 0 from rfl,
    show ([⟨i, none, sels⟩] : List Rel)[0]?.getD univRel = ⟨i, none, sels⟩ from rfl]
  rw [show mightApplyP P env (F + 1) ⟨i, none, sels⟩ rc e .bwd =
    simplesApplyP P env F ⟨i, none, sels⟩ rc e .bwd sels from rfl]
  rcases hsa : simplesApplyP P env F ⟨i, none, sels⟩ rc e .bwd sels with ⟨m1, k1⟩
  rw [hsa] at h1 h2
  simp only at h1 h2
  subst h2
  have hac : applyCombinatorP P env (F + 1) ⟨i, none, sels⟩ [⟨i, none, sels⟩] 0 0 rc e .bwd = (true, {}) := by
    rw [applyCombinatorP]
  rw [hac, ← h1]
  cases m1 <;> simp [mEls_app, mUsed_app] <;> rfl

/-! ## PruneStyleSheet -/

theorem plain_afterBlock : ∀ sheet : List Item, plainSheet sheet = true → afterBlockItems sheet = []
  | [], _ => by simp [afterBlockItems]
  | .rule sel block :: is, h => by
    simp only [plainSheet, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hb : afterBlockItems block = [] := by
      apply afterBlockItems_decls
      intro it hit
      have := h2 it hit
      cases it <;> simp [isDecl] at this
      exact ⟨_, _, rfl⟩
    simp only [afterBlockItems, hb, plain_afterBlock is h3, List.append_nil, List.flatMap_eq_nil_iff,
      List.map_eq_nil_iff]
    intro c hc
    have := h1 c hc
    unfold plainCx at this
    split at this
    · rename_i i j sels
      have := (plain_not_global ⟨j, none, sels⟩ (by simpa using this)).2.2.1
      simp [this]
    · simp at this
  | .at _ _ (some b) :: is, h => by
    simp only [plainSheet, Bool.and_eq_true] at h
    simp [afterBlockItems, plain_afterBlock b h.1, plain_afterBlock is h.2]
  | .at _ _ none :: is, h => by
    simp only [plainSheet] at h
    simpa [afterBlockItems] using plain_afterBlock is h
  | .decl _ _ :: is, h => by
    simp only [plainSheet] at h
    simpa [afterBlockItems] using plain_afterBlock is h

/-- The compound selector of the complex selector matches the element, as the analysis sees it: each of
    its simple selectors might match, as it is written (`Raw`, sec-relativeselectormightapply). -/
def MightAll (lits : List (String × JsPrim)) (c : Cx) (e : TRef) : Prop := ∀ s ∈ simples c, Raw lits e s

theorem foldl_spec {β : Type} (g : Marks → List Nat) (F : Marks → β → Marks) (Q : β → Nat → Prop)
    (x : Nat) : ∀ (l : List β), (∀ y ∈ l, ∀ acc, x ∈ g (F acc y) ↔ x ∈ g acc ∨ Q y x) → ∀ init,
      (x ∈ g (l.foldl F init) ↔ x ∈ g init ∨ ∃ y ∈ l, Q y x) := by
  intro l
  induction l with
  | nil => intro _ init; simp
  | cons y ys ih =>
    intro h init
    rw [List.foldl_cons, ih (fun z hz => h z (by simp [hz])), h y (by simp)]
    simp [or_assoc]

theorem plain_rule (P : AParams) (lits : List (String × JsPrim)) (hP : P.pav = possibleValuesFixWith lits)
    (sx : Bool) (t : List TRef) (fuel : Nat) (sel : List Cx) (hsel : ∀ c ∈ sel, plainCx c = true)
    (hl : ∀ c ∈ sel, (simples c).length + 2 ≤ fuel) (x : Nat) :
    let env : Env := { afterBlock := [], staticMarks := sx }
    let k := sel.foldl (fun acc c =>
      let ms := matchingSelectors env [sel] c
      let base : Marks := { used := (if everyIsGlobal env fuel ms 0 ms.length [sel] || isNestedInGlobalParent c [sel]
          then [c.id] else []) ++ (if env.staticMarks then staticUsed env c else []) }
      t.foldl (fun acc e =>
        let (b, k) := applySelectorP P env fuel ms [sel] e .bwd 0 ms.length
        acc ++ k ++ (if b then { used := [c.id] } else {})) (acc ++ base)) Marks.empty
    (x ∈ k.used ↔ ∃ c ∈ sel, x = c.id ∧ ∃ e ∈ t, MightAll lits c e) ∧
    (x ∈ k.els ↔ ∃ c ∈ sel, ∃ e ∈ t, MightAll lits c e ∧ x = e.id) := by
  intro env k
  have key : ∀ c ∈ sel, ∃ i sels, c.rels = [⟨i, none, sels⟩] ∧ simples c = sels ∧ (∀ s ∈ sels, plainSimple s = true) ∧
      matchingSelectors env [sel] c = [⟨i, none, sels⟩] ∧
      everyIsGlobal env fuel [⟨i, none, sels⟩] 0 1 [sel] = false ∧ isNestedInGlobalParent c [sel] = false ∧
      (if env.staticMarks then staticUsed env c else []) = [] := by
    intro c hc
    have h := hsel c hc
    have hle := hl c hc
    unfold plainCx at h
    split at h
    · rename_i k i sels
      have hf : ∀ s ∈ sels, plainSimple s = true := by simpa using h
      obtain ⟨hgl, hlo, hsb, _, hroot⟩ := plain_not_global ⟨i, none, sels⟩ hf
      simp only at hroot
      have hG : env.globalLike ⟨i, none, sels⟩ = false := by simp [env, Env.globalLike, hlo]
      refine ⟨i, sels, rfl, by simp [simples], hf, ?_, ?_, ?_, ?_⟩
      · have htr : truncate env ⟨k, [⟨i, none, sels⟩]⟩ = [⟨i, none, sels⟩] := by
          unfold truncate
          simp [hG, hsb, hgl]
          intro x hx hr
          exact absurd (List.any_eq_true.mpr ⟨x, hx, hr⟩) (by simp [hroot])
        simp [matchingSelectors, htr]
      · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp [everyIsGlobal, plain_not_globalFM env f ⟨i, none, sels⟩ [sel] hf (by simp [env])]
      · simp [isNestedInGlobalParent]
      · simp [staticUsed, hG, hgl, hsb]
    · simp at h
  have happ : ∀ (a b : Marks), (a ++ b).used = a.used ++ b.used ∧ (a ++ b).els = a.els ++ b.els := fun _ _ => ⟨rfl, rfl⟩
  constructor
  · simp only [k]
    rw [foldl_spec Marks.used _ (fun c x => x = c.id ∧ ∃ e ∈ t, MightAll lits c e) x sel]
    · simp [mUsed_empty']
    · intro c hc acc
      obtain ⟨i, sels, hr, hsi, hf, h1, h2, h3, h4⟩ := key c hc
      simp only [h1, h3, h4, List.length_cons, List.length_nil, Nat.zero_add, h2, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      rw [foldl_spec Marks.used _ (fun e x => MightAll lits c e ∧ x = c.id) x t]
      · simp only [happ, List.append_nil]
        constructor
        · rintro (h | ⟨e, he, hm, hx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hx, e, he, hm⟩
        · rintro (h | ⟨hx, e, he, hm⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, he, hm, hx⟩
      · intro e he acc
        obtain ⟨ha1, _, ha3⟩ := plain_applySelector P lits hP env i sels hf [sel] e fuel (by rw [← hsi]; exact hl c hc)
        have hm : MightAll lits c e ↔ (applySelectorP P env fuel [⟨i, none, sels⟩] [sel] e .bwd 0 1).1 = true := by
          rw [ha1, MightAll, hsi]
        simp only [happ, List.mem_append, ha3, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · split at h
            · rename_i hb
              exact Or.inr ⟨hm.mpr hb, by simpa using h⟩
            · simp at h
        · rintro (h | ⟨hm', rfl⟩)
          · exact Or.inl h
          · right
            have := hm.mp hm'
            simp [this]
  · simp only [k]
    rw [foldl_spec Marks.els _ (fun c x => ∃ e ∈ t, MightAll lits c e ∧ x = e.id) x sel]
    · simp [mEls_empty']
    · intro c hc acc
      obtain ⟨i, sels, hr, hsi, hf, h1, h2, h3, h4⟩ := key c hc
      simp only [h1, h3, h4, List.length_cons, List.length_nil, Nat.zero_add, h2, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      rw [foldl_spec Marks.els _ (fun e x => MightAll lits c e ∧ x = e.id) x t]
      · simp only [happ, List.append_nil]
      · intro e he acc
        obtain ⟨ha1, ha2, _⟩ := plain_applySelector P lits hP env i sels hf [sel] e fuel (by rw [← hsi]; exact hl c hc)
        have hm : MightAll lits c e ↔ (applySelectorP P env fuel [⟨i, none, sels⟩] [sel] e .bwd 0 1).1 = true := by
          rw [ha1, MightAll, hsi]
        simp only [happ, List.mem_append, ha2]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · split at h
            · rename_i hb
              exact Or.inr ⟨hm.mpr hb, by simpa using h⟩
            · simp at h
          · split at h <;> simp at h
        · rintro (h | ⟨hm', rfl⟩)
          · exact Or.inl (Or.inl h)
          · left; right
            have := hm.mp hm'
            simp [this]

theorem plain_items (P : AParams) (lits : List (String × JsPrim)) (hP : P.pav = possibleValuesFixWith lits)
    (sx : Bool) (t : List TRef) (fuel : Nat) (x : Nat) : ∀ sheet : List Item, plainSheet sheet = true →
    (∀ c ∈ selectorsOf sheet, (simples c).length + 2 ≤ fuel) →
    (x ∈ (pruneItemsP P { afterBlock := [], staticMarks := sx } fuel t [] sheet).used ↔
      ∃ c ∈ selectorsOf sheet, x = c.id ∧ ∃ e ∈ t, MightAll lits c e) ∧
    (x ∈ (pruneItemsP P { afterBlock := [], staticMarks := sx } fuel t [] sheet).els ↔
      ∃ c ∈ selectorsOf sheet, ∃ e ∈ t, MightAll lits c e ∧ x = e.id)
  | [], _, _ => by simp [pruneItemsP, selectorsOf]
  | .rule sel block :: is, h, hl => by
    simp only [plainSheet, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [selectorsOf, List.mem_append] at hl ⊢
    obtain ⟨ih1, ih2⟩ := plain_items P lits hP sx t fuel x is h3 (fun c hc => hl c (Or.inr hc))
    obtain ⟨r1, r2⟩ := plain_rule P lits hP sx t fuel sel h1 (fun c hc => hl c (Or.inl hc)) x
    have hgb : isGlobalBlockRule sel = false := by
      rw [isGlobalBlockRule, List.any_eq_false]
      intro c hc
      have := h1 c hc
      unfold plainCx at this
      split at this
      · rename_i i j sels
        have := (plain_not_global ⟨j, none, sels⟩ (by simpa using this)).2.2.1
        simp [this]
      · simp at this
    obtain ⟨b1, _, b3⟩ := pruneItemsP_decls P { afterBlock := [], staticMarks := sx } fuel t [sel] block (by
      intro it hit
      have := h2 it hit
      cases it <;> simp [isDecl] at this
      exact ⟨_, _, rfl⟩)
    rw [pruneItemsP]
    simp only [hgb, Bool.false_eq_true, ↓reduceIte, mUsed_app, mEls_app, b1, b3, List.append_nil, List.mem_append]
    simp only at r1 r2
    rw [ih1, ih2, r1, r2]
    simp only [or_and_right, exists_or, true_and]
  | .at _ _ (some b) :: is, h, hl => by
    simp only [plainSheet, Bool.and_eq_true] at h
    simp only [selectorsOf, List.mem_append] at hl ⊢
    obtain ⟨ih1, ih2⟩ := plain_items P lits hP sx t fuel x is h.2 (fun c hc => hl c (Or.inr hc))
    obtain ⟨jh1, jh2⟩ := plain_items P lits hP sx t fuel x b h.1 (fun c hc => hl c (Or.inl hc))
    rw [pruneItemsP]
    simp only [mUsed_app, mEls_app, List.mem_append, ih1, ih2, jh1, jh2, or_and_right, exists_or, true_and]
  | .at _ _ none :: is, h, hl => by
    simp only [plainSheet] at h
    simp only [selectorsOf] at hl ⊢
    have := plain_items P lits hP sx t fuel x is h hl
    simpa [pruneItemsP] using this
  | .decl _ _ :: is, h, hl => by
    simp only [plainSheet] at h
    simp only [selectorsOf] at hl ⊢
    have := plain_items P lits hP sx t fuel x is h hl
    simpa [pruneItemsP] using this

/-- PruneStyleSheet (sec-prunestylesheet), as `css-simple` runs it: the analysis of `css-full`, with the
    values of literals `lits`. -/
def pruneSimple (lits : List (String × JsPrim)) (sheet : List Item) (t : List Node)
    (fuel : Nat := defaultFuel) (sx : Bool := true) : Marks :=
  pruneP (AParams.fixZWith lits) sheet t fuel sx

/-- **What PruneStyleSheet marks** (sec-prunestylesheet) in a style sheet of single compound selectors
    (`plainSheet`), for every template, all values of literals, and every fuel that is enough for the
    longest compound: a complex selector is used exactly when, for some element of the component, each of
    its simple selectors might match (`Might`), and an element is scoped exactly when that is so for some
    selector. By `Might` and the theorems about it, this states css.analysis.type, css.analysis.class-static,
    css.analysis.class-dynamic, css.analysis.class-directive, css.analysis.id, css.analysis.attribute,
    css.analysis.spread and css.analysis.pseudo for the marks: a simple selector of `ordinaryPseudo` makes
    no difference. -/
theorem prune_simple (lits : List (String × JsPrim)) (sheet : List Item) (hs : plainSheet sheet = true)
    (t : List Node) (fuel : Nat) (hf : ∀ c ∈ selectorsOf sheet, (simples c).length + 2 ≤ fuel) (sx : Bool) :
    (∀ x, x ∈ (pruneSimple lits sheet t fuel sx).used ↔
      ∃ c ∈ selectorsOf sheet, x = c.id ∧ ∃ e ∈ elements t, ∀ s ∈ simples c, Might lits e s) ∧
    (∀ x, x ∈ (pruneSimple lits sheet t fuel sx).els ↔
      ∃ c ∈ selectorsOf sheet, ∃ e ∈ elements t, (∀ s ∈ simples c, Might lits e s) ∧ x = e.id) := by
  have henv : envOf sheet sx = { afterBlock := [], staticMarks := sx } := by
    simp [envOf, plain_afterBlock _ hs]
  have hk := fun x => plain_items (AParams.fixZWith lits) lits rfl sx (elements t) fuel x sheet hs hf
  simp only [MightAll, might_iff] at hk
  unfold pruneSimple pruneP
  rw [henv]
  exact ⟨fun x => (hk x).1, fun x => (hk x).2⟩

/-- **A pseudo-class or pseudo-element does not change which elements a selector might match**
    (css.analysis.pseudo): the conditions of `prune_simple` for the compound selectors `ss₁ s ss₂` and
    `ss₁ ss₂` are the same if `s` is an ordinary pseudo-class or a pseudo-element. -/
theorem pseudo_no_condition (lits : List (String × JsPrim)) (e : TRef) (s : Simple)
    (hs : ordinaryPseudo s = true) (ss₁ ss₂ : List Simple) :
    (∀ x ∈ ss₁ ++ s :: ss₂, Might lits e x) ↔ ∀ x ∈ ss₁ ++ ss₂, Might lits e x := by
  have h : Might lits e s := by cases s <;> simp [ordinaryPseudo] at hs <;> trivial
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro ha x (hx | hx)
    · exact ha x (Or.inl hx)
    · exact ha x (Or.inr (Or.inr hx))
  · rintro ha x (hx | rfl | hx)
    · exact ha x (Or.inl hx)
    · exact h
    · exact ha x (Or.inr hx)

end SvelteStyle.Pkg17Styling04
