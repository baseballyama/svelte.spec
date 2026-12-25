/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: `check` on a component and on the
  component whose shorthand bind directives are written with their value (bind.syntax.shorthand).

  `check_shorthand`: the two components have the same mode, and the same diagnostics up to their
  order and up to the positions of the errors. The order changes because the walk lists the names of
  the shorthands after the expressions; where a rule reports only the first reference with a name, the
  position changes with it (positions are implementation-defined, sec-diagnostic-codes).
-/
import SvelteStatic.Pkg11Bindings01ShortWalk

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore Ctx

/-! ## Diagnostics up to their order -/

/-- What is compared of a diagnostic: the code, and for a warning the position, on which the
    `svelte-ignore` comments depend (markup.ignore.script). -/
def key (d : Diagnostic) : Code × Option Span :=
  (d.code, if d.severity = .warning then some d.span else none)

/-- The same diagnostics up to their order and the positions of the errors. -/
def SameDiags (l l' : List Diagnostic) : Prop := (l.map key).Perm (l'.map key)

theorem SameDiags.refl (l : List Diagnostic) : SameDiags l l := List.Perm.refl _

theorem SameDiags.of_eq {l l' : List Diagnostic} (h : l = l') : SameDiags l l' := h ▸ .refl l

theorem SameDiags.of_perm {l l' : List Diagnostic} (h : l.Perm l') : SameDiags l l' := h.map key

theorem SameDiags.append {a a' b b' : List Diagnostic} (h : SameDiags a a') (h' : SameDiags b b') :
    SameDiags (a ++ b) (a' ++ b') := by
  unfold SameDiags at *
  rw [List.map_append, List.map_append]
  exact List.Perm.append h h'

theorem SameDiags.trans {a b c : List Diagnostic} (h : SameDiags a b) (h' : SameDiags b c) :
    SameDiags a c := List.Perm.trans h h'

/-- The same diagnostics have the same codes. -/
theorem SameDiags.codes {l l' : List Diagnostic} (h : SameDiags l l') :
    (l.map (·.code)).Perm (l'.map (·.code)) := by
  have := List.Perm.map Prod.fst h
  rwa [List.map_map, List.map_map] at this

theorem SameDiags.filter {l l' : List Diagnostic} (h : SameDiags l l') {p p' : Diagnostic → Bool}
    (q : Code × Option Span → Bool) (hp : ∀ d, p d = q (key d)) (hp' : ∀ d, p' d = q (key d)) :
    SameDiags (l.filter p) (l'.filter p') := by
  have e : ∀ (l : List Diagnostic) (p : Diagnostic → Bool), (∀ d, p d = q (key d)) →
      (l.filter p).map key = (l.map key).filter q := by
    intro l p hp
    rw [List.filter_map]
    congr 2
    funext d
    exact hp d
  unfold SameDiags
  rw [e l p hp, e l' p' hp']
  exact List.Perm.filter q h

/-- As many errors with one code. -/
theorem same_errors {α : Type} {c : Code} (hc : c.severity ≠ .warning) (s : α → Span) :
    ∀ l l' : List α, l.length = l'.length →
      SameDiags (l.map (fun a => diag c (s a))) (l'.map (fun a => diag c (s a)))
  | [], [], _ => .refl _
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: l', h => by
    have hn : ∀ sp, key (diag c sp) = (c, none) := fun sp => congrArg (Prod.mk c) (ite_eq_right hc)
    have hk : key (diag c (s a)) = key (diag c (s b)) := by rw [hn, hn]
    unfold SameDiags
    simp only [List.map_cons, hk]
    exact .cons _ (same_errors hc s l l' (Nat.succ.inj h))

theorem mem_nodup_eraseDups : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by cases h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, mem_nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups] at hm
      simp at hm
    · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

theorem eraseDups_perm {l l' : List String} (h : l.Perm l') : l.eraseDups.Perm l'.eraseDups := by
  refine (List.perm_ext_iff_of_nodup (mem_nodup_eraseDups _ l (Nat.le_refl _))
    (mem_nodup_eraseDups _ l' (Nat.le_refl _))).2 (fun a => ?_)
  rw [List.mem_eraseDups, List.mem_eraseDups]
  exact h.mem_iff

/-! ## Functions of the references -/

/-- A function of a reference that does not look at what `normRole` forgets. -/
def NormInv {β : Type} (g : RefOcc → β) : Prop := ∀ r, g (norm r) = g r

theorem same_map {β : Type} {g : RefOcc → β} (hg : NormInv g) {l l' : List RefOcc}
    (h : SameRefs l l') : (l.map g).Perm (l'.map g) := by
  have := List.Perm.map g h
  rw [List.map_map, List.map_map] at this
  rwa [show g ∘ norm = g from funext hg] at this

theorem same_filterMap {β : Type} {g : RefOcc → Option β} (hg : NormInv g) {l l' : List RefOcc}
    (h : SameRefs l l') : (l.filterMap g).Perm (l'.filterMap g) := by
  have := List.Perm.filterMap id (same_map hg h)
  rwa [List.filterMap_map, List.filterMap_map] at this

theorem same_flatMap {β : Type} {g : RefOcc → List β} (hg : NormInv g) {l l' : List RefOcc}
    (h : SameRefs l l') : (l.flatMap g).Perm (l'.flatMap g) := by
  have := List.Perm.flatMap_right id (same_map hg h)
  rwa [List.flatMap_map, List.flatMap_map] at this

theorem same_filter {p : RefOcc → Bool} (hp : NormInv p) {l l' : List RefOcc}
    (h : SameRefs l l') : SameRefs (l.filter p) (l'.filter p) := by
  have := List.Perm.filter p h
  rw [List.filter_map, List.filter_map] at this
  rwa [show p ∘ norm = p from funext hp] at this

theorem perm_any {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨a, ha, hp⟩ => ⟨a, h.mem_iff.1 ha, hp⟩, fun ⟨a, ha, hp⟩ => ⟨a, h.mem_iff.2 ha, hp⟩⟩

theorem perm_all {α : Type} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.all p = l'.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun H a ha => H a (h.mem_iff.2 ha), fun H a ha => H a (h.mem_iff.1 ha)⟩

theorem same_any {p : RefOcc → Bool} (hp : NormInv p) {l l' : List RefOcc} (h : SameRefs l l') :
    l.any p = l'.any p := by
  have := perm_any (same_map hp h) id
  rwa [List.any_map, List.any_map] at this

theorem same_all {p : RefOcc → Bool} (hp : NormInv p) {l l' : List RefOcc} (h : SameRefs l l') :
    l.all p = l'.all p := by
  have := perm_all (same_map hp h) id
  rwa [List.all_map, List.all_map] at this

theorem same_length {l l' : List RefOcc} (h : SameRefs l l') : l.length = l'.length := by
  have := List.Perm.length_eq h
  rwa [List.length_map, List.length_map] at this

/-! ## What `check` computes once -/

section
variable {syn : JsSyntax} {st : JsStatic}

theorem exportable_same {refs refs' : List RefOcc} (h : SameRefs refs refs')
    (roots : List SnippetBlock) : ∀ (n : Nat) (vis : List String) (s : SnippetBlock),
      isExportableSnippet refs roots n vis s = isExportableSnippet refs' roots n vis s := by
  intro n
  induction n with
  | zero => intros; simp only [isExportableSnippet]
  | succ n ih =>
    intro vis s
    simp only [isExportableSnippet, ih]
    exact same_all (fun _ => rfl) (same_filter (fun _ => rfl) h)

theorem templateRefs_long (ho : IdentAnswers syn st) (c : Component) :
    SameRefs (templateRefOccs syn st (mapBind (longhand syn) c)) (templateRefOccs syn st c) := by
  have e : ∀ c, templateRefOccs syn st c =
      (fragOccs st c).flatMap (fun f => if f.place == .template then
        (syn.references f.js).map (⟨·, f⟩) else []) ++ (fragVisits st c).flatMap nameRefs := by
    intro c
    unfold templateRefOccs
    congr 1
    induction fragOccs st c with
    | nil => rfl
    | cons f l ih =>
      rw [List.filter_cons, List.flatMap_cons, ← ih]
      split <;> simp
  rw [e, e]
  exact refs_long ho (fun f hf => by simp only [hf, beq_self_eq_true, ite_true]) c

theorem snippetFrame_long (ho : IdentAnswers syn st) (c : Component) :
    moduleSnippetFrame syn st (mapBind (longhand syn) c) = moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame
  rw [rootSnippets_map, List.filterMap_map]
  congr 2
  funext s
  have h : snippetExportable syn st (mapBind (longhand syn) c) (mapSnippet (longhand syn) s) =
      snippetExportable syn st c s := by
    simp only [snippetExportable, rootSnippets_map, List.length_map, isExportableSnippet_map]
    exact exportable_same (templateRefs_long ho c) _ _ _ _
  simp only [Function.comp, mapSnippet_name, h]
  rfl

/-- **The references of the component** (sec-identifier-resolution) are the same. -/
theorem refOccs_long (ho : IdentAnswers syn st) (c : Component) :
    SameRefs (refOccs syn st (mapBind (longhand syn) c)) (refOccs syn st c) := by
  unfold refOccs
  rw [snippetFrame_long ho]
  refine refs_long ho (fun f hf => ?_) c
  dsimp only
  rw [hf]
  rfl

theorem scriptRefs_long (ho : IdentAnswers syn st) (c : Component) :
    (refOccs syn st (mapBind (longhand syn) c)).filter (fun r => r.occ.place != .template) =
      (refOccs syn st c).filter (fun r => r.occ.place != .template) := by
  unfold refOccs
  rw [snippetFrame_long ho]
  refine script_refs_long (fun f r hr => ?_) c
  dsimp only at hr
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
  dsimp only
  split <;> rfl

theorem classRefs_long (ho : IdentAnswers syn st) (c : Component) :
    classRefOccs syn st (mapBind (longhand syn) c) = classRefOccs syn st c := by
  unfold classRefOccs
  rw [snippetFrame_long ho]
  refine frags_long (fun f hf => ?_) st c
  dsimp only
  have : ∀ g : FragOcc, g.js = f.js → st.classNames g.js = [] := fun g hg => by
    rw [hg]; exact ho.classes _ hf.1 hf.2.1
  rw [this _ (by split <;> rfl)]
  rfl

theorem any_eq_flatMap {α : Type} (p : α → Bool) (l : List α) :
    l.any p = !(l.flatMap (fun a => if p a then [()] else [])).isEmpty := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- **The mode is the same** (sec-mode-determination). -/
theorem determineMode_long (ho : IdentAnswers syn st) (o : CheckOptions) (c : Component) :
    determineMode syn st o (mapBind (longhand syn) c) = determineMode syn st o c := by
  unfold determineMode hasTopLevelAwait
  simp only [effectiveRunes_map, isFreeRune_map]
  rw [same_any (fun r => rfl) (refOccs_long ho c), any_eq_flatMap _ (fragOccs _ _), frags_long,
    ← any_eq_flatMap]
  · rfl
  · intro f hf
    simp only [hf.2.2.2, ho.await _ hf.1 hf.2.1, Bool.and_false, Bool.false_eq_true, ite_false]

theorem isUnmarked_long (ho : IdentAnswers syn st) (o : CheckOptions) (c : Component) :
    isUnmarked syn st o (mapBind (longhand syn) c) = isUnmarked syn st o c := by
  unfold isUnmarked
  simp only [effectiveRunes_map]
  rw [same_any (fun r => rfl) (refOccs_long ho c)]
  rfl

end

/-! ## The rules for a context with other fragments and references -/

/-- The context with the fragments `F` and the references `R`. -/
def withRefs (x : Ctx) (F : List FragOcc) (R : List RefOcc) : Ctx := { x with frags := F, refs := R }

/-- `F` and `R` are the fragments and the references of a context up to what the longhand changes:
    expressions that are only an identifier reference, the order of the references of the template,
    and what `normRole` forgets. -/
structure Same (x : Ctx) (F : List FragOcc) (R : List RefOcc) : Prop where
  answers : IdentAnswers x.syn x.st
  frags : ∀ {β : Type} {G : FragOcc → List β}, (∀ f, Bare x.syn f → G f = []) →
    F.flatMap G = x.frags.flatMap G
  refs : SameRefs R x.refs
  scripts : R.filter (fun r => r.occ.place != .template) =
    x.refs.filter (fun r => r.occ.place != .template)

section
variable {x : Ctx} {F : List FragOcc} {R : List RefOcc}

theorem filterMap_eq_flatMap' {α β : Type} (g : α → Option β) (l : List α) :
    l.filterMap g = l.flatMap (fun a => (g a).toList) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h, ih]

theorem filter_eq_flatMap' {α : Type} (p : α → Bool) (l : List α) :
    l.filter p = l.flatMap (fun a => if p a then [a] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem isStoreSub_norm (x : Ctx) : NormInv (·.isStoreSub x.syn x.st x.opts x.c) := fun _ => rfl

theorem same_checkDuplicates (h : Same x F R) :
    (withRefs x F R).checkDuplicates = x.checkDuplicates := by
  unfold checkDuplicates
  refine congrArg (_ ++ ·) (h.frags fun f hf => ?_)
  have hd : (withRefs x F R).syn.declarations f.js = [] := h.answers.declarations _ hf.1 hf.2.1
  simp only [hd, List.filter_nil]
  rfl

theorem same_checkDollarNames (h : Same x F R) :
    (withRefs x F R).checkDollarNames = x.checkDollarNames := by
  unfold checkDollarNames
  refine h.frags fun f hf => ?_
  have hd : (withRefs x F R).syn.declarations f.js = [] := h.answers.declarations _ hf.1 hf.2.1
  simp only [hd, List.filterMap_nil]

theorem same_checkGlobalRefs (h : Same x F R) :
    SameDiags (withRefs x F R).checkGlobalRefs x.checkGlobalRefs :=
  .of_perm (same_filterMap (fun _ => rfl) h.refs)

theorem same_checkArguments (h : Same x F R) :
    SameDiags (withRefs x F R).checkArguments x.checkArguments :=
  .of_perm (same_filterMap (fun _ => rfl) h.refs)

theorem same_checkAssignments (h : Same x F R) :
    SameDiags (withRefs x F R).checkAssignments x.checkAssignments :=
  .of_perm (same_filterMap (fun _ => rfl) h.refs)

theorem same_isEmpty {l l' : List Diagnostic} (h : SameDiags l l') : l.isEmpty = l'.isEmpty := by
  have := List.Perm.isEmpty_eq h
  rwa [List.isEmpty_map, List.isEmpty_map] at this

theorem same_storeDiags (h : Same x F R) (n : String) :
    SameDiags ((withRefs x F R).storeDiags n) (x.storeDiags n) := by
  have hr : SameRefs ((R.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n))
      ((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)) :=
    same_filter (fun _ => rfl) (same_filter (isStoreSub_norm x) h.refs)
  have h1 : ∀ b : Bool, SameDiags
      (if b then (((R.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)).take 1).map
        (fun r => diag .global_reference_invalid r.ref.span) else [])
      (if b then (((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter
        (·.name == n)).take 1).map (fun r => diag .global_reference_invalid r.ref.span) else []) := by
    intro b
    cases b with
    | false => exact .refl _
    | true =>
      refine same_errors (by decide) (fun r : RefOcc => r.ref.span) _ _ ?_
      rw [List.length_take, List.length_take, same_length hr]
  have h2 : ∀ g : RefOcc → Option Diagnostic, NormInv g → SameDiags
      (((R.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)).filterMap g)
      (((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)).filterMap g) :=
    fun g hg => .of_perm (same_filterMap hg hr)
  have h3 : ∀ {a a' b b' : List Diagnostic}, SameDiags a a' → SameDiags b b' →
      SameDiags (if !a.isEmpty then a else b) (if !a'.isEmpty then a' else b') := by
    intro a a' b b' ha hb
    rw [same_isEmpty ha]
    split
    · exact ha
    · exact hb
  have h4 : ∀ (b : Bool) (g : RefOcc → Option Diagnostic), NormInv g → SameDiags
      (if b then ((R.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)).filterMap g
        else [])
      (if b then ((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter
        (·.name == n)).filterMap g else []) := by
    intro b g hg
    cases b with
    | false => exact .refl _
    | true => exact h2 g hg
  unfold storeDiags
  refine h3 (h2 _ ?_) (h3 (h1 _) (h3 (h1 _) (.append (h4 _ _ ?_) (h2 _ ?_)))) <;> exact fun _ => rfl

theorem same_storeNames (h : Same x F R) :
    (withRefs x F R).storeNames.Perm x.storeNames := by
  unfold storeNames
  exact eraseDups_perm (same_map (fun _ => rfl) (same_filter (isStoreSub_norm x) h.refs))

theorem SameDiags.flatMap {α : Type} {g g' : α → List Diagnostic} {l l' : List α}
    (h : l.Perm l') (hg : ∀ a, SameDiags (g a) (g' a)) :
    SameDiags (l.flatMap g) (l'.flatMap g') := by
  refine .trans (.of_perm (List.Perm.flatMap_right g h)) ?_
  unfold SameDiags
  rw [List.map_flatMap, List.map_flatMap]
  exact flatMap_perm _ (fun a _ => hg a)

theorem same_checkStores (h : Same x F R) :
    SameDiags (withRefs x F R).checkStores x.checkStores :=
  .flatMap (same_storeNames h) (same_storeDiags h)

theorem same_warnings {l l' : List Diagnostic} (h : SameDiags l l') :
    l.all (·.severity == .warning) = l'.all (·.severity == .warning) := by
  have := perm_all h (fun k => k.1.severity == .warning)
  rwa [List.all_map, List.all_map] at this

theorem same_checkDollarSnippets (h : Same x F R) :
    (withRefs x F R).checkDollarSnippets = x.checkDollarSnippets := by
  unfold checkDollarSnippets
  refine congrArg (List.filterMap · _) (funext fun b => ?_)
  have hp : ((withRefs x F R).storeNames.filter (fun n =>
        (withRefs x F R).refs.any (fun r => r.name == n && r.occ.place != .template &&
          r.isStoreSub x.syn x.st x.opts x.c) &&
        ((withRefs x F R).storeDiags n).all (·.severity == .warning))).contains b.name =
      (x.storeNames.filter (fun n =>
        x.refs.any (fun r => r.name == n && r.occ.place != .template &&
          r.isStoreSub x.syn x.st x.opts x.c) &&
        (x.storeDiags n).all (·.severity == .warning))).contains b.name := by
    have hq : (fun n => (withRefs x F R).refs.any (fun r => r.name == n && r.occ.place != .template &&
          r.isStoreSub x.syn x.st x.opts x.c) &&
        ((withRefs x F R).storeDiags n).all (·.severity == .warning)) =
        (fun n => x.refs.any (fun r => r.name == n && r.occ.place != .template &&
          r.isStoreSub x.syn x.st x.opts x.c) &&
        (x.storeDiags n).all (·.severity == .warning)) := by
      funext n
      rw [same_warnings (same_storeDiags h n)]
      exact congrArg (· && _) (same_any (fun _ => rfl) h.refs)
    rw [hq]
    exact ((same_storeNames h).filter _).contains_eq
  exact congrArg (fun q => if b.form == .snippet && q then _ else _) hp

theorem same_bindTarget (d : Directive) : (withRefs x F R).bindTarget d = x.bindTarget d := by
  have hm : ∀ e, (withRefs x F R).memberRoot e = x.memberRoot e :=
    fun e => memberRoot_syn (withRefs x F R) x rfl _ e (Nat.le_refl _)
  unfold bindTarget
  cases d.value.bind (·.singleExpression?) with
  | some e => simp only [hm]; rfl
  | none => rfl

theorem same_checkBinds : (withRefs x F R).checkBinds = x.checkBinds := by
  unfold checkBinds
  simp only [same_bindTarget]
  rfl

theorem same_reassigned (h : Same x F R) (b : Binding) :
    (withRefs x F R).reassigned b = x.reassigned b := by
  have hr : R.any (fun r => (r.ref.role == .assign || r.ref.role == .update) &&
      r.binding.any (sameBinding b)) = x.refs.any (fun r =>
        (r.ref.role == .assign || r.ref.role == .update) && r.binding.any (sameBinding b)) :=
    same_any (fun _ => rfl) h.refs
  unfold reassigned
  simp only [same_bindTarget]
  exact congrArg (· || _) hr

theorem same_checkImportsExports (h : Same x F R) :
    (withRefs x F R).checkImportsExports = x.checkImportsExports := by
  unfold checkImportsExports
  simp only [same_reassigned h]
  rfl

theorem same_checkMode (h : Same x F R) :
    SameDiags (withRefs x F R).checkMode x.checkMode := by
  unfold checkMode
  show SameDiags (if x.runes = true then _ else _) (if x.runes = true then _ else _)
  split
  · refine .append ?_ (.refl _)
    refine .of_perm (same_filterMap ?_ h.refs)
    exact fun _ => rfl
  · show SameDiags (if isUnmarked x.syn x.st x.opts x.c = true then _ else _) _
    split
    · exact .refl _
    · refine .of_eq ?_
      rw [filterMap_eq_flatMap', filterMap_eq_flatMap']
      refine h.frags fun f hf => ?_
      simp only [hf.2.2.1]
      rfl

theorem same_checkAwait (h : Same x F R) : (withRefs x F R).checkAwait = x.checkAwait := by
  have ht : F.filter (fun f => f.place == .template && f.role != .pattern && x.syn.topLevelAwait f.js) =
      x.frags.filter (fun f => f.place == .template && f.role != .pattern && x.syn.topLevelAwait f.js) := by
    rw [filter_eq_flatMap', filter_eq_flatMap']
    refine h.frags fun f hf => ?_
    simp only [h.answers.await _ hf.1 hf.2.1, Bool.and_false, Bool.false_eq_true, ite_false]
  unfold checkAwait
  rw [show (withRefs x F R).frags.filter (fun f => f.place == .template && f.role != .pattern &&
    (withRefs x F R).syn.topLevelAwait f.js) = _ from ht]
  rfl

theorem runeDiags_norm (x : Ctx) : NormInv x.runeDiags := by
  intro r
  have hp : ∀ ru p, x.placementCode (normOcc r.occ) ru p = x.placementCode r.occ ru p := by
    intro ru p
    have he : ∀ p, effectiveParent (normOcc r.occ) p = effectiveParent r.occ p := by
      intro p
      unfold effectiveParent
      have : ((normOcc r.occ).role == Role.constInit) = (r.occ.role == Role.constInit) := by
        simp only [normOcc, normRole]
        split
        · split
          · rename_i hr _; rw [hr]
          · rename_i hr _; rw [hr]; rfl
        · rfl
      rw [this]
    cases ru <;> first
      | rfl
      | (unfold placementCode; simp only [he])
  have hc : ∀ site n sp aw rest, x.callDiags (norm r) site n sp aw rest =
      x.callDiags r site n sp aw rest := by
    intros
    unfold callDiags
    simp only [norm, hp]
  have hw : ∀ (steps : List RefStep) (site : RefSite) (sp : Span) (n : String),
      runeDiags.walk x (norm r) site sp n steps = runeDiags.walk x r site sp n steps := by
    intro steps site sp
    induction steps with
    | nil => intro n; simp only [runeDiags.walk]
    | cons s rest ih =>
      intro n
      cases s <;> simp only [runeDiags.walk, hc, ih]
  unfold runeDiags
  exact hw _ _ _ _

theorem runeDiags_withRefs (r : RefOcc) : (withRefs x F R).runeDiags r = x.runeDiags r := by
  have hw : ∀ (steps : List RefStep) (site : RefSite) (sp : Span) (n : String),
      runeDiags.walk (withRefs x F R) r site sp n steps = runeDiags.walk x r site sp n steps := by
    intro steps site sp
    induction steps with
    | nil => intro n; simp only [runeDiags.walk]
    | cons s rest ih =>
      intro n
      cases s with
      | callee sp f aw => simp only [runeDiags.walk]; rfl
      | _ => simp only [runeDiags.walk, ih]
  unfold runeDiags
  exact hw _ _ _ _

theorem same_checkRunes (h : Same x F R) :
    SameDiags (withRefs x F R).checkRunes x.checkRunes := by
  have hr : SameRefs (withRefs x F R).runeRefs x.runeRefs := by
    unfold runeRefs
    show SameRefs (if x.runes = true then _ else _) (if x.runes = true then _ else _)
    split
    · exact same_filter (fun _ => rfl) h.refs
    · exact .refl _
  have hd : ∀ ru, SameDiags
      ((x.laterCalls (withRefs x F R).runeRefs ru).map
        (fun r => diag .props_duplicate r.ref.span))
      ((x.laterCalls x.runeRefs ru).map
        (fun r => diag .props_duplicate r.ref.span)) := by
    intro ru
    have hc : SameRefs ((withRefs x F R).runeRefs.filter (x.callsRune ru))
        (x.runeRefs.filter (x.callsRune ru)) := same_filter (fun _ => rfl) hr
    refine .of_perm (same_map (g := fun r => diag .props_duplicate r.ref.span) (fun _ => rfl) ?_)
    unfold laterCalls
    have ha : ∀ n : Nat, ((withRefs x F R).runeRefs.filter (x.callsRune ru)).any
        (fun q => decide (q.ref.span.start < n)) =
        (x.runeRefs.filter (x.callsRune ru)).any (fun q => decide (q.ref.span.start < n)) :=
      fun n => same_any (fun _ => rfl) hc
    simp only [ha]
    exact same_filter (fun _ => rfl) hc
  unfold checkRunes
  refine .append (.append (.append ?_ (hd .props)) (hd .propsId)) (.refl _)
  rw [show (withRefs x F R).runeDiags = x.runeDiags from funext runeDiags_withRefs]
  exact .of_perm (same_flatMap (runeDiags_norm x) hr)

theorem same_checkProps (h : Same x F R) :
    SameDiags (withRefs x F R).checkProps x.checkProps := by
  unfold checkProps
  show SameDiags (if (!x.runes) = true then _ else _) (if (!x.runes) = true then _ else _)
  split
  · exact .refl _
  · exact .append (.refl _) (.of_perm (same_filterMap (fun _ => rfl) h.refs))

theorem same_checkNonReactive (h : Same x F R) :
    (withRefs x F R).checkNonReactive = x.checkNonReactive := by
  have hi : ∀ b : Binding, NormInv (fun r => r.occ.place == .template && r.ref.depth == 0 &&
      r.binding.any (sameBinding b) &&
      !(match r.occ.role with
        | .directive .bind "this" =>
          !r.occ.ancestors.any (fun | .block k => k != .snippet | _ => false)
        | _ => false)) := by
    intro b r
    refine congrArg (_ && !·) ?_
    have hr : ∀ role : Role, (match normRole role with
        | .directive .bind "this" =>
          !r.occ.ancestors.any (fun | .block k => k != BlockKind.snippet | _ => false)
        | _ => false) = (match role with
        | .directive .bind "this" =>
          !r.occ.ancestors.any (fun | .block k => k != BlockKind.snippet | _ => false)
        | _ => false) := by
      intro role
      by_cases ht : role = .directive .bind "this"
      · rw [ht]; rfl
      · have h1 : normRole role ≠ .directive .bind "this" := by
          unfold normRole
          split
          · split
            · rename_i n hn; rw [hn] at ht; exact absurd rfl ht
            · intro hc; cases hc
          · exact ht
        split
        · rename_i hc; exact absurd hc h1
        · first
            | rfl
            | (split
               · exact absurd rfl ht
               · rfl)
    exact hr r.occ.role
  unfold checkNonReactive
  simp only [same_reassigned h]
  show (if (!x.runes) = true then _ else _) = (if (!x.runes) = true then _ else _)
  split
  · rfl
  · refine congrArg (List.filterMap · _) (funext fun b => ?_)
    exact congrArg (fun q => if (_ || _) && q then _ else _) (same_any (hi b) h.refs)

theorem same_stmtRefs (h : Same x F R) : (withRefs x F R).stmtRefs = x.stmtRefs := by
  funext code
  have e : ∀ l : List RefOcc, l.filter (fun r => r.occ.place == .instanceScript && r.occ.js == code) =
      (l.filter (fun r => r.occ.place != .template)).filter
        (fun r => r.occ.place == .instanceScript && r.occ.js == code) := by
    intro l
    rw [List.filter_filter]
    congr 1
    funext r
    cases r.occ.place <;> simp
  unfold stmtRefs
  rw [show (withRefs x F R).refs = R from rfl, e R, h.scripts, ← e]

theorem same_checkLegacy (h : Same x F R) : (withRefs x F R).checkLegacy = x.checkLegacy := by
  have h1 : (withRefs x F R).reactiveEdges = x.reactiveEdges := by
    unfold reactiveEdges dependencies assignments
    simp only [same_stmtRefs h]
    rfl
  have h2 : F.flatMap (fun f => x.st.dollarLabels f.js) =
      x.frags.flatMap (fun f => x.st.dollarLabels f.js) :=
    h.frags fun f hf => h.answers.labels _ hf.1 hf.2.1
  have h3 : ∀ p : RefOcc → Bool, NormInv p → (withRefs x F R).refs.any p = x.refs.any p :=
    fun p hp => same_any hp h.refs
  have h4 : (withRefs x F R).refs.any (fun r => r.name == "$$slots" && r.binding.isNone) =
      x.refs.any (fun r => r.name == "$$slots" && r.binding.isNone) := h3 _ (fun _ => rfl)
  have h5 : ∀ (b : Binding) (sp : List Span), (withRefs x F R).refs.any
      (fun r => (r.binding.any (sameBinding b) && !sp.any (·.contains r.ref.span)) ||
        r.name == "$" ++ b.name) =
      x.refs.any (fun r => (r.binding.any (sameBinding b) && !sp.any (·.contains r.ref.span)) ||
        r.name == "$" ++ b.name) := fun b sp => h3 _ (fun _ => rfl)
  unfold checkLegacy
  simp only [h1, same_stmtRefs h, same_reassigned h, h4, h5]
  rw [show (withRefs x F R).frags.flatMap (fun f => (withRefs x F R).st.dollarLabels f.js) = _ from h2]
  rfl

/-- **The rules read the fragments and the references only up to what the longhand changes**
    (sec-diagnostic-codes). -/
theorem same_base (h : Same x F R) : SameDiags (withRefs x F R).base x.base := by
  unfold base
  exact .append (.append (.append (.append (.append (.append (.append (.append (.append (.append
    (.append (.append (.append (.append (.append (.append (.append (.append
    (.of_eq (same_checkDuplicates h)) (.of_eq (same_checkDollarNames h)))
    (same_checkGlobalRefs h)) (same_checkArguments h)) (same_checkStores h))
    (.of_eq (same_checkDollarSnippets h))) (.of_eq (same_checkImportsExports h)))
    (same_checkMode h)) (.of_eq same_checkBinds)) (.of_eq (same_checkAwait h))) (same_checkRunes h))
    (same_checkProps h)) (same_checkAssignments h)) (.refl x.checkTemplate)) (.refl x.checkScriptWarnings))
    (.of_eq (same_checkNonReactive h))) (.of_eq (same_checkLegacy h))) (.refl x.checkAttributeDuplicates)) (.refl x.checkOptionsElement)

end

/-! ## The rules for the rewritten directives -/

section

theorem mkCtx_long {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st) (o : CheckOptions)
    (c : Component) : mkCtx syn st o (mapBind (longhand syn) c) =
      mapCtx (longhand syn) (withRefs (mkCtx syn st o c)
        (fragOccs st (mapBind (longhand syn) c)) (refOccs syn st (mapBind (longhand syn) c))) := by
  simp only [mkCtx, mapCtx, withRefs, determineMode_long ho, classRefs_long ho,
    fragVisits_map longhand_keeps]

theorem same_mkCtx {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st) (o : CheckOptions)
    (c : Component) : Same (mkCtx syn st o c)
      (fragOccs st (mapBind (longhand syn) c)) (refOccs syn st (mapBind (longhand syn) c)) where
  answers := ho
  frags hG := frags_long hG st c
  refs := refOccs_long ho c
  scripts := scriptRefs_long ho c

/-- The binding target of the longhand is that of the shorthand, at the same position. -/
theorem bindTarget_long (x : Ctx) (d : Directive) :
    (mapCtx (longhand x.syn) x).bindTarget (longhand x.syn d) = x.bindTarget d := by
  rw [bindTarget_ctx]
  rcases longhand_cases x.syn d with h | ⟨hv, hs, ht, h⟩ <;> rw [h]
  simp only [bindTarget, hv, Option.bind_some, Option.bind_none, AttrValue.singleExpression?,
    eraseTs_ident hs, hs]
  rw [ite_eq_right (by simpa using ht)]
  rfl

theorem reassigned_long (x : Ctx) (b : Binding) :
    (mapCtx (longhand x.syn) x).reassigned b = x.reassigned b :=
  reassigned_target x (keeps_longhand x) b

theorem checkBinds_long (x : Ctx) : (mapCtx (longhand x.syn) x).checkBinds = x.checkBinds := by
  have hk := keeps_longhand x
  unfold checkBinds
  rw [binds_map hk.toKeepsName, List.flatMap_map]
  refine flatMap_congr' _ (fun bo hb => ?_)
  have hd := binds_kind x bo hb
  simp only [mapOcc, bindTarget_long, hk.name _ hd, hk.span _ hd]
  simp only [mapCtx, isStoreSubscription_map]
  rfl

theorem checkAwait_long (x : Ctx) : (mapCtx (longhand x.syn) x).checkAwait = x.checkAwait := by
  have hb : ∀ g : Js → Option Span, (∀ e n, x.syn.shape e = .identifier n → g e = none) →
      (mapCtx (longhand x.syn) x).binds.filterMap
        (fun b => (b.d.value.bind (·.singleExpression?)).bind g) =
      x.binds.filterMap (fun b => (b.d.value.bind (·.singleExpression?)).bind g) := by
    intro g hg
    rw [binds_map longhand_keeps, List.filterMap_map]
    refine filterMap_congr' _ (fun bo _ => ?_)
    simp only [Function.comp, mapOcc]
    rcases longhand_cases x.syn bo.d with h | ⟨hv, hs, _, h⟩ <;> rw [h]
    simp only [hv, Option.bind_some, Option.bind_none, AttrValue.singleExpression?]
    exact hg _ _ hs
  unfold checkAwait
  rw [hb _ (fun e n hs => by
    simp only [show (mapCtx (longhand x.syn) x).syn = x.syn from rfl, eraseTs_ident hs, hs])]
  rfl

theorem checkImportsExports_long (x : Ctx) (ho : IdentAnswers x.syn x.st) :
    (mapCtx (longhand x.syn) x).checkImportsExports = x.checkImportsExports := by
  have h2 : moduleSnippetFrame (mapCtx (longhand x.syn) x).syn (mapCtx (longhand x.syn) x).st
      (mapCtx (longhand x.syn) x).c = moduleSnippetFrame x.syn x.st x.c := snippetFrame_long ho x.c
  unfold checkImportsExports
  simp only [h2, reassigned_long]
  refine congrArg (· ++ _) (congrArg (· ++ _) (congrArg (_ ++ ·) ?_))
  refine congrArg (List.flatMap · _) (funext fun it => ?_)
  cases it with
  | exportNamed specs src code =>
    cases src with
    | some _ => rfl
    | none =>
      refine congrArg (List.filterMap · _) (funext fun sp => ?_)
      rw [show moduleFrame (mapCtx (longhand x.syn) x).c = moduleFrame x.c from rfl]
      split
      · rfl
      · split
        · rfl
        · rw [filterMap_visits (f := longhand x.syn) (fun n => by
            cases n with
            | snippetBlock b => cases b; rfl
            | _ => rfl)]
  | _ => rfl

theorem checkMode_long (x : Ctx) (ho : IdentAnswers x.syn x.st) :
    (mapCtx (longhand x.syn) x).checkMode = x.checkMode := by
  unfold checkMode
  simp only [mapCtx, isUnmarked_long ho]
  rfl

theorem checkNonReactive_long (x : Ctx) :
    (mapCtx (longhand x.syn) x).checkNonReactive = x.checkNonReactive := by
  unfold checkNonReactive
  simp only [reassigned_long]
  simp only [mapCtx, instanceFrame_map]
  rfl

theorem checkLegacy_long (x : Ctx) :
    (mapCtx (longhand x.syn) x).checkLegacy = x.checkLegacy := by
  unfold checkLegacy
  rw [show (mapCtx (longhand x.syn) x).reactiveEdges = x.reactiveEdges from rfl,
    show (mapCtx (longhand x.syn) x).runes = x.runes from rfl,
    show (mapCtx (longhand x.syn) x).reactiveStatements = x.reactiveStatements from rfl,
    show (mapCtx (longhand x.syn) x).stmtRefs = x.stmtRefs from rfl,
    show (mapCtx (longhand x.syn) x).instItems = x.instItems from rfl,
    show (mapCtx (longhand x.syn) x).modItems = x.modItems from rfl,
    show (mapCtx (longhand x.syn) x).refs = x.refs from rfl,
    show (mapCtx (longhand x.syn) x).frags = x.frags from rfl,
    show (mapCtx (longhand x.syn) x).st = x.st from rfl,
    show declaredInstanceBindings (mapCtx (longhand x.syn) x).c = declaredInstanceBindings x.c from rfl]
  rw [isCustomElement_map]
  rw [filterMap_visits (f := longhand x.syn) (fun n => by cases n <;> rfl)]
  simp only [reassigned_long]
  rw [show ∀ {g : FragVisit → Bool}, (∀ v, g (mapVisit (longhand x.syn) v) = g v) →
      (mapCtx (longhand x.syn) x).visits.any g = x.visits.any g from fun h => by
        simp only [mapCtx, List.any_map]; congr 1; funext v; exact h v]
  · intro v
    refine any_nodes' (fun n => ?_) v.nodes
    cases n with
    | element e => exact isSlotElement_map _ e
    | _ => rfl

/-- The rules report the same for the rewritten directives, over the same references. -/
theorem base_long (x : Ctx) (ho : IdentAnswers x.syn x.st) :
    (mapCtx (longhand x.syn) x).base = x.base := by
  have hk := keeps_longhand x
  unfold base
  rw [checkDuplicates_map, checkStores_map, checkDollarSnippets_map, checkImportsExports_long x ho,
    checkMode_long x ho, checkBinds_long, checkAwait_long, checkRunes_map, checkProps_map,
    checkTemplate_map hk.toKeepsElement, checkScriptWarnings_map, checkNonReactive_long,
    checkLegacy_long, checkAttributeDuplicates_map hk.toKeepsName,
    checkOptionsElement_map hk.toKeepsElement]
  rfl

/-- The groups of rules report the same for a component and for its longhand. -/
theorem base_shorthand {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st)
    (o : CheckOptions) (c : Component) :
    SameDiags (mkCtx syn st o (mapBind (longhand syn) c)).base (mkCtx syn st o c).base := by
  rw [mkCtx_long ho]
  exact .trans (.of_eq (base_long (withRefs (mkCtx syn st o c) _ _) ho))
    (same_base (same_mkCtx ho o c))

theorem suppressed_long {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st)
    (o : CheckOptions) (c : Component) (d : Diagnostic) :
    (mkCtx syn st o (mapBind (longhand syn) c)).suppressed d = (mkCtx syn st o c).suppressed d := by
  rw [mkCtx_long ho, suppressed_map]
  rfl

/-- `svelte-ignore` comments suppress the same diagnostics on both sides: `suppressed` reads the
    code and, of a warning, the position. -/
theorem suppressed_key (x : Ctx) (d : Diagnostic) : (!x.suppressed d) =
    (fun k : Code × Option Span => !(k.1.severity == .warning && !parseWarning k.1 &&
      (x.scriptIgnoreCodes (k.2.getD d.span)).contains k.1.name)) (key d) := by
  simp only [key, suppressed]
  by_cases h : d.severity = .warning
  · rw [ite_eq_left h]; rfl
  · have : (d.severity == .warning) = false := by
      cases hs : d.severity
      · rfl
      · exact absurd hs h
    rw [show d.code.severity = d.severity from rfl, this]
    rfl

/-- **bind.syntax.shorthand, for `check`** (sec-bind-directive-syntax): for every component without
    a class expression whose name starts with `$` and does not resolve, and all options, the
    component and the component with every shorthand `bind:x` written as `bind:x={x}`, at any depth of
    the template, have the same errors and warnings: the same codes, each as often, and the
    warnings at the same positions. This includes the mode (sec-mode-determination), the store
    subscriptions, the exports, and the warnings that depend on where a variable is referenced
    (state.warn.non-reactive-update). The oracles have to answer like a parser for an expression that
    is one identifier reference (`IdentAnswers`). -/
theorem check_shorthand {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st)
    (o : CheckOptions) (c : Component) (hc : classRefOccs syn st c = []) :
    SameDiags (check syn st o (mapBind (longhand syn) c)) (check syn st o c) := by
  have h0 : ∀ c, classRefOccs syn st c = [] → check syn st o c =
      (mkCtx syn st o c).base.filter (!(mkCtx syn st o c).suppressed ·) := by
    intro c hc
    unfold check
    dsimp only
    rw [show (mkCtx syn st o c).checkClassNames = [] by
      unfold checkClassNames; rw [show (mkCtx syn st o c).classRefs = [] from hc]; rfl,
      List.append_nil]
  rw [h0 c hc, h0 _ ((classRefs_long ho c).trans hc)]
  simp only [suppressed_long ho]
  refine (base_shorthand ho o c).filter (fun k => !(k.1.severity == .warning && !parseWarning k.1 &&
      ((mkCtx syn st o c).scriptIgnoreCodes (k.2.getD ⟨0, 0⟩)).contains k.1.name)) ?_ ?_ <;>
  · intro d
    rw [suppressed_key]
    simp only [key]
    by_cases h : d.severity = .warning
    · rw [ite_eq_left h]; rfl
    · have : (d.code.severity == .warning) = false := by
        cases hs : d.code.severity
        · rfl
        · exact absurd hs h
      simp only [this, Bool.false_and]

/-- The codes of `check` are the same, each as often (positions are implementation-defined,
    sec-diagnostic-codes). -/
theorem check_shorthand_codes {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st)
    (o : CheckOptions) (c : Component) (hc : classRefOccs syn st c = []) :
    ((check syn st o (mapBind (longhand syn) c)).map (·.code)).Perm
      ((check syn st o c).map (·.code)) :=
  (check_shorthand ho o c hc).codes

theorem errors_nil (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    errors (check syn st o c) = [] ↔
      classRefOccs syn st c = [] ∧ errors (mkCtx syn st o c).base = [] := by
  have hs : ∀ (x : Ctx) (l : List Diagnostic), errors (l.filter (!x.suppressed ·)) = errors l := by
    intro x l
    unfold errors
    rw [List.filter_filter]
    congr 1
    funext d
    unfold suppressed
    cases d.severity <;> simp
  have hn : ∀ (ds : List Diagnostic) (r : RefOcc), errors (classNameDiags ds r) ≠ [] := by
    intro ds r
    unfold classNameDiags
    dsimp only
    split
    · intro h; cases h
    · rename_i h
      have he : errors (ds.filter (fun d => d.severity == .error && decide (d.span = r.ref.span))) =
          ds.filter (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
        unfold errors
        rw [List.filter_filter]
        congr 1
        funext d
        cases d.severity <;> simp
      rw [he]
      intro h'
      rw [h'] at h
      exact h rfl
  unfold check
  dsimp only
  rw [hs]
  constructor
  · intro h
    have h' : errors (mkCtx syn st o c).base ++ errors (mkCtx syn st o c).checkClassNames = [] := by
      rw [← h]; unfold errors; rw [List.filter_append]
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h'
    refine ⟨?_, h1⟩
    cases hr : classRefOccs syn st c with
    | nil => rfl
    | cons r rs =>
      have : (mkCtx syn st o c).checkClassNames = classNameDiags ((mkCtx syn st o c).withRef r).base r ++
          rs.flatMap (fun r => classNameDiags ((mkCtx syn st o c).withRef r).base r) := by
        unfold checkClassNames
        rw [show (mkCtx syn st o c).classRefs = r :: rs from hr, List.flatMap_cons]
      rw [this] at h2
      have ha : ∀ a b : List Diagnostic, errors (a ++ b) = [] → errors a = [] := by
        intro a b h
        unfold errors at *
        rw [List.filter_append] at h
        exact (List.append_eq_nil_iff.1 h).1
      exact absurd (ha _ _ h2) (hn _ r)
  · rintro ⟨h1, h2⟩
    have : (mkCtx syn st o c).checkClassNames = [] := by
      unfold checkClassNames
      rw [show (mkCtx syn st o c).classRefs = [] from h1]; rfl
    rw [this, List.append_nil]
    exact h2

/-- **The shorthand is accepted exactly where the longhand is** (bind.syntax.shorthand), for every
    component. -/
theorem check_shorthand_accepted {syn : JsSyntax} {st : JsStatic} (ho : IdentAnswers syn st)
    (o : CheckOptions) (c : Component) :
    errors (check syn st o (mapBind (longhand syn) c)) = [] ↔ errors (check syn st o c) = [] := by
  rw [errors_nil, errors_nil, classRefs_long ho]
  have h : SameDiags (errors (mkCtx syn st o (mapBind (longhand syn) c)).base)
      (errors (mkCtx syn st o c).base) :=
    (base_shorthand ho o c).filter (fun k => k.1.severity == .error) (fun _ => rfl) (fun _ => rfl)
  have := same_isEmpty h
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff] at this
  rw [this]

end

end SvelteStatic.Pkg11Bindings01
