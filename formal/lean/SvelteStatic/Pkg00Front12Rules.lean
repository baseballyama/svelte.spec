/-
  Annex D.5 (SvelteStatic), package 00-front-12: the errors of the references of a component (the
  mode, store subscriptions, rune names, bindings) and of legacy mode, with the conditions of the
  clauses (conformance.compiler.reject, conformance.compiler.error-code).
-/
import SvelteStatic.Pkg00Front12

namespace SvelteStatic.Pkg00Front12

open SvelteCore
open SvelteStatic.Pkg03Scoping04 (Views checkCtx Sub Scoped Passes Named LowerGlobal First)

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-! ## The mode -/

/-- The errors of the mode (sec-runes-mode-early-errors, mode.unmarked.declaration-tag). -/
def modeCode : Code → Bool
  | .legacy_props_invalid | .legacy_rest_props_invalid | .legacy_reactive_statement_invalid
  | .declaration_tag_no_legacy_mode => true
  | _ => false

/-- What the modes reject, for the references of `x`. -/
inductive ModeRule (x : Ctx) : Code → Span → Prop
  /-- mode.runes.props-invalid -/
  | props {r : RefOcc} : x.mode = .runes → r ∈ x.refs → r.binding = none → r.name = "$$props" →
      ModeRule x .legacy_props_invalid r.ref.span
  /-- mode.runes.rest-props-invalid -/
  | restProps {r : RefOcc} : x.mode = .runes → r ∈ x.refs → r.binding = none →
      r.name = "$$restProps" → ModeRule x .legacy_rest_props_invalid r.ref.span
  /-- mode.runes.reactive-statement -/
  | reactive {b code : Js} : x.mode = .runes →
      TopLevelItem.labeled "$" b code ∈ itemsOf (instanceScript x.c) →
      ModeRule x .legacy_reactive_statement_invalid code.span
  /-- mode.unmarked.declaration-tag, decl.legacy -/
  | declaration {f : FragOcc} : x.mode = .legacy → isUnmarked x.syn x.st x.opts x.c = false →
      f ∈ x.frags → f.role = .declaration → ModeRule x .declaration_tag_no_legacy_mode f.js.span

/-- The conditions of the codes of `modeCode`. -/
def ModeErr (k : Code) (s : Span) : Prop := ∃ y, Views (mkCtx syn st o c) y s ∧ ModeRule y k s

theorem mode_iff {k : Code} {s : Span} (hk : modeCode k = true) :
    diag k s ∈ check syn st o c ↔ ModeErr syn st o c k s := by
  have hw : Pkg01SourceText02.watched k = true := by cases k <;> first | rfl | cases hk
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  rw [mem_check_view syn st o c hs (by rintro rfl; cases hk)]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [Pkg01SourceText02.base_mode y hw (by rintro rfl; cases hk) (by rintro rfl; cases hk)]
  cases hm : y.mode with
  | runes =>
    obtain ⟨h1, h2, h3, h4⟩ := Pkg01SourceText02.checkMode_props y hm s
    constructor
    · intro h
      cases k <;> first | (cases hk; done) | skip
      · exact absurd h h4
      · obtain ⟨r, a, b, c, rfl⟩ := h1.mp h
        exact .props hm a (Option.isNone_iff_eq_none.mp b) c
      · obtain ⟨b, code, a, rfl⟩ := h3.mp h; exact .reactive hm a
      · obtain ⟨r, a, b, c, rfl⟩ := h2.mp h
        exact .restProps hm a (Option.isNone_iff_eq_none.mp b) c
    · intro h
      cases h with
      | props _ a b c => exact h1.mpr ⟨_, a, by simp [b], c, rfl⟩
      | restProps _ a b c => exact h2.mpr ⟨_, a, by simp [b], c, rfl⟩
      | reactive _ a => exact h3.mpr ⟨_, _, a, rfl⟩
      | declaration h => rw [hm] at h; cases h
  | legacy =>
    rw [Pkg01SourceText02.checkMode_legacy y hm]
    constructor
    · rintro ⟨h1, f, h2, h3, h4⟩; cases h4; exact .declaration hm h1 h2 h3
    · intro h
      cases h with
      | declaration _ h1 h2 h3 => exact ⟨h1, _, h2, h3, rfl⟩
      | props h => rw [hm] at h; cases h
      | restProps h => rw [hm] at h; cases h
      | reactive h => rw [hm] at h; cases h

/-! ## Rune names -/

/-- The errors of rune names (sec-runes-early-errors) that do not depend on the arguments. -/
def runeNameCode : Code → Bool
  | .rune_invalid_computed_property | .rune_renamed | .rune_removed | .rune_invalid_name
  | .rune_missing_parentheses => true
  | _ => false

/-- The conditions of the codes of `runeNameCode`. -/
def RuneNameErr (k : Code) (s : Span) : Prop :=
  ∃ y, Views (mkCtx syn st o c) y s ∧ Pkg04State01.RuneRefErr y k s

theorem runeName_iff {k : Code} {s : Span} (hk : runeNameCode k = true) :
    diag k s ∈ check syn st o c ↔ RuneNameErr syn st o c k s := by
  have hw : Pkg04State01.runeCode k = true := by cases k <;> first | rfl | cases hk
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  rw [mem_check_view syn st o c hs (by rintro rfl; cases hk)]
  exact exists_congr fun y => and_congr_right fun _ => Pkg04State01.mem_base hw

/-! ## Store subscriptions -/

/-- The errors of ClassifyDollarReferences (sec-classifydollarreferences). -/
def storeCode : Code → Bool
  | .store_invalid_scoped_subscription | .store_invalid_subscription
  | .global_reference_invalid => true
  | _ => false

/-- What ClassifyDollarReferences rejects at the span `s`, for the references of `y`. -/
inductive StoreRule (y : Ctx) (s : Span) : Code → Prop
  /-- store.sub.scoped -/
  | scopedName {r : RefOcc} : Sub y r → Scoped y r → r.ref.span = s →
      StoreRule y s .store_invalid_scoped_subscription
  /-- store.sub.module-script -/
  | moduleScript {r : RefOcc} : Sub y r → Passes y r.name → r.occ.place = .moduleScript →
      ¬(isBaseRuneName r.name = true ∧ y.isCallee r = true) → r.ref.span = s →
      StoreRule y s .store_invalid_subscription
  /-- scope.dollar.global-reference: a free `$` or `$$name` -/
  | dollars {r : RefOcc} : r ∈ y.refs → r.binding = none →
      (r.name = "$" ∨ (r.name.startsWith "$$" = true ∧ r.name ≠ "$$props" ∧
        r.name ≠ "$$restProps" ∧ r.name ≠ "$$slots")) → r.ref.span = s →
      StoreRule y s .global_reference_invalid
  /-- store.sub.global -/
  | globalName {n : String} {r : RefOcc} : (∀ r, Sub y r → r.name = n → ¬Scoped y r) →
      (¬Named y n ∨ LowerGlobal y n) → First y n r → r.ref.span = s →
      StoreRule y s .global_reference_invalid

/-- The conditions of the codes of `storeCode`: the references of the template are in the scopes of
    sec-let-directive-scoping (`slotCtx`). -/
def StoreErr (k : Code) (s : Span) : Prop :=
  ∃ y, Views (slotCtx syn st o c) y s ∧ StoreRule y s k

/-- The errors of store subscriptions that `check-unified` reports (`lateDiags`). -/
def storeErrors : List Diagnostic :=
  (checkCtx (slotCtx syn st o c)).filter (fun d => storeCode d.code)

theorem store_iff {k : Code} {s : Span} (hk : storeCode k = true) :
    diag k s ∈ storeErrors syn st o c ↔ StoreErr syn st o c k s := by
  unfold storeErrors StoreErr
  rw [List.mem_filter, and_iff_left (show storeCode (diag k s).code = true from hk)]
  cases k <;> first | (cases hk; done) | skip
  · rw [Pkg03Scoping04.check_global_iff]
    refine exists_congr fun y => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (h | ⟨n, h1, h2, r, h3, h4⟩)
      · obtain ⟨r, h1, h2, h3, h4⟩ := (checkGlobalRefs_iff y _).mp h
        cases h4; exact .dollars h1 h2 h3 rfl
      · exact .globalName h1 h2 h3 h4
    · intro h
      cases h with
      | dollars h1 h2 h3 h4 =>
        subst h4; exact .inl ((checkGlobalRefs_iff y _).mpr ⟨_, h1, h2, h3, rfl⟩)
      | globalName h1 h2 h3 h4 => exact .inr ⟨_, h1, h2, _, h3, h4⟩
  · rw [Pkg03Scoping04.check_scoped_iff]
    refine exists_congr fun y => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨r, h1, h2, h3⟩; exact .scopedName h1 h2 h3
    · intro h; cases h with | scopedName h1 h2 h3 => exact ⟨_, h1, h2, h3⟩
  · rw [Pkg03Scoping04.check_module_iff]
    refine exists_congr fun y => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨r, h1, h2, h3, h4, h5⟩; exact .moduleScript h1 h2 h3 h4 h5
    · intro h; cases h with | moduleScript h1 h2 h3 h4 h5 => exact ⟨_, h1, h2, h3, h4, h5⟩

/-! ## Legacy mode -/

/-- The errors of a whole component in legacy mode (sec-legacy-reactive-early-errors,
    legacy.slot.early.snippet-conflict). -/
def legacyCode : Code → Bool
  | .reactive_declaration_cycle | .slot_snippet_conflict => true
  | _ => false

/-- What the clauses of Annex B reject about a whole component. -/
inductive LegacyErr : Code → Span → Prop
  /-- legacy.reactive.cycle: the graph of the reactive statements has a cycle; at the first one -/
  | cycle {a : String} {code : Js} : (mkCtx syn st o c).mode = .legacy →
      Relation.TransGen (Graph.Edge (mkCtx syn st o c).reactiveEdges) a a →
      (mkCtx syn st o c).reactiveStatements.head? = some code →
      LegacyErr .reactive_declaration_cycle code.span
  /-- legacy.slot.early.snippet-conflict: `$$slots` or a slot element, and a render tag -/
  | slots {s : Span} : ((∃ r ∈ (mkCtx syn st o c).refs, r.name = "$$slots" ∧ r.binding = none) ∨
        ¬ (mkCtx syn st o c).isCustomElement = true ∧
          ∃ v ∈ fragVisits st c, ∃ e, .element e ∈ v.nodes ∧
            Ctx.isSlotElement v.ancestors e = true) →
      (Pkg91AnnexBLegacy02.renderSpans (mkCtx syn st o c)).head? = some s →
      LegacyErr .slot_snippet_conflict s

/-- The errors of `checkLegacy` (sec-annex-b-legacy). -/
def legacyErrors : List Diagnostic :=
  (mkCtx syn st o c).checkLegacy.filter (fun d => legacyCode d.code)

theorem mem_take_one {α : Type} {l : List α} {a : α} : a ∈ l.take 1 ↔ l.head? = some a := by
  cases l <;> simp [eq_comm]

theorem mem_cycle (x : Ctx) (s : Span) : diag .reactive_declaration_cycle s ∈ x.checkLegacy ↔
    x.runes = false ∧ (∃ a, Relation.TransGen (Graph.Edge x.reactiveEdges) a a) ∧
      ∃ code, x.reactiveStatements.head? = some code ∧ code.span = s := by
  rw [← Graph.hasCycle_iff]
  unfold Ctx.checkLegacy
  dsimp only
  constructor
  · intro h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
      · cases h
    · rename_i hr
      simp only [List.mem_append] at h
      rcases h with (((h | h) | h) | h) | h
      · split at h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
        · cases h
      · split at h
        · rename_i hc
          obtain ⟨code, h1, h2⟩ := List.mem_map.mp h
          cases h2
          exact ⟨by simpa using hr, hc, code, mem_take_one.mp h1, rfl⟩
        · cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
      · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
        split at h
        · split at h <;> cases h
        · cases h
      · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
        split at h <;> cases h
  · rintro ⟨hr, hc, code, h1, rfl⟩
    simp only [hr, hc, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨code, mem_take_one.mpr h1, rfl⟩))))

theorem legacy_iff {k : Code} {s : Span} (hk : legacyCode k = true) :
    diag k s ∈ legacyErrors syn st o c ↔ LegacyErr syn st o c k s := by
  unfold legacyErrors
  rw [List.mem_filter, and_iff_left (show legacyCode (diag k s).code = true from hk)]
  have hm : (mkCtx syn st o c).runes = false ↔ (mkCtx syn st o c).mode = .legacy := by
    unfold Ctx.runes; cases (mkCtx syn st o c).mode <;> simp <;> rfl
  cases k <;> first | (cases hk; done) | skip
  · rw [mem_cycle, hm]
    constructor
    · rintro ⟨h1, ⟨a, h2⟩, code, h3, rfl⟩; exact .cycle h1 h2 h3
    · intro h; cases h with | cycle h1 h2 h3 => exact ⟨h1, ⟨_, h2⟩, _, h3, rfl⟩
  · rw [Pkg91AnnexBLegacy02.mem_checkLegacy_iff _ _ rfl]
    constructor
    · rintro ⟨h1, sp, h2, h3⟩; cases h3; exact .slots h1 (mem_take_one.mp h2)
    · intro h; cases h with | slots h1 h2 => exact ⟨h1, _, mem_take_one.mpr h2, rfl⟩

/-- The errors of the places of `slot` attributes and of the default slot
    (sec-slot-attribute-early-errors). -/
def slotCode : Code → Bool
  | .slot_default_duplicate | .slot_attribute_invalid_placement => true
  | _ => false

/-- The errors of `slot` attributes that `check-unified` reports (`lateDiags`). -/
def slotErrors : List Diagnostic :=
  (fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun
    | .element e => Pkg91AnnexBLegacy02.defaultDuplicates v.ancestors e ++
        Pkg91AnnexBLegacy02.placements v e
    | _ => []))

open Pkg15Components02 (ComponentLike) in
open Pkg91AnnexBLegacy02 in
/-- What sec-slot-attribute-early-errors rejects. -/
inductive SlotErr : Code → Span → Prop
  /-- legacy.slot-attr.early.default-duplicate: a child with `slot="default"` and another child of the
      default slot, in any order -/
  | duplicate {up : List Step} {l a b : List Node} {e : Element} {n n' : Node} {sp : Span} :
      Occurs c up l e → ComponentLike e → e.children = a ++ n :: b →
      SlotText (.element e :: nodesOf up) n "default" sp → n' ∈ a ++ b → ¬ BlankText n' →
      ¬ SlottedChild (.element e :: nodesOf up) n' → SlotErr .slot_default_duplicate e.span
  /-- legacy.slot-attr.early.placement -/
  | placement {up : List Step} {l : List Node} {e : Element} : Occurs c up l e → TakesSlot e →
      ¬ SlotElement (nodesOf up) e → ¬ ComponentLike e → ¬ ParentIs (nodesOf up) SnippetNode →
      HasAttr e "slot" → Misplaced (nodesOf up) →
      SlotErr .slot_attribute_invalid_placement e.span

open Pkg15Components02 (ComponentLike) in
open Pkg91AnnexBLegacy02 in
theorem slot_iff {k : Code} {s : Span} :
    diag k s ∈ slotErrors st c ↔ SlotErr c k s := by
  unfold slotErrors
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨up, hf, hu⟩ := fragVisits_place hv
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i e
      obtain ⟨l, r, hl⟩ := List.append_of_mem hn
      have ho : Occurs c up l e := ⟨r, hl ▸ hf⟩
      rcases List.mem_append.mp h with h | h
      · rw [hu.ancestors] at h
        obtain ⟨h1, ⟨a, n, b, n', sp, h2, h3, h4, h5, h6⟩, h7⟩ := mem_defaultDuplicates.mp h
        cases h7; exact .duplicate ho h1 h2 h3 h4 h5 h6
      · obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := (mem_placements hu).mp h
        cases h7; exact .placement ho h1 h2 h3 h4 h5 h6
    · cases h
  · intro h
    cases h with
    | duplicate ho h1 h2 h3 h4 h5 h6 =>
      obtain ⟨r, hf⟩ := ho
      obtain ⟨v, hv, hn, hu⟩ := place_fragVisits st hf
      refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, by rw [hn]; simp; exact .inr (.inl rfl), ?_⟩⟩
      refine List.mem_append_left _ ?_
      rw [hu.ancestors]
      exact mem_defaultDuplicates.mpr ⟨h1, ⟨_, _, _, _, _, h2, h3, h4, h5, h6⟩, rfl⟩
    | placement ho h1 h2 h3 h4 h5 h6 =>
      obtain ⟨r, hf⟩ := ho
      obtain ⟨v, hv, hn, hu⟩ := place_fragVisits st hf
      refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, by rw [hn]; simp; exact .inr (.inl rfl), ?_⟩⟩
      exact List.mem_append_right _ ((mem_placements hu).mpr ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩)

/-! ## Bindings -/

/-- The errors of the expression of a `bind:` directive (sec-bind-directive-early-errors). -/
def bindCode : Code → Bool
  | .bind_invalid_expression | .bind_invalid_parens | .bind_invalid_value
  | .bind_group_invalid_expression | .bind_group_invalid_snippet_parameter => true
  | _ => false

/-- The conditions of the codes of `bindCode`: a `bind:` directive of a node of the template, whose
    names are resolved in the scope of its start tag (sec-let-directive-scoping). -/
def BindErr (k : Code) (s : Span) : Prop :=
  ∃ v ∈ fragVisits st c, ∃ n ∈ v.nodes,
    ∃ b ∈ (Pkg91AnnexBLegacy01.nodeCtx (mkCtx syn st o c) v n).binds,
      Pkg11Bindings02.Reported syn st o c (mkCtx syn st o c).runes b.env b.d (diag k s)

theorem bind_iff {k : Code} {s : Span} :
    diag k s ∈ Pkg91AnnexBLegacy01.bindDiags (mkCtx syn st o c) ↔ BindErr syn st o c k s := by
  unfold Pkg91AnnexBLegacy01.bindDiags BindErr
  simp only [List.mem_flatMap, Pkg11Bindings02.mem_checkBinds_iff]
  exact Iff.rfl

/-- each.context-rune-name: the context of an each block is the identifier `$state` or `$derived`. -/
def eachContextErrors : List Diagnostic :=
  let x := mkCtx syn st o c
  x.visits.flatMap (fun v => v.nodes.flatMap (fun
    | .eachBlock b => match b.context with
      | some p => match x.st.boundNames p with
        | [i] => if (i.name == "$state" || i.name == "$derived") && Ctx.identifierPattern p then
            [diag .state_invalid_placement p.span] else []
        | _ => []
      | none => []
    | _ => []))

/-- The condition of each.context-rune-name. -/
def EachContextErr (s : Span) : Prop :=
  ∃ v ∈ fragVisits st c, ∃ b, Node.eachBlock b ∈ v.nodes ∧ ∃ p i, b.context = some p ∧
    st.boundNames p = [i] ∧ (i.name = "$state" ∨ i.name = "$derived") ∧
    Ctx.identifierPattern p = true ∧ p.span = s

theorem eachContext_iff {k : Code} {s : Span} : diag k s ∈ eachContextErrors syn st o c ↔
    k = .state_invalid_placement ∧ EachContextErr st c s := by
  unfold eachContextErrors EachContextErr
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    split at h
    · split at h
      · split at h
        · split at h
          · rename_i b _ p hp _ i hi hc
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
            rw [List.mem_singleton] at h; cases h
            exact ⟨rfl, v, hv, _, hn, p, i, hp, hi, hc.1, hc.2, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨rfl, v, hv, b, hn, p, i, hp, hi, h1, h2, rfl⟩
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hn, ?_⟩⟩
    simp only [hp]
    show _ ∈ (match st.boundNames p with | [i] => _ | _ => _)
    simp [hi, h1, h2]

end SvelteStatic.Pkg00Front12
