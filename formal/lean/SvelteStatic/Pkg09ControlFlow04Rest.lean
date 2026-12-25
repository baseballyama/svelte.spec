/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: each.bind-rest (`bind_invalid_each_rest`).

  Which identifiers a context pattern binds inside a rest element is decided on the syntax tree of
  the pattern (`RestBound`, `restIds`) and not by the oracle: `withRests` replaces the answer
  `JsCodes.restIdents` of the input, and `checkBlocks`, the function that `svelte-model check-blocks`
  runs, is `checkUnifiedFull` on this input. The other rules do not read this answer, so the
  theorems of `Pkg09ControlFlow04.lean` and `Pkg09ControlFlow04Scope.lean` hold for `checkBlocks`.
-/
import SvelteStatic.Pkg09ControlFlow04CleanX
import SvelteStatic.Pkg09ControlFlow04Scope
import SvelteStatic.Pkg05DerivedEffects01Model
import SvelteStatic.Pkg13Transitions01Trees

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg03Scoping01 (Scoped InTemplate binds DistinctDeclarations each_scope_contents
  own_unique)
open SvelteStatic.Pkg05DerivedEffects01 (boundIds boundIdsL)
open SvelteStatic.Pkg11Bindings02 (BindAt Reference Member Sequence ValueExpression bareExpr_eraseTs
  reference_value member_value sequence_value innermost_iff bindTarget_value shorthand_none
  valueExpression_iff)
open SvelteStatic.Pkg13Transitions01 (treesIn)
open SvelteStatic.Pkg91AnnexBLegacy02 (Step IgnoreData own_ignores)

/-! ## The identifiers inside a rest element -/

/-- **The pattern binds `n` at `s` inside a rest element** (each.bind-rest): the pattern has, at any
    depth, a rest element whose target is the identifier (`...rest`) or a pattern that binds it
    (`...[third]`, BoundNames of ECMA-262). -/
inductive RestBound : Es → String → Span → Prop
  | rest {a : Es} {sp : Span} {n : String} {s : Span} : (n, s) ∈ boundIds a → RestBound (.rest a sp) n s
  | object {ps : List Es} {sp : Span} {p : Es} {n : String} {s : Span} : p ∈ ps → RestBound p n s →
      RestBound (.objectPat ps sp) n s
  | array {es : List Es} {sp : Span} {e : Es} {n : String} {s : Span} : e ∈ es → RestBound e n s →
      RestBound (.arrayPat es sp) n s
  | property {k : List Es} {v : Es} {sp : Span} {n : String} {s : Span} : RestBound v n s →
      RestBound (.property k v sp) n s
  | default {t v : Es} {sp : Span} {n : String} {s : Span} : RestBound t n s →
      RestBound (.defaultVal t v sp) n s

mutual

/-- The identifiers that a pattern binds inside a rest element (each.bind-rest). -/
def restIds : Es → List (String × Span)
  | .objectPat ps _ => restIdsL ps
  | .arrayPat es _ => restIdsL es
  | .property _ v _ => restIds v
  | .defaultVal t _ _ => restIds t
  | .rest a _ => boundIds a
  | _ => []

/-- `restIds` of the elements of a pattern (each.bind-rest). -/
def restIdsL : List Es → List (String × Span)
  | [] => []
  | e :: es => restIds e ++ restIdsL es

end

theorem mem_restIdsL {n : String} {s : Span} :
    ∀ {es : List Es}, (n, s) ∈ restIdsL es ↔ ∃ e ∈ es, (n, s) ∈ restIds e
  | [] => by simp [restIdsL]
  | e :: es => by
    simp only [restIdsL, List.mem_append, mem_restIdsL (es := es), List.mem_cons, exists_eq_or_imp]

theorem restBound_of_mem (N : Nat) : ∀ (p : Es), sizeOf p < N → ∀ {n : String} {s : Span},
    (n, s) ∈ restIds p → RestBound p n s := by
  induction N with
  | zero => intro p h; omega
  | succ N ih =>
    intro p hN n s h
    cases p with
    | objectPat ps sp =>
      obtain ⟨e, he, h⟩ := mem_restIdsL.mp (by simpa only [restIds] using h)
      have := List.sizeOf_lt_of_mem he
      exact .object he (ih e (by simp at hN; omega) h)
    | arrayPat es sp =>
      obtain ⟨e, he, h⟩ := mem_restIdsL.mp (by simpa only [restIds] using h)
      have := List.sizeOf_lt_of_mem he
      exact .array he (ih e (by simp at hN; omega) h)
    | property k v sp => exact .property (ih v (by simp at hN; omega) (by simpa only [restIds] using h))
    | defaultVal t v sp => exact .default (ih t (by simp at hN; omega) (by simpa only [restIds] using h))
    | rest a sp => exact .rest (by simpa only [restIds] using h)
    | _ => simp [restIds] at h

/-- `restIds` computes the identifiers of `RestBound`. -/
theorem restIds_iff {p : Es} {n : String} {s : Span} : (n, s) ∈ restIds p ↔ RestBound p n s := by
  constructor
  · exact restBound_of_mem _ p (Nat.lt_succ_self _)
  · intro h
    induction h with
    | rest h => simpa only [restIds] using h
    | object he _ ih | array he _ ih => simp only [restIds]; exact mem_restIdsL.mpr ⟨_, he, ih⟩
    | property _ ih | default _ ih => simpa only [restIds] using ih

/-- The syntax trees of the binding pattern `p`. A pattern of the template is given as the target of a
    declarator (`let p`, tools/lean-check/es.js), which introduces its names as the block does. -/
def patternTrees (gs : List PlacedGroup) (p : Js) : List Es :=
  (treesIn gs p).flatMap (fun
    | .varDecl _ ds _ => ds.filterMap (fun | .declarator t _ _ => some t | _ => none)
    | t => [t])

/-- The identifier `i` is bound inside a rest element of the pattern `p`: at its position, the syntax
    tree of `p` binds an identifier inside a rest element (each.bind-rest). -/
def InRest (gs : List PlacedGroup) (p : Js) (i : Ident) : Prop :=
  ∃ t ∈ patternTrees gs p, ∃ n, RestBound t n i.span

/-- The bound identifiers of the pattern `p` that are inside a rest element of its syntax tree. -/
def restsOf (gs : List PlacedGroup) (st : JsStatic) (p : Js) : List Ident :=
  (st.boundNames p).filter (fun i => (patternTrees gs p).any (fun t => (restIds t).any (·.2 == i.span)))

theorem mem_restsOf {gs : List PlacedGroup} {st : JsStatic} {p : Js} {i : Ident} :
    i ∈ restsOf gs st p ↔ i ∈ st.boundNames p ∧ InRest gs p i := by
  unfold restsOf InRest
  simp only [List.mem_filter, List.any_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨n, s⟩, h, rfl⟩; exact ⟨n, restIds_iff.mp h⟩
  · rintro ⟨n, h⟩; exact ⟨_, restIds_iff.mpr h, rfl⟩

/-! ## The unified check with this answer -/

/-- The input of the unified check with the rest identifiers of the syntax trees. -/
def withRests (u : UInput) : UInput :=
  { u with codes := { u.codes with
      restIdents := restsOf u.groups (uSt u.groups u.syntax u.static) } }

/-- **The unified check of a component, with each.bind-rest decided on the syntax trees of the
    context patterns**: what `svelte-model check-blocks` runs (sec-diagnostic-codes). -/
def checkBlocks (u : UInput) (c : Component) : List UDiag := checkUnifiedFull (withRests u) c

theorem withRests_ctx (u : UInput) (c : Component) : (withRests u).ctx c = u.ctx c := rfl

/-! ## The rule -/

theorem bindTarget_ident (x : Ctx) (d : Directive) (n : String) :
    (∃ sp, x.bindTarget d = .ident n sp) ↔ ∃ sp, Reference x.syn d n sp := by
  by_cases hval : ∃ e, ValueExpression d e
  · obtain ⟨e, hv⟩ := hval
    rw [bindTarget_value x hv]
    simp only [reference_value (syn := x.syn) hv]
    cases x.syn.shape (Ctx.bareExpr x.syn e) <;> simp
    split <;> simp
  · have hn : d.value.bind (·.singleExpression?) = none := by
      cases h : d.value.bind (·.singleExpression?) with
      | none => rfl
      | some e => exact absurd ⟨e, (valueExpression_iff d e).mpr h⟩ hval
    unfold Ctx.bindTarget
    rw [hn]
    dsimp only
    constructor
    · rintro ⟨sp, h⟩
      split at h
      · rename_i hv
        split at h
        · cases h
        · rename_i ht
          cases h
          exact ⟨_, .inl ⟨hv, by simpa using ht, rfl, rfl⟩⟩
      · cases h
    · rintro ⟨sp, ⟨hv, ht, rfl, rfl⟩ | ⟨e, _, he, _⟩⟩
      · rw [hv]; simp [ht]
      · exact absurd ⟨e, he⟩ hval

theorem bindTarget_member (x : Ctx) (d : Directive) (n : String) :
    (∃ sp, x.bindTarget d = .member (some (n, sp))) ↔ Member x.syn d n := by
  by_cases hval : ∃ e, ValueExpression d e
  · obtain ⟨e, hv⟩ := hval
    rw [bindTarget_value x hv, member_value (syn := x.syn) hv, innermost_iff]
    cases x.syn.shape (Ctx.bareExpr x.syn e) <;> simp
    split <;> simp
  · have hn : d.value.bind (·.singleExpression?) = none := by
      cases h : d.value.bind (·.singleExpression?) with
      | none => rfl
      | some e => exact absurd ⟨e, (valueExpression_iff d e).mpr h⟩ hval
    unfold Ctx.bindTarget
    rw [hn]
    constructor
    · rintro ⟨sp, h⟩
      dsimp only at h
      split at h
      · split at h <;> cases h
      · cases h
    · rintro ⟨e, _, _, _, _, he, _⟩
      exact absurd ⟨e, he⟩ hval

/-- The codes that the `svelte-ignore` comments name for the node after the nodes `l` of a fragment. -/
theorem nodeIgnores_iff (x : Ctx) {v : FragVisit} {l r : List Node} {n : Node} (hv : v.nodes = l ++ n :: r)
    {up : List Step} (hk : Known up v) (code : String) :
    code ∈ x.nodeIgnores v l.length ↔ Ignored x.runes (⟨l, n⟩ :: up) code := by
  unfold Ctx.nodeIgnores Ignored
  dsimp only
  rw [List.mem_flatMap, hv, List.take_left' rfl]
  simp only [List.mem_append]
  constructor
  · rintro ⟨d, h | h, hc⟩
    · obtain ⟨s, hs, hd⟩ := (hk.ignores d).mp h
      exact ⟨s, List.mem_cons_of_mem _ hs, d, hd, hc⟩
    · exact ⟨_, List.mem_cons_self, d, (own_ignores l d).mp h, hc⟩
  · rintro ⟨s, hs, d, hd, hc⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨d, .inr ((own_ignores l d).mpr hd), hc⟩
    · exact ⟨d, .inl ((hk.ignores d).mpr ⟨s, hs, hd⟩), hc⟩

section
variable (u : UInput) (c : Component)

/-- The name `n` in the scope `env` is declared by the context pattern of an enclosing each block, inside
    a rest element (each.bind-rest). -/
def RestItem (env : Env) (n : String) : Prop :=
  ∃ F b p i, ItemOf (uSt u.groups u.syntax u.static) c env n F b p i ∧ InRest u.groups p i

/-- The model's test for the name of a `bind:` directive (`XCtx.checkBindings`) is `RestItem`. -/
theorem restRoot_iff (hdup : NoDuplicate u c)
    (hdist : DistinctDeclarations (uSt u.groups u.syntax u.static) c) {G : Scoped}
    (hG : InTemplate (uSt u.groups u.syntax u.static) c G) (n : String) :
    (resolve G.env n).any (fun b => b.form == .eachItem &&
      (xctx (withRests u) c).restIdentSpans.contains b.span) = true ↔ RestItem u c G.env n := by
  have hspans : ∀ s, (xctx (withRests u) c).restIdentSpans.contains s = true ↔
      ∃ F b p i, EachAt (uSt u.groups u.syntax u.static) c F b ∧ b.context = some p ∧
        i ∈ (uSt u.groups u.syntax u.static).boundNames p ∧ InRest u.groups p i ∧ i.span = s := by
    intro s
    unfold XCtx.restIdentSpans
    rw [List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨nd, hn, h⟩ := List.mem_flatMap.mp h
      cases nd with
      | eachBlock b =>
        obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain ⟨h1, h2⟩ := mem_restsOf.mp hi
        exact ⟨⟨v.env, v.nodes⟩, b, p, i, ⟨(Pkg03Scoping01.fragVisits_iff _ c _).mp ⟨v, hv, rfl⟩, hn⟩,
          Option.mem_toList.mp hp, h1, h2, rfl⟩
      | _ => cases h
    · rintro ⟨F, b, p, i, ⟨hF, hb⟩, hp, h1, h2, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (Pkg03Scoping01.fragVisits_iff _ c _).mpr hF
      exact ⟨v, hv, List.mem_flatMap.mpr ⟨_, hb, List.mem_flatMap.mpr
        ⟨p, Option.mem_toList.mpr hp, List.mem_map.mpr ⟨i, mem_restsOf.mpr ⟨h1, h2⟩, rfl⟩⟩⟩⟩
  simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, hspans]
  constructor
  · rintro ⟨d, hd, hf, F', b', p', i', hb', hp', hi', hr, hs⟩
    obtain ⟨F, b, p, i, h, rfl⟩ := scoped_item (syn := uSyn u.groups u.syntax) (sp := noSpan) hG
      (.inl rfl) hd hf
    -- the two each blocks declare at the same position, so they have the same scope
    have h1 := h.at_.fragment.opens h.at_.block (.eachBody (st := uSt u.groups u.syntax u.static) b)
    have h2 := hb'.fragment.opens hb'.block (.eachBody (st := uSt u.groups u.syntax u.static) b')
    have hm1 : binds .eachItem .each i ∈ (eachFrame (uSt u.groups u.syntax u.static) b).bindings :=
      (each_scope_contents ..).mpr (.inl ⟨p, h.context, i, h.bound, rfl⟩)
    have hm2 : binds .eachItem .each i' ∈ (eachFrame (uSt u.groups u.syntax u.static) b').bindings :=
      (each_scope_contents ..).mpr (.inl ⟨p', hp', i', hi', rfl⟩)
    obtain ⟨heq, hd'⟩ := own_unique hdist h1 h2 rfl rfl hm1 hm2 hs.symm
    injection heq with he _
    obtain ⟨he1, he2⟩ := List.cons.inj he
    have hn : i'.name = n := (congrArg Binding.name hd').symm.trans h.name
    refine ⟨F', b', p', i', ⟨hb', hp', hi', hn, ?_⟩, hr⟩
    rw [← he1, ← he2]; exact h.sees
  · rintro ⟨F, b, p, i, h, hr⟩
    exact ⟨_, h.resolve ((noDuplicate_iff u c).mp hdup), rfl, F, b, p, i, h.at_, h.context, h.bound,
      hr, rfl⟩

/-- **each.bind-rest**: `bind_invalid_each_rest` is reported at `s` if and only if a `bind:` directive
    `d` at `s`, of an element or a component `e` at any depth of the template, has as its expression
    an identifier `n` (in legacy mode only) or a member expression whose innermost object is the
    identifier `n` (in both modes), and `n` is declared by the context pattern of an enclosing each
    block inside a rest element; the warning is not reported if a `svelte-ignore` comment or
    `warningFilter` removes it. -/
theorem each_bind_rest (hdup : NoDuplicate u c)
    (hdist : DistinctDeclarations (uSt u.groups u.syntax u.static) c) (s : Span) :
    (⟨.ext .bind_invalid_each_rest, s⟩ : UDiag) ∈ checkBlocks u c ↔
      (∃ up env l e r d n, Place (uSt u.groups u.syntax u.static) c up env (l ++ .element e :: r) ∧
        .directive d ∈ e.attributes ∧ d.kind = .bind ∧ d.span = s ∧
        (((u.ctx c).mode ≠ .runes ∧ ∃ sp, Reference (uSyn u.groups u.syntax) d n sp) ∨
          Member (uSyn u.groups u.syntax) d n) ∧
        RestItem u c env n ∧
        ¬ Ignored (u.ctx c).runes (⟨l, .element e⟩ :: up) XCode.bind_invalid_each_rest.name) ∧
      XCode.bind_invalid_each_rest.name ∉ (u.ctx c).scriptIgnoreCodes s ∧
      XCode.bind_invalid_each_rest.name ∉ u.filtered := by
  unfold checkBlocks
  rw [unified_rest_iff]
  refine and_congr ?_ Iff.rfl
  have hw : ∀ (ign : List String) (sp : Span), xdiag .bind_invalid_each_rest s ∈
      XCtx.warn ign .bind_invalid_each_rest sp ↔ sp = s ∧ XCode.bind_invalid_each_rest.name ∉ ign := by
    intro ign sp
    unfold XCtx.warn
    split
    · rename_i h
      have h := List.contains_iff_mem.mp h
      exact ⟨fun h => (by cases h), fun h' => absurd h h'.2⟩
    · rename_i h
      have h : _ ∉ ign := fun h' => h (List.contains_iff_mem.mpr h')
      simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, true_and]
      exact ⟨fun h' => ⟨h'.symm, h⟩, fun h' => h'.1.symm⟩
  have hmode : ¬ (u.ctx c).mode = .runes ↔ (u.ctx c).runes = false := by
    rw [← runes_iff, Bool.not_eq_true]
  -- the rule for one directive
  have rule : ∀ (v : FragVisit), v ∈ fragVisits (uSt u.groups u.syntax u.static) c → ∀ (i : Nat)
      (d : Directive) (en : Option XCode),
      (xdiag .bind_invalid_each_rest s ∈
        (match (u.ctx c).bindTarget d with
          | .ident nm _ =>
            if !(u.ctx c).runes && (resolve v.env nm).any (fun (b : Binding) => b.form == .eachItem &&
                (xctx (withRests u) c).restIdentSpans.contains b.span) then
              XCtx.warn ((u.ctx c).nodeIgnores v i) .bind_invalid_each_rest d.span else []
          | .member (some (nm, _)) =>
            if (resolve v.env nm).any (fun (b : Binding) => b.form == .eachItem &&
                (xctx (withRests u) c).restIdentSpans.contains b.span) then
              XCtx.warn ((u.ctx c).nodeIgnores v i) .bind_invalid_each_rest d.span else []
          | _ => [] : List XDiagnostic) ↔
        ∃ n, d.span = s ∧ (((u.ctx c).mode ≠ .runes ∧ ∃ sp, Reference (uSyn u.groups u.syntax) d n sp) ∨
          Member (uSyn u.groups u.syntax) d n) ∧ RestItem u c v.env n ∧
          XCode.bind_invalid_each_rest.name ∉ (u.ctx c).nodeIgnores v i) := by
    intro v hv i d _
    have hG := (Pkg03Scoping01.fragVisits_iff (uSt u.groups u.syntax u.static) c ⟨v.env, v.nodes⟩).mp
      ⟨v, hv, rfl⟩
    have hrr := restRoot_iff u c hdup hdist hG
    have h1 := bindTarget_ident (u.ctx c) d
    have h2 := bindTarget_member (u.ctx c) d
    have hsyn : (u.ctx c).syn = uSyn u.groups u.syntax := rfl
    rw [hsyn] at h1 h2
    simp only [← h1, ← h2, hmode]
    generalize (u.ctx c).bindTarget d = t
    split
    · rename_i nm sp
      split
      · rename_i hc
        rw [Bool.and_eq_true, Bool.not_eq_true', hrr nm] at hc
        rw [hw]
        constructor
        · rintro ⟨hs, hi⟩; exact ⟨nm, hs, .inl ⟨hc.1, sp, rfl⟩, hc.2, hi⟩
        · rintro ⟨n, hs, _, _, hi⟩; exact ⟨hs, hi⟩
      · rename_i hc
        rw [Bool.and_eq_true, Bool.not_eq_true', hrr nm] at hc
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨n, _, ⟨hr, sp', h⟩ | ⟨sp', h⟩, hi, _⟩
        · cases h; exact absurd ⟨hr, hi⟩ hc
        · cases h
    · rename_i nm sp
      split
      · rename_i hc
        rw [hrr nm] at hc
        rw [hw]
        constructor
        · rintro ⟨hs, hi⟩; exact ⟨nm, hs, .inr ⟨sp, rfl⟩, hc, hi⟩
        · rintro ⟨n, hs, _, _, hi⟩; exact ⟨hs, hi⟩
      · rename_i hc
        rw [hrr nm] at hc
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨n, _, ⟨_, sp', h⟩ | ⟨sp', h⟩, hi, _⟩
        · cases h
        · cases h; exact absurd hi hc
    · rename_i h1 h2
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨n, _, ⟨_, sp', h⟩ | ⟨sp', h⟩, _⟩
      · exact absurd h (h1 _ _)
      · exact absurd h (h2 _ _)
  have hbase : ∀ (e : Element) (d : Directive), ¬ xdiag .bind_invalid_each_rest s ∈
      (match XCtx.boundElementName e with
        | some en => (XCtx.validateBindTarget d e en).toList.map (fun c => xdiag c d.span)
        | none => []) := by
    intro e d h
    split at h
    · rename_i en _
      obtain ⟨k, hk, h⟩ := List.mem_map.mp h
      cases h
      have := X.validateBindTarget_clean d e en _ (Option.mem_toList.mp hk)
      cases this
    · cases h
  unfold XCtx.checkBindings
  dsimp only
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    have hv : v ∈ fragVisits (uSt u.groups u.syntax u.static) c := hv
    obtain ⟨⟨nd, i⟩, hn, h⟩ := List.mem_flatMap.mp h
    cases nd with
    | element e =>
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      cases a with
      | directive d =>
        dsimp only at h
        split at h
        · cases h
        · rename_i hk
          have hk : d.kind = .bind := by
            cases hk' : d.kind <;> first | rfl | (rw [hk'] at hk; exact absurd rfl hk)
          rcases List.mem_append.mp h with h | h
          · exact absurd h (hbase e d)
          · obtain ⟨n, hs, hr, hi, hg⟩ := (rule v hv i d none).mp h
            obtain ⟨up, hp, hkn⟩ := visit_place hv
            obtain ⟨hlt, hget⟩ := List.mem_zipIdx' hn
            have hsplit : v.nodes = v.nodes.take i ++ .element e :: v.nodes.drop (i + 1) := by
              conv => lhs; rw [← List.take_append_drop i v.nodes, List.drop_eq_getElem_cons hlt]
              rw [hget]
            have hlen : (v.nodes.take i).length = i := by rw [List.length_take]; omega
            refine ⟨up, v.env, v.nodes.take i, e, v.nodes.drop (i + 1), d, n, hsplit ▸ hp, ha, hk, hs,
              hr, hi, ?_⟩
            rw [← nodeIgnores_iff (u.ctx c) hsplit hkn, hlen]
            exact hg
      | _ => cases h
    | _ => cases h
  · rintro ⟨up, env, l, e, r, d, n, hp, ha, hk, hs, hr, hi, hg⟩
    obtain ⟨v, hv, rfl, hnodes, hkn⟩ := place_visit hp
    refine ⟨v, hv, List.mem_flatMap.mpr ⟨(.element e, l.length), ?_, ?_⟩⟩
    · rw [List.mem_zipIdx_iff_getElem?, hnodes]; simp
    · refine List.mem_flatMap.mpr ⟨_, ha, ?_⟩
      dsimp only
      rw [ite_eq_right (by rw [hk]; decide)]
      refine List.mem_append_right _ ((rule v hv l.length d none).mpr ⟨n, hs, hr, hi, ?_⟩)
      rw [nodeIgnores_iff (u.ctx c) hnodes hkn]
      exact hg

end

end SvelteStatic.Pkg09ControlFlow04
