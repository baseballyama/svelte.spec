/-
  Annex D.3 (SvelteStatic), package 01-source-text-04: the hypotheses of the theorems of
  `Pkg01SourceText04.lean` can be satisfied together, on one module:

    import { beforeUpdate } from 'svelte';
    export const d = $derived(1);
    let s = $state(1);
    s = 2;
    export { s };
    const o = $state(0);
    o.p = 3;
    export default o;
    await 1;
    $: $foo;
    $o;
    $$x;

  Every example applies a theorem of the package, so that it also shows what the theorem decides.
-/
import SvelteStatic.Pkg01SourceText04Command

namespace SvelteStatic.Pkg01SourceText04.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText01 (Strip)
open SvelteStatic.Pkg01SourceText02 (Whole)
open SvelteStatic.Pkg03Scoping02 (GlobalName TopDeclared)

/-- A name at `[i, i + 1)` (sec-annex-d-static-es). -/
def nm (n : String) (i : Nat) : Es := .ident n ⟨i, i + 1⟩
/-- The number at `[i, i + 1)`. -/
def num (i : Nat) : Es := .leaf "Literal" ⟨i, i + 1⟩
/-- `const n = rune(1)` at `i` (sec-state, sec-derived). -/
def decl (k : VarKind) (n rune : String) (i : Nat) : Es :=
  .varDecl k [.declarator (nm n (i + 1)) [.call (nm rune (i + 2)) [num (i + 3)] false ⟨i + 2, i + 4⟩]
    ⟨i + 1, i + 4⟩] ⟨i, i + 5⟩
/-- An expression statement (sec-svelte-modules-syntax). -/
def stmt (e : Es) : Es := .node "ExpressionStatement" [e] ⟨e.span.start, e.span.stop + 1⟩

/-- `import { beforeUpdate } from 'svelte'` (source.module.internal-import). -/
def hook : ModuleStatement :=
  .plain (.importDecl "svelte" [(⟨"beforeUpdate", ⟨1, 2⟩⟩, false)] ["beforeUpdate"] ⟨0, 5⟩)
/-- `export const d = $derived(1)` (source.module.derived-invalid-export). -/
def derived : ModuleStatement := .exported (decl .const_ "d" "$derived" 10)
/-- `export { s }` (source.module.state-invalid-export). -/
def list : ModuleStatement := .exportList [(⟨"s", ⟨41, 42⟩⟩, ⟨41, 42⟩)] ⟨40, 45⟩
/-- `export default o` (source.module.state-export-ok, source.module.default-export). -/
def value : ModuleStatement := .exportDefault (nm "o" 70)

/-- The statements before the default export. -/
def before : List ModuleStatement :=
  [hook, derived, .plain (decl .let_ "s" "$state" 20), .plain (stmt (.assign "=" (nm "s" 30) (num 31) ⟨30, 32⟩)),
    list, .plain (decl .const_ "o" "$state" 50),
    .plain (stmt (.assign "=" (.member (nm "o" 60) [] (.name "p") ⟨60, 62⟩) (num 63) ⟨60, 64⟩))]
/-- The statements after the default export. -/
def rest : List ModuleStatement :=
  [.plain (stmt (.await (num 81) ⟨80, 82⟩)), .plain (.labeled true (stmt (nm "$foo" 91)) ⟨90, 95⟩),
    .plain (stmt (nm "$o" 100)), .plain (stmt (nm "$$x" 110))]

/-- The module (sec-svelte-modules). -/
def m : ModuleSyntax := ⟨before ++ value :: rest, ⟨0, 120⟩, {}⟩
/-- The parser gives the module for the text `[97]`, and rejects every other one, also with [TS]
    true, except `[98]`, which it accepts only as TypeScript. -/
def parse : ModuleParser := fun t input =>
  if input = [97] ∨ (t = true ∧ input = [98]) then some m else none
/-- `{ runes: false }` (source.module.runes). -/
def opts : OptValue := .object [⟨"runes", .bool false⟩]

/-! ## source.module.javascript, source.module.no-typescript -/

/-- The warnings about an empty options object: none. -/
def ws : List AnyCode := match validateModule (.object []) with
  | .ok l => l
  | .error _ => []
#guard ws.length == 0

theorem options : validateModule opts = .ok ws := by
  have h0 : validateModule (.object []) = .ok ws := by
    obtain ⟨w, h⟩ : ∃ w, validateModule (.object []) = .ok w := ⟨_, rfl⟩
    unfold ws; rw [h]
  rw [← h0]
  refine validate_congr (by decide +kernel) fun k hk => ?_
  show (List.find? _ [_]).elim _ _ = _
  have : ("runes" == k) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd hk (by decide)
  rw [List.find?_cons]
  simp only [this]
  rfl
theorem undeclared : exportsDeclared m = true := by decide +kernel

/-- `WellFormed`, also with a leading U+FEFF (source.module.javascript). -/
theorem wellFormed : WellFormed parse [0xFEFF, 97] m := ⟨rfl, (exportsDeclared_iff m).mp undeclared⟩

-- `undeclared_export`: `export { s }` alone
example : earlyModule (fun _ _ => some ⟨[list], ⟨0, 9⟩, {}⟩) [97] opts [] = .syntaxError "js_parse_error" :=
  undeclared_export (s := ⟨[list], ⟨0, 9⟩, {}⟩) options rfl List.mem_cons_self List.mem_cons_self
    (by rw [← Pkg03Scoping02.topDeclared_iff]; decide +kernel)
-- `ts_never`: a text that is a module only with [TS] true
example : (parse true [98]).isSome = true ∧ earlyModule parse [98] opts [] = .syntaxError "js_parse_error" :=
  ⟨rfl, (ts_never (parse := parse)).2 options rfl⟩

/-! ## The hypotheses about the trees -/

theorem refs_apart : RefsApart m := (refsApart_iff m).mp (by decide +kernel)
theorem decls_apart : DeclsApart m := by unfold DeclsApart; decide +kernel

/-- An option of a component, `runes`, has no unrecognised name (source.module.runes). -/
example : ∀ p ∈ [(⟨"runes", .bool false⟩ : OptProp)], unrecognised p = false := by decide +kernel

/-- Decides whether a diagnostic is reported. -/
def has (c : ECode) (sp : Span) : Bool := (moduleDiags m.input).any fun d => decide (d.code = c) && decide (d.sp = sp)

theorem has_iff (c : ECode) (sp : Span) : has c sp = true ↔ (⟨c, sp⟩ : EDiag) ∈ moduleDiags m.input := by
  unfold has
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨c', sp'⟩, h, h'⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h
  · exact fun h => ⟨_, h, by simp⟩

/-! ## The errors -/

-- `derived_export_iff`, `state_export_iff`, and not for the state that is only mutated
example : Reported parse [0xFEFF, 97] opts [] ⟨.es .derived_invalid_export, ⟨11, 12⟩⟩ :=
  (reported_ofE wellFormed options ⟨.derived_invalid_export, _⟩ rfl).mpr ((has_iff _ _).mp (by decide +kernel))
example : ∃ st ∈ m.statements, ∃ n, Exports st n ⟨41, 42⟩ ∧
    ∃ d, TopBinding m n d ∧ StateCall d.init ∧ Reassigned m d :=
  (state_export_iff wellFormed options refs_apart decls_apart ⟨41, 42⟩).mp
    ((reported_ofE (filtered := []) wellFormed options ⟨.state_invalid_export, _⟩ rfl).mpr ((has_iff _ _).mp (by decide +kernel)))
example : ¬ Reported parse [0xFEFF, 97] opts [] ⟨.es .state_invalid_export, ⟨70, 71⟩⟩ :=
  fun h => by
    have h := (has_iff _ _).mpr ((reported_ofE wellFormed options ⟨.state_invalid_export, _⟩ rfl).mp h)
    exact absurd h (by decide +kernel)
-- `global_reference_iff`, `store_iff`, `hooks_iff`
example : ∃ n cx, NamedAt m n ⟨110, 111⟩ cx ∧ resolveIn (decls (analyze m.roots)) cx.chain n = none ∧
    (n = "$" ∨ (∃ rest, n = "$$" ++ rest) ∧ n ≠ "$$props" ∧ n ≠ "$$restProps" ∧ n ≠ "$$slots") :=
  (global_reference_iff wellFormed options _).mp
    ((reported_ofE (filtered := []) wellFormed options ⟨.global_reference_invalid, _⟩ rfl).mpr ((has_iff _ _).mp (by decide +kernel)))
example : ∃ n cx, NamedAt m n ⟨100, 101⟩ cx ∧ resolveIn (decls (analyze m.roots)) cx.chain n = none ∧
    n.startsWith "$" = true ∧ 1 < n.length ∧ n ∉ Rune.baseNames ∧ ¬ GlobalName n ∧
    TopDeclared (decls (analyze m.roots)) (dropChars n 1) :=
  (store_iff wellFormed options _).mp
    ((reported_ofE (filtered := []) wellFormed options ⟨.store_invalid_subscription_module, _⟩ rfl).mpr ((has_iff _ _).mp (by decide +kernel)))
example : Reported parse [0xFEFF, 97] opts [] ⟨.es .runes_mode_invalid_import, ⟨0, 5⟩⟩ :=
  (hooks_iff wellFormed options _).mpr
    ⟨hook, List.mem_cons_self, _, _, rfl, .inl List.mem_cons_self⟩

/-- The reference `$foo` satisfies the hypotheses of `dollar_global`
    (source.module.dollar-global). -/
example : ∃ r ∈ refs (analyze m.roots), r.name = "$foo" ∧ r.resolved (decls (analyze m.roots)) = none ∧
    ¬ GlobalName r.name ∧ r.name ∉ Rune.baseNames ∧
    ¬ TopDeclared (decls (analyze m.roots)) (dropChars r.name 1) := by
  have h : (refs (analyze m.roots)).any (fun r => r.name == "$foo" &&
      (r.resolved (decls (analyze m.roots))).isNone) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  refine ⟨r, hr, h.1, h.2, ?_, ?_, ?_⟩
  · rw [h.1]; unfold GlobalName; decide +kernel
  · rw [h.1]; decide +kernel
  · rw [h.1, ← Pkg03Scoping02.topDeclared_iff]; decide +kernel

/-- A rune reference: `$state` of `let s = $state(1)` satisfies the hypotheses of `rune_names`
    (source.module.runes). -/
example : ∃ r ∈ siteRefs m.roots, r.name ∈ Rune.baseNames ∧
    resolveIn (decls (analyze m.roots)) r.ctx.chain r.name = none := by
  have h : (siteRefs m.roots).any (fun r => Rune.baseNames.contains r.name &&
      (resolveIn (decls (analyze m.roots)) r.ctx.chain r.name).isNone) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
  exact ⟨r, hr, h.1, h.2⟩

/-! ## The exports that are accepted -/

/-- `export default o` (source.module.state-export-ok, source.module.default-export): the hypothesis of
    `export_neutral` holds for a state whose property is assigned. -/
theorem value_ok : ∀ n sp, Exports value n sp → ¬ BadExport (m.within before value rest) n := by
  intro n sp h
  cases h
  rw [← badExport_iff (m.within before value rest) ⟨"o", ⟨70, 71⟩⟩]
  decide +kernel

example (filtered : List String) : (m.within before value rest).check opts filtered =
    (m.within before (.plain value.tree) rest).check opts filtered := export_neutral before rest value value_ok

-- the hypothesis of `default_export_neutral`: a number is no identifier
example : ∀ n sp, num 70 ≠ .ident n sp := fun _ _ h => by cases h

/-- The hypotheses of `state_export_ok`. -/
example : ∀ n sp, Exports value n sp → ∃ d, TopBinding (m.within before value rest) n d ∧ StateCall d.init ∧
    ¬ Reassigned (m.within before value rest) d := by
  intro n sp h
  have hs : ((resolveIn (decls (analyze m.roots)) [outerScope] "o").any fun d => d.sp == ⟨51, 52⟩ &&
      (initRune d.init).any fun x => decide (x.1 = .state)) = true := by decide +kernel
  have hany : ∀ {α : Type} {o : Option α} {p : α → Bool}, o.any p = true → ∃ a, o = some a ∧ p a = true := by
    intro α o p h; cases o with
    | none => cases h
    | some a => exact ⟨a, rfl, h⟩
  obtain ⟨d, hd, hx⟩ := hany hs
  rw [Bool.and_eq_true] at hx
  obtain ⟨x, hx1, hx2⟩ := hany hx.2
  have hsc : StateCall d.init := (stateCall_iff _).mpr ⟨x.1, x.2, hx1, .inl (of_decide_eq_true hx2)⟩
  have hb := value_ok n sp h
  cases h
  exact ⟨d, hd, hsc, fun hr => hb ⟨d, hd, .inr ⟨hsc, (reassigned_iff refs_apart decls_apart (topBinding_mem hd)).mpr hr⟩⟩⟩

/-! ## source.module.top-level-await -/

example : Whole .all ∧ Whole .forAwait := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- The module has a top-level `await` and no derived with one (source.module.top-level-await). -/
example (filtered : List String) : (m.strip .all).check opts filtered = m.check opts filtered := by
  refine await_accepted (fun _ h => by cases h) m (.inr fun e he isp args o sp hs a ha w hw => ?_)
  have h : ((nodesL m.roots).all fun e => match e with
    | .call (.ident "$derived" _) args _ _ => args.all fun a => match a with
      | .leaf .. => true
      | _ => false
    | _ => true) = true := by decide +kernel
  have h := List.all_eq_true.mp h _ ((mem_nodesL_iff _ _).mpr ⟨e, he, hs⟩)
  have h := List.all_eq_true.mp h a ha
  split at h
  · cases hw with
    | child _ hc _ => cases hc
  · cases h
-- it does have an `await`, and `awaits` are what `strip` rewrites
#guard (nodesL m.roots).any fun | .await .. => true | _ => false
#guard !(nodesL (m.strip .all).roots).any fun | .await .. => true | _ => false

end SvelteStatic.Pkg01SourceText04.Examples
