/-
  Annex D.6 (SvelteRender), package 00-front-21: the answers of the static semantics for a Svelte module (`Info`), read from
  the scope analysis of the static rules (SvelteStatic/EsScope.lean, ModRunes.lean) and from the paths of the nodes
  (Pkg08Async01Tree.lean).

  Clauses: sec-resolvebinding, sec-rune-references, sec-state-variables, sec-derived-variables, sec-state-fields,
  sec-state-field-declarations, sec-derived-fields, sec-issuspendingawait, sec-state-dev-assignment-value-stale.
-/
import SvelteRender.Pkg00Front21Info
import SvelteStatic.Pkg08Async01Tree
import SvelteStatic.Pkg00Front14

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es
open SvelteStatic.Pkg08Async01 (occsFrom suspB Root)

/-- GetRuneName (sec-getrunename) on the tree of the static rules: `runeOf` for the callee `f`. -/
def esRune (free : Span → Bool) (f : Es) : Option Rune :=
  match f with
  | .ident x sp => if free sp then Rune.ofName? x else none
  | .member (.ident x sp) [] (.name p) _ => if free sp then Rune.ofName? (x ++ "." ++ p) else none
  | .member (.call (.ident x sp) _ _ _) [] (.name p) _ =>
    if free sp && x == "$inspect" && p == "with" then some .inspectWith else none
  | _ => none

/-- The state creation rune of an initializer that makes a signal: `initRune` on the tree of the static rules. -/
def esInit (κ : Info) (i : List Es) : Option Rune :=
  match i with
  | [.call f _ _ _] => signalRune κ (esRune κ.free f)
  | _ => none

/-- The kind that an initializer gives to a variable or field. -/
def kindOfInit (κ : Info) (i : List Es) : Kind := ((esInit κ i).map kindOf).getD .plain

/-- Whether the identifier at `sp` is a rune reference, or a `console` that resolves to no binding. -/
def freeAt (roots : List Es) (sp : Span) : Bool :=
  (siteRefs roots).any (fun r => r.sp == sp && isModRuneRef (decls (analyze roots)) r) ||
    (refs (analyze roots)).any fun r => r.sp == sp && r.name == "console" && (r.resolved (decls (analyze roots))).isNone

/-- The declaration to which the reference `x` at `sp` resolves (sec-resolvebinding); the span of an exported name,
  which is no reference, is `⟨0, 0⟩`, and its declaration is one of the module. -/
def declAt (roots : List Es) (x : String) (sp : Span) : Option Decl :=
  if sp = ⟨0, 0⟩ then resolveIn (decls (analyze roots)) [outerScope] x
  else match (refs (analyze roots)).find? fun r => r.sp == sp && r.name == x with
    | some r => r.resolved (decls (analyze roots))
    | none => none

/-- The kind of the private field `x` in the class with the members `ms`: none if the class does not declare it; the rune
  of its initializer, or of its state field declaration in the constructor (sec-state-field-declarations). -/
def fieldKind (κ : Info) (ms : List Es) (x : String) : Option Kind :=
  let here := ms.filterMap fun
    | .field false (.privateName y) _ v _ => if x = y then some (kindOfInit κ v) else none
    | .field true (.privateName y) _ _ _ | .method _ _ (.privateName y) _ _ _ => if x = y then some .plain else none
    | _ => none
  let ctor := ms.flatMap fun
    | .method .constructor _ _ _ (.func _ _ _ b _ _) _ => b.filterMap fun
      | .node "ExpressionStatement" [.assign "=" (.member (.leaf "ThisExpression" _) _ (.privateName y) _) v _] _ =>
        if x = y ∧ kindOfInit κ [v] ≠ .plain then some (kindOfInit κ [v]) else none
      | _ => none
    | _ => []
  if here.isEmpty then none else some ((ctor ++ here.filter (· ≠ .plain)).headD .plain)

/-- The kind of the private name `x` in the node with the span `sp` and the ancestors `p`, nearest first: that of the
  nearest class that declares it. The heritage of a class is outside its private names (ECMA-262 15.7.14). -/
def privAt (κ : Info) (x : String) : Span → List SvelteStatic.Pkg08Async01.Step → Kind
  | _, [] => .plain
  | sp, s :: p =>
    match s.node with
    | .cls _ _ sup ms _ =>
      if sup.any (fun e => e.span == sp) then privAt κ x s.node.span p
      else (fieldKind κ ms x).getD (privAt κ x s.node.span p)
    | _ => privAt κ x s.node.span p

/-- The compile options that the semantics of a module reads: `dev`, `generate: 'server'`, and `experimental.async`. -/
structure Opts where
  dev : Bool := false
  server : Bool := false
  async : Bool := false
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- **The answers of the static semantics** for the module with the syntax trees `roots`; `ignored` are the spans of the
  nodes that a `svelte-ignore state_snapshot_uncloneable` comment covers, and `quiet` those that `svelte-ignore
  await_reactivity_loss` covers (comments are not in the tree). -/
def infoOf (roots : List Es) (ignored quiet : List Span) (o : Opts) : Info :=
  let free := freeAt roots
  let κ : Info := { Info.js with free, server := o.server }
  let nodes := roots.flatMap (occsFrom [])
  { kind := fun x sp => match declAt roots x sp with
      | some d => kindOfInit κ d.init
      | none => .plain
    free
    priv := fun sp => ((nodes.findSome? fun (p, e) => match e with
      | .member _ _ (.privateName x) sp' => if sp' = sp then some (privAt κ x sp p) else none
      | _ => none).getD .plain)
    suspends := fun sp => o.async && nodes.any fun (p, e) => match e with
      | .await _ sp' => suspB (fun _ => free) .module p && (sp' == sp || (p.takeWhile fun s =>
          !SvelteStatic.Pkg08Async01.isFn s.node).any fun s => s.slot == .arg && s.node.span == sp)
      | _ => false
    used := fun sp => o.dev && !o.server && nodes.any fun (p, e) => match e with
      | .assign op (.member ..) _ sp' => sp' == sp && ["=", "&&=", "||=", "??="].contains op &&
          !(match p with | ⟨.node "ExpressionStatement" .., _⟩ :: _ => true | _ => false)
      | _ => false
    ignored := fun sp => ignored.any fun s => s.start ≤ sp.start && sp.stop ≤ s.stop
    quiet := fun sp => quiet.any fun s => s.start ≤ sp.start && sp.stop ≤ s.stop
    dev := o.dev
    server := o.server }

/-! ## What the answers say -/

/-- The rune of a callee is that of its tree: the static rules and the semantics agree on GetRuneName. -/
theorem esRune_toEs (κ : Info) (f : J) : esRune κ.free (toEs f) = runeOf κ f := by
  cases f
  case labeled l b s => by_cases h : l = "$" <;> simp [toEs, h, esRune, runeOf]
  case member o k ke opt sp =>
    cases ke with
    | cons =>
      cases o
      case labeled l b s => by_cases h : l = "$" <;> cases k <;> simp [toEs, toEsL, h, esRune, runeOf]
      all_goals cases k <;> simp [toEs, toEsL, esRune, runeOf]
    | nil =>
      cases o
      case labeled l b s => by_cases h : l = "$" <;> cases k <;> simp [toEs, toEsL, h, esRune, runeOf]
      case call f as o sp =>
        cases f
        case labeled l b s => by_cases h : l = "$" <;> cases k <;> simp [toEs, toEsL, h, esRune, runeOf]
        all_goals cases k <;> simp [toEs, toEsL, esRune, runeOf]
      all_goals cases k <;> simp [toEs, toEsL, esRune, runeOf]
  all_goals simp [toEs, esRune, runeOf]

theorem esInit_toEs (κ : Info) (i : List J) : esInit κ (toEsL i) = initRune κ i := by
  cases i with
  | nil => rfl
  | cons e es =>
    cases es with
    | cons e' es => cases e <;> simp [toEsL, esInit, initRune]
    | nil =>
      cases e
      case labeled l b s => by_cases h : l = "$" <;> simp [toEsL, toEs, h, esInit, initRune]
      case superCall as ssp sp => simp [toEsL, toEs, esInit, initRune, esRune, signalRune]
      all_goals simp [toEsL, toEs, esInit, initRune, esRune_toEs]

/-- **The kind of a variable** (sec-state-variables, sec-derived-variables): a reference has the kind of the state creation
  rune with which the declaration that it resolves to is initialized, and is an ordinary variable if it resolves to
  no declaration of the module. -/
theorem infoOf_kind (roots : List Es) (ig qu : List Span) (o : Opts) (x : String) (sp : Span) :
    (infoOf roots ig qu o).kind x sp = match declAt roots x sp with
      | some d => ((esInit (infoOf roots ig qu o) d.init).map kindOf).getD .plain
      | none => .plain := by
  simp only [infoOf, kindOfInit]
  split
  · rename_i d _
    have : ∀ (κ κ' : Info), κ.free = κ'.free → κ.server = κ'.server → esInit κ d.init = esInit κ' d.init := by
      intro κ κ' h1 h2
      unfold esInit
      split
      · rw [h1]
        generalize esRune _ _ = r
        cases r with
        | none => rfl
        | some r => cases r <;> simp [signalRune, h2]
      · rfl
    exact congrArg (fun r => (Option.map kindOf r).getD .plain) (this _ _ rfl rfl)
  · rfl

/-- **The checks of development mode are made only there, on the client** (state.dev.production): in production mode and on the
  server, no assignment, `await`, console call or equality operator is special. -/
theorem infoOf_unchecked (roots : List Es) (ig qu : List Span) (o : Opts) (h : o.dev = false ∨ o.server = true) :
    (∀ sp, (infoOf roots ig qu o).used sp = false) ∧ (∀ sp, (infoOf roots ig qu o).tracks sp = false) ∧
      (∀ f, loggedOf (infoOf roots ig qu o) f = none) ∧ ∀ op, (infoOf roots ig qu o).checksEq op = false := by
  have h1 : (o.dev && !o.server) = false := by rcases h with h | h <;> simp [h]
  have h2 : (infoOf roots ig qu o).devClient = false := h1
  refine ⟨fun sp => ?_, fun sp => ?_, fun f => ?_, fun op => ?_⟩
  · simp only [infoOf, h1, Bool.false_and]
  · simp only [Info.tracks, h2, Bool.false_and]
  · unfold loggedOf; split <;> simp only [h2, Bool.false_and, Bool.false_eq_true, ite_false]
  · simp only [Info.checksEq, h2, Bool.false_and]

/-- An identifier is a rune if and only if it is a rune reference (sec-rune-references), or a free `console`. -/
theorem infoOf_free (roots : List Es) (ig qu : List Span) (o : Opts) (sp : Span) :
    (infoOf roots ig qu o).free sp = true ↔
      (∃ r, SvelteStatic.Pkg00Front14.RuneRef roots r ∧ r.sp = sp) ∨
        ∃ r ∈ refs (analyze roots), r.sp = sp ∧ r.name = "console" ∧ r.resolved (decls (analyze roots)) = none := by
  simp only [infoOf, freeAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    SvelteStatic.Pkg00Front14.runeRef_iff, and_assoc]
  constructor
  · rintro (⟨r, h1, h2, h3⟩ | h)
    · exact .inl ⟨r, h1, h3, h2⟩
    · exact .inr h
  · rintro (⟨r, h1, h3, h2⟩ | h)
    · exact .inl ⟨r, h1, h2, h3⟩
    · exact .inr h

end SvelteRender.Pkg00Front21
