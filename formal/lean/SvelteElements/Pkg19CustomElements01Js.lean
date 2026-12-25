/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": a small JavaScript for the
  executable and for the examples: the oracle `jsOracle` of `Pkg19CustomElements01.lean`. It has
  variables, `typeof`, object literals, assignments, output, exceptions, and arrow functions of
  one parameter that can return classes that extend their argument. Free names are resolved with
  the function that the model gives (ce.compile.config-scope); an arrow function keeps the one of
  the place where it was evaluated.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-executable).
-/
import SvelteElements.Pkg19CustomElements01El
import SvelteElements.Concrete

namespace SvelteElements.Pkg19CustomElements01.Js

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete

/-- The members of a class expression `class extends X { ... }`. -/
structure ClassBody where
  fields : List (String × Val) := []
  proto : List (String × Nat) := []
  statics : List (String × Nat) := []

mutual
/-- An expression or statement. `param` is the parameter of the enclosing arrow function; `set` is
    an assignment and also the initialization of a declaration; `log` is a call of
    `console.log`. -/
inductive Ex where
  | lit (v : Val)
  | name (n : String)
  | param
  | typeof (n : String)
  | objNil
  | objCons (k : String) (e : Ex) (rest : Ex)
  | arrow (body : Ex) (ret : Ret)
  | skip
  | seq (a b : Ex)
  | set (n : String) (e : Ex)
  | log (e : Ex)
  | throwE (e : Ex)

/-- What an arrow function returns: the value of an expression; a class that extends the argument,
    with, for each further element of the list, one more class that extends the previous one; or a
    class that extends `HTMLElement`. -/
inductive Ret where
  | value (e : Ex)
  | sub (bodies : List ClassBody)
  | html (body : ClassBody)
end

/-- A value. An `err` is an Error object with a name. -/
inductive CV where
  | val (v : Val)
  | obj (entries : List (String × CV))
  | cls (k : Nat)
  | fn (resolve : String → Option SvelteCore.Loc) (body : Ex) (ret : Ret)
  | err (name : String)

/-- The state: the values of the variables that are initialized, the global object, and the
    output. -/
structure St where
  vars : List (SvelteCore.Loc × CV) := []
  globals : List (String × CV) := []
  out : List String := []

/-- `typeof v` (ECMA-262). -/
def CV.typeOf : CV → String
  | .val v => v.typeOf
  | .obj _ | .err _ => "object"
  | .cls _ | .fn _ _ _ => "function"

/-- How the tests show a value: `typeof v`, and `String(v)` for a primitive value. -/
def CV.show : CV → String
  | .val v => v.show
  | v => v.typeOf

/-- The value of a free name: the variable at its location, a property of the global object when it
    is not resolved, and a ReferenceError when there is none. -/
def readName (resolve : String → Option SvelteCore.Loc) (s : St) (n : String) : Except CV CV :=
  match resolve n with
  | some l => match s.vars.lookup l with
    | some v => .ok v
    | none => .error (.err "ReferenceError")
  | none => match s.globals.lookup n with
    | some v => .ok v
    | none => .error (.err "ReferenceError")

/-- Evaluation, with the value of the parameter of the enclosing function. -/
def eval (resolve : String → Option SvelteCore.Loc) (arg : CV) : St → Ex → St × Except CV CV
  | s, .lit v => (s, .ok (.val v))
  | s, .name n => (s, readName resolve s n)
  | s, .param => (s, .ok arg)
  | s, .typeof n =>
    match resolve n, readName resolve s n with
    | none, .error _ => (s, .ok (.val (.str "undefined")))
    | _, .ok v => (s, .ok (.val (.str v.typeOf)))
    | _, .error x => (s, .error x)
  | s, .objNil => (s, .ok (.obj []))
  | s, .objCons k e rest =>
    match eval resolve arg s e with
    | (s, .error x) => (s, .error x)
    | (s, .ok v) => match eval resolve arg s rest with
      | (s, .ok (.obj es)) => (s, .ok (.obj ((k, v) :: es)))
      | (s, r) => (s, r)
  | s, .arrow body ret => (s, .ok (.fn resolve body ret))
  | s, .skip => (s, .ok (.val .undef))
  | s, .seq a b =>
    match eval resolve arg s a with
    | (s, .error x) => (s, .error x)
    | (s, .ok _) => eval resolve arg s b
  | s, .set n e =>
    match eval resolve arg s e with
    | (s, .error x) => (s, .error x)
    | (s, .ok v) => match resolve n with
      | some l => ({ s with vars := (l, v) :: s.vars }, .ok v)
      | none => (s, .error (.err "ReferenceError"))
  | s, .log e =>
    match eval resolve arg s e with
    | (s, .error x) => (s, .error x)
    | (s, .ok v) => ({ s with out := s.out ++ [v.show] }, .ok (.val .undef))
  | s, .throwE e =>
    match eval resolve arg s e with
    | (s, .error x) => (s, .error x)
    | (s, .ok v) => (s, .error v)

/-- The class of a class expression. -/
def ClassBody.toClass (b : ClassBody) (base : Base) : UserClass Val :=
  { base, fields := b.fields, proto := b.proto, statics := b.statics }

/-- The classes that `Ret.sub` makes, when the next class has the number `n`: the first extends
    `base`, each other the one before it. -/
def subClasses : Nat → Base → List ClassBody → List (UserClass Val)
  | _, _, [] => []
  | n, base, b :: bs => b.toClass base :: subClasses (n + 1) (.cls n) bs

/-- Call(f, undefined, « x »). -/
def callFn (n : Nat) (s : St) (f x : CV) : JsRes CV Val St :=
  match f with
  | .fn resolve body ret =>
    match eval resolve x s body with
    | (s, .error e) => ⟨s, [], .error e⟩
    | (s, .ok _) =>
      match ret with
      | .value e => let r := eval resolve x s e; ⟨r.1, [], r.2⟩
      | .html b => ⟨s, [b.toClass .html], .ok (.cls n)⟩
      | .sub bs =>
        match x with
        | .cls k => ⟨s, subClasses n (.cls k) bs,
            .ok (if bs.isEmpty then x else .cls (n + bs.length - 1))⟩
        | _ => ⟨s, [], .error (.err "TypeError")⟩
  | _ => ⟨s, [], .error (.err "TypeError")⟩

/-- The mode that Web IDL reads from the argument of `attachShadow`. -/
def modeOf : CV → Option ShadowMode
  | .obj es => match es.lookup "mode" with
    | some (.val (.str "open")) => some .open
    | some (.val (.str "closed")) => some .closed
    | _ => none
  | _ => none

/-- The `attachShadow` members of the tests: 1 returns `super.attachShadow(init)`;
    2 does so with `{ ...init, mode: "closed" }`; 3 calls it and returns another element; 4
    returns null without a call; 5 calls it and returns null; 6 returns another element without
    a call. -/
def attachOf (i : Nat) (v : CV) : Override CV :=
  match i with
  | 1 => ⟨some v, .super⟩
  | 2 => ⟨some (match v with
      | .obj es => .obj (setAttr "mode" (.val (.str "closed")) es)
      | v => v), .super⟩
  | 3 => ⟨some v, .other⟩
  | 4 => ⟨none, .null⟩
  | 5 => ⟨some v, .null⟩
  | _ => ⟨none, .other⟩

/-- The oracle of the executable. -/
def jsOracle : ModOracle CV Val Ex St where
  evaluate resolve _ s e := let r := eval resolve (.val .undef) s e; ⟨r.1, [], r.2⟩
  call := callFn
  ofClass := .cls
  toClass v := match v with | .cls k => some k | _ => none
  toClass_ofClass _ := rfl
  openInit := .obj [("mode", .val (.str "open"))]
  shadowMode := modeOf
  openInit_mode := rfl
  toBoolean v := match v with
    | .val v => v.truthy
    | _ => true
  attach := attachOf

end SvelteElements.Pkg19CustomElements01.Js
