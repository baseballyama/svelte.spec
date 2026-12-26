/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: snippets as JavaScript values (sec-snippet-values).

  The model of `SvelteRender/Pkg10TemplateTags06.lean` has snippets as values that a render tag renders. Here
  JavaScript code also works with these values. The expression language is the tiny one
  (sec-annex-d-render-tiny) with `typeof`, calls, `String(e)`, and conversions to a string that can throw:

  * `fnOf`: the values that have a [[Call]] method, and `typeOf`, the `typeof` operator (ECMA-262);
  * `callFn`: what a call does. In development mode a snippet checks that it got the arguments that a
    render tag passes (`tagArgs`); the `children` prop that a `let:` directive gives throws always;
  * `str`, `prim`: ToString and ToPrimitive. In development mode they throw for a snippet;
  * `evalS`: the evaluation of an expression; `textRd`: that of an expression tag;
  * `checkCallee`: step 3.b of RenderRenderTag (sec-renderrendertag) for a callee that is no snippet.

  What the specification leaves to the implementation is the exception `implDefined`: the theorems say
  nothing about it, and the test generator refuses programs that reach it.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Command

namespace SvelteRender.Pkg10TemplateTags08

open SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

/-- The scopes of `Pkg10TemplateTags06`. -/
abbrev Env := Pkg10TemplateTags06.Env

/-! ## Configuration and exceptions -/

/-- Where a component runs: in the browser, or during server rendering (sec-ssr). -/
inductive Side where
  | client
  | server
deriving Repr, DecidableEq

/-- Where the component runs, and whether it was compiled in development mode (sec-compile-options). -/
structure Cfg where
  side : Side
  dev : Bool

/-- The exception with a runtime error code (sec-runtime-errors). -/
def code (c : String) : TV := .obj [("code", .str c)]

/-- An exception of ECMAScript, or one that the specification does not name. -/
def jsError (s : String) : TV := .str s

/-- Marks a behavior that the specification leaves to the implementation (sec-annex-e-10-template-tags). -/
def implDefined : TV := .intr "implementation-defined"

/-- The `children` prop of a component element with a `let:` directive (sec-snippets-children-let): a function
    that is no snippet. -/
def invalidDefault : TV := .intr "invalid_default_snippet"

/-! ## Functions -/

/-- The functions of the model: the snippet number `n`, the `children` prop of sec-snippets-children-let, and
    any other function. -/
inductive Fn where
  | snippet (n : Nat)
  | invalidDefault
  | other (name : String)

/-- The function that a value is, if it has a [[Call]] method (ECMA-262, IsCallable). The two host objects of
    the document are no functions. -/
def fnOf : TV → Option Fn
  | .host n => some (.snippet n)
  | .intr "document" | .intr "document.body" => none
  | .intr "invalid_default_snippet" => some .invalidDefault
  | .intr s => some (.other s)
  | _ => none

/-- The `typeof` operator (ECMA-262, Table 41): `"function"` for the objects that have a [[Call]] method. -/
def typeOf (v : TV) : String :=
  if (fnOf v).isSome then "function" else match v with
    | .undef => "undefined"
    | .null | .arr _ | .obj _ | .host _ | .intr _ => "object"
    | .bool _ => "boolean"
    | .num _ => "number"
    | .str _ => "string"

/-- What an argument of a call is, for the check of snippet.value.direct-call: a DOM node, the output of
    the server, a function, or another value. -/
inductive Arg where
  | node
  | output
  | closure
  | value
deriving Repr, DecidableEq

/-- What a JavaScript value is as an argument. No value is the output of the server: JavaScript code of a
    component has no access to it. -/
def argOf (v : TV) : Arg :=
  if (fnOf v).isSome then .closure else match v with
    | .intr _ => .node
    | _ => .value

/-- The arguments that a render tag with `n` arguments passes to a snippet (sec-rendersnippet): on the client
    the anchor, a DOM node, and a closure for each argument; on the server the output and the values. -/
def tagArgs : Side → List TV → List Arg
  | .client, vs => .node :: vs.map (fun _ => .closure)
  | .server, vs => .output :: vs.map argOf

/-- Whether arguments could be those of a render tag, as a snippet checks them in development mode. -/
def accepts : Side → List Arg → Bool
  | .client, .node :: as => as.all (· == .closure)
  | .server, .output :: _ => true
  | _, _ => false

/-- Call(f, undefined, args) (ECMA-262). A snippet that gets the arguments of a render tag renders its body
    (`mN`); what a call from JavaScript with such arguments does is not specified. -/
def callFn (c : Cfg) (f : Fn) (args : List Arg) : Except TV TV := match f with
  | .snippet _ => .error (if c.dev && !accepts c.side args then code "invalid_snippet_arguments" else implDefined)
  | .invalidDefault => .error (code "invalid_default_snippet")
  | .other _ => .error implDefined

/-! ## Conversions -/

mutual
/-- ToString (ECMA-262). For an array it is Array.prototype.join, which converts the elements in order. For a
    snippet it calls its `toString` method (snippet.value.stringify). -/
def str (c : Cfg) : TV → Except TV String
  | .host _ => .error (if c.dev then code "snippet_without_render_tag" else implDefined)
  | .intr _ => .error implDefined
  | .arr xs => join c xs
  | .undef => .ok "undefined"
  | .null => .ok "null"
  | .bool b => .ok (toStr (.bool b))
  | .num n => .ok (toStr (.num n))
  | .str s => .ok s
  | .obj kvs => .ok (toStr (.obj kvs))
/-- Array.prototype.join with `,`. -/
def join (c : Cfg) : List TV → Except TV String
  | [] => .ok ""
  | [x] => item c x
  | x :: y :: xs => do
    let a ← item c x
    let b ← join c (y :: xs)
    pure (a ++ "," ++ b)
/-- The string of an element in Array.prototype.join: empty for `undefined` and `null`. -/
def item (c : Cfg) : TV → Except TV String
  | .undef | .null => .ok ""
  | .host n => str c (.host n)
  | .intr s => str c (.intr s)
  | .arr xs => join c xs
  | .bool b => str c (.bool b)
  | .num n => str c (.num n)
  | .str s => str c (.str s)
  | .obj kvs => str c (.obj kvs)
end

/-- ToPrimitive (ECMA-262): an object is converted by its `toString` method. -/
def prim (c : Cfg) (v : TV) : Except TV TV := match v with
  | .host _ | .intr _ | .arr _ | .obj _ => (str c v).map .str
  | v => .ok v

/-- The binary operators without `&&`, `||` and `??` (ECMA-262): the strict equalities compare the values, the
    others convert both operands to primitive values, the left one first. -/
def operator (c : Cfg) (op : String) (a b : TV) : Except TV TV :=
  if op == "===" || op == "!==" then .ok (binop op a b)
  else do
    let a ← prim c a
    let b ← prim c b
    pure (binop op a b)

/-- GetV (ECMA-262). The properties of functions are not in the model. -/
def getV (v : TV) (k : String) : Except TV TV := match v with
  | .host _ => .error implDefined
  | .intr s => if s == "document" && k == "body" then .ok (.intr "document.body") else .error implDefined
  | v => getProp v k

/-! ## Expressions -/

/-- The completion of a computation as an expression. -/
def lift' {α : Type} : Except TV α → Rd TV α
  | .ok a => .ret a
  | .error e => .err e

/-- Whether a value is `undefined` or `null`. -/
def nullish (v : TV) : Bool := match v with | .undef | .null => true | _ => false

/-- `attempt(() => e)` of the generated tests: the value of `e`, or if it throws, the runtime error code of the
    exception, and `"threw"` for an exception without one. -/
def attempt (r : Rd TV TV) : Rd TV TV :=
  Cmd.catchRd r fun e => if e == implDefined then .err e else match e with
    | .obj [("code", .str c)] => .ret (.str c)
    | _ => .ret (.str "threw")

mutual
/-- Evaluate(e) (sec-algorithm-runtime-semantics) for the tiny language with functions. `typeof e` and
    `() => e` as an argument of `attempt` are calls of `typeof` and `attempt` in the abstract syntax (`prep`). -/
def evalS (c : Cfg) : TE → Rd TV TV
  | .lit v => .ret v
  | .var x => .read x .ret
  | .arr es => (evalL c es).bind fun vs => .ret (.arr vs)
  | .obj kvs => (evalKV c kvs).bind fun vs => .ret (.obj vs)
  | .mem e k opt => (evalS c e).bind fun v => if opt && nullish v then .ret .undef else lift' (getV v k)
  | .idx e i => (evalS c e).bind fun v => (evalS c i).bind fun k =>
      (lift' (str c k)).bind fun k => lift' (getV v k)
  | .un op e => (evalS c e).bind fun v =>
      if op == "!" then .ret (.bool (!toBoolean v)) else (lift' (prim c v)).bind fun v => .ret (.num (- toNum v))
  | .bin op a b => (evalS c a).bind fun x =>
      if op == "&&" then (if toBoolean x then evalS c b else .ret x)
      else if op == "||" then (if toBoolean x then .ret x else evalS c b)
      else if op == "??" then (if nullish x then evalS c b else .ret x)
      else (evalS c b).bind fun y => lift' (operator c op x y)
  | .cond t a b => (evalS c t).bind fun x => if toBoolean x then evalS c a else evalS c b
  | .call f args => match f with
    | .var "typeof" => (evalL c args).bind fun vs => .ret (.str (typeOf (vs.headD .undef)))
    | .var "String" => (evalL c args).bind fun vs => (lift' (str c (vs.headD (.str "")))).bind fun s => .ret (.str s)
    | .var "attempt" => attempt ((evalL c args).bind fun vs => .ret (vs.headD .undef))
    | f => (evalS c f).bind fun g => (evalL c args).bind fun vs => match fnOf g with
      | some g => lift' (callFn c g (vs.map argOf))
      | none => .err (jsError "TypeError: not a function")
/-- `evalS` for a list. -/
def evalL (c : Cfg) : List TE → Rd TV (List TV)
  | [] => .ret []
  | e :: es => (evalS c e).bind fun v => (evalL c es).bind fun vs => .ret (v :: vs)
/-- `evalS` for the properties of an object literal. -/
def evalKV (c : Cfg) : List (String × TE) → Rd TV (List (String × TV))
  | [] => .ret []
  | (k, e) :: kvs => (evalS c e).bind fun v => (evalKV c kvs).bind fun vs => .ret ((k, v) :: vs)
end

/-- StringifyTextValue (sec-stringifytextvalue). -/
def textOf (c : Cfg) (v : TV) : Except TV TV := if nullish v then .ok (.str "") else (str c v).map .str

/-- The text of an expression tag `{e}` (sec-expression-tag-runtime). -/
def textRd (c : Cfg) (e : TE) : Rd TV TV := (evalS c e).bind fun v => lift' (textOf c v)

/-! ## The callee of a render tag -/

/-- The exception for a nullish callee of a tag that is not optional (sec-renderrendertag step 3.b.ii,
    render.nullish), where `nr` says that the callee is an identifier that denotes a non-reactive binding. -/
def nullError (c : Cfg) (nr : Bool) : TV :=
  if c.dev && c.side == .client then
    (if nr then jsError "an exception" else code "invalid_snippet")
  else implDefined

/-- The callee of a render tag with the arguments `args`, after its evaluation to `v`: a function that is no
    snippet is called, and a nullish value fails if the tag is not optional. -/
def checkCallee (c : Cfg) (nr opt : Bool) (args : Nat) (v : TV) : Except TV TV := match fnOf v with
  | some (.snippet _) => .ok v
  | some f => callFn c f (tagArgs c.side (List.replicate args .undef))
  | none => if nullish v && !opt then .error (nullError c nr) else .ok v

/-- The callee of a render tag (sec-renderrendertag step 3.a, 3.b). -/
def calleeRd (c : Cfg) (nr opt : Bool) (args : Nat) (f : TE) : Rd TV TV :=
  (evalS c f).bind fun v => lift' (checkCallee c nr opt args v)

/-- The render tag `{@render f(args)}`, or `{@render f?.(args)}` when `opt`, as a node of the model. -/
def renderNd (c : Cfg) (nr opt : Bool) (f : TE) (args : List TE) : Nd TV :=
  .render (calleeRd c nr opt args.length f) opt (args.map (evalS c))

/-! ## Lemmas on evaluations -/

section
variable {V : Type} {α β : Type}

theorem run_bind (ρ : String → Res V V) (f : α → Rd V β) : ∀ e : Rd V α,
    (e.bind f).run ρ = match (e.run ρ).2 with
      | .ok a => ((e.run ρ).1 ++ ((f a).run ρ).1, ((f a).run ρ).2)
      | .error x => ((e.run ρ).1, .error x)
  | .ret a => by simp [Rd.bind, Rd.run]
  | .err x => by simp [Rd.bind, Rd.run]
  | .read x k => by
    simp only [Rd.bind, Rd.run]
    cases h : ρ x with
    | mk t r =>
      cases r with
      | error y => rfl
      | ok v =>
        simp only
        rw [run_bind ρ f (k v)]
        cases ((k v).run ρ).2 <;> simp

/-- The completion of an expression that uses the value of another one. -/
theorem eval_bind (O : Ops V) (σ : List V) (E : Env V) {e : Rd V α} {a : α} (h : (eval O σ E e).2 = .ok a)
    (f : α → Rd V β) : (eval O σ E (e.bind f)).2 = (eval O σ E (f a)).2 := by
  simp only [eval] at h ⊢
  rw [run_bind, h]

/-- An exception propagates. -/
theorem eval_bind_error (O : Ops V) (σ : List V) (E : Env V) {e : Rd V α} {x : V}
    (h : (eval O σ E e).2 = .error x) (f : α → Rd V β) : (eval O σ E (e.bind f)).2 = .error x := by
  simp only [eval] at h ⊢
  rw [run_bind, h]

/-- The parts of an evaluation that completes. -/
theorem eval_bind_ok (O : Ops V) (σ : List V) (E : Env V) {e : Rd V α} {f : α → Rd V β} {b : β}
    (h : (eval O σ E (e.bind f)).2 = .ok b) :
    ∃ a, (eval O σ E e).2 = .ok a ∧ (eval O σ E (f a)).2 = .ok b := by
  cases h1 : (eval O σ E e).2 with
  | ok a => rw [eval_bind O σ E h1] at h; exact ⟨a, rfl, h⟩
  | error x => rw [eval_bind_error O σ E h1] at h; cases h
end

theorem eval_lift {α : Type} (O : Ops TV) (σ : List TV) (E : Env TV) (r : Except TV α) :
    (eval O σ E (lift' r)).2 = r := by cases r <;> rfl

theorem eval_ret {α : Type} (O : Ops TV) (σ : List TV) (E : Env TV) (a : α) :
    (eval O σ E (.ret a : Rd TV α)).2 = .ok a := rfl

theorem eval_var (O : Ops TV) (σ : List TV) (E : Env TV) (c : Cfg) (x : String) :
    (eval O σ E (evalS c (.var x))).2 = (envLook O σ E x).2 := by
  simp only [evalS, eval, Rd.run]
  cases h : envLook O σ E x with
  | mk t r => cases r <;> rfl

theorem evalL_one (O : Ops TV) (σ : List TV) (E : Env TV) (c : Cfg) {e : TE} {v : TV}
    (h : (eval O σ E (evalS c e)).2 = .ok v) : (eval O σ E (evalL c [e])).2 = .ok [v] := by
  simp only [evalL]
  rw [eval_bind O σ E h]; rfl

/-! ## The requirements on values -/

section
variable (O : Ops TV) (σ : List TV) (E : Env TV)

/-- **[snippet.value.function]**: `typeof e` is `"function"` for every expression `e` that evaluates to a snippet,
    whatever mode the component runs in: a snippet has a [[Call]] method (`fnOf`, `callFn`). -/
theorem typeof_snippet (c : Cfg) {e : TE} {n : Nat} (h : (eval O σ E (evalS c e)).2 = .ok (.host n)) :
    (eval O σ E (evalS c (.call (.var "typeof") [e]))).2 = .ok (.str "function") := by
  simp only [evalS]
  rw [eval_bind O σ E (evalL_one O σ E c h)]
  rfl

omit O σ E in
theorem typeOf_function (v : TV) : typeOf v = "function" ↔ (fnOf v).isSome = true := by
  unfold typeOf
  cases h : (fnOf v).isSome with
  | true => simp
  | false => cases v <;> simp

/-- `typeof e` is `"function"` exactly for the values that can be called. -/
theorem typeof_function (c : Cfg) {e : TE} {v : TV} (h : (eval O σ E (evalS c e)).2 = .ok v) :
    (eval O σ E (evalS c (.call (.var "typeof") [e]))).2 = .ok (.str "function") ↔ (fnOf v).isSome = true := by
  simp only [evalS]
  rw [eval_bind O σ E (evalL_one O σ E c h), eval_ret, ← typeOf_function v]
  exact ⟨fun h => TV.str.inj (Except.ok.inj h), fun h => congrArg (fun s => (Except.ok (TV.str s) : Except TV TV)) h⟩

end

/-- The arguments that a render tag passes (sec-rendersnippet): on the client a DOM node and then only
    closures, on the server the output and then any values. -/
def FromTag (s : Side) (args : List Arg) : Prop := ∃ vs, match s with
  | .client => args = .node :: vs ∧ ∀ a ∈ vs, a = .closure
  | .server => args = .output :: vs

theorem accepts_iff (s : Side) (args : List Arg) : accepts s args = true ↔ FromTag s args := by
  unfold FromTag
  cases s <;> cases args with
  | nil => simp [accepts]
  | cons a as => cases a <;> simp [accepts]

/-- What a render tag passes is accepted, so the check never fails for a render tag. -/
theorem tagArgs_accepted (s : Side) (vs : List TV) : FromTag s (tagArgs s vs) := by
  cases s
  · exact ⟨_, rfl, fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl⟩
  · exact ⟨_, rfl⟩

/-- Whether an expression is a name that the evaluation treats as an operator (`typeof`, `String`, `attempt`). -/
def Operator (f : TE) : Prop := f = .var "typeof" ∨ f = .var "String" ∨ f = .var "attempt"

theorem evalS_call (c : Cfg) {f : TE} (hf : ¬ Operator f) (args : List TE) :
    evalS c (.call f args) = (evalS c f).bind fun g => (evalL c args).bind fun vs => match fnOf g with
      | some g => lift' (callFn c g (vs.map argOf))
      | none => .err (jsError "TypeError: not a function") := by
  simp only [Operator, not_or] at hf
  exact evalS.eq_13 c f args hf.1 hf.2.1 hf.2.2

section
variable (O : Ops TV) (σ : List TV) (E : Env TV)

/-- **[snippet.value.direct-call]**: in development mode, on the client and on the server, a call expression
    whose callee evaluates to a snippet throws `invalid_snippet_arguments`, unless the values of the arguments
    are such as a render tag passes (`FromTag`): on the client a DOM node and then only functions. -/
theorem direct_call {c : Cfg} (hd : c.dev = true) {f : TE} (hf : ¬ Operator f) {args : List TE} {n : Nat}
    {vs : List TV} (h : (eval O σ E (evalS c f)).2 = .ok (.host n)) (ha : (eval O σ E (evalL c args)).2 = .ok vs)
    (hn : ¬ FromTag c.side (vs.map argOf)) :
    (eval O σ E (evalS c (.call f args))).2 = .error (code "invalid_snippet_arguments") := by
  rw [evalS_call c hf, eval_bind O σ E h, eval_bind O σ E ha]
  rw [← accepts_iff, Bool.not_eq_true] at hn
  simp only [fnOf, eval_lift, callFn, hd, hn, Bool.not_false, Bool.and_self, ite_true]

/-- **[snippet.value.direct-call]**, the examples: a call without arguments, one whose first argument is no DOM
    node, and every call on the server throw. -/
theorem direct_call_cases (s : Side) (vs : List TV) :
    (vs = [] ∨ s = .server ∨ ∃ v w, vs = v :: w ∧ argOf v ≠ .node) → ¬ FromTag s (vs.map argOf) := by
  have no : ∀ v : TV, argOf v ≠ .output := by
    intro v; unfold argOf; split
    · intro h; cases h
    · split <;> intro h <;> cases h
  rintro h ⟨w, hw⟩
  cases s with
  | server =>
    cases vs with
    | nil => cases hw
    | cons v vs => exact no v (List.cons.inj hw).1
  | client =>
    rcases h with rfl | h | ⟨v, vs, rfl, h⟩
    · cases hw.1
    · cases h
    · exact h (List.cons.inj hw.1).1

/-- The exception of a conversion of a snippet to a string in development mode. -/
theorem str_snippet {c : Cfg} (hd : c.dev = true) (n : Nat) :
    str c (.host n) = .error (code "snippet_without_render_tag") := by simp [str, hd]

theorem join_snippet {c : Cfg} (hd : c.dev = true) (n : Nat) (post : List TV) : ∀ pre : List TV,
    (∀ x ∈ pre, ∃ s, item c x = .ok s) → join c (pre ++ .host n :: post) = .error (code "snippet_without_render_tag")
  | [], _ => by cases post <;> simp [join, item, str_snippet hd, bind, Except.bind]
  | [x], h => by
    obtain ⟨s, hs⟩ := h x (.head _)
    have := join_snippet hd n post [] (fun _ h => by cases h)
    simp only [List.nil_append] at this
    simp [join, hs, this, bind, Except.bind]
  | x :: y :: pre, h => by
    obtain ⟨s, hs⟩ := h x (.head _)
    have := join_snippet hd n post (y :: pre) (fun z hz => h z (.tail _ hz))
    simp only [List.cons_append] at this ⊢
    simp [join, hs, this, bind, Except.bind]

/-- The binary operators that convert their operands to primitive values. -/
def Converts (op : String) : Prop :=
  op ≠ "===" ∧ op ≠ "!==" ∧ op ≠ "&&" ∧ op ≠ "||" ∧ op ≠ "??"

/-- **[snippet.value.stringify]**, in JavaScript: in development mode, on the client and on the server, every
    conversion of a snippet to a string or to a primitive value throws `snippet_without_render_tag`. `e`
    evaluates to a snippet; the conversions are `String(e)`, `-e`, `o[e]`, `e op b` and `a op e` for the
    operators that convert their operands, in particular `'' + e` (where the value of `a` converts without an
    exception), and the text of an expression tag `{e}`. -/
theorem stringify {c : Cfg} (hd : c.dev = true) {e : TE} {n : Nat}
    (h : (eval O σ E (evalS c e)).2 = .ok (.host n)) :
    (eval O σ E (evalS c (.call (.var "String") [e]))).2 = .error (code "snippet_without_render_tag") ∧
      (eval O σ E (evalS c (.un "-" e))).2 = .error (code "snippet_without_render_tag") ∧
      (∀ o v, (eval O σ E (evalS c o)).2 = .ok v →
        (eval O σ E (evalS c (.idx o e))).2 = .error (code "snippet_without_render_tag")) ∧
      (∀ op, Converts op → ∀ a v p, (eval O σ E (evalS c a)).2 = .ok v → prim c v = .ok p →
        (eval O σ E (evalS c (.bin op a e))).2 = .error (code "snippet_without_render_tag") ∧
        (eval O σ E (evalS c (.bin op e a))).2 = .error (code "snippet_without_render_tag")) ∧
      (eval O σ E (textRd c e)).2 = .error (code "snippet_without_render_tag") := by
  have hp : prim c (.host n) = .error (code "snippet_without_render_tag") := by
    simp [prim, str_snippet hd, Except.map]
  refine ⟨?_, ?_, fun o v ho => ?_, fun op ⟨h1, h2, h3, h4, h5⟩ a v p ha hv => ⟨?_, ?_⟩, ?_⟩
  · simp only [evalS]
    rw [eval_bind O σ E (evalL_one O σ E c h)]
    exact eval_bind_error O σ E (by rw [eval_lift]; exact str_snippet hd n) _
  · simp only [evalS]
    rw [eval_bind O σ E h]
    exact eval_bind_error O σ E (by rw [eval_lift]; exact hp) _
  · simp only [evalS]
    rw [eval_bind O σ E ho, eval_bind O σ E h]
    exact eval_bind_error O σ E (by rw [eval_lift]; exact str_snippet hd n) _
  · simp only [evalS]
    rw [eval_bind O σ E ha]
    simp only [beq_iff_eq, h3, h4, h5, ite_false]
    rw [eval_bind O σ E h, eval_lift]
    simp [operator, h1, h2, hv, hp, bind, Except.bind]
  · simp only [evalS]
    rw [eval_bind O σ E h]
    simp only [beq_iff_eq, h3, h4, h5, ite_false]
    rw [eval_bind O σ E ha, eval_lift]
    simp [operator, h1, h2, hp, bind, Except.bind]
  · simp only [textRd]
    rw [eval_bind O σ E h, eval_lift]
    simp [textOf, nullish, str_snippet hd, Except.map]

/-- **[snippet.value.stringify]** for an array that contains a snippet, whose conversion to a string converts the
    elements in order. -/
theorem stringify_array {c : Cfg} (hd : c.dev = true) {e : TE} {n : Nat} {pre post : List TV}
    (hp : ∀ x ∈ pre, ∃ s, item c x = .ok s) (h : (eval O σ E (evalS c e)).2 = .ok (.arr (pre ++ .host n :: post))) :
    (eval O σ E (evalS c (.call (.var "String") [e]))).2 = .error (code "snippet_without_render_tag") ∧
      (eval O σ E (textRd c e)).2 = .error (code "snippet_without_render_tag") := by
  have hs : str c (.arr (pre ++ .host n :: post)) = .error (code "snippet_without_render_tag") := by
    simp only [str]; exact join_snippet hd n post pre hp
  constructor
  · simp only [evalS]
    rw [eval_bind O σ E (evalL_one O σ E c h)]
    exact eval_bind_error O σ E (by rw [eval_lift]; exact hs) _
  · simp only [textRd]
    rw [eval_bind O σ E h, eval_lift]
    simp [textOf, nullish, hs, Except.map]

/-- **[snippet.value.identity]**, the comparison: `a === b` is true when `a` and `b` evaluate to the same
    snippet, and false when they evaluate to different ones. -/
theorem snippet_equal (c : Cfg) {a b : TE} {n m : Nat} (ha : (eval O σ E (evalS c a)).2 = .ok (.host n))
    (hb : (eval O σ E (evalS c b)).2 = .ok (.host m)) :
    (eval O σ E (evalS c (.bin "===" a b))).2 = .ok (.bool (decide (n = m))) := by
  simp only [evalS]
  rw [eval_bind O σ E ha]
  simp only [String.reduceBEq, Bool.false_eq_true, ite_false]
  rw [eval_bind O σ E hb, eval_lift]
  simp only [operator, BEq.rfl, Bool.true_or, ite_true, binop, strictEq]
  congr 2

end

end SvelteRender.Pkg10TemplateTags08
