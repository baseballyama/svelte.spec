/-
  Annex D.6 (SvelteRender), package 14-element-directives-01: the oracle that the subcommand
  `directive-values` runs: the tiny expression language (sec-annex-d-render-tiny) with sequence
  expressions, calls that are logged, and the call `ev(e)`, which logs the value of `e` and returns
  it, so that the evaluation of each operand of a sequence expression can be observed.

  `traceLaw` proves that this oracle has the law `SeqLaw` of ECMA-262 for every text, so the
  theorems of `Pkg14ElementDirectives01.lean` hold for what the subcommand computes.
-/
import SvelteRender.Pkg14ElementDirectives01
import SvelteRender.Tiny

namespace SvelteRender.Pkg14ElementDirectives01

open SvelteCore SvelteRender.Tiny

/-! ## Splitting a text at its commas -/

/-- The position in a text: the depth of brackets, and the quote of the string literal it is in,
    with whether the character before is an escaping `\` (sec-annex-d-render-tiny). -/
structure Pos where
  depth : Nat := 0
  quote : Option (Char × Bool) := none

/-- The position after a character (sec-annex-d-render-tiny). -/
def Pos.next (p : Pos) (c : Char) : Pos :=
  match p.quote with
  | some (_, true) => { p with quote := p.quote.map (fun q => (q.1, false)) }
  | some (q, false) =>
    if c == q then { p with quote := none }
    else if c == '\\' then { p with quote := some (q, true) } else p
  | none =>
    if c == '\'' || c == '"' then { p with quote := some (c, false) }
    else if c == '(' || c == '[' || c == '{' then { p with depth := p.depth + 1 }
    else if c == ')' || c == ']' || c == '}' then { p with depth := p.depth - 1 }
    else p

/-- Whether the character is the comma operator of the outermost expression: a comma outside string
    literals and brackets (ECMA-262 13.16). -/
def Pos.isComma (p : Pos) (c : Char) : Bool := c == ',' && p.depth == 0 && p.quote.isNone

/-- Put a character in front of the first piece
    (sec-annex-d-render-tiny). -/
def consHead (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | p :: ps => (c :: p) :: ps

/-- The pieces of a text between the commas of its outermost expression (ECMA-262 13.16). -/
def splitCommas : Pos → List Char → List (List Char)
  | _, [] => [[]]
  | p, c :: cs => if p.isComma c then [] :: splitCommas {} cs else consHead c (splitCommas (p.next c) cs)

theorem splitCommas_ne (p : Pos) (cs : List Char) : splitCommas p cs ≠ [] := by
  cases cs with
  | nil => simp [splitCommas]
  | cons c cs =>
    unfold splitCommas
    split
    · simp
    · cases splitCommas (p.next c) cs <;> simp [consHead]

/-- A piece has no comma of the outermost expression: splitting it again gives itself. -/
theorem splitCommas_pieces : ∀ (cs : List Char) (p : Pos) (q : List Char) (qs : List (List Char)),
    splitCommas p cs = q :: qs → splitCommas p q = [q] ∧ ∀ r ∈ qs, splitCommas {} r = [r]
  | [], p, q, qs, h => by cases h; exact ⟨rfl, by simp⟩
  | c :: cs, p, q, qs, h => by
    unfold splitCommas at h
    split at h
    · cases h
      refine ⟨rfl, fun r hr => ?_⟩
      cases hs : splitCommas {} cs with
      | nil => exact (splitCommas_ne _ _ hs).elim
      | cons q' qs' =>
        obtain ⟨h1, h2⟩ := splitCommas_pieces cs {} q' qs' hs
        rw [hs] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h1
        · exact h2 r hr
    · rename_i hc
      cases hs : splitCommas (p.next c) cs with
      | nil => exact (splitCommas_ne _ _ hs).elim
      | cons q' qs' =>
        rw [hs] at h
        cases h
        obtain ⟨h1, h2⟩ := splitCommas_pieces cs _ q' _ hs
        refine ⟨?_, h2⟩
        unfold splitCommas
        rw [ite_eq_right hc, h1]
        rfl

/-- The operands of an expression fragment as fragments (ECMA-262 13.16). -/
def operands (e : Js) : List Js :=
  (splitCommas {} e.text.toList).map (fun cs => { e with text := String.ofList cs })

/-- The shapes of the trace language: a sequence expression is a text with a comma outside string
    literals and brackets (ECMA-262 13.16). -/
def shapeOf (e : Js) : ExprShape :=
  match operands e with
  | a :: b :: rest => .sequence (a :: b :: rest)
  | _ => .other

/-! ## The oracle -/

section
variable {m : Type → Type} [Monad m] [MonadExceptOf TV m] (h : JsHost m TV (List String))

/-- Append a line to the log, the heap of the oracle
    (sec-annex-d-render-javascript). -/
def logLine (s : String) : m Unit := do
  let l ← h.getHeap
  h.setHeap (l ++ [s])

/-- The text of `e` if the characters are `ev(e)`, with white space around it
    (sec-annex-d-render-tiny). -/
def evArg (cs : List Char) : Option (List Char) :=
  match cs.dropWhile (· == ' ') with
  | 'e' :: 'v' :: '(' :: rest => match rest.reverse.dropWhile (· == ' ') with
    | ')' :: r => some r.reverse
    | _ => none
  | _ => none

/-- The String of a value in the log: a function value is its label
    (sec-annex-d-render-tiny). -/
def showT (v : TV) : String :=
  match v with
  | .obj kvs => match kvs.lookup "fn" with
    | some l => toStr l
    | none => toStr v
  | _ => toStr v

/-- Evaluate an operand: `ev(e)` logs the String of the value of `e` and returns the value; any other
    text is an expression of the tiny language (sec-annex-d-render-tiny). -/
def evalOne (e : Js) : m TV :=
  match evArg e.text.toList with
  | some a => do
    let v ← Tiny.evaluate h { e with text := String.ofList a }
    logLine h s!"ev {showT v}"
    pure v
  | none => Tiny.evaluate h e

/-- Evaluate the operands in order; the value is that of the last (ECMA-262 13.16.1). -/
def evalOps : List Js → m TV
  | [] => pure .undef
  | [e] => evalOne h e
  | e :: es => do
    let _ ← evalOne h e
    evalOps es

/-- Call a function value `{fn: label}`: it logs its label and the Strings of its arguments, with the
    label of its this value in front if that is an object with a `name` (use.name.member). Any
    other value throws. -/
def callFn (f this : TV) (args : List TV) : m TV := do
  let label := match f with
    | .obj kvs => kvs.lookup "fn"
    | _ => none
  match label with
  | some l =>
    let t := match this with
      | .obj kvs => match kvs.lookup "name" with
        | some n => toStr n ++ "."
        | none => ""
      | _ => ""
    logLine h s!"{t}{toStr l}({",".intercalate (args.map showT)})"
    pure .undef
  | none => throwThe TV (.str "TypeError: not a function")

end

/-- The runtime oracle of the trace language; its heap is the log
    (sec-annex-d-render-javascript). -/
def traceOracle : JsOracle TV (List String) where
  undefined := .undef
  null := .null
  ofBool := .bool
  ofString := .str
  ofNat n := .num n
  ofHost := .host
  toHost? v := match v with | .host n => some n | _ => none
  intrinsic := .intr
  typeOf := typeOf
  toBoolean := toBoolean
  isStrictlyEqual := strictEq
  sameValue := strictEq
  sameValueZero := strictEq
  isCallable _ v := match v with | .intr _ => true | _ => false
  isArray _ v := match v with | .arr _ => true | _ => false
  evaluate h e := evalOps h (operands e)
  execute _ _ := throwThe TV (.str "unsupported: statements")
  instantiate _ _ := throwThe TV (.str "unsupported: declarations")
  bindPattern h p v := bindPattern h p v
  bindParameters h ps vs := bindParameters h ps vs
  call h f t args := match f with
    | .intr _ => callT f t args
    | _ => callFn h f t args
  get _ v k := liftE (getProp v k)
  set _ _ _ _ := throwThe TV (.str "unsupported: assignment")
  toStr _ v := pure (toStr v)
  listFromArrayLike _ v := listT v
  ownEntries _ v := entriesT v

/-- The syntax oracle of the trace language: only the shapes of expressions are used
    (sec-annex-d-core-javascript). -/
def traceSyntax : JsSyntax where
  external _ _ _ _ := none
  shape := shapeOf
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

theorem operands_self {e o : Js} (h : o ∈ operands e) : operands o = [o] := by
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp h
  have : splitCommas {} cs = [cs] := by
    cases hs : splitCommas {} e.text.toList with
    | nil => exact (splitCommas_ne _ _ hs).elim
    | cons q qs =>
      obtain ⟨h1, h2⟩ := splitCommas_pieces _ _ _ _ hs
      rw [hs] at hcs
      rcases List.mem_cons.mp hcs with rfl | hcs
      · exact h1
      · exact h2 _ hcs
  simp [operands, this]

theorem evalOps_seq (h : JsHost (OM TV (List String)) TV (List String)) : ∀ ops : List Js,
    (∀ o ∈ ops, operands o = [o]) → evalOps h ops = evalSeq traceOracle h ops
  | [], _ => rfl
  | [e], he => by
    show _ = evalOps h (operands e)
    rw [he e (by simp)]
  | e :: e' :: es, he => by
    have h1 : traceOracle.evaluate h e = evalOne h e := by
      show evalOps h (operands e) = _
      rw [he e (by simp)]; rfl
    rw [evalOps, evalSeq, h1, evalOps_seq h (e' :: es) (fun o ho => he o (by simp_all))]
    all_goals simp

/-- **The oracle of the subcommand has the law of ECMA-262 for sequence expressions**
    (13.16.1), so the hypothesis `SeqLaw` of the theorems on sequence expressions is satisfied by
    what the subcommand runs. -/
theorem traceLaw : SeqLaw traceOracle traceSyntax := by
  intro h e ops hs
  have hops : operands e = ops := by
    simp only [traceSyntax, shapeOf] at hs
    split at hs
    · rename_i ho; cases hs; exact ho
    · cases hs
  show evalOps h (operands e) = _
  rw [evalOps_seq h _ (fun o ho => operands_self ho), hops]

end SvelteRender.Pkg14ElementDirectives01
