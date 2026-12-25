/-
  Annex D.6 (SvelteRender), package 14-element-directives-01: the runtime half of the requirements
  on the values of the `use:`, `class:` and `style:` directives and of attach tags.

  * use.sequence, attach.element.sequence, class.sequence, style.sequence: `use_sequence`,
    `attach_sequence`, `class_sequence`, `style_sequence`, with `seq_value`: an unparenthesized
    sequence expression is evaluated operand by operand and has the value of the last one.
  * use.name.scope: `action_innermost` and its corollaries for an each block context, a snippet
    parameter and a `{@const}` declaration, on the scopes that `render` builds (`itemScope`,
    `snippetScope`, `fragScope`).

  The meaning of a sequence expression is ECMA-262's (13.16.1, the comma operator), so it is a
  law about the oracle (`SeqLaw`); `Pkg14ElementDirectives01Trace.lean` has the oracle that the
  subcommand `directive-values` runs and proves the law for it. The static half is in
  SvelteStatic/Pkg14ElementDirectives01*.lean.
-/
import SvelteRender.Oracle
import SvelteRender.Attrs
import SvelteRender.Lower
import SvelteStatic.Pkg14ElementDirectives01Scope

namespace SvelteRender.Pkg14ElementDirectives01

open SvelteCore
open SvelteStatic (segmentChars firstSegment)
open SvelteRender.Lower (avalOf lowerAttrs)

/-! ## Sequence expressions -/

section seq
variable {V H : Type} (O : JsOracle V H)

/-- Evaluate the expressions in order and drop their values (ECMA-262 13.16.1 steps 1 and 2). -/
def evalAll (h : JsHost (OM V H) V H) : List Js → OM V H Unit
  | [] => pure ()
  | e :: es => do
    let _ ← O.evaluate h e
    evalAll h es

/-- The value of the sequence expression with these operands: each is evaluated in order, and the
    value is that of the last (ECMA-262 13.16.1, use.sequence). -/
def evalSeq (h : JsHost (OM V H) V H) : List Js → OM V H V
  | [] => pure O.undefined
  | [e] => O.evaluate h e
  | e :: es => do
    let _ ← O.evaluate h e
    evalSeq h es

/-- The law of ECMA-262 for sequence expressions (13.16.1) that relates the two oracles: an
    expression whose shape is a sequence expression (without parentheses: a parenthesized one has
    the shape `paren`) evaluates as its operands in order. -/
def SeqLaw (syn : JsSyntax) : Prop :=
  ∀ (h : JsHost (OM V H) V H) (e : Js) (ops : List Js), syn.shape e = .sequence ops →
    O.evaluate h e = evalSeq O h ops

theorem evalSeq_last (h : JsHost (OM V H) V H) (last : Js) : ∀ init : List Js,
    evalSeq O h (init ++ [last]) = (do evalAll O h init; O.evaluate h last)
  | [] => by simp [evalSeq, evalAll]
  | [e] => by simp [evalSeq, evalAll]
  | e :: e' :: es => by
    have ih := evalSeq_last h last (e' :: es)
    simp only [List.cons_append] at ih ⊢
    rw [evalSeq, ih]
    · simp only [evalAll, bind_assoc]
    · simp

/-- **The value of a sequence expression is the value of its last operand**, evaluated after the
    others, whose effects on the heap it sees (use.sequence, attach.element.sequence,
    class.sequence, style.sequence: "its value is the value of the sequence expression"). -/
theorem seq_value {syn : JsSyntax} (hl : SeqLaw O syn) (E : Env V H) (sc : Scope V) {e last : Js}
    {init : List Js} (hs : syn.shape e = .sequence (init ++ [last])) {h' : H}
    (hi : (evalAll O (host sc) init).run E.heap = .ok ((), h')) :
    (ctxOf O E).eval sc e = (ctxOf O { E with heap := h' }).eval sc last := by
  show runO E (O.evaluate (host sc) e) = runO _ (O.evaluate (host sc) last)
  rw [hl _ _ _ hs, evalSeq_last]
  unfold runO
  simp only [StateT.run_bind, hi]
  rfl

/-- The converse case: an operand before the last that throws makes the expression throw the same
    value, and the last operand is not evaluated (ECMA-262 13.16.1 step 2). -/
theorem seq_throws {syn : JsSyntax} (hl : SeqLaw O syn) (E : Env V H) (sc : Scope V) {e last : Js}
    {init : List Js} (hs : syn.shape e = .sequence (init ++ [last])) {err : Err V}
    (hi : (evalAll O (host sc) init).run E.heap = .error err) :
    (ctxOf O E).eval sc e = .error err := by
  show runO E (O.evaluate (host sc) e) = _
  rw [hl _ _ _ hs, evalSeq_last]
  unfold runO
  simp only [StateT.run_bind, hi]
  rfl

/-! ## The action reference (sec-use-directive-static-semantics) -/

/-- The parts of a name (sec-use-directive-static-semantics): the first part, and each following
    part with whether it follows `?.`. -/
def splitName : List Char → List Char × List (Bool × List Char)
  | [] => ([], [])
  | '.' :: cs => let r := splitName cs; ([], (false, r.1) :: r.2)
  | '?' :: '.' :: cs => let r := splitName cs; ([], (true, r.1) :: r.2)
  | c :: cs => let r := splitName cs; (c :: r.1, r.2)

/-- The first part is the name of the static reference (`SvelteStatic.firstSegment`,
    use.name.scope), so that the static and the runtime half speak about the same identifier. -/
theorem splitName_first : ∀ cs : List Char, (splitName cs).1 = segmentChars cs
  | [] => rfl
  | c :: cs => by
    have ih := splitName_first cs
    unfold splitName segmentChars
    split
    · rename_i h; cases h
    · rename_i t h; cases h; rfl
    · rename_i t h; cases h; rfl
    · rename_i c' cs' h1 h2 h
      cases h
      split
      · rename_i h; cases h
      · rename_i t h; cases h; exact (h1 rfl).elim
      · rename_i t h; cases h; exact (h2 _ rfl rfl).elim
      · rename_i h; cases h; simp only [ih]

/-- The parts after the first, up to the first empty part (sec-use-directive-static-semantics). -/
def followParts (name : String) : List (Bool × String) :=
  ((splitName name.toList).2.takeWhile (fun p => !p.2.isEmpty)).map
    (fun p => (p.1, String.ofList p.2))

/-- The property accesses of an action reference on the value `v`, with the object of the last one
    (the this value of the call): a part that follows `?.` ends the evaluation with undefined when
    the object is undefined or null (use.name.member, use.name.optional). -/
def follow (h : JsHost (OM V H) V H) : V → V → List (Bool × String) → OM V H (V × V)
  | t, v, [] => pure (t, v)
  | _, v, (opt, k) :: ps =>
    if opt && isNullish O v then pure (O.undefined, O.undefined)
    else do
      let w ← O.get h v k
      follow h v w ps

/-- Evaluate the action reference of a `use:` directive with this name: the first part as an
    identifier reference (use.name.scope), then the property accesses. The result is the this
    value and the function. -/
def actionRef (h : JsHost (OM V H) V H) (name : String) : OM V H (V × V) := do
  let v ← match h.resolve (firstSegment name) with
    | some l => h.read l
    | none => h.readGlobal (firstSegment name)
  follow O h O.undefined v (followParts name)

/-- `actionRef?.(...args)` (sec-applyaction step 1.a.ii). -/
def callAction (h : JsHost (OM V H) V H) (name : String) (args : List V) : OM V H V := do
  let (t, f) ← actionRef O h name
  if isNullish O f then pure O.undefined else O.call h f t args

/-- The call of ApplyAction (sec-applyaction step 1.a): the parameter expression, if there is one,
    is evaluated, then the action reference is evaluated and called. -/
def applyAction (h : JsHost (OM V H) V H) (name : String) (param : Option Js) (el : V) : OM V H V :=
  match param with
  | none => callAction O h name [el]
  | some e => do
    let v ← O.evaluate h e
    callAction O h name [el, v]

/-- ApplyAttachment on mount (sec-applyattachment steps 3.a and 3.e): the attachment expression is
    evaluated, and a truthy value is called with the element. -/
def applyAttachment (h : JsHost (OM V H) V H) (e : Js) (el : V) : OM V H V := do
  let f ← O.evaluate h e
  if O.toBoolean f then O.call h f O.undefined [el] else pure O.undefined

/-! ## The four requirements on sequence expressions -/

/-- **use.sequence**: the action is called with the value of the last operand of the parameter
    expression, after the others have been evaluated: `use:a={x, y}` evaluates `x` and then does
    what `use:a={y}` does. -/
theorem use_sequence {syn : JsSyntax} (hl : SeqLaw O syn) (h : JsHost (OM V H) V H) (name : String)
    (el : V) {e last : Js} {init : List Js} (hs : syn.shape e = .sequence (init ++ [last])) :
    applyAction O h name (some e) el = (do
      evalAll O h init
      let v ← O.evaluate h last
      callAction O h name [el, v]) := by
  simp only [applyAction, hl _ _ _ hs, evalSeq_last, bind_assoc]

/-- **attach.element.sequence**: the attachment is the value of the last operand, evaluated after
    the others: `{@attach x, y}` evaluates `x` and then does what `{@attach y}` does. -/
theorem attach_sequence {syn : JsSyntax} (hl : SeqLaw O syn) (h : JsHost (OM V H) V H) (el : V)
    {e last : Js} {init : List Js} (hs : syn.shape e = .sequence (init ++ [last])) :
    applyAttachment O h e el = (do
      evalAll O h init
      let f ← O.evaluate h last
      if O.toBoolean f then O.call h f O.undefined [el] else pure O.undefined) := by
  simp only [applyAttachment, hl _ _ _ hs, evalSeq_last, bind_assoc]

theorem avalOf_single {v : AttrValue} {e : Js} (hv : v.singleExpression? = some e) :
    avalOf v = .expr e := by
  unfold AttrValue.singleExpression? at hv
  split at hv
  · cases hv; rfl
  · cases hv; rfl
  · cases hv

/-- **class.sequence**: for a `class:` directive anywhere in a start tag, with a sequence
    expression as its value: the directive is on when the value of the last operand, evaluated
    after the others, is truthy. `lowerAttrs` is the lowering that `render` runs and `attrStep` the
    step of `attrsOf` for one item (sec-classtokenset step 2). -/
theorem class_sequence {syn : JsSyntax} (hl : SeqLaw O syn) (E : Env V H) (sc : Scope V)
    {d : Directive} (hk : d.kind = .class_) {v : AttrValue} (hv : d.value = some v) {e last : Js}
    (hx : v.singleExpression? = some e) {init : List Js}
    (hs : syn.shape e = .sequence (init ++ [last])) (rest : List AttrItem) :
    lowerAttrs (.directive d :: rest) = (lowerAttrs rest).map (.classDir d.name e :: ·) ∧
    ∀ (spread : Bool) (acc : AttrAcc V),
      attrStep (ctxOf O E) spread sc acc (.classDir d.name e) = (do
        let w ← runO E (do evalAll O (host sc) init; O.evaluate (host sc) last)
        pure { acc with classDirs := acc.classDirs ++ [(d.name, O.toBoolean w)] }) := by
  constructor
  · rw [lowerAttrs]
    simp only [hk, hv, Option.bind, hx, Option.getD]
    cases lowerAttrs rest <;> rfl
  · intro spread acc
    simp only [attrStep, ctxOf, hl _ _ _ hs, evalSeq_last]

/-- **style.sequence**: as `class_sequence`, for a `style:` directive: the property has the value of
    the last operand, evaluated after the others (sec-styledeclarations step 3). -/
theorem style_sequence {syn : JsSyntax} (hl : SeqLaw O syn) (E : Env V H) (sc : Scope V)
    {d : Directive} (hk : d.kind = .style) {v : AttrValue} (hv : d.value = some v) {e last : Js}
    (hx : v.singleExpression? = some e) {init : List Js}
    (hs : syn.shape e = .sequence (init ++ [last])) (rest : List AttrItem) :
    lowerAttrs (.directive d :: rest) = (lowerAttrs rest).map
      (.styleDir d.name (.expr e) (d.modifiers.contains "important") :: ·) ∧
    ∀ (spread : Bool) (acc : AttrAcc V) (imp : Bool),
      attrStep (ctxOf O E) spread sc acc (.styleDir d.name (.expr e) imp) = (do
        let w ← runO E (do evalAll O (host sc) init; O.evaluate (host sc) last)
        if isNullish O w then
          pure { acc with styleDirs := acc.styleDirs ++ [(d.name, none, imp)] }
        else do
          let s ← (ctxOf O E).text w
          pure { acc with
            styleDirs := acc.styleDirs ++ [(d.name, if s = "" then none else some s, imp)] }) := by
  constructor
  · rw [lowerAttrs]
    simp only [hk, hv, avalOf_single hx]
    cases lowerAttrs rest <;> rfl
  · intro spread acc imp
    simp only [attrStep, attrValue]
    simp only [ctxOf, hl _ _ _ hs, evalSeq_last]

/-! ## use.name.scope at run time -/

/-- A read through the host is a read of the innermost binding with the name
    (sec-resolvebinding). -/
theorem findIdx_read (n : String) : ∀ (sc : Scope V) (p : String × Bind V),
    sc.find? (fun b => b.1 == n) = some p →
      ∃ i, sc.findIdx? (fun b => b.1 == n) = some i ∧ sc[i]? = some p
  | [], _, h => by cases h
  | b :: sc, p, h => by
    by_cases hb : (b.1 == n) = true
    · simp only [List.find?_cons, hb] at h
      cases h
      exact ⟨0, by simp [List.findIdx?_cons, hb], rfl⟩
    · simp only [List.find?_cons, hb] at h
      obtain ⟨i, hi, hp⟩ := findIdx_read n sc p h
      refine ⟨i + 1, ?_, by simpa using hp⟩
      rw [List.findIdx?_cons]
      simp [hb, hi]

/-- **use.name.scope at run time**: the action reference starts from the value of the innermost
    binding of the first part in the scope of the element. -/
theorem action_reads (sc : Scope V) (name x : String) (v : V)
    (hf : sc.find? (fun b => b.1 == firstSegment name) = some (x, .val v)) :
    actionRef O (host (H := H) sc) name =
      follow O (host sc) O.undefined v (followParts name) := by
  obtain ⟨i, hi, hp⟩ := findIdx_read _ sc _ hf
  unfold actionRef
  simp only [host, hi, hp, pure_bind]

theorem find_valBinds {bs : List (String × V)} {n x : String} {v : V}
    (h : bs.find? (fun b => b.1 == n) = some (x, v)) (sc : Scope V) :
    (valBinds bs ++ sc).find? (fun b => b.1 == n) = some (x, .val v) := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    by_cases hb : (b.1 == n) = true
    · simp only [List.find?_cons, hb] at h
      cases h
      show List.find? _ ((_, Bind.val _) :: (valBinds bs ++ sc)) = _
      simp only [List.find?_cons, hb]
    · simp only [List.find?_cons, hb] at h
      show List.find? _ ((_, Bind.val _) :: (valBinds bs ++ sc)) = _
      simp only [List.find?_cons, hb]
      exact ih h

/-- **use.name.scope, the binding used**: if the values `bs` were bound in a scope around the
    element and no scope nearer to it (`inner`) declares the first part, the action is that of `bs`,
    whatever the scopes outside (`outer`) bind the name to. -/
theorem action_innermost (inner outer : Scope V) (bs : List (String × V)) (name x : String) (v : V)
    (hi : inner.find? (fun b => b.1 == firstSegment name) = none)
    (hb : bs.find? (fun b => b.1 == firstSegment name) = some (x, v)) :
    actionRef O (host (H := H) (inner ++ (valBinds bs ++ outer))) name =
      follow O (host (inner ++ (valBinds bs ++ outer))) O.undefined v (followParts name) := by
  refine action_reads O _ name x v ?_
  rw [List.find?_append, hi]
  exact find_valBinds hb outer

/-- **use.name.scope, an each block context**: in the scope of an each item, a name that the
    context pattern binds is the action, also when a scope around the block binds it. -/
theorem each_action (C : RCtx V) (outer sc : Scope V) (p : Js) (idx : Option String) (item : V)
    (i : Nat) (hs : itemScope C outer (some p) idx item i = .ok sc) (bs : List (String × V))
    (hp : C.bind outer p item = .ok bs) (name x : String) (v : V)
    (hb : bs.find? (fun b => b.1 == firstSegment name) = some (x, v)) :
    actionRef O (host (H := H) sc) name = follow O (host sc) O.undefined v (followParts name) := by
  simp only [itemScope, hp] at hs
  cases hs
  refine action_reads O _ name x v ?_
  rw [List.append_assoc]
  exact find_valBinds hb _

/-- **use.name.scope, a snippet parameter**: in the scope of a snippet body, a name that the
    parameters bind is the action, also when the scope of the snippet block binds it. -/
theorem snippet_action (C : RCtx V) (clo sc : Scope V) (d : SnipDef) (ps : Js)
    (hd : d.params = some ps) (vs : List V) (hs : snippetScope C clo d vs = .ok sc)
    (bs : List (String × V))
    (hp : C.bindParams (d.group.map (fun (n, s) => (n, Bind.snip s clo)) ++ clo) ps vs = .ok bs)
    (name x : String) (v : V)
    (hb : bs.find? (fun b => b.1 == firstSegment name) = some (x, v)) :
    actionRef O (host (H := H) sc) name = follow O (host sc) O.undefined v (followParts name) := by
  simp only [snippetScope, hd, hp] at hs
  cases hs
  exact action_reads O _ name x v (find_valBinds hb _)

/-- The const tags of a fragment only add bindings in front of a scope (sec-const-tag). -/
theorem constBinds_ext (C : RCtx V) : ∀ (ns : List RNode) (sc sc' : Scope V),
    constBinds C sc ns = .ok sc' → ∃ more, sc' = more ++ sc
  | [], sc, sc', h => by cases h; exact ⟨[], rfl⟩
  | n :: ns, sc, sc', h => by
    cases n with
    | constTag pat init =>
      rw [constBinds] at h
      cases he : C.eval sc init with
      | error _ => rw [he] at h; cases h
      | ok v =>
        cases hb : C.bind sc pat v with
        | error _ => simp only [he, hb, bind, Except.bind] at h; cases h
        | ok bs =>
          simp only [he, hb, bind, Except.bind] at h
          obtain ⟨more, rfl⟩ := constBinds_ext C ns _ _ h
          exact ⟨more ++ valBinds bs, by rw [List.append_assoc]⟩
    | _ => exact constBinds_ext C ns _ _ (by simpa only [constBinds] using h)

theorem constBinds_append (C : RCtx V) : ∀ (a b : List RNode) (sc : Scope V),
    constBinds C sc (a ++ b) = (do let sc1 ← constBinds C sc a; constBinds C sc1 b)
  | [], b, sc => rfl
  | n :: a, b, sc => by
    cases n with
    | constTag pat init =>
      simp only [List.cons_append, constBinds, constBinds_append C a b, bind_assoc]
    | _ => simpa only [List.cons_append, constBinds] using constBinds_append C a b sc

/-- **use.name.scope, a `{@const}` declaration**: in the scope of a fragment with a const tag, a
    name that the tag binds is the action, also when a scope around the fragment (or a const tag
    before it) binds it. `more` are the bindings of the later const tags and of the snippet blocks
    of the same fragment, which do not declare the name again (scope.duplicate). -/
theorem const_action (C : RCtx V) (outer sc : Scope V) (pre post : List RNode) (pat init : Js)
    (hs : fragScope C outer (pre ++ .constTag pat init :: post) = .ok sc) :
    ∃ sc1 w bs more, constBinds C outer pre = .ok sc1 ∧ C.eval sc1 init = .ok w ∧
      C.bind sc1 pat w = .ok bs ∧ sc = more ++ (valBinds bs ++ sc1) ∧
      ∀ name x v, more.find? (fun b => b.1 == firstSegment name) = none →
        bs.find? (fun b => b.1 == firstSegment name) = some (x, v) →
        actionRef O (host (H := H) sc) name =
          follow O (host sc) O.undefined v (followParts name) := by
  unfold fragScope at hs
  rw [constBinds_append] at hs
  cases h1 : constBinds C outer pre with
  | error _ => rw [h1] at hs; cases hs
  | ok sc1 =>
    rw [h1] at hs
    simp only [constBinds, bind, Except.bind] at hs
    cases he : C.eval sc1 init with
    | error _ => simp only [he] at hs; cases hs
    | ok w =>
      cases hb : C.bind sc1 pat w with
      | error _ => simp only [he, hb] at hs; cases hs
      | ok bs =>
        simp only [he, hb] at hs
        cases h2 : constBinds C (valBinds bs ++ sc1) post with
        | error _ => simp only [h2] at hs; cases hs
        | ok sc2 =>
          simp only [h2] at hs
          cases hs
          obtain ⟨more, rfl⟩ := constBinds_ext C post _ _ h2
          refine ⟨sc1, w, bs, snippetBinds (more ++ (valBinds bs ++ sc1))
            (pre ++ .constTag pat init :: post) ++ more, rfl, he, hb,
            by rw [List.append_assoc], ?_⟩
          intro name x v hm hf
          rw [← List.append_assoc]
          exact action_innermost O _ _ bs name x v hm hf

end seq

end SvelteRender.Pkg14ElementDirectives01
