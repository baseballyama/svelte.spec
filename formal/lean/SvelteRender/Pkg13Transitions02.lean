/-
  Annex D.6 (SvelteRender), work package 13-transitions-02: the function reference of a transition
  or animate directive (transition.name.member, sec-transition-directive-static-semantics).

  * `splitName` (package 14-element-directives-01, the same splitting as for `use:`) gives the parts
    of a name. `splitName_iff` says what they are: the only way to write the name as parts joined
    by `.` and `?.` in which every `.` is a separator and every `?` directly before a `.` belongs to
    it.
  * `functionRef` is the expression of the clause: the first part as an identifier reference, then
    one property access for each part up to the first empty one: `.name` or `?.name` when the part
    is an ASCII IdentifierName, a computed access with a string literal otherwise.
  * `evalRef` evaluates that expression as ECMA-262 does (13.3.2, 13.3.4 and 13.3.9, optional
    chains), on the runtime oracle. `evalRef_functionRef` relates it to `actionRef`.
  * `requestConfig` is step 3 of GetTransitionConfiguration (sec-gettransitionconfiguration): the
    function that is called is the value of the function reference.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg14ElementDirectives01

namespace SvelteRender.Pkg13Transitions02

open SvelteCore
open SvelteStatic (segmentChars firstSegment)
open Pkg14ElementDirectives01 (splitName splitName_first followParts follow actionRef)

/-! ## The parts of a name -/

/-- The text of a separator. -/
def sep : Bool → List Char
  | true => ['?', '.']
  | false => ['.']

/-- A first part and the following parts, joined with their separators. -/
def joined (first : List Char) (parts : List (Bool × List Char)) : List Char :=
  first ++ parts.flatMap (fun p => sep p.1 ++ p.2)

/-- "Split at each occurrence of `?.` or `.`": no part contains a `.`, and a part before a separator
    `.` does not end with `?` (the separator would be `?.`). -/
def Split (first : List Char) : List (Bool × List Char) → Prop
  | [] => '.' ∉ first
  | (opt, p) :: ps => '.' ∉ first ∧ (opt = false → first.getLast? ≠ some '?') ∧ Split p ps

theorem splitName_plain (c : Char) (cs : List Char) (h1 : c ≠ '.')
    (h2 : ∀ t, c = '?' → cs ≠ '.' :: t) :
    splitName (c :: cs) = (c :: (splitName cs).1, (splitName cs).2) := by
  rw [splitName]
  · exact h1
  · exact h2

theorem splitName_split : ∀ cs : List Char,
    joined (splitName cs).1 (splitName cs).2 = cs ∧ Split (splitName cs).1 (splitName cs).2
  | [] => ⟨rfl, by simp [splitName, Split]⟩
  | c :: cs => by
    have ih := splitName_split cs
    by_cases h1 : c = '.'
    · subst h1
      have he : splitName ('.' :: cs) = ([], (false, (splitName cs).1) :: (splitName cs).2) := by
        rw [splitName]
      rw [he]
      refine ⟨?_, by simp, by simp, ih.2⟩
      conv => rhs; rw [← ih.1]
      simp [joined, sep]
    · by_cases h2 : ∃ t, c = '?' ∧ cs = '.' :: t
      · obtain ⟨t, rfl, rfl⟩ := h2
        have ih := splitName_split t
        have he : splitName ('?' :: '.' :: t) = ([], (true, (splitName t).1) :: (splitName t).2) := by
          rw [splitName]
        rw [he]
        refine ⟨?_, by simp, by simp, ih.2⟩
        conv => rhs; rw [← ih.1]
        simp [joined, sep]
      · have h2' : ∀ t, c = '?' → cs ≠ '.' :: t := fun t h h' => h2 ⟨t, h, h'⟩
        rw [splitName_plain c cs h1 h2']
        refine ⟨by have := ih.1; simp only [joined] at this ⊢; rw [List.cons_append, this], ?_⟩
        cases hp : (splitName cs).2 with
        | nil =>
          have := ih.2; rw [hp] at this
          simp only [Split, List.mem_cons, not_or] at this ⊢
          exact ⟨fun h => h1 h.symm, this⟩
        | cons p ps =>
          obtain ⟨opt, p⟩ := p
          have hs := ih.2; rw [hp] at hs
          refine ⟨?_, ?_, hs.2.2⟩
          · simp only [List.mem_cons, not_or]; exact ⟨fun h => h1 h.symm, hs.1⟩
          · intro ho
            cases hf : (splitName cs).1 with
            | nil =>
              intro hq
              simp only [List.getLast?_singleton, Option.some.injEq] at hq
              refine h2' ((splitName cs).1 ++ p ++ ps.flatMap (fun p => sep p.1 ++ p.2)) hq ?_
              conv => lhs; rw [← ih.1]
              rw [hp, hf, ho]
              simp [joined, sep]
            | cons x xs =>
              rw [List.getLast?_cons_cons]
              rw [← hf]; exact hs.2.1 ho

theorem split_unique : ∀ (ps qs : List (Bool × List Char)) (f g : List Char),
    Split f ps → Split g qs → joined f ps = joined g qs → f = g ∧ ps = qs := by
  -- a joined text determines the split that `splitName` computes
  have key : ∀ (ps : List (Bool × List Char)) (f : List Char), Split f ps →
      splitName (joined f ps) = (f, ps) := by
    intro ps
    induction ps with
    | nil =>
      intro f hf
      induction f with
      | nil => rfl
      | cons c f ih =>
        simp only [Split, List.mem_cons, not_or] at hf
        have ih := ih hf.2
        simp only [joined, List.flatMap_nil, List.append_nil] at ih ⊢
        rw [splitName_plain c f (fun h => hf.1 h.symm) (fun t _ h => hf.2 (by simp [h])), ih]
    | cons p ps ihp =>
      obtain ⟨opt, p⟩ := p
      intro f hf
      obtain ⟨h1, h2, h3⟩ := hf
      have hrest : splitName (joined [] ((opt, p) :: ps)) = ([], (opt, p) :: ps) := by
        have ih := ihp p h3
        cases opt with
        | true =>
          show splitName ('?' :: '.' :: (p ++ ps.flatMap (fun p => sep p.1 ++ p.2))) = _
          rw [splitName]
          show ([], (true, (splitName (joined p ps)).1) :: (splitName (joined p ps)).2) = _
          rw [ih]
        | false =>
          show splitName ('.' :: (p ++ ps.flatMap (fun p => sep p.1 ++ p.2))) = _
          rw [splitName]
          show ([], (false, (splitName (joined p ps)).1) :: (splitName (joined p ps)).2) = _
          rw [ih]
      induction f with
      | nil => exact hrest
      | cons c f ih =>
        simp only [List.mem_cons, not_or] at h1
        have h2' : opt = false → f.getLast? ≠ some '?' := by
          intro ho hq
          cases f with
          | nil => cases hq
          | cons x xs => exact h2 ho (by rw [List.getLast?_cons_cons]; exact hq)
        have ih := ih h1.2 h2'
        show splitName (c :: joined f ((opt, p) :: ps)) = _
        rw [splitName_plain c _ (fun h => h1.1 h.symm), ih]
        intro t hc ht
        subst hc
        cases f with
        | nil =>
          cases opt with
          | true => cases ht
          | false => exact h2 rfl rfl
        | cons x xs =>
          simp only [joined, List.cons_append, List.cons.injEq] at ht
          exact h1.2 (by simp [ht.1])
  intro ps qs f g hf hg h
  have h1 := key ps f hf
  rw [h, key qs g hg] at h1
  cases h1; exact ⟨rfl, rfl⟩

/-- **The splitting of a name into parts** (transition.name.member, "split at each occurrence of
    `?.` or `.`"): `splitName` gives the parts `f`, `ps` exactly when the name is these parts joined
    with their separators and no occurrence of a separator is left in a part; every name has
    exactly one such splitting. -/
theorem splitName_iff (cs f : List Char) (ps : List (Bool × List Char)) :
    splitName cs = (f, ps) ↔ cs = joined f ps ∧ Split f ps := by
  have h := splitName_split cs
  constructor
  · intro he; rw [he] at h; exact ⟨h.1.symm, h.2⟩
  · rintro ⟨rfl, hs⟩
    obtain ⟨h1, h2⟩ := split_unique _ _ _ _ h.2 hs h.1
    exact Prod.ext h1 h2

/-! ## The function reference -/

/-- The expression of a function reference (sec-transition-directive-static-semantics): an
    identifier reference, a property access `o.name` or `o?.name`, or a computed property access
    `o["key"]` or `o?.["key"]`. -/
inductive Ref where
  | ident (name : String)
  | dot (o : Ref) (opt : Bool) (name : String)
  | index (o : Ref) (opt : Bool) (key : String)
deriving Repr, DecidableEq

/-- An ASCII letter, `_` or `$`. -/
def nameStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '$'

/-- An ASCII letter, an ASCII digit, `_` or `$`. -/
def namePart (c : Char) : Bool := nameStart c || ('0' ≤ c && c ≤ '9')

/-- "An IdentifierName consisting only of ASCII letters, ASCII digits, `_` and `$`, and not starting
    with a digit" (transition.name.member). -/
def plainName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => nameStart c && cs.all namePart

/-- The property access for one part on the object `o` (transition.name.member). -/
def access (o : Ref) (p : Bool × String) : Ref :=
  if plainName p.2 then .dot o p.1 p.2 else .index o p.1 p.2

/-- **The function reference of a directive with the name `name`** (transition.name.member): the
    first part as an identifier reference and, for each following part in order until a part is
    empty, a property access. -/
def functionRef (name : String) : Ref :=
  (followParts name).foldl access (.ident (firstSegment name))

/-- The text of a string literal with the key (ECMA-262 12.9.4). -/
def quoteKey (s : String) : String :=
  "\"" ++ String.join (s.toList.map (fun c =>
    if c == '"' || c == '\\' then "\\" ++ String.singleton c else String.singleton c)) ++ "\""

/-- The expression as ECMAScript text. -/
def Ref.text : Ref → String
  | .ident n => n
  | .dot o opt n => o.text ++ (if opt then "?." else ".") ++ n
  | .index o opt k => o.text ++ (if opt then "?." else "") ++ "[" ++ quoteKey k ++ "]"

/-- **transition.name.member, the parts used**: the parts are accessed in order until a part is
    empty. If the name is `first` and the nonempty parts `ps`, alone or followed by an empty part
    and anything after it, its function reference is the identifier `first` with one access for
    each part of `ps`. -/
theorem functionRef_parts (first : List Char) (ps rest : List (Bool × List Char))
    (hs : Split first (ps ++ rest)) (hn : ∀ p ∈ ps, p.2 ≠ [])
    (hr : rest = [] ∨ ∃ opt more, rest = (opt, []) :: more) :
    functionRef (String.ofList (joined first (ps ++ rest))) =
      (ps.map (fun p => (p.1, String.ofList p.2))).foldl access (.ident (String.ofList first)) := by
  have h : splitName (joined first (ps ++ rest)) = (first, ps ++ rest) :=
    (splitName_iff _ _ _).mpr ⟨rfl, hs⟩
  have h1 : firstSegment (String.ofList (joined first (ps ++ rest))) = String.ofList first := by
    unfold firstSegment
    rw [String.toList_ofList, ← splitName_first, h]
  have h2 : followParts (String.ofList (joined first (ps ++ rest))) =
      ps.map (fun p => (p.1, String.ofList p.2)) := by
    unfold followParts
    rw [String.toList_ofList, h]
    congr 1
    dsimp only
    clear h h1 hs
    induction ps with
    | nil =>
      rcases hr with rfl | ⟨opt, more, rfl⟩
      · rfl
      · simp
    | cons p ps ih =>
      have hp : p.2.isEmpty = false := by
        have := hn p (List.mem_cons_self ..)
        cases hp : p.2 with
        | nil => exact absurd hp this
        | cons _ _ => rfl
      rw [List.cons_append, List.takeWhile_cons, hp]
      simp only [Bool.not_false, ↓reduceIte]
      rw [ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))]
  unfold functionRef
  rw [h1, h2]

/-- **transition.name.member, the kind of an access**: a part is accessed with `.name` (`?.name`
    when it follows `?.`) exactly when it consists of ASCII letters, digits, `_` and `$`, is not
    empty and does not start with a digit; any other part is a computed access with the part as a
    string. -/
theorem access_dot_iff (o : Ref) (opt : Bool) (part : String) :
    (access o (opt, part) = .dot o opt part ↔
      ∃ c cs, part.toList = c :: cs ∧
        ((('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')) ∨ c = '_' ∨ c = '$') ∧
        ∀ d ∈ cs, (('a' ≤ d ∧ d ≤ 'z') ∨ ('A' ≤ d ∧ d ≤ 'Z')) ∨ d = '_' ∨ d = '$' ∨
          ('0' ≤ d ∧ d ≤ '9')) ∧
    (access o (opt, part) = .dot o opt part ∨ access o (opt, part) = .index o opt part) := by
  have hstart : ∀ c, nameStart c = true ↔
      ((('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')) ∨ c = '_' ∨ c = '$') := by
    intro c; simp [nameStart, or_assoc]
  have hpart : ∀ d, namePart d = true ↔
      ((('a' ≤ d ∧ d ≤ 'z') ∨ ('A' ≤ d ∧ d ≤ 'Z')) ∨ d = '_' ∨ d = '$' ∨ ('0' ≤ d ∧ d ≤ '9')) := by
    intro d; simp [namePart, nameStart, or_assoc]
  have hp : plainName part = true ↔ ∃ c cs, part.toList = c :: cs ∧
        ((('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')) ∨ c = '_' ∨ c = '$') ∧
        ∀ d ∈ cs, (('a' ≤ d ∧ d ≤ 'z') ∨ ('A' ≤ d ∧ d ≤ 'Z')) ∨ d = '_' ∨ d = '$' ∨
          ('0' ≤ d ∧ d ≤ '9') := by
    unfold plainName
    cases part.toList with
    | nil => simp
    | cons c cs =>
      simp only [Bool.and_eq_true, List.all_eq_true, hstart, hpart, List.cons.injEq]
      constructor
      · exact fun h => ⟨c, cs, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h
  unfold access
  dsimp only
  cases hc : plainName part with
  | true => exact ⟨⟨fun _ => hp.mp hc, fun _ => rfl⟩, .inl rfl⟩
  | false =>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, .inr rfl⟩
    · cases h
    · rw [hp.mpr h] at hc; cases hc

/-! ## Evaluation (ECMA-262 13.3) -/

section
variable {V H : Type} (O : JsOracle V H)

/-- Evaluate a function reference: the base object of the last access and the value, or `none`
    when an optional access `?.` found undefined or null, which ends the whole chain with the value
    undefined (ECMA-262 13.3.9.1). -/
def evalChain (h : JsHost (OM V H) V H) : Ref → OM V H (Option (V × V))
  | .ident n => do
    let v ← match h.resolve n with
      | some l => h.read l
      | none => h.readGlobal n
    pure (some (O.undefined, v))
  | .dot o opt k | .index o opt k => do
    match ← evalChain h o with
    | none => pure none
    | some (_, v) =>
      if opt && isNullish O v then pure none
      else do
        let w ← O.get h v k
        pure (some (v, w))

/-- The base object and the value of a function reference. -/
def evalRef (h : JsHost (OM V H) V H) (r : Ref) : OM V H (V × V) := do
  match ← evalChain O h r with
  | none => pure (O.undefined, O.undefined)
  | some r => pure r

theorem evalChain_access (h : JsHost (OM V H) V H) (o : Ref) (opt : Bool) (k : String) :
    evalChain O h (access o (opt, k)) = (do
      match ← evalChain O h o with
      | none => pure none
      | some (_, v) =>
        if opt && isNullish O v then pure none
        else do
          let w ← O.get h v k
          pure (some (v, w))) := by
  unfold access
  split <;> rw [evalChain]

theorem evalChain_foldl (h : JsHost (OM V H) V H) : ∀ (ps : List (Bool × String)) (o : Ref),
    (do match ← evalChain O h (ps.foldl access o) with
        | none => pure (O.undefined, O.undefined)
        | some r => pure r) =
    (do match ← evalChain O h o with
        | none => pure (O.undefined, O.undefined)
        | some (t, v) => follow O h t v ps)
  | [], o => by
    simp only [List.foldl_nil, follow]
    congr 1
    funext r
    rcases r with _ | ⟨_, _⟩ <;> rfl
  | (opt, k) :: ps, o => by
    rw [List.foldl_cons, evalChain_foldl h ps, evalChain_access]
    simp only [bind_assoc]
    congr 1
    funext r
    cases r with
    | none => simp
    | some r =>
      obtain ⟨t, v⟩ := r
      simp only [follow]
      split
      · simp
      · simp

/-- **Evaluating the function reference of the clause** is reading the first part in the scope of
    the element and then the parts as properties, in order; `?.` on undefined or null gives
    undefined for the whole reference (transition.name.member; `actionRef` is the evaluation of
    package 14-element-directives-01). -/
theorem evalRef_functionRef (h : JsHost (OM V H) V H) (name : String) :
    evalRef O h (functionRef name) = actionRef O h name := by
  unfold evalRef functionRef actionRef
  rw [evalChain_foldl, evalChain]
  cases h.resolve (firstSegment name) <;> simp only [bind_assoc, pure_bind]

/-- Step 3 of GetTransitionConfiguration (sec-gettransitionconfiguration): evaluate the function
    reference, then the parameters expression (an empty object for none, undefined and null), and
    call the function with the element, the parameters and the options. `obj` makes an object
    (OrdinaryObjectCreate and CreateDataProperty). -/
def requestConfig (obj : List (String × V) → V) (h : JsHost (OM V H) V H) (name : String)
    (param : Option Js) (el : V) (direction : String) : OM V H V := do
  let (_, f) ← evalRef O h (functionRef name)
  let p ← match param with
    | some e => O.evaluate h e
    | none => pure O.undefined
  let p := if isNullish O p then obj [] else p
  O.call h f O.undefined [el, p, obj [("direction", O.ofString direction)]]

/-- **transition.name.member, the function that is called**: if the first part is bound to `v` in
    the scope of the element and reading the parts from `v` gives `f`, a requested configuration is
    the result of calling `f`. -/
theorem request_calls (obj : List (String × V) → V) (sc : Scope V) (name x : String)
    (param : Option Js) (el v t f : V) (direction : String) (s s' : H)
    (hf : sc.find? (fun b => b.1 == firstSegment name) = some (x, .val v))
    (hv : (follow O (host (H := H) sc) O.undefined v (followParts name)).run s = .ok ((t, f), s')) :
    (requestConfig O obj (host sc) name param el direction).run s = (do
      let p ← match param with
        | some e => O.evaluate (host sc) e
        | none => pure O.undefined
      let p := if isNullish O p then obj [] else p
      O.call (host sc) f O.undefined [el, p, obj [("direction", O.ofString direction)]]).run s' := by
  unfold requestConfig
  rw [evalRef_functionRef, Pkg14ElementDirectives01.action_reads O sc name x v hf]
  simp only [StateT.run_bind, hv]
  rfl

end

end SvelteRender.Pkg13Transitions02
