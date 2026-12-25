/-
  Annex D.5 (SvelteStatic) and Annex D.1 (the state extension of SvelteReactivity), package
  04-state-01: what the expressions of the clauses about rune names evaluate to.

  `evR` evaluates expressions of the syntax tree `Es` in one of three languages: plain ECMAScript,
  Svelte code in runes mode, and Svelte code of a component in legacy mode. Calls that GetRuneName
  (`getRuneNameEs`) recognizes are rune calls in runes mode; in legacy mode an unresolved
  `$`-prefixed name is the value of a store subscription; everything else is ECMA-262. The
  evaluation runs in the monad of the state extension, so `$state.snapshot` is `StateExt.snapshot`
  and a result is a value or an exception with the memory, the warnings and the reads of sources.

  * state.rune.optional-call: `optionalCall_eq`, `optionalCall_inside`, `optionalCall_snapshot`, `optionalCall_eager`;
  * state.rune.shadowed: `shadowed_ident`, `shadowed_eval`;
  * state.rune.legacy-store-subscription: `legacy_state_call`, `legacy_stateRaw_call`,
    `legacy_no_runes`.

  Simplifications: a member access has no mark for `a?.b` in the tree, so it is evaluated as `a.b`;
  arguments are not spread; the other expression forms are the oracle `World.other`, and the runes
  other than `$state.snapshot` and `$state.eager` are the oracle `World.rune`.
-/
import SvelteStatic.Pkg04State01Tree
import SvelteReactivity.StateExtSnapshot
import SvelteReactivity.StateExtProofs

namespace SvelteStatic.Pkg04State01

open SvelteCore SvelteStatic.Es SvelteReactivity.StateExt

/-- The language of an expression: ECMAScript code that Svelte does not compile, a component in
    runes mode or a Svelte module, and a component in legacy mode (sec-runes-outside-svelte,
    sec-runes-legacy-mode). -/
inductive Lang where
  | js | runes | legacy
  deriving DecidableEq, Repr

/-- What the evaluation of an expression reads:
* `E`: the environment of the state extension (the oracles about objects, development mode and the
  user functions);
* `look`: the values of the identifiers that resolve to a binding (sec-identifier-resolution);
* `global`: the value of an identifier that does not resolve (ECMA-262: a property of the global
  object, or a ReferenceError);
* `store`: the source that holds the value of the store subscription of a `$`-prefixed name
  (sec-store-subscriptions);
* `eagerVersion`: the eager version source, when a reaction is running (step 1 of
  sec-evaluateeager);
* `nullish`, `call`, `key`, `toKey`, `lit`: ECMA-262: whether a value is `undefined` or `null`, its
  [[Call]] (`none`: not callable), the property key of an IdentifierName, ToPropertyKey and the
  value of a literal;
* `rune`, `other`: the runes and the expression forms that `evR` does not evaluate. -/
structure World (P : Type) where
  E : SvelteReactivity.StateExt.Env P
  look : String → Option (XJ P)
  global : String → M P (XJ P)
  store : String → Option Nat
  eagerVersion : Option Nat
  nullish : XJ P → Bool
  call : XJ P → Option (XJ P → List (XJ P) → M P (XJ P))
  key : String → PKey
  toKey : XJ P → PKey
  lit : JsLiteral → XJ P
  rune : Rune → List (M P (XJ P)) → M P (XJ P)
  other : Es → M P (XJ P)

namespace World
variable {P : Type} [DecidableEq P] (W : World P)

/-- Whether a name resolves to a binding (state.rune.shadowed, GetRuneName step 6). -/
def resolves (n : String) : Bool := (W.look n).isSome

/-- The value of the store subscription `n` (sec-store-subscriptions: the value last received from
    the store, held in a source; `undefined` without a store) (state.rune.legacy-store-subscription). -/
def storeValue (n : String) : M P (XJ P) :=
  match W.store n with
  | none => M.pure .undef
  | some s => M.bind (M.getS s) (fun v => match v with
    | .js v => M.pure v
    | _ => M.pure .undef)

/-- An identifier reference (state.rune.shadowed, state.rune.legacy-store-subscription): the value
    of the binding it resolves to; in legacy mode, for an unresolved name that starts with `$`, the
    value of the store subscription; otherwise the global. -/
def ident (L : Lang) (n : String) : M P (XJ P) :=
  match W.look n with
  | some v => M.pure v
  | none => if L = .legacy ∧ n.startsWith "$" = true then W.storeValue n else W.global n

/-- EvaluateEager(fn) with no pending work (sec-evaluateeager, as `Values.evalEager`): in a reaction
    a Get of the eager version source, then `fn()`. -/
def eager (fn : M P (XJ P)) : M P (XJ P) :=
  match W.eagerVersion with
  | none => fn
  | some s => M.bind (M.getS s) (fun _ => fn)

/-- [[Get]] of a property of a value; reading a property of `undefined` or `null` throws a
    `TypeError` (ECMA-262 GetValue, state.rune.legacy-store-subscription). -/
def getProp (o : XJ P) (k : PKey) : M P (XJ P) :=
  if W.nullish o then M.throw .typeError else vGet W.E o k

/-- The rune call of `r` with the arguments `args` (state.rune.optional-call): Snapshot(value)
    (sec-snapshot), EvaluateEager (sec-evaluateeager) with a function that evaluates the argument,
    or another rune. -/
def runeCall (r : Rune) (args : List (M P (XJ P))) : M P (XJ P) :=
  match r, args with
  | .stateSnapshot, [a] => M.bind a (snapshot W.E 32 W.E.dev)
  | .stateEager, [a] => W.eager a
  | r, args => W.rune r args

end World

variable {P : Type}

/-- Evaluates arguments from left to right (ECMA-262 ArgumentListEvaluation)
    (state.rune.legacy-store-subscription). -/
def evalAll : List (M P (XJ P)) → M P (List (XJ P))
  | [] => M.pure []
  | m :: ms => M.bind m (fun v => M.bind (evalAll ms) (fun vs => M.pure (v :: vs)))

/-- A value with an undefined `this` (ECMA-262 EvaluateCall: the callee is not a property
    reference) (state.rune.legacy-store-subscription). -/
def plainValue (m : M P (XJ P)) : M P (Option (XJ P × XJ P)) :=
  M.bind m (fun v => M.pure (some (v, .undef)))

/-- The value of an expression that is not the inside of an optional chain: `undefined` when the
    chain was short-circuited (ECMA-262 OptionalExpression, state.rune.optional-call). -/
def valueOf (m : M P (Option (XJ P × XJ P))) : M P (XJ P) :=
  M.bind m (fun r => match r with
    | some (v, _) => M.pure v
    | none => M.pure .undef)

/-- An ordinary call (ECMA-262 CallExpression and OptionalCall, state.rune.optional-call): when the
    chain was short-circuited before it, so is the call; an optional call of `undefined` or `null`
    short-circuits the chain without evaluating the arguments; otherwise the arguments are
    evaluated, and calling a value that is not callable throws a `TypeError`. -/
def ordinaryCall (W : World P) (callee : M P (Option (XJ P × XJ P))) (args : List (M P (XJ P)))
    (opt : Bool) : M P (Option (XJ P × XJ P)) :=
  M.bind callee (fun r => match r with
    | none => M.pure none
    | some (f, this) =>
      if opt && W.nullish f then M.pure none else
      M.bind (evalAll args) (fun vs => match W.call f with
        | none => M.throw .typeError
        | some c => plainValue (c this vs)))

variable [DecidableEq P]

mutual

/-- The evaluation of an expression in the language `L`: its value with the `this` value that a call
    of it gets, or `none` when the optional chain that it belongs to is short-circuited
    (state.rune.optional-call, state.rune.shadowed, state.rune.legacy-store-subscription). A call
    is a rune call exactly in runes mode when GetRuneName gives a rune (`getRuneNameEs`), whether or
    not it is optional. -/
def evR (W : World P) (L : Lang) : Es → M P (Option (XJ P × XJ P))
  | .ident n _ => plainValue (W.ident L n)
  | .lit l _ => plainValue (M.pure (W.lit l))
  | .member o prop k sp =>
    M.bind (evR W L o) (fun r => match r with
      | none => M.pure none
      | some (ov, _) =>
        let get (key : PKey) : M P (Option (XJ P × XJ P)) :=
          M.bind (W.getProp ov key) (fun v => M.pure (some (v, ov)))
        match k, evL W L prop with
        | .name p, _ => get (W.key p)
        | .literal s, _ => get (W.key s)
        | .computed, [m] => M.bind m (fun kv => get (W.toKey kv))
        | _, _ => plainValue (W.other (.member o prop k sp)))
  | .call f args opt sp =>
    match (if L = .runes then getRuneNameEs W.resolves (.call f args opt sp) else none) with
    | some (r, _, _) => plainValue (W.runeCall r (evL W L args))
    | none => ordinaryCall W (evR W L f) (evL W L args) opt
  | .node t kids sp =>
    match t, evL W L kids with
    | "ChainExpression", [m] => plainValue m
    | _, _ => plainValue (W.other (.node t kids sp))
  | e => plainValue (W.other e)

/-- The evaluations of a list of expressions, not yet performed (state.rune.optional-call: whether
    they are is decided by the call). -/
def evL (W : World P) (L : Lang) : List Es → List (M P (XJ P))
  | [] => []
  | e :: es => valueOf (evR W L e) :: evL W L es

end

/-- The value of an expression in the language `L` (state.rune.shadowed). -/
def eval (W : World P) (L : Lang) (e : Es) : M P (XJ P) := valueOf (evR W L e)

/-! ## Laws of the monad -/

theorem prg_assoc {S α β γ : Type} (f : α → Prg S β) (g : β → Prg S γ) : ∀ p : Prg S α,
    (p.bind f).bind g = p.bind (fun a => (f a).bind g)
  | .ret _ => rfl
  | .get s k => by simp only [Prg.bind]; congr; funext v; exact prg_assoc f g (k v)
  | .peek s k => by simp only [Prg.bind]; congr; funext v; exact prg_assoc f g (k v)
  | .set s v k => by exact congrArg (Prg.set s v) (prg_assoc f g k)

theorem prg_ret {S α : Type} : ∀ p : Prg S α, p.bind .ret = p
  | .ret _ => rfl
  | .get s k => by simp only [Prg.bind]; congr; funext v; exact prg_ret (k v)
  | .peek s k => by simp only [Prg.bind]; congr; funext v; exact prg_ret (k v)
  | .set s v k => by exact congrArg (Prg.set s v) (prg_ret k)

omit [DecidableEq P] in
theorem m_assoc {α β γ : Type} (m : M P α) (f : α → M P β) (g : β → M P γ) :
    M.bind (M.bind m f) g = M.bind m (fun a => M.bind (f a) g) := by
  funext h
  simp only [M.bind, prg_assoc]
  congr; funext r
  cases r <;> rfl

omit [DecidableEq P] in
theorem m_pure_bind {α β : Type} (a : α) (f : α → M P β) : M.bind (M.pure a) f = f a := rfl

omit [DecidableEq P] in
theorem m_bind_pure {α : Type} (m : M P α) : M.bind m M.pure = m := by
  funext h
  simp only [M.bind]
  refine Eq.trans ?_ (prg_ret (m h))
  congr; funext r; cases r <;> rfl

omit [DecidableEq P] in
/-- An expression that is not short-circuited has its own value. -/
theorem valueOf_plainValue (m : M P (XJ P)) : valueOf (plainValue m) = m := by
  unfold valueOf plainValue
  rw [m_assoc]
  simp only [m_pure_bind]
  exact m_bind_pure m

/-! ## Optional calls -/

/-- A rune call evaluates to the meaning of its rune, whether or not it is optional
    (state.rune.optional-call). -/
theorem evR_rune {W : World P} {f : Es} {args : List Es} {opt : Bool} {sp : Span} {r : Rune}
    {n : String} {s : Span} (h : getRuneNameEs W.resolves (.call f args opt sp) = some (r, n, s)) :
    evR W .runes (.call f args opt sp) = plainValue (W.runeCall r (evL W .runes args)) := by
  simp [evR, h]

/-- **state.rune.optional-call**: for every rune call `f(args)` in runes mode, whatever the rune,
    the callee and the arguments, the optional call `f?.(args)`, as the whole of an optional chain,
    evaluates exactly as `f(args)`: the same value or exception, the same memory and warnings, and
    the same reads and writes of sources, in every state. -/
theorem optionalCall_eq {W : World P} {f : Es} {args : List Es} {sp csp : Span} {r : Rune}
    {n : String} {s : Span} (h : getRuneNameEs W.resolves (.call f args false sp) = some (r, n, s)) :
    eval W .runes (.node "ChainExpression" [.call f args true sp] csp) =
      eval W .runes (.call f args false sp) := by
  have h' : getRuneNameEs W.resolves (.call f args true sp) = some (r, n, s) := h
  unfold eval
  simp only [evR, evL, h, h', ↓reduceIte, valueOf_plainValue]

/-- **state.rune.optional-call**, inside a longer chain: the optional rune call has the value, the
    `this` value and the effects of the ordinary one at every place of an expression, and it never
    short-circuits what follows it: `$state.snapshot?.(x).a`, `$state.snapshot?.(x)?.a()` and
    `$effect.root?.(f)()` go on with the result of the rune. -/
theorem optionalCall_inside {W : World P} {f : Es} {args : List Es} {sp : Span} {r : Rune}
    {n : String} {s : Span} (h : getRuneNameEs W.resolves (.call f args false sp) = some (r, n, s)) :
    evR W .runes (.call f args true sp) = evR W .runes (.call f args false sp) ∧
      evR W .runes (.call f args true sp) = plainValue (W.runeCall r (evL W .runes args)) := by
  have h' : getRuneNameEs W.resolves (.call f args true sp) = some (r, n, s) := h
  exact ⟨by rw [evR_rune h, evR_rune h'], evR_rune h'⟩

/-- **state.rune.optional-call**, the example of the clause: `$state.snapshot?.(x)` returns
    `$state.snapshot(x)`, the snapshot of the value of `x` (sec-snapshot), for every expression `x`,
    unless `$state` is shadowed. -/
theorem optionalCall_snapshot {W : World P} (hs : W.look "$state" = none) (x : Es)
    (s msp sp csp : Span) (prop : List Es) :
    eval W .runes (.node "ChainExpression"
        [.call (.member (.ident "$state" s) prop (.name "snapshot") msp) [x] true sp] csp) =
      M.bind (eval W .runes x) (snapshot W.E 32 W.E.dev) ∧
    eval W .runes (.call (.member (.ident "$state" s) prop (.name "snapshot") msp) [x] false sp) =
      M.bind (eval W .runes x) (snapshot W.E 32 W.E.dev) := by
  have h : getRuneNameEs W.resolves
      (.call (.member (.ident "$state" s) prop (.name "snapshot") msp) [x] false sp) =
      some (.stateSnapshot, "$state", s) := by
    simp only [getRuneNameEs, rootOf, memberName, World.resolves, hs]; rfl
  have h2 : eval W .runes
      (.call (.member (.ident "$state" s) prop (.name "snapshot") msp) [x] false sp) =
      M.bind (eval W .runes x) (snapshot W.E 32 W.E.dev) := by
    unfold eval
    rw [evR_rune h, valueOf_plainValue]
    simp only [evL, World.runeCall]
  exact ⟨by rw [optionalCall_eq h, h2], h2⟩

/-- **state.rune.optional-call**: `$state.eager?.(x)` evaluates as `$state.eager(x)`, EvaluateEager of
    a function that evaluates `x` (sec-evaluateeager), unless `$state` is shadowed. -/
theorem optionalCall_eager {W : World P} (hs : W.look "$state" = none) (x : Es)
    (s msp sp csp : Span) (prop : List Es) :
    eval W .runes (.node "ChainExpression"
        [.call (.member (.ident "$state" s) prop (.name "eager") msp) [x] true sp] csp) =
      W.eager (eval W .runes x) ∧
    eval W .runes (.call (.member (.ident "$state" s) prop (.name "eager") msp) [x] false sp) =
      W.eager (eval W .runes x) := by
  have h : getRuneNameEs W.resolves
      (.call (.member (.ident "$state" s) prop (.name "eager") msp) [x] false sp) =
      some (.stateEager, "$state", s) := by
    simp only [getRuneNameEs, rootOf, memberName, World.resolves, hs]; rfl
  have h2 : eval W .runes
      (.call (.member (.ident "$state" s) prop (.name "eager") msp) [x] false sp) =
      W.eager (eval W .runes x) := by
    unfold eval
    rw [evR_rune h, valueOf_plainValue]
    simp only [evL, World.runeCall]
  exact ⟨by rw [optionalCall_eq h, h2], h2⟩

/-- What an ordinary optional call does instead (ECMA-262, not Svelte): when the callee is
    `undefined` or `null`, `f?.(args)` is `undefined` and the arguments are not evaluated. So
    `optionalCall_eq` holds because of the rune, not for every call. -/
theorem ordinary_optional {W : World P} {L : Lang} {n : String} {v : XJ P} (hv : W.look n = some v)
    (hn : W.nullish v = true) (s sp csp : Span) (args : List Es) :
    eval W L (.node "ChainExpression" [.call (.ident n s) args true sp] csp) = M.pure .undef := by
  have hr : getRuneNameEs W.resolves (.call (.ident n s) args true sp) = none := by
    simp [getRuneNameEs, rootOf, World.resolves, hv]
  unfold eval
  simp only [evR, evL, hr, ite_self, World.ident, hv, valueOf_plainValue]
  simp only [ordinaryCall, plainValue, m_pure_bind, hn, Bool.and_true, ↓reduceIte, valueOf]

/-! ## Shadowed names -/

/-- **state.rune.shadowed**: an identifier that resolves to a binding evaluates to the value of the
    binding in every language, whatever its name, `$state` for example. -/
theorem shadowed_ident {W : World P} {n : String} {v : XJ P} (hv : W.look n = some v) (L : Lang)
    (s : Span) : eval W L (.ident n s) = M.pure v := by
  unfold eval
  rw [evR, valueOf_plainValue, World.ident, hv]

mutual
/-- `Shadowed W e`: every identifier in `e` whose name starts with `$` resolves to a binding (in the
    forms that `evR` evaluates) (state.rune.shadowed). -/
def Shadowed (W : World P) : Es → Prop
  | .ident n _ => n.startsWith "$" = true → (W.look n).isSome = true
  | .member o prop _ _ => Shadowed W o ∧ ShadowedL W prop
  | .call f args _ _ => Shadowed W f ∧ ShadowedL W args
  | .node _ kids _ => ShadowedL W kids
  | _ => True

/-- `Shadowed` of every expression of a list (state.rune.shadowed). -/
def ShadowedL (W : World P) : List Es → Prop
  | [] => True
  | e :: es => Shadowed W e ∧ ShadowedL W es
end

theorem rune_dollar {n kp : String} {r : Rune} (hn : n ≠ "") (h : Rune.ofName? (n ++ kp) = some r) :
    n.startsWith "$" = true := by
  rw [String.startsWith_string_iff]
  have h1 := congrArg String.toList (ofName_some.mp h)
  have hd : ∃ t, r.name.toList = '$' :: t := by cases r <;> exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hd
  rw [String.toList_append, ht] at h1
  cases hl : n.toList with
  | nil => exact absurd (String.toList_inj.mp (by rw [hl]; rfl)) hn
  | cons c l =>
    rw [hl] at h1
    simp only [List.cons_append, List.cons.injEq] at h1
    rw [h1.1]
    exact ⟨l, rfl⟩

omit [DecidableEq P] in
/-- The root of a callee, in an expression in which every `$`-prefixed name resolves, is not a rune
    name (state.rune.shadowed). -/
theorem shadowed_root {W : World P} : ∀ {f : Es} {n : String} {s : Span} {kp : String},
    Shadowed W f → rootOf f = some (n, s, kp) → n.startsWith "$" = true → W.resolves n = true
  | .ident _ _, n, s, kp, h, hr, hd => by cases hr; exact h hd
  | .member o _ k _, n, s, kp, h, hr, hd => by
    simp only [rootOf] at hr
    split at hr
    · rename_i h1 h2; cases hr; exact shadowed_root h.1 h2 hd
    · cases hr
  | .call (.ident _ _) _ _ _, n, s, kp, h, hr, hd => by cases hr; exact h.1 hd

omit [DecidableEq P] in
theorem shadowed_noRune {W : World P} {f : Es} {args : List Es} {o : Bool} {sp : Span}
    (hne : ∀ s kp, rootOf f ≠ some ("", s, kp)) (h : Shadowed W f) :
    getRuneNameEs W.resolves (.call f args o sp) = none := by
  simp only [getRuneNameEs]
  cases hr : rootOf f with
  | none => rfl
  | some q =>
    obtain ⟨n, s, kp⟩ := q
    dsimp only
    cases hx : Rune.ofName? (n ++ kp) with
    | none => simp
    | some r =>
      have hn : n ≠ "" := by rintro rfl; exact hne _ _ hr
      rw [shadowed_root h hr (rune_dollar hn hx)]; rfl

mutual
/-- No identifier of `e` has the empty name (ECMA-262: an IdentifierName has at least one code
    point; the trees of the parser have none) (state.rune.shadowed). -/
def Named : Es → Prop
  | .ident n _ => n ≠ ""
  | .member o prop _ _ => Named o ∧ NamedL prop
  | .call f args _ _ => Named f ∧ NamedL args
  | .node _ kids _ => NamedL kids
  | _ => True

/-- `Named` of every expression of a list (state.rune.shadowed). -/
def NamedL : List Es → Prop
  | [] => True
  | e :: es => Named e ∧ NamedL es
end

theorem named_root : ∀ {f : Es} {n : String} {s : Span} {kp : String},
    Named f → rootOf f = some (n, s, kp) → n ≠ ""
  | .ident _ _, n, s, kp, h, hr => by cases hr; exact h
  | .member o _ k _, n, s, kp, h, hr => by
    simp only [rootOf] at hr
    split at hr
    · rename_i h1 h2; cases hr; exact named_root h.1 h2
    · cases hr
  | .call (.ident _ _) _ _ _, n, s, kp, h, hr => by cases hr; exact h.1

omit [DecidableEq P] in
theorem ident_shadowed {W : World P} {n : String}
    (h : n.startsWith "$" = true → (W.look n).isSome = true) (L : Lang) :
    W.ident L n = W.ident .js n := by
  unfold World.ident
  cases hl : W.look n with
  | some v => rfl
  | none =>
    have : ¬ n.startsWith "$" = true := fun hd => by have := h hd; rw [hl] at this; cases this
    simp [this]

mutual
theorem evR_shadowed {W : World P} (L : Lang) : ∀ (e : Es), Named e → Shadowed W e →
    evR W L e = evR W .js e
  | .ident n _, _, h => by simp only [evR]; rw [ident_shadowed h L]
  | .member o prop k sp, hn, h => by
    simp only [evR, evR_shadowed L o hn.1 h.1, evL_shadowed L prop hn.2 h.2]
  | .call f args opt sp, hn, h => by
    simp only [evR, shadowed_noRune (fun s kp hr => named_root hn.1 hr rfl) h.1, ite_self,
      evR_shadowed L f hn.1 h.1, evL_shadowed L args hn.2 h.2]
  | .node t kids sp, hn, h => by simp only [evR, evL_shadowed L kids hn h]
  | .lit .., _, _ | .leaf .., _, _ | .new .., _, _ | .assign .., _, _ | .update .., _, _
  | .await .., _, _ | .func .., _, _ | .cls .., _, _ | .field .., _, _ | .method .., _, _
  | .staticBlock .., _, _ | .objectPat .., _, _ | .arrayPat .., _, _ | .property .., _, _
  | .defaultVal .., _, _ | .rest .., _, _ | .varDecl .., _, _ | .declarator .., _, _
  | .block .., _, _ | .forStmt .., _, _ | .forInOf .., _, _ | .catchClause .., _, _
  | .switchStmt .., _, _ | .labeled .., _, _ | .importDecl .., _, _ | .exportNamed .., _, _ => rfl
theorem evL_shadowed {W : World P} (L : Lang) : ∀ (l : List Es), NamedL l → ShadowedL W l →
    evL W L l = evL W .js l
  | [], _, _ => rfl
  | e :: es, hn, h => by
    simp only [evL, evR_shadowed L e hn.1 h.1, evL_shadowed L es hn.2 h.2]
end

/-- **state.rune.shadowed**: an expression in which every `$`-prefixed name resolves to a binding
    evaluates, in a component in either mode and in a Svelte module, exactly as the same ECMAScript
    code outside Svelte: `$state(0)` with a parameter named `$state` calls the parameter, optional
    calls, member accesses and nested calls included. -/
theorem shadowed_eval {W : World P} (L : Lang) {e : Es} (hn : Named e) (h : Shadowed W e) :
    eval W L e = eval W .js e := by
  unfold eval; rw [evR_shadowed L e hn h]

/-! ## `runes: false` -/

/-- **state.rune.legacy-store-subscription**: in legacy mode, `$state(x)`, where `$state` does not
    resolve to a binding, is a call of the value of the store subscription `$state`, with `x` as its
    argument and no `this` value; it throws a `TypeError` when that value is not callable
    (ECMA-262). -/
theorem legacy_state_call {W : World P} (hs : W.look "$state" = none) (x : Es) (s sp : Span) :
    eval W .legacy (.call (.ident "$state" s) [x] false sp) =
      M.bind (W.storeValue "$state") (fun f => M.bind (eval W .legacy x) (fun v =>
        match W.call f with
        | none => M.throw .typeError
        | some c => c .undef [v])) := by
  have hi : W.ident .legacy "$state" = W.storeValue "$state" := by
    unfold World.ident; simp [hs]
  unfold eval
  simp only [evR, evL, reduceCtorEq, ↓reduceIte, hi, ordinaryCall, Bool.false_and,
    Bool.false_eq_true, evalAll, plainValue, valueOf, m_assoc, m_pure_bind]
  congr; funext f; congr; funext v
  cases v with
  | none =>
    simp only [m_pure_bind]
    cases W.call f with
    | none => rfl
    | some c => simp only [m_assoc, m_pure_bind, m_bind_pure]
  | some q =>
    simp only [m_pure_bind]
    cases W.call f with
    | none => rfl
    | some c => simp only [m_assoc, m_pure_bind, m_bind_pure]

/-- **state.rune.legacy-store-subscription**: in legacy mode, `$state.raw(x)` is a call of the
    property `raw` of the value of the store subscription `$state`, with that value as `this`. -/
theorem legacy_stateRaw_call {W : World P} (hs : W.look "$state" = none) (x : Es)
    (s msp sp : Span) (prop : List Es) :
    eval W .legacy (.call (.member (.ident "$state" s) prop (.name "raw") msp) [x] false sp) =
      M.bind (W.storeValue "$state") (fun o => M.bind (W.getProp o (W.key "raw")) (fun f =>
        M.bind (eval W .legacy x) (fun v =>
          match W.call f with
          | none => M.throw .typeError
          | some c => c o [v]))) := by
  have hi : W.ident .legacy "$state" = W.storeValue "$state" := by
    unfold World.ident; simp [hs]
  unfold eval
  simp only [evR, evL, reduceCtorEq, ↓reduceIte, hi, ordinaryCall, Bool.false_and,
    Bool.false_eq_true, evalAll, plainValue, valueOf, m_assoc, m_pure_bind]
  congr; funext o; congr; funext f; congr; funext v
  cases v with
  | none =>
    simp only [m_pure_bind]
    cases W.call f with
    | none => rfl
    | some c => simp only [m_assoc, m_pure_bind, m_bind_pure]
  | some q =>
    simp only [m_pure_bind]
    cases W.call f with
    | none => rfl
    | some c => simp only [m_assoc, m_pure_bind, m_bind_pure]

end SvelteStatic.Pkg04State01
