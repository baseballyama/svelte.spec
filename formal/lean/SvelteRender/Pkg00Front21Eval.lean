/-
  Annex D.6 (SvelteRender), package 00-front-21: the evaluation of the syntax of a Svelte module
  (conformance.compiler.module: "giving it the semantics this document defines").

  `ev κ n` is the evaluation of every node of `J` by ECMA-262 (chapters 13 to 15), with the rules that this document adds
  for variables, private names and calls that `κ` marks:

  * a reference to a state variable or a derived is Get, and an assignment to it is Set or AssignDerived
    (`varRef`: state.decl.read, state.decl.write, sec-derived-override), wherever ECMA-262 has a reference: in compound, logical
    and update expressions, in assignment patterns, in the heads of `for` statements (state.decl.for-head);
  * a declarator with a state creation rune makes one signal for each name of its pattern (sec-initializestatedeclarator,
    sec-initializederiveddeclarator, sec-desugarderiveddestructuring);
  * state fields (sec-state-fields-runtime-client, sec-derived-fields), and the other runes (`callRune`).

  With `Info.js` no such rule applies, and `ev` is ECMA-262 alone; the output of the compilation is evaluated so. The number
  `n` bounds the iterations of each loop. The generated forms at the end have the meaning that the header of
  `Pkg00Front21.lean` gives.

  Clauses: sec-svelte-modules, sec-state-runtime-client, sec-state-runtime-server, sec-state-fields-runtime-client,
  sec-state-fields-runtime-server, sec-derived-runtime-client, sec-derived-runtime-server, sec-effects-runtime-client,
  sec-effects-runtime-server, sec-createeffectroot, sec-effect-tracking-runtime-client, sec-evaluateeffectpending,
  sec-snapshot, sec-evaluateeager, sec-inspect-rune-client, sec-inspect-rune-server, sec-state-dev-diagnostics,
  sec-async-dependency-tracking.
-/
import SvelteRender.Pkg00Front21Info

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

/-- How a node is evaluated:
  * `norm`: as an expression, a statement, or the target of an assignment;
  * `decl`: a pattern whose names are initialized (BindingInitialization);
  * `stateD raw`: the pattern of a declarator with `$state` or `$state.raw` (sec-initializestatedeclarator step 4);
  * `derivedD`: the pattern of a derived declarator, whose value is the derived `source` of BindDerivedPattern;
  * `derivedEl sel`: an element of such a pattern, where `sel` obtains the value to which the element is applied;
  * `hoist`: a function declaration when its block starts;
  * `test`: the expression of a `case` clause, or the key of a property of a pattern;
  * `into o`: a property of the object literal whose object is `o`;
  * `member F pre`: a member of the class with the constructor function `F`; `pre` are the state fields of its constructor;
  * `meth`, `ctor`: the function of a method or accessor, and of a constructor;
  * `inspected`: the callee of `$inspect(...).with(f)`, whose value is the array of the inspected values. -/
inductive Mode (V : Type) where
  | norm | decl | stateD (raw : Bool) | derivedD | derivedEl (sel : Env V → M V V) | hoist | test
  | into (o : V) | member (F : V) (pre : List String) | meth | ctor | inspected

variable {V : Type} [Dom V]

/-! ## The rules of this document -/

/-- PutValue for a variable or field of the kind `k` with the signal `s`: Set(s, CreateStateProxy(w)) for `$state`, Set(s, w)
  for `$state.raw`, AssignDerived(s, w) for a derived (state.decl.write, sec-assignderived). The value of the assignment is
  the value that is given to the operation (state.decl.assignment-value). -/
def write (k : Kind) (s w : V) : M V V :=
  match k with
  | .state => do op (.rt .set) [s, ← op (.rt .proxy) [w]]
  | .derived => op (.rt .assignDerived) [s, w]
  | _ => op (.rt .set) [s, w]

/-- The reference to the variable `x` of the kind `k` (state.decl.read, state.decl.write). -/
def varRef (k : Kind) (x : String) (ρ : Env V) : RefD V :=
  match k with
  | .plain => rawRef x ρ
  | k => .of Dom.undef (do op (.rt .get) [← rawGet x ρ]) fun w => do write k (← rawGet x ρ) w

/-- The reference to a private member of the kind `k` (sec-state-fields-runtime-client item 2). -/
def fieldRef (k : Kind) (o p : V) : RefD V :=
  match k with
  | .plain => privRef o p
  | k => .of o (do op (.rt .get) [← op .privGet [o, p]]) fun w => do write k (← op .privGet [o, p]) w

/-- The signal of a state variable or state field with the initial argument `v` (sec-initializestatevariable). For a
  derived, `v` is already the derived. -/
def signalOf (r : Rune) (v : V) : M V V :=
  match r with
  | .state => do op (.rt .source) [← op (.rt .proxy) [v]]
  | .stateRaw => op (.rt .source) [v]
  | _ => pure v

/-- InitializeStateVariable (sec-initializestatevariable), as the target of a pattern. -/
def stateVar (raw : Bool) (x : String) (ρ : Env V) : RefD V :=
  .of Dom.undef (pure Dom.undef) fun v => do initVar x (← signalOf (if raw then .stateRaw else .state) v) ρ

/-- A new derived whose function is an arrow function with the body `f` in the environment `ρ` (sec-createderived). -/
def derive (f : Env V → M V V) (ρ : Env V) : M V V := do op (.rt .derived) [← arrowFn thunkInfo f ρ]

/-- Get(x) for a variable `x` that holds a signal. -/
def getOf (x : String) (ρ : Env V) : M V V := do op (.rt .get) [← rawGet x ρ]

/-- The accessor of the public state field `x`, whose signal is in the private field `slot x` of `this`
  (sec-state-fields-runtime-client item 3), and that field, without a value. -/
def accessor (F : V) (x : String) (k : Kind) (ρ : Env V) : M V Unit := do
  let key ← op (.str x) []
  let h ← op .protoOf [F]
  let g ← mkFun (methodInfo.attr .method) (callFn methodInfo [] [] [] (fun _ _ => pure ()) (fun ρ => do
    let t ← op .readCell [ρ.this]
    op (.rt .get) [← op .privGet [t, ρ.priv (slot x)]]) { ρ with home := h })
  let _ ← op (.method .get false) [F, key, g]
  let key ← op (.str x) []
  let h ← op .protoOf [F]
  let s ← mkFun (methodInfo.attr .method) (callFn methodInfo ["v"] [] [] (fun it ρ => do
    let v ← op .iterItem [it]
    let _ ← initVar "v" v ρ
    pure ()) (fun ρ => do
    let t ← op .readCell [ρ.this]
    let s ← op .privGet [t, ρ.priv (slot x)]
    write k s (← rawGet "v" ρ)) { ρ with home := h })
  let _ ← op (.method .set false) [F, key, s]
  pure ()

/-- The public state fields that a constructor declares: their accessors and their private fields, without a value. -/
def ctorSlots (F : V) (ρ : Env V) : List (Key × Rune) → M V Unit
  | [] => pure ()
  | (k, r) :: ks => do
    match publicOf k with
    | some x => do
      accessor F x (kindOf r) ρ
      let _ ← op (.field false false) [F, ρ.priv (slot x), Dom.undef]
      ctorSlots F ρ ks
    | none => ctorSlots F ρ ks

/-- A call of the rune `r` at `sp` with the arguments whose values are `args` and which make the array `arr`; `inner` makes
  the array of the inspected values of `$inspect(...).with(f)`.

  * `$state`, `$state.raw`: the initial argument; `signalOf` makes the signal;
  * `$derived(e)`: a derived whose function is `() => e` (derived.lazy.expression), or, with a suspending await, an
    async derived, whose creation is awaited (sec-async-derived-runtime); `$derived.by(f)`;
  * `$effect(f)`, `$effect.pre(f)`, `$effect.root(f)`: on the server nothing is evaluated (effect.server.arguments);
  * `$effect.tracking()`, `$effect.pending()`, `$state.snapshot(e)`, `$state.eager(e)`;
  * `$inspect`: nothing in production mode (inspect.production), EvaluateInspect on the client, inspect.server.with on the
    server; `$inspect.trace(l)`: only in development mode on the client (inspect.trace.production, inspect.trace.label).

  The other runes are not accepted in a Svelte module. -/
def callRune (κ : Info) (r : Rune) (sp : Span) (args : Env V → M V (List V)) (arr inner : Env V → M V V) (ρ : Env V) :
    M V V :=
  let last (ρ : Env V) : M V V := do pure (lastV (← args ρ))
  match r with
  | .state | .stateRaw => last ρ
  | .derived =>
    if κ.suspends sp then do
      op .await [← op (.rt .asyncDerived) [← arrowFn asyncThunkInfo last ρ]]
    else derive last ρ
  | .derivedBy => do op (.rt .derived) [← last ρ]
  | .effect => if κ.server then pure Dom.undef else do op (.rt .effect) [← last ρ]
  | .effectPre => if κ.server then pure Dom.undef else do op (.rt .effectPre) [← last ρ]
  | .effectRoot => if κ.server then op (.rt .noRoot) [] else do op (.rt .effectRoot) [← last ρ]
  | .effectTracking => op (.rt .tracking) []
  | .effectPending => op (.rt .pending) []
  | .stateSnapshot => do op (.rt (.snapshot (κ.dev && !κ.ignored sp))) [← last ρ]
  | .stateEager => if κ.server then last ρ else do op (.rt .eager) [← arrowFn thunkInfo last ρ]
  | .inspect =>
    if κ.dev then
      if κ.server then do op (.rt (.inspectServer false)) [← arr ρ]
      else do op (.rt .inspect) [← arrowFn thunkInfo arr ρ]
    else pure Dom.undef
  | .inspectWith =>
    if κ.dev then
      if κ.server then do
        let f ← last ρ
        op (.rt (.inspectServer true)) [f, ← inner ρ]
      else do
        let t ← arrowFn thunkInfo inner ρ
        op (.rt .inspectWith) [t, ← arrowFn thunkInfo last ρ]
    else pure Dom.undef
  | .inspectTrace => if κ.devClient then do op (.rt .trace) [← arrowFn thunkInfo last ρ] else pure Dom.undef
  | _ => pure Dom.undef

/-- The mode of the pattern of a declarator with the initializer `i`. -/
def declMode (κ : Info) (i : List J) : Mode V :=
  match initRune κ i with
  | some .state => .stateD false
  | some .stateRaw => .stateD true
  | some _ => .derivedD
  | none => .decl

/-- Whether `a op b` is `a`, without an evaluation of `b` (ECMA-262 13.13). -/
def short (o : LogOp) (a : V) : Bool :=
  match o with
  | .and => !Dom.truthy a
  | .or => Dom.truthy a
  | .nullish => !Dom.nullish a

/-- ArrayLiteral and ArgumentListEvaluation: how an element is added to a list. -/
def addOp (e : J) : Op := if isSpread e then .pushAll else if isHole e then .pushHole else .push

/-! ## The evaluation -/

mutual

/-- The evaluation of a node in the mode `m` and the environment `ρ`. A statement gives `unit`. -/
def ev (κ : Info) (n : Nat) (m : Mode V) (e : J) (ρ : Env V) : M V (RefD V) :=
  match e with
  -- expressions
  | .ident x sp => pure (match m with
    | .decl | .derivedD => .of Dom.undef (pure Dom.undef) fun v => initVar x v ρ
    | .stateD raw => stateVar raw x ρ
    | _ => varRef (κ.kind x sp) x ρ)
  | .lit l _ => do pure (val (← op (.lit l) []))
  | .this _ => do pure (val (← op .readCell [ρ.this]))
  | .newTarget _ => pure (val ρ.nt)
  | .template qs es _ => do pure (val (← op (.template qs) (← evStrs κ n es ρ)))
  | .tagged t qs es _ sp => do
    let r ← ev κ n .norm t ρ
    let f ← r.get
    let l ← op .listNew []
    let _ ← op .push [l, ← op (.tagObject qs sp) []]
    evArgs κ n l es ρ
    pure (val (← op .call [f, r.recv, l]))
  | .array es _ => do
    let l ← op .listNew []
    evArgs κ n l es ρ
    pure (val (← op .array [l]))
  | .hole _ => pure unit
  | .spread e _ => ev κ n .norm e ρ
  | .object ps _ => do
    let o ← op .object []
    evProps κ n o ps { ρ with home := o }
    pure (val o)
  | .prop kind k ke v anon _ => do
    match m with
    | .into o => do
      let key ← keyOf k (← evVs κ n ke ρ) ρ
      let r ← ev κ n (if kind = .init ∨ kind = .proto then .norm else .meth) v ρ
      let _ ← op (.defProp kind anon) [o, key, ← r.get]
      pure unit
    | _ => pure unit
  | .func fi ps b _ => do
    let role : FnRole := match m with
      | .meth => .method
      | .ctor => .ctor
      | _ => if fi.kind = .arrow then .arrow else .normal
    let make : M V V := mkFun (fi.attr role) (callFn fi (boundL ps) (if fi.exprBody then [] else varL b)
      (if fi.exprBody then [] else lexL b) (fun it ρ => evElems κ n .decl it ps ρ)
      (fun ρ => if fi.exprBody then do pure (lastV (← evVs κ n b ρ)) else do
        hoist κ n b ρ
        evL κ n b ρ
        pure Dom.undef) ρ)
    if fi.kind = .declaration then
      match m with
      | .hoist => do
        let _ ← initVar (fi.id.elim "" (·.name)) (← make) ρ
        pure unit
      | _ => pure unit
    else do pure (val (← make))
  | .cls d i inf s ms _ => do
    let self ← enter .newCell (i.map (·.name)).toList
    let ρ1 := ρ.adds self
    let sup ← evVs κ n s ρ1
    let ρ2 := ρ1.adds (← enter .privName (privL κ ms))
    let F ← op (.classNew inf) sup
    let ρ3 := { ρ2 with home := F }
    evMembers κ n F (ctorNames κ ms) ms ρ3
    match i with
    | some i => do let _ ← initVar i.name F ρ1
    | none => pure ()
    let _ ← op .classDone [F]
    if d then do
      let _ ← initVar (i.elim "" (·.name)) F ρ
      pure unit
    else pure (val F)
  | .field st k ke v anon _ => do
    match m with
    | .member F pre =>
      if repeats pre st k ke v then pure unit
      else match if st then none else initRune κ v with
        | some r => do
          match publicOf k with
          | some x => accessor F x (kindOf r) ρ
          | none => pure ()
          let h ← op .protoOf [F]
          let f ← initFn [] [] (fun ρ => do signalOf r (lastV (← evVs κ n v ρ))) { ρ with home := h }
          let _ ← op (.field false false) [F, ρ.priv (storeOf k), f]
          pure unit
        | none => do
          let key ← keyOf k (← evVs κ n ke ρ) ρ
          let f ← if v.isEmpty then pure Dom.undef else do
            let h ← if st then pure F else op .protoOf [F]
            initFn [] [] (fun ρ => do pure (lastV (← evVs κ n v ρ))) { ρ with home := h }
          let _ ← op (.field st anon) [F, key, f]
          pure unit
    | _ => pure unit
  | .method kind st k ke f _ => do
    match m with
    | .member F _ => do
      ctorSlots F ρ (ctorFields κ (.method kind st k ke f ⟨0, 0⟩))
      if kind = .constructor then
        let h ← op .protoOf [F]
        let r ← ev κ n .ctor f { ρ with home := h }
        let _ ← op .setCtor [F, ← r.get]
        pure unit
      else
        let key ← keyOf k (← evVs κ n ke ρ) ρ
        let h ← if st then pure F else op .protoOf [F]
        let r ← ev κ n .meth f { ρ with home := h }
        let _ ← op (.method kind st) [F, key, ← r.get]
        pure unit
    | _ => pure unit
  | .staticBlock b _ => do
    match m with
    | .member F _ => do
      let f ← initFn (varL b) (lexL b) (fun ρ => do
        hoist κ n b ρ
        evL κ n b ρ
        pure Dom.undef) ρ
      let _ ← op .block [F, f]
      pure unit
    | _ => pure unit
  | .unary o e _ => do
    let r ← ev κ n .norm e ρ
    if o = "typeof" then pure (val (← op .typeof [← r.ty]))
    else if o = "delete" then pure (val (← r.del))
    else do
      let v ← r.get
      if o = "void" then pure unit else pure (val (← op (.unary o) [v]))
  | .update inc pre t _ => do
    let r ← ev κ n .norm t ρ
    let (v, put) ← r.upd false
    let old ← op .toNumeric [v]
    let new ← op (.step inc) [old]
    let _ ← put new
    pure (val (if pre then new else old))
  | .binary o a b _ => do
    let x ← (← ev κ n .norm a ρ).get
    let y ← (← ev κ n .norm b ρ).get
    pure (val (← op (if κ.checksEq o then .rt (.equals o) else .binary o) [x, y]))
  | .logical o a b _ => do
    let x ← (← ev κ n .norm a ρ).get
    if short o x then pure (val x) else do
      let y ← (← ev κ n .norm b ρ).get
      pure (val y)
  | .privIn x e _ _ => do
    let v ← (← ev κ n .norm e ρ).get
    pure (val (← op .privIn [v, ρ.priv x]))
  | .assign o ck t v sp => do
    match ctorField κ o t v with
    | some (k, r) => do
      let this ← op .readCell [ρ.this]
      let x ← signalOf r (← (← ev κ n .norm v ρ).get)
      let _ ← op .privSet [this, ρ.priv (storeOf k), x]
      pure (val x)
    | none => do
      let ck := ck || κ.used sp
      let r ← ev κ n .norm t ρ
      match o with
      | .eq => do
        let x ← (← ev κ n .norm v ρ).get
        pure (val (← r.put ck x))
      | .arith o => do
        let (x, put) ← r.upd ck
        let y ← (← ev κ n .norm v ρ).get
        pure (val (← put (← op (.binary o) [x, y])))
      | .logic o =>
        if alwaysPut κ t then do
          let x ← r.get
          if short o x then do pure (val (← r.put ck x)) else do
            let y ← (← ev κ n .norm v ρ).get
            pure (val (← r.put ck y))
        else do
          let (x, put) ← r.upd ck
          if short o x then pure (val x) else do
            let y ← (← ev κ n .norm v ρ).get
            pure (val (← put y))
  | .cond c a b _ => do
    let x ← (← ev κ n .norm c ρ).get
    if Dom.truthy x then do pure (val (← (← ev κ n .norm a ρ).get)) else do pure (val (← (← ev κ n .norm b ρ).get))
  | .call f as o sp =>
    let arr (ρ : Env V) : M V V := do
      let l ← op .listNew []
      evArgs κ n l as ρ
      op .array [l]
    match m with
    | .inspected => do pure (val (← arr ρ))
    | _ => match runeOf κ f with
      | some r => do
        pure (val (← callRune κ r sp (evVs κ n as) arr (fun ρ => do (← ev κ n .inspected f ρ).get) ρ))
      | none => do
        let r ← ev κ n .norm f ρ
        let f' ← r.get
        if o && Dom.nullish f' then abr .short else do
          let l ← op .listNew []
          evArgs κ n l as ρ
          match loggedOf κ f with
          | some p => do let _ ← op (.rt (.logged p)) [l]
          | none => pure ()
          pure (val (← op .call [f', r.recv, l]))
  | .new f as _ => do
    let f' ← (← ev κ n .norm f ρ).get
    let l ← op .listNew []
    evArgs κ n l as ρ
    pure (val (← op .new [f', l]))
  | .superCall as _ _ => do
    let l ← op .listNew []
    evArgs κ n l as ρ
    let o ← op .superCall [ρ.fn, ρ.nt, l]
    let _ ← op .initThis [ρ.this, o]
    let _ ← op .initFields [ρ.fn, o]
    pure (val o)
  | .member o k ke opt sp => do
    match m with
    | .inspected => if isCall o then ev κ n .inspected o ρ else pure unit
    | _ => do
      let b ← (← ev κ n .norm o ρ).get
      if opt && Dom.nullish b then abr .short else
        match k with
        | .privateName x => pure (fieldRef (κ.priv sp) b (ρ.priv x))
        | k => do pure (propRef b (← accessKey k (← evVs κ n ke ρ) ρ))
  | .superMember k ke _ _ => do
    let this ← op .readCell [ρ.this]
    pure (superRef ρ.home this (← accessKey k (← evVs κ n ke ρ) ρ))
  | .chain e _ => catchShort (ev κ n .norm e ρ) unit
  | .seq es _ => do pure (val (lastV (← evVs κ n es ρ)))
  | .yield d e _ => do pure (val (← op (if d then .yieldAll else .yield) [lastV (← evVs κ n e ρ)]))
  | .await e sp => do
    let v ← (← ev κ n .norm e ρ).get
    if κ.suspends sp then do
      let r ← op .await [← op (.rt .save) [v]]
      pure (val (← op (.rt .restore) [r]))
    else if κ.tracks sp then do
      let r ← op .await [← op (.rt .tracked) [v]]
      pure (val (← op (.rt .resumed) [r]))
    else pure (val (← op .await [v]))
  | .importCall as _ => do
    let l ← op .listNew []
    evArgs κ n l as ρ
    pure (val (← op .importDyn [l]))
  | .importMeta _ => do pure (val (← op .importMeta []))
  -- patterns
  | .objPat ps _ =>
    match m with
    | .derivedD | .derivedEl _ => pure (.of Dom.undef (pure Dom.undef) fun s => do
      derivedProps κ n (evKeys κ n ps) ps (← bindNew "%s" s ρ)
      pure Dom.undef)
    | m => pure (.of Dom.undef (pure Dom.undef) fun v => do
      let _ ← op .coercible [v]
      let l ← op .listNew []
      evPats κ n m v l ps ρ
      pure v)
  | .arrPat es _ =>
    match m with
    | .derivedD | .derivedEl _ => pure (.of Dom.undef (pure Dom.undef) fun s => do
      let ρ1 ← bindNew "%s" s ρ
      let l ← derive (fun ρ => do op (.rt (.toList es.length (es.any isRest))) [← getOf "%s" ρ]) ρ1
      derivedElems κ n 0 es (← bindNew "%l" l ρ1)
      pure Dom.undef)
    | m => pure (.of Dom.undef (pure Dom.undef) fun v => do
      let it ← op (.iterator false) [v]
      closing (evElems κ n m it es ρ) fun t => do let _ ← op (.iterEnd t) [it]
      let _ ← op (.iterEnd false) [it]
      pure v)
  | .patProp k ke t _ =>
    match m with
    | .test => do pure (val (← keyOf k (← evVs κ n ke ρ) ρ))
    | .derivedEl sel => do
      let sel' := fun ρ => do
        let o ← sel ρ
        op .get [o, ← accessKey (patKey k) (← evVs κ n ke ρ) ρ]
      if isDef t then ev κ n (.derivedEl sel') t ρ else do
        let d ← derive sel' ρ
        if isTarget t then
          let _ ← (← ev κ n .derivedD t ρ).put false d
        pure unit
    | m => pure (.of Dom.undef (pure Dom.undef) fun o => do
      let key ← keyOf k (← evVs κ n ke ρ) ρ
      let r ← ev κ n m t ρ
      let _ ← r.put false (← op .get [o, key])
      pure key)
  | .defVal t d _ =>
    match m with
    | .derivedEl sel => do
      let d ← derive (fun ρ => do
        let v ← sel ρ
        if Dom.isUndef v then do (← ev κ n .norm d ρ).get else pure v) ρ
      if isTarget t then
        let _ ← (← ev κ n .derivedD t ρ).put false d
      pure unit
    | m => do
      let r ← ev κ n m t ρ
      pure (.of Dom.undef (pure Dom.undef) fun v => do
        if Dom.isUndef v then do
          let w ← (← ev κ n .norm d ρ).get
          r.put false w
        else r.put false v)
  | .rest t _ => ev κ n m t ρ
  -- statements
  | .expr e _ => do
    let _ ← (← ev κ n .norm e ρ).get
    pure unit
  | .varDecl _ ds _ => do
    evL κ n ds ρ
    pure unit
  | .declarator k t i _ =>
    if i.isEmpty then
      if k = .var_ then pure unit else do
        let _ ← (← ev κ n .decl t ρ).put false Dom.undef
        pure unit
    else do
      let v := lastV (← evVs κ n i ρ)
      if (kindOf <$> initRune κ i) != some .derived || isTarget t then
        let _ ← (← ev κ n (declMode κ i) t ρ).put false v
      pure unit
  | .block b _ => do
    let ρ1 := ρ.adds (← enter .newCell (lexL b))
    hoist κ n b ρ1
    evL κ n b ρ1
    pure unit
  | .ifS c a b _ => do
    let x ← (← ev κ n .norm c ρ).get
    if Dom.truthy x then do
      let _ ← ev κ n .norm a ρ
      pure unit
    else do
      evL κ n b ρ
      pure unit
  | .forS i t u b _ => do
    let vs ← enter .newCell (lexL i)
    evL κ n i (ρ.adds vs)
    loop n (fun vs => do
      let ρ1 := ρ.adds vs
      let x ← evVs κ n t ρ1
      if !t.isEmpty && !Dom.truthy (lastV x) then pure (.inr ()) else do
        if ← iteration ρ.labels (ev κ n .norm b ρ1.noLabels) then do
          let vs ← copyCells vs
          let _ ← evVs κ n u (ρ.adds vs)
          pure (.inl vs)
        else pure (.inr ())) (← copyCells vs)
    pure unit
  | .forIn h l r b _ => do
    let vs ← enter .newCell (headLex h l)
    let v ← (← ev κ n .norm r (ρ.adds vs)).get
    let it ← op .keys [v]
    loop n (fun () => do
      let x ← op .iterNext [it]
      if Dom.truthy (← op .iterDone [x]) then pure (.inr ()) else do
        let x ← op .iterValue [x]
        let ρ1 := ρ.adds (← enter .newCell (headLex h l))
        let _ ← (← ev κ n (if h.isSome then .decl else .norm) l ρ1).put false x
        if ← iteration ρ.labels (ev κ n .norm b ρ1.noLabels) then pure (.inl ()) else pure (.inr ())) ()
    pure unit
  | .forOf a h l r b sp => do
    let vs ← enter .newCell (headLex h l)
    let v ← (← ev κ n .norm r (ρ.adds vs)).get
    let v ← if a && κ.tracks sp then op (.rt .trackedIter) [v] else pure v
    let it ← op (.iterator a) [v]
    let close (t : Bool) : M V Unit := do
      let r ← op (.iterClose t) [it]
      if a then
        let _ ← op .await [r]
    loop n (fun () => do
      let x ← op .iterNext [it]
      let x ← if a then op .await [x] else pure x
      if Dom.truthy (← op .iterDone [x]) then pure (.inr ()) else do
        let x ← op .iterValue [x]
        let go ← closing (do
          let ρ1 := ρ.adds (← enter .newCell (headLex h l))
          let _ ← (← ev κ n (if h.isSome then .decl else .norm) l ρ1).put false x
          iteration ρ.labels (ev κ n .norm b ρ1.noLabels)) close
        if go then pure (.inl ()) else do
          close false
          pure (.inr ())) ()
    pure unit
  | .whileS c b _ => do
    loop n (fun () => do
      let x ← (← ev κ n .norm c ρ).get
      if Dom.truthy x then do
        if ← iteration ρ.labels (ev κ n .norm b ρ.noLabels) then pure (.inl ()) else pure (.inr ())
      else pure (.inr ())) ()
    pure unit
  | .doWhile b c _ => do
    loop n (fun () => do
      if ← iteration ρ.labels (ev κ n .norm b ρ.noLabels) then do
        let x ← (← ev κ n .norm c ρ).get
        if Dom.truthy x then pure (.inl ()) else pure (.inr ())
      else pure (.inr ())) ()
    pure unit
  | .ret e _ => do
    let vs ← evVs κ n e ρ
    abr (.ret (lastV vs))
  | .brk l _ => abr (.brk l)
  | .cont l _ => abr (.cont l)
  | .throw e _ => do abr (.thr (← (← ev κ n .norm e ρ).get))
  | .tryS b _ caught p h _ hasFinal f _ _ => do
    let run : M V Unit := do
      let ρ1 := ρ.adds (← enter .newCell (lexL b))
      hoist κ n b ρ1
      evL κ n b ρ1
    let run : M V Unit := if caught then catchThrow run (fun x => do
      let ρ1 := ρ.adds (← enter .newCell (boundL p))
      evCaught κ n x p ρ1
      let ρ2 := ρ1.adds (← enter .newCell (lexL h))
      hoist κ n h ρ2
      evL κ n h ρ2) else run
    let run : M V Unit := if hasFinal then finally_ run (do
      let ρ1 := ρ.adds (← enter .newCell (lexL f))
      hoist κ n f ρ1
      evL κ n f ρ1) else run
    run
    pure unit
  | .switch d cs _ => do
    let v ← (← ev κ n .norm d ρ).get
    let ρ1 := ρ.adds (← enter .newCell (lexL cs))
    hoist κ n cs ρ1
    catchBreak (do
      match ← evSel κ n v 0 cs ρ1 with
      | some i => evFrom κ n i 0 cs ρ1
      | none => evFrom κ n (cs.findIdx isDefault) 0 cs ρ1)
    pure unit
  | .case t b _ =>
    match m with
    | .test => do pure (val (lastV (← evVs κ n t ρ)))
    | .hoist => do
      hoist κ n b ρ
      pure unit
    | _ => do
      evL κ n b ρ
      pure unit
  | .labeled l b _ => catchLabel l (do
      let _ ← ev κ n .norm b { ρ with labels := l :: ρ.labels }
      pure unit) unit
  | .empty _ | .debugger _ => pure unit
  -- generated forms
  | .rt o as => do pure (val (← op (.rt o) (← evVs κ n as ρ)))
  | .callVia p f as o => do
    let r ← ev κ n .norm f ρ
    let f' ← r.get
    if o && Dom.nullish f' then abr .short else do
      let l ← op .listNew []
      evArgs κ n l as ρ
      let _ ← op (.rt (.logged p)) [l]
      pure (val (← op .call [f', r.recv, l]))
  | .undef => pure unit
  | .tgt opt base g s => do
    let vs ← evVs κ n base ρ
    if opt && Dom.nullish (lastV vs) then abr .short else
      let ρ1 := if base.isEmpty then ρ else ρ.push (lastV vs)
      pure (.of (lastV vs) (do (← ev κ n .norm g ρ1).get) fun w => do (← ev κ n .norm s (ρ1.push w)).get)
  | .arg i => pure (val (ρ.holes.getD i Dom.undef))
  | .init x e => do pure (val (← initVar x (← (← ev κ n .norm e ρ).get) ρ))
  | .letv x e b => do
    let v ← (← ev κ n .norm e ρ).get
    pure (val (← (← ev κ n .norm b (← bindNew x v ρ)).get))
  | .orElse a b => do
    let v ← (← ev κ n .norm a ρ).get
    if Dom.isUndef v then do pure (val (← (← ev κ n .norm b ρ).get)) else pure (val v)
  | .restOf e ps => do
    let v ← (← ev κ n .norm e ρ).get
    let l ← op .listNew []
    evKeys κ n ps l ρ
    pure (val (← op .copyRest [v, l]))
  | .declare _ b => do
    let _ ← (← ev κ n .norm b ρ).get
    pure unit
  | .group ms =>
    match m with
    | .member F pre => do
      evMembers κ n F pre ms ρ
      pure unit
    | _ => pure unit

/-- The values of expressions, in order. -/
def evVs (κ : Info) (n : Nat) (es : List J) (ρ : Env V) : M V (List V) :=
  match es with
  | [] => pure []
  | e :: es => do
    let v ← (← ev κ n .norm e ρ).get
    pure (v :: (← evVs κ n es ρ))

/-- The values of the expressions of a template, converted to strings (ECMA-262 13.2.8.6). -/
def evStrs (κ : Info) (n : Nat) (es : List J) (ρ : Env V) : M V (List V) :=
  match es with
  | [] => pure []
  | e :: es => do
    let v ← op .toStr [← (← ev κ n .norm e ρ).get]
    pure (v :: (← evStrs κ n es ρ))

/-- Arguments, or the elements of an array literal, are added to the list `l` (ECMA-262 13.3.8.1, 13.2.4.1). -/
def evArgs (κ : Info) (n : Nat) (l : V) (es : List J) (ρ : Env V) : M V Unit :=
  match es with
  | [] => pure ()
  | e :: es => do
    let v ← (← ev κ n .norm e ρ).get
    let _ ← op (addOp e) [l, v]
    evArgs κ n l es ρ

/-- The properties of an object literal (ECMA-262 13.2.5.5). -/
def evProps (κ : Info) (n : Nat) (o : V) (ps : List J) (ρ : Env V) : M V Unit :=
  match ps with
  | [] => pure ()
  | p :: ps => do
    let r ← ev κ n (.into o) p ρ
    if isSpread p then
      let _ ← op .copyProps [o, ← r.get]
    evProps κ n o ps ρ

/-- The properties of an object pattern, applied to `v`; `l` is the list of the keys so far (ECMA-262 8.6.2, 13.15.5.3). -/
def evPats (κ : Info) (n : Nat) (m : Mode V) (v l : V) (ps : List J) (ρ : Env V) : M V Unit :=
  match ps with
  | [] => pure ()
  | p :: ps => do
    let r ← ev κ n m p ρ
    if isRest p then
      let _ ← r.put false (← op .copyRest [v, l])
    else
      let _ ← op .push [l, ← r.put false v]
    evPats κ n m v l ps ρ

/-- The elements of an array pattern or the parameters of a function, applied to an iterator (ECMA-262 8.6.3,
  13.15.5.5). -/
def evElems (κ : Info) (n : Nat) (m : Mode V) (it : V) (es : List J) (ρ : Env V) : M V Unit :=
  match es with
  | [] => pure ()
  | e :: es => do
    let r ← ev κ n m e ρ
    if isHole e then
      let _ ← op .iterItem [it]
    else
      let _ ← r.put false (← op (if isRest e then .iterRest else .iterItem) [it])
    evElems κ n m it es ρ

/-- The keys of an object pattern are added to `l`. -/
def evKeys (κ : Info) (n : Nat) (ps : List J) (l : V) (ρ : Env V) : M V Unit :=
  match ps with
  | [] => pure ()
  | p :: ps => do
    if isRest p then evKeys κ n ps l ρ else do
      let _ ← op .push [l, ← (← ev κ n .test p ρ).get]
      evKeys κ n ps l ρ

/-- Step 2.a of BindDerivedPattern (sec-desugarderiveddestructuring); the source is the variable `%s`. -/
def derivedProps (κ : Info) (n : Nat) (keys : V → Env V → M V Unit) (ps : List J) (ρ : Env V) : M V Unit :=
  match ps with
  | [] => pure ()
  | p :: ps => do
    if isRest p then
      let d ← derive (fun ρ => do
        let v ← getOf "%s" ρ
        let l ← op .listNew []
        keys l ρ
        op .copyRest [v, l]) ρ
      if isTarget p then
        let _ ← (← ev κ n .derivedD p ρ).put false d
    else if isElem p then
      let _ ← ev κ n (.derivedEl (getOf "%s")) p ρ
    derivedProps κ n keys ps ρ

/-- Step 1.b of BindDerivedPattern; the list is the variable `%l`, and `i` is the index. -/
def derivedElems (κ : Info) (n : Nat) (i : Nat) (es : List J) (ρ : Env V) : M V Unit :=
  match es with
  | [] => pure ()
  | e :: es => do
    let sel := fun ρ => do op (.rt (if isRest e then .slice i else .item i)) [← getOf "%l" ρ]
    if isHole e then pure ()
    else if isDef e then
      let _ ← ev κ n (.derivedEl sel) e ρ
    else
      let d ← derive sel ρ
      if isTarget e then
        let _ ← (← ev κ n .derivedD e ρ).put false d
    derivedElems κ n (i + 1) es ρ

/-- Statements, in order. -/
def evL (κ : Info) (n : Nat) (es : List J) (ρ : Env V) : M V Unit :=
  match es with
  | [] => pure ()
  | e :: es => do
    let _ ← ev κ n .norm e ρ
    evL κ n es ρ

/-- The function declarations of statements are created (ECMA-262 14.2.3, 10.2.11). -/
def hoist (κ : Info) (n : Nat) (es : List J) (ρ : Env V) : M V Unit :=
  match es with
  | [] => pure ()
  | e :: es => do
    if hoisted e then
      let _ ← ev κ n .hoist e ρ
    hoist κ n es ρ

/-- The members of a class, in order (ECMA-262 15.7.14). -/
def evMembers (κ : Info) (n : Nat) (F : V) (pre : List String) (ms : List J) (ρ : Env V) : M V Unit :=
  match ms with
  | [] => pure ()
  | e :: ms => do
    let _ ← ev κ n (.member F pre) e ρ
    evMembers κ n F pre ms ρ

/-- The parameter of a `catch` clause is bound to `x`. -/
def evCaught (κ : Info) (n : Nat) (x : V) (ps : List J) (ρ : Env V) : M V Unit :=
  match ps with
  | [] => pure ()
  | p :: ps => do
    let _ ← (← ev κ n .decl p ρ).put false x
    evCaught κ n x ps ρ

/-- The first `case` clause that matches `v`, from the index `i` on (ECMA-262 14.12.2). -/
def evSel (κ : Info) (n : Nat) (v : V) (i : Nat) (cs : List J) (ρ : Env V) : M V (Option Nat) :=
  match cs with
  | [] => pure none
  | c :: cs => do
    if isDefault c then evSel κ n v (i + 1) cs ρ else do
      let x ← (← ev κ n .test c ρ).get
      let b ← op (.binary "===") [v, x]
      if Dom.truthy b then pure (some i) else evSel κ n v (i + 1) cs ρ

/-- The statements of the clauses from the index `j` on. -/
def evFrom (κ : Info) (n : Nat) (j i : Nat) (cs : List J) (ρ : Env V) : M V Unit :=
  match cs with
  | [] => pure ()
  | c :: cs => do
    if j ≤ i then
      let _ ← ev κ n .norm c ρ
    evFrom κ n j (i + 1) cs ρ

end

end SvelteRender.Pkg00Front21
