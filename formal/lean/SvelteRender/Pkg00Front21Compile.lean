/-
  Annex D.6 (SvelteRender), package 00-front-21: the compilation of a Svelte module to ECMAScript with calls of the runtime
  (conformance.compiler.module).

  `comp κ m e` replaces what this document adds to ECMAScript by calls of functions of the runtime (`J.rt`), as a compiler
  does: `x` by `$.get(x)`, `x += e` by an assignment to a target that calls `$.get` and `$.set`, `let x = $state(v)` by
  `let x = $.source($.proxy(v))`, a public state field by a private field with an accessor, `$derived(e)` by
  `$.derived(() => e)`, a derived pattern by one derived for each name. Everything else is kept. The text of the output is
  implementation-defined; the forms of `J` that no source text has are abbreviations of ECMAScript
  (Pkg00Front21.lean).
-/
import SvelteRender.Pkg00Front21Info

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Key FnKind MethodKind)

/-- Where a node is: in an expression or statement, in a pattern of a declaration, in the pattern of a declarator with
  `$state` or `$state.raw`, in a class whose constructor declares the state fields `pre`, or the callee of
  `$inspect(...).with(f)`. -/
inductive CM where
  | norm | decl | stateD (raw : Bool) | member (pre : List String) | inspected
deriving Repr, DecidableEq

/-- The state fields of the constructor of the class. -/
def CM.pre : CM → List String
  | .member pre => pre
  | _ => []

/-- No position in the source text. -/
def noSpan : Span := ⟨0, 0⟩

/-- `$.set(s, w)`, with the proxy of `$state`, or `$.assign_derived(s, w)`. -/
def writeJ (k : Kind) (s w : J) : J :=
  match k with
  | .state => .rt .set [s, .rt .proxy [w]]
  | .derived => .rt .assignDerived [s, w]
  | _ => .rt .set [s, w]

/-- `$.get(s)`. -/
def getJ (s : J) : J := .rt .get [s]

/-- The expression of the signal of a state variable or field with the initial argument `v`. -/
def signalJ (r : Rune) (v : J) : J :=
  match r with
  | .state => .rt .source [.rt .proxy [v]]
  | .stateRaw => .rt .source [v]
  | _ => v

/-- `() => body`. -/
def thunk (body : List J) : J := .func thunkInfo [] body noSpan

/-- `this.#x`. -/
def thisPriv (x : String) : J := .member (.this noSpan) (.privateName x) [] false noSpan

/-- `get x() { return $.get(this.#x) }`, `set x(v) { $.set(this.#x, v) }`. -/
def accessorJ (x : String) (k : Kind) : List J :=
  [.method .get false (.name x) [] (.func methodInfo [] [getJ (thisPriv (slot x))] noSpan) noSpan,
   .method .set false (.name x) [] (.func methodInfo [.ident "v" noSpan] [writeJ k (thisPriv (slot x)) (.ident "v" noSpan)] noSpan)
     noSpan]

/-- The members for the public state fields that a constructor declares: accessors, and `#x;`. -/
def slotsJ : List (Key × Rune) → List J
  | [] => []
  | (k, r) :: ks => (match publicOf k with
    | some x => accessorJ x (kindOf r) ++ [.field false (.privateName (slot x)) [] [] false noSpan]
    | none => []) ++ slotsJ ks

/-- The property of `o` with the key of a property of a pattern. -/
def propOf (o : J) (k : Key) (ke : List J) : J := .member o (patKey k) ke false noSpan

/-- A call of the rune `r` at `sp` with the compiled arguments `args`; `inner` is the array of the inspected values of
  `$inspect(...).with(f)`. -/
def compRune (κ : Info) (r : Rune) (sp : Span) (args : List J) (inner : J) : J :=
  let last : J := .seq args sp
  match r with
  | .state | .stateRaw => last
  | .derived =>
    if κ.suspends sp then .await (.rt .asyncDerived [.func asyncThunkInfo [] [last] noSpan]) noSpan
    else .rt .derived [thunk [last]]
  | .derivedBy => .rt .derived [last]
  | .effect => if κ.server then .undef else .rt .effect [last]
  | .effectPre => if κ.server then .undef else .rt .effectPre [last]
  | .effectRoot => if κ.server then .rt .noRoot [] else .rt .effectRoot [last]
  | .effectTracking => .rt .tracking []
  | .effectPending => .rt .pending []
  | .stateSnapshot => .rt (.snapshot (κ.dev && !κ.ignored sp)) [last]
  | .stateEager => if κ.server then last else .rt .eager [thunk [last]]
  | .inspect =>
    if κ.dev then
      if κ.server then .rt (.inspectServer false) [.array args noSpan] else .rt .inspect [thunk [.array args noSpan]]
    else .undef
  | .inspectWith =>
    if κ.dev then
      if κ.server then .rt (.inspectServer true) [last, inner] else .rt .inspectWith [thunk [inner], thunk [last]]
    else .undef
  | .inspectTrace => if κ.devClient then .rt .trace [thunk [last]] else .undef
  | _ => .undef

mutual

/-- The compilation of a node. -/
def comp (κ : Info) (m : CM) : J → J
  | .ident x sp =>
    match m with
    | .decl => .ident x sp
    | .stateD raw => .tgt false [] .undef (.init x (signalJ (if raw then .stateRaw else .state) (.arg 0)))
    | _ => match κ.kind x sp with
      | .plain => .ident x sp
      | k => .tgt false [] (getJ (.ident x sp)) (writeJ k (.ident x sp) (.arg 0))
  | .lit l sp => .lit l sp
  | .this sp => .this sp
  | .newTarget sp => .newTarget sp
  | .template qs es sp => .template qs (compL κ .norm es) sp
  | .tagged t qs es tsp sp => .tagged (comp κ .norm t) qs (compL κ .norm es) tsp sp
  | .array es sp => .array (compL κ .norm es) sp
  | .hole sp => .hole sp
  | .spread e sp => .spread (comp κ .norm e) sp
  | .object ps sp => .object (compL κ .norm ps) sp
  | .prop kind k ke v anon sp => .prop kind k (compL κ .norm ke) (comp κ .norm v) anon sp
  | .func fi ps b sp => .func fi (compL κ .decl ps) (compL κ .norm b) sp
  | .cls d i inf s ms sp => .cls d i inf (compL κ .norm s) (compL κ (.member (ctorNames κ ms)) ms) sp
  | .field st k ke v anon sp =>
    if repeats m.pre st k ke v then .group []
    else match if st then none else initRune κ v with
      | some r => .group ((match publicOf k with | some x => accessorJ x (kindOf r) | none => []) ++
          [.field false (.privateName (storeOf k)) [] [signalJ r (.seq (compL κ .norm v) noSpan)] false noSpan])
      | none => .field st k (compL κ .norm ke) (compL κ .norm v) anon sp
  | .method kind st k ke f sp =>
    .group (slotsJ (ctorFields κ (.method kind st k ke f noSpan)) ++ [.method kind st k (compL κ .norm ke) (comp κ .norm f) sp])
  | .staticBlock b sp => .staticBlock (compL κ .norm b) sp
  | .unary o e sp => .unary o (comp κ .norm e) sp
  | .update inc pre t sp => .update inc pre (comp κ .norm t) sp
  | .binary o a b sp =>
    if κ.checksEq o then .rt (.equals o) [comp κ .norm a, comp κ .norm b] else .binary o (comp κ .norm a) (comp κ .norm b) sp
  | .logical o a b sp => .logical o (comp κ .norm a) (comp κ .norm b) sp
  | .privIn x e nsp sp => .privIn x (comp κ .norm e) nsp sp
  | .assign o ck t v sp =>
    match ctorField κ o t v with
    | some (k, r) => .assign .eq false (thisPriv (storeOf k)) (signalJ r (comp κ .norm v)) sp
    | none =>
      let ck := ck || κ.used sp
      match o with
      | .logic o =>
        if alwaysPut κ t then .assign .eq ck (comp κ .norm t) (.logical o (comp κ .norm t) (comp κ .norm v) sp) sp
        else .assign (.logic o) ck (comp κ .norm t) (comp κ .norm v) sp
      | o => .assign o ck (comp κ .norm t) (comp κ .norm v) sp
  | .cond c a b sp => .cond (comp κ .norm c) (comp κ .norm a) (comp κ .norm b) sp
  | .call f as o sp =>
    match m with
    | .inspected => .array (compL κ .norm as) sp
    | _ => match runeOf κ f with
      | some r => compRune κ r sp (compL κ .norm as) (comp κ .inspected f)
      | none => match loggedOf κ f with
        | some p => .callVia p (comp κ .norm f) (compL κ .norm as) o
        | none => .call (comp κ .norm f) (compL κ .norm as) o sp
  | .new f as sp => .new (comp κ .norm f) (compL κ .norm as) sp
  | .superCall as ssp sp => .superCall (compL κ .norm as) ssp sp
  | .member o k ke opt sp =>
    match m with
    | .inspected => if isCall o then comp κ .inspected o else .undef
    | _ => match k with
      | .privateName x => match κ.priv sp with
        | .plain => .member (comp κ .norm o) k (compL κ .norm ke) opt sp
        | kind => .tgt opt [comp κ .norm o] (getJ (.member (.arg 0) (.privateName x) [] false noSpan))
            (writeJ kind (.member (.arg 1) (.privateName x) [] false noSpan) (.arg 0))
      | k => .member (comp κ .norm o) k (compL κ .norm ke) opt sp
  | .superMember k ke ssp sp => .superMember k (compL κ .norm ke) ssp sp
  | .chain e sp => .chain (comp κ .norm e) sp
  | .seq es sp => .seq (compL κ .norm es) sp
  | .yield d e sp => .yield d (compL κ .norm e) sp
  | .await e sp =>
    if κ.suspends sp then .rt .restore [.await (.rt .save [comp κ .norm e]) sp]
    else if κ.tracks sp then .rt .resumed [.await (.rt .tracked [comp κ .norm e]) sp] else .await (comp κ .norm e) sp
  | .importCall as sp => .importCall (compL κ .norm as) sp
  | .importMeta sp => .importMeta sp
  | .objPat ps sp => .objPat (compL κ m ps) sp
  | .arrPat es sp => .arrPat (compL κ m es) sp
  | .patProp k ke t sp => .patProp k (compL κ .norm ke) (comp κ m t) sp
  | .defVal t v sp => .defVal (comp κ m t) (comp κ .norm v) sp
  | .rest t sp => .rest (comp κ m t) sp
  | .expr e sp => .expr (comp κ .norm e) sp
  | .varDecl k ds sp => .varDecl k (compL κ .norm ds) sp
  | .declarator k t i sp =>
    match initRune κ i with
    | none => .declarator k (comp κ .decl t) (compL κ .norm i) sp
    | some .state => .declare (boundOf t) (.declarator .let_ (comp κ (.stateD false) t) (compL κ .norm i) sp)
    | some .stateRaw => .declare (boundOf t) (.declarator .let_ (comp κ (.stateD true) t) (compL κ .norm i) sp)
    | some _ => .declare (boundOf t) (compD κ t (.seq (compL κ .norm i) sp))
  | .block b sp => .block (compL κ .norm b) sp
  | .ifS c a b sp => .ifS (comp κ .norm c) (comp κ .norm a) (compL κ .norm b) sp
  | .forS i t u b sp => .forS (compL κ .norm i) (compL κ .norm t) (compL κ .norm u) (comp κ .norm b) sp
  | .forIn h l r b sp => .forIn h (comp κ (if h.isSome then .decl else .norm) l) (comp κ .norm r) (comp κ .norm b) sp
  | .forOf a h l r b sp => .forOf a h (comp κ (if h.isSome then .decl else .norm) l)
      (if a && κ.tracks sp then .rt .trackedIter [comp κ .norm r] else comp κ .norm r) (comp κ .norm b) sp
  | .whileS c b sp => .whileS (comp κ .norm c) (comp κ .norm b) sp
  | .doWhile b c sp => .doWhile (comp κ .norm b) (comp κ .norm c) sp
  | .ret e sp => .ret (compL κ .norm e) sp
  | .brk l sp => .brk l sp
  | .cont l sp => .cont l sp
  | .throw e sp => .throw (comp κ .norm e) sp
  | .tryS b bsp c p h csp hf f fsp sp =>
    .tryS (compL κ .norm b) bsp c (compL κ .decl p) (compL κ .norm h) csp hf (compL κ .norm f) fsp sp
  | .switch d cs sp => .switch (comp κ .norm d) (compL κ .norm cs) sp
  | .case t b sp => .case (compL κ .norm t) (compL κ .norm b) sp
  | .labeled l b sp => .labeled l (comp κ .norm b) sp
  | .empty sp => .empty sp
  | .debugger sp => .debugger sp
  -- a source text has no generated forms; they are kept, with their parts compiled
  | .rt o as => .rt o (compL κ .norm as)
  | .callVia p f as o => .callVia p (comp κ .norm f) (compL κ .norm as) o
  | .undef => .undef
  | .tgt o b g s => .tgt o (compL κ .norm b) (comp κ .norm g) (comp κ .norm s)
  | .arg i => .arg i
  | .init x e => .init x (comp κ .norm e)
  | .letv x e b => .letv x (comp κ .norm e) (comp κ .norm b)
  | .orElse a b => .orElse (comp κ .norm a) (comp κ .norm b)
  | .restOf e ps => .restOf (comp κ .norm e) (compL κ .norm ps)
  | .declare xs b => .declare xs (comp κ .norm b)
  | .group ms => .group (compL κ m ms)

/-- The compilation of a list of nodes. -/
def compL (κ : Info) (m : CM) : List J → List J
  | [] => []
  | e :: es => comp κ m e :: compL κ m es

/-- The declaration of the names of the pattern of a derived declarator (sec-desugarderiveddestructuring), where `d` is the
  expression of the derived to which the pattern is applied: an expression that initializes each name with a derived. -/
def compD (κ : Info) : J → J → J
  | .ident x _, d => .init x d
  | .objPat ps _, d => .letv "%s" d (.seq (compDP κ (compL κ .norm ps) ps) noSpan)
  | .arrPat es _, d => .letv "%s" d (.letv "%l"
      (.rt .derived [thunk [.rt (.toList es.length (es.any isRest)) [getJ (.ident "%s" noSpan)]]]) (.seq (compDE κ 0 es) noSpan))
  | .rest t _, d => compD κ t d
  | _, d => d

/-- An element of a pattern of a derived declarator, where `sel` is the expression of the value to which it is
  applied. -/
def compEl (κ : Info) : J → J → J
  | .defVal t v _, sel => compD κ t (.rt .derived [thunk [.orElse sel (comp κ .norm v)]])
  | .patProp k ke t _, sel =>
    if isDef t then compEl κ t (propOf sel k (compL κ .norm ke))
    else compD κ t (.rt .derived [thunk [propOf sel k (compL κ .norm ke)]])
  | _, _ => .undef

/-- The properties of an object pattern; `ps'` are all of them, compiled, for the keys that a rest element excludes. -/
def compDP (κ : Info) (ps' : List J) : List J → List J
  | [] => []
  | p :: ps => (if isRest p then compD κ p (.rt .derived [thunk [.restOf (getJ (.ident "%s" noSpan)) ps']])
      else compEl κ p (getJ (.ident "%s" noSpan))) :: compDP κ ps' ps

/-- The elements of an array pattern, from the index `i` on. -/
def compDE (κ : Info) (i : Nat) : List J → List J
  | [] => []
  | e :: es => (if isHole e then .undef
      else
        let sel : J := .rt (if isRest e then .slice i else .item i) [getJ (.ident "%l" noSpan)]
        if isDef e then compEl κ e sel else compD κ e (.rt .derived [thunk [sel]])) :: compDE κ (i + 1) es

end

end SvelteRender.Pkg00Front21
