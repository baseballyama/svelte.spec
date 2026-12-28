/-
  Annex D.5 (SvelteStatic), work package 00-front-17, part 2: the runtime errors that Clauses 8 to 16
  require (conformance.runtime.error, conformance.runtime.error-code). See `Pkg00Front17State.lean`.
-/
import SvelteStatic.Pkg00Front17State
import SvelteAsync.Pkg08Async08Thm
import SvelteAsync.Pkg08Async08Derived
import SvelteAsync.Pkg08Async04Eval
import SvelteAsync.ExtSignal
import SvelteAsync.Pkg08Async05Main
import SvelteAsync.Pkg16SpecialElements13Reqs
import SvelteSSR.Pkg08Async09Calls
import SvelteSSR.Pkg08Async09World
import SvelteSSR.Pkg15Components11Server
import SvelteSSR.Pkg16SpecialElements10Server
import SvelteSSR.Pkg16SpecialElements14Server
import SvelteRender.Pkg09ControlFlow05Blocks
import SvelteRender.Pkg10TemplateTags08Reqs
import SvelteRender.Pkg11Bindings05Value
import SvelteRender.Pkg15Components06Create
import SvelteRender.Pkg15Components07Reqs
import SvelteRender.Pkg16SpecialElements09Reqs

set_option autoImplicit true

namespace SvelteStatic.Pkg00Front17

open SvelteCore SvelteRender SvelteAsync SvelteSSR

/-! ## Reading the code from the results of the models -/

/-- The errors of the model of the component context in async mode. -/
def ofAsync {V : Type} : Pkg08Async08.Er V → Option String
  | .orphan => some "async_derived_orphan"
  | .setCtx => some "set_context_after_init"
  | .outside => some "lifecycle_outside_component"
  | .user _ => none

def ofRun {V : Type} : Pkg08Async08.Out V → Option String
  | .err e => ofAsync e
  | _ => none

/-- An error that the runtime reports for the component `a`, because it is thrown after an `await`. -/
def ofReport {V : Type} (a : Nat) : Pkg08Async08.Ent V → Option String
  | .report b e => if b = a then ofAsync e else none
  | _ => none

/-- A model whose exceptions are the codes. -/
def ofStr {α : Type} : Except String α → Option String := ofExcept some

def ofFork {V : Type} : SvelteAsync.Full.Pkg08Async05.Err V → Option String
  | .timing => some "fork_timing"
  | .discarded => some "fork_discarded"
  | .user _ => none

/-- The state of the promise that `commit()` returned. -/
def ofProm {V : Type} : SvelteAsync.Full.Pkg08Async05.PSta V → Option String
  | .rejected e => ofFork e
  | _ => none

/-- The exceptions of the interface of the server renderer. -/
def ofExc {E : Type} : Api.Exc E → Option String
  | .svelte c => some c
  | .user _ => none

/-- The exceptions of the rendering models: a JavaScript value, whose code `code` reads. -/
def ofJs {V : Type} (code : V → Option String) : SvelteRender.Err V → Option String
  | .js v => code v
  | .model _ => none

/-- The property `code` of an error object of the model of `Tiny.TV`. -/
def ofTV : Tiny.TV → Option String
  | .obj l => match l.lookup "code" with
    | some (.str c) => some c
    | _ => none
  | _ => none

def ofBind : Pkg11Bindings05.Err → Option String
  | .checkbox => some "bind_invalid_checkbox_value"
  | _ => none

/-- The outcome of an operation on the component context. -/
def ofCtx : Pkg15Components06.Out → Option String
  | .err c => some c
  | _ => none

/-- The outcome of the operation labelled `l` in the log. -/
def ofEntry (l : Nat) : Nat × Pkg15Components06.Out → Option String
  | (l', o) => if l' = l then ofCtx o else none

/-- What the evaluation of server content ends with. -/
def ofNow {V : Type} (code : V → Option String) : Pkg16SpecialElements14.Res V → Option String
  | .now e => code e
  | _ => none

/-- `String(e)`, `-e`, `o[e]`, an operator that converts `e`, or a text of `e`: the expressions that convert
    the value of `e` to a primitive (snippet.value.stringify). -/
inductive Converted (O : Pkg10TemplateTags06.Ops Tiny.TV) (σ : List Tiny.TV) (E : Pkg10TemplateTags08.Env Tiny.TV)
    (c : Pkg10TemplateTags08.Cfg) (e : Tiny.TE) : Tiny.TE → Prop
  | string : Converted O σ E c e (.call (.var "String") [e])
  | minus : Converted O σ E c e (.un "-" e)
  | key (o v) (h : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c o)).2 = .ok v) :
      Converted O σ E c e (.idx o e)
  | left (op a v p) (ho : Pkg10TemplateTags08.Converts op)
      (h : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c a)).2 = .ok v)
      (hp : Pkg10TemplateTags08.prim c v = .ok p) : Converted O σ E c e (.bin op a e)
  | right (op a v p) (ho : Pkg10TemplateTags08.Converts op)
      (h : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c a)).2 = .ok v)
      (hp : Pkg10TemplateTags08.prim c v = .ok p) : Converted O σ E c e (.bin op e a)

/-! ## The errors -/

inductive RaisesB : String → String → Way → Option String → Prop
  /-- async.derived.orphan -/
  | asyncOrphan {V : Type} [DecidableEq V] [Inhabited V] (own : Nat) {code : Pkg08Async08.Code V}
      (hc : Pkg08Async08.ReachesDer code) (kd pos) (w : Pkg08Async08.W V) (hk : kd ≠ .script)
      (hr : w.amb.run = false) :
      RaisesB "async.derived.orphan" "async_derived_orphan" .thrown
        (ofRun (Pkg08Async08.exec false own kd pos code w).2)
  /-- async.script.set-context, context.set.after-init: in the calling code. -/
  | setContext {V : Type} [DecidableEq V] [Inhabited V] (q) (srv : Bool) (own c : Nat) {code : Pkg08Async08.Code V}
      (hq : q = "async.script.set-context" ∨ q = "context.set.after-init")
      (hc : Pkg08Async08.ReachesSet code) (kd pos) (w : Pkg08Async08.W V) (ha : w.amb.comp = some c)
      (hi : ∀ a, (w.comps a).made = true → (w.comps a).inited = true) (hm : (w.comps c).made = true) :
      RaisesB q "set_context_after_init" .thrown (ofRun (Pkg08Async08.exec srv own kd pos code w).2)
  /-- async.script.set-context: the rest of the script has no caller, so the error is reported. -/
  | setContextReported {V : Type} [DecidableEq V] [Inhabited V] {P : Pkg08Async08.Prog V} {src : Nat → V}
      {w : Pkg08Async08.W V} (hw : Pkg08Async08.Reach P src w) {n : Nat} {t : Pkg08Async08.Thread V} {g r}
      (ht : w.threads[n]? = some t) (hk : t.kind = .script) (hf : t.frames = [g])
      (hd : (w.comps t.own).dead = false) (hr : w.result t.wait = some (.ok r)) (hs : Pkg08Async08.ReachesSet (g r)) :
      RaisesB "async.script.set-context" "set_context_after_init" .reported
        ((Pkg08Async08.step P w (.resume n)).log.getLast?.bind (ofReport t.own))
  /-- context.set.after-init: in a derived, an effect, or after an `await`. -/
  | setAfterInit {cfg : Pkg15Components07.Cfg} (ha : cfg.async = true) {s : Pkg15Components07.St}
      (hr : Pkg15Components07.Reach cfg s) {l : Nat} {kv vv : Pkg15Components06.Lit} {e k}
      (hc : s.code = .stmt (.set l kv vv) e :: k) {c : Nat}
      (hw : (∃ r, Pkg15Components07.act s.code = some (.react r) ∧ Pkg15Components07.plain s.code = true ∧
        s.x.cur = some c) ∨ Pkg15Components07.act s.code = some (.resumed c)) :
      RaisesB "context.set.after-init" "set_context_after_init" .thrown
        ((Pkg15Components07.step cfg s).log[s.log.length]?.bind (ofEntry l))
  /-- async.script.function-context-lost: an effect created after the `await` of a function. -/
  | contextLost {V : Type} {dev : Bool} {p : SvelteAsync.Full.Pkg08Async04.EP V} {e : SvelteAsync.Full.Pkg08Async04.E V}
      (hr : SvelteAsync.Full.Pkg08Async04.Runs dev p e) {t2 t1 : SvelteAsync.Full.Pkg08Async04.Trace V} {i : Nat} {r}
      (ht : e.tr = t2 ++ (i, .use .effect r) :: t1) (hi : i ≠ 0) {m x} (hm : (i, .aw m x) ∈ t1) :
      RaisesB "async.script.function-context-lost" "effect_orphan" .thrown (ofStr r)
  /-- async.abort.outside-reaction -/
  | abortOutside {V : Type} [DecidableEq V] [Inhabited V] (aw : V) (p : SvelteAsync.Full.EProg V) (sync own : Bool)
      (hc : p.Calls aw) :
      RaisesB "async.abort.outside-reaction" "get_abort_signal_outside_reaction" .thrown (ofStr (p.run aw none sync own))
  /-- async.abort.after-await -/
  | abortAfter {V : Type} {dev : Bool} {p : SvelteAsync.Full.Pkg08Async04.EP V} {e : SvelteAsync.Full.Pkg08Async04.E V}
      (hr : SvelteAsync.Full.Pkg08Async04.Runs dev p e) {t2 t1 : SvelteAsync.Full.Pkg08Async04.Trace V} {i : Nat} {r}
      (ht : e.tr = t2 ++ (i, .sig r) :: t1) (ha : SvelteAsync.Full.Pkg08Async04.OwnAwait t1)
      (hi : i = 0 ∨ SvelteAsync.Full.Pkg08Async04.Tracked t1 i) :
      RaisesB "async.abort.after-await" "get_abort_signal_after_await" .thrown (ofStr r)
  /-- async.fork.commit-discarded: `commit` is an async function, so its promise rejects. -/
  | commitDiscarded {V : Type} [DecidableEq V] [Inhabited V] {R : Type} {P : SvelteAsync.Full.Pkg08Async03.Comp V}
      (hP : P.WF) {J : SvelteAsync.Full.Row08.ErrO R} {w : SvelteAsync.Full.Pkg08Async05.World V R}
      (hw : SvelteAsync.Full.Pkg08Async05.WReach P J w) {n : Nat} {o} (ho : w.obj n = some o) (hd : o.sta = .discarded) :
      RaisesB "async.fork.commit-discarded" "fork_discarded" .thrown
        ((SvelteAsync.Full.Pkg08Async05.commitW P J w n).proms[w.proms.length]?.bind fun x => ofProm x.2)
  /-- async.fork.timing -/
  | forkTiming {V : Type} [DecidableEq V] [Inhabited V] {R : Type} (P : SvelteAsync.Full.Pkg08Async03.Comp V)
      (J : SvelteAsync.Full.Row08.ErrO R) (w : SvelteAsync.Full.Pkg08Async05.World V R) (fn) :
      RaisesB "async.fork.timing" "fork_timing" .thrown
        (ofExcept ofFork (SvelteAsync.Full.Pkg08Async05.forkW P J true w fn).2)
  /-- async.fork.server, component.mount.server: an expression that reaches the call. -/
  | unavailable {V : Type} (q) {H : Pkg08Async09.Host V} (code : V → Option String)
      (hH : ∀ c, code (H.err c) = some c) {σ : Pkg08Async09.Store V} {s : Nat} {ρ : Nat → V} {f : Pkg08Async09.Fn}
      (hf : q = "async.fork.server" ∧ f = .fork ∨
        q = "component.mount.server" ∧ (f = .mount ∨ f = .hydrate ∨ f = .unmount))
      {e : Pkg08Async09.Expr V} (hc : Pkg08Async09.Calls H σ s ρ f e) :
      RaisesB q "lifecycle_function_unavailable" .thrown
        (((Pkg08Async09.evalE H s ρ e).out H σ).bind (ofExcept code))
  /-- async.ssr.sync-invalid: a read of the object of a synchronous rendering. -/
  | syncInvalid {V : Type} (H : Pkg08Async09.Host V) (is : List (Pkg08Async09.In V)) {i : Nat} {rd}
      (hr : (Pkg08Async09.run H is).rds[i]? = some rd) (hm : rd.mode = .sync)
      (h : Pkg08Async09.Reaches H i rd.tf (some (H.err "await_invalid")) rd.t (Pkg08Async09.env0 H)) :
      RaisesB "async.ssr.sync-invalid" "await_invalid" .thrown (rd.res.bind (ofExcept ofExc))
  /-- each.key.duplicate: when the block is created. -/
  | duplicate {V : Type} (P : Prog) (C : RCtx V) (g : Nat) (callM) (p : List Nat) (sc : Scope V) (coll : Js) (ctx idx)
      (body fb : List RNode) {xs : List V} {S : Nat → Scope V} (k : Js) (key : Nat → V) (code : V → Option String)
      (hC : code C.duplicateKey = some "each_key_duplicate") (he : Pkg09ControlFlow05.Elements C sc coll ctx idx xs S)
      (hk : ∀ i, i < xs.length → C.eval (S i) k = .ok (key i))
      (hd : ∃ i j, i < j ∧ j < xs.length ∧ C.sameValueZero (key i) (key j) = true) :
      RaisesB "each.key.duplicate" "each_key_duplicate" .thrown
        (ofExcept (ofJs code) (mNode P C g callM p sc (.each coll ctx idx (some k) body fb)))
  /-- each.key.duplicate: when the block is updated. -/
  | duplicateUpdate {V : Type} (P : Prog) (C : RCtx V) (g : Nat) (callM callU) (p : List Nat) (sc : Scope V) (coll : Js)
      (ctx idx) (body fb : List RNode) (items fbI fbOn) {xs : List V} {S : Nat → Scope V} (k : Js) (key : Nat → V)
      (code : V → Option String) (hC : code C.duplicateKey = some "each_key_duplicate")
      (he : Pkg09ControlFlow05.Elements C sc coll ctx idx xs S) (hk : ∀ i, i < xs.length → C.eval (S i) k = .ok (key i))
      (hd : ∃ i j, i < j ∧ j < xs.length ∧ C.sameValueZero (key i) (key j) = true) :
      RaisesB "each.key.duplicate" "each_key_duplicate" .thrown
        (ofExcept (ofJs code) (uNode P C g callM callU p sc (.each coll ctx idx (some k) body fb) (.each items fbOn fbI)))
  /-- each.key.volatile: when the block is created. -/
  | volatile {V H : Type} (O : JsOracle V H) (E : SvelteRender.Env V H) (P : Prog) (g : Nat) (callM) (p : List Nat) (sc : Scope V)
      (coll : Js) (ctx idx) (body fb : List RNode) {xs : List V} {S : Nat → Scope V} (k : Js) (a b : Nat → V) (i : Nat)
      (code : V → Option String) (hC : ∀ c, code (O.intrinsic c) = some c)
      (he : Pkg09ControlFlow05.Elements (Pkg09ControlFlow05.devCtx O E) sc coll ctx idx xs S) (hi : i < xs.length)
      (hk : ∀ j, j ≤ i → Pkg09ControlFlow05.keyTwice O E k (S j) = .ok (a j, b j))
      (hd : O.isStrictlyEqual (a i) (b i) = false) :
      RaisesB "each.key.volatile" "each_key_volatile" .thrown
        (ofExcept (ofJs code) (mNode P (Pkg09ControlFlow05.devCtx O E) g callM p sc
          (.each coll ctx idx (some (Pkg09ControlFlow05.markKey k)) body fb)))
  /-- each.key.volatile: when the block is updated. -/
  | volatileUpdate {V H : Type} (O : JsOracle V H) (E : SvelteRender.Env V H) (P : Prog) (g : Nat) (callM callU) (p : List Nat)
      (sc : Scope V) (coll : Js) (ctx idx) (body fb : List RNode) (items fbI fbOn) {xs : List V} {S : Nat → Scope V}
      (k : Js) (a b : Nat → V) (i : Nat) (code : V → Option String) (hC : ∀ c, code (O.intrinsic c) = some c)
      (he : Pkg09ControlFlow05.Elements (Pkg09ControlFlow05.devCtx O E) sc coll ctx idx xs S) (hi : i < xs.length)
      (hk : ∀ j, j ≤ i → Pkg09ControlFlow05.keyTwice O E k (S j) = .ok (a j, b j))
      (hd : O.isStrictlyEqual (a i) (b i) = false) :
      RaisesB "each.key.volatile" "each_key_volatile" .thrown
        (ofExcept (ofJs code) (uNode P (Pkg09ControlFlow05.devCtx O E) g callM callU p sc
          (.each coll ctx idx (some (Pkg09ControlFlow05.markKey k)) body fb) (.each items fbOn fbI)))
  /-- snippet.value.direct-call -/
  | directCall (O : Pkg10TemplateTags06.Ops Tiny.TV) (σ : List Tiny.TV) (E : Pkg10TemplateTags08.Env Tiny.TV)
      {c : Pkg10TemplateTags08.Cfg} (hd : c.dev = true) {f : Tiny.TE} (hf : ¬ Pkg10TemplateTags08.Operator f)
      {args : List Tiny.TE} {n : Nat} {vs : List Tiny.TV}
      (h1 : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c f)).2 = .ok (.host n))
      (h2 : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalL c args)).2 = .ok vs)
      (h3 : ¬ Pkg10TemplateTags08.FromTag c.side (vs.map Pkg10TemplateTags08.argOf)) :
      RaisesB "snippet.value.direct-call" "invalid_snippet_arguments" .thrown
        (ofExcept ofTV (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c (.call f args))).2)
  /-- snippet.value.stringify: in an expression. -/
  | stringify (O : Pkg10TemplateTags06.Ops Tiny.TV) (σ : List Tiny.TV) (E : Pkg10TemplateTags08.Env Tiny.TV)
      {c : Pkg10TemplateTags08.Cfg} (hd : c.dev = true) {e x : Tiny.TE} {n : Nat}
      (he : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c e)).2 = .ok (.host n))
      (hx : Converted O σ E c e x) :
      RaisesB "snippet.value.stringify" "snippet_without_render_tag" .thrown
        (ofExcept ofTV (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c x)).2)
  /-- snippet.value.stringify: in an expression tag. -/
  | stringifyText (O : Pkg10TemplateTags06.Ops Tiny.TV) (σ : List Tiny.TV) (E : Pkg10TemplateTags08.Env Tiny.TV)
      {c : Pkg10TemplateTags08.Cfg} (hd : c.dev = true) {e : Tiny.TE} {n : Nat}
      (he : (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.evalS c e)).2 = .ok (.host n)) :
      RaisesB "snippet.value.stringify" "snippet_without_render_tag" .thrown
        (ofExcept ofTV (Pkg10TemplateTags06.eval O σ E (Pkg10TemplateTags08.textRd c e)).2)
  /-- snippet.props.invalid-default: on the client. -/
  | invalidDefault {c : Pkg10TemplateTags08.Cfg} {nr opt : Bool} {f : Tiny.TE} {args : List Tiny.TE}
      {E : Pkg10TemplateTags08.Env Tiny.TV} (n : Nat) (st : Pkg10TemplateTags06.St Tiny.TV)
      (h : (Pkg10TemplateTags06.eval Pkg10TemplateTags06.Cmd.ops st.toHp.cells E (Pkg10TemplateTags08.evalS c f)).2 =
        .ok Pkg10TemplateTags08.invalidDefault) :
      RaisesB "snippet.props.invalid-default" "invalid_default_snippet" .thrown
        (ofExcept (ofJs ofTV) (Pkg10TemplateTags06.mN Pkg10TemplateTags06.Cmd.ops (n + 1) E
          (Pkg10TemplateTags08.renderNd c nr opt f args) st))
  /-- snippet.props.invalid-default: on the server. -/
  | invalidDefaultServer {c : Pkg10TemplateTags08.Cfg} {nr opt : Bool} {f : Tiny.TE} {args : List Tiny.TE}
      {E : Pkg10TemplateTags08.Env Tiny.TV} (n : Nat) (st : Pkg10TemplateTags06.St Tiny.TV)
      (h : (Pkg10TemplateTags06.eval Pkg10TemplateTags06.Cmd.ops st.toHp.cells E (Pkg10TemplateTags08.evalS c f)).2 =
        .ok Pkg10TemplateTags08.invalidDefault) :
      RaisesB "snippet.props.invalid-default" "invalid_default_snippet" .thrown
        (ofExcept (ofJs ofTV) (Pkg10TemplateTags06.sN Pkg10TemplateTags06.Cmd.ops (n + 1) E
          (Pkg10TemplateTags08.renderNd c nr opt f args) st.toHp))
  /-- render.nullish: the callee is not an identifier that resolves to a non-reactive binding. -/
  | nullish {c : Pkg10TemplateTags08.Cfg} {f : Tiny.TE} {args : List Tiny.TE} {E : Pkg10TemplateTags08.Env Tiny.TV}
      (hs : c.side = .client) (hd : c.dev = true) (n : Nat) (st : Pkg10TemplateTags06.St Tiny.TV) {v : Tiny.TV}
      (h : (Pkg10TemplateTags06.eval Pkg10TemplateTags06.Cmd.ops st.toHp.cells E (Pkg10TemplateTags08.evalS c f)).2 = .ok v)
      (hv : Pkg10TemplateTags08.nullish v = true) :
      RaisesB "render.nullish" "invalid_snippet" .thrown
        (ofExcept (ofJs ofTV) (Pkg10TemplateTags06.mN Pkg10TemplateTags06.Cmd.ops (n + 1) E
          (Pkg10TemplateTags08.renderNd c false false f args) st))
  /-- bind.value.checkbox: when the binding sets the element. -/
  | checkbox {V : Type} (J : Pkg11Bindings05.JsOps V) (H : Pkg11Bindings05.Host V) (v : V) (e : Pkg11Bindings05.El V)
      (ht : e.type = "checkbox") :
      RaisesB "bind.value.checkbox" "bind_invalid_checkbox_value" .thrown
        (ofExcept ofBind (Pkg11Bindings05.valueEffect J H true v e))
  /-- bind.value.checkbox: when the element became a checkbox, its event listener throws. -/
  | checkboxEvent {V : Type} (E : Pkg11Bindings05.Env V) (i : Nat) (p : Pkg11Bindings05.Page V)
      (hk : (E.ctl i).kind = .value) (hd : E.dev = true) (ht : (p.els i).type = "checkbox") :
      RaisesB "bind.value.checkbox" "bind_invalid_checkbox_value" .reported
        ((Pkg11Bindings05.listener E i p).rejected[p.rejected.length]?.bind ofBind)
  /-- context.outside: `setContext`, `getContext`, `hasContext`, `getAllContexts`. -/
  | contextOutside {s : Pkg15Components06.St} (h : s.ctx.cur = none) (op : Pkg15Components06.Op)
      (ho : (∃ k v, op = .set k v) ∨ (∃ k, op = .get k) ∨ (∃ k, op = .has k) ∨ op = .all) :
      RaisesB "context.outside" "lifecycle_outside_component" .thrown (ofCtx (Pkg15Components06.evalOp s op).2)
  /-- context.create.missing: `f` is the getter of `createContext`, and no context of the chain has it. -/
  | missingContext (cs : List Pkg15Components06.Cmd) (f : Pkg15Components06.Arg) (K : Nat)
      (hf : Pkg15Components06.Is (Pkg15Components06.run cs) f .get K) (c : Nat)
      (hc : (Pkg15Components06.run cs).ctx.cur = some c)
      (hn : ∀ a, a ∈ Pkg15Components06.chain (Pkg15Components06.run cs).ctx.recs c →
        ∀ e, e ∈ (Pkg15Components06.run cs).ctx.setsOf a → Pkg15Components06.svz e.1 (.obj K) = false) :
      RaisesB "context.create.missing" "missing_context" .thrown
        (ofCtx (Pkg15Components06.evalOp (Pkg15Components06.run cs) (.call f [])).2)
  /-- lifecycle.outside: the code is part of no component. -/
  | lifecycleOutside {cfg : Pkg15Components07.Cfg} (hs : cfg.server = false) {s : Pkg15Components07.St}
      (hr : Pkg15Components07.Reach cfg s) {l : Nat} {h : Pkg15Components07.Hook} {fn e k}
      (hc : s.code = .stmt (.hook l h fn) e :: k) (ha : Pkg15Components07.act s.code = none) :
      RaisesB "lifecycle.outside" "lifecycle_outside_component" .thrown
        ((Pkg15Components07.step cfg s).log[s.log.length]?.bind (ofEntry l))
  /-- lifecycle.legacy-only: `beforeUpdate`, `afterUpdate` in a component in runes mode. -/
  | legacyOnly {cfg : Pkg15Components07.Cfg} (hs : cfg.server = false) {s : Pkg15Components07.St} {l : Nat}
      {h : Pkg15Components07.Hook} (hu : h.update = true) {fn e k} (hc : s.code = .stmt (.hook l h fn) e :: k) {c : Nat}
      (hx : s.x.cur = some c) (hr : s.runes[c]? = some true) :
      RaisesB "lifecycle.legacy-only" "lifecycle_legacy_only" .thrown
        ((Pkg15Components07.step cfg s).log[s.log.length]?.bind (ofEntry l))
  /-- component.mount.server: in a component, and in a callback. -/
  | mountServer (l : Nat) (f : Pkg15Components11.Fn) (c : Pkg15Components11.Code) (e : Pkg15Components11.Ex) (opt)
      (p : Pkg15Components11.Ex) (s : Pkg15Components11.St) (r)
      (hr : r = Pkg15Components11.run true (.api l f false c e opt) p s ∨
        r = Pkg15Components11.callback (.api l f false c e opt) s) :
      RaisesB "component.mount.server" "lifecycle_function_unavailable" .thrown r.1
  /-- svelte-element.invalid-this-value: on the client. -/
  | invalidThis {V : Type} {W : Pkg16SpecialElements09.World V} {cx sc ns te items kids} {v : V}
      (code : V → Option String) (hW : code W.thisErr = some "svelte_element_invalid_this_value") (hd : W.dev = true)
      (he : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none) (n : Nat) :
      RaisesB "svelte-element.invalid-this-value" "svelte_element_invalid_this_value" .thrown
        (ofExcept (ofJs code) (Pkg16SpecialElements09.stepN W cx sc (.dyn ns te items kids) none n).val)
  /-- svelte-element.invalid-this-value: on the server. -/
  | invalidThisServer {V : Type} {W : Pkg16SpecialElements09.World V} {sc ns te items kids} {v : V}
      (code : V → Option String) (hW : code W.thisErr = some "svelte_element_invalid_this_value") (hd : W.dev = true)
      (he : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none) (n : Nat) :
      RaisesB "svelte-element.invalid-this-value" "svelte_element_invalid_this_value" .thrown
        (ofExcept (ofJs code) (Pkg16SpecialElements09.srvN W sc (.dyn ns te items kids) n).val)
  /-- svelte-element.server.invalid-tag -/
  | invalidTag {V L : Type} (P : Prog) (D : Pkg16SpecialElements10.DCtx V) (M : Markers) (dev : Bool)
      (call : List String → Scope V → List RNode → R V (Pkg16SpecialElements10.Out L)) (op : List String) (sc : Scope V) {ns te as cs} {v : V}
      (code : V → Option String) (hD : ∀ c, code (D.codeErr c) = some c) (he : D.srv.eval sc te = .ok v)
      (ht : D.srv.truthy v = true) {t : String} (hg : Pkg16SpecialElements10.tagOf D dev v = .ok t)
      (hn : SvelteStatic.Unified.dashedName t.toList = false) :
      RaisesB "svelte-element.server.invalid-tag" "dynamic_element_invalid_tag" .thrown
        (ofExcept (ofJs code) (Pkg16SpecialElements10.dNode P D M dev call op sc (.dynamic ns te as cs)))
  /-- svelte-boundary.reset-onerror: the call of the reset function, with the exception as its outcome. -/
  | resetOnerror {σ V X : Type} [DecidableEq V] {Old} {cfg : Pkg16SpecialElements13.Prg σ V X}
      {P : Pkg16SpecialElements13.Pg σ V X} {t0} (code : X → Option String)
      (hX : code cfg.re = some "svelte_boundary_reset_onerror") (hg : Pkg16SpecialElements13.Good Old t0 P) {r b : Nat}
      (h1 : (r, b) ∈ P.pg.resets) (h2 : b ∈ P.pg.root.bids) (h3 : ¬ r ∈ P.pg.used) (h4 : r ∈ P.busy) :
      RaisesB "svelte-boundary.reset-onerror" "svelte_boundary_reset_onerror" .thrown ((P.reset cfg r).2.bind code)
  /-- svelte-boundary.server.transform-promise -/
  | transformPromise {X V : Type} (H : Pkg16SpecialElements14.Host X V) {b snips cs} {ρ : Nat → V} {fv}
      {f : V → Except V V} {e v : V} (code : V → Option String) (hH : ∀ c, code (H.err c) = some c)
      (h1 : (H.source ρ b.failed).2 = .ok fv) (h2 : fv ≠ .absent) (h3 : f e = .ok v) (s) (h4 : H.thn v = .promise s)
      (h5 : Pkg16SpecialElements14.bodyR H .sync (some f) b snips cs ρ = .now e) :
      RaisesB "svelte-boundary.server.transform-promise" "await_invalid" .thrown
        (ofNow code (Pkg16SpecialElements14.sem H .sync (some f) (.bnd b snips cs) ρ))

theorem log_get {α : Type} (l : List α) (x : α) : (l ++ [x])[l.length]? = some x := by simp

/-- conformance.runtime.error, conformance.runtime.error-code, Clauses 8 to 16. -/
theorem RaisesB.code {q c : String} {w : Way} {r : Option String} (h : RaisesB q c w r) : r = some c := by
  cases h
  case asyncOrphan own _ hc kd pos w hk hr => rw [(Pkg08Async08.exec_orphan own hc kd pos w hk hr).1]; rfl
  case setContext srv own c _ hc kd pos w ha hi hm hq =>
    rw [(Pkg08Async08.set_context_throws srv own c hc kd pos w ha hi hm).1]; rfl
  case setContextReported hw _ _ _ _ ht hk hf hd hr hs =>
    obtain ⟨l, e, _⟩ := Pkg08Async08.set_context_reported hw ht hk hf hd hr hs
    rw [e]; simp [ofReport, ofAsync]
  case setAfterInit ha _ hr _ _ _ _ _ hc _ hw =>
    rw [(Pkg15Components07.set_after_init ha hr hc hw).1, log_get]; simp [ofEntry, ofCtx]
  case contextLost hr _ _ _ _ ht hi _ _ hm =>
    rw [SvelteAsync.Full.Pkg08Async04.function_context_lost hr ht hi hm]; rfl
  case abortOutside aw p sync own hc =>
    rw [(SvelteAsync.Full.ext_get_abort_signal_outside aw p sync own).1 hc]; rfl
  case abortAfter hr _ _ _ _ ht ha hi => rw [SvelteAsync.Full.Pkg08Async04.abort_after_await hr ht ha hi]; rfl
  case commitDiscarded hP _ _ hw _ _ ho hd =>
    rw [SvelteAsync.Full.Pkg08Async05.commit_discarded hP hw ho hd]; simp [ofProm, ofFork]
  case forkTiming P J w fn => rw [(SvelteAsync.Full.Pkg08Async05.fork_timing (P := P) (J := J) w fn).1]; rfl
  case unavailable code hH _ _ _ f _ hc hf =>
    have hu : f.unavailable = true := by rcases hf with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> rfl
    rw [Pkg08Async09.calls_throws hu hc]; simp [ofExcept, hH]
  case syncInvalid H is _ _ hr hm h => rw [(Pkg08Async09.read_invalid H is hr hm).2 h]; rfl
  case duplicate P C g callM p sc coll ctx idx body fb _ _ k key code hC he hk hd =>
    rw [((Pkg09ControlFlow05.each_key_duplicate P C g callM (fun _ _ _ _ => .error (.model "")) p sc coll ctx idx body fb [] []
      false k key he hk).1 hd).1]; exact hC
  case duplicateUpdate P C g callM callU p sc coll ctx idx body fb items fbI fbOn _ _ k key code hC he hk hd =>
    rw [((Pkg09ControlFlow05.each_key_duplicate P C g callM callU p sc coll ctx idx body fb items fbI fbOn k key he hk).1 hd).2]
    exact hC
  case volatile O E P g callM p sc coll ctx idx body fb _ _ k a b i code hC he hi hk hd =>
    rw [(Pkg09ControlFlow05.each_key_volatile O E P g callM (fun _ _ _ _ => .error (.model "")) p sc coll ctx idx body fb [] []
      false k a b i he hi hk hd).1]; exact hC _
  case volatileUpdate O E P g callM callU p sc coll ctx idx body fb items fbI fbOn _ _ k a b i code hC he hi hk hd =>
    rw [(Pkg09ControlFlow05.each_key_volatile O E P g callM callU p sc coll ctx idx body fb items fbI fbOn k a b i he hi hk hd).2]
    exact hC _
  case directCall O σ E c hd f hf args n vs h1 h2 h3 =>
    rw [Pkg10TemplateTags08.direct_call O σ E hd hf h1 h2 h3]; rfl
  case stringify O σ E c hd e x n he hx =>
    obtain ⟨a1, a2, a3, a4, _⟩ := Pkg10TemplateTags08.stringify O σ E hd he
    cases hx with
    | string => rw [a1]; rfl
    | minus => rw [a2]; rfl
    | key o v h => rw [a3 o v h]; rfl
    | left op a v p ho h hp => rw [(a4 op ho a v p h hp).1]; rfl
    | right op a v p ho h hp => rw [(a4 op ho a v p h hp).2]; rfl
  case stringifyText O σ E c hd e n he =>
    rw [(Pkg10TemplateTags08.stringify O σ E hd he).2.2.2.2]; rfl
  case invalidDefault n st h => rw [(Pkg10TemplateTags08.invalid_default n st h).2.1]; rfl
  case invalidDefaultServer n st h => rw [(Pkg10TemplateTags08.invalid_default n st h).2.2.2]; rfl
  case nullish hs hd n st v h hv =>
    obtain ⟨e, h1, _, h3⟩ := Pkg10TemplateTags08.nullish_throws hs hd n st h hv
    rw [h1, h3 rfl]; rfl
  case checkbox J H v e ht => rw [(Pkg11Bindings05.checkbox_effect J H true v e).2 ⟨rfl, ht⟩]; rfl
  case checkboxEvent E i p hk hd ht =>
    rw [(Pkg11Bindings05.checkbox_event E i p hk).1, ite_eq_left ⟨hd, ht⟩, log_get]; rfl
  case contextOutside s h op ho =>
    rcases ho with ⟨k, v, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl <;>
      simp [Pkg15Components06.evalOp, Pkg15Components06.Ctx.set, Pkg15Components06.Ctx.get, Pkg15Components06.Ctx.has,
        Pkg15Components06.Ctx.all, Pkg15Components06.getMap_none h, Pkg15Components06.outside, ofCtx]
  case missingContext cs f K hf c hc hn =>
    rw [((Pkg15Components06.create_missing cs f K hf).1 c hc).2 hn]; rfl
  case lifecycleOutside hs _ hr _ _ _ _ _ hc ha =>
    have h := Pkg15Components07.lifecycle_outside hs hr hc ha
    unfold Pkg15Components07.Unchanged at h
    rw [h, log_get]; simp [ofEntry, ofCtx]
  case legacyOnly hs _ _ _ hu _ _ _ hc _ hx hr =>
    have h := Pkg15Components07.legacy_only hs hu hc hx hr
    unfold Pkg15Components07.Unchanged at h
    rw [h, log_get]; simp [ofEntry, ofCtx]
  case mountServer l f c e opt p s x hr =>
    have h := Pkg15Components11.server_api l f c e opt p s
    rcases hr with rfl | rfl
    · rw [h.1]
    · rw [h.2.2.1]
  case invalidThis code hW hd he ht hs n => rw [Pkg16SpecialElements09.invalid_this hd he ht hs n]; exact hW
  case invalidThisServer code hW hd he ht hs n =>
    rw [Pkg16SpecialElements09.invalid_this_server hd he ht hs n]; exact hW
  case invalidTag P D M dev call op sc _ _ _ _ v code hD he ht t hg hn =>
    rw [Pkg16SpecialElements10.dynamic_bad P D M dev call op sc he ht hg hn]; exact hD _
  case resetOnerror cfg P _ code hX hg r b h1 h2 h3 h4 =>
    have h := (Pkg16SpecialElements13.onerror_reset (α := Unit) (cfg := cfg) hg h1 h2 h3 h4
      (fun o => match o with | some y => .throw () y | none => .ret)).1
    have h := congrArg Prod.snd h
    simp only [Pkg16SpecialElements13.exec] at h
    cases hy : (P.reset cfg r).2 with
    | none => rw [hy] at h; simp [Pkg16SpecialElements13.exec] at h
    | some y =>
      rw [hy] at h
      simp only [Pkg16SpecialElements13.exec, Option.some.injEq] at h
      simp [h, hX]
  case transformPromise H _ _ _ _ _ _ _ _ code hH h1 h2 h3 s h4 h5 =>
    rw [(Pkg16SpecialElements14.transform_promise H h1 h2 h3).2.1 s h4 h5]; exact hH _

end SvelteStatic.Pkg00Front17
