/-
  Annex D.5 (SvelteStatic), work package 00-front-17, part 3: the runtime errors that Clauses 18 to 22,
  Annex B and Annex C require (conformance.runtime.error, conformance.runtime.error-code). See
  `Pkg00Front17State.lean`.
-/
import SvelteStatic.Pkg00Front17View
import SvelteSSR.Pkg18SsrHydration06Audit
import SvelteSSR.Pkg18SsrHydration01Result
import SvelteSSR.Pkg18SsrHydration04Hydrate
import SvelteSSR.Pkg18SsrHydration03Proofs
import SvelteSSR.HydTable
import SvelteSSR.Pkg91AnnexBLegacy15Reqs
import SvelteStdlib.Pkg20StdlibReactivity04Proofs
import SvelteStdlib.Pkg20StdlibReactivity06Proofs
import SvelteStdlib.Pkg21StdlibMotion12Unsafe
import SvelteElements.Pkg22CustomRenderers06Reqs
import SvelteElements.Pkg22CustomRenderers01ClientProofs
import SvelteLegacy.Pkg91AnnexBLegacy10Forward
import SvelteRender.Pkg91AnnexBLegacy12Interop
import SvelteAsync.Pkg92AnnexCDiagnostics06Thm

set_option autoImplicit true

namespace SvelteStatic.Pkg00Front17

open SvelteRender SvelteAsync SvelteSSR SvelteStdlib SvelteElements SvelteLegacy SvelteReactivity

/-! ## Reading the code from the results of the models -/

def ofNew {V : Type} : Pkg18SsrHydration06.NewRes V → Option String
  | .threw e => ofExc e
  | _ => none

def ofCall : Pkg18SsrHydration06.CallRes → Option String
  | .threw c => some c
  | _ => none

/-- What a program reads from the object that `render` returned. -/
def ofRead {V : Type} : Pkg18SsrHydration01.Out V → Option String
  | .str r => ofExcept ofExc r
  | .obj r => ofExcept ofExc r

def ofHyd : Pkg18SsrHydration04.Exc → Option String
  | .svelte c => some c
  | .user _ => none

/-- The outcome of `hydratable` in the client runtime. -/
def ofClient {V E : Type} : Hydratable.COut V E → Option String
  | .missingRequired => some "hydratable_missing_but_required"
  | _ => none

def ofReactive : Pkg20StdlibReactivity04.Err → Option String
  | .unsafeMutation => some "state_unsafe_mutation"
  | _ => none

def ofSubscriber : Pkg20StdlibReactivity06.Err → Option String
  | .unsafeMutation => some "state_unsafe_mutation"
  | .selfReference => some "derived_references_self"
  | _ => none

def ofCustom : Pkg22CustomRenderers06.Err → Option String
  | .code c => some c
  | _ => none

def ofLegacy : Pkg91AnnexBLegacy10.Out → Option String
  | .thrown .outside => some "lifecycle_outside_component"
  | _ => none

def ofLegacyRender : Pkg91AnnexBLegacy15.Ev → Option String
  | .threw e => ofExc e
  | _ => none

/-- What a call of an API of Annex C raises. -/
def ofRaised {V : Type} (c : Nat) : Pkg92AnnexCDiagnostics06.Ev V → Option String
  | .raised c' e => if c' = c then e.code else none
  | _ => none

/-! ## The errors -/

/-- The calls of a motion object that write its state: `set` of a `Spring` or a `Tween`, and the
    assignments to `target`, `stiffness`, `damping` and `precision`, with the requirement, the cell that is
    written, and what the owner of the model asks of the object. -/
inductive MotionWrite (H : Pkg21StdlibMotion12.Host) (st' : Pkg07Reactivity09.St Pkg21StdlibMotion12.MV) :
    String → Pkg07Reactivity09.Prog Pkg21StdlibMotion12.MV → Nat → Prop
  | springSet (S : Pkg21StdlibMotion12.SRef) (v o) (h : S.Ok st') :
      MotionWrite H st' "lib.motion.unsafe-mutation" (Pkg21StdlibMotion12.springSet H false S v o) S.tgt
  | tweenSet (T : Pkg21StdlibMotion12.TRef) (v o) (h : T.Ok st') :
      MotionWrite H st' "lib.motion.unsafe-mutation" (Pkg21StdlibMotion12.tweenSet H false T v o) T.tgt
  | springAssign (S : Pkg21StdlibMotion12.SRef) (a v) (ha : a ≠ .current) (h : S.Ok st') :
      MotionWrite H st' "lib.motion.unsafe-mutation.accessors" (Pkg21StdlibMotion12.springAssign H false S a v) (S.slot a)
  | tweenAssign (T : Pkg21StdlibMotion12.TRef) (a v) (ha : a ≠ .current) (h : T.Ok st') :
      MotionWrite H st' "lib.motion.unsafe-mutation.accessors" (Pkg21StdlibMotion12.tweenAssign H false T a v) (T.slot a)

inductive RaisesC : String → String → Way → Option String → Prop
  /-- api.misuse.new -/
  | misuseNew {V : Type} (env : Pkg18SsrHydration06.Env V) (o : Pkg18SsrHydration06.Opts V)
      (r : Pkg18SsrHydration06.Root V) (s : Pkg18SsrHydration06.S V) (hd : r.fl.dev = true) (h4 : r.fl.api4 = false) :
      RaisesC "api.misuse.new" "component_api_invalid_new" .thrown (ofNew (Pkg18SsrHydration06.construct env o r s))
  /-- api.misuse.legacy-methods: of the exports object `obj` of any instance `i` of a mounted application,
      at any later time. -/
  | legacyMethods {V : Type} (env : Pkg18SsrHydration06.Env V) (o : Pkg18SsrHydration06.Opts V)
      (r : Pkg18SsrHydration06.Root V) (s : Pkg18SsrHydration06.S V) (x y : Pkg18SsrHydration06.App V)
      (showE : Pkg18SsrHydration06.Er V → String) (hr : r.clean)
      (hx : Pkg18SsrHydration06.mountApp env o r s = .ok x ∨
        ∃ recover intro target ws ri, Pkg18SsrHydration06.hydrate env o recover intro r target s = .returned x ws ri)
      (hy : Pkg18SsrHydration06.Later o showE x y) {i fl obj this}
      (hi : (i, fl, obj, this) ∈ Pkg18SsrHydration06.comps y.root) (hd : fl.dev = true) (h4 : fl.api4 = false)
      (m) (hm : m ∈ Pkg18SsrHydration06.legacyNames) :
      RaisesC "api.misuse.legacy-methods" "component_api_changed" .thrown (ofCall (obj.call m))
  /-- api.render.id-prefix-invalid: the error is thrown by every read of the output. -/
  | idPrefix {V K : Type} [DecidableEq K] (H : Pkg18SsrHydration01.Host V K) (a : Pkg18SsrHydration01.App)
      (o : Pkg18SsrHydration01.Opts V) (w : Nat) {v p x y} (hv : o.idPrefix = some v)
      (hp : H.S.toRCtx.string? v = some p) (hx : p = x ++ "--" ++ y) {s}
      (hs : Pkg18SsrHydration01.render H a o w = .ok s) (ops : List Pkg18SsrHydration01.Op) {op r}
      (hr : (op, r) ∈ (Pkg18SsrHydration01.steps H ops s).1) :
      RaisesC "api.render.id-prefix-invalid" "invalid_id_prefix" .thrown (ofRead r)
  /-- api.render.csp-invalid -/
  | csp {V K : Type} [DecidableEq K] (H : Pkg18SsrHydration01.Host V K) (a : Pkg18SsrHydration01.App)
      (o : Pkg18SsrHydration01.Opts V) (w : Nat) {c h n} (hc : o.csp = some c) (hh : c.hash = some h)
      (ht : H.S.toRCtx.truthy h = true) (hn : c.nonce = some n) (hu : H.S.toRCtx.truthy n = true) :
      RaisesC "api.render.csp-invalid" "invalid_csp" .thrown (ofExcept ofExc (Pkg18SsrHydration01.render H a o w))
  /-- api.render.html-deprecated -/
  | html {V K : Type} [DecidableEq K] (H : Pkg18SsrHydration01.Host V K) (hm : H.asyncMode = true)
      (a : Pkg18SsrHydration01.App) (o : Pkg18SsrHydration01.Opts V) (w : Nat) (s : Pkg18SsrHydration01.Session V)
      (hr : Pkg18SsrHydration01.Reach H a o w s) (x : Pkg18SsrHydration01.AObj V)
      (hx : (Pkg18SsrHydration01.awaitObj H s).1 = .ok x) :
      RaisesC "api.render.html-deprecated" "html_deprecated" .thrown (ofExcept ofExc x.html)
  /-- api.hydrate.no-output-no-recover: the target has no server output. -/
  | hydrateNoOutput (dev : Bool) (intro : Option Bool) {p : Nat} (a b : List Pkg18SsrHydration04.Tm)
      {st : Pkg18SsrHydration04.St} (hg : Pkg18SsrHydration04.Good st) (hp : p < st.len)
      (hn : ∀ n, n ∈ st.kids p → st.kind n ≠ .start 0) :
      RaisesC "api.hydrate.no-output-no-recover" "hydration_failed" .thrown
        (ofExcept ofHyd (Pkg18SsrHydration04.hydrate dev intro (some false) p a b st).2)
  /-- api.hydrate.mismatch-no-recover: the hydration of the server output ends with a mismatch. -/
  | hydrateMismatch (dev : Bool) (intro : Option Bool) {p : Nat} (a b : List Pkg18SsrHydration04.Tm)
      {st : Pkg18SsrHydration04.St} (hg : Pkg18SsrHydration04.Good st) (hp : p < st.len) {S}
      (hS : Pkg18SsrHydration04.findStart (Pkg18SsrHydration04.children st p) = some S)
      (hr : (Pkg18SsrHydration04.hydrateRoot (Pkg18SsrHydration04.modeOf dev intro) p a S st).2 = .error .mismatch) :
      RaisesC "api.hydrate.mismatch-no-recover" "hydration_failed" .thrown
        (ofExcept ofHyd (Pkg18SsrHydration04.hydrate dev intro (some false) p a b st).2)
  /-- api.hydrate.user-exception-no-recover: the component throws an exception of the program. -/
  | hydrateUser (dev : Bool) (intro : Option Bool) {p : Nat} (a b : List Pkg18SsrHydration04.Tm)
      {st : Pkg18SsrHydration04.St} (hg : Pkg18SsrHydration04.Good st) (hp : p < st.len) {S v}
      (hS : Pkg18SsrHydration04.findStart (Pkg18SsrHydration04.children st p) = some S)
      (hr : (Pkg18SsrHydration04.hydrateRoot (Pkg18SsrHydration04.modeOf dev intro) p a S st).2 = .error (.exc (.user v))) :
      RaisesC "api.hydrate.user-exception-no-recover" "hydration_failed" .thrown
        (ofExcept ofHyd (Pkg18SsrHydration04.hydrate dev intro (some false) p a b st).2)
  /-- api.hydrate.svelte-error: the error is the one that was thrown during the hydration. -/
  | hydrateSvelte (dev : Bool) (intro rec : Option Bool) {p : Nat} (a b : List Pkg18SsrHydration04.Tm)
      {st : Pkg18SsrHydration04.St} (hg : Pkg18SsrHydration04.Good st) (hp : p < st.len) {S} (code : String)
      (hS : Pkg18SsrHydration04.findStart (Pkg18SsrHydration04.children st p) = some S)
      (hr : (Pkg18SsrHydration04.hydrateRoot (Pkg18SsrHydration04.modeOf dev intro) p a S st).2 = .error (.exc (.svelte code))) :
      RaisesC "api.hydrate.svelte-error" code .thrown
        (ofExcept ofHyd (Pkg18SsrHydration04.hydrate dev intro rec p a b st).2)
  /-- api.hydratable.server.clobbering: the result of the render `r`, when two calls with one key have
      values with different serializations. -/
  | clobbering {W V S E : Type} [DecidableEq S] (Z : Pkg18SsrHydration03.TSer V S)
      (prog : List (Pkg18SsrHydration03.Stm W V E)) (w : W) (s : Pkg18SsrHydration03.St W V S E)
      (hs : Pkg18SsrHydration03.Reach Z true (Pkg18SsrHydration03.init prog w) s) (r) (x) (hx : s.renders[r]? = some x)
      (y) (hy : x.result = some y) (he : y.err = none)
      (ha : Pkg18SsrHydration03.AllFulfilled Z r (s.log.take y.calls))
      (hc : ∃ j cj v sw sv, (Pkg18SsrHydration03.callsOf r (s.log.take y.calls))[j]? = some cj ∧ cj.fn = .ok v ∧
        Z.ser v = some sw ∧
        HSer.firstSer (Z.at 0) ((Pkg18SsrHydration03.callsOf r (s.log.take y.calls)).take j) cj.key = some sv ∧ sw ≠ sv) :
      RaisesC "api.hydratable.server.clobbering" "hydratable_clobbering" .thrown (ofExcept ofExc y.out)
  /-- api.hydratable.server.context: a call that no render makes. -/
  | hydratableContext {W V S E : Type} [DecidableEq S] (Z : Pkg18SsrHydration03.TSer V S) (dev : Bool)
      (prog : List (Pkg18SsrHydration03.Stm W V E)) (w : W) (s : Pkg18SsrHydration03.St W V S E)
      (hs : Pkg18SsrHydration03.Reach Z dev (Pkg18SsrHydration03.init prog w) s) (e) (he : e ∈ s.log)
      (hr : ∀ r, ¬ .render r ∈ e.path) :
      RaisesC "api.hydratable.server.context" "server_context_required" .thrown (ofExcept ofExc e.out)
  /-- api.hydratable.server.rejected, api.hydratable.server.unserializable-promise. -/
  | hydratablePromise {V S E : Type} (q) (Z : Hydratable.Ser V S) (nonce : SvelteSSR.Str) (hash : Bool) (sha : String → String)
      (c : Api.Component E (Hydratable.Table V S)) (o : Api.RenderOpts) (r : Api.RunOut (Hydratable.Table V S))
      (ho : (o.idPrefix.map Api.hasDashDash).getD false = false) (hc : c.run .async = .ok r) (e)
      (he : e ∈ r.hydratables) (p) (hp : p ∈ Z.promises e.2.value)
      (hq : q = "api.hydratable.server.rejected" ∧ p.settle = .rejected ∨
        q = "api.hydratable.server.unserializable-promise" ∧ p.settle = .unserializable) :
      RaisesC q "hydratable_serialization_failed" .thrown
        (ofExcept ofExc (Api.renderComponent (Hydratable.hydrOf Z nonce hash sha) c o .async).1)
  /-- api.hydratable.client.missing-dev -/
  | hydratableMissing {V S E : Type} [DecidableEq S] (Z : Hydratable.Ser V S) (hZ : Z.Lawful) (cs : List (HSer.Call V E))
      (k : String) (hk : ∀ (i : Nat) (c : HSer.Call V E), cs[i]? = some c → c.key = k →
        ∀ v t' cl, (HSer.srvRun Z true [] cs).1[i]? ≠ some (.ok v t' cl)) (fn : Except E V) :
      RaisesC "api.hydratable.client.missing-dev" "hydratable_missing_but_required" .thrown
        (ofClient (Hydratable.hydratableCli Z true true
          (Z.run (Hydratable.scriptText Z (HSer.srvRun Z true [] cs).2)) k fn))
  /-- lib.reactivity.map.getorinsertcomputed -/
  | insertComputed {U : Type} {E : Pkg20StdlibReactivity04.Env U} {o : Nat} (s : Pkg20StdlibReactivity04.St U) (F) (k)
      {i m} (h1 : s.c.insts[o]? = some i) (h2 : i.body = .map m) (h3 : ¬ k ∈ akeys m.data)
      (h4 : (Pkg20StdlibReactivity04.check { obj := o, role := .ver } s.c).1 = .error .unsafeMutation) :
      RaisesC "lib.reactivity.map.getorinsertcomputed" "state_unsafe_mutation" .thrown
        (ofExcept ofReactive (Pkg20StdlibReactivity04.computed E o k F s).1)
  /-- Step 4 of sec-checkmutation, also for the run of an async reaction up to its first `await`: a write to any signal
      that the running reaction does not own. -/
  | checkMutation {U : Type} (c : Pkg20StdlibReactivity04.Core U) (s : Pkg20StdlibReactivity04.Sig) {f fs}
      (hf : c.frames = f :: fs) (hu : c.untracking = false ∨ f.kind = .eager) (hr : f.runes = true)
      (hk : f.kind = .derived ∨ f.kind = .block ∨ f.kind = .async ∨ f.kind = .eager) (ho : ¬ s ∈ f.own) :
      RaisesC "sec-checkmutation" "state_unsafe_mutation" .thrown
        (ofExcept ofReactive (Pkg20StdlibReactivity04.check s c).1)
  /-- lib.reactivity.subscriber.update-unsafe: any call of *update* in the trace of a program. -/
  | subscriberUpdate (E : Pkg20StdlibReactivity06.Env) (p) {pre post s r}
      (h : .updated pre s r post ∈ (Pkg20StdlibReactivity06.run E p).tr) {f fs d} (hf : pre.frames = f :: fs)
      (hd : f.rx = .der d) (hr : f.runes = true) (hu : pre.untracking = false) :
      RaisesC "lib.reactivity.subscriber.update-unsafe" "state_unsafe_mutation" .thrown (ofExcept ofSubscriber r)
  /-- lib.reactivity.unsafe-mutation: any call of a mutating method in the trace of a program. -/
  | reactiveClass {U : Type} {E : Pkg20StdlibReactivity04.Env U} (p) {pre post o a res}
      (h : .call pre o a res post ∈ (Pkg20StdlibReactivity04.Sys.run E .init p).s.tr) {f fs}
      (hf : pre.frames = f :: fs) (hu : pre.untracking = false) (hr : f.runes = true)
      (hk : f.kind = .derived ∨ f.kind = .block ∨ f.kind = .async) {i} (hi : pre.insts[o]? = some i)
      (hc : i.cre ≠ some f.id) (hm : Pkg20StdlibReactivity04.mutates i.body a = true) :
      RaisesC "lib.reactivity.unsafe-mutation" "state_unsafe_mutation" .thrown (ofExcept ofReactive res)
  /-- lib.motion.unsafe-mutation, lib.motion.unsafe-mutation.accessors: a write that the run of a derived
      reaches, to an object that the run did not create. -/
  | motion {q} {H : Pkg21StdlibMotion12.Host} {n m d : Nat} {st st' : Pkg07Reactivity09.St Pkg21StdlibMotion12.MV}
      {W k i} (hi : Pkg07Reactivity09.Inv st) (hr : st.runningRx (.der d) = false)
      (ha : Pkg07Reactivity09.Arrives Pkg21StdlibMotion12.cfg n (st.ders d).fn (Pkg07Reactivity09.beginD d st) (m + 11)
        (.bind W k) st')
      (hW : MotionWrite H st' q W i) (hc : H.clock < st'.ns) (hn : Pkg21StdlibMotion12.NoInspect st')
      (ho : ¬ .own st.nr (.src i) ∈ st'.log) :
      RaisesC q "state_unsafe_mutation" .thrown
        (ofExcept ofMut (Pkg07Reactivity09.go Pkg21StdlibMotion12.cfg (m + 11) (.exec W) st').2)
  /-- renderer.cross.error -/
  | cross {P : Pkg22CustomRenderers06.Prog} {n : Nat} {hs} {w : Pkg22CustomRenderers06.World} {a : Nat} (who)
      {g : Rd} (env) (ts) (h1 : g ≠ w.cur) (h2 : g.embed? = false) (h3 : w.cur.host? = false) :
      RaisesC "renderer.cross.error" "renderer_cannot_cross" .thrown
        ((Pkg22CustomRenderers06.run P (n + 1) hs (.content who g env ts) a w).2.bind ofCustom)
  /-- renderer.snippet.mismatch -/
  | snippetMismatch {P : Pkg22CustomRenderers06.Prog} {n : Nat} {hs} {w : Pkg22CustomRenderers06.World} {a : Nat}
      {env : Pkg22CustomRenderers06.Env} {i : Nat} {e h : Bool} (hr : env.rd = .custom i e h)
      (x : Pkg22CustomRenderers06.Ex) (opt : Bool) (h1 : Pkg22CustomRenderers06.eval env x ≠ .nul)
      (h2 : ∀ d nm r vs b, Pkg22CustomRenderers06.eval env x ≠ .snip d nm r vs b) :
      RaisesC "renderer.snippet.mismatch" "snippet_renderer_mismatch" .thrown
        ((Pkg22CustomRenderers06.run P (n + 2) hs (.node env (.render x opt)) a w).2.bind ofCustom)
  /-- renderer.snippet.raw -/
  | snippetRaw {P : Pkg22CustomRenderers06.Prog} {n : Nat} {hs} {w : Pkg22CustomRenderers06.World} {a : Nat} {tag}
      (h1 : Pkg22CustomRenderers06.foreign tag = false) (h2 : w.cur ≠ .dom) (t s : String) :
      RaisesC "renderer.snippet.raw" "invalid_snippet_in_custom_renderer" .thrown
        ((Pkg22CustomRenderers06.run P (n + 1) hs (.value tag (.raw t s)) a w).2.bind ofCustom)
  /-- renderer.server.module-stub -/
  | rendererServer {V : Type} (conds : List String) (undef : V) (args : List V) (h1 : ¬ "browser" ∈ conds)
      (h2 : ¬ "svelte-custom-renderer" ∈ conds) :
      RaisesC "renderer.server.module-stub" "custom_renderer_unavailable_on_server" .thrown
        ((Pkg22CustomRenderers01.callRendererExport conds "createRenderer" undef args).bind ofStr)
  /-- legacy.dispatcher.outside, legacy.api.create-bubbler -/
  | dispatcher (q) (rec : Pkg91AnnexBLegacy10.Rec) (P : Pkg91AnnexBLegacy10.Prog) (hs : P.server = false) (L : Nat)
      (cur) (s : Nat) (st) (c)
      (hq : q = "legacy.dispatcher.outside" ∧ c = .mkDisp s ∨ q = "legacy.api.create-bubbler" ∧ c = .mkBub s) :
      RaisesC q "lifecycle_outside_component" .thrown (ofLegacy (Pkg91AnnexBLegacy10.cmd rec P none L cur c st).1)
  /-- legacy.let.children-invalid, snippet.props.invalid-default: `{@render children()}` in a component whose children
      use `let:`; on the client. -/
  | letChildren {V : Type} (q) (hq : q = "legacy.let.children-invalid" ∨ q = "snippet.props.invalid-default") {O : Pkg91AnnexBLegacy12.Ops V} {attrs lets kids} {C : Pkg91AnnexBLegacy12.Comp V}
      (code : V → Option String) (hO : code O.invalidDefault = some "invalid_default_snippet")
      (h1 : Pkg91AnnexBLegacy12.Implicit attrs kids) (h2 : Pkg91AnnexBLegacy12.usesLet lets kids = true)
      (h3 : "children" ∈ C.props) (h4 : ¬ "children" ∈ Pkg91AnnexBLegacy12.hides C) (P) (own) (sc) (n : Nat) (opt args st) :
      RaisesC q "invalid_default_snippet" .thrown
        (ofExcept (ofJs code) (Pkg91AnnexBLegacy12.mN O P (n + 1) (Pkg91AnnexBLegacy12.childSc O C own sc attrs lets kids)
          (.render "children" opt args) st))
  /-- legacy.let.children-invalid: on the server. -/
  | letChildrenServer {V : Type} (q) (hq : q = "legacy.let.children-invalid" ∨ q = "snippet.props.invalid-default") {O : Pkg91AnnexBLegacy12.Ops V} {attrs lets kids} {C : Pkg91AnnexBLegacy12.Comp V}
      (code : V → Option String) (hO : code O.invalidDefault = some "invalid_default_snippet")
      (h1 : Pkg91AnnexBLegacy12.Implicit attrs kids) (h2 : Pkg91AnnexBLegacy12.usesLet lets kids = true)
      (h3 : "children" ∈ C.props) (h4 : ¬ "children" ∈ Pkg91AnnexBLegacy12.hides C) (P) (own) (sc) (n : Nat) (opt args)
      (σ : List V) :
      RaisesC q "invalid_default_snippet" .thrown
        (ofExcept (ofJs code) (Pkg91AnnexBLegacy12.sN O P (n + 1) (Pkg91AnnexBLegacy12.childSc O C own sc attrs lets kids)
          (.render "children" opt args) σ))
  /-- legacy.api.render.options: the static method `render`. -/
  | legacyCsp (H : Pkg91AnnexBLegacy15.Host) (S : Pkg91AnnexBLegacy15.Srv) (a : Pkg91AnnexBLegacy15.App) (props)
      (x : Pkg91AnnexBLegacy15.LOpts) (n h) (hc : x.csp = some { nonce := some n, hash := some h })
      (hn : n.truthy = true) (hh : h.truthy = true) :
      RaisesC "legacy.api.render.options" "invalid_csp" .thrown
        ((Pkg91AnnexBLegacy15.step H S (.render .asClass a props (some x))).log[S.log.length]?.bind ofLegacyRender)
  /-- diag.experimental_async_required.fork: any call in the trace of a program, before async mode is on. -/
  | forkRequired {V : Type} [DecidableEq V] [Inhabited V] {R : Type} (C : Pkg92AnnexCDiagnostics06.Cfg V R)
      (hC : C.side = .client) (w) (p : Pkg92AnnexCDiagnostics06.Code V) {pre post c rendering}
      (ht : Pkg92AnnexCDiagnostics06.traceOf C w p = pre ++ .call c .fork rendering :: post) (hl : ¬ .load true ∈ pre) :
      RaisesC "diag.experimental_async_required.fork" "experimental_async_required" .thrown
        (post.head?.bind (ofRaised c))
  /-- diag.experimental_async_required.hydratable: in both runtimes. -/
  | hydratableRequired {V : Type} [DecidableEq V] [Inhabited V] {R : Type} (C : Pkg92AnnexCDiagnostics06.Cfg V R)
      (w) (p : Pkg92AnnexCDiagnostics06.Code V) {pre post c key rendering}
      (ht : Pkg92AnnexCDiagnostics06.traceOf C w p = pre ++ .call c (.hydratable key) rendering :: post)
      (hl : ¬ .load true ∈ pre) :
      RaisesC "diag.experimental_async_required.hydratable" "experimental_async_required" .thrown
        (post.head?.bind (ofRaised c))

/-- conformance.runtime.error, conformance.runtime.error-code, Clauses 18 to 22, Annexes B and C. -/
theorem RaisesC.code {q c : String} {w : Way} {r : Option String} (h : RaisesC q c w r) : r = some c := by
  cases h
  case misuseNew env o r s hd h4 => rw [Pkg18SsrHydration06.construct_throws env o r s hd h4]; rfl
  case legacyMethods env o r s x y showE hr hx hy i fl obj this hi hd h4 m hm =>
    rw [(Pkg18SsrHydration06.legacy_methods env o r s x y showE hr hx hy i fl obj this hi hd h4 m hm).2]; rfl
  case idPrefix H a o w v p x y hv hp hx s hs ops op r hr =>
    have h := ((Pkg18SsrHydration01.render_id_prefix_invalid H a o w).1 ⟨v, p, x, y, hv, hp, hx⟩ s hs ops).2 _ hr
    cases r <;> (simp only [Pkg18SsrHydration01.Out.isError] at h; rw [h]; rfl)
  case csp H a o w c h n hc hh ht hn hu =>
    rw [(Pkg18SsrHydration01.render_csp_invalid H a o w).1.2 ⟨c, h, n, hc, hh, ht, hn, hu⟩]; rfl
  case html H hm a o w s hr x hx => rw [Pkg18SsrHydration01.html_deprecated H hm a o w s hr x hx]; rfl
  case hydrateNoOutput dev intro p a b st hg hp hn =>
    obtain ⟨st', e, _⟩ := Pkg18SsrHydration04.not_recovered b hg hp (Pkg18SsrHydration04.Failed.no_marker dev intro a hn hg)
    rw [e]; rfl
  case hydrateMismatch dev intro p a b st hg hp S hS hr =>
    obtain ⟨st', e, _⟩ := Pkg18SsrHydration04.not_recovered (dev := dev) (intro := intro) b hg hp (.mismatch S hS hr)
    rw [e]; rfl
  case hydrateUser dev intro p a b st hg hp S v hS hr =>
    obtain ⟨st', e, _⟩ := Pkg18SsrHydration04.not_recovered (dev := dev) (intro := intro) b hg hp (.user S v hS hr)
    rw [e]; rfl
  case hydrateSvelte dev intro rec p a b st hg hp S hS hr =>
    obtain ⟨st', e, _⟩ := Pkg18SsrHydration04.svelte_error dev intro rec p a b st hg hp S _ hS hr
    rw [e]; rfl
  case clobbering Z prog w s hs r x hx y hy he ha hc =>
    rw [(Pkg18SsrHydration03.clobbering Z true prog w s hs r x hx y hy he ha).2 ⟨rfl, hc⟩]; rfl
  case hydratableContext Z dev prog w s hs e he hr =>
    rw [(Pkg18SsrHydration03.context_required Z dev prog w s hs e he).1.1 hr]; rfl
  case hydratablePromise Z nonce hash sha c o r ho hc e he p hp hq =>
    have hs : p.settle ≠ .fulfilled := by rcases hq with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    rw [Hydratable.render_hydratable_rejected Z nonce hash sha c o r ho hc e he p hp hs]; rfl
  case hydratableMissing Z hZ cs k hk fn => rw [HSer.render_hydrate_missing Z true hZ cs k hk fn]; rfl
  case insertComputed s F k i m h1 h2 h3 h4 =>
    rw [Pkg20StdlibReactivity04.computed_not_allowed s F k h1 h2 h3 h4]; rfl
  case checkMutation c s f fs hf hu hr hk ho =>
    have hb : c.blocked s = true := by
      unfold Pkg20StdlibReactivity04.Core.blocked
      rw [hf]
      have hp : f.kind.pure = true := by rcases hk with h | h | h | h <;> rw [h] <;> rfl
      simp only [hr, hp, ho, decide_false, Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact hu
    unfold Pkg20StdlibReactivity04.check
    rw [ite_eq_left hb]; rfl
  case subscriberUpdate E p pre post s x h f fs d hf hd hr hu =>
    rw [(Pkg20StdlibReactivity06.update_unsafe E p h hf hd hr hu).1]; rfl
  case reactiveClass p pre post o a x h f fs hf hu hr hk i hi hc hm =>
    rw [(Pkg20StdlibReactivity04.unsafe_mutation p h hf hu hr hk hi hc hm).1]; rfl
  case motion hi hr ha hc hn ho hW =>
    cases hW with
    | springSet S v o h =>
      obtain ⟨s, e, _⟩ := Pkg21StdlibMotion12.spring_set_unsafe hi hr ha h hc hn ho
      rw [e]; rfl
    | tweenSet S v o h =>
      obtain ⟨s, e, _⟩ := Pkg21StdlibMotion12.tween_set_unsafe hi hr ha h hc hn ho
      rw [e]; rfl
    | springAssign S a v hne h =>
      obtain ⟨s, e, _⟩ := Pkg21StdlibMotion12.spring_assign_unsafe hne hi hr ha h hc hn ho
      rw [e]; rfl
    | tweenAssign S a v hne h =>
      obtain ⟨s, e, _⟩ := Pkg21StdlibMotion12.tween_assign_unsafe hne hi hr ha h hc hn ho
      rw [e]; rfl
  case cross who _ env ts h1 h2 h3 => rw [Pkg22CustomRenderers06.cannot_cross who env ts h1 h2 h3]; rfl
  case snippetMismatch hr x opt h1 h2 => rw [(Pkg22CustomRenderers06.render_mismatch hr x opt).1 h1 h2]; rfl
  case snippetRaw h1 h2 t s => rw [Pkg22CustomRenderers06.raw_invalid h1 h2 t s]; rfl
  case rendererServer conds undef args h1 h2 =>
    rw [Pkg22CustomRenderers01.createRenderer_server conds undef args h1 h2]; rfl
  case dispatcher rec P hs L cur s st c hq =>
    have h := Pkg91AnnexBLegacy10.create_spec rec P hs none L cur s st
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [h.1.2 rfl]; rfl
    · rw [h.2.1.2 rfl]; rfl
  case letChildren code hO h1 h2 h3 h4 P own sc n opt args st hq =>
    rw [(Pkg91AnnexBLegacy12.render_throws (Pkg91AnnexBLegacy12.children_bound h1 h2 h3 h4 own sc) n opt args).1 st]
    exact hO
  case letChildrenServer code hO h1 h2 h3 h4 P own sc n opt args st hq =>
    rw [(Pkg91AnnexBLegacy12.render_throws (Pkg91AnnexBLegacy12.children_bound h1 h2 h3 h4 own sc) n opt args).2.2 st]
    exact hO
  case legacyCsp H S a props x n h hc hn hh =>
    rw [(Pkg91AnnexBLegacy15.as_class_csp_invalid H S a props (some x)).1.2 ⟨x, n, h, rfl, hc, hn, hh⟩]
    simp [ofLegacyRender, ofExc]
  case forkRequired C hC w p _ _ _ _ ht hl =>
    obtain ⟨⟨post', rfl⟩, _⟩ := Pkg92AnnexCDiagnostics06.fork_requires_async C hC w p ht hl
    simp [ofRaised, Pkg92AnnexCDiagnostics06.Err.code]
  case hydratableRequired C w p _ _ _ _ _ ht hl =>
    obtain ⟨⟨post', rfl⟩, _⟩ := Pkg92AnnexCDiagnostics06.hydratable_requires_async C w p ht hl
    simp [ofRaised, Pkg92AnnexCDiagnostics06.Err.code]

end SvelteStatic.Pkg00Front17
