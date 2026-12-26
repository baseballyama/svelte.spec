/-
  Annex D.5 (SvelteStatic), work package 00-front-09: one scenario for each runtime warning of Annex C.

  A scenario is a run of an operation of `Run` and `Case` on concrete data, in either mode. The command
  `runtime-reports` runs the scenarios (a component with the same operation is a generated test), and
  `covered` says that each of the runtime warnings is emitted by one of them, so that the hypotheses of
  every constructor that is used can hold together with its condition.
-/
import SvelteStatic.Pkg00Front09Occ
import SvelteReactivity.Pkg06Props06Examples
import SvelteReactivity.Pkg05DerivedEffects03Examples
import SvelteAsync.Pkg08Async04Examples
import SvelteRender.Pkg11Bindings06Examples
import SvelteRender.Pkg12Events04Examples
import SvelteRender.Pkg21StdlibMotion04Examples
import SvelteSSR.Pkg18SsrHydration02Order
import SvelteSSR.Pkg18SsrHydration05Examples
import SvelteSSR.Pkg18SsrHydration04Examples
import SvelteSSR.Pkg18SsrHydration03Examples

namespace SvelteStatic.Pkg00Front09

/-! ## State -/

section state
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg06Props06.Examples (h1 key ka kn asg num byGetter)

/-- The environment of the machine of state, in a mode. -/
def env (dev : Bool) : StateExt.Env PV := { SvelteReactivity.Pkg04State05.Cmd.E with dev := dev }

theorem env_silent (dev : Bool) : EnvSilent (env dev) := ⟨fun _ _ _ => .pure _, fun _ => .throw _⟩

abbrev V := XJ PV
def eqv : Nat → SV PV → SV PV → Bool := fun _ => svEq SvelteReactivity.Pkg04State05.Cmd.O
def src : Nat → SV PV := fun i => if i = 3 then .js (.prx 1) else .unset

/-- `console.log(p)`, with a state proxy `p`. -/
def console (dev : Bool) : List String :=
  newWarns (consoleCall (env dev) true (fun _ => false) (.member "console" (.dot "log")) [.prx 0] (M.pure ())) eqv src h1
/-- `p == b`, `p != b`, `p === b` or `p !== b`, where `p` is a state proxy. IsLooselyEqual of two objects is their identity. -/
def compare (neg : Bool) (b : V) (dev : Bool) : List String :=
  newWarns (equalityExpr (env dev) (xjEq (env dev).O) true neg (.prx 0) b) eqv src h1
/-- `p === o`, where `p` is the state proxy of the object `o`. -/
def equality : Bool → List String := compare false (.ho 1)
/-- `p !== o`. -/
def inequality : Bool → List String := compare true (.ho 1)
/-- `p === p`. -/
def equalitySame : Bool → List String := compare false (.prx 0)
/-- A state proxy (3) of an array with the state proxy 0 as its only element: the length is the source 5, the element the source 6. -/
def hArr : StateExt.H PV :=
  ⟨[⟨.ho 1, [(ka, 3)], 1, false, 0⟩, ⟨.ho 0, [], 2, false, 0⟩, ⟨.ho 2, [(PKey.length, 5), (.idx 0, 6)], 4, true, 0⟩],
    [], 7, none, 0, false, [], [], [], [(5, .js (num 1)), (6, .js (.prx 0))]⟩
def srcArr : Nat → SV PV := fun i => if i = 5 then .js (num 1) else if i = 6 then .js (.prx 0) else .unset
/-- `list.includes(o)`, where the element is the state proxy of the object `o`. -/
def search (dev : Bool) : List String :=
  newWarns (devSearch (env dev) true true (.prx 2) (.ho 1) .includes none
    (SvelteReactivity.StateExt.Rows46Gap.searchA (env dev) (.prx 2) (.ho 1) .includes none)) eqv srcArr hArr
/-- `$state.snapshot(f)`, with an object that cannot be cloned. -/
def snapshotRun (dev : Bool) : List String := newWarns (snapshotExpr (env dev) 3 (.ext 7)) eqv src h1
/-- An instance whose prop `value` is a state proxy, not bound. -/
def child (dev : Bool) : Inst PV := ⟨[(key, .value (.prx 0))], dev, true, true, false⟩
def field : Field PV := ⟨key, key, true, none, none⟩
/-- `value.a = 5` in the child. -/
def asgA : Mutation PV := ⟨.prop field, [], ⟨.name, ka⟩, .assign (num 5), false⟩
def mutation (dev : Bool) : List String := newWarns (Pkg06Props06.mutate (env dev) (child dev) asgA) eqv src h1
/-- `<Grandchild bind:value />` in the child. -/
def binding (dev : Bool) : List String := newWarns (bindChild (env dev) (child dev) field false) eqv src h1
/-- The memory with an ordinary object. -/
def h2 : StateExt.H PV := { h1 with objs := [.ord false [] 0] }
/-- `(p.a = o)`, whose value is used, where `o` is that object: the property gets a proxy of it. -/
def assign (dev : Bool) : List String :=
  newWarns (assignUsed (env dev) SvelteReactivity.Pkg04State05.Cmd.J true true (.prx 0) ka (M.pure (.ho 0)) .assign) eqv src h2
/-- `<input bind:value={o.a} />`, where `o` is not a state proxy. -/
def checkAt (s : BindSite) (dev : Bool) : List String := checkSite (env dev) s true eqv ka [⟨.ho 1, false, h1, src⟩]
def check : Bool → List String := checkAt {}
/-- `<input bind:value={p.a} />`, where `p` is a state proxy. -/
def checkProxy (dev : Bool) : List String := checkSite (env dev) {} true eqv ka [⟨.prx 0, false, h1, src⟩]


theorem kw_prop (dev : Bool) (k : PKey) : KeepW (propGet (child dev).args k) :=
  SvelteReactivity.Pkg06Props06.Examples.keepW_args (.value (.prx 0)) (.pure _) k

theorem case_console (dev : Bool) : ∃ o, Case dev o (console dev) := ⟨_, .console (env dev) _ _ _ _ (.pure _) _ _ _⟩
theorem case_compare (neg : Bool) (b : V) (dev : Bool) : ∃ o, Case dev o (compare neg b dev) :=
  ⟨_, .equality (env dev) _ true neg _ _ _ _ _⟩
theorem case_search (dev : Bool) : ∃ o, Case dev o (search dev) :=
  ⟨_, .search (env dev) (env_silent dev).fns true true (.prx 2) (.ho 1) .includes none rfl rfl⟩
theorem case_snapshot (dev : Bool) : ∃ o, Case dev o (snapshotRun dev) := ⟨_, .snapshot (env dev) (env_silent dev).fns _ _ _ _ _⟩
theorem case_binding (dev : Bool) : ∃ o, Case dev o (binding dev) :=
  ⟨_, .binding (I := child dev) (d := field) (env dev) (keepW_readLocal (kw_prop dev) _) false ⟨_, _, rfl⟩⟩
theorem case_check (s : BindSite) (dev : Bool) : ∃ o, Case dev o (checkAt s dev) := ⟨_, .check (env dev) s _ _ _ _⟩
theorem case_checkProxy (dev : Bool) : ∃ o, Case dev o (checkProxy dev) := ⟨_, .check (env dev) _ _ _ _ _⟩
theorem case_mutation (dev : Bool) : ∃ o, Case dev o (mutation dev) := by
  show ∃ o, Case (child dev).dev o (mutation dev)
  refine ⟨_, .mutation (I := child dev) (m := asgA) (d := field) (env dev) (env_silent dev) (kw_prop dev) trivial
    (fun d set v h => ?_) rfl (h1 := ?h1) (B := ?B) (σ1 := ?σ1) ?hp ?ho ?hn ?hf⟩
  · cases h
  case hp => cases dev <;> rfl
  case ho => cases dev <;> exact ⟨_, rfl⟩
  case hn => intro l hl; cases hl
  case hf => intro v h' _ _; rfl
theorem case_assign (dev : Bool) : ∃ o, Case dev o (assign dev) :=
  ⟨_, .assign (env dev) (env_silent dev) _ true true (.prx 0) ka (.pure _) .assign rfl rfl⟩

end state

/-! ## Deriveds and async -/

/-- A read of a derived whose owner is destroyed, after a write to its dependency. -/
def inert (_ : Bool) : List String :=
  (touch SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 [] [] false true 0
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 2)).filterMap (inertOf 0)
/-- The same read without a write (its version is still 0). `aborted`: a disconnection has aborted the signal of the last run. -/
def inertUnwritten (aborted : Bool) (_ : Bool) : List String :=
  (touch SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 [] [] aborted true 0
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 0)).filterMap (inertOf 0)

theorem case_inert (dev : Bool) : ∃ o, Case dev o (inert dev) :=
  ⟨_, .derived dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 true (stk := []) (chk := []) (d := 0) (v := .ok 0)
    (st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 2)
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv _ _ _ _ (by decide)) ⟨by simp, by simp⟩ (by simp) (by decide) ⟨rfl, rfl⟩ rfl
    ⟨[], ⟨.src 0, 0⟩, [], _, rfl, .nil _, .inl ⟨0, rfl, rfl⟩, by decide⟩⟩
theorem case_unwritten (aborted dev : Bool) : ∃ o, Case dev o (inertUnwritten aborted dev) := by
  cases aborted with
  | true => exact ⟨_, .aborted dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 true [] [] (by decide) ⟨rfl, rfl⟩ rfl⟩
  | false =>
    exact ⟨_, .unchanged dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 true (stk := []) (chk := []) (d := 0) (v := .ok 0)
      (st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 0)
      (SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv _ _ _ _ (by decide)) ⟨by simp, by simp⟩ (by simp) (by decide) rfl
      (.src (st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 0) rfl (.nil _))⟩

section async
open SvelteAsync.Full.Pkg08Async04 SvelteAsync.Full.Pkg08Async04.Examples

def world (dev : Bool) : World Int := { view := fun _ => 1, glob := fun _ => 10, id := ⟨0, 0, 0⟩, dev := dev }
/-- `{await f()}`, where `f` reads `a`, awaits and reads `b`: the read of `b` after the await. -/
def lost (dev : Bool) : E Int := resume (world dev) 1 (.ok 5) (start (world dev) (codeF (inFn .watched)))
def loss (dev : Bool) : List String := List.replicate (lost dev).warns "await_reactivity_loss"
theorem case_loss (dev : Bool) : ∃ o, Case dev o (loss dev) := ⟨_, .await (.resume _ _ _ rfl (.start _ rfl))⟩

/-- Two async deriveds; the first one resolves, and a timer task runs before the second one does. -/
def pair (dev : Bool) : Cmp Int := { two [.asy 0, .asy 1] with dev := dev }
def fall (dev : Bool) : List String :=
  let w := (wrun (pair dev) (fun _ => true) [.timer, .op (.resume 0 0 (.ok 0))]).warned
  ((w.take (w.length - (wrun (pair dev) (fun _ => true) [.op (.resume 0 0 (.ok 0))]).warned.length)).filter (· == 0)).map
    fun _ => "await_waterfall"
theorem case_fall (dev : Bool) : ∃ o, Case dev o (fall dev) := ⟨_, .waterfall (pair dev) (fun _ => true) [.op (.resume 0 0 (.ok 0))] 0⟩

end async

/-! ## Rendering -/

section events
open SvelteRender.Pkg12Events04 SvelteRender.Pkg12Events04.Examples

/-- `onping={(s = undefined)}`: the handler expression has a side effect, and its value is not a function. -/
def handlerEx : Ex := .setS 1 (.lit .undef)
def handler (dev : Bool) : List String :=
  (SvelteRender.Pkg12Events04.Examples.run (P dev false) [.create (one "onping" handlerEx), ping]).log.filterMap handlerCode

theorem setS_value {P : Pr} {s : St} {q : R} (h : Runs P (.ex .undef handlerEx) s q) (f : Nat) : q.2 ≠ .ok (.fn f) := by
  obtain ⟨n, rfl, ho⟩ := h
  rcases n with _ | _ | n
  · simp [go]
  · simp [go, handlerEx, R.andThen]
  · simp only [go, handlerEx, R.andThen, writeS]
    by_cases h1 : inDerived s = true <;> by_cases h2 : Val.undef = s.src 1 <;> simp [h1, h2]
    simp [← h2]

theorem case_handler : ∃ o t, Case true o t ∧ "event_handler_invalid" ∈ t := by
  obtain ⟨s0, q, r0, h1, h2, _⟩ := handler_reevaluated (made true false handlerEx) rfl rfl .refl (x := 0)
    (r := go (P true false) 50 (.disp (handlersAt (step (P true false) 0 (P true false).init (.create (one "onping" handlerEx))) 0
      (SvelteRender.Pkg12Events02.eventAttributeTarget "onping").type))
      (step (P true false) 0 (P true false).init (.create (one "onping" handlerEx)))) (by decide +kernel) ⟨50, rfl, by decide +kernel⟩
  refine ⟨_, _, .handler h1 (setS_value h2), ?_⟩
  rw [exact (.handler h1 (setS_value h2)), occ_true ⟨setS_value h2, .inr (.inr rfl)⟩]
  decide +kernel

end events

/-- `<select multiple bind:value={v}>`, where `v` is the string "x". -/
def select (_ : Bool) : List String :=
  when (SvelteRender.Pkg11Bindings06.selectOptions (SvelteRender.Pkg11Bindings06.Examples.E true true).S true (.str "x") false []).2
    "select_multiple_invalid_value"
theorem case_select (dev : Bool) : ∃ o, Case dev o (select dev) := ⟨_, .select dev _ _ _ _ _⟩

/-- `slide` for a node with `display: inline`. -/
def slide (dev : Bool) : List String :=
  slideNew SvelteRender.Pkg21StdlibMotion03.Cmd.execJs dev {} SvelteRender.Pkg21StdlibMotion04.Examples.inlineCall
theorem case_slide (dev : Bool) : ∃ o, Case dev o (slide dev) := ⟨_, .slide _ dev _ _⟩

/-- `mount`, `unmount` and `unmount` again. -/
def unmountTwice (dev : Bool) : List String := unmountNew dev [.mount 0, .unmount 0] 0
theorem case_unmount (dev : Bool) : ∃ o, Case dev o (unmountTwice dev) := ⟨_, .unmount dev _ _⟩

/-- `reset` called twice. -/
def resetTwice (_ : Bool) : List String := resetNew { destroyed := false, nextReset := 1, called := [] } [0] 0
theorem case_reset (dev : Bool) : ∃ o, Case dev o (resetTwice dev) := ⟨_, .reset dev _ rfl _ _⟩

/-- `createRawSnippet(() => ({ render: () => html }))`. -/
def rawRun (html : String) (dev : Bool) : List String := (rawInsert dev html.toList).2
theorem case_raw (html : String) (dev : Bool) : ∃ o, Case dev o (rawRun html dev) := ⟨_, .raw dev _⟩

/-- `<svelte:element this={tag}>` with `n` nodes in it. -/
def voidRun (tag : String) (n : Nat) (dev : Bool) : List String := voidCheck dev tag.toList (List.replicate n ())
theorem case_void (tag : String) (n : Nat) (dev : Bool) : ∃ o, Case dev o (voidRun tag n dev) := ⟨_, .void dev _ _⟩

/-! ## Hydration -/

section hydration
open SvelteSSR.Pkg18SsrHydration05

/-- The comparison of URLs of the examples, where no two texts are spellings of one URL. -/
def same : Same := fun _ a b => decide (a = b)

/-- An `img` with another `src`, and an `{@html}` tag that is empty on both sides. -/
def exE : Root := { body := [.el "img".toList [.dyn "src".toList (.var "a".toList)] [] [], .html (.var "b".toList)] }

/-- The hydration of the root `r` with other values than those of the server. -/
def hydrateOf (r : Root) (dev : Bool) : List String :=
  match hydrate exC dev r (output dev (render exS [] r {}).2) {} with
  | some x => (x.s.warns.drop 0).map hydCode
  | none => []

/-- An `img` with another `src`, and an `{@html}` tag with another value. -/
def hydration : Bool → List String := hydrateOf exR
def hydrationEmpty : Bool → List String := hydrateOf exE

theorem case_hydrateOf (r : Root) (dev : Bool) (hw : wfL r.body = true)
    (e : (hydrate exC dev r (output dev (render exS [] r {}).2) {}).map (fun x => ordinary same exC (render exS [] r {}).2 x.root) = some true) :
    ∃ o, Case dev o (hydrateOf r dev) := by
  have hD : Holds dev (render exS [] r {}).2 (output dev (render exS [] r {}).2) := by
    simpa using holds_self dev (render exS [] r {}).2 [] [] rfl
  obtain ⟨x, h, _⟩ := hydrate_new same exS exC dev [] r {} {} _ hw hD
  refine ⟨diffs same exC (render exS [] r {}).2 x.root, ?_⟩
  unfold hydrateOf
  rw [h] at e ⊢
  exact .hydrate same exS exC dev [] r {} {} _ hw hD x h (by simpa using e)
theorem case_hydration (dev : Bool) : ∃ o, Case dev o (hydration dev) :=
  case_hydrateOf exR dev (by decide) (by cases dev <;> decide +kernel)
theorem case_hydrationEmpty (dev : Bool) : ∃ o, Case dev o (hydrationEmpty dev) :=
  case_hydrateOf exE dev (by decide) (by cases dev <;> decide +kernel)

end hydration

section mismatch
open SvelteSSR.Pkg18SsrHydration04 SvelteSSR.Pkg18SsrHydration04.Ex

/-- A page with a node that the component does not have. -/
def mismatchRun (dev : Bool) : List String :=
  ((SvelteSSR.Pkg18SsrHydration04.hydrate dev none none 0 ends ends (tail "a")).1.warns.drop (tail "a").warns.length).filter
    fun c => c != "hydration_html_changed"
theorem case_mismatch (dev : Bool) : ∃ o, Case dev o (mismatchRun dev) :=
  ⟨_, .mismatch dev none none 0 ends ends (tail "a") (loadL_good _ 0 page page_good (by decide)).1
    (Nat.lt_of_lt_of_le (by decide) (loadL_good _ 0 page page_good (by decide)).2)⟩

end mismatch

/-- `hydratable('k', fn)` in a hydration, without a transferred value. -/
def missing (dev : Bool) : List String := hydratableWarns dev true ([] : List (String × Nat)) "k"
theorem case_missing (dev : Bool) : ∃ o, Case dev o (missing dev) := ⟨_, .hydratable dev true [] "k"⟩

section render
open SvelteSSR.Pkg18SsrHydration03 SvelteSSR.Pkg18SsrHydration03.Examples

/-- A render with a promise that has not settled when the content is ready. -/
def rendered (dev : Bool) : Option (Result Nat Nat Nat) := (runN tiny dev 60 (init pUnresolved 0)).renders[0]?.bind (·.result)
def unresolved (dev : Bool) : List String := ((rendered dev).map (·.warnings)).getD []
theorem case_unresolved (dev : Bool) : ∃ o, Case dev o (unresolved dev) := by
  have h : (rendered dev).map (·.err) = some none := by cases dev <;> decide +kernel
  unfold unresolved
  cases hy : rendered dev with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    unfold rendered at hy
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨_, .render tiny dev pUnresolved 0 _ (runN_reach tiny dev _ 60 _ .refl) 0 x hx y hr (by simpa using h)⟩

end render

/-- A `run` entry that writes the source that it read. -/
def legacyRuns (_ : Bool) : List String :=
  when (SvelteLegacy.LegacyFull.R1920B.runRun (S := Nat) (V := Nat) [⟨.pre, [0]⟩] (fun _ _ => [(0, 1)]) .user 0
    { env := fun _ => some 0, stale := fun _ => false, next := fun _ => false, deps := fun _ => [0], trace := [], seen := [] }).2
    "legacy_recursive_reactive_block"
theorem case_legacy (dev : Bool) : ∃ o, Case dev o (legacyRuns dev) := ⟨_, .legacyRun dev _ _ _ _ _⟩

/-! ## All codes -/

/-- The scenarios with a derivation of `Case` in both modes, by name. -/
def scenarios : List (String × (Bool → List String)) :=
  [("console", console), ("equality", equality), ("inequality", inequality), ("equality-same", equalitySame), ("search", search), ("snapshot", snapshotRun), ("mutation", mutation), ("binding", binding),
    ("assign", assign), ("check", check), ("check-proxy", checkProxy),
    ("check-function", checkAt { assignment := false }), ("check-ignored", checkAt { ignored := true }),
    ("check-this", checkAt { thisOfElement := true }), ("check-this-block", checkAt { thisOfElement := true, inBlock := true }),
    ("inert", inert), ("inert-aborted", inertUnwritten true), ("inert-unwritten", inertUnwritten false), ("loss", loss), ("waterfall", fall),
    ("select", select), ("slide", slide), ("unmount", unmountTwice), ("reset", resetTwice), ("void", voidRun "br" 1), ("void-empty", voidRun "br" 0),
    ("void-other", voidRun "b" 1), ("hydration", hydration), ("hydration-empty", hydrationEmpty), ("mismatch", mismatchRun), ("missing", missing),
    ("unresolved", unresolved), ("legacy-run", legacyRuns), ("raw-text", rawRun " x "),
    ("raw-two", rawRun "<b></b><i></i>"), ("raw-one", rawRun " <b></b> ")]

attribute [local irreducible] hydration hydrationEmpty mismatchRun unresolved in
theorem scenarios_cases : ∀ x ∈ scenarios, ∀ dev, ∃ o, Case dev o (x.2 dev) := by
  unfold scenarios
  refine List.forall_mem_cons.mpr ⟨case_console, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_compare false (.ho 1), ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_compare true (.ho 1), ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_compare false (.prx 0), ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_search, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_snapshot, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_mutation, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_binding, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_assign, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_check {}, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_checkProxy, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_check { assignment := false }, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_check { ignored := true }, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_check { thisOfElement := true }, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_check { thisOfElement := true, inBlock := true }, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_inert, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_unwritten true, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_unwritten false, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_loss, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_fall, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_select, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_slide, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_unmount, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_reset, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_void "br" 1, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_void "br" 0, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_void "b" 1, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_hydration, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_hydrationEmpty, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_mismatch, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_missing, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_unresolved, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_legacy, ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_raw " x ", ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_raw "<b></b><i></i>", ?_⟩
  refine List.forall_mem_cons.mpr ⟨case_raw " <b></b> ", ?_⟩
  exact fun x hx => by cases hx

/-- A text is not one element. -/
theorem raw_text : rawRun " x " true = ["invalid_raw_snippet_render"] := by
  have h : trim " x ".toList = SvelteSSR.serList (L := Unit) [.text "x".toList] := by decide +kernel
  unfold rawRun rawInsert
  rw [h, SvelteSSR.Pkg18SsrHydration02.parse_top (L := Unit) [.text "x".toList] (by decide +kernel)]
  rfl

/-- **Every runtime warning of Annex C is required by some run**: the hypotheses of the constructor of `Case` for the code can
    hold together with its condition, and the warning is emitted. -/
theorem covered : ∀ c ∈ warningCodes, ∃ dev o t, Case dev o t ∧ c ∈ t := by
  have all : ∀ c ∈ warningCodes, c = "event_handler_invalid" ∨ c = "invalid_raw_snippet_render" ∨ ∃ x ∈ scenarios, c ∈ x.2 true ∨ c ∈ x.2 false := by decide +kernel
  intro c hc
  rcases all c hc with rfl | rfl | ⟨x, hx, h | h⟩
  · obtain ⟨o, t, h1, h2⟩ := case_handler
    exact ⟨_, o, t, h1, h2⟩
  · obtain ⟨o, h1⟩ := case_raw " x " true
    exact ⟨_, o, _, h1, by rw [raw_text]; exact List.mem_singleton.mpr rfl⟩
  · obtain ⟨o, h1⟩ := scenarios_cases x hx true
    exact ⟨_, o, _, h1, h⟩
  · obtain ⟨o, h1⟩ := scenarios_cases x hx false
    exact ⟨_, o, _, h1, h⟩

end SvelteStatic.Pkg00Front09
