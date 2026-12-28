/-
  Annex D.5 (SvelteStatic), work package 00-front-17: scenarios without a warning, and the same operations with one
  (conformance.runtime.no-other-warnings).

  Each scenario is a run of an operation of `Pkg00Front17Warn.Op`, so the hypotheses of every constructor hold together; the
  command `runtime-throws` runs them, and a component with the same operation is a generated test. `quiet_ops`: each of them is
  such an operation in both modes.
-/
import SvelteStatic.Pkg00Front17Warn
import SvelteStatic.Pkg00Front09Scenarios
import SvelteSSR.Pkg02Markup15Examples
import SvelteSSR.Pkg16SpecialElements07Examples
import SvelteReactivity.Pkg10TemplateTags14Examples
import SvelteReactivity.Pkg06Props08Examples

namespace SvelteStatic.Pkg00Front17Quiet

open SvelteStatic.Pkg00Front09 SvelteStatic.Pkg00Front17WarnState SvelteStatic.Pkg00Front17Warn

/-- The comment that ignores `c`. -/
def ignore (c : String) : List String := [" svelte-ignore " ++ c ++ " "]

theorem ignoring {c : String} (hc : c ∈ SvelteSSR.Pkg02Markup15.runtimeCodes) :
    ∃ d ∈ ignore c, SvelteStatic.Pkg02Markup05.Ignoring true d c := by
  refine (SvelteSSR.Pkg02Markup15.flag_iff (SvelteSSR.Pkg02Markup15.runtime_known _ hc)).mp ?_
  revert c; decide +kernel

section state
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg06Props06.Examples (h1 key ka num)
open SvelteSSR.Pkg02Markup15 (flag)

/-- `list.includes(x)`, where the only element of `list` is the state proxy 0 of the object 1. -/
def search (o item : Pkg00Front09.V) (dev : Bool) : List String :=
  newWarns (includesQ (env dev) true true o item .includes none) eqv srcArr hArr
theorem op_search (o item : Pkg00Front09.V) (dev : Bool) : ∃ o', Op dev o' (search o item dev) :=
  ⟨_, .search (env dev) (env_silent dev).fns true true o item .includes none _ _ _⟩

/-- `(p.a = v)`, whose value is used or not. `h2`: the object 0 is an ordinary object. -/
def assign (o v : Pkg00Front09.V) (used dev : Bool) : List String :=
  newWarns (assignQ (env dev) SvelteReactivity.Pkg04State05.Cmd.J true used o ka (M.pure v) .assign) eqv src h2
theorem op_assign (o v : Pkg00Front09.V) (used dev : Bool) : ∃ o', Op dev o' (assign o v used dev) :=
  ⟨_, .assign (env dev) (env_silent dev) _ true used o ka (.pure _) .assign _ _ _⟩

/-- `$state.snapshot(v)`, with comments. -/
def snapshotOf (cs : List String) (v : Pkg00Front09.V) (dev : Bool) : List String := newWarns (snapshotAt (env dev) true cs 3 v) eqv src h1
theorem op_snapshot (cs : List String) (v : Pkg00Front09.V) (dev : Bool) : ∃ o, Op dev o (snapshotOf cs v dev) :=
  ⟨_, .snapshot (env dev) (env_silent dev).fns true cs 3 v _ _ _⟩

/-- The mutation `value.a = 5` of a prop, or `rest.value.a = 5` of a member of a rest object, with comments. -/
def write (cs : List String) (rest : Bool) : Mutation PV :=
  ⟨if rest then .rest key else .prop field, [], ⟨.name, ka⟩, .assign (num 5), flag true cs "ownership_invalid_mutation"⟩
/-- The child to which the parent passes `v`. -/
def childOf (v : Pkg00Front09.V) (dev : Bool) : Inst PV := ⟨[(key, .value v)], dev, true, true, false⟩
def mutationOf (cs : List String) (rest : Bool) (dev : Bool) : List String :=
  newWarns (Pkg06Props06.mutate (env dev) (childOf (.prx 0) dev) (write cs rest)) eqv src h1
/-- The parent passes `undefined`: the assignment throws. -/
def mutationThrows (dev : Bool) : List String :=
  newWarns (Pkg06Props06.mutate (env dev) (childOf .undef dev) (write [] false)) eqv src h1

theorem kw_child (v : Pkg00Front09.V) (dev : Bool) (k : PKey) : KeepW (propGet (childOf v dev).args k) :=
  SvelteReactivity.Pkg06Props06.Examples.keepW_args (.value v) (.pure _) k
theorem child_quiet (v : Pkg00Front09.V) (dev : Bool) (r : Root PV) : notified (childOf v dev) r = none := by
  cases r with
  | rest k => rfl
  | prop d =>
    unfold notified setterOf childOf argOf argOf
    dsimp only
    by_cases h : key = d.key <;> simp [h]

theorem op_ignored (dev : Bool) : ∃ o, Op dev o (mutationOf (ignore "ownership_invalid_mutation") false dev) := by
  show ∃ o, Op (childOf (.prx 0) dev).dev o _
  exact ⟨_, .mutationQuiet (m := write (ignore "ownership_invalid_mutation") false) (env dev) (env_silent dev) (kw_child _ dev) trivial (fun d set v h => by rw [child_quiet] at h; cases h)
    true (ignore "ownership_invalid_mutation") rfl (.inr (ignoring (by decide))) _ _ _⟩
theorem op_rest (dev : Bool) : ∃ o, Op dev o (mutationOf [] true dev) := by
  show ∃ o, Op (childOf (.prx 0) dev).dev o _
  exact ⟨_, .mutationQuiet (m := write [] true) (env dev) (env_silent dev) (kw_child _ dev) trivial (fun d set v h => by rw [child_quiet] at h; cases h)
    true [] rfl (.inl fun d h => by cases h) _ _ _⟩
theorem op_throws (dev : Bool) : ∃ o, Op dev o (mutationThrows dev) := by
  show ∃ o, Op (childOf .undef dev).dev o _
  exact ⟨_, .mutationThrew (m := write [] false) (env dev) (env_silent dev) (kw_child _ dev) trivial (fun d set v h => by rw [child_quiet] at h; cases h)
    (by cases dev <;> exact ⟨_, _, rfl⟩)⟩

/-- `<Grandchild bind:value />` with comments. -/
def bindingOf (cs : List String) (dev : Bool) : List String :=
  newWarns (bindChild (env dev) (child dev) field (flag true cs "ownership_invalid_binding")) eqv src h1
theorem op_binding (cs : List String) (dev : Bool) : ∃ o, Op dev o (bindingOf cs dev) := by
  show ∃ o, Op (child dev).dev o _
  exact ⟨_, .binding (I := child dev) (d := field) (env dev) (keepW_readLocal (kw_prop dev) _) true cs _ _ _⟩

/-- `<input bind:value={o.a} />` with comments, where `o` is not a state proxy. -/
def checkOf (cs : List String) (dev : Bool) : List String :=
  checkSite (env dev) { ({} : BindSite) with ignored := flag true cs "binding_property_non_reactive" } true eqv ka [⟨.ho 1, false, h1, src⟩]
theorem op_check (cs : List String) (dev : Bool) : ∃ o, Op dev o (checkOf cs dev) := ⟨_, .check (env dev) {} true cs true _ ka _⟩

/-- `mutationUndefined`: a prop with a fallback to which the parent passes `undefined`; the program with an operation that completes. -/
example : ∃ h1' B σ1 h3, (Pkg06Props06.mutate (env true) (prod (childOf .undef true))
      ⟨.prop { field with fallback := some (.prx 0) }, [], ⟨.name, ka⟩, .assign (num 5), false⟩ h1).exec eqv src = (.ok () h1', B, σ1) ∧
    ((propGet (childOf .undef true).args field.key h1').exec eqv σ1).1 = .ok .undef h3 := ⟨_, _, _, _, rfl, rfl⟩
end state

/-- A read of a derived whose owner is live, after a write. -/
def live (aborted : Bool) (_ : Bool) : List String :=
  (touch SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 [] [] aborted true 0
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st false false (some (.ok 0)) 2)).filterMap (inertOf 0)
theorem op_live (aborted dev : Bool) : ∃ o, Op dev o (live aborted dev) :=
  ⟨_, .live dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 [] [] aborted true 0 (d := 0)
    (st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st false false (some (.ok 0)) 2) (by decide) (by cases aborted <;> rfl)⟩
/-- The first read of a derived whose owner is destroyed. -/
def first (_ : Bool) : List String :=
  (touch SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 [] [] false true 0
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false none 2)).filterMap (inertOf 0)
theorem op_first (dev : Bool) : ∃ o, Op dev o (first dev) :=
  ⟨_, .first dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 true (stk := []) (chk := []) (d := 0)
    (SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv _ _ _ _ (by decide)) ⟨by simp, by simp⟩ (by simp) (by decide) rfl⟩

section threw
open SvelteReactivity.Pkg05DerivedEffects03 SvelteReactivity.Pkg05DerivedEffects03.Ex

/-- A derived 1 whose owner is paused and that reads the derived 0; the function of the derived 0 throws. -/
def stThrows : St Nat String :=
  let s := st true false (some (.ok 0)) 2
  { s with ders := SvelteReactivity.fset (SvelteReactivity.fset s.ders 0 ⟨.throw "x", some 0, none, 0, []⟩) 1 ⟨readS0, some 0, some (.ok 0), 1, [⟨.der 0, 0⟩]⟩, nd := 2,
           effs := fun _ => { kind := .plain, parent := none, ran := false, dead := false, inert := true, fn := .ret 0 } }
def threw (_ : Bool) : List String := (touch c 5 [] [] false true 1 stThrows).filterMap (inertOf 1)
theorem op_threw (dev : Bool) : ∃ o, Op dev o (threw dev) :=
  ⟨_, .threw dev c 5 true (stk := []) (chk := []) (d := 1) (st := stThrows) (by decide) (.inr ⟨by simp [stThrows, SvelteReactivity.fset], rfl⟩)⟩
end threw

section async
open SvelteAsync.Full.Pkg08Async04

/-- The scenario `waterfall` of `Pkg00Front09Scenarios.lean`, with comments at the first declaration. -/
def fallOf (cs : List String) (dev : Bool) : List String :=
  ((wrun (pair dev) (SvelteSSR.Pkg02Markup15.watched true (fun j => if j = 0 then cs else []) (fun _ => true))
    [.timer, .op (.resume 0 0 (.ok 0))]).warned.filter (· == 0)).map fun _ => "await_waterfall"
theorem op_fall (dev : Bool) : ∃ o, Op dev o (fallOf (ignore "await_waterfall") dev) :=
  ⟨_, .waterfall (pair dev) true (fun j => if j = 0 then ignore "await_waterfall" else []) (fun _ => true) _ (j := 0)
    (ignoring (by decide))⟩
end async

section events
open SvelteRender.Pkg12Events04 SvelteRender.Pkg12Events04.Examples

/-- `onping={f}`, where `f` is a state variable that holds a function; and where it is `undefined`. -/
def handlerOf (e : Ex) (dev : Bool) : List String :=
  (SvelteRender.Pkg12Events04.Examples.run (P dev false) [.create (one "onping" e), ping]).log.filterMap handlerCode

/-- A handler expression whose value is a function: every dispatch is an operation of `Op`. -/
theorem op_handler {P : Pr} {s : St} {x y : Nat} {name : String} {e : Ex} {h : HFn} {s0 : St} {q r0 r : R}
    (hh : Handled P s x y name e h s0 q r0 r) {f : Nat} (hf : q.2 = .ok (.fn f)) :
    ∃ r1, Runs P (.call f (.el y)) q.1 r1 ∧ Op P.dev [] ((r0.1.log.drop r1.1.log.length).filterMap handlerCode) := by
  obtain ⟨r1, h1, _⟩ := hh.calls hf
  exact ⟨r1, h1, .handler hh hf h1⟩
end events

section hydration
open SvelteSSR.Pkg02Markup15 SvelteSSR.Pkg02Markup15.Ex
open SvelteSSR.Pkg11Bindings04.Cmd (js)
open SvelteRender.Tiny (TV)

/-- `<img src={v} />` and `{@html v}`, each after a comment with the data `cs`. -/
def page (cs : List String) : List Nd :=
  let c := cs.map Nd.comment
  c ++ [.el 1 .html "img" [.attr "src" (.expr (js "v"))] []] ++ c ++ [.html 2 (js "v")]

/-- `a.png` and `/a.png` are spellings of one URL. -/
def urls : MCtx TV := Cmd.ctx [("a.png", some "h/a.png"), ("/a.png", some "h/a.png"), ("b.png", some "h/b.png")]

/-- The hydration of the page with the value `b`, when the server rendered it with `a`. -/
def hydrated (cs : List String) (a b : String) : HR TV (List DT × List Adopted) :=
  match SvelteSSR.Pkg02Markup15.sL urls SvelteSSR.Cmd.modelMarkers [("v", .val (.str a))] (page cs) with
  | .ok ds => hydrate urls SvelteSSR.Cmd.modelMarkers true [("v", .val (.str b))] (page cs) (loadL 0 ds).1
  | .error _ => .error .mismatch

/-- No tag of the hydration is empty on the client only. -/
def filled : Adopted → Bool
  | .html _ _ s c => c != "" || s == ""
  | _ => true

/-- The warnings of the hydration, if no tag is empty on the client only (html-tag.hydrate.warning leaves that case open). -/
def hydration (cs : List String) (a b : String) (dev : Bool) : List String :=
  match hydrated cs a b with
  | .ok r => if r.2.all filled then (SvelteSSR.Pkg02Markup15.warnings urls dev r.2).map Warn.code else []
  | .error _ => []

theorem op_hydration (cs : List String) (a b : String) (dev : Bool) : ∃ o, Ops dev o (hydration cs a b dev) := by
  unfold hydration
  cases h : hydrated cs a b with
  | error e => exact ⟨_, .nil⟩
  | ok r =>
    dsimp only
    split
    · rename_i hf
      unfold hydrated at h
      split at h
      · obtain ⟨css, _, h'⟩ := hydration_ops (D' := r.1) (recs := r.2) dev h fun x hx p i s c e hc => by
          have := List.all_eq_true.mp hf x hx
          subst e; subst hc
          simpa [filled] using this
        exact ⟨_, h'⟩
      · cases h
    · exact ⟨_, .nil⟩

-- the hydrations have the records that the scenarios are about
#guard hydration [] "a.png" "b.png" true = ["hydration_attribute_changed", "hydration_html_changed"]
#guard hydration (ignore "hydration_html_changed") "a.png" "b.png" true = ["hydration_attribute_changed"]
end hydration

section render
open SvelteSSR.Pkg18SsrHydration03 SvelteSSR.Pkg18SsrHydration03.Examples

/-- A render that fails with a promise that has not settled. -/
def pFailed : List S := [.render [.call "a" (ret 304) true, .call "k" (thr 1) false]]
def rendered (dev : Bool) : Option (Result Nat Nat Nat) := (runN tiny dev 60 (init pFailed 0)).renders[0]?.bind (·.result)
def failed (dev : Bool) : List String := ((rendered dev).map (·.warnings)).getD []
theorem op_failed (dev : Bool) (h : (rendered dev).map (·.err.isSome) = some true) : Op dev [] (failed dev) := by
  unfold failed
  cases hy : rendered dev with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    unfold rendered at hy
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hy
    exact .failed tiny dev pFailed 0 _ (runN_reach tiny dev _ 60 _ .refl) 0 x hx y hr (fun e => by simp [e] at h)
theorem op_clobbered : Op true [] (failed true) := op_failed true (by decide +kernel)
end render

section debug
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State11 SvelteReactivity.Pkg10TemplateTags14
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg10TemplateTags14.Examples (s2 objs)
open SvelteReactivity.Pkg04State11.Cmd (ctxOf)

/-- The first run of `{@debug f, x, g}`, where `f` and `g` are functions and `x` is a number, or throws when it is read. -/
def debugArgs (bad : Bool) : List (Arg PV) :=
  [⟨"f", M.pure (.ext 6)⟩, ⟨"x", if bad then M.throw .typeError else M.pure (.prim (.num 1))⟩, ⟨"g", M.pure (.ext 6)⟩]
def debugged (bad dev : Bool) : List String :=
  (runTag (ctxOf objs dev [] 2 3 4 5) .runes 0 ⟨debugArgs bad, true, ⟨[], s2.cur, true⟩⟩ s2).2.h.warns.drop s2.h.warns.length
theorem op_debugged (bad dev : Bool) : ∃ o, Pkg00Front17Warn.Op dev o (debugged bad dev) := by
  show ∃ o, Pkg00Front17Warn.Op (ctxOf objs dev [] 2 3 4 5).E.dev o _
  refine ⟨_, .debug (Pkg04State11.Examples.env_mute objs dev [] 5) .runes 0 _ _ fun a ha => ?_⟩
  simp only [debugArgs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact fun _ => rfl
  · cases bad <;> exact fun _ => rfl
  · exact fun _ => rfl

/-- The copies of `$inspect(o, f)`, where `f` is a function. -/
def inspected (_ : Bool) : List String :=
  newWarns (Pkg06Props08.snapC Pkg06Props08.Examples.C [.prx 0, .ext 7]) (Pkg06Props08.eqs Pkg06Props08.Examples.E) Pkg06Props08.Examples.σ0 Pkg06Props08.Examples.hp
theorem op_inspected (dev : Bool) : ∃ o, Pkg00Front17Warn.Op dev o (inspected dev) :=
  ⟨_, .inspect dev Pkg06Props08.Examples.C
    (Pkg06Props08.Examples.fnCase (Q := fun m => SvelteReactivity.Pkg06Props06.KeepW m) (.pure _) (.pure _)) _ _ _ _⟩
end debug

/-- A teardown function reads a derived whose owner is destroyed, after a write. -/
def teardown (_ : Bool) : List String :=
  let st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st true false (some (.ok 0)) 2
  ((SvelteReactivity.Pkg05DerivedEffects03.runTd SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 0 (.read (.der 0) fun _ => .ret 0) st).1.log.drop
    st.log.length).filterMap (inertOf 0)
theorem op_teardown (dev : Bool) : ∃ o, Op dev o (teardown dev) :=
  ⟨_, .teardown dev SvelteReactivity.Pkg05DerivedEffects03.Ex.c 5 0 _ (SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv _ _ _ _ (by decide)) 0⟩

section head
open SvelteSSR.Pkg16SpecialElements07 SvelteSSR.Pkg16SpecialElements07.Ex

/-- Hydration of a page none of whose head content is in the document. -/
def headMissing (_ : Bool) : List String := if (hydrate (E "1" [1]) ['A'] body (P []) 100).warned then ["hydration_mismatch"] else []
theorem op_head (dev : Bool) : ∃ o, Op dev o (headMissing dev) := ⟨_, .head dev none_page⟩
end head

/-- The scenarios of the command, by name. -/
def scenarios : List (String × (Bool → List String)) :=
  [("search", search (.prx 2) (.ho 1)), ("search-found", search (.prx 2) (.prx 0)), ("search-throws", search .undef (.ho 1)),
    ("assign", assign (.prx 0) (.ho 0) true), ("assign-statement", assign (.prx 0) (.ho 0) false), ("assign-proxy", assign (.prx 0) (.prx 0) true),
    ("assign-throws", assign .undef (.ho 0) true),
    ("snapshot", snapshotOf [] (.ext 7)), ("snapshot-ignored", snapshotOf (ignore "state_snapshot_uncloneable") (.ext 7)),
    ("mutation-ignored", mutationOf (ignore "ownership_invalid_mutation") false), ("mutation-rest", mutationOf [] true),
    ("mutation-throws", mutationThrows),
    ("binding", bindingOf []), ("binding-ignored", bindingOf (ignore "ownership_invalid_binding")),
    ("check", checkOf []), ("check-ignored", checkOf (ignore "binding_property_non_reactive")),
    ("derived-live", live false), ("derived-aborted", live true), ("derived-first", first), ("derived-throws", threw),
    ("waterfall-ignored", fallOf (ignore "await_waterfall")),
    ("hydration", hydration [] "a.png" "b.png"), ("hydration-same-url", hydration [] "a.png" "/a.png"),
    ("hydration-src-ignored", hydration (ignore "hydration_attribute_changed") "a.png" "b.png"),
    ("hydration-html-ignored", hydration (ignore "hydration_html_changed") "a.png" "b.png"),
    ("debug", debugged false), ("debug-throws", debugged true), ("inspect", inspected), ("derived-teardown", teardown), ("head-missing", headMissing),
    ("handler", handlerOf handlerEx), ("handler-function", handlerOf (.func true 1)), ("handler-undefined", handlerOf (.sv 0)),
    ("render-failed", failed)]

attribute [local irreducible] hydration hydrated failed debugged inspected teardown headMissing in
/-- The scenarios before the handlers are programs of `Op` in both modes (the handlers: `op_handler`, and `Case.handler`;
    the failed render: `op_clobbered`). -/
theorem quiet_ops : ∀ x ∈ scenarios.take 30, ∀ dev, ∃ o, Ops dev o (x.2 dev) := by
  have one : ∀ {f : Bool → List String}, (∀ dev, ∃ o, Op dev o (f dev)) → ∀ dev, ∃ o, Ops dev o (f dev) := fun h dev =>
    let ⟨o, h⟩ := h dev; ⟨o, .one h⟩
  unfold scenarios
  simp only [List.take_succ_cons, List.take_zero]
  refine List.forall_mem_cons.mpr ⟨one (op_search _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_search _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_search _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_assign _ _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_assign _ _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_assign _ _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_assign _ _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_snapshot _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_snapshot _ _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_ignored, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_rest, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_throws, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_binding _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_binding _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_check []), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_check (ignore "binding_property_non_reactive")), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_live _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_live _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_first, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_threw, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_fall, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun dev => op_hydration _ _ _ dev, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun dev => op_hydration _ _ _ dev, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun dev => op_hydration _ _ _ dev, ?_⟩
  refine List.forall_mem_cons.mpr ⟨fun dev => op_hydration _ _ _ dev, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_debugged _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one (op_debugged _), ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_inspected, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_teardown, ?_⟩
  refine List.forall_mem_cons.mpr ⟨one op_head, ?_⟩
  exact fun x hx => by cases hx

#guard debugged false true = ["state_snapshot_uncloneable", "state_snapshot_uncloneable"] && debugged true true = ["state_snapshot_uncloneable"]
#guard debugged false false = [] && inspected true = [] && teardown true = []
#guard failed true = [] && failed false = []
#guard handlerOf (.func true 1) true = [] && handlerOf handlerEx true = ["event_handler_invalid"]

end SvelteStatic.Pkg00Front17Quiet
