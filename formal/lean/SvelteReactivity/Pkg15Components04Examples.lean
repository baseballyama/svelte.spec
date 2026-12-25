/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): examples that satisfy the
  hypotheses of the theorems of the package together (sec-component-props-layers,
  sec-createcomponentprops, sec-instantiatecomponent), and counterexamples where a hypothesis fails.

  The program: a component element `<Child a={n} {...s} />` with a state variable `n` and a state proxy
  `s`, whose instance (0) has two effects: 1 reads the prop `a`, and 2 reads the prop `k`, which `s` does
  not have.
-/
import SvelteReactivity.Pkg15Components04Quiet
import SvelteReactivity.Pkg15Components04Element
import SvelteReactivity.Pkg15Components04Command

namespace SvelteReactivity.Pkg15Components04.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd
open SvelteCore (Js AttrItem Attribute Directive Span)

/-- An environment without objects outside the runtime (sec-component-props-layers). -/
def E : Env XP := envN [] [] 1

/-- The host of the program: `n` reads the source 1, `s` is the state proxy 0, `null` is null (sec-component-props-layers). -/
def I : Host XP where
  ev e := if e.text = "n" then getVar 1 else if e.text = "s" then M.pure (.prx 0) else M.pure (.prim .null)
  once e := decide (e.text = "null")
  str := .str
  tt := .bool true
  isNull p := decide (p = .null)
  toStr v := match v with
    | .prim p => M.pure (Pkg15Components04.Cmd.primStr p)
    | _ => M.pure ""
  bget _ := getVar 1
  bset _ v := setVar E 1 true v
  att _ := 0

/-- A position, which nothing reads (sec-component-props-layers). -/
def sp : Span := ⟨0, 0⟩
/-- An expression with the source text `t` (sec-component-props-layers). -/
def js (t : String) : Js := ⟨.expression, sp, t⟩
/-- `a={n}` (sec-component-props-layers). -/
def a : Attribute := ⟨"a", sp, .expression (js "n") false sp, sp⟩
/-- `{...s} a={n}`: the attribute is the last definition of its name (sec-component-props-layers). -/
def items : List AttrItem := [.spread (js "s") sp, .attribute a]

/-- The hypothesis of `attribute_prop` and `attribute_live` holds for `a={n}`, and that of
  `attribute_prop_once` for `b={null}`. -/
theorem gives : Gives (P := XP) [.spread (js "s") sp] a [] [] :=
  ⟨by decide, by simp, by simp [NoBind], by simp⟩

theorem not_once : attrOnce I a.value = false := by decide

theorem once : attrOnce I (.expression (js "null") false sp) = true := by decide

/-- A spread attribute after the attribute is excluded by `Gives`: `{...s}` could have the name `a`. -/
theorem gives_needs_last : ¬ Gives (P := XP) [] a [.spread (js "s") sp] [] :=
  fun h => h.after _ (List.mem_singleton.mpr rfl)

/-- The hypothesis of `attr_concat`: a value with a text and an expression. -/
theorem concat_form : (SvelteCore.AttrValue.chunks .double [.text "x" "x" sp, .expression (js "n") sp]).singleExpression? =
    none := rfl

/-- `Unquote` relates `a="{n}"` and `a={n}` (the hypothesis of `unquote_create`). -/
theorem unquoted : UnquoteAll [.attribute ⟨"a", sp, .chunks .double [.expression (js "n") sp], sp⟩] [.attribute a] :=
  .cons (.quoted "a" sp sp sp sp sp sp .double (js "n") false) .nil

/-- The hypotheses of `custom_key`: `--x` starts with two hyphens, and `-x` does not. -/
theorem custom_names : isCustom "--x" = true ∧ isCustom "-x" = false := by decide

/-- Names that differ in case are different keys (`keyOf_injective`), and so are `1` and `01`. -/
theorem keys_differ : keyOf "class" ≠ keyOf "Class" ∧ keyOf "1" ≠ keyOf "01" :=
  ⟨fun h => absurd (keyOf_injective h) (by decide), fun h => absurd (keyOf_injective h) (by decide)⟩

/-! ### A binding with the name of an instance export -/

/-- `bind:value={n}` (sec-component-props-layers). -/
def d : Directive := ⟨.bind, "value", [], some (.expression (js "n") false sp), sp, sp⟩

/-- A child that declares `a`, assigns it, and exports `value` (sec-component-props-layers). -/
def C : Child XP := ⟨[keyOf "a"], fun A => M.bind (A.get (keyOf "a")) (fun v => M.pure [(keyOf "value", v)])⟩

/-- The hypothesis of `bind_export` holds of this child. -/
theorem not_declared : keyOf d.name ∉ C.declared := by
  simp only [C, List.mem_singleton]
  exact fun h => absurd (keyOf_injective h) (by decide)

/-- A child that declares the name and assigns it: the hypothesis fails, and the directive makes a
  difference, because the parent's binding is assigned (sec-component-props-layers). -/
def C' : Child XP := ⟨[keyOf "value"], fun A => M.bind (A.set (keyOf "value") (.prim (.int 7))) (fun _ => M.pure [])⟩

/-- The memory of the example: `n` is the source 1 and holds 1, and `s` is the state proxy 0 of `{}` (sec-component-props-layers). -/
def h0 : H XP := ⟨[⟨.ho 0, [], 2, false, 0⟩], [.ord false [] 0], 3, none, 0, false, [], [], [], [(1, .js (.prim (.int 1))), (2, .ver 0)]⟩

/-- The values of the sources at the start: only the memory cell is written (sec-component-props-layers). -/
def σ0 : Nat → SV XP := fun i => if i = cell then .mem h0 else .unset

/-- The writes that a program performs (sec-component-props-layers). -/
def writes {α : Type} (m : M XP α) : List Nat :=
  ((m h0).exec (fun _ => svEq O) σ0).2.1.filterMap (fun a => match a with | .set i _ => some i | _ => none)

#guard writes (instantiate E I C' [.directive d] []) = [1]
#guard writes (instantiate E I C [.directive d, .attribute a] []) = []

/-! ### The machine -/

/-- The layers of the props object (sec-component-props-layers). -/
def L : List (Entry XP) := assemble I items [] ++ items.filterMap (bindEntry I) ++ []

/-- No expression of the start tag is evaluated once (the hypothesis of `create_nothing`), so the
  creation gives `L` and does nothing. -/
theorem created (h : H XP) : createProps I items [] h = .ret (.ok L h) := create_nothing I items [] rfl h

/-- The instance (0), which creates the props object untracked, and its effects: 1 reads the prop `a`, 2
  reads the prop `k`, and 3 the keys (sec-component-props-layers). -/
def g : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => match e with
    | 0 => react .effect (M.bind (untrack (M.bind (createProps I items []) (fun _ => M.pure ()))) (fun _ => M.pure ()))
    | 1 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (propsGet E L (keyOf "a")) (fun _ => M.pure ())))
    | 2 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (propsGet E L (keyOf "k")) (fun _ => M.pure ())))
    | _ => react .effect (M.bind (M.pure ()) (fun _ => M.bind (propsKeys E L) (fun _ => M.pure ()))), 4,
    fun e => if e = 0 then none else some 0, fun e => if e = 0 then .branch else .user, fun _ _ => none,
    some (fun _ => svEq O), none, fun _ => false, .spec⟩

theorem acyclic : g.Acyclic := fun _ => trivial

/-- The instance and its ancestors: the effect 0 (sec-component-props-layers). -/
def S : Nat → Prop := fun x => x = 0

/-- The hypothesis `Up` of `flush_kept`, `update_reaches`. -/
theorem up : Up g S := ⟨fun x p hx hp => by subst hx; simp [g] at hp, fun _ _ => rfl⟩

/-- The state after the first flush, which creates the instance: it is reachable (`start_reachable`) (sec-component-props-layers). -/
def start : St (SV XP) := endState (flush g 10 (init g σ0))

theorem start_reachable (h : flush g 10 (init g σ0) = .ok start) : SReach g start := .flushOk 10 (.init σ0 h0 rfl) h

/-- Whether a flush completes (sec-component-props-layers). -/
def isOk {V : Type} : Outcome V → Bool
  | .ok _ => true
  | _ => false

#guard isOk (flush g 10 (init g σ0))
-- the hypotheses of `kept_reachable` for `S`: the instance exists, is clean and has no dependency
#guard start.dead 0 = false && (start.effDeps 0).isEmpty && start.effStatus 0 = .clean
-- the effects of the child exist, are not held, and have the dependencies of the theorems: `n` for the
-- prop `a`; the source of the missing key `k` (created by the read) for the prop `k`; [[Version]] (2) for
-- the keys
#guard sigs (start.effDeps 1) = [.src 1]
#guard sigs (start.effDeps 2) = [.src 3]
#guard sigs (start.effDeps 3) = [.src 2]
#guard [1, 2, 3].all (fun e => start.live e && !(start.held.contains e))

/-- The memory of a state. -/
def mem (st : St (SV XP)) : H XP := memOf st

-- the key `k` of the proxy has the source 3 after the read (`phas_tracks`)
#guard ((prxAt (mem start) 0).map (fun r => srcOf r.sources (keyOf "k"))) = some (some 3)

/-- The effects that run in the flush after an operation of the parent, and those that it creates or
  destroys (sec-component-props-layers). -/
def after (body : M XP Unit) : List Nat × List Nat :=
  let st := endState (flush g 10 (topRun g (top body) start))
  let ev := st.ev.drop start.ev.length
  (ev.filterMap (fun e => match e with | .run x _ => some x | _ => none),
    ev.filterMap (fun e => match e with | .create x => some x | .destroy x => some x | _ => none))

-- `n = 2` runs the reader of `a` only; adding `k` to `s` runs the reader of `k` and that of the keys;
-- the instance is not created again
#guard after (setVar E 1 false (.prim (.int 2))) = ([1], [])
#guard after (pset E 0 (keyOf "k") (.prim (.int 5))) = ([2, 3], [])
-- the hypothesis `NewValue` is needed: assigning the current value runs nothing
#guard after (setVar E 1 false (.prim (.int 1))) = ([], [])

/-- The hypothesis `NewValue` of `setVar_reads` and `pset_reads` holds for `n = 2`. -/
theorem new_value : NewValue (fun _ => svEq O) E (endRun h0) σ0 1 (.prim (.int 2)) := by
  intro w h' hw
  simp [proxify, proxifyO, isStateProxy, kindOf, M.pure] at hw
  obtain ⟨rfl, rfl⟩ := hw
  exact ⟨rfl, fun _ => by simp [M.initOf, endRun, h0]⟩

/-- The hypotheses of `phas_tracks`, `pget_tracks`, `spread_live` and `mount_live` about the key `k` of the
  state proxy, at the start of a run: it is `Trackable` and not owned by the run, in a fresh memory. -/
theorem trackable : prxAt (startRun .effect h0) 0 = some ⟨.ho 0, [], 2, false, 0⟩ ∧
    inReaction (startRun .effect h0) = true ∧
    Trackable E (startRun .effect h0) ⟨.ho 0, [], 2, false, 0⟩ (keyOf "k") ∧
    NotOwn (startRun .effect h0) ⟨.ho 0, [], 2, false, 0⟩ (keyOf "k") ∧ Fresh (startRun .effect h0) σ0 := by
  refine ⟨rfl, rfl, Or.inr (Or.inl ?_), ⟨rfl, by simp [srcOf], by simp [ownAs]⟩, ?_⟩
  · simp [tHas, tGop, startRun, h0, propOf, E, envN, tOracle, chain]
  · refine ⟨fun s hs => ?_, by simp [startRun, h0], by simp [startRun], by simp [startRun, h0]⟩
    have : s ≠ cell := by
      simp only [startRun, h0] at hs
      show s ≠ 0
      omega
    simp [σ0, this]

/-- The props of the program at the start: `k` is missing, and `a` is 1 (sec-component-props-layers). -/
def show' (m : M XP (XJ XP)) : Option (XJ XP) :=
  match ((m h0).exec (fun _ => svEq O) σ0).1 with | .ok v _ => some v | .err _ _ => none

#guard show' (propsGet E L (keyOf "a")) = some (.prim (.int 1))
#guard show' (propsGet E L (keyOf "k")) = some .undef

/-- The oracle of the example satisfies the laws of ordinary objects (`own_property`,
  `untracked_property`, `mount_empty`). -/
theorem laws : TLaws E.T := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [E, envN, tOracle, chain]

/-- The hypotheses of `instance_no_deps`: the environment, the host and the child of the example respect
  Untracking. -/
theorem env_quiet : EnvQuiet E := by
  refine ⟨fun f t args => ?_, fun v => ?_⟩
  · simp only [E, envN, List.getElem?_nil]; exact Quiet.pure _
  · simp only [E, envN, List.getElem?_nil]
    split <;> exact Quiet.pure _

theorem host_quiet : HostQuiet I := by
  refine ⟨fun e => ?_, fun v => ?_, fun _ => quiet_getVar 1, fun e v => ?_⟩
  · simp only [I]; split
    · exact quiet_getVar 1
    · split <;> exact Quiet.pure _
  · simp only [I]; split <;> exact Quiet.pure _
  · simp only [I, setVar, M.bind_eq, ite_true]
    exact Quiet.bind (Quiet.checkMutation _) (fun _ => Quiet.bind (Quiet.pure _) (fun _ => Quiet.setS _ _))

theorem child_quiet : C.Quiets := fun _ hg _ => Quiet.bind (hg _) (fun _ => Quiet.pure _)

/-! ### The statements about the element (`Pkg15Components04Element`) -/

/-- An expression that is evaluated once by the host of the example gives null and reads nothing. -/
theorem once_ev (e : Js) (h : I.once e = true) : I.ev e = M.pure (.prim .null) := by
  have : e.text = "null" := by simpa [I] using h
  simp [I, this]

theorem once_concat : ∀ cs : List SvelteCore.Chunk,
    cs.all (fun c => match c with | .text _ _ _ => true | .expression e _ => I.once e) = true →
      ∃ s, concat I cs = M.pure s
  | [], _ => ⟨"", rfl⟩
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨s, hs⟩ := once_concat cs h.2
    cases c with
    | text raw data sp => exact ⟨data ++ s, by simp [concat, chunkStr, hs, M_pure_bind]⟩
    | expression e sp =>
      have hn : I.nullish (.prim .null) = true := rfl
      exact ⟨"" ++ s, by simp [concat, chunkStr, hs, once_ev e h.1, M_pure_bind, hn]⟩

/-- The hypothesis `OnceSound` of `attribute_state_live` and `spread_state_layer` holds of the host of the
  example, which evaluates once the expressions `null` only. -/
theorem once_sound (eq : Nat → SV XP → SV XP → Bool) : OnceSound eq I := by
  refine ⟨fun v hv σ h => ?_, fun e he σ h => by rw [once_ev e he]; rfl⟩
  unfold attrVal
  split
  · rfl
  · rw [once_ev _ (by simpa [attrOnce, SvelteCore.AttrValue.chunkList] using hv)]; rfl
  · rw [once_ev _ (by simpa [attrOnce, SvelteCore.AttrValue.chunkList] using hv)]; rfl
  · rename_i cs _
    obtain ⟨s, hs⟩ := once_concat cs hv
    rw [hs]; rfl

/-- A host that evaluates everything once, also `n`, is excluded by `OnceSound`: for it the child would
  keep the first value of `n` (component.props.live). -/
theorem once_unsound : ¬ OnceSound (fun _ => svEq O) { I with once := fun _ => true } := by
  intro hs
  have h := hs.spread (js "n") rfl σ0 h0
  revert h
  simp [reads, I, js, getVar, M.bind_eq, M.bind, M.getS, h0, Prg.bind, Prg.exec, Prg.Act.tracked]

/-- The evaluation of `a={n}` reads a source (the other hypothesis of `attribute_state_live`). -/
theorem reads_state : reads (fun _ => svEq O) (attrVal I a.value) σ0 h0 ≠ [] := by
  simp [reads, attrVal, a, I, js, getVar, M.bind_eq, M.bind, M.getS, h0, Prg.bind, Prg.exec, Prg.Act.tracked]

/-- [[Equals]] of the machine distinguishes the values of [[Version]] (the hypothesis `hv` of
  `padd_key_version` and `pdelete_version`). -/
theorem version_equals (n : Nat) (v : SV XP) (h : svEq O (.ver n) v = true) : v = .ver n := by
  cases v <;> simp_all [svEq]

/-- The hypotheses of `padd_key_version` hold for a key `z` that nothing has read: it has no source. -/
theorem add_unread : (pset E 0 (keyOf "z") (.prim (.int 1)) h0).Changes (fun _ => svEq O) 2 σ0 :=
  padd_key_version E (fun _ => svEq O) 0 ⟨.ho 0, [], 2, false, 0⟩ (keyOf "z") _ σ0 h0 rfl (by simp) rfl
    (fun s hs => by simp [srcOf] at hs) (by simp [tGop, h0, propOf])
    (by simp [inhIgnored, tHas, tGop, h0, propOf, E, envN, tOracle, chain]) (by decide) version_equals

-- on the machine: adding `z`, which nothing has read, runs the reader of the keys only; removing a key that
-- the state proxy never had runs nothing
#guard after (pset E 0 (keyOf "z") (.prim (.int 5))) = ([3], [])
#guard after (pdelete E 0 (keyOf "z")) = ([], [])

/-- The keys of an ordinary object: `Object.keys` lists `b` and `a` in this order, and not the Symbol key
  (`own_keys`). -/
def h1 : H XP := { h0 with objs := [.ord false [(.str "b", .undef), (.sym 1, .undef), (.str "a", .undef)] 0] }

#guard ((((vKeys E (.ho 0) : M XP (List PKey)) h1).exec (fun _ => svEq O) σ0).1 matches .ok [.str "b", .str "a"] _)

/-- An object literal is `Ordinary`, and satisfies the hypothesis of `spread_own_keys` (`ord_keys`). -/
theorem literal : Ordinary E (.ho 0) ∧ ∀ k, k ∈ tKeys E h1.objs (.ho 0) ↔ (tGop E h1.objs (.ho 0) k).isSome = true :=
  ⟨rfl, ord_keys E h1.objs 0 _ 0 rfl⟩

end SvelteReactivity.Pkg15Components04.Examples
