/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: pages that satisfy the hypotheses of the theorems.
-/
import SvelteRender.Pkg11Bindings08Reqs

namespace SvelteRender.Pkg11Bindings08

/-- `bind:this={els[i]}`: the object 1 is `els`, found at the place `(0, "els")`. -/
def exDir : Dir := ⟨chainAcc true 0 [.lit (.s "els")] (.part 0), false, 0, [(0, true)], none⟩

/-- `bind:this={el}`. -/
def exTag : Dir := ⟨chainAcc true 2 [] (.lit (.s "el")), false, 0, [], none⟩

/-- The start: `els` is an object, and nothing is bound. -/
def exStart : Reader := fun x => if x = (0, .s "els") then .obj 1 else .undef

/-- The plan of a page with the two directives. -/
def exPlan : Plan where
  F := fun x => x = (0, .s "els")
  r0 := exStart
  D := fun d => d = exDir ∨ d = exTag
  cell d ps := if d.refs = [] then (2, .s "el") else (1, .n (ps.getD 0 0))
  plain := by
    rintro d (rfl | rfl) ps
    · exact chain_plain true (n := 1) (init := [.lit (.s "els")]) ⟨rfl, rfl⟩ (by simp [Step.key])
    · exact chain_plain true (n := 2) (init := []) rfl (by simp [Step.key])

/-- A read of `el`. -/
def exLook (l : String) : Look := ⟨l, fun rd => rd (2, .s "el")⟩

/-- `{#each list as x, i (x)}<p bind:this={els[i]}>{/each}<svelte:element this={tag} bind:this={el}>`, in a component that
    reads `el` in its script, in `$effect.pre`, in `$effect` and in the teardown. -/
def exTm : Tm := .block (.each 0 true) (.bind exDir .nil) (.block (.sel 0) (.bind exTag .nil) .nil)
def exScript : Script := ⟨[exLook "a"], [exLook "b"], [⟨some (exLook "c"), some (exLook "d")⟩]⟩

def exC1 : Ctl := ⟨fun _ => some 7, fun _ => [10, 20]⟩
/-- The items change their order, one is new, and the tag is another one. -/
def exC2 : Ctl := ⟨fun _ => some 8, fun _ => [20, 30, 10]⟩

def exRaw : Cell → Bool := fun _ => false
def exP1 : Page := mount exRaw exScript exTm exC1 exStart
def exP2 : Page := exP1.step exRaw [] exC2

theorem exP1_units : units exP1.live = [.c 1, .b ⟨⟨3, false⟩, exDir, 1, [0]⟩, .b ⟨⟨5, false⟩, exDir, 1, [1]⟩,
    .b ⟨⟨7, false⟩, exTag, 1, []⟩] := rfl

theorem exP2_units : units exP2.live = [.c 1, .b ⟨⟨5, false⟩, exDir, 1, [0]⟩, .b ⟨⟨9, false⟩, exDir, 1, [1]⟩,
    .b ⟨⟨3, false⟩, exDir, 1, [2]⟩, .b ⟨⟨11, false⟩, exTag, 1, []⟩] := rfl

/-- The hypotheses of `Reach.mount` hold for a page. -/
theorem exReach1 : Reach exPlan exRaw exC1 exP1 := by
  refine .mount exScript exTm exC1 exStart ?_ ?_ ?_ ?_ ?_
  · intro v; simp [exC1]
  · exact ⟨⟨.inl rfl, trivial⟩, ⟨.inr rfl, trivial⟩, trivial⟩
  · intro y _; rfl
  · rintro x ⟨d, hd, ps, rfl⟩ t
    rcases hd with rfl | rfl <;> rfl
  · intro a b ha hb
    rw [show units (mount exRaw exScript exTm exC1 exStart).live = _ from exP1_units] at ha hb
    simp only [List.mem_cons, reduceCtorEq, Un.b.injEq, List.not_mem_nil, or_false, false_or] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [Plan.at, exPlan, exDir, exTag]

/-- The hypotheses of `Reach.step`, `place_holds`, `left_null` and `flush_elements` hold for a flush that moves, creates and
    destroys elements. -/
theorem exReach2 : Reach exPlan exRaw exC2 exP2 := by
  refine exReach1.step [] exC2 ?_ (by simp) ?_
  · intro v; simp [exC2]
  · intro a b ha hb
    rw [show units (exP1.step exRaw [] exC2).live = _ from exP2_units] at ha hb
    simp only [List.mem_cons, reduceCtorEq, Un.b.injEq, List.not_mem_nil, or_false, false_or] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp [Plan.at, exPlan, exDir, exTag]

/-- The places after the first render and after the flush. -/
example : [exP1.w.cur (1, .n 0), exP1.w.cur (1, .n 1), exP1.w.cur (1, .n 2), exP1.w.cur (2, .s "el")] =
    [.ref ⟨3, false⟩, .ref ⟨5, false⟩, .undef, .ref ⟨7, false⟩] := by decide
example : [exP2.w.cur (1, .n 0), exP2.w.cur (1, .n 1), exP2.w.cur (1, .n 2), exP2.w.cur (2, .s "el")] =
    [.ref ⟨5, false⟩, .ref ⟨9, false⟩, .ref ⟨3, false⟩, .ref ⟨11, false⟩] := by decide

/-- `script_reads_initial` and `effect_sees_element`: the operations of the first render have reads of each kind. -/
example : (mountOut exScript exTm exC1).now = [.say .script 1 (exLook "a")] ++ [.say .pre 1 (exLook "b")] := rfl
example : (mountOut exScript exTm exC1).later = [.init ⟨⟨3, false⟩, exDir, 1, [0]⟩, .init ⟨⟨5, false⟩, exDir, 1, [1]⟩,
    .init ⟨⟨7, false⟩, exTag, 1, []⟩] ++ .say .effect 1 (exLook "c") :: [] := rfl

/-- `script_reads_no_new` and `effect_sees_element` for a later flush: a component in a branch that a flush creates. -/
def exLater : Tm := .block (.sel 1) (.comp exScript (.bind exTag .nil) .nil) .nil
def exC3 : Ctl := ⟨fun v => if v = 1 then none else some 0, fun _ => []⟩
def exC4 : Ctl := ⟨fun _ => some 0, fun _ => []⟩
example : ((mount exRaw ⟨[], [], []⟩ exLater exC3 exStart).out exC4).later =
    [.init ⟨⟨4, false⟩, exTag, 3, []⟩] ++ .say .effect 3 (exLook "c") :: [] := rfl

/-- `teardown_sees_element`: the unmount has a teardown of the component before the nulls, and the component sees the
    element. -/
example : destroyTop 0 exP2.live = [.own 4, .own 8, .own 2, .own 10] ++ .say .tear 1 (exLook "d") ::
    [.drop ⟨⟨11, false⟩, exTag, 1, []⟩, .drop ⟨⟨3, false⟩, exDir, 1, [2]⟩, .drop ⟨⟨9, false⟩, exDir, 1, [1]⟩,
      .drop ⟨⟨5, false⟩, exDir, 1, [0]⟩, .own 0] := rfl

/-- `retag`: its hypotheses hold for a `svelte:element` whose tag changes from 7 to 8. -/
example : ∃ (k : Live), WF (.block (.sel 0) (.bind exTag .nil) k .nil) ∧ Fresh (units k) 9 ∧ exC2.sel 0 = some 8 ∧
    ∀ e ∈ nodesOf k, e.key ≠ 8 := by
  refine ⟨.node 7 none 6 (.bind ⟨⟨7, false⟩, exTag, 1, []⟩ .nil) .nil, ?_, ?_, rfl, ?_⟩
  · simp [WF, allNodes, nodesOf, noNodes]
  · simp [Fresh, units, Un.id]
  · simp [nodesOf]

/-- `Run`, `flush_elements`, `effect_after_init` and `flush_nullLast` with accessors that no `Plan` allows: a getter that always
    returns `undefined` and a setter that throws. The flush destroys the branch of the component 4, whose teardown and null
    are in it. -/
def exOdd : Dir := ⟨⟨fun _ _ => .undef, fun _ _ _ => none⟩, false, 0, [], none⟩
def exOddTm : Tm := .block (.sel 0) (.comp exScript (.bind exOdd .nil) .nil) .nil
def exNone : Ctl := ⟨fun _ => none, fun _ => []⟩
def exOddPage : Page := mount exRaw ⟨[], [], []⟩ exOddTm exC4 exStart
example : Run exRaw exC4 exOddPage := .mount _ _ _ _ (by intro v; simp [exC4])
example : (exOddPage.out exNone).now =
    [.say .tear 3 (exLook "d"), .drop ⟨⟨4, false⟩, exOdd, 3, []⟩, .own 2] := rfl

/-- `null_timing`: the destroyed branch 2 is an outermost one. -/
example : Gone exNone exOddPage.live [] (2, .comp 3 exScript (.bind ⟨⟨4, false⟩, exOdd, 3, []⟩ .nil) .nil) :=
  .compK _ _ _ _ (.blockK _ _ _ _ (.out _ _ _ _ _ (by simp [Src.entries, exNone])))

/-- `rerun_same_place`: two values of the parts can denote one place. -/
example : exPlan.cell exTag [0] = exPlan.cell exTag [1] := rfl

/-- `nullish_object`: `obj.a.el` when `obj.a` is `undefined`, or `obj` itself. -/
example : NullishOn (fun _ => .undef) [] 0 ([.lit (.s "a")] ++ [.lit (.s "el")]) :=
  ⟨[.lit (.s "a")], [.lit (.s "el")], rfl, by simp, rfl⟩

/-- `destroyTop_under` with a host inside: the element `b` of the component 5, whose effect is the branch 6, in the branch 8;
    the outermost destroyed effect is the branch 4. -/
example : host ⟨⟨7, false⟩, exTag, 5, []⟩
    [(8, .bind ⟨⟨7, false⟩, exTag, 5, []⟩ .nil),
      (6, .comp 5 exScript (.block (.sel 0) .nil (.node 0 none 8 (.bind ⟨⟨7, false⟩, exTag, 5, []⟩ .nil) .nil) .nil) .nil)]
    (4, .nil) =
      (6, .comp 5 exScript (.block (.sel 0) .nil (.node 0 none 8 (.bind ⟨⟨7, false⟩, exTag, 5, []⟩ .nil) .nil) .nil) .nil) := rfl

/-- `setter_calls`: a getter that always returns `undefined` never gives a reference, so its setter is called on creation and
    not on destruction; one that returns a state proxy of an instance does. -/
example (w : World) (b : BI) (h : b.dir.acc.get = fun _ _ => .undef) : holds w.cur b b.parts = false ∧
    holds w.view b b.parts = false := by simp [holds, h, refersTo]
example (b : BI) (h : b.dir.acc.get = fun _ _ => .proxy b.tgt) (rd : Reader) : holds rd b b.parts = true := by
  simp [holds, h, refersTo]

end SvelteRender.Pkg11Bindings08
