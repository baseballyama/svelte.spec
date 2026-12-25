/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the hypotheses of the theorems of
  `Pkg13Transitions03Reqs.lean` can be satisfied. Each example gives a run of the machine that has them.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Reqs

namespace SvelteRender.Pkg13Transitions03

open SvelteRender.MotionU (UNode UDir UMgr URun UState UCtx INode IUnit Val truthy)

/-- A `transition:` directive whose function is the variable 1. -/
abbrev both : UDir := ⟨true, true, false, 1, some 0⟩

/-! ## The template of the examples

  `instL` and `updL` recurse over the template by well-founded recursion, which the kernel does not evaluate, so the
  states below are given by equations for this template; `mount_eq` and `flush_eq` say that they are those of
  `mount` and `flush`. -/

/-- `{#if v0}<p directive>{/if}`. -/
abbrev prog1 (d : UDir) : List UNode := [.ifb 0 0 [.el 1 [d] none none []]]

/-- The instantiation of the element. -/
def inst1 (d : UDir) (S : UState Rat) (inn : Option Bool) (path : List Nat) : UState Rat × List INode × List Nat :=
  let a := MotionU.newEl S 1 path none
  let b := MotionU.newMgrs a.1 a.2 [d] inn
  (b.1, [.el a.2 b.2.1 []], b.2.2)

theorem instL_kid (C : UCtx Rat) (d : UDir) (S : UState Rat) (inn : Option Bool) (path : List Nat) :
    MotionU.instL C S inn path [.el 1 [d] none none []] = inst1 d S inn path := by
  simp [MotionU.instL, inst1]

/-- The instantiation of the template. -/
def instP (d : UDir) (S : UState Rat) : UState Rat × List INode × List Nat :=
  if truthy (S.var 0) then
    let r := inst1 d S (some false) []
    (r.1, [.slot true [.mk [1] .on none r.2.1]], r.2.2)
  else (S, [.slot true []], [])

theorem instL_prog (C : UCtx Rat) (d : UDir) (S : UState Rat) : MotionU.instL C S none [] (prog1 d) = instP d S := by
  simp only [prog1, MotionU.instL, instP, inst1]
  split <;> simp

/-- What `create` does with an instantiation. -/
def put (S : St Rat) (r : UState Rat × List INode × List Nat) : St Rat × List INode :=
  ({ S with u := r.1, inserted := S.inserted ++ elsOf r.2.1, effs := S.effs ++ r.2.2, hist := .insert (elsOf r.2.1) r.2.2 :: S.hist }, r.2.1)

/-- `mount` of the template. -/
def mount1 (C : Ctx Rat) (d : UDir) (env0 : List (Nat × Val)) (intro : Bool) : St Rat :=
  let S := writeAll C (init intro) env0
  let r := put S (instP d S.u)
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }

theorem mount_eq {C : Ctx Rat} {d : UDir} (hC : C.prog = prog1 d) (env0 : List (Nat × Val)) (intro : Bool) :
    mount C env0 intro = mount1 C d env0 intro := by
  unfold mount mount1 create put
  rw [hC]; simp only [instL_prog]

theorem updL_kid (C : Ctx Rat) (d : UDir) (S : St Rat) (path : List Nat) (ks : List INode) :
    updL C S path [.el 1 [d] none none []] ks = (S, ks) := by
  cases ks with
  | nil => simp [updL]
  | cons k ks => cases k <;> simp [updL]

/-- The update of the template. -/
def upd1 (C : Ctx Rat) (d : UDir) (S : St Rat) (is : List INode) : St Rat × List INode :=
  match is with
  | [.slot sc us] =>
    let r := blockUpd C S (if truthy (S.u.var 0) then [[1]] else []) none
      (fun S _ => put S (inst1 d S.u (some true) [])) (fun S _ ks => (S, ks)) us
    (r.1, [.slot sc r.2])
  | is => updL C S [] (prog1 d) is

theorem updL_prog (C : Ctx Rat) (d : UDir) (S : St Rat) (is : List INode) : updL C S [] (prog1 d) is = upd1 C d S is := by
  unfold upd1
  split
  · rename_i sc us
    have h1 : (fun S (_ : Val) => create C S (some true) [] [.el 1 [d] none none []]) =
        (fun S (_ : Val) => put S (inst1 d S.u (some true) [])) := by
      funext S _; unfold create put; rw [instL_kid]
    simp only [prog1, updL, h1, updL_kid]
  · rfl

/-- A flush of the template. -/
def flush1 (C : Ctx Rat) (d : UDir) (S : St Rat) (writes : List (Nat × Val)) : St Rat :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := writeAll C (S.ev .flushStart) writes
  let S := { S with u := { S.u with view, ie := true } }
  if S.u.failed then S.ev .flushEnd else
  let r := upd1 C d S S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }

theorem flush_eq {C : Ctx Rat} {d : UDir} (hC : C.prog = prog1 d) (S : St Rat) (ws : List (Nat × Val)) :
    flush C S ws = flush1 C d S ws := by
  unfold flush flush1
  rw [hC]; simp only [updL_prog]

theorem Reach.mount1 {C : Ctx Rat} {d : UDir} (hC : C.prog = prog1 d) (env0 : List (Nat × Val)) (intro : Bool) :
    Reach C (mount1 C d env0 intro) := by rw [← mount_eq hC]; exact .mount _ _
theorem Reach.flush1 {C : Ctx Rat} {d : UDir} (hC : C.prog = prog1 d) {S : St Rat} (h : Reach C S) (ws : List (Nat × Val)) :
    Reach C (flush1 C d S ws) := by rw [← flush_eq hC]; exact .flush h _

/-! ## A run -/

/-- `{#if v0}<p transition:v1={v2 + d}>{/if}`, where `d` is a `$derived(v2)` of the component whose content is the
    element, with a function that returns a deferred configuration (0) and one that returns `null` (2). -/
def exC : Ctx Rat where
  prog := prog1 both
  raws := [some { duration := some 100 }, some { duration := some 200 }, none]
  fns := [[.deferred 0 1], [.plain 0], [.plain 2]]
  pars := [.add (.src 2) (.loc 0)]
  globs := []
  locs := [.src 2]
  restoreAfterNested := true

/-- The element is there after `mount`. -/
def s0 : St Rat := mount1 exC both [(0, [1]), (1, [0]), (2, [3])] true
/-- A flush removes it: an outro. -/
def s1 : St Rat := flush1 exC both s0 [(0, [])]
/-- A flush selects it again: the outro is reversed. Nothing of it has played, so the intro finishes in this flush. -/
def s2 : St Rat := flush1 exC both s1 [(0, [1])]
/-- Time passes. -/
def s3 : St Rat := frame exC s2 1000
/-- A flush writes another function and removes the element: a new configuration. -/
def s4 : St Rat := flush1 exC both s3 [(1, [2]), (0, [])]

theorem r0 : Reach exC s0 := .mount1 rfl _ _
theorem r1 : Reach exC s1 := r0.flush1 rfl _
theorem r2 : Reach exC s2 := r1.flush1 rfl _
theorem r3 : Reach exC s3 := r2.frame _
theorem r4 : Reach exC s4 := r3.flush1 rfl _

/-- `request_calls`, `name_lazy` and `name_reassigned` (transition.name.lazy): the outro of `s4` requests a
    configuration after a write of the variable of its function. -/
example : ∃ post mid h, s4.hist = post ++ .request 0 0 both false :: (mid ++ .write both.fnVar [2] :: h) ∧
    (∀ y, .write both.fnVar y ∉ mid) ∧ app both false = true ∧ cfgOf (mid ++ .write both.fnVar [2] :: h) 0 = none :=
  ⟨s4.hist.take 4, [.pause [0] [0], .write 0 []], s4.hist.drop 8, by decide +kernel, by intro y; simp, rfl, by decide +kernel⟩

/-- `params_lazy` (transition.params.lazy): the first outro reads a derived of the content that nothing has read. -/
example : ∃ post h, s1.hist = post ++ .request 0 0 both false :: h ∧ cfgOf h 0 = none ∧ (exC.par both).locs = [0] ∧
    ∀ l ∈ (exC.par both).locs, ∀ v, ¬ ReadBefore exC h 0 l v := by
  refine ⟨s1.hist.take 5, s1.hist.drop 6, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro l _ v ⟨h1, h2, m, c, dir, i, e, _⟩
  have h0 : (s1.hist.drop 6).all (fun e => match e with | .call _ _ => false | _ => true) = true := by decide +kernel
  rw [e] at h0
  simp at h0

/-- `params_value` (transition.params.lazy), the exception of derived.inert.paused: after `s3` a flush writes the
    variable 2 and removes the element. The outro reads the new value 8 of the variable, but the value 2 that the
    derived had in the first outro: the sum is 10, and not 16. -/
def s5 : St Rat := flush1 exC both s3 [(2, [9]), (0, [])]
theorem r5 : Reach exC s5 := r3.flush1 rfl _
example : ∃ post h, s5.hist = post ++ .request 0 0 both false :: h ∧ cfgOf h 0 = none ∧ lastLoc exC h 0 0 = some [3] ∧
    denPW exC.globs (valOf h) (locVal exC h 0 false) (exC.par both) = [11] ∧
    s5.hist.any (fun e => match e with | .call 0 c => c.raw == [11] | _ => false) = true :=
  ⟨s5.hist.take 5, s5.hist.drop 6, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `fn_arguments` and `fn_timing` (transition.fn.arguments, transition.fn.timing): there is a call with a value. -/
example : ∃ c, .call 0 c ∈ s1.hist ∧ nullish c.raw = false :=
  ⟨⟨0, 0, [5], .val [5], [], .both, true, 0, .deferred 0 1⟩, by decide +kernel, by decide⟩

/-- `fn_not_called` (transition.fn.timing): `mount` creates the element without a transition. -/
example : (∀ el d i, .request 0 el d i ∉ s0.hist) ∧ s0.u.mgrs.length = 1 := by
  constructor
  · intro el d i hm
    have h0 : s0.hist.all (fun e => match e with | .request _ _ _ _ => false | _ => true) = true := by decide +kernel
    have := List.all_eq_true.mp h0 _ hm
    cases this
  · decide +kernel

/-- `fn_same_flush` (transition.fn.timing): a flush ends with a removed manager, and no function has thrown. -/
example : ∃ h, s4.hist = [] ++ .flushEnd :: h ∧ NoThrow h ∧ .pause [0] [0] ∈ seg h := by
  refine ⟨s4.hist.drop 1, by decide +kernel, ?_, by decide +kernel⟩
  intro m c hm e
  have h0 : (s4.hist.drop 1).all (fun e => match e with | .call _ c => c.ret ≠ .throws | _ => true) = true := by decide +kernel
  have := List.all_eq_true.mp h0 _ hm
  simp [e] at this

/-- `fn_reuse`, `fn_reuse_all` and `deferred_reversed` (transition.fn.reuse, transition.fn.deferred-each-run): the outro
    of `s1` is reversed in `s2`. -/
example : ∃ post mid h y, s2.hist = post ++ .run 1 0 (!false) 0 :: (mid ++ .run 0 0 false 0 :: h) ∧
    (∀ r' i' c, .run r' 0 i' c ∉ mid) ∧ (∀ r, .introEnd 0 r ∉ mid) ∧ s2.u.mgrs[0]? = some y ∧
    y.dir.isIn = true ∧ y.dir.isOut = true := by
  have h : ∀ o : Option UMgr, o.any (fun y => y.dir.isIn && y.dir.isOut) = true → ∃ y, o = some y ∧ y.dir.isIn = true ∧ y.dir.isOut = true := by
    intro o h
    cases o with
    | none => cases h
    | some y => exact ⟨y, rfl, by simpa using h⟩
  obtain ⟨y, h1, h2⟩ := h s2.u.mgrs[0]? (by decide +kernel)
  exact ⟨s2.hist.take 4, [.request 0 0 both true, .resume [0] [0], .write 0 [1], .flushStart, .flushEnd, .deferred 0 false 1, .drain],
    s2.hist.drop 13, y, by decide +kernel, by intro r i c; simp, by intro r; simp, h1, h2⟩

/-- `fn_fresh` (transition.fn.fresh): a request after the end of the intro. -/
example : ∃ post mid h, s4.hist = post ++ .request 0 0 both false :: (mid ++ .introEnd 0 1 :: h) ∧
    ∀ el' d' i', .request 0 el' d' i' ∉ mid :=
  ⟨s4.hist.take 4, [.pause [0] [0], .write 0 [], .write 1 [2], .flushStart, .flushEnd], s4.hist.drop 11, by decide +kernel, by
    intro a b c; simp⟩

/-- `fn_deferred` and `deferred_each_run` (transition.fn.deferred, transition.fn.deferred-each-run): the deferred
    configuration of the outro of `s1` is called once. -/
example : ∃ c, .run 0 0 false c.cid ∈ s1.hist ∧ .call 0 c ∈ s1.hist ∧ c.ret = .deferred 0 1 ∧ .deferred 0 false 1 ∈ s1.hist ∧
    s1.u.runs.length = 1 :=
  ⟨⟨0, 0, [5], .val [5], [], .both, true, 0, .deferred 0 1⟩, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

/-- `run_plays` and `default_finishes` (transition.config.defaults): the call of `s4` returns `null`. -/
example : s4.confs[1]? = some (.plain 2) ∧ exC.raws[2]? = some none ∧ s4.u.runs.length = 3 :=
  ⟨by decide +kernel, rfl, by decide +kernel⟩

/-- An `out:` directive without a parameters expression. -/
abbrev outOnly : UDir := ⟨false, true, false, 1, none⟩
/-- The same template with an `out:` directive without a parameters expression. -/
def exN : Ctx Rat := { exC with prog := prog1 outOnly }
/-- The element is removed. -/
def n1 : St Rat := flush1 exN outOnly (mount1 exN outOnly [(0, [1]), (1, [1])] true) [(0, [])]

theorem rn : Reach exN n1 := (Reach.mount1 rfl _ _).flush1 rfl _

/-- `params_default` and `params_absent` (transition.fn.params-default): a call without a parameters expression. -/
example : ∃ post h c, n1.hist = post ++ .call 0 c :: .request 0 0 outOnly false :: h ∧ nullish c.raw = true :=
  ⟨n1.hist.take 3, n1.hist.drop 5, ⟨0, 1, [], .obj 0, [], .out, true, 0, .plain 0⟩, by decide +kernel, by decide⟩

/-- A function that writes a property of the object that it gets: the object is empty at the call, and not after it. -/
def n2 : St Rat := flush1 { exN with writes := [[], [("used", [1])]] } outOnly
  (mount1 { exN with writes := [[], [("used", [1])]] } outOnly [(0, [1]), (1, [1])] true) [(0, [])]
example : n2.objs = [[("used", [1])]] ∧ n2.hist = n1.hist := by decide +kernel

/-- `ofRaw_given`: an object with a property. -/
example : ({ duration := some 100 } : Raw Rat).duration = some 100 := rfl

end SvelteRender.Pkg13Transitions03
