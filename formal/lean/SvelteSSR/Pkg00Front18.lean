/-
  Annex D.7 (SvelteSSR), work package 00-front-18: the context functions and `createContext` in the
  server runtime (sec-context-server, conformance.runtime.exports).

  A program of the server is a list of statements, component instances and `render` calls, nested in any
  way (`SNode`); an instance script can call `render` again. Component contexts, values and statements are
  those of package 15-components-06; the machine differs in the root context, which on the server has
  no [[Parent]] and always a context map (sec-rendercomponent step 3). `srun` runs the steps.

  * `srun_eq`: the server machine is the one of the client, up to the [[Parent]] of the root contexts, which no
    context function can observe.
  * The requirements of sec-context-requirements in every state of the server: Pkg00Front18Reqs.lean.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteRender.Pkg15Components06Create
import SvelteRender.Pkg15Components06Mount

namespace SvelteSSR.Pkg00Front18

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-! ## The machine -/

/-- One step of server rendering: a statement of a script (`x_d = o` in a `try` statement whose `catch`
    clause logs the error), the start of a component instance (sec-instantiatecomponent), the start of the
    content of a `render` call with the `context` option (sec-rendercomponent step 3), and the end of an
    instance or of a render (sec-rendercomponent step 8). -/
inductive SCmd where
  | op (d : Nat) (o : Op)
  | enter
  | render (opt : Option (List (Arg × Arg)))
  | leave

/-- The component context of a render becomes current: its [[Parent]] is null, and its context map has the
    entries of the `context` option, or none (sec-rendercomponent step 3). -/
def pushRoot (x : Ctx) (es : List (Val × Val)) : Ctx :=
  { x with
    recs := x.recs ++ [⟨some es, none, some (mapSets es [])⟩]
    cur := some x.recs.length
    stack := x.cur :: x.stack }

/-- One step on the server (sec-context-server). -/
def sstep (s : St) : SCmd → St
  | .op d o => let r := evalOp s o; { r.1 with vars := assign r.1.vars d r.2, log := r.1.log ++ [r.2] }
  | .enter => { s with ctx := s.ctx.push none }
  | .render opt => { s with ctx := pushRoot s.ctx ((opt.getD []).map fun e => (s.arg e.1, s.arg e.2)) }
  | .leave => { s with ctx := s.ctx.pop }

/-- The state after the steps; a prefix of the steps of a program gives a point of its execution. -/
def srun (cs : List SCmd) : St := cs.foldl sstep .init

/-- A program of the server: statements, component instances (`comp`: the statements of the script and the
    instances of the template), and calls `render(C, { context }).body` (`render`: the code of a wrapper
    function of the component, and the component). -/
inductive SNode where
  | op (d : Nat) (o : Op)
  | comp (body : List SNode)
  | render (opt : Option (List (Arg × Arg))) (body : List SNode)

mutual
/-- The steps of a node (sec-renderinstance, sec-rendercomponent). -/
def sflat : SNode → List SCmd
  | .op d o => [.op d o]
  | .comp body => .enter :: (sflatL body ++ [.leave])
  | .render opt body => .render opt :: (sflatL body ++ [.leave])
/-- The steps of nodes in order. -/
def sflatL : List SNode → List SCmd
  | [] => []
  | n :: ns => sflat n ++ sflatL ns
end

/-! ## The server machine and the client machine -/

/-- The step of the client that corresponds to a step of the server: a render is a `mount` with a `context`
    option, which is empty when the render has none. -/
def SCmd.cmd : SCmd → Cmd
  | .op d o => .op d o
  | .enter => .enter
  | .render opt => .mount (some (opt.getD []))
  | .leave => .leave

/-- A root context without its [[Parent]]. -/
def cutR (r : Rec) : Rec := { r with parent := if r.given.isSome then none else r.parent }

/-- The contexts, without the [[Parent]] of the root contexts. -/
def cutC (x : Ctx) : Ctx := { x with recs := x.recs.map cutR }

/-- The state, without the [[Parent]] of the root contexts. -/
def cutS (s : St) : St := { s with ctx := cutC s.ctx }

/-- A root context has a map from its creation (sec-mount step 2.b, sec-rendercomponent step 3). -/
def Rooted (recs : List Rec) : Prop := ∀ (i : Nat) (r : Rec), recs[i]? = some r → r.given ≠ none → r.map ≠ none

theorem near_cut {recs : List Rec} (h : Rooted recs) : ∀ (n : Nat) (o : Option Nat),
    nearF (recs.map cutR) n o = nearF recs n o := by
  intro n
  induction n with
  | zero => intro o; rfl
  | succ n ih =>
    intro o
    cases o with
    | none => rfl
    | some c =>
      simp only [nearF, List.getElem?_map]
      cases hr : recs[c]? with
      | none => rfl
      | some r =>
        simp only [Option.map_some, cutR]
        cases hm : r.map with
        | some m => rfl
        | none =>
          have hg : r.given = none := Classical.byContradiction fun hg => h c r hr hg hm
          simp only [hg, Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ih _

theorem set_cut (recs : List Rec) (c : Nat) (m : CMap Val Val) :
    setMap (recs.map cutR) c m = (setMap recs c m).map cutR := by
  apply List.ext_getElem?
  intro i
  simp only [setMap_get, List.getElem?_map]
  split
  · cases recs[i]? with
    | none => rfl
    | some r => rfl
  · rfl

theorem getMap_cut {x : Ctx} (h : Rooted x.recs) :
    (cutC x).getMap = x.getMap.map fun r => (r.1, r.2.1, cutC r.2.2) := by
  obtain ⟨recs, cur, stack, sets⟩ := x
  simp only [Ctx.getMap, cutC]
  cases cur with
  | none => rfl
  | some c =>
    simp only [List.getElem?_map]
    cases hr : recs[c]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, cutR]
      cases hm : r.map with
      | some m => rfl
      | none =>
        have hg : r.given = none := Classical.byContradiction fun hg => h c r hr hg hm
        simp only [hg, Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_some, List.length_map]
        rw [near_cut h, set_cut]

theorem get_cut {x : Ctx} (h : Rooted x.recs) (k : Val) : (cutC x).get k = (cutC (x.get k).1, (x.get k).2) := by
  simp only [Ctx.get, getMap_cut h]; cases x.getMap <;> rfl

theorem has_cut {x : Ctx} (h : Rooted x.recs) (k : Val) : (cutC x).has k = (cutC (x.has k).1, (x.has k).2) := by
  simp only [Ctx.has, getMap_cut h]; cases x.getMap <;> rfl

theorem all_cut {x : Ctx} (h : Rooted x.recs) : (cutC x).all = (cutC x.all.1, x.all.2) := by
  simp only [Ctx.all, getMap_cut h]; cases x.getMap <;> rfl

theorem setc_cut {x : Ctx} (h : Rooted x.recs) (k v : Val) : (cutC x).set k v = (cutC (x.set k v).1, (x.set k v).2) := by
  simp only [Ctx.set, getMap_cut h]
  cases x.getMap with
  | none => rfl
  | some r => simp only [Option.map_some, cutC, set_cut]

theorem callFn_cut {x : Ctx} (h : Inv x) (K : Nat) (args : List Val) (f : FnKind) :
    callFn (cutC x) K args f = (cutC (callFn x K args f).1, (callFn x K args f).2) := by
  cases f with
  | set => exact setc_cut h.given _ _
  | has => exact has_cut h.given _
  | get =>
    have h' : Rooted (x.has (.obj K)).1.recs := (inv_acts h (acts_has h (.obj K))).given
    simp only [callFn, has_cut h.given]
    generalize x.has (.obj K) = r at h' ⊢
    obtain ⟨y, o⟩ := r
    cases o with
    | val v =>
      cases v with
      | bool b => cases b <;> first | rfl | exact get_cut h' _
      | _ => exact get_cut h' _
    | _ => rfl

/-- **Every statement gives the same on the server and on the client** (sec-context-server). -/
theorem evalOp_cut {s : St} (h : Inv s.ctx) (o : Op) : evalOp (cutS s) o = (cutS (evalOp s o).1, (evalOp s o).2) := by
  have ha : ∀ a, (cutS s).arg a = s.arg a := fun a => by cases a <;> rfl
  cases o with
  | copy a => simp only [evalOp, ha]
  | elem a i => simp only [evalOp, ha]; rfl
  | object | create => rfl
  | set k v => simp only [evalOp, ha]; simp only [cutS, setc_cut h.given]
  | get k => simp only [evalOp, ha]; simp only [cutS, get_cut h.given]
  | has k => simp only [evalOp, ha]; simp only [cutS, has_cut h.given]
  | all => simp only [evalOp]; simp only [cutS, all_cut h.given]
  | keyAt i | valAt i =>
    simp only [evalOp]; simp only [cutS, all_cut h.given]
    generalize s.ctx.all = r
    obtain ⟨y, o⟩ := r
    cases o <;> rfl
  | call f args =>
    simp only [evalOp, ha]
    cases s.arg f with
    | obj a =>
      simp only [cutS]
      cases s.heap[a]? with
      | none => rfl
      | some c =>
        cases c with
        | fn g key =>
          simp only [callFn_cut h]
          rfl
        | _ => rfl
    | _ => rfl

theorem push_cut (x : Ctx) (g : Option (List (Val × Val))) (hg : g = none) : (cutC x).push g = cutC (x.push g) := by
  subst hg; simp [Ctx.push, cutC, cutR]

theorem root_cut (x : Ctx) (es : List (Val × Val)) : pushRoot (cutC x) es = cutC (x.push (some es)) := by
  simp [Ctx.push, pushRoot, cutC, cutR]

theorem pop_cut (x : Ctx) : (cutC x).pop = cutC x.pop := by
  obtain ⟨recs, cur, stack, sets⟩ := x; cases stack <;> rfl

theorem sstep_cut {s : St} (h : Inv s.ctx) (c : SCmd) : sstep (cutS s) c = cutS (step s c.cmd) := by
  cases c with
  | op d o => simp only [sstep, SCmd.cmd, step, evalOp_cut h]; rfl
  | enter => simp only [sstep, SCmd.cmd, step, cutS, push_cut _ none rfl]
  | leave => simp only [sstep, SCmd.cmd, step, cutS, pop_cut]
  | render opt =>
    have ha : ∀ a, (cutS s).arg a = s.arg a := fun a => by cases a <;> rfl
    simp only [sstep, SCmd.cmd, step, ha, Option.map_some]
    simp only [cutS, root_cut]

/-- **The server machine is the client machine**, up to the [[Parent]] of the root contexts
    (sec-context-server: "during server rendering, the context functions behave as on the client"). -/
theorem srun_eq (cs : List SCmd) : srun cs = cutS (run (cs.map SCmd.cmd)) := by
  suffices ∀ (s : St), Inv s.ctx → cs.foldl sstep (cutS s) = cutS ((cs.map SCmd.cmd).foldl step s) from
    this .init inv_init
  induction cs with
  | nil => intro s _; rfl
  | cons c cs ih =>
    intro s h
    simp only [List.foldl_cons, List.map_cons]
    rw [sstep_cut h, ih _ (inv_step h c.cmd)]

/-! ## What the server cannot observe -/

theorem chain_cut (recs : List Rec) (c : Nat) : chain (recs.map cutR) c = chain recs c := by
  have : ∀ (n : Nat) (o : Option Nat), chainF (recs.map cutR) n o = chainF recs n o := by
    intro n
    induction n with
    | zero => intro o; rfl
    | succ n ih =>
      intro o
      cases o with
      | none => rfl
      | some c =>
        simp only [chainF, List.getElem?_map]
        cases recs[c]? with
        | none => rfl
        | some r =>
          simp only [Option.map_some, cutR]
          cases r.given with
          | some g => rfl
          | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ih]
  exact this _ _

theorem setsOf_cut (x : Ctx) (a : Nat) : (cutC x).setsOf a = x.setsOf a := by
  simp only [Ctx.setsOf, givenOf, cutC, List.getElem?_map]
  cases x.recs[a]? <;> rfl

theorem nearest_cut (x : Ctx) (c : Nat) (k : Val) : (cutC x).nearest c k = x.nearest c k := by
  have h : (cutC x).setsOf = x.setsOf := funext (setsOf_cut x)
  have h' : chain (cutC x).recs c = chain x.recs c := chain_cut _ _
  simp only [Ctx.nearest, h, h']

/-- What a statement gives after the steps `cs` on the server is what it gives on the client. -/
theorem seval (cs : List SCmd) (o : Op) :
    evalOp (srun cs) o = (cutS (evalOp (run (cs.map SCmd.cmd)) o).1, (evalOp (run (cs.map SCmd.cmd)) o).2) := by
  rw [srun_eq]; exact evalOp_cut (inv_run _) o

/-- The invariant holds at every point of server rendering (sec-getcontextmap). -/
theorem srun_wf (cs : List SCmd) : WF (srun cs).ctx.recs := by
  rw [srun_eq]
  intro i r hr p hp
  simp only [cutS, cutC, List.getElem?_map, Option.map_eq_some_iff] at hr
  obtain ⟨r', h1, rfl⟩ := hr
  simp only [cutR] at hp
  split at hp
  · cases hp
  · exact (inv_run (cs.map SCmd.cmd)).wf i r' h1 p hp

theorem srun_snoc (cs : List SCmd) (c : SCmd) : srun (cs ++ [c]) = sstep (srun cs) c := by simp [srun]

end SvelteSSR.Pkg00Front18
