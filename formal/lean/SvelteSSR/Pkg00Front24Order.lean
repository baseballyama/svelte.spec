/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the order of effects, stated for the source text (conformance.runtime.client).

  `ordA` gives each construct of the language the orders that are allowed (`Order`), without the machine: which side effects its creation
  has, which ones a traversal of its existing content has, and in which order both collect the user effects. What the state decides is
  left open: which branches the traversal enters, which blocks run again and with which branches, and which `$effect.pre` functions run.
  The names of effects and logs are their labels in the source.

  `Rest n E C` says for a tree that its remaining visits have the side effects `E` and collect `C`. `rest_step`: one visit of the machine
  is the first part of that. So `round_order`: each iteration of step 5 of ProcessBatch has an order that `ordA` allows for the source.
-/
import SvelteSSR.Pkg00Front24Throw

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Labels -/

/-- A side effect by its label in the source: a log, the start of an `$effect.pre` function, that of another effect, a teardown function. -/
inductive Lab where
  | log (l : Nat)
  | pre (l : Nat)
  | run (l : Nat)
  | stop (l : Nat)
deriving DecidableEq, Repr

/-- The label of a side effect. -/
def lab : Ev → Lab
  | .log _ l _ => .log l
  | .pre _ l => .pre l
  | .run _ l _ => .run l
  | .stop _ l => .stop l

/-- The logs of a function, in the order of its statements. -/
def actLogs : List Act → List Lab
  | [] => []
  | .log l _ :: as => .log l :: actLogs as
  | _ :: as => actLogs as

/-- An effect in the source: its label, whether it has a teardown function, and the logs of its function. -/
structure Eff0 where
  l : Nat
  td : Bool
  logs : List Lab

/-- What an effect does when it runs for the first time. -/
def Eff0.first (e : Eff0) : List Lab := .pre e.l :: e.logs

/-- The `$effect.pre` calls of a script (`pre`), or its other effects, in order. -/
def effsOf (pre : Bool) : List Stmt → List Eff0
  | [] => []
  | .eff k l fn td :: ss => (if (k == .pre) == pre then [⟨l, td || k == .destroy, actLogs fn⟩] else []) ++ effsOf pre ss
  | _ :: ss => effsOf pre ss

/-- The side effects of a script, in the order of its statements: `$effect.pre` functions run at once (effect.pre.timing). -/
def scriptLabs : List Stmt → List Lab
  | [] => []
  | .log l _ :: ss => .log l :: scriptLabs ss
  | .eff .pre l fn _ :: ss => .pre l :: (actLogs fn ++ scriptLabs ss)
  | _ :: ss => scriptLabs ss

/-! ## The orders of the source -/

/-- The orders that a construct allows. A pair of lists: the side effects, and the user effects that are collected. -/
structure Order where
  /-- its creation -/
  create : List Lab → List Nat → Prop
  /-- a traversal that enters its content -/
  tr : List Lab → List Nat → Prop
  /-- its destruction -/
  del : List Lab → Prop
  /-- the [[CommitActions]] of its content -/
  com : List Lab → Prop

/-- One after the other for each key. -/
def Each {β : Type} (R : Nat → List Lab → List β → Prop) : List Nat → List Lab → List β → Prop
  | [], E, C => E = [] ∧ C = []
  | k :: ks, E, C => ∃ E1 E2 C1 C2, E = E1 ++ E2 ∧ C = C1 ++ C2 ∧ R k E1 C1 ∧ Each R ks E2 C2

/-- The `$effect.pre` functions of an instance in a traversal: each runs or not, after its teardown function (sec-runeffect). -/
def Pres : List Eff0 → List Lab → Prop
  | [], E => E = []
  | e :: es, E => ∃ A B, E = A ++ B ∧ Pres es B ∧ (A = [] ∨ A = e.first ∨ e.td = true ∧ A = .stop e.l :: e.first)

/-- The teardown functions of effects. -/
def stopsOf (es : List Eff0) : List Lab := (es.filter (·.td)).map fun e => .stop e.l

/-- A traversal of a block whose branch with the key `k` is `f k` (sec-updatebranchslot, sec-createeachblock): new branches are
    created, in order, and their user effects are collected first; then the branches that are not selected are destroyed; then the
    traversal goes on into the branches that were there before and stay, in their new order, and may pass over a branch. -/
def blockTr (f : Nat → Order) (E : List Lab) (C : List Nat) : Prop :=
  ∃ new gone kept E1 E2 E3 C1 C3, (new ++ kept).Nodup ∧ gone.Nodup ∧ (∀ k ∈ gone, k ∉ new ∧ k ∉ kept) ∧
    Each (fun k => (f k).create) new E1 C1 ∧ Each (fun k E (C : List Nat) => (f k).del E ∧ C = []) gone E2 [] ∧
    Each (fun k E C => (f k).tr E C ∨ (E = [] ∧ C = [])) kept E3 C3 ∧ E = E1 ++ E2 ++ E3 ∧ C = C1 ++ C3

/-- The commit of a block: it destroys the branches that it had left, and then come the commits in its branches; one that a run in this
    batch did not select may be passed over (step 8 of sec-processbatch). -/
def blockCom (f : Nat → Order) (E : List Lab) : Prop :=
  ∃ gone ks E1 E2, gone.Sublist ks ∧ ks.Nodup ∧ Each (fun k E (C : List Nat) => (f k).del E ∧ C = []) gone E1 [] ∧
    Each (fun k E (C : List Nat) => ((f k).com E ∨ E = []) ∧ C = []) ks E2 [] ∧ E = E1 ++ E2

/-- **The order of effects for each construct** (sec-effect-ordering, sec-traverseeffecttree, sec-instantiatecomponent): content in document
    order; in an instance first the script or the `$effect.pre` functions, then the content, and the user effects of the instance are
    collected after those of its content (effect.order.component). -/
def ordA : Alg Order where
  nil := ⟨fun E C => E = [] ∧ C = [], fun E C => E = [] ∧ C = [], fun E => E = [], fun E => E = []⟩
  cons a b := ⟨fun E C => ∃ E1 E2 C1 C2, E = E1 ++ E2 ∧ C = C1 ++ C2 ∧ a.create E1 C1 ∧ b.create E2 C2,
    fun E C => ∃ E1 E2 C1 C2, E = E1 ++ E2 ∧ C = C1 ++ C2 ∧ a.tr E1 C1 ∧ b.tr E2 C2, fun E => ∃ E1 E2, E = E1 ++ E2 ∧ a.del E1 ∧ b.del E2,
    fun E => ∃ E1 E2, E = E1 ++ E2 ∧ a.com E1 ∧ b.com E2⟩
  text _ := ⟨fun E C => E = [] ∧ C = [], fun E C => E = [] ∧ C = [], fun E => E = [], fun E => E = []⟩
  el _ _ _ r := r
  ifb _ a b := ⟨fun E C => a.create E C ∨ b.create E C, blockTr fun k => if k = 0 then a else b, fun E => ∃ ks : List Nat, ks.Nodup ∧
    Each (fun k E (C : List Nat) => (if k = 0 then a else b).del E ∧ C = []) ks E [],
    blockCom fun k => if k = 0 then a else b⟩
  each _ _ f := ⟨fun E C => ∃ ks : List Nat, ks.Nodup ∧ Each (fun k => (f k).create) ks E C, blockTr f, fun E => ∃ ks : List Nat, ks.Nodup ∧
    Each (fun k E (C : List Nat) => (f k).del E ∧ C = []) ks E [], blockCom f⟩
  comp _ _ script r := ⟨fun E C => ∃ E' C', r.create E' C' ∧ E = scriptLabs script ++ E' ∧ C = C' ++ (effsOf false script).map (·.l),
    fun E C => ∃ E1 E2 C', Pres (effsOf true script) E1 ∧ r.tr E2 C' ∧ E = E1 ++ E2 ∧ C = C' ++ (effsOf false script).map (·.l),
    fun E => ∃ E1 E2 E3, List.Sublist E1 (stopsOf (effsOf true script)) ∧ r.del E2 ∧ List.Sublist E3 (stopsOf (effsOf false script)) ∧ E = E1 ++ E2 ++ E3,
    r.com⟩

mutual
/-- The orders do not depend on the place or the scope. -/
theorem ord_place : ∀ (t : Tm) (L L' : Path) (env env' : Env), ordA.tm t L env = ordA.tm t L' env'
  | .text _, _, _, _, _ => rfl
  | .el _ _ _ kids, L, L', env, env' => by simp only [Alg.tm]; exact ord_placeL kids L L' 0 0 env env'
  | .ifb c a b, L, L', env, env' => by
    simp only [Alg.tm]
    rw [ord_placeL a (L ++ [0]) (L' ++ [0]) 0 0 env env', ord_placeL b (L ++ [1]) (L' ++ [1]) 0 0 env env']; rfl
  | .each keyed c body, L, L', env, env' => by
    simp only [Alg.tm]
    rw [show (fun k => ordA.tms body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])) =
      fun k => ordA.tms body (L' ++ [k]) 0 (env' ++ [itemOf L' keyed (c.close env') k]) from funext fun k => ord_placeL body _ _ 0 0 _ _]; rfl
  | .comp props script body, L, L', env, env' => by
    simp only [Alg.tm]
    rw [ord_placeL body L L' 0 0 (scriptEnv L (propEnv env props) script) (scriptEnv L' (propEnv env' props) script)]; rfl

theorem ord_placeL : ∀ (ts : List Tm) (L L' : Path) (i i' : Nat) (env env' : Env), ordA.tms ts L i env = ordA.tms ts L' i' env'
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, L, L', i, i', env, env' => by
    simp only [Alg.tms]; rw [ord_place t _ (L' ++ [i']) _ env', ord_placeL ts L L' (i + 1) (i' + 1) env env']
end

/-- The orders of a fragment. -/
def ordL (ts : List Tm) : Order := ordA.tms ts [] 0 []

theorem ordL_eq (ts : List Tm) (L : Path) (i : Nat) (env : Env) : ordA.tms ts L i env = ordL ts := ord_placeL ts _ _ _ _ _ _

/-! ## Creation -/

/-- The logs of a function in a scope. -/
def fnLogs : List CAct → List Lab
  | [] => []
  | .log l _ :: as => .log l :: fnLogs as
  | _ :: as => fnLogs as

theorem logs_fn (t : Option Tag) (w : Bool) : ∀ (as : List CAct) (S : Sto), (runFn t w as S).evs.map lab = fnLogs as
  | [], _ => rfl
  | .log l e :: as, S => by simp only [runFn, List.map_cons, logs_fn t w as, fnLogs]; rfl
  | .set s e :: as, S => by simp only [runFn]; split <;> simp only [logs_fn t w as, fnLogs]
  | .skip :: as, S => by simp only [runFn, logs_fn t w as, fnLogs]

theorem logs_close (env : Env) : ∀ fn : List Act, fnLogs (fn.map (Act.close env)) = actLogs fn
  | [] => rfl
  | a :: fn => by
    have ih := logs_close env fn
    cases a <;> simp only [List.map_cons, Act.close, actLogs] <;> first | (simp only [fnLogs, ih]; done) | (split <;> simp only [fnLogs, ih])

/-- The effect as the source has it. -/
def srcOf (s : Spec) : Eff0 := ⟨s.l, s.td || s.k == .destroy, fnLogs s.fn⟩

theorem effs_src (pre : Bool) (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env), (scriptEffs pre L j env ss).map srcOf = effsOf pre ss
  | [], _, _ => rfl
  | .state _ :: ss, j, env | .derived _ :: ss, j, env | .log _ _ :: ss, j, env => by simp only [scriptEffs, effsOf, List.nil_append, effs_src pre L ss]
  | .eff k l fn td :: ss, j, env => by
    simp only [scriptEffs, effsOf, List.map_append, effs_src pre L ss]
    split <;> simp [srcOf, specOf, logs_close]

theorem src_l (ss : List Spec) : (ss.map srcOf).map (·.l) = ss.map (·.l) := by simp [srcOf]

theorem labs_script (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto), (runSc L j env ss S).evs.map lab = scriptLabs ss
  | [], _, _, _ => rfl
  | .state e :: ss, j, env, S => by simp only [runSc, scriptLabs, labs_script L ss]
  | .derived e :: ss, j, env, S => by simp only [runSc, scriptLabs, labs_script L ss]
  | .log l e :: ss, j, env, S => by simp only [runSc, scriptLabs, List.map_cons, labs_script L ss]; rfl
  | .eff .pre l fn td :: ss, j, env, S => by
    simp only [runSc, scriptLabs, runP, specOf, List.cons_append, List.map_cons, List.map_append, logs_fn, logs_close, labs_script L ss]; rfl
  | .eff .user l fn td :: ss, j, env, S | .eff .mount l fn td :: ss, j, env, S | .eff .destroy l fn td :: ss, j, env, S => by
    simp only [runSc, scriptLabs, labs_script L ss]

end SvelteSSR.Pkg00Front24
