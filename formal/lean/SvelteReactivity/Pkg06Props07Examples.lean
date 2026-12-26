/-
  Annex D.1, package 06-props-07: the hypotheses of the theorems of `Pkg06Props07*.lean` are satisfiable, in states of a small program in which something happens. The program is that of the examples of package 15-components-04, with a child that declares
  `let { b, ...rest } = $props()`: a component element `<Child {...s} a={n} />` with a state variable `n` (the source 1) and a state proxy `s`, whose instance (0) has effects that read `rest.a` (1), `rest.k` (2), which `s` does not have at the start, the keys of
  `rest` (3), `rest.b`, which the pattern names (4), and the variable `rest` and then its property `a` (5).
-/
import SvelteReactivity.Pkg06Props07Reqs
import SvelteReactivity.Pkg15Components04Examples

namespace SvelteReactivity.Pkg06Props07.Examples

open SvelteReactivity.StateExt.Cmd (XP O memOf)
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg15Components04 SvelteReactivity.Pkg06Props07
open SvelteReactivity.Pkg15Components04.Examples (E I L S items a σ0 js sp gives not_once created once_sound isOk trackable)
open SvelteStatic.Pkg06Props03 (PropKey)

abbrev V := XJ XP
def num (n : Int) : V := .prim (.int n)
/-- The reserved keys of the example. -/
def res : List String := ["$$slots"]
theorem res_ok : ∀ n ∈ res, SvelteStatic.Pkg06Props03.reserved n = true := by decide
/-- `{ b, ...rest }`. -/
def t : Target := .pattern [.name "b"]
/-- The memory of the example of package 15-components-04, with the slot 1 for the variable `rest`. -/
def h0 : H XP := { Pkg15Components04.Examples.h0 with objs := [.ord false [] 0, .ord false [] 0] }
def σ1 : Nat → SV XP := fun i => if i = cell then .mem h0 else .unset
def b : Nat := 1
def R : RestObj XP := restOf (objOf E L) res t true

/-! ### Which keys are visible -/

/-- `a` and `k` are visible (the hypothesis of `rest_exposes`), and `b` and `$$slots` are not (that of `rest_hides`). -/
theorem visible_a : Visible res t (keyOf "a") := (visible_name res _ "a").mpr (by decide +kernel)
theorem visible_k : Visible res t (keyOf "k") := (visible_name res _ "k").mpr (by decide +kernel)
theorem hidden_b : ¬ Visible res t (keyOf "b") ∧ ¬ Visible res t (keyOf "$$slots") :=
  ⟨fun h => absurd ((visible_name res _ "b").mp h) (by decide +kernel), fun h => absurd ((visible_name res _ "$$slots").mp h) (by decide +kernel)⟩
/-- `numeric_hidden`: `{ 1: one, ...rest }` hides the key `"1"`. -/
example : ¬ Visible res (.pattern [.number "1"]) (.idx 1) := numeric_hidden res (List.mem_singleton.mpr rfl)

/-! ### The machine -/

def g : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => match e with
    | 0 => react .effect (untrack (M.bind (createProps I items []) (fun _ => M.pure ())))
    | 1 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (R.get (keyOf "a")) (fun _ => M.pure ())))
    | 2 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (R.get (keyOf "k")) (fun _ => M.pure ())))
    | 3 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (objectKeys R) (fun _ => M.pure ())))
    | 4 => react .effect (M.bind (M.pure ()) (fun _ => M.bind (R.get (keyOf "b")) (fun _ => M.pure ())))
    | _ => react .effect (M.bind (readVar b) (fun x => M.bind (getOf E R (keyOf "a") x) (fun _ => M.pure ()))), 6,
    fun e => if e = 0 then none else some 0, fun e => if e = 0 then .branch else .user, fun _ _ => none,
    some (fun _ => svEq O), none, fun _ => false, .spec⟩

theorem acyclic : g.Acyclic := fun _ => trivial
theorem up : Up g S := ⟨fun x p hx hp => by subst hx; simp [g] at hp, fun _ _ => rfl⟩
def fl (st : St (SV XP)) : St (SV XP) := endState (flush g 10 st)
def start : St (SV XP) := fl (init g σ1)
theorem start_reachable (h : flush g 10 (init g σ1) = .ok start) : SReach g start := .flushOk 10 (.init σ1 h0 rfl) h
def h : H XP := memOf start
def σ : Nat → SV XP := start.src.val

#guard isOk (flush g 10 (init g σ1))
-- the hypotheses of `rest_state_updates` and `rest_property_updates`: the instance is kept, and the effects are live, not held, and depend on `n`, on the source of the missing key `k`, and on [[Version]]
#guard start.dead 0 = false && (start.effDeps 0).isEmpty && start.effStatus 0 = .clean
#guard [1, 2, 3, 4, 5].all (fun e => start.live e && !(start.held.contains e))
#guard sigs (start.effDeps 1) = [.src 1] && sigs (start.effDeps 2) = [.src 3] && (sigs (start.effDeps 3)).contains (.src 2)
-- a hidden key adds no dependency (`hidden_same_run`), and neither does the read of the variable (`variable_no_dependency`)
#guard sigs (start.effDeps 4) = [] && sigs (start.effDeps 5) = [.src 1]
-- the memory cell is not a dependency, and nothing is scheduled: the hypotheses of `reassign_flush`
#guard [0, 1, 2, 3, 4, 5].all (fun e => !(sigs (start.effDeps e)).contains (.src cell)) && start.sched.isEmpty

/-- The effects that run in the flush after an operation. -/
def after (body : M XP Unit) : List Nat :=
  ((fl (topRun g (top body) start)).ev.drop start.ev.length).filterMap (fun e => match e with | .run x _ => some x | _ => none)
-- `n = 2` runs the readers of `rest.a`; the new property `k` of `s` runs the readers of `rest.k` and of the keys; the new property `b`, which is hidden, runs the reader of the keys only
#guard after (setVar E 1 false (num 2)) = [1, 3, 5]
#guard after (pset E 0 (keyOf "k") (num 5)) = [2, 3]
#guard after (pset E 0 (keyOf "b") (num 5)) = [3]
-- the hypotheses of `rest_removal_updates` and of the second part of `rest_keys_update`: when `s` has `k`, its removal runs the readers of `rest.k` and of the keys, and that of the hidden key `b`, which no effect reads, the reader of the keys
#guard ((fl (topRun g (top (M.bind (pdelete E 0 (keyOf "k")) (fun _ => M.pure ()))) (fl (topRun g (top (pset E 0 (keyOf "k") (num 5))) start)))).ev.drop
    (fl (topRun g (top (pset E 0 (keyOf "k") (num 5))) start)).ev.length).filterMap (fun e => match e with | .run x _ => some x | _ => none) = [2, 3]
#guard ((fl (topRun g (top (M.bind (pdelete E 0 (keyOf "b")) (fun _ => M.pure ()))) (fl (topRun g (top (pset E 0 (keyOf "b") (num 5))) start)))).ev.drop
    (fl (topRun g (top (pset E 0 (keyOf "b") (num 5))) start)).ev.length).filterMap (fun e => match e with | .run x _ => some x | _ => none) = [3]
-- an assignment to the variable, and one to a property, run nothing
#guard after (assignVar b (.js (num 7))) = [] && after (write R (keyOf "a") (.assign (num 7))) = []

/-- `reader_not_updated` for the effect 5: what it reads after the variable is the source of `n`, and not the memory cell. -/
def rest5 (x : Val XP) : M XP Unit := M.bind (getOf E R (keyOf "a") x) (fun _ => M.pure ())
#guard !(reads g.srcEquals (rest5 (slotVal h.objs[b]?)) σ (startRun .effect h)).contains cell && reads g.srcEquals (rest5 (slotVal h.objs[b]?)) σ (startRun .effect h) = [1]
#guard sigs ((runEff g 5 start).effDeps 5) = sigs (start.effDeps 5)

/-- What the reader (5) of the variable depends on when `n` changes after `rest = {}`: it then reads the new object, and no longer `n`. -/
def later : St (SV XP) := fl (topRun g (top (setVar E 1 false (num 2))) (topRun g (top (assignVar b (.js (.ho 0)))) start))
#guard sigs (later.effDeps 5) = [] && sigs (later.effDeps 1) = [.src 1]

/-- The hypothesis `hcr` of `rest_attribute_live` and `rest_read_after`, with `Gives` and `attrOnce` of the example of package 15-components-04. -/
theorem created_to (σ : Nat → SV XP) (h : H XP) : To g.srcEquals (createProps I ([.spread (js "s") sp] ++ .attribute a :: []) []) σ h L σ h := by
  have := created h
  exact ⟨by rw [show ([.spread (js "s") sp] ++ .attribute a :: [] : List SvelteCore.AttrItem) = items from rfl, this]; rfl,
    by rw [show ([.spread (js "s") sp] ++ .attribute a :: [] : List SvelteCore.AttrItem) = items from rfl, this]; rfl⟩
/-- `rest_attribute_live` for `rest.a`. -/
example : R.get (keyOf "a") = attrVal I a.value :=
  (rest_attribute_live (α := Unit) E I [.spread (js "s") sp] [] a [] gives not_once σ1 σ1 h0 h0 L g rfl (created_to _ _) res t true visible_a).1
/-- `rest_state_live`: the host evaluates once only what reads no source, and `a={n}` reads one. -/
example : R.get (keyOf "a") = attrVal I a.value :=
  (rest_state_live (α := Unit) E I [.spread (js "s") sp] [] a [] gives g rfl (once_sound _) (σs := σ1) (hs := h0) (by decide +kernel) σ1 σ1 h0 h0 L (created_to _ _) res t true visible_a).1
/-- `rest_bind_live`: `bind:value={n}`. -/
example : ∃ L', To g.srcEquals (createProps I ([] ++ .directive Pkg15Components04.Examples.d :: []) []) σ1 h0 L' σ1 h0 ∧
    (restOf (objOf E L') res t true).get (keyOf "value") = getVar 1 := by
  have hc : To g.srcEquals (createProps I ([] ++ .directive Pkg15Components04.Examples.d :: []) []) σ1 h0 _ σ1 h0 :=
    ⟨by rw [create_nothing I _ [] rfl h0]; rfl, by rw [create_nothing I _ [] rfl h0]; rfl⟩
  exact ⟨_, hc, (rest_bind_live (α := Unit) E I [] [] Pkg15Components04.Examples.d rfl (by decide) (by simp) [] (by simp) σ1 σ1 h0 h0 _ g rfl hc res t true
    ((visible_name res _ "value").mpr (by decide +kernel))).1⟩
/-- `rest_read_after`: after `n = 2`, before a flush. -/
def readA (m : M XP Unit) : Option V := match (M.bind m (fun _ => R.get (keyOf "a")) h).exec g.srcEquals σ with | (.ok v _, _) => some v | _ => none
#guard readA (M.pure ()) = some (num 1) && readA (setVar E 1 false (num 2)) = some (num 2)

/-! ### Keys, assignments and the variable -/

/-- The result of a program in the state `start`. -/
def val {α : Type} (m : M XP α) : Option α := match (m h).exec g.srcEquals σ with | (.ok v _, _) => some v | _ => none
def err {α : Type} (m : M XP α) : Option Err := match (m h).exec g.srcEquals σ with | (.err e _, _) => some e | _ => none
-- layers `c`, `$$slots`, `b`, `a`, `c`: the visible keys in the order of their first occurrence (`rest_keys_layers`)
def L2 : List (Entry XP) := ["c", "$$slots", "b", "a", "c"].map (fun n => .prop (keyOf n) ⟨M.pure (num 1), none⟩)
def R2 (t : Target) (dev : Bool) : RestObj XP := restOf (objOf E L2) res t dev
#guard val (R2 t true).keys = some [keyOf "c", keyOf "a"] && val (objectKeys (R2 t true)) = some [keyOf "c", keyOf "a"]
#guard val (R2 .identifier true).keys = some [keyOf "c", keyOf "b", keyOf "a"]
#guard val (copyRest (R2 t true)) = some [(keyOf "c", num 1), (keyOf "a", num 1)]
/-- The hypothesis `Keeps` of `objectKeys_iff` and `copyRest_iff`: the layers `L2` have no spread layer. -/
example {all : List PKey} {σ σ' : Nat → SV XP} {h h' : H XP} (ha : To g.srcEquals (objOf E L2).keys σ h all σ' h') : Keeps (objOf E L2) g.srcEquals all :=
  static_keeps E L2 (fun l hl => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hl; exact ⟨_, _, rfl⟩) ha
theorem keep_all : ∀ L : List (Entry XP), Adds res L L
  | [] => .nil
  | l :: L => .keep l (keep_all L)
/-- The hypothesis `Adds` of `reserved_get`: a layer for a reserved key. -/
example : Adds res L2 (.prop (keyOf "$$slots") ⟨M.pure (num 2), none⟩ :: L2) := .add _ (by decide) (keep_all L2)

-- `assign_throws` and `write_throws` in both modes; the read of the old value of `rest.a++` completes
#guard err (write R (keyOf "a") (.assign (num 7))) = some (.rt "props_rest_readonly") && err (write (restOf (objOf E L) res t false) (keyOf "b") (.assign (num 7))) = some .typeError
#guard err (write R (keyOf "a") (.update (fun _ => M.pure (num 2)))) = some (.rt "props_rest_readonly")
/-- The hypotheses of the second part of `write_throws`, for the hidden key `b`; the `#guard` before has them for the key `a`. -/
example : ∃ old v σ2 h2 σ3 h3, To g.srcEquals (R.get (keyOf "b")) σ1 h0 old σ2 h2 ∧ To g.srcEquals ((fun _ => M.pure (num 2) : V → M XP V) old) σ2 h2 v σ3 h3 :=
  ⟨.undef, num 2, σ1, h0, σ1, h0, by unfold R; rw [(rest_hides (objOf E L) res t true hidden_b.1).1]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- `b < h.objs.length`, the hypothesis of the second part of `assigned_read`. -/
example : b < h0.objs.length := by decide
#guard val (M.bind (assignVar b (.js (num 7))) (fun _ => M.bind (readVar b) (fun x => M.pure (match x with | .js v => some v | .rest => none)))) = some (some (num 7))

end SvelteReactivity.Pkg06Props07.Examples
