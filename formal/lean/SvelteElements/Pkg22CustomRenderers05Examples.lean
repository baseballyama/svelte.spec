/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the hypotheses of the theorems are
  satisfiable, and the conclusions are not empty (sec-annex-d-lean-checking). The examples use the
  configuration of package 04 and evaluated templates.
-/
import SvelteElements.Pkg22CustomRenderers05Command
import SvelteElements.Pkg22CustomRenderers04Examples

namespace SvelteElements.Pkg22CustomRenderers05.Examples

open SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)
open SvelteElements (Rd)
open SvelteRender.Pkg12Events02 (eventAttributeTarget)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers03.Cmd
open SvelteElements.Pkg22CustomRenderers03.Examples (js aExpr el sp)
open SvelteElements.Pkg22CustomRenderers04
open SvelteElements.Pkg22CustomRenderers04.Examples (exX r1 o1)

/-- The functions 10 and 11 call `on`: 10 has a teardown that removes its listener; 11 adds two listeners and
    removes the first one itself. -/
def users : List (Nat × List (UOp TV) × List Nat) :=
  [(10, [.on "ping" (.host 0) .undef], [0]), (11, [.on "a" (.host 1) .undef, .on "b" (.host 2) (.num 5), .off 0], [])]

def exE : CfgE TV := { x := exX, user := Cmd.userOf users, sameFn := Tiny.strictEq }

/-- `<p onfoo={h} onBarcapture={k}></p>{#if v}<p {...o} onfoo={h}><b onfoo={k} {@attach f}></b></p>{/if}`. -/
def nds : List Node :=
  [el .regular "p" [.attribute (aExpr "onfoo" "h"), .attribute (aExpr "onBarcapture" "k")] [],
   .ifBlock { branches := [{ test := js "v", span := sp, body :=
     [el .regular "p" [.spread (js "o") sp, .attribute (aExpr "onfoo" "h")]
       [el .regular "b" [.attribute (aExpr "onfoo" "k"), .attach (js "f") sp] []]] }], alternate := none, span := sp }]

/-- The state of a step. -/
def sc (v : Bool) (h k o f : TV) : EScope TV := scOf [("v", .bool v), ("h", h), ("k", k), ("o", o), ("f", f)]
def s1 : EScope TV := sc true (.host 0) .null (.obj [("onbar", .host 1), ("onkeep", .host 1)]) (.host 10)
def s2 : EScope TV := sc true .null (.host 1) (.obj [("onkeep", .host 2), ("onbaz", .host 2)]) (.host 11)
def s3 : EScope TV := sc false (.host 1) (.host 1) (.obj []) (.host 11)

/-- The evaluated template. -/
def tree (s : EScope TV) : List (T TV (Evs TV)) := (evRootE exE 40 r1 o1 nds s).toOption.getD []

theorem tree_ok (s : EScope TV) : tree s = [] ∨ ∃ n o root sc, evRootE exE n r1 o root sc = .ok (tree s) := by
  unfold tree
  cases h : evRootE exE 40 r1 o1 nds s with
  | error => exact .inl rfl
  | ok ts => exact .inr ⟨_, _, _, _, h⟩

/-- The run: the mount, an update, and an update that destroys the block. -/
def run (n : Nat) : List (Inp TV) := [.show (tree s1), .show (tree s2), .show (tree s3)].take n

/-- `Shown` holds for this run. -/
theorem run_shown (n : Nat) : Shown r1 (run n) := by
  refine shown_ok (c := exE) fun ts h => ?_
  have := List.mem_of_mem_take h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Inp.show.injEq] at this
  rcases this with rfl | rfl | rfl <;> exact tree_ok _

def st (n : Nat) : RunSt TV := runR exE r1 0 1 (run n)

/-- A listener call as text: `+` or `-`, the element, the type, `!` for capture, the listener. -/
def txt : LOp TV → String
  | .add x t o l => "+" ++ toString x ++ " " ++ t ++ opt o ++ lis l
  | .rem x t o l => "-" ++ toString x ++ " " ++ t ++ opt o ++ lis l
where
  opt : Opts TV → String
    | .capture b => if b then "! " else " "
    | .given _ => "? "
  lis : Lis → String
    | .attr k => toString k
    | .user g i => toString g ++ "." ++ toString i

/-- The listener calls of the step `n`. -/
def calls (n : Nat) : List String :=
  ((callsOf exE (st n).tr).drop (callsOf exE (st (n - 1)).tr).length).filterMap fun a => match a.2 with
    | .lis a => some (txt a)
    | .node _ => none

/-- The mount: the listener for `onBarcapture` is added with a null handler. The second step: no call for the
    elements without a spread; `onfoo` and `onbar` of the merged object are removed, `onkeep` is kept, and `onbaz` is new; the
    teardown of the attachment runs. The third step: no call for the elements that are destroyed. -/
example : (calls 1) = ["+1 foo 0", "+1 Bar! 1", "+2 bar 0", "+2 keep 1", "+2 foo 2", "+3 foo 0", "+3 ping? 0.0"] ∧
    (calls 2) = ["-2 bar 0", "-2 foo 2", "+2 baz 3", "-3 ping? 0.0", "+3 a? 1.0", "+3 b? 1.1", "-3 a? 1.0"] ∧
    calls 3 = [] := by decide +kernel

/-- The hypotheses of `listener_once`, `listener_current`, `handler_update` (an element without a spread that is
    mounted before and after an update), `spread_update` (the same with a spread), `destroy_no_remove` (an element
    that is not mounted any more), `destroyed_for_good` and the ones about runs of attachments hold. -/
example : ((eltsL r1 (st 1).lay).map fun e => (e.x, e.st.src.merged)) = [(1, false), (2, true), (3, false)] ∧
    ((eltsL r1 (st 2).lay).map fun e => (e.x, e.st.src.merged)) = [(1, false), (2, true), (3, false)] ∧
    ((eltsL r1 (st 3).lay).map (·.x)) = [1] ∧ (st 3).dead.map (·.x) = [2, 3] ∧
    ((eltsL r1 (st 2).lay).map fun e => e.st.runs.map fun u => u.ons.length) = [[], [], [1, 2]] := by decide +kernel

/-- The cases of `spread_update`: a listener that is kept (`onkeep`), one that is removed and one
    that is added. -/
example : ((eltsL r1 (st 1).lay).map fun e => e.st.att) = [[("onfoo", 0), ("onBarcapture", 1)], [("onbar", 0), ("onkeep", 1), ("onfoo", 2)], [("onfoo", 0)]] ∧
    ((eltsL r1 (st 2).lay).map fun e => e.st.att) = [[("onfoo", 0), ("onBarcapture", 1)], [("onkeep", 1), ("onbaz", 3)], [("onfoo", 0)]] := by decide +kernel

/-- The function of `on`, called after the destruction of the element (`on_off`). -/
example : ((callsOf exE (runR exE r1 0 1 (run 3 ++ [.off 3 1 1])).tr).drop (callsOf exE (st 3).tr).length).filterMap
    (fun a => match a.2 with | .lis a => some (txt a) | .node _ => none) = ["-3 b? 1.1"] := by decide +kernel

/-- The cases of `target_cases`. -/
example : eventAttributeTarget "onFoocapture" = ⟨"Foo", true⟩ ∧ eventAttributeTarget "oncapture" = ⟨"", true⟩ ∧
    eventAttributeTarget "ongotpointercapture" = ⟨"gotpointercapture", false⟩ ∧
    eventAttributeTarget "onlostpointercapture" = ⟨"lostpointercapture", false⟩ ∧
    eventAttributeTarget "ongotpointercapturecapture" = ⟨"gotpointercapture", true⟩ ∧
    eventAttributeTarget "onFooCapture" = ⟨"FooCapture", false⟩ := by decide +kernel

/-- `event_called` and `on_called`: a call of the listener `l` of the element `x` after the step `n`, from an effect that
    is running, gives a result; with the numbers of the handlers that it calls. -/
def called (n x : Nat) (l : Lis) : Option (List TV × List (List TV) × Bool) :=
  match (eltsL r1 (st n).lay).find? (·.x == x) with
  | none => none
  | some e => (callL exE.x.base.C Cmd.fns 5 e.st l (.str "this") [.num 1, .null]
      { Cmd.world (fun _ => .undef) with act := some (0, false), eff := some 0 }).map fun q =>
        (q.1.log.map (·.fn), q.1.log.map (·.args), q.1.act == some (0, false) && q.1.deps.isEmpty)
#guard (called 1 1 (.attr 0)).map (fun q => (q.1.length, q.2.1.map (·.length), q.2.2)) = some (1, [2], true)
#guard (called 1 1 (.attr 1)).map (fun q => (q.1.length, q.2.2)) = some (0, true)
#guard (called 2 1 (.attr 1)).map (fun q => (q.1.length, q.2.2)) = some (1, true)
#guard (called 2 3 (.user 1 1)).map (fun q => (q.1.length, q.2.2)) = some (1, true)

/-- An early error: two event attributes with the same name; and `late_tag`, `merged_tag` for the two kinds of start
    tags. -/
example : (evsX exE false s1 [.attribute (aExpr "onfoo" "h"), .attribute (aExpr "onfoo" "k")]).toOption.isNone = true ∧
    ((evsX exE false s1 [.attribute (aExpr "onfoo" "h")]).toOption.map (·.merged)) = some false ∧
    ((evsX exE false s1 [.spread (js "o") sp]).toOption.map (·.merged)) = some true ∧
    ((evsX exE true s1 [.attribute (aExpr "onfoo" "h")]).toOption.map (·.merged)) = some true := by decide +kernel

/-- `same_kept`: the second tree of this run has the shape of the mounted one, with other handlers, so its
    hypothesis holds for an evaluated template; the third one has not. -/
def one : List Node := [el .regular "p" [.attribute (aExpr "onfoo" "h"), .attribute (aExpr "onBarcapture" "k")]
  [el .regular "b" [.attribute (aExpr "onfoo" "k")] []]]
def treeOne (s : EScope TV) : List (T TV (Evs TV)) := (evRootE exE 40 r1 o1 one s).toOption.getD []
example : (treeOne s1).length = 1 ∧ sameL exE (runR exE r1 0 1 [.show (treeOne s1)]).lay (treeOne s2) = true ∧
    ((eltsL r1 (runR exE r1 0 1 [.show (treeOne s1)]).lay).map (·.x)) = [1, 2] ∧
    ((eltsL r1 (runR exE r1 0 1 [.show (treeOne s1), .show (treeOne s2)]).lay).map (·.x)) = [1, 2] ∧
    sameL exE (st 1).lay (tree s2) = true ∧ sameL exE (st 2).lay (tree s3) = false := by decide +kernel

/-- `callL_plain`: the functions of the command call no listeners. -/
example (v this : TV) (args : List TV) : (Cmd.fns.body v this args).Plain := by
  show (match v with | .host _ => Prg.ret .undef | _ => .throw (.js (.str "TypeError")) : Prg TV).Plain
  split
  · exact .ret _
  · exact .throw _

/-- A program with `on` in the content of `r1`, in content of another renderer in it, in an effect, and calls of the
    functions that they returned: the listener calls with the renderers. -/
def r2 : Rd := .custom 7 true true
def prog : List (Turn TV) :=
  [.code (.under r1 (.on 5 "a" (.host 0) .undef (.under r2 (.on 6 "b" (.host 1) .null (.effect (.off 1 (.on 5 "c" (.host 2) .undef .done)) .done))
    (.on 6 "d" (.host 3) .undef (.off 0 .done)))) .done), .effect 0]
example : (runO prog).tr.map (fun a => (a.1, txt a.2)) =
    [(r1, "+5 a? 0.0"), (r2, "+6 b? 0.1"), (r1, "+6 d? 0.2"), (r1, "-5 a? 0.0"), (r2, "-6 b? 0.1"), (r2, "+5 c? 0.3")] ∧
    (runO prog).cur = .dom ∧ (runO prog).ons.map (·.r) = [r1, r2, r1, r2] := by decide +kernel
#guard ((callO Tiny.ctx Cmd.fns 3 (runO prog) 3 (.str "this") [.num 1] (Cmd.world fun _ => .undef)).map fun q => q.1.log.length) = some 1

end SvelteElements.Pkg22CustomRenderers05.Examples
