/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: the hypotheses of the theorems of
  `Pkg18SsrHydration06Proofs.lean` are satisfiable (evaluated at build time).
-/
import SvelteSSR.Pkg18SsrHydration06Audit

namespace SvelteSSR.Pkg18SsrHydration06.Ex

open SvelteRender.Comp (TF OnErr)

/-- Development mode without `compatibility.componentApi: 4`. -/
def dev : Fl := ⟨true, false⟩

/-- A child whose script throws at the attempts `at_`. -/
def child (at_ : List Nat) : Tm String :=
  .comp dev [("p", .ctx "k")] [("m", .lit "c")] [.throws at_ "x"]
    [.el "b" [.text (.prop "p")], .el "u" [.text (.st "m")]] (some "ref")

/-- A root with an export, a context entry, a child with `bind:this`, and a child in a boundary; the
    first throws at the attempts `a`, the second at the attempts `b`. -/
def root (a b : List Nat) : Root String :=
  { fl := dev, exports := [("n", .prop "q")], script := [.setCtx "k" (.prop "q")],
    body := [.el "p" [.text (.st "n")], child a, .boundary .returns (some [.el "i" [.err]]) [child b]] }

/-- Options with a `transformError`. -/
def opts : Opts String :=
  { props := [("q", "Q")], transformError := some fun e => match e with
      | .user v => .value (.user ("T" ++ v))
      | e => .fulfilled e }

/-- What the examples show of an error. -/
def showE : Er String → String
  | .user v => v
  | .svelte c => c

/-- The server output of `root`. -/
def target (a b : List Nat) : List DN :=
  match mountApp ⟨"", 9⟩ opts (root a b) {} with
  | .ok x => server "" id x
  | .error _ => []

mutual
/-- A shown tree as text. -/
def str : HT → String
  | .text s => s
  | .el tag kids => tag ++ "(" ++ strL kids ++ ")"
/-- `str` of each tree. -/
def strL : List HT → String
  | [] => ""
  | t :: ts => str t ++ strL ts
end

/-- A summary of a result: the warnings, whether the component was mounted, the identity of the
    returned object, the DOM before and after the boundary tasks and after `ret.n = "N"`, or the
    exception. -/
def sum : Api.HOut (App String) String → List String × Option Bool × Nat × List String
  | .returned x ws ri => (ws, ri, x.ret.id, [strL (x.dom "" id), strL ((settle opts showE x).1.dom "" id),
      strL ((setP (settle opts showE x).1 x.ret "n" "N").dom "" id)])
  | .threw e ws => (ws, none, 0, [showE e])

/-- A successful hydration in which the content of the boundary throws: the hypotheses of
    `hydrate_as_mount` and `returns_live` (`ri = none`), of `hydrate_boundary_error`, `ret_read` and
    `ret_set`. -/
def r1 : Api.HOut (App String) String := hydrate ⟨"", 0⟩ opts none none (root [] [0]) (target [] [0]) {}

#guard sum r1 == ([], none, 0, ["p(Q)b(Q)u(c)", "p(Q)b(Q)u(c)i(Tx)", "p(N)b(Q)u(c)i(Tx)"])

/-- A script that throws outside a boundary at the first attempt: the component is mounted, and the
    returned object is that of the instance of the second attempt (`returns_live`, `recover_as_mount`). -/
def r2 : Api.HOut (App String) String := hydrate ⟨"", 0⟩ opts none none (root [0] [1]) (target [0] [1]) {}

#guard sum r2 == ([], some false, 2, ["p(Q)b(Q)u(c)", "p(Q)b(Q)u(c)i(Tx)", "p(N)b(Q)u(c)i(Tx)"])

/-- An exception that stops the hydration (`hydrate_error_as_mount`). -/
def stopped : Option String :=
  match (instRoot ⟨"", 0⟩ opts (root [0] []) (some ((target [0] []).drop 1)) {}).2 with
  | .error (.err e) => some (showE e)
  | _ => none

#guard stopped == some "x"

/-- Every script before `new C()` is quiet (`new_mount`, `new_hydrate`). -/
example : ∀ st ∈ ([.setCtx "k" (.lit "v"), .throws [1] "x", .construct ⟨false, false⟩] : List (Stm String)),
    quiet ⟨"", 0⟩ st := by
  simp [quiet, checkTarget]

/-- `new C()` in a script, during hydration and in a boundary. -/
def bad : Root String := { root [] [] with script := [.throws [1] "x", .construct dev] }

#guard sum (hydrate ⟨"", 0⟩ opts (some true) none bad (target [] []) {}) == ([], none, 0, ["component_api_invalid_new"])

#guard badNew (rootTm opts bad)

/-- The root is `clean`. -/
example : (root [0] [0]).clean := by
  simp [Root.clean, root, cleanL, clean, child, legacyNames]

/-- `ret_prop` and `ret_ctx`: a root that `hydrate` mounts after a failed hydration. -/
def readRoot : Root String :=
  ⟨dev, [("a", .prop "q"), ("b", .ctx "k")], [.throws [0] "x"], [.text (.st "a")]⟩

/-- What the returned object reads. -/
def reads : List (Option String) :=
  match hydrate ⟨"", 0⟩ { props := [("q", "Q")], context := some [("k", "K")] } none none readRoot
      [.openB 0, .text 0 "Q", .closeB 0] {} with
  | .returned x _ (some false) => [readP "" x x.ret "a", readP "" x x.ret "b"]
  | _ => []

#guard reads == [some "Q", some "K"]

example : noCtx ([.throws [0] "x"] : List (Stm String)) := by simp [noCtx]

/-- The hypothesis of `hydrate_boundary`: the content of the boundary of `root` throws at the first
    attempt while it is hydrated from the output that the server made for it. -/
def inBoundary : Bool :=
  match instL ⟨"", 0⟩ [none] [] 0 [child [0]]
    (some (srvL (fun r => r.val "" []) [.el 1 "b" [.lit 2 "x"], .boundary .content .absent none [.lit 3 "y"]] ++
      .closeB 0 :: [.text 9 "z"])) {} with
  | (_, .error (.err _)) => true
  | _ => false

#guard inBoundary

end SvelteSSR.Pkg18SsrHydration06.Ex
