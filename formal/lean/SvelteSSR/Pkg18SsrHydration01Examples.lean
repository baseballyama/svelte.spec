/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the hypotheses of the theorems of
  `Pkg18SsrHydration01Proofs.lean` and `Pkg18SsrHydration01Result.lean` are satisfiable, with the host
  that `svelte-model render-api` uses (evaluated at build time).
-/
import SvelteSSR.Pkg18SsrHydration01Result
import SvelteSSR.Pkg18SsrHydration01Command

namespace SvelteSSR.Pkg18SsrHydration01.Ex

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR
open Cmd (js)

/-- A root with a prop with a fallback, a prop without one, a rest element and the counter of its
    module. -/
def plain : App :=
  { prog := ⟨[], []⟩, props := [⟨"a", "a", some (js "1 + 1")⟩, ⟨"b", "b", none⟩], rest := some "rest",
    script := [.const "c" (js "a + 1")],
    body := [.element .html "p" [] [.text [.expr (js "a"), .text "|", .expr (js "b"), .text "|",
      .expr (js "rest.x"), .text "|", .expr (js "c"), .text "|", .expr (js "runs")]],
      .element .html "svelte:head" [] [.element .html "i" [] [.text [.expr (js "a")]]]] }

/-- A root that calls `hydratable`. -/
def hyd : App := { plain with script := [.hydratable "c" "k</script>" (js "a + 1")] }

/-- A root with an `await` expression. -/
def awaits : App := { plain with script := [.const "c" (js "await a + 1")] }

/-- A root with an `await` expression whose constant the template does not read, and a call of
    `hydratable` after it. -/
def independent : App :=
  { prog := ⟨[], []⟩, props := [⟨"a", "x", none⟩, ⟨"b", "b", some (js "x + 1")⟩], rest := none,
    script := [.const "c" (js "await 1"), .hydratable "d" "k" (js "2")],
    body := [.ifb (js "x") [.text [.expr (js "b")]] [.text [.expr (js "d")]]] }

/-- A root whose output is always the same. -/
def fixed : App := { plain with props := [], rest := none, script := [], body := [.text [.text "x"]] }

/-- Options with a nonce and a hash. -/
def csp (nonce hash : Option TV) : Opts TV := { csp := some ⟨nonce, hash⟩ }

/-- The Strings of a session: what reading or awaiting gives, `!` before an exception. -/
def show1 : Out TV → List String
  | .str (.ok s) => [s]
  | .str (.error (.svelte c)) | .obj (.error (.svelte c)) => ["!" ++ c]
  | .str (.error (.user v)) | .obj (.error (.user v)) => ["!" ++ Tiny.toStr v]
  | .obj (.ok x) => [x.head, x.body, (match x.html with | .ok s => s | .error _ => "!")] ++ x.hashes

/-- What a program sees, and the number of instances. -/
def go (async : Bool) (a : App) (o : Opts TV) (ops : List Op) : Except String (List (List String) × Nat) :=
  match render (tinyHost async) a o 6 with
  | .ok s => let (l, s) := steps (tinyHost async) ops s; .ok (l.map fun p => show1 p.2, s.runs)
  | .error (.svelte c) => .error c
  | .error (.user _) => .error "user"

/-- Whether two outcomes are equal. -/
def same (x y : Except String (List (List String) × Nat)) : Bool :=
  match x, y with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

-- the hypotheses on the components and on the host
example : (plain.props.map (·.name)).Nodup ∧ (hyd.props.map (·.name)).Nodup := by decide
example : CallsHydratable hyd := ⟨_, _, _, List.mem_cons_self⟩
example : ¬CallsHydratable plain := by rintro ⟨n, k, e, h⟩; simp [plain] at h
example (m : Bool) : StrLaws (tinyHost m).S ∧ (tinyHost m).Z.Lawful := ⟨tinyHost_laws m, tinySer_lawful⟩
/-- A render result that was just created, and any later state of it, is reachable. -/
example (m : Bool) (a : App) (ops : List Op) :
    Reach (tinyHost m) a {} 0 (steps (tinyHost m) ops { app := a, opts := {}, runs := 0 }).2 :=
  ⟨_, ops, rfl, rfl⟩
/-- A host without `await` expressions. -/
example (m : Bool) : ∀ e, { tinyHost m with A := { tinyAsync with isAsync := fun _ => false } }.A.isAsync e
    = false := fun _ => rfl
/-- A component whose output does not depend on the instances created before. -/
example (m : Bool) (w w' : Nat) : perform (tinyHost m) fixed {} w .sync = perform (tinyHost m) fixed {} w' .sync := by
  simp only [perform_eq]; rfl

/-- A component without `await` expressions starts no asynchronous work; `independent` leaves its script. -/
example (ps : List (String × TV)) (w : Nat) : ¬Suspends (tinyHost true) plain ps w :=
  not_suspends _ _ _ _ (fun n e h => by
    simp only [plain, List.mem_singleton, Stm.const.injEq] at h
    obtain ⟨-, rfl⟩ := h; decide)
example : ¬StartsAsync (tinyHost true) fixed [] 0 := by
  rintro (h | h | h)
  · exact not_suspends _ _ _ _ (fun n e h => by cases h) h
  · cases h
  · cases h
example : StartsAsync (tinyHost true) independent [] 0 := .inl ⟨_, _, _, _, rfl, rfl, by simp⟩
#guard same (go true independent { props := some [("a", .num 1)] } [.read .body]) (.ok ([["<!--[--><!--[if-->2<!--|--><!--]--><!--]-->"]], 7))
#guard same (go true independent {} [.read .body]) (.ok ([["!await_invalid"]], 7))
#guard same (go false independent { props := some [("a", .num 1)] } [.read .body]) (.ok ([["!experimental_async"]], 7))

-- reads give the Strings of one render, and awaiting the output of the same component
#guard same (go true plain { props := some [("b", .str "B"), ("x", .num 5)] } [.read .body, .read .html, .read .head])
  (.ok ([["<!--[--><p>2|B|5|3|7</p><!--]-->"], ["<!--[--><p>2|B|5|3|7</p><!--]-->"], ["<!--[head--><i>2</i><!--|--><!--]-->"]], 7))
#guard same (go true plain {} [.await]) (go true plain { props := some [] } [.await])
#guard same (go false plain {} [.await, .read .body])
  (.ok ([["<!--[head--><i>2</i><!--|--><!--]-->", "<!--[--><p>2|||3|7</p><!--]-->", "<!--[--><p>2|||3|7</p><!--]-->"],
    ["<!--[--><p>2|||3|7</p><!--]-->"]], 7))
-- the checks
#guard same (go true plain (csp (some (.str "n")) (some (.num 1))) [.await]) (.error "invalid_csp")
#guard same (go true plain { idPrefix := some (.str "a---b") } [.read .head, .await, .read .html])
  (.ok ([["!invalid_id_prefix"], ["!invalid_id_prefix"], ["!invalid_id_prefix"]], 6))
#guard same (go true plain { idPrefix := some (.str "a-b-") } [.read .body]) (go true plain {} [.read .body])
-- a component with asynchronous work, and one that calls `hydratable`
#guard same (go true awaits {} [.read .body, .await])
  (.ok ([["!await_invalid"], ["<!--[head--><i>2</i><!--|--><!--]-->", "<!--[--><p>2|||3|8</p><!--]-->", "!"]], 8))
#guard same (go true hyd {} [.read .body]) (.ok ([["!server_context_required"]], 7))
#guard same (go false hyd {} [.await]) (.ok ([["!experimental_async_required"]], 7))

/-- The first node of the parsed head and the hashes of an awaited render, with the hash that the
    text of the node has. -/
def scriptOf (o : Opts TV) : Option (List (String × String) × Bool × Nat) :=
  match render (tinyHost true) hyd o 0 with
  | .error _ => none
  | .ok s => match (awaitObj (tinyHost true) s).1 with
    | .error _ => none
    | .ok x => match (parseHtml x.head.toList : List (DNode Unit)) with
      | .element _ _ as _ [.text t] :: _ =>
        some (as.map (fun a => (String.ofList a.1, String.ofList a.2)),
          x.hashes.all (· == cspHash sha256 (String.ofList t)), x.hashes.length)
      | _ => none

#guard scriptOf {} = some ([], true, 0)
#guard scriptOf (csp (some (.str "abc\"&<")) none) = some ([("nonce", "abc\"&<")], true, 0)
#guard scriptOf (csp (some (.str "abc")) (some (.str ""))) = some ([("nonce", "abc")], true, 0)
#guard scriptOf (csp (some (.str "")) (some (.str "yes"))) = some ([], true, 1)
#guard scriptOf (csp none (some (.bool true))) = some ([], true, 1)

end SvelteSSR.Pkg18SsrHydration01.Ex
