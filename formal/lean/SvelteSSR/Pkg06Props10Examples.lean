/-
  Annex D.7 (SvelteSSR), package 06-props-10: the hypotheses of the theorems of the package can hold
  together, and the theorems say something about renders in which every part of the model does something.
-/
import SvelteSSR.Pkg06Props10Parse
import SvelteSSR.Pkg06Props10Inspect
import SvelteSSR.Pkg06Props10Client
import SvelteSSR.Pkg18SsrHydration05Examples

namespace SvelteSSR.Pkg06Props10.Examples

/-- The nodes of a fragment. -/
def frag : List Node → Frag
  | [] => .nil
  | n :: ns => .cons n (frag ns)

/-- ```
    const id = $props.id();
    let { x = $bindable(5), y = 'f', ...rest } = $props();
    ```
    `{x}` `{typeof y}` `{Object.keys(rest).join(',')}` -/
def child : Comp := .mk true (.pattern [⟨.name "x", some (.log "x" (.lit (.num 5))), true⟩, ⟨.name "y", some (.log "y" (.lit (.str "f"))), false⟩] true) []
  (frag [.text (.var 1), .text (.typeof (.var 2)), .text (.keys (.var 3))])

/-- `const id = $props.id(); let v = $state(); let w = $state('w'); $inspect(v).with((type, value) => log('called', type));`
    and the template `<div>{v}</div><C bind:x={v} y={null} z={1} /><C bind:x={w} />{#if v}<div>a<span>b</span></div>{/if}`. -/
def app : Comp := .mk true .none
  [.letv (.lit .undef), .letv (.lit (.str "w")), .expr (.inspectW (.cons (.var 1) .nil) (.lit .undef) (.log "called" (.var 3)))]
  (frag [.el "div" (frag [.text (.var 1)]), .comp [.bind "x" (.var 1), .prop "y" (.lit .null), .prop "z" (.lit (.num 1))] false child,
    .comp [.bind "x" (.var 2)] true child, .ifc (.var 1) (frag [.el "div" (frag [.text (.lit (.str "a")), .el "span" (frag [.text (.lit (.str "b"))])])]) .nil])

/-- An `idPrefix` with characters that end a comment or a tag elsewhere. -/
def cfg : Cfg := { dev := true, pre := some "-a>b-".toList }

/-- A property of a render that completes. -/
def holds (r : Except Err OT × St) (f : OT → St → Bool) : Bool :=
  match r with
  | (.ok o, s) => f o s
  | _ => false

theorem of_holds {r : Except Err OT × St} {f : OT → St → Bool} (h : holds r f = true) : ∃ o s, r = (.ok o, s) ∧ f o s = true := by
  unfold holds at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

/-- The render of `app` completes after two renderings of its template, with the value of the first child in the
    content before it, and its output satisfies the hypotheses of `server_recover`. -/
theorem app_ok : ∃ o s, render cfg [] app = (.ok o, s) ∧
    (o.wf && decide (bodyText o =
        ("<!--[--><!--$-a>b--s1--><div>5</div><!--$-a>b--s4-->5objectz<!----><!--$-a>b--s5-->wstringchildren<!----><!--[--><div>a<span>b</span></div><!--]--><!----><!--]-->").toList) &&
      decide (s.trace.count (.render [0]) = 2) && decide (o.ids.length = 3) && decide (s.trace.count (.log "called") = 1)) = true :=
  of_holds (by decide +kernel)

/-- `server_unique` and `server_recover` for it. -/
example : ∃ o s, render cfg [] app = (.ok o, s) ∧ (uids s.trace).Nodup ∧ idsInL (parseHtml (bodyText o)) = o.ids := by
  obtain ⟨o, s, h, k⟩ := app_ok
  simp only [Bool.and_eq_true] at k
  exact ⟨o, s, h, (server_unique h).1, (server_recover h k.1.1.1.1 (by intro p e; cases e; decide)).2⟩

/-- `<p>{'<!--$x-->'}</p><p><C /></p>`: `server_markers` holds for elements that the parser of the model does not admit, and a
    text that looks like a marker is none. -/
theorem p_ok : ∃ o s, render cfg [] (.mk true .none [] (frag [.el "p" (frag [.text (.lit (.str "<!--$x-->"))]), .el "p" (frag [.comp [] false child])])) = (.ok o, s) ∧
    (o.named && !o.wf && decide (o.ids.length = 2)) = true := of_holds (by decide +kernel)

example : ∃ o : OT, markers (run .data (normNL (bodyText o))) = o.ids ∧ o.ids.length = 2 := by
  obtain ⟨o, s, h, k⟩ := p_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨o, server_markers h k.1.1 (by intro p e; cases e; decide), k.2⟩

/-- The value of an `idPrefix` with U+000D is not in the parsed output: the hypothesis of `server_recover` is
    necessary. -/
example : holds (render { pre := some ['a', '\r'] } [] child) (fun o _ => decide (idsInL (parseHtml (bodyText o)) ≠ o.ids)) = true := by
  decide +kernel

/-- There are phases of an instance that calls `$props.id()`, declares props and has a rest binding: the
    hypothesis of `decl_prop`, `decl_order`, `decl_rest`, `server_id`, `final_values` and `rerender`. -/
theorem child_ok : ∃ o fs s, rComp cfg [] [("y", .val .null), ("z", .val (.num 1)), ("$$slots", .val .fn)] child {} = (.ok (o, fs), s) ∧
    fs = [("x", .num 5)] ∧ s.trace.contains (.fb [0] 0) = true ∧ s.trace.contains (.fb [0] 1) = false := by
  have h : (match rComp cfg [] [("y", .val .null), ("z", .val (.num 1)), ("$$slots", .val .fn)] child {} with
      | (.ok (_, fs), s) => decide (fs = [("x", .num 5)]) && (s.trace.contains (.fb [0] 0) && !s.trace.contains (.fb [0] 1))
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i o fs s e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨o, fs, s, e, h.1, h.2.1, h.2.2⟩
  · cases h

/-- Its rest object has the key `z` only: not `y`, which the pattern has, and not the reserved key. -/
example : restKeys [("y", .val .null), ("z", .val (.num 1)), ("$$slots", .val .fn)] (["x", "y"] ++ cfg.reserved) = ["z"] := by decide +kernel

example : ∃ (o : OT) (u : Str) (kids : List OT), o = .inst (some u) kids ∧ u = uidOf cfg.pre 1 := by
  obtain ⟨o, fs, s, h, _⟩ := child_ok
  obtain ⟨ph⟩ := rComp_ok h
  obtain ⟨u, e, k, _⟩ := server_id ph
  exact ⟨o, u, _, k, e⟩

/-- No code of `child` assigns the variable of `$props.id()` (`server_id_kept`). -/
example : holds (match rComp cfg [] [] child {} with | (.ok (o, _), s) => (.ok o, s) | (.error e, s) => (.error e, s))
    (fun _ s => s.trace.all fun e => match e with | .write _ 0 _ => false | _ => true) = true := by decide +kernel

/-- A declaration that throws (`decl_throws`): the fallback of the second prop. -/
example : (match rParams [] {} 0 [⟨.name "a", some (.lit .null), false⟩, ⟨.name "b", some (.fail "b"), false⟩, ⟨.name "c", some (.log "c" .new), false⟩] {} with
    | (.error e, s) => decide (e = .user "b") && !s.trace.contains (.log "c") | _ => false) = true := by decide +kernel

/-- `let { a, b = c, c } = $props()` with a value for `c` only (`decl_later`): a ReferenceError; and without the use of
    `c` before its declaration there is none. -/
example : (match rDecl {} [("c", .val (.num 1))] {} (.pattern [⟨.name "a", none, false⟩, ⟨.name "b", some (.var 2), false⟩, ⟨.name "c", none, false⟩] true) {} with
    | (.error e, _) => decide (e = .refErr) | _ => false) = true ∧
    (match rDecl {} [("c", .val (.num 1))] {} (.pattern [⟨.name "c", none, false⟩, ⟨.name "a", none, false⟩, ⟨.name "b", some (.var 0), false⟩] true) {} with
    | (.ok r, s) => decide (s.val r.1.vars[2]! = .num 1) | _ => false) = true := by decide +kernel

/-- The scope of a parent with two variables, the first `undefined`. -/
def env : Env := { vars := [0, 1], dev := true }
def st : St := { cells := [.undef, .str "w"], heap := [[("k", .num 1)]] }

/-- `<C bind:x={v} /><C bind:x={w} />` as two elements: the first assigns `v` and the rendering is stale; the second
    assigns nothing (the hypotheses of `server_writeback_vars` and of `last_consistent`). -/
example : VarBinds [.bind "x" (.var 0)] ∧ (match rNode cfg env (.comp [.bind "x" (.var 0)] false child) st with
    | (.ok _, s) => decide (s.val 0 = .num 5) && !s.settled | _ => false) = true :=
  ⟨by intro k b h; simp only [List.mem_singleton, Arg.bind.injEq] at h; exact ⟨0, h.2⟩, by decide +kernel⟩
example : (match rNode cfg env (.comp [.bind "x" (.var 1)] false child) st with
    | (.ok _, s) => decide (s.val 1 = .str "w") && s.settled | _ => false) = true := by decide +kernel

/-- `let { x = $bindable(5) } = $props(); x = 'child';` and `{x}`. -/
def writer : Comp := .mk false (.pattern [⟨.name "x", some (.lit (.num 5)), true⟩] false) [.expr (.set 0 (.lit (.str "child")))] (frag [.text (.var 0)])

/-- Whether after `<C bind:x={b} />` the object `o` is `obj`, the second variable is `v` and the flag of the parent is `f`. -/
def after (b : Bnd) (obj : Obj) (v : Val) (f : Bool) : Bool :=
  match rNode cfg env (.comp [.bind "x" b] false writer) { cells := [.ref 0, .undef], heap := [[("k", .num 1)]] } with
  | (.ok _, s) => decide (s.heap = [obj]) && decide (s.val 1 = v) && s.settled == f
  | _ => false

/-- `<C bind:x={o.k} />` with `o.k` 1: the object keeps it (`local_assign`, `Wrote.kept`); with `o.m` undefined, it receives the
    final value of the child (`assigned_member`). The same with a getter and a setter (`assigned_function`). -/
example :
    after (.mem (.var 0) "k") [("k", .num 1)] .undef true = true ∧
    after (.mem (.var 0) "m") [("k", .num 1), ("m", .str "child")] .undef false = true ∧
    after (.fn (.get (.var 0) "k") (.set 1 (.var 2))) [("k", .num 1)] .undef true = true ∧
    after (.fn (.var 1) (.set 1 (.cat (.var 2) (.lit (.str "!"))))) [("k", .num 1)] (.str "child!") false = true := by decide +kernel

/-- `$inspect(o).with((type, o) => o.k = 2)`: the callback changes the object itself (`with_dev`, `with_not_copied`). -/
example : (match ev { env with vars := [0] } (.inspectW (.cons (.var 0) .nil) (.lit .undef) (.put (.var 2) "k" (.lit (.num 2))))
      { cells := [.ref 0], heap := [[("k", .num 1)]] } with
    | (.ok r, s) => decide (r = .undef ∧ s.heap = [[("k", .num 2)]] ∧ s.trace.contains (.call [] [.str "init", .ref 0]) = true) | _ => false) = true := by
  decide +kernel

/-- The plain form writes once (`plain_dev`). -/
example : (match ev env (.inspect (.cons (.var 1) .nil)) st with
    | (.ok _, s) => decide (s.trace = [.thunk [], .out [] [.str "w"]]) | _ => false) = true := by decide +kernel

/-- `production` needs its hypothesis: in development mode the callback logs. -/
example : (render cfg [] app).2.trace.contains (.log "called") = true ∧ (render cfg [] app.strip).2.trace.contains (.log "called") = false ∧
    (render { cfg with dev := false } [] app).2.trace.contains (.log "called") = false := by decide +kernel

/-! ## The client -/

open Pkg18SsrHydration05 in
/-- A root and a child that call `$props.id()`. -/
def root : Root := { id := true, body := [.text [.uid], .comp "C".toList true [] [.text [.uid]]] }

open Pkg18SsrHydration05 in
/-- The hypotheses of `hydrated_id` and `client_id_string` hold for it. -/
example (σ ρ : Pkg18SsrHydration05.Env) : ∃ x, Pkg18SsrHydration05.hydrate ρ true root (output true (Pkg18SsrHydration05.render σ [] root {}).2) {} = some x ∧
    ∀ y, x.root.at_ [1] = some y → ∃ u, Client.idValue y = some (.str u) := by
  have hD : Holds true (Pkg18SsrHydration05.render σ [] root {}).2 (output true (Pkg18SsrHydration05.render σ [] root {}).2) := by
    simpa using holds_self true (Pkg18SsrHydration05.render σ [] root {}).2 [] [] rfl
  obtain ⟨x, h, _⟩ := Client.hydrated_id (σ := σ) (ρ := ρ) (cdev := true) (pre := []) (r := root) (s0 := {}) (s := {}) (by decide) hD
  exact ⟨x, h, fun y hy => Client.client_id_string (.inr h) (p := [1]) (n := "C".toList) (effs := []) (body := [.text [.uid]]) (by rfl) hy⟩

end SvelteSSR.Pkg06Props10.Examples
