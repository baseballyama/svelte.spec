/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the subcommand `directive-hosts` of
  `svelte-model` (sec-annex-d-core-executable): the calls and teardowns of the actions, attachments and
  `$effect`s of a page (`run`).

  Input: one object, or an array of objects, `{"components": [{"name", "pre", "effs", "component"}], "vars":
  [[name, text]], "ops": [{"set": [[name, text]]} | {"unmount": true}]}`: the components, the first of
  which is the root, each with the labels of the `$effect.pre` and `$effect` calls of its script and its
  abstract syntax; the variables of the root, each the value of an expression of the tiny language, in which
  a function is `{fn: 'label'}`; and the operations.

  Output: `{"steps": [{"lines", "html", "inTreeOrder"}]}`: for the mount and for each operation what happened: `pre l`, the
  callback of a `$effect.pre`; `l(host)`, the call of an action or attachment with the canonical DOM of its
  element at that time, or `window`, `document` or `body`; `l()`, a `$effect`; and `~l #k`, the teardown
  for the `k`-th call since the mount (which tells the hosts of one directive apart), with ` in` if the element is in the document; the canonical DOM of the page after it; and whether the calls,
  which are in the order in which their effects were created (`St.created`), are in the order of the effect tree too.
-/
import SvelteRender.Pkg14ElementDirectives09Lower

namespace SvelteRender.Pkg14ElementDirectives09

open SvelteCore Lean SvelteRender.Tiny

/-- An operation of the input (sec-annex-d-core-executable). -/
structure OpIn where
  set : Option (List (String × String)) := none

instance : FromJson OpIn where
  fromJson? j := match j.getObjVal? "set" with
    | .ok v => do pure ⟨some (← fromJson? v)⟩
    | .error _ => pure ⟨none⟩

/-- The input of `directive-hosts` (sec-annex-d-core-executable). -/
structure HostsIn where
  components : List CompIn
  vars : List (String × String)
  ops : List OpIn
deriving FromJson

/-- The name of a special target in the output. -/
def Target.show : Target → String
  | .window => "window"
  | .document => "document"
  | .body => "body"

/-- The number of the last call of the effect `u` in `calls`, the calls so far, the last one first. -/
def callNo (u : User) : List User → Nat
  | [] => 0
  | v :: vs => if v.id = u.id ∧ v.kind = u.kind ∧ v.pos = u.pos then vs.length + 1 else callNo u vs

/-- A line of the log as it is shown, `calls` being the calls before it, the last one first. -/
def showEntry (calls : List User) (e : Entry TV) : String :=
  match e.ev with
  | .pre _ l => s!"pre {l}"
  | .call u => match u.host with
    | .element => s!"{u.label}({SvelteRender.Cmd.canon e.dom.toList}){if e.live then "" else " out"}"
    | .target t => s!"{u.label}({t.show})"
    | .component => s!"{u.label}()"
  | .tear u => s!"~{u.label} #{callNo u calls}{if u.host = .element && e.live then " in" else ""}"

/-- The lines of a log. -/
def showLog : List User → List (Entry TV) → List String
  | _, [] => []
  | calls, e :: es => showEntry calls e :: showLog (match e.ev with
      | .call u => u :: calls
      | _ => calls) es

/-- The values of variables of the input. -/
def valuesOf (vs : List (String × String)) : Except String (List (String × TV)) :=
  vs.mapM (fun (n, t) => do pure (n, ← Pkg14ElementDirectives05.valueOf t))

/-- The output of `directive-hosts` for one input. -/
def runHosts (j : Json) : Except String Json := do
  let i : HostsIn ← fromJson? j
  let t ← lowerRoot i.components
  let vars ← valuesOf i.vars
  let out (q p : Page TV Scp) (before : Nat) : Json := Json.mkObj
    [("lines", toJson ((showLog [] p.st.log).drop before)),
      ("html", toJson (SvelteRender.Cmd.canon p.n.dom)),
      ("inTreeOrder", Json.bool (q.st.created == q.n.users.filter (·.due)))]
  -- the scopes of the changes, up to the unmount
  let scopes ← (i.ops.takeWhile (·.set.isSome)).foldlM (fun (acc : List (List (String × TV))) o => do
    pure (acc ++ [(← valuesOf (o.set.getD [])) ++ (acc.getLast?.getD vars)])) []
  let s0 : Scp := .mk vars none
  let page := fun k => run t s0 ((scopes.take k).map (.mk · none))
  let steps := out (builtPage t s0) (page 0) 0 :: (indexed scopes 0).map (fun (vs, k) =>
    out (changedPage t (.mk vs none) (page k)) (page (k + 1)) (page k).st.log.length)
  let last := page scopes.length
  let steps := steps ++ if scopes.length < i.ops.length then
    [out ⟨.nil, last.st⟩ (unmountPage last) last.st.log.length] else []
  pure (Json.mkObj [("steps", Json.arr steps.toArray)])

/-- The subcommand `directive-hosts` (sec-annex-d-core-executable). -/
def hostsCommand : SvelteCore.Command where
  name := "directive-hosts"
  summary := "the calls and teardowns of the actions, attachments and $effects of a page, with the hosts, " ++
    "from its mount to its unmount (input: {components, vars, ops} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runHosts x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runHosts j

end SvelteRender.Pkg14ElementDirectives09
