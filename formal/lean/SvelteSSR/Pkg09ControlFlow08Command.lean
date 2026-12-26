/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: the subcommand `ssr-blocks` of
  `svelte-model` (sec-annex-d-ssr-executable).

  Input: that of `ssr` (`main`, `components`, `steps`, optional `fuel`), with
    "hosts":  [["second", {"throw": "x"}, "first"], ...]   thenables: the steps of their `then`;
              the thenable number i is the value of the variable `p<i>`;
    "pairs":  [[server step, client step], ...]            hydrations.

  Output: { "steps": [{ "log":  [<text of an evaluated expression> | {"attrs": [<texts>]}
                                 | {"then": i, "args": ["null", "noop"]}, ...],
                        "html": <canonical DOM of the body, without markers> | "error": ... }, ...],
            "pairs": [{ "outcome", "html", ... as `hydrate`,
                        "client": <canonical DOM of `mount` with the client step>,
                        "neat", "still": <the hypotheses of `hydrate_other_values`> }, ...] }

  `log` and `html` are those of `lRender`; the hydrations are those of `SvelteSSR.hydrate` over the
  parsed HTML.
-/
import SvelteSSR.Exe
import SvelteSSR.Pkg09ControlFlow08Blocks
import SvelteSSR.Pkg09ControlFlow08Shape

namespace SvelteSSR.Pkg09ControlFlow08.Cmd

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd SvelteSSR SvelteSSR.Cmd Lean

set_option autoImplicit false

/-- The tiny operations of server rendering with thenables: the host object number i is a thenable
    whose method `then` has the steps `hosts[i]` (sec-isthenable). -/
def tinyT (hosts : List (List (ThenStep TV))) : TCtx TV :=
  { tinyS with
    isThenable := fun v => match v with
      | .host n => decide (n < hosts.length)
      | _ => false
    thenBody := fun v => match v with
      | .host n => hosts.getD n []
      | _ => []
    typeError := .str "TypeError" }

/-- The operations are lawful (`SCtx.Lawful`) whatever the thenables are. -/
theorem tinyT_lawful (hosts : List (List (ThenStep TV))) : (tinyT hosts).toSCtx.Lawful :=
  { text_string := tinyS_lawful.text_string
    string_ofString := tinyS_lawful.string_ofString
    nullish_ofString := tinyS_lawful.nullish_ofString }

/-- A step of `then`, from JSON. -/
def stepOf (j : Json) : Except String (ThenStep TV) :=
  match j with
  | .str "first" => pure .callFirst
  | .str "second" => pure .callSecond
  | _ => do pure (.throws (.str (← j.getObjValAs? String "throw")))

/-- The expressions of a list of parts. -/
def partTexts (ps : List TPart) : List String :=
  ps.filterMap fun
    | .expr e => some e.text
    | _ => none

/-- The expressions that an attribute evaluates on the server (event.server.omitted). -/
def attrTexts : RAttr → List String
  | .attr _ v | .classAttr v _ | .styleAttr v | .styleDir _ v _ => match v with
    | .expr e => [e.text]
    | .concat ps => partTexts ps
    | _ => []
  | .classDir _ e => [e.text]
  | .event _ _ => []

def argJson : Arg → Json
  | .null => "null"
  | .noop => "noop"

/-- An event of the log, as JSON; the value of an await block and a start tag without expressions
    are left out. -/
def evJson : Ev TV → Option Json
  | .eval e => some (.str e.text)
  | .attrs as =>
    let ts := as.flatMap attrTexts
    if ts.isEmpty then none else some (Json.mkObj [("attrs", toJson ts)])
  | .awaited _ => none
  | .callThen v a b => some (Json.mkObj
      [("then", match v with | .host n => toJson n | _ => Json.null),
       ("args", Json.arr #[argJson a, argJson b])])

/-- The neatness of a program, as a check (`Neat`). -/
def neatB (P : Prog) : Bool :=
  P.snippets.all (fun s => neatL s.2.body) && P.comps.all (fun c => neatL c.2.body)

/-- `Still` as a check. -/
def stillB (P : Prog) : Bool :=
  P.snippets.all (fun s => stillL s.2.body) && P.comps.all (fun c => stillL c.2.body)

theorem neatB_sound (P : Prog) (h : neatB P = true) : Neat P := by
  simp only [neatB, Bool.and_eq_true] at h
  exact ⟨fun _ _ hd => lookup_mem (fun d : SnipDef => neatL d.body) _ _ _ h.1 hd,
    fun _ _ hd => lookup_mem (fun d : CompDef => neatL d.body) _ _ _ h.2 hd⟩

theorem stillB_sound (P : Prog) (h : stillB P = true) : Still P := by
  simp only [stillB, Bool.and_eq_true] at h
  exact ⟨fun _ _ hd => lookup_mem (fun d : SnipDef => stillL d.body) _ _ _ h.1 hd,
    fun _ _ hd => lookup_mem (fun d : CompDef => stillL d.body) _ _ _ h.2 hd⟩

/-- The server render of a step: its log, and its body without markers or its exception. -/
def stepJson (lw : Lowered) (T : TCtx TV) (sc : Scope TV) : Json :=
  let r := lRender (L := Unit) lw.prog T modelMarkers lw.fuel sc lw.body
  let log := Json.arr (r.1.filterMap evJson).toArray
  match r.2 with
  | .error e => (errJson e).mergeObj (Json.mkObj [("log", log)])
  | .ok out => Json.mkObj [("log", log), ("html", Json.str (canonD (dStripL out)))]

/-- The hydration of the server output of one scope with another scope. -/
def pairJson (lw : Lowered) (T : TCtx TV) (ssc csc : Scope TV) : Json :=
  match ssrTree (L := Lis TV) lw.prog T.toSCtx modelMarkers lw.fuel ssc lw.body with
  | .error e => errJson e
  | .ok (body, head) =>
    let fresh := match mount lw.prog T.srv 0 lw.fuel [] csc lw.body with
      | .ok is => Json.str (canonD (dStripL (domOfL (Inst.viewL is))))
      | .error e => errJson e
    let hyd := match hydrate lw.prog T.toSCtx modelMarkers 0 lw.fuel csc lw.body
        (parseHtml (serList body)) head true with
      | .hydrated _ b _ log => Json.mkObj [("outcome", "hydrated"),
          ("html", Json.str (canonD (dStripL b))), ("actions", Json.arr (log.map actionJson).toArray)]
      | .recovered _ b _ _ => Json.mkObj [("outcome", "recovered"), ("html", Json.str (canonD b))]
      | .failed _ _ => Json.mkObj [("outcome", "failed")]
    hyd.mergeObj (Json.mkObj [("client", fresh),
      ("neat", toJson (neatL lw.body && neatB lw.prog)),
      ("still", toJson (stillL lw.body && stillB lw.prog))])

/-- `svelte-model ssr-blocks` on one input. -/
def run (j : Json) : Except String Json := do
  let lw ← lowerInput j
  let hostsJ : List (List Json) ← match j.getObjVal? "hosts" with
    | .ok h => fromJson? h
    | .error _ => pure []
  let hosts ← hostsJ.mapM fun l => l.mapM stepOf
  let T := tinyT hosts
  let vars : Scope TV := (List.range hosts.length).map fun i => (s!"p{i}", Bind.val (.host i))
  let scopes := lw.scopes.map (vars ++ ·)
  let pairs : List (Nat × Nat) ← match j.getObjVal? "pairs" with
    | .ok h => (fromJson? h : Except String (List (List Nat))).map fun l => l.filterMap fun
        | [a, b] => some (a, b)
        | _ => none
    | .error _ => pure []
  let ps ← pairs.mapM fun (a, b) => match scopes[a]?, scopes[b]? with
    | some s, some c => pure (pairJson lw T s c)
    | _, _ => throw "no such step"
  pure (Json.mkObj [("steps", Json.arr (scopes.map (stepJson lw T)).toArray),
    ("pairs", Json.arr ps.toArray)])

/-- The command `ssr-blocks` (sec-annex-d-core-executable). -/
def ssrBlocks : SvelteCore.Command :=
  { name := "ssr-blocks"
    summary := "server rendering of blocks with its evaluations and calls of then, and hydration over the output of other values"
    run := batch run }

end SvelteSSR.Pkg09ControlFlow08.Cmd
