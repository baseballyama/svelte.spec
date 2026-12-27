/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: the subcommands `directives-server` and
  `directives-hydrate` of `svelte-model` (sec-annex-d-core-executable).

  `directives-server` renders a program (`renderHtml`, the function of the theorems of
  `Pkg14ElementDirectives10Server.lean`) with the small expression language `Ex`, in which an expression can write to a log
  and throw. Input: an array of `{"components": [{"name", "script", "body"}]}`, the first component being
  the root. Output for each: `{"html", "log"}`, where `html` is the canonical form of the document that the model
  of the HTML parser makes of the output, or `{"throws", "log"}`.

  `directives-hydrate` has the input of `directive-hosts` (`Pkg14ElementDirectives09Command.lean`). It renders the page on the
  server (`serve`), parses the text (`docOf`), and hydrates it (`hydratePage`, `hydrateRun`). A host is
  shown as `#i` when it is the `i`-th element of the document before hydration, in document order, from 0 on, and as
  `new` when it was created later.
-/
import SvelteSSR.Pkg14ElementDirectives10
import SvelteSSR.Pkg14ElementDirectives10Hydrate
import SvelteRender.Pkg14ElementDirectives09Command

namespace SvelteSSR.Pkg14ElementDirectives10.Cmd

open Lean

/-! ## A small expression language -/

/-- A value: `fn` is a function with a label. -/
inductive JV where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | fn (l : String)
  | arr (xs : List JV)
  | obj (ps : List (PKey × JV))
deriving Inhabited

/-- An expression: a value, a variable, a property, an array, an object (a property with the key `none` is a spread),
    the number of the properties of an object under Symbols, `note(l, e)`, which writes `l` to the log and is the value of `e`, and `fail(l)`, which writes `l` and throws. -/
inductive Ex where
  | val (v : JV)
  | var (x : String)
  | get (e : Ex) (k : String)
  | arr (xs : List Ex)
  | obj (ps : List (PKey × Ex))
  | syms (e : Ex)
  | note (l : String) (e : Ex)
  | fail (l : String)
deriving Inhabited

/-- The state: the log. -/
abbrev Log := List String

/-- The value of an own property. -/
def JV.get (v : JV) (k : PKey) : JV := match v with
  | .obj ps => (ps.lookup k).getD .undef
  | _ => .undef

/-- An object: of properties with the same key the last value, at the place of the first. -/
def mkObj (ps : List (PKey × JV)) : JV :=
  .obj (ps.foldl (fun l p => if l.any (·.1 == p.1) then l.map (fun q => if q.1 = p.1 then p else q) else l ++ [p]) [])

/-- ToBoolean. -/
def JV.truthy : JV → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => n ≠ 0
  | .str s => s ≠ ""
  | _ => true

mutual
/-- ToString; the text of a function is not modelled. -/
def JV.text : JV → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .str s => s
  | .fn _ => "[function]"
  | .arr xs => ",".intercalate (textL xs)
  | .obj _ => "[object Object]"
/-- The Strings of the elements of an array for `join`. -/
def textL : List JV → List String
  | [] => []
  | .undef :: xs => "" :: textL xs
  | .null :: xs => "" :: textL xs
  | x :: xs => x.text :: textL xs
end

mutual
/-- Clsx (sec-toclassvalue). -/
def JV.clsx : JV → String
  | .str s => s
  | .num n => toString n
  | .arr xs => " ".intercalate (clsxL xs)
  | .obj ps => " ".intercalate (ps.filterMap fun
    | (.str k, v) => if v.truthy then some k else none
    | _ => none)
  | _ => ""
/-- The parts of an array. -/
def clsxL : List JV → List String
  | [] => []
  | x :: xs => if x.truthy && x.clsx ≠ "" then x.clsx :: clsxL xs else clsxL xs
end

/-- ToClassValue (sec-toclassvalue). -/
def JV.toClass : JV → JV
  | .arr xs => .str (JV.clsx (.arr xs))
  | .obj ps => .str (JV.clsx (.obj ps))
  | .undef => .str ""
  | .null => .str ""
  | v => v

mutual
/-- The evaluation of an expression. -/
def evalE (env : Env JV) : Ex → M JV Log JV
  | .val v => pure v
  | .var x => pure ((env.lookup x).getD .undef)
  | .get e k => do
    let v ← evalE env e
    pure (v.get (.str k))
  | .arr xs => do
    let vs ← evalL env xs
    pure (.arr vs)
  | .obj ps => do
    let vs ← evalP env ps
    pure (mkObj vs)
  | .syms e => do
    let v ← evalE env e
    pure (.num (match v with
      | .obj ps => (ps.filter (!·.1.isStr)).length
      | _ => 0))
  | .note l e => do
    modify (· ++ [l])
    evalE env e
  | .fail l => do
    modify (· ++ [l])
    throw (some (.str l))
/-- The values of expressions, in order. -/
def evalL (env : Env JV) : List Ex → M JV Log (List JV)
  | [] => pure []
  | e :: es => do
    let v ← evalE env e
    let vs ← evalL env es
    pure (v :: vs)
/-- The properties of an object, in order. -/
def evalP (env : Env JV) : List (PKey × Ex) → M JV Log (List (PKey × JV))
  | [] => pure []
  | (k, e) :: ps => do
    let v ← evalE env e
    let vs ← evalP env ps
    pure ((k, v) :: vs)
end

/-- The oracle of the language. -/
def orc : Orc Ex JV Log where
  eval := evalE
  own | .obj ps => ps
      | _ => []
  obj := mkObj
  truthy := JV.truthy
  nullish | .undef | .null => true
          | _ => false
  isFn | .fn _ => true
       | _ => false
  absent | .undef | .null => true
         | .str s => s = ""
         | _ => false
  text v := pure v.text
  classValue v := pure v.toClass
  list | .arr xs => pure xs
       | _ => pure []

/-! ## Input -/

/-- A key: a String, or `{"sym": n}`. -/
def keyOf (j : Json) : Except String PKey := match j with
  | .str s => pure (.str s)
  | _ => return .sym (← j.getObjValAs? Nat "sym")

/-- A member of an array. -/
def nth (j : Json) (i : Nat) : Except String Json := j.getArrVal? i

/-- The members of an array. -/
def items (j : Json) : Except String (List Json) := return (← j.getArr?).toList

/-- An expression, from its JSON form. -/
partial def exOf (j : Json) : Except String Ex := do
  match j with
  | .null => pure (.val .null)
  | .bool b => pure (.val (.bool b))
  | .num _ => return .val (.num (← j.getInt?))
  | .str s => pure (.val (.str s))
  | _ =>
    match (← (← nth j 0).getStr?) with
    | "undefined" => pure (.val .undef)
    | "fn" => return .val (.fn (← (← nth j 1).getStr?))
    | "var" => return .var (← (← nth j 1).getStr?)
    | "get" => return .get (← exOf (← nth j 1)) (← (← nth j 2).getStr?)
    | "arr" => return .arr (← (← items (← nth j 1)).mapM exOf)
    | "obj" => return .obj (← (← items (← nth j 1)).mapM fun p => return (← keyOf (← nth p 0), ← exOf (← nth p 1)))
    | "syms" => return .syms (← exOf (← nth j 1))
    | "note" => return .note (← (← nth j 1).getStr?) (← exOf (← nth j 2))
    | "fail" => return .fail (← (← nth j 1).getStr?)
    | k => throw s!"expression {k}"

/-- An item of a start tag. -/
def itOf (j : Json) : Except String (It Ex) := do
  let e ← exOf (← nth j 1)
  let name := do (← nth j 2).getStr?
  match (← (← nth j 0).getStr?) with
  | "attr" => return .attr (← name) e
  | "class" => return .classAttr ((← name) = "clsx") e
  | "style" => pure (.styleAttr e)
  | "class:" => return .classDir (← name) e
  | "style:" => return .styleDir (← name) e false
  | "style:important" => return .styleDir (← name) e true
  | "spread" => pure (.spread e)
  | "use" => return .use e (← match nth j 2 with
    | .ok a => some <$> exOf a
    | .error _ => pure none)
  | "attach" => pure (.attach e)
  | k => throw s!"item {k}"

/-- An item of the tag of a component. -/
def prOf (j : Json) : Except String (Pr Ex) := do
  let e ← exOf (← nth j 1)
  match (← (← nth j 0).getStr?) with
  | "attr" => return .prop (← (← nth j 2).getStr?) e
  | "spread" => pure (.spread e)
  | "attach" => pure (.attach e)
  | k => throw s!"prop {k}"

/-- The scoping class: a String, or null. -/
def hashOf (j : Json) : Option String := match j with
  | .str s => some s
  | _ => none

/-- A node of a template. -/
partial def ndOf (j : Json) : Except String (Nd Ex) := do
  let kids (i : Nat) : Except String (List (Nd Ex)) := do (← items (← nth j i)).mapM ndOf
  let its (i : Nat) : Except String (List (It Ex)) := do (← items (← nth j i)).mapM itOf
  match (← (← nth j 0).getStr?) with
  | "text" => return .text (← exOf (← nth j 1))
  | "el" => return .el .html (← (← nth j 1).getStr?) (hashOf (← nth j 4)) (← its 2) (← kids 3)
  | "dyn" => return .dyn .html (← exOf (← nth j 1)) (hashOf (← nth j 4)) (← its 2) (← kids 3)
  | "special" => return .special (← (← nth j 1).getStr?) (← its 2)
  | "if" => return .ifb (← exOf (← nth j 1)) (← kids 2) (← kids 3)
  | "each" => return .each (← exOf (← nth j 1)) (← (← nth j 2).getStr?) (← kids 3) []
  | "comp" => return .comp (← (← nth j 1).getStr?) (← (← items (← nth j 2)).mapM prOf) (← kids 3)
  | "children" => pure .children
  | k => throw s!"node {k}"

/-- A component with its name. -/
def compOf (j : Json) : Except String (String × Comp Ex) := do
  let script ← (← items (← j.getObjVal? "script")).mapM fun d => do
    pure (← (← nth d 0).getStr?, ← exOf (← nth d 1))
  pure (← j.getObjValAs? String "name", ⟨script, ← (← items (← j.getObjVal? "body")).mapM ndOf⟩)

/-! ## Output -/

/-- The members in the order of their Strings. -/
def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

/-- An attribute in the canonical form: the class tokens, or the declarations of the style, sorted. -/
def canonAttr (a : Str × Str) : String :=
  let v := String.ofList a.2
  let v := if a.1 = classKey then " ".intercalate (sorted (SvelteRender.classTokens v))
    else if a.1 = styleKey then
      let ds := SvelteRender.Integ.declsOf (SvelteRender.Integ.CssTok.tok v)
      ";".intercalate (sorted (ds.map fun d => s!"{d.1}:{d.2.1}{if d.2.2 then "!important" else ""}"))
    else v
  s!" {String.ofList a.1}={toJson v |>.compress}"

mutual
/-- The canonical form of a node. -/
def canonN : DNode Unit → String
  | .text d => String.ofList d
  | .element _ n as _ ks => s!"<{String.ofList n}{String.join (sorted (as.map canonAttr))}>{canonNs ks}</{String.ofList n}>"
  | _ => ""
/-- The canonical form of nodes. -/
def canonNs : List (DNode Unit) → String
  | [] => ""
  | x :: xs => canonN x ++ canonNs xs
end

/-- The output of `directives-server` for one program. -/
def runServer (j : Json) : Except String Json := do
  let P ← (← items (← j.getObjVal? "components")).mapM compOf
  let root ← match P with
    | (n, _) :: _ => pure n
    | [] => throw "no component"
  let r := renderHtml orc orc.own P 100 root (.obj []) []
  match r.1 with
  | .ok html => pure (Json.mkObj [("html", Json.str (canonNs (parseHtml html))), ("log", toJson r.2)])
  | .error (some v) => pure (Json.mkObj [("throws", Json.str v.text), ("log", toJson r.2)])
  | .error none => throw "unknown component"

/-! ## Hydration -/

open SvelteRender.Pkg14ElementDirectives09 in
/-- A line of the log; `k` is the number of elements of the document before hydration. -/
def showLine (k : Nat) (calls : List User) (e : Entry SvelteRender.Tiny.TV) : String :=
  match e.ev with
  | .call u => if u.host = .element then
      s!"{u.label}({if u.id < k then s!"#{u.id}" else "new"} {SvelteRender.Cmd.canon e.dom.toList}){if e.live then "" else " out"}"
    else showEntry calls e
  | _ => showEntry calls e

open SvelteRender.Pkg14ElementDirectives09 in
/-- The lines of a log. -/
def showLines (k : Nat) : List User → List (Entry SvelteRender.Tiny.TV) → List String
  | _, [] => []
  | calls, e :: es => showLine k calls e :: showLines k (match e.ev with
      | .call u => u :: calls
      | _ => calls) es

open SvelteRender.Pkg14ElementDirectives09 in
/-- The output of `directives-hydrate` for one page: whether the parsing model covers the server output (`wfList`),
    the number of the elements in it, and for the hydration, each change and the unmount the new lines of
    the log and the DOM. -/
def runHydrate (j : Json) : Except String Json := do
  let i : HostsIn ← fromJson? j
  let t ← lowerRoot i.components
  let vars ← valuesOf i.vars
  let scopes ← (i.ops.takeWhile (·.set.isSome)).foldlM (fun (acc : List (List (String × SvelteRender.Tiny.TV))) o => do
    pure (acc ++ [(← valuesOf (o.set.getD [])) ++ (acc.getLast?.getD vars)])) []
  let s0 : Scp := .mk vars none
  let out := Hyd.serve t s0
  let D := Hyd.docOf (serList out)
  let page (k : Nat) : Except String (Page SvelteRender.Tiny.TV Scp) :=
    match Hyd.hydrateRun t s0 D.1 D.2 ((scopes.take k).map (.mk · none)) with
    | some p => pure p
    | none => throw "mismatch"
  let step (p : Page SvelteRender.Tiny.TV Scp) (before : Nat) : Json := Json.mkObj
    [("lines", toJson ((showLines D.2 [] p.st.log).drop before)), ("html", toJson (SvelteRender.Cmd.canon p.n.dom))]
  let first ← page 0
  let steps ← (List.range scopes.length).mapM fun k => do
    pure (step (← page (k + 1)) (← page k).st.log.length)
  let last ← page scopes.length
  pure (Json.mkObj [("covered", Json.bool (wfList .html out)), ("elements", toJson D.2),
    ("steps", Json.arr (step first 0 :: steps ++ [step (unmountPage last) last.st.log.length]).toArray)])

/-- A command for one input or an array of them. -/
def each (f : Json → Except String Json) (j : Json) : Except String Json := match j with
  | .arr xs => do
    let outs ← xs.toList.mapM (fun x => match f x with
      | .ok o => pure o
      | .error e => pure (Json.mkObj [("error", Json.str e)]))
    return Json.arr outs.toArray
  | _ => f j

/-- The subcommand `directives-server` (sec-annex-d-core-executable). -/
def serverCommand : SvelteCore.Command where
  name := "directives-server"
  summary := "the server output of start tags with class:, style: and use: directives, attach tags and spread attributes " ++
    "with Symbol keys, and which expressions are evaluated (input: {components} or an array of them)"
  run := each runServer

/-- The subcommand `directives-hydrate` (sec-annex-d-core-executable). -/
def hydrateCommand : SvelteCore.Command where
  name := "directives-hydrate"
  summary := "the calls and teardowns of the actions and attachments of a hydrated page, with the elements of the server " ++
    "output that they are called with (input: {components, vars, ops} or an array of them)"
  run := each runHydrate

end SvelteSSR.Pkg14ElementDirectives10.Cmd
