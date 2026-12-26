/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the subcommand `component-attachments`
  of `svelte-model` (sec-annex-d-core-executable): attachments under attachment keys and on components
  (`run`), and its oracle.

  Input: an array of objects `{"tmpl": Tmpl, "legacy": bool, "boundary": bool, "vars": [[name, text]],
  "ops": [Op]}`. `Tmpl` is `{"comps": [{"parent": index | null, "items": [Item]}], "hosts": [{"owner": index,
  "items": [Item]}]}`: component tags, and elements in tree order; an `Item` is `["attr", name, text]`,
  `["view", "props" | "rest" | "$$props" | "$$restProps", [name]]`, `["obj", text]` (a spread of another
  object), or, on a component, `["attach", text]`. An operation is `{"set": [[name, text]]}`,
  `{"do": "hide" | "unmount"}` or `{"swap": Tmpl}`. The texts are expressions of the tiny language, with
  functions as in `apply-attachment`; a function with a property `fresh` is a new value each time it is
  evaluated, as a function expression is. The properties `@att0` to `@att9` of a spread object stand for
  properties whose keys are ten attachment keys, and `@sym0` to `@sym9` for other Symbols.

  Output, for each input, for both forms of the property of an attach tag (Annex E), `value` and `function`:
  the steps, the mount and each operation, with the calls (`host`: the number of the element, `key`: the
  attachment key, `text`: the call), the exception, whether the elements are in the document, and for each
  element its attributes and, for each view of the props that it spreads, the String keys and the Symbol keys;
  and the exceptions that the error boundary handled.
-/
import SvelteRender.Pkg14ElementDirectives08Comp
import SvelteRender.Pkg14ElementDirectives07Command
import SvelteRender.Pkg14ElementDirectives03Tiny

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore Lean SvelteRender.Tiny
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (valueOf showErr fnLabel callU)
open SvelteRender.Pkg14ElementDirectives07 (Laws depsT showV Phase)

/-! ## The oracle -/

/-- The value of an expression: a function with a property `fresh` gets a number that no value has. The heap is
    the next number. -/
def freshen {m : Type → Type} [Monad m] (h : JsHost m TV Nat) (v : TV) : m TV :=
  match v with
  | .obj kvs =>
    if (kvs.lookup "fresh").isSome then do
      let n ← h.getHeap
      h.setHeap (n + 1)
      pure (.obj (("id", .num n) :: kvs))
    else pure v
  | _ => pure v

/-- The runtime oracle of `component-attachments` (sec-annex-d-render-javascript): the tiny language with
    functions, as in `apply-attachment`, where a function expression gives a new function. -/
def compOracle : JsOracle TV Nat where
  undefined := .undef
  null := .null
  ofBool := .bool
  ofString := .str
  ofNat n := .num n
  ofHost := .host
  toHost? v := match v with | .host n => some n | _ => none
  intrinsic := .intr
  typeOf := typeOf
  toBoolean := toBoolean
  isStrictlyEqual a b := decide (a = b)
  sameValue a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  isCallable _ v := (fnLabel v).isSome
  isArray _ v := match v with | .arr _ => true | _ => false
  evaluate h js := do freshen h (← Tiny.evaluate h js)
  execute _ _ := throwThe TV (.str "unsupported: statements")
  instantiate _ _ := throwThe TV (.str "unsupported: declarations")
  bindPattern h p v := Tiny.bindPattern h p v
  bindParameters h ps vs := Tiny.bindParameters h ps vs
  call _ f _ _ := callU f
  get _ v k := liftE (getProp v k)
  set _ _ _ _ := throwThe TV (.str "unsupported: assignment")
  toStr _ v := pure (toStr v)
  listFromArrayLike _ v := listT v
  ownEntries _ v := entriesT v

/-- The laws that the theorems use hold for this oracle. -/
theorem compLaws : Laws compOracle where
  undefined_falsy := rfl
  strict_truthy _ _ h := by rw [of_decide_eq_true h]
  strict_symm _ _ h := decide_eq_true (of_decide_eq_true h).symm
  strict_trans _ _ _ h h' := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h'))

theorem compRefl : ∀ v, compOracle.toBoolean v = true → compOracle.isStrictlyEqual v v = true :=
  fun _ _ => decide_eq_true rfl

/-- The property key that a name of a spread object stands for. -/
def keyOfName (s : String) : PKey :=
  match s.toList with
  | ['@', 'a', 't', 't', c] => .att ((c.toNat - '0'.toNat) % 10)
  | ['@', 's', 'y', 'm', c] => .sym ((c.toNat - '0'.toNat) % 10)
  | _ => .str s

/-- The own properties of a value that is spread. -/
def ownT : TV → List (PKey × TV)
  | .obj kvs => kvs.map (fun q => (keyOfName q.1, q.2))
  | _ => []

/-- The parameters of the model in `component-attachments`; `lazy` is the form of the property of an attach
    tag. -/
def world (lazy : Bool) : World TV Nat where
  O := compOracle
  D := depsT
  own := ownT
  lazy _ := lazy
  so := Pkg14ElementDirectives03.tinyX.O
  ek := Pkg14ElementDirectives03.tinyX.E
  el := .host

/-- The number of the first attachment key that an instance creates: the program has created ten. -/
def firstKey : Nat := 10

/-- The spread objects have none of the keys that the instances create. -/
theorem world_old (lazy : Bool) : OldKeys (world lazy) firstKey := by
  intro v p hp k hk
  cases v with
  | obj kvs =>
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have hk : keyOfName q.1 = .att k := hk
    unfold keyOfName at hk
    split at hk
    · cases hk; exact Nat.mod_lt _ (by decide)
    · cases hk
    · cases hk
  | _ => cases hp

/-! ## The input -/

/-- An expression of the input. -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- An element of an array. -/
def nth (j : Json) (i : Nat) : Except String Json := do
  match (← j.getArr?)[i]? with
  | some x => pure x
  | none => throw s!"item {j.compress}"

/-- An attribute or a spread attribute. -/
def partOf (j : Json) : Except String (Part Js) := do
  match ← (← nth j 0).getStr? with
  | "attr" => pure (.attr (← (← nth j 1).getStr?) (js (← (← nth j 2).getStr?)))
  | "obj" => pure (.obj (js (← (← nth j 1).getStr?)))
  | "view" =>
    let ns : List String ← fromJson? (← nth j 2)
    match ← (← nth j 1).getStr? with
    | "props" => pure (.view .props)
    | "rest" => pure (.view (.rest ns))
    | "$$props" => pure (.view .dollarProps)
    | "$$restProps" => pure (.view (.dollarRestProps ns))
    | w => throw s!"view {w}"
  | k => throw s!"item {k}"

/-- An item of a component tag. -/
def itemOf (j : Json) : Except String (CItem Js) := do
  match ← (← nth j 0).getStr? with
  | "attach" => pure (.attach (js (← (← nth j 1).getStr?)))
  | _ => .part <$> partOf j

/-- A template of the input. -/
def tmplOf (j : Json) : Except String (Tmpl Js) := do
  let comps ← (← (← j.getObjVal? "comps").getArr?).toList.mapM (fun c => do
    let parent ← match ← c.getObjVal? "parent" with
      | .null => pure none
      | n => some <$> n.getNat?
    pure (⟨parent, ← (← (← c.getObjVal? "items").getArr?).toList.mapM itemOf⟩ : Comp Js))
  let hosts ← (← (← j.getObjVal? "hosts").getArr?).toList.mapM (fun h => do
    pure (⟨← (← h.getObjVal? "owner").getNat?, ← (← (← h.getObjVal? "items").getArr?).toList.mapM partOf⟩ : Host Js))
  pure ⟨comps, hosts⟩

/-- An operation of the input. -/
def actOf (j : Json) : Except String (Act TV) :=
  match j.getObjVal? "set", j.getObjVal? "swap", j.getObjVal? "do" with
  | .ok s, _, _ => do
    let sets : List (String × String) ← fromJson? s
    pure (.write (← sets.mapM (fun (n, t) => do pure (n, ← valueOf t))))
  | _, .ok t, _ => .swap <$> tmplOf t
  | _, _, .ok (.str "hide") => pure .remove
  | _, _, .ok (.str "unmount") => pure .unmount
  | _, _, _ => throw "operation"

/-! ## The output -/

/-- An event as it is shown: the call of an attachment or of a returned function. -/
def showEntry (e : Entry TV) : List Json :=
  let arg (v : TV) : String := match v with
    | .host n => s!"<{n}>"
    | v => showV v
  let call (f t : TV) (as : List TV) : Json :=
    let this := match t with
      | .undef => ""
      | t => arg t ++ "."
    Json.mkObj [("host", e.id.1), ("key", e.id.2),
      ("text", s!"{this}{showV f}({", ".intercalate (as.map arg)}){if e.live then "" else " [out]"}")]
  match e.ev with
  | .eval _ | .ret _ _ => []
  | .call f t as => [call f t as]
  | .clean g t as => [call g t as]

/-- The keys of an object: the String keys (`Object.keys`), and the Symbol keys. -/
def showKeys (o : Obj TV) : Json :=
  Json.mkObj [("strings", toJson (objectKeys o)),
    ("symbols", toJson (o.filterMap (fun p => match p.1 with
      | .att n => some s!"att {n}"
      | .sym n => some s!"sym {n}"
      | .str _ => none)))]

/-- An element of the page: its content attributes, and the keys of the views that it spreads. -/
def showHost (W : World TV Nat) (p : Page TV Nat) (q : (HostSt TV × Host Site) × Nat) : Json :=
  let names := q.1.1.dom.2.map (·.1)
  let P := propsAt (propsOf W p.vals p.base p.tmpl.comps) (some q.1.2.owner)
  Json.mkObj [("host", p.hb + q.2),
    ("attributes", Json.arr ((names.filterMap (fun n => (q.1.1.dom.1.attrs n).map (fun v =>
      Json.arr #[n, toStr v]))).toArray)),
    ("views", Json.arr ((q.1.2.parts.filterMap (fun
      | .view w => some (showKeys (viewOf w P))
      | _ => none)).toArray))]

/-- The steps of one input, for one form of the property of an attach tag: one `run` for each prefix of the
    operations. -/
def runForm (lazy boundary : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope TV) (as : List (Act TV)) : Except String Json := do
  let W := world lazy
  let page := fun k => run W boundary m T sc 0 firstKey (as.take k)
  let steps ← (List.range (as.length + 1)).mapM (fun k => do
    let (p, outs) := page k
    let before := match k with
      | 0 => 0
      | k + 1 => (page k).1.log.length
    let throws ← match outs.getLast? with
      | some (some (.js v)) => pure (Json.str (showErr v))
      | some (some (.model m)) => throw m
      | _ => pure Json.null
    let shown := p.phase == .shown
    pure (Json.mkObj [("calls", Json.arr ((p.log.drop before).flatMap showEntry).toArray), ("throws", throws),
      ("inDocument", Json.bool shown),
      ("hosts", Json.arr (if shown then ((p.hosts.zip p.tmpl.hosts).zipIdx.map (showHost W p)).toArray else #[]))]))
  pure (Json.mkObj [("steps", Json.arr steps.toArray),
    ("handled", toJson ((page as.length).1.handled.map showErr))])

/-- The output of `component-attachments` for one input. -/
def runComp (j : Json) : Except String Json := do
  let T ← tmplOf (← j.getObjVal? "tmpl")
  let m := if (← (← j.getObjVal? "legacy").getBool?) then Mode.legacy else Mode.runes
  let b ← (← j.getObjVal? "boundary").getBool?
  let vars : List (String × String) ← fromJson? (← j.getObjVal? "vars")
  let sc : Scope TV ← vars.mapM (fun (n, t) => do pure (n, Bind.val (← valueOf t)))
  let as ← (← (← j.getObjVal? "ops").getArr?).toList.mapM actOf
  pure (Json.mkObj [("value", ← runForm false b m T sc as), ("function", ← runForm true b m T sc as)])

/-- The subcommand `component-attachments` (sec-annex-d-core-executable). -/
def compCommand : SvelteCore.Command where
  name := "component-attachments"
  summary := "attachments under attachment keys of spread objects and on components: calls, cleanups, " ++
    "exceptions, attributes and keys (input: an array of {tmpl, legacy, boundary, vars, ops})"
  run j := do
    let outs ← (← j.getArr?).toList.mapM (fun x => match runComp x with
      | .ok o => pure o
      | .error e => pure (Json.mkObj [("error", Json.str e)]))
    return Json.arr outs.toArray

end SvelteRender.Pkg14ElementDirectives08
