/-
  Annex D.7 (SvelteSSR), work package 00-front-11: a whole component as one machine
  (conformance.runtime.client, conformance.profile.ssr, conformance.profile.hydration).

  The models of the other packages each run a part of a component: its template, its effects, its
  events. Here one machine runs them together, with one trace of side effects in which every user
  effect records the document that it sees:

  * a component (`Tm.comp`) has an instance script (`$state`, `$derived`, `console.log`,
    `$effect.pre`, `$effect`, `onMount`, `onDestroy`), props, which may be bound (`bind:x`), and a
    template of texts, elements with attributes and a click handler, `{#if}` blocks, `{#each}`
    blocks, keyed or not, and components;
  * `inst` is `mount`: it runs the scripts and creates the content; `trav` is the traversal of a
    batch, `user` its user effects, `flushN` is `flushSync()`; an effect runs again when a source
    that it read has a new version, so the machine recomputes only what changed;
  * `click` dispatches an event to the handlers of an element and of its ancestors, and `Op` are
    the operations from outside: events, writes, flushes, `unmount`;
  * `srv` is the server rendering of the same component, with hydration markers, and `render` its
    HTML text; `hyd` is hydration: it walks over nodes that the HTML parser made, checks and adopts
    them, and creates the effects.

  The declarative side is `view` (the DOM of a component for the values of the sources) and `effs`
  (its effects, in order), which know nothing about versions, dependencies or earlier states.

  Theorems: `Pkg00Front11{Scope,Rep}.lean` (which sources a part of a component reads, and `mount`),
  `Pkg00Front11Dom.lean` (the DOM), `Pkg00Front11{Order,Flush,Client}.lean` (the side effects and whole
  runs), `Pkg00Front11Hydrate.lean` (hydration), `Pkg00Front11Server.lean` (the HTML text),
  `Pkg00Front11Api.lean` (`render` for the whole core language of SvelteRender).

  Simplifications: see spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Theorems
import SvelteSSR.Pkg00Front23Base

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Values, sources and expressions -/

/-- The JavaScript values of the model: undefined, Booleans, numbers, Strings, arrays of numbers and promises (package
    00-front-26). A promise is the same as another one if it has the same number. -/
inductive Val where
  | undef
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | list (xs : List Nat)
  | prom (n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- ToBoolean. -/
def Val.truthy : Val → Bool
  | .undef => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | .list _ | .prom _ => true

/-- The String that an expression tag shows (markup.expression-tag.stringify): empty for undefined. -/
def Val.text : Val → String
  | .undef => ""
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => s
  | .list xs => ",".intercalate (xs.map toString)
  | .prom _ => "[object Promise]"

/-- The items of an each block (sec-each-block). -/
def Val.items : Val → List Nat
  | .list xs => xs
  | _ => []

/-- `+` on numbers. -/
def Val.add : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | _, _ => .undef

/-- The item `i` of an array. -/
def Val.nth (v : Val) (i : Nat) : Val := match v.items[i]? with
  | some n => .num n
  | none => .undef

/-- A list of numbers as one number (`decodeL` is the inverse). -/
def codeL : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x * (2 * codeL xs + 1)

/-- The list of a number, with `c` more than the first item. The first argument bounds the steps. -/
def decodeL : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, c, n =>
    if n = 0 then [] else if n % 2 = 0 then decodeL f (c + 1) (n / 2) else c :: decodeL f 0 (n / 2)

/-- The key of the content of a block that is created again for each new value of an expression: another number
    for another value (`Val.ofCode` is the inverse). -/
def Val.code : Val → Nat
  | .undef => 0
  | .bool b => 5 * b.toNat + 1
  | .num n => 5 * n + 2
  | .str s => 5 * codeL (s.toList.map Char.toNat) + 3
  | .list xs => 5 * codeL xs + 4
  | .prom n => 5 * (n + 1)

/-- The value of a key. -/
def Val.ofCode (n : Nat) : Val := match n % 5 with
  | 0 => if n = 0 then .undef else .prom (n / 5 - 1)
  | 1 => .bool (n / 5 == 1)
  | 2 => .num (n / 5)
  | 3 => .str (String.ofList ((decodeL (n / 5) 0 (n / 5)).map Char.ofNat))
  | _ => .list (decodeL (n / 5) 0 (n / 5))

/-- What a block with one content at a time computes from its expression, as a collection of at most one key:
    * `key`: the value of the expression of `{#key}`;
    * `elem`: the element name of `<svelte:element this={...}>`, or nothing if the value is falsy;
    or a function of one value that the template needs (package 00-front-23):
    * `html`: the String that `{@html}` shows, in a fragment of a namespace (html-tag.tostring);
    * `bool`: the value of a boolean attribute (attr.runtime.boolean), and `present` the same on an element with a spread
      attribute, where a String makes the attribute present (attr.spread.boolean-string);
    * `cls`: ToClassValue (sec-toclassvalue) as a String, `part` an element of an array in it (sec-toclassvalue, Clsx) with a
      space before it, `strip` a String without its first character, `filled` a String; the last two give no value for the
      empty String (sec-toclassattribute);
    * `word`: one `class:` directive (sec-classtokenset step 3);
    * `kept`: the declarations of a `style` attribute that no directive names, and `decl` the declaration of a `style:`
      directive (sec-styledeclarations);
    * `sty`: the value of a `style` attribute without directives (attr.style.string);
    * `isProm`: whether the value is a promise (sec-isthenable), and `throw`: the value of a thrown exception as one that is not
      `undefined` (package 00-front-26). -/
inductive Un where
  | key | elem
  | html (ns : Ns)
  | bool | present
  | cls | part | strip | filled
  | word (n : String)
  | kept (names : List String)
  | decl (n : String) (imp : Bool)
  | sty
  | isProm | throw
deriving DecidableEq, Repr, Inhabited

/-- Clsx of a value that is no object: the String or the number, and the empty String for the others; of an array of
    numbers, those that are not 0 (sec-toclassvalue). -/
def Val.clsx : Val → String
  | .str s => s
  | .num n => toString n
  | .list xs => " ".intercalate ((xs.filter (· != 0)).map toString)
  | _ => ""

/-- A boolean attribute (attr.runtime.boolean). -/
def Val.flag (v : Val) : Val := if v.truthy then .str "" else .undef

/-- The collection, or the value of the function. -/
def Un.app : Un → Val → Val
  | .key, v => .list [v.code]
  | .elem, v => .list (if v.truthy then [(Val.str v.text).code] else [])
  | .html _, v => .str v.text
  | .bool, v => v.flag
  | .present, .str s => .str s
  | .present, v => v.flag
  | .cls, .list xs => .str (Val.list xs).clsx
  | .cls, v => .str v.text
  | .part, v => .str (spaced (if v.truthy then v.clsx else ""))
  | .strip, v => match unspaced v.text with
    | some s => .str s
    | none => .undef
  | .filled, v => if v.text = "" then .undef else .str v.text
  | .word n, v => .str (wordOf n v.text)
  | .kept names, v => .str (keptOf names v.text)
  | .decl n imp, v => .str (declOfDir n imp v.text)
  | .sty, .undef => .undef
  | .sty, v => .str v.text
  | .isProm, .prom _ => .bool true
  | .isProm, _ => .bool false
  | .throw, v => .list [v.code]

/-- The function gives no collection. -/
def Un.scalar : Un → Bool
  | .key | .elem | .throw => false
  | _ => true

/-- The place of a node in the tree of the templates: positions in fragments, the branch of a block, the
    key of an item. The place of a component names its instance. -/
abbrev Path := List Nat

/-- A source (sec-reactivity-sources): the `$state` variable number `i` of the instance at a place. -/
abbrev Src := Path × Nat

/-- The sources with their values and versions (sec-reactivity-sources). -/
structure Store where
  val : Src → Val
  ver : Src → Nat

/-- The sources before anything runs. -/
def Store.empty : Store := ⟨fun _ => .undef, fun _ => 0⟩

/-- A new value and a new version of a source. -/
def Store.put (S : Store) (s : Src) (v : Val) : Store :=
  ⟨fun x => if x = s then v else S.val x, fun x => if x = s then S.ver s + 1 else S.ver x⟩

/-- Set (sec-set, sec-internalset): the same value is no change. -/
def Store.set (S : Store) (s : Src) (v : Val) : Store := if S.val s = v then S else S.put s v

/-- An expression of a component. `var i` is the variable number `i` of its scope: the props, then the
    declarations of the script in order, then the items of the each blocks around. -/
inductive Exp where
  | lit (v : Val)
  | var (i : Nat)
  | add (a b : Exp)
  | cat (a b : Exp)
  | eq (a b : Exp)
  | cond (c a b : Exp)
  | un (f : Un) (e : Exp)
deriving Repr, Inhabited

/-- What a variable of a scope denotes, or an expression whose variables are replaced by it:
    * `get s`: a source;
    * `memo s e`: a derived, or the item of an each block: a signal of its own with the place `s`, whose readers run
      again only if its value is another one (sec-derived, each.item.reactive);
    * `prop e`: a prop that is not bound: it reads the expression of the parent and cannot be assigned;
    * `nth e i`: the item `i` of a collection;
    * `un f e`: the key of the content of a `{#key}` block or a `<svelte:element>`. -/
inductive CE where
  | lit (v : Val)
  | get (s : Src)
  | memo (s : Src) (e : CE)
  | prop (e : CE)
  | nth (e : CE) (i : Nat)
  | un (f : Un) (e : CE)
  | add (a b : CE)
  | cat (a b : CE)
  | eq (a b : CE)
  | cond (c a b : CE)
deriving DecidableEq, Repr, Inhabited

/-- A scope (sec-scopes-runtime). -/
abbrev Env := List CE

/-- An expression in a scope. -/
def Exp.close (env : Env) : Exp → CE
  | .lit v => .lit v
  | .var i => env[i]?.getD (.lit .undef)
  | .add a b => .add (a.close env) (b.close env)
  | .cat a b => .cat (a.close env) (b.close env)
  | .eq a b => .eq (a.close env) (b.close env)
  | .cond c a b => .cond (c.close env) (a.close env) (b.close env)
  | .un f e => .un f (e.close env)

/-- The value of an expression for the current values of the sources. -/
def CE.eval (S : Store) : CE → Val
  | .lit v => v
  | .get s => S.val s
  | .memo _ e => e.eval S
  | .prop e => e.eval S
  | .nth e i => (e.eval S).nth i
  | .un f e => f.app (e.eval S)
  | .add a b => (a.eval S).add (b.eval S)
  | .cat a b => .str ((a.eval S).text ++ (b.eval S).text)
  | .eq a b => .bool (a.eval S = b.eval S)
  | .cond c a b => if (c.eval S).truthy then a.eval S else b.eval S

/-- The sources that an evaluation reads, also inside deriveds, with their versions. -/
def CE.cells (S : Store) : CE → List (Src × Nat)
  | .lit _ => []
  | .get s => [(s, S.ver s)]
  | .memo _ e => e.cells S
  | .prop e => e.cells S
  | .nth e _ => e.cells S
  | .un _ e => e.cells S
  | .add a b => a.cells S ++ b.cells S
  | .cat a b => a.cells S ++ b.cells S
  | .eq a b => a.cells S ++ b.cells S
  | .cond c a b => c.cells S ++ if (c.eval S).truthy then a.cells S else b.cells S

/-- A dependency (sec-get): a source with the version that was read, or a derived with the value that was
    read and the versions of the sources behind it. -/
inductive Dep where
  | cell (s : Src) (ver : Nat)
  | memo (e : CE) (seen : Val) (behind : List (Src × Nat))
deriving Repr

/-- The dependencies that the evaluation of an expression records. -/
def CE.reads (S : Store) : CE → List Dep
  | .lit _ => []
  | .get s => [.cell s (S.ver s)]
  | .memo _ e => [.memo e (e.eval S) (e.cells S)]
  | .prop e => e.reads S
  | .nth e _ => e.reads S
  | .un _ e => e.reads S
  | .add a b => a.reads S ++ b.reads S
  | .cat a b => a.reads S ++ b.reads S
  | .eq a b => a.reads S ++ b.reads S
  | .cond c a b => c.reads S ++ if (c.eval S).truthy then a.reads S else b.reads S

/-- IsDirty for one dependency (sec-isdirty): the source has another version, the derived another value. -/
def Dep.stale (S : Store) : Dep → Bool
  | .cell s n => S.ver s != n
  | .memo e v _ => decide (e.eval S ≠ v)

/-- IsDirty (sec-isdirty). -/
def stale (S : Store) (ds : List Dep) : Bool := ds.any (·.stale S)

/-- A source behind the dependency was written: the effect is scheduled (sec-markreactions). -/
def Dep.touched (S : Store) : Dep → Bool
  | .cell s n => S.ver s != n
  | .memo _ _ cs => cs.any fun c => S.ver c.1 != c.2

/-- Whether an effect is scheduled. -/
def touched (S : Store) (ds : List Dep) : Bool := ds.any (·.touched S)

/-- After the check of an effect that did not run, the sources behind a derived are those of its last
    evaluation, for the sources `S` at the start of the user effects; a later write schedules the effect. -/
def Dep.refresh (S : Store) : Dep → Dep
  | .cell s n => .cell s n
  | .memo e v _ => .memo e v (e.cells S)

/-- The dependency was written between the start of the user effects (`S1`) and now. -/
def Dep.moved (S1 S : Store) : Dep → Bool
  | .cell s _ => S1.ver s != S.ver s
  | .memo _ _ cs => cs.any fun c => S1.ver c.1 != S.ver c.1

/-! ## Programs -/

/-- A statement of a function: `console.log(l, e)`, or the assignment `x = e` to the variable number `x`
    (in an effect `x = untrack(() => e)`). -/
inductive Act where
  | log (l : Nat) (e : Exp)
  | set (x : Nat) (e : Exp)
deriving Repr, Inhabited

/-- What creates an effect: `$effect.pre`, `$effect`, `onMount` or `onDestroy`. -/
inductive Kind where
  | pre | user | mount | destroy
deriving DecidableEq, Repr, Inhabited

/-- A statement of an instance script: `let x = $state(e)`, `let x = $derived(e)`, `console.log(l, e)`, or
    a call that creates an effect. Its function logs `l` (a user effect and `onMount` with the text of the
    document, `onDestroy` when the component is destroyed), then does `fn`; with `td` it returns a function
    that logs `l`. -/
inductive Stmt where
  | state (e : Exp)
  | derived (e : Exp)
  | log (l : Nat) (e : Exp)
  | eff (k : Kind) (l : Nat) (fn : List Act) (td : Bool)
deriving Repr, Inhabited

/-- The name of an element in a template: written in the source, or the one that the key of the item around it
    stands for (the element of `<svelte:element>`, sec-svelte-element) with its static namespace
    (sec-svelteelementnamespace). -/
inductive TagName where
  | lit (s : EName)
  | item (ns : Ns)
deriving Repr, Inhabited

instance : Coe String TagName := ⟨fun s => .lit s⟩

/-- A node of a template: a text run as one expression (`{@html e}` is the text `un (html ns) e`), an element with its
    attributes and its event handlers (`<svelte:head>` and `<svelte:window>` are elements with the names `headTag` and `<window>`), `{#if c}a{:else}b{/if}`, `{#each e as x (x)}` or `{#each e as x}`, a component with its
    props (with `true`: `bind:`), its script and its template. -/
inductive Tm where
  | text (e : Exp)
  | el (tag : TagName) (attrs : List (String × Exp)) (click : List (Hnd (List Act))) (kids : List Tm)
  | ifb (c : Exp) (a b : List Tm)
  | each (keyed : Bool) (e : Exp) (body : List Tm)
  | comp (props : List (Exp × Bool)) (script : List Stmt) (body : List Tm)
deriving Repr, Inhabited

/-- The element that `<svelte:element>` with the static namespace `ns` creates for a tag (sec-elementcreationnamespace). -/
def dynName (ns : Ns) (tag : String) : EName := ⟨if tag = "svg" then .svg else ns, tag⟩

/-- The element name in a scope. -/
def TagName.name (env : Env) : TagName → EName
  | .lit s => s
  | .item ns => match env.getLast? with
    | some (.lit (.num k)) => dynName ns (Val.ofCode k).text
    | _ => ⟨ns, ""⟩

/-- A statement of a function in its scope. A write to something that is not a source does nothing. -/
inductive CAct where
  | log (l : Nat) (e : CE)
  | set (s : Src) (e : CE)
  | skip
deriving Repr

/-- `Act` in a scope. -/
def Act.close (env : Env) : Act → CAct
  | .log l e => .log l (e.close env)
  | .set x e => match env[x]? with
    | some (.get s) => .set s (e.close env)
    | _ => .skip

/-- The handlers of an element in a scope. -/
def closeOn (env : Env) (hs : List (Hnd (List Act))) : List (Hnd (List CAct)) :=
  hs.map fun h => ⟨h.type, h.cap, h.fn.map (Act.close env)⟩

/-- The scope of the props of a component element (sec-component-instantiation-client): a bound prop is the
    variable of the parent. -/
def propEnv (env : Env) (ps : List (Exp × Bool)) : Env :=
  ps.map fun p => if p.2 then p.1.close env else .prop (p.1.close env)

/-- The scope after a statement of the script of the instance at `L`. -/
def Stmt.bind (L : Path) (env : Env) : Stmt → Env
  | .state _ => env ++ [.get (L, env.length)]
  | .derived e => env ++ [.memo (L, env.length) (e.close env)]
  | _ => env

/-- The scope of the template of an instance. -/
def scriptEnv (L : Path) (env : Env) (script : List Stmt) : Env := script.foldl (Stmt.bind L) env

/-- The keys of the items of an each block: the items themselves, or their positions (sec-each-block).
    Equal keys are an error of the program (each.key.duplicate); the model keeps one. -/
def keysOf (keyed : Bool) (v : Val) : List Nat :=
  if keyed then v.items.eraseDups else List.range v.items.length

/-- What the item variable of the item with key `k` of the each block at `L` denotes. -/
def itemOf (L : Path) (keyed : Bool) (e : CE) (k : Nat) : CE :=
  if keyed then .lit (.num k) else .memo (L ++ [k], 0) (.nth e k)

/-! ## Events and the effect tree -/

/-- An effect of a program: the place of its instance and the number of its statement. -/
abbrev Tag := Path × Nat

/-- A side effect: `console.log` of a function of the effect or script `t` (none for an event handler),
    the start of the function of a `pre` effect, the start of a user effect or `onMount` callback with the
    document that it sees (without comments), a teardown or `onDestroy` function. -/
inductive Ev where
  | log (t : Option Tag) (l : Nat) (v : Val)
  | pre (t : Tag) (l : Nat)
  | run (t : Tag) (l : Nat) (dom : List (DNode Unit))
  | stop (t : Tag) (l : Nat)

/-- An effect of an instance as the program defines it. -/
structure Spec where
  t : Tag
  k : Kind
  l : Nat
  fn : List CAct
  td : Bool
deriving Repr

/-- An effect of the machine (sec-reactivity-effect-records): whether it has run, whether an earlier user
    effect wrote a dependency of its previous run in the batch in which it ran (the write schedules it for the next
    batch although it has seen it, effect.order.rounds.observed-write), and its dependencies. -/
structure ENode where
  spec : Spec
  ran : Bool
  mark : Bool
  deps : List Dep
deriving Repr

/-- The template effect of an attribute: its name, its expression, what it read, its value. -/
structure ANode where
  name : String
  e : CE
  deps : List Dep
  v : Val
deriving Repr

/-- A node of the mounted component with the DOM nodes and the effects that it owns. `o` and `c` are the
    comments of the document at the ends of the content: none if the client created it, and the hydration
    markers if hydration adopted it. An item is `new` if the effect of its block created it since the last
    traversal: its user effects take their turns when it is created, before those of the items that the
    traversal visits (reactivity.effect.order-update). -/
inductive Node where
  | text (e : CE) (deps : List Dep) (v : String)
  | el (tag : EName) (attrs : List ANode) (click : List (Hnd (List CAct))) (kids : List Node)
  | ifb (o c : List Str) (L : Path) (env : Env) (e : CE) (a b : List Tm) (deps : List Dep) (on : Bool)
      (kids : List Node)
  | each (o c : List Str) (L : Path) (env : Env) (keyed : Bool) (e : CE) (body : List Tm) (deps : List Dep)
      (items : List Node)
  | item (new : Bool) (c : List Str) (k : Nat) (kids : List Node)
  | inst (o c : List Str) (pres : List ENode) (tpl : List Node) (lates : List ENode)

/-! ## Functions and scripts -/

/-- The result of a function: the sources, the events, what it read. -/
abbrev Ran := Store × List Ev × List Dep

/-- The statements of a function, one after the other. Only with `w` does it write. -/
def runActs (t : Option Tag) (w : Bool) : List CAct → Store → Ran
  | [], S => (S, [], [])
  | .log l e :: as, S =>
    let r := runActs t w as S
    (r.1, .log t l (e.eval S) :: r.2.1, e.reads S ++ r.2.2)
  | .set s e :: as, S => runActs t w as (if w then S.set s (e.eval S) else S)
  | .skip :: as, S => runActs t w as S

/-- The function of a `pre` effect runs (sec-createpreeffect); it writes nothing in the model. -/
def runPre (x : Spec) (S : Store) : List Ev × ENode :=
  let r := runActs (some x.t) false x.fn S
  (.pre x.t x.l :: r.2.1, ⟨x, true, false, r.2.2⟩)

/-- The effect that a statement creates in a scope. -/
def specOf (L : Path) (j : Nat) (env : Env) (k : Kind) (l : Nat) (fn : List Act) (td : Bool) : Spec :=
  ⟨(L, j), k, l, fn.map (Act.close env), td⟩

/-- The result of an instance script. -/
structure SOut where
  S : Store
  evs : List Ev
  pres : List ENode
  lates : List ENode

/-- The instance script of the instance at `L` from statement `j` (sec-instantiatecomponent step 4.a): a
    `$state` declaration sets its source, a `pre` effect runs at once, the other effects are deferred to the
    end of the initialization (sec-createusereffect step 3) and do not run. -/
def runScript (L : Path) : Nat → Env → List Stmt → Store → SOut
  | _, _, [], S => ⟨S, [], [], []⟩
  | j, env, s :: ss, S =>
    let env' := s.bind L env
    match s with
    | .state e => runScript L (j + 1) env' ss (S.put (L, env.length) ((e.close env).eval S))
    | .derived _ => runScript L (j + 1) env' ss S
    | .log l e =>
      let r := runScript L (j + 1) env' ss S
      { r with evs := .log (some (L, j)) l ((e.close env).eval S) :: r.evs }
    | .eff .pre l fn td =>
      let x := runPre (specOf L j env .pre l fn td) S
      let r := runScript L (j + 1) env' ss S
      { r with evs := x.1 ++ r.evs, pres := x.2 :: r.pres }
    | .eff k l fn td =>
      let r := runScript L (j + 1) env' ss S
      { r with lates := ⟨specOf L j env k l fn td, false, false, []⟩ :: r.lates }

/-! ## Mount -/

/-- The result of creating content. -/
abbrev Made (α : Type) := Store × List Ev × α

/-- Do `f` for each key, in order. -/
def forKeys {α : Type} (f : Nat → Store → Made α) : List Nat → Store → Made (List α)
  | [], S => (S, [], [])
  | k :: ks, S =>
    let x := f k S
    let y := forKeys f ks x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)

/-- The attributes of a new element. -/
def newAttrs (S : Store) (env : Env) (as : List (String × Exp)) : List ANode :=
  as.map fun a => ⟨a.1, a.2.close env, (a.2.close env).reads S, (a.2.close env).eval S⟩

mutual
/-- The creation of a template node at `L` (sec-instantiatefragment): its content is created at once; the
    script of a component runs before its template is created (sec-instantiatecomponent). -/
def inst : Tm → Path → Env → Store → Made Node
  | .text e, _, env, S => (S, [], .text (e.close env) ((e.close env).reads S) ((e.close env).eval S).text)
  | .el tag as click kids, L, env, S =>
    let r := instL kids L 0 env S
    (r.1, r.2.1, .el (tag.name env) (newAttrs S env as) (closeOn env click) r.2.2)
  | .ifb c a b, L, env, S =>
    let e := c.close env
    if (e.eval S).truthy then
      let r := instL a (L ++ [0]) 0 env S
      (r.1, r.2.1, .ifb [] [] L env e a b (e.reads S) true r.2.2)
    else
      let r := instL b (L ++ [1]) 0 env S
      (r.1, r.2.1, .ifb [] [] L env e a b (e.reads S) false r.2.2)
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let r := forKeys (fun k S =>
      let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) S
      (r.1, r.2.1, Node.item true [] k r.2.2)) (keysOf keyed (e.eval S)) S
    (r.1, r.2.1, .each [] [] L env keyed e body (e.reads S) r.2.2)
  | .comp props script body, L, env, S =>
    let penv := propEnv env props
    let x := runScript L 0 penv script S
    let r := instL body L 0 (scriptEnv L penv script) x.S
    (r.1, x.evs ++ r.2.1, .inst [] [] x.pres r.2.2 x.lates)

/-- The nodes of a fragment at `L` from position `i`. -/
def instL : List Tm → Path → Nat → Env → Store → Made (List Node)
  | [], _, _, _, S => (S, [], [])
  | t :: ts, L, i, env, S =>
    let x := inst t (L ++ [i]) env S
    let y := instL ts L (i + 1) env x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)
end

/-- The item with key `k` of an each block. -/
def instItem (keyed : Bool) (e : CE) (body : List Tm) (L : Path) (env : Env) (k : Nat) (S : Store) :
    Made Node :=
  let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) S
  (r.1, r.2.1, .item true [] k r.2.2)

/-- The content of a branch of an if block. -/
def instBranch (a b : List Tm) (L : Path) (env : Env) (on : Bool) (S : Store) : Made (List Node) :=
  if on then instL a (L ++ [0]) 0 env S else instL b (L ++ [1]) 0 env S

/-! ## The document -/

/-- The attributes that an element shows: none for undefined (attr.runtime.nullish). -/
def attrsDom (as : List (String × Val)) : List (Str × Str) :=
  as.filterMap fun a => if a.2 = .undef then none else some (a.1.toList, a.2.text.toList)

/-- The nodes that a text or an `{@html}` tag shows. -/
def leaf : CE → String → List (DNode Unit)
  | .un (.html ns) _, v => htmlNodes ns v.toList
  | _, v => [.text v.toList]

mutual
/-- The DOM nodes of a node of the machine, with the comments that hydration left in the document. The elements of
    `<svelte:head>` and `<svelte:window>` stand in the tree at their places; `liveL` and `piecesL` give the children of the target
    and the contents of `document.head`. -/
def domN : Node → List (DNode Unit)
  | .text e _ v => leaf e v
  | .el tag as _ kids => [.element tag.ns tag.name.toList (attrsDom (as.map fun a => (a.name, a.v))) [] (domL kids)]
  | .ifb o c _ _ _ _ _ _ _ kids => o.map .comment ++ domL kids ++ c.map .comment
  | .each o c _ _ _ _ _ _ items => o.map .comment ++ domL items ++ c.map .comment
  | .item _ c _ kids => domL kids ++ c.map .comment
  | .inst o c _ tpl _ => o.map .comment ++ domL tpl ++ c.map .comment

/-- `domN` of a list, in order. -/
def domL : List Node → List (DNode Unit)
  | [] => []
  | n :: ns => domN n ++ domL ns
end

/-! ## Destruction -/

/-- The teardown of an effect that has run (sec-destroyeffect), and the callback of `onDestroy`. -/
def ENode.stop (x : ENode) : List Ev :=
  if x.ran && (x.spec.td || x.spec.k == .destroy) then [.stop x.spec.t x.spec.l] else []

mutual
/-- DestroyEffect of the effects of a node, in tree order (sec-destroyeffect). -/
def stopN : Node → List Ev
  | .text .. => []
  | .el _ _ _ kids => stopL kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => stopL kids
  | .each _ _ _ _ _ _ _ _ items => stopL items
  | .item _ _ _ kids => stopL kids
  | .inst _ _ pres tpl lates => pres.flatMap ENode.stop ++ stopL tpl ++ lates.flatMap ENode.stop

/-- `stopN` of a list. -/
def stopL : List Node → List Ev
  | [] => []
  | n :: ns => stopN n ++ stopL ns
end

/-! ## The traversal of a batch -/

/-- The template effect of an attribute runs if it is dirty (sec-traverseeffecttree). -/
def travA (S : Store) (a : ANode) : ANode :=
  if stale S a.deps then ⟨a.name, a.e, a.e.reads S, a.e.eval S⟩ else a

/-- A `pre` effect runs if it is dirty: its teardown, then its function (sec-runeffect). -/
def travP (S : Store) (x : ENode) : List Ev × ENode :=
  if stale S x.deps then let r := runPre x.spec S; (x.stop ++ r.1, r.2) else ([], x)

/-- The `pre` effects of an instance, in order. -/
def travPs (S : Store) (xs : List ENode) : List Ev × List ENode :=
  (xs.flatMap fun x => (travP S x).1, xs.map fun x => (travP S x).2)

/-- The key of an item. -/
def Node.key : Node → Nat
  | .item _ _ k _ => k
  | _ => 0

/-- The node is a new item. -/
def Node.isNew : Node → Bool
  | .item b _ _ _ => b
  | _ => false

/-- What a traversal does with a node. -/
abbrev Trav := Store → Made Node

/-- Traverse in the order of the keys: an item that is new is not visited (step 2.a). -/
def visit : List (Option Node × Option Trav) → Store → Made (List Node)
  | [], S => (S, [], [])
  | x :: xs, S =>
    let r : Made (List Node) := match x with
      | (some n, _) => (S, [], [n])
      | (none, some f) => let r := f S; (r.1, r.2.1, [r.2.2])
      | (none, none) => (S, [], [])
    let y := visit xs r.1
    (y.1, r.2.1 ++ y.2.1, r.2.2 ++ y.2.2)

mutual
/-- TraverseEffectTree (sec-traverseeffecttree): the dirty effects other than user effects run in tree
    order. A block effect that is dirty and selects the same branch keeps its content. Otherwise the new
    content is created, then the old one is destroyed (sec-updatebranchslot, sec-reconcileeachitems), and
    then the content that stays is visited. -/
def trav : Node → Trav
  | .text e deps v, S =>
    if stale S deps then (S, [], .text e (e.reads S) (e.eval S).text) else (S, [], .text e deps v)
  | .el tag as click kids, S =>
    let r := travL kids S
    (r.1, r.2.1, .el tag (as.map (travA S)) click r.2.2)
  | .ifb o c L env e a b deps on kids, S =>
    let deps' := if stale S deps then e.reads S else deps
    if stale S deps && (e.eval S).truthy != on then
      let r := instBranch a b L env (!on) S
      (r.1, r.2.1 ++ stopL kids, .ifb o c L env e a b deps' (!on) r.2.2)
    else
      let r := travL kids S
      (r.1, r.2.1, .ifb o c L env e a b deps' on r.2.2)
  | .each o c L env keyed e body deps items, S =>
    if stale S deps then
      let ks := keysOf keyed (e.eval S)
      let old := travI items
      let new := forKeys (fun k S =>
        if (List.lookup k old).isSome then (S, [], none)
        else let r := instItem keyed e body L env k S; (r.1, r.2.1, some r.2.2)) ks S
      let r := visit (new.2.2.zip (ks.map (List.lookup · old))) new.1
      (r.1, new.2.1 ++ stopL (items.filter fun n => !ks.contains n.key) ++ r.2.1,
        .each o c L env keyed e body (e.reads S) r.2.2)
    else
      let r := travL items S
      (r.1, r.2.1, .each o c L env keyed e body deps r.2.2)
  | .item _ c k kids, S => let r := travL kids S; (r.1, r.2.1, .item false c k r.2.2)
  | .inst o c pres tpl lates, S =>
    let p := travPs S pres
    let r := travL tpl S
    (r.1, p.1 ++ r.2.1, .inst o c p.2 r.2.2 lates)

/-- `trav` of a list, in order. -/
def travL : List Node → Store → Made (List Node)
  | [], S => (S, [], [])
  | n :: ns, S =>
    let x := trav n S
    let y := travL ns x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)

/-- `trav` of the items of an each block, by key. -/
def travI : List Node → List (Nat × Trav)
  | [] => []
  | n :: ns => (n.key, trav n) :: travI ns
end

/-! ## User effects -/

/-- Whether the user effect runs when its turn comes (sec-runusereffects): it has not run, or it is
    scheduled in this batch (`S1` are the sources at the start of the user effects) and dirty. -/
def ENode.due (S1 S : Store) (x : ENode) : Bool :=
  !x.ran || ((touched S1 x.deps || x.mark) && stale S x.deps)

/-- RunEffect for a user effect, an `onMount` or an `onDestroy` callback (sec-runeffect): the teardown of
    the last run, the start, the function. `onMount` and `onDestroy` have no dependencies
    (lifecycle.onmount.untracked), and the function of `onDestroy` is only their teardown. -/
def userE (S1 : Store) (d : List (DNode Unit)) (x : ENode) (S : Store) : Store × List Ev × ENode :=
  if x.due S1 S then
    if x.spec.k = .destroy then (S, [], ⟨x.spec, true, false, []⟩)
    else
      let r := runActs (some x.spec.t) true x.spec.fn S
      let ds := if x.spec.k = .user then r.2.2 else []
      (r.1, x.stop ++ .run x.spec.t x.spec.l d :: r.2.1, ⟨x.spec, true, x.deps.any (·.moved S1 S), ds⟩)
  else (S, [], ⟨x.spec, x.ran, false, x.deps.map (·.refresh S1)⟩)

/-- The deferred effects of an instance, in order. -/
def userEs (S1 : Store) (d : List (DNode Unit)) : List ENode → Store → Store × List Ev × List ENode
  | [], S => (S, [], [])
  | x :: xs, S =>
    let r := userE S1 d x S
    let y := userEs S1 d xs r.1
    (y.1, r.2.1 ++ y.2.1, r.2.2 :: y.2.2)

/-- The items after the new ones (`a`) and the others (`b`) had their turns. -/
def mergeI (a b : List Node) : List Node := List.zipWith (fun x y => if x.isNew then x else y) a b

mutual
/-- RunUserEffects (sec-runusereffects), in the order in which the traversal collected the effects
    (reactivity.effect.order-update): the effects of the components in the template of an instance come before its
    own, and those of the new items of an each block before those of the others. `d` is the document. -/
def user (S1 : Store) (d : List (DNode Unit)) : Node → Store → Made Node
  | .text e deps v, S => (S, [], .text e deps v)
  | .el tag as click kids, S => let r := userL S1 d kids S; (r.1, r.2.1, .el tag as click r.2.2)
  | .ifb o c L env e a b deps on kids, S =>
    let r := userL S1 d kids S; (r.1, r.2.1, .ifb o c L env e a b deps on r.2.2)
  | .each o c L env keyed e body deps items, S =>
    let r := userI S1 d true items S
    let y := userI S1 d false items r.1
    (y.1, r.2.1 ++ y.2.1, .each o c L env keyed e body deps (mergeI r.2.2 y.2.2))
  | .item b c k kids, S => let r := userL S1 d kids S; (r.1, r.2.1, .item b c k r.2.2)
  | .inst o c pres tpl lates, S =>
    let r := userL S1 d tpl S
    let y := userEs S1 d lates r.1
    (y.1, r.2.1 ++ y.2.1, .inst o c pres r.2.2 y.2.2)

/-- `user` of a list, in order. -/
def userL (S1 : Store) (d : List (DNode Unit)) : List Node → Store → Made (List Node)
  | [], S => (S, [], [])
  | n :: ns, S =>
    let x := user S1 d n S
    let y := userL S1 d ns x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)

/-- `user` of the new items of an each block (`b`), or of the others, in order. -/
def userI (S1 : Store) (d : List (DNode Unit)) (b : Bool) : List Node → Store → Made (List Node)
  | [], S => (S, [], [])
  | n :: ns, S =>
    let x : Made Node := if n.isNew = b then user S1 d n S else (S, [], n)
    let y := userI S1 d b ns x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)
end

/-! ## Flushes -/

/-- The effect waits for a batch. -/
def ENode.waits (S : Store) (x : ENode) : Bool := !x.ran || x.mark || stale S x.deps

mutual
/-- Whether an effect of the tree waits for a batch (sec-processbatch). -/
def waits (S : Store) : Node → Bool
  | .text _ deps _ => stale S deps
  | .el _ as _ kids => as.any (fun a => stale S a.deps) || waitsL S kids
  | .ifb _ _ _ _ _ _ _ deps _ kids => stale S deps || waitsL S kids
  | .each _ _ _ _ _ _ _ deps items => stale S deps || waitsL S items
  | .item _ _ _ kids => waitsL S kids
  | .inst _ _ pres tpl lates => pres.any (·.waits S) || waitsL S tpl || lates.any (·.waits S)

/-- `waits` of some node. -/
def waitsL (S : Store) : List Node → Bool
  | [] => false
  | n :: ns => waits S n || waitsL S ns
end

/-- The dependency is the variable of the item `k` of an each block without keys over `e`, which had another value: when
    the block runs, it gives the variable its new value (sec-reconcileeachitems). -/
def Dep.renewed (S : Store) (e : CE) (k : Nat) : Dep → Bool
  | .memo (.nth e' i) v _ => e' = e && i = k && (e.eval S).nth k ≠ v
  | _ => false

mutual
/-- Whether an effect of the tree depends on the variable of the item `k` and will be scheduled by its new value
    (sec-markreactions). -/
def uses (S : Store) (e : CE) (k : Nat) : Node → Bool
  | .text _ deps _ => deps.any (·.renewed S e k)
  | .el _ as _ kids => as.any (fun a => a.deps.any (·.renewed S e k)) || usesL S e k kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => usesL S e k kids
  | .each _ _ _ _ _ _ _ _ items => usesL S e k items
  | .item _ _ _ kids => usesL S e k kids
  | .inst _ _ _ tpl lates => usesL S e k tpl || lates.any fun x => x.deps.any (·.renewed S e k)

/-- `uses` for some node. -/
def usesL (S : Store) (e : CE) (k : Nat) : List Node → Bool
  | [] => false
  | n :: ns => uses S e k n || usesL S e k ns
end

mutual
/-- Whether an each block that the traversal visits gives a new value to the variable of an item that stays, on which an
    effect in the item depends. That effect is scheduled during the traversal, also if a block destroys it later in the
    same traversal, so the batch traverses the tree again (sec-processbatch step 5.d). -/
def again (S : Store) : Node → Bool
  | .text .. => false
  | .el _ _ _ kids => againL S kids
  | .ifb _ _ _ _ e _ _ _ on kids => (e.eval S).truthy == on && againL S kids
  | .each _ _ _ _ keyed e _ _ items => againI S keyed e items
  | .item _ _ _ kids => againL S kids
  | .inst _ _ _ tpl _ => againL S tpl

/-- `again` for some node. -/
def againL (S : Store) : List Node → Bool
  | [] => false
  | n :: ns => again S n || againL S ns

/-- `again` for the items of an each block. -/
def againI (S : Store) (keyed : Bool) (e : CE) : List Node → Bool
  | [] => false
  | n :: ns => ((keysOf keyed (e.eval S)).contains n.key && ((!keyed && uses S e n.key n) || again S n)) || againI S keyed e ns
end

mutual
/-- No item is new any more: when the batch traverses the tree again it collects the user effects again, in tree
    order. -/
def calm : Node → Node
  | .text e deps v => .text e deps v
  | .el tag as click kids => .el tag as click (calmL kids)
  | .ifb o c L env e a b deps on kids => .ifb o c L env e a b deps on (calmL kids)
  | .each o c L env keyed e body deps items => .each o c L env keyed e body deps (calmL items)
  | .item _ c k kids => .item false c k (calmL kids)
  | .inst o c pres tpl lates => .inst o c pres (calmL tpl) lates

/-- `calm` of each node. -/
def calmL : List Node → List Node
  | [] => []
  | n :: ns => calm n :: calmL ns
end

/-- ProcessBatch (sec-processbatch): the traversal, then the user effects, which see the document that the
    traversal made. If the traversal scheduled an effect, the batch traverses the tree again before the user effects.
    For the components with `App.ok` this second round only updates texts and attributes, so the machine does these
    updates in the first one, and only the order of the user effects shows the second round. -/
def batch (S : Store) (n : Node) : Made Node :=
  let a := trav n S
  let u := user a.1 (stripList (domN a.2.2)) (if again S n then calm a.2.2 else a.2.2) a.1
  (u.1, a.2.1 ++ u.2.1, u.2.2)

/-- `flushSync()` (sec-flushbatch): batches until no effect waits, at most `k` (effect.update-depth); the
    last component says whether it ended. -/
def flushN : Nat → Store → Node → Made Node × Bool
  | 0, S, n => ((S, [], n), !waits S n)
  | k + 1, S, n =>
    if waits S n then
      let r := batch S n
      let y := flushN k r.1 r.2.2
      ((y.1.1, r.2.1 ++ y.1.2.1, y.1.2.2), y.2)
    else ((S, [], n), true)

/-! ## Events and operations -/

mutual
/-- The elements in document order, each with its handlers, below its ancestors (`up`), from the inside out; also those that an
    `{@html}` tag inserts. -/
def handlers (up : Row (List CAct)) : Node → List (Row (List CAct))
  | .text e _ v => rowsL up (leaf e v)
  | .el tag _ click kids => ((tag, click) :: up) :: handlersL ((tag, click) :: up) kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => handlersL up kids
  | .each _ _ _ _ _ _ _ _ items => handlersL up items
  | .item _ _ _ kids => handlersL up kids
  | .inst _ _ _ tpl _ => handlersL up tpl

/-- `handlers` of a list. -/
def handlersL (up : Row (List CAct)) : List Node → List (Row (List CAct))
  | [] => []
  | n :: ns => handlers up n ++ handlersL up ns
end

/-- The state of a mounted or hydrated component: the sources, its nodes (none after `unmount`), and the
    nodes of the target around them. -/
structure St where
  S : Store
  tree : Option Node
  before : List (DNode Unit) := []
  after : List (DNode Unit) := []

/-- The children of the target. -/
def St.dom (st : St) : List (DNode Unit) :=
  st.before ++ (match st.tree with | some n => domN n | none => []) ++ st.after

/-- An operation from outside: a click on the element number `i` of the target, in document order, or any event
    (`Event`); a
    write of a source by other code; `flushSync()` with a bound on the batches; `unmount`. -/
inductive Op where
  | click (i : Nat)
  | event (e : Event)
  | write (s : Src) (v : Val)
  | flush (k : Nat)
  | unmount
deriving Repr

/-- The event that an operation dispatches. -/
def Op.fires : Op → Option Event
  | .click i => some ⟨.el i, "click", true⟩
  | .event e => some e
  | _ => none

/-- An event: the functions of the handlers that it calls run one after the other (sec-dispatching-delegated-handlers). -/
def fire (e : Event) (n : Node) (S : Store) : Ran := runActs none true (dispatch e (handlers [] n)).flatten S

/-- An operation: the new state and the side effects. The writes of a handler schedule effects and run
    none. -/
def Op.run (o : Op) (st : St) : St × List Ev :=
  match st.tree with
  | none => match o with
    | .write s v => ({ st with S := st.S.set s v }, [])
    | _ => (st, [])
  | some n => match o with
    | .click i => let r := fire ⟨.el i, "click", true⟩ n st.S; ({ st with S := r.1 }, r.2.1)
    | .event e => let r := fire e n st.S; ({ st with S := r.1 }, r.2.1)
    | .write s v => ({ st with S := st.S.set s v }, [])
    | .flush k =>
      let r := flushN k st.S n
      ({ st with S := r.1.1, tree := some r.1.2.2 }, r.1.2.1)
    | .unmount => ({ st with tree := none }, stopN n)

/-- A trace: for each operation the side effects, and the children of the target after it. -/
abbrev Trace := List (List Ev × List (DNode Unit))

/-- The operations one after the other. -/
def runOps : List Op → St → St × Trace
  | [], st => (st, [])
  | o :: os, st =>
    let r := o.run st
    let y := runOps os r.1
    (y.1, (r.2, r.1.dom) :: y.2)

/-- A component as it is given to `mount`, `render` and `hydrate`: the values of its props, its script and
    its template. -/
structure App where
  props : List Val
  script : List Stmt
  body : List Tm
deriving Repr, Inhabited

/-- The component as a node of a template without variables. -/
def App.tm (p : App) : Tm := .comp (p.props.map fun v => (.lit v, false)) p.script p.body

/-- `mount(component, { target, props })` (sec-mount) on an empty target. -/
def mountApp (p : App) : St × List Ev :=
  let r := inst p.tm [] [] .empty
  (⟨r.1, some r.2.2, [], []⟩, r.2.1)

/-- A component on the client: `mount`, then the operations. -/
def runClient (p : App) (ops : List Op) : St × Trace :=
  let m := mountApp p
  let r := runOps ops m.1
  (r.1, (m.2, m.1.dom) :: r.2)

/-! ## The server -/

/-- The server output of a text (nothing for the empty one, text.server.empty), and of an `{@html}` tag: its value, verbatim,
    between markers (html-tag.server). -/
def srvLeaf (M : Markers) : CE → String → List (DNode Unit)
  | .un (.html ns) _, v => rootOut M .html [rawNode ns v.toList]
  | _, v => if v = "" then [] else [.text v.toList]

/-- The content of an element in the server output: that of `<svelte:head>` is between markers. -/
def inTag (M : Markers) (tag : EName) (ns : List (DNode Unit)) : List (DNode Unit) :=
  if tag.name = headTag then rootOut M .head ns else ns

mutual
/-- Server rendering of a template node (sec-renderinstance): the script runs, but no effect
    (effect.server); an empty text has no serialization; blocks and components are between hydration
    markers (sec-hydration-markers). Handlers are omitted (event.server.omitted). -/
def srv (M : Markers) : Tm → Path → Env → Store → Store × List (DNode Unit)
  | .text e, _, env, S => (S, srvLeaf M (e.close env) ((e.close env).eval S).text)
  | .el tag as _ kids, L, env, S =>
    let r := srvL M kids L 0 env S
    (r.1, [.element (tag.name env).ns (tag.name env).name.toList (attrsDom (as.map fun a => (a.1, (a.2.close env).eval S))) []
      (inTag M (tag.name env) r.2)])
  | .ifb c a b, L, env, S =>
    if ((c.close env).eval S).truthy then
      let r := srvL M a (L ++ [0]) 0 env S
      (r.1, blk1 M .ifT r.2)
    else
      let r := srvL M b (L ++ [1]) 0 env S
      (r.1, blk1 M .ifF r.2)
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let r := srvKeys (fun k S => srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) S)
      (keysOf keyed (e.eval S)) S
    (r.1, rootOut M .each (itemsOut M r.2))
  | .comp props script body, L, env, S =>
    let penv := propEnv env props
    let x := runScript L 0 penv script S
    let r := srvL M body L 0 (scriptEnv L penv script) x.S
    (r.1, blk1 M .comp r.2)

/-- `srv` of a fragment. -/
def srvL (M : Markers) : List Tm → Path → Nat → Env → Store → Store × List (DNode Unit)
  | [], _, _, _, S => (S, [])
  | t :: ts, L, i, env, S =>
    let x := srv M t (L ++ [i]) env S
    let y := srvL M ts L (i + 1) env x.1
    (y.1, x.2 ++ y.2)

/-- The server output of each item, in order. -/
def srvKeys (f : Nat → Store → Store × List (DNode Unit)) : List Nat → Store → Store × List (List (DNode Unit))
  | [], S => (S, [])
  | k :: ks, S =>
    let x := f k S
    let y := srvKeys f ks x.1
    (y.1, x.2 :: y.2)
end

/-- The server output: the component between the markers of the root, with the elements of `<svelte:head>` at their places. -/
def outNodes (M : Markers) (p : App) : List (DNode Unit) := rootOut M .root (srv M p.tm [] [] .empty).2

/-- The nodes of the body, with the nodes of the `{@html}` tags. -/
def bodyNodes (M : Markers) (p : App) : List (DNode Unit) := liveL true (outNodes M p)

/-- The contents of the `<svelte:head>` elements in the head (svelte-head.server.order). -/
def headPieces (M : Markers) (p : App) : List (List (DNode Unit)) := piecesL true (outNodes M p)

/-- `render(component, { props }).body` (sec-render): the HTML text. -/
def render (M : Markers) (p : App) : Str := serList (liveL false (outNodes M p))

/-- `render(component, { props }).head` (svelte-head.server): the HTML text. -/
def renderHead (M : Markers) (p : App) : Str := serList (piecesL false (outNodes M p)).flatten

/-! ## Hydration -/

/-- Where hydration is: the nodes at the current place, and the contents of the `<svelte:head>` elements in
    `document.head`, that it has not visited. -/
structure Cur where
  here : List (DNode Unit)
  heads : List (List (DNode Unit))

/-- What hydration made, and the nodes that it has not visited, or nothing if the nodes are not those that
    the server renders for the component (sec-hydration-mismatch, which this model leaves out). -/
abbrev HOut (α : Type) := Made α × Cur

/-- Claim a comment with the data `m`. -/
def claimC (m : Str) : List (DNode Unit) → Option (List (DNode Unit))
  | .comment d :: rest => if d = m then some rest else none
  | _ => none

/-- Claim a comment at the current place. -/
def Cur.claim (m : Str) (c : Cur) : Option Cur := (claimC m c.here).map fun ns => ⟨ns, c.heads⟩

/-- Claim the content between the opening marker of a branch and the markers of its end. -/
def claimBlk {α : Type} (M : Markers) (b : Branch) (f : Cur → Option (HOut α)) (c : Cur) : Option (HOut α) := do
  let c ← c.claim (M.opening b)
  let r ← f c
  let c ← r.2.claim M.sep
  let c ← c.claim M.close
  pure (r.1, c)

/-- Hydrate the item of each key, in order; the comment that ends an item is claimed with it. -/
def hydKeys (M : Markers) (f : Nat → Store → Cur → Option (HOut Node)) : List Nat → Store → Cur → Option (HOut (List Node))
  | [], S, c => some ((S, [], []), c)
  | k :: ks, S, c => do
    let x ← f k S c
    let c ← x.2.claim M.sep
    let y ← hydKeys M f ks x.1.1 c
    pure ((y.1.1, x.1.2.1 ++ y.1.2.1, x.1.2.2 :: y.1.2.2), y.2)

/-- Claim the nodes of a text with the value `v`: an empty one, which the server output does not show, is created. An `{@html}`
    tag adopts the nodes of its value between its markers (html-tag.hydrate.adopt). -/
def hydLeaf (M : Markers) : CE → String → Cur → Option Cur
  | .un (.html ns) _, v, c => do
    let c ← c.claim (M.opening .html)
    let ns ← claimNodes (htmlNodes ns v.toList) c.here
    Cur.claim M.close ⟨ns, c.heads⟩
  | _, v, c =>
    if v = "" then some c
    else match c.here with
      | .text d :: rest => if d = v.toList then some ⟨rest, c.heads⟩ else none
      | _ => none

/-- Hydrate an element. A DOM element claims an element with its name and its attributes, and its content (`f`) claims the
    children. The content of `<svelte:head>` claims the next content in `document.head` (svelte-head.hydrate). The other special
    elements claim nothing (svelte-window.hydrate): they have no content. -/
def hydTag (M : Markers) (tag : EName) (as : List (Str × Str)) (f : Cur → Option (HOut (List Node))) (c : Cur) :
    Option (HOut (List Node)) :=
  if tag.name = headTag then match c.heads with
    | p :: hs => do
      let p ← claimC (M.opening .head) p
      let r ← f ⟨p, hs⟩
      let q ← claimC M.close r.2.here
      if q.isEmpty then pure (r.1, ⟨c.here, r.2.heads⟩) else none
    | [] => none
  else if special tag.name.toList then f c
  else match c.here with
    | .element ns name at' _ cs :: rest =>
      if ns = tag.ns ∧ name = tag.name.toList ∧ at' = as then do
        let r ← f ⟨cs, c.heads⟩
        if r.2.here.isEmpty then pure (r.1, ⟨rest, r.2.heads⟩) else none
      else none
    | _ => none

mutual
/-- Hydration of a template node (sec-hydratenode): as `inst`, but the DOM nodes are taken from the list, in
    order (`hydLeaf`, `hydTag`). -/
def hyd (M : Markers) : Tm → Path → Env → Store → Cur → Option (HOut Node)
  | .text e, _, env, S, c =>
    let v := ((e.close env).eval S).text
    (hydLeaf M (e.close env) v c).map fun c => ((S, [], .text (e.close env) ((e.close env).reads S) v), c)
  | .el tag as click kids, L, env, S, c => do
    let r ← hydTag M (tag.name env) (attrsDom (as.map fun a => (a.1, (a.2.close env).eval S))) (hydL M kids L 0 env S) c
    pure ((r.1.1, r.1.2.1, .el (tag.name env) (newAttrs S env as) (closeOn env click) r.1.2.2), r.2)
  | .ifb c a b, L, env, S, ns => do
    let e := c.close env
    if (e.eval S).truthy then
      let r ← claimBlk M .ifT (hydL M a (L ++ [0]) 0 env S) ns
      pure ((r.1.1, r.1.2.1, .ifb [M.opening .ifT] [M.sep, M.close] L env e a b (e.reads S) true r.1.2.2), r.2)
    else
      let r ← claimBlk M .ifF (hydL M b (L ++ [1]) 0 env S) ns
      pure ((r.1.1, r.1.2.1, .ifb [M.opening .ifF] [M.sep, M.close] L env e a b (e.reads S) false r.1.2.2), r.2)
  | .each keyed c body, L, env, S, ns => do
    let e := c.close env
    let ns ← ns.claim (M.opening .each)
    let r ← hydKeys M (fun k S ns => do
      let r ← hydL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) S ns
      pure ((r.1.1, r.1.2.1, Node.item true [M.sep] k r.1.2.2), r.2)) (keysOf keyed (e.eval S)) S ns
    let ns ← r.2.claim M.close
    pure ((r.1.1, r.1.2.1, .each [M.opening .each] [M.close] L env keyed e body (e.reads S) r.1.2.2), ns)
  | .comp props script body, L, env, S, ns => do
    let penv := propEnv env props
    let x := runScript L 0 penv script S
    let r ← claimBlk M .comp (hydL M body L 0 (scriptEnv L penv script) x.S) ns
    pure ((r.1.1, x.evs ++ r.1.2.1, .inst [M.opening .comp] [M.sep, M.close] x.pres r.1.2.2 x.lates), r.2)

/-- `hyd` of a fragment. -/
def hydL (M : Markers) : List Tm → Path → Nat → Env → Store → Cur → Option (HOut (List Node))
  | [], _, _, _, S, ns => some ((S, [], []), ns)
  | t :: ts, L, i, env, S, ns => do
    let x ← hyd M t (L ++ [i]) env S ns
    let y ← hydL M ts L (i + 1) env x.1.1 x.2
    pure ((y.1.1, x.1.2.1 ++ y.1.2.1, x.1.2.2 :: y.1.2.2), y.2)
end

/-- The nodes before and after the opening marker of the root (sec-hydrate step 2). -/
def findRoot (M : Markers) : List (DNode Unit) → Option (List (DNode Unit) × List (DNode Unit))
  | [] => none
  | n :: ns =>
    match claimC (M.opening .root) [n] with
    | some _ => some ([], ns)
    | none => (findRoot M ns).map fun r => (n :: r.1, r.2)

/-- `hydrate(component, { target, props })` (sec-hydrate) on a target with the children `ns`; `none` if they
    are not the server output of the component. The markers of the root stay. `hs` are the contents of the `<svelte:head>`
    elements in `document.head`. -/
def hydrateApp (M : Markers) (p : App) (ns : List (DNode Unit)) (hs : List (List (DNode Unit)) := []) : Option (St × List Ev) := do
  let r ← findRoot M ns
  let x ← hyd M p.tm [] [] .empty ⟨r.2, hs⟩
  let rest ← claimC M.close x.2.here
  pure (⟨x.1.1, some x.1.2.2, r.1 ++ [.comment (M.opening .root)], .comment M.close :: rest⟩, x.1.2.1)

/-- A component that is hydrated: `hydrate`, then the operations. -/
def runHydrate (M : Markers) (p : App) (ns : List (DNode Unit)) (ops : List Op) (hs : List (List (DNode Unit)) := []) :
    Option (St × Trace) :=
  (hydrateApp M p ns hs).map fun h =>
    let r := runOps ops h.1
    (r.1, (h.2, h.1.dom) :: r.2)

/-! ## The declarative side -/

mutual
/-- The DOM of a template node for the values of the sources `S` (sec-instantiatefragment), without comments: a function of
    the program and of the current values alone. -/
def view (S : Store) : Tm → Path → Env → List (DNode Unit)
  | .text e, _, env => stripList (leaf (e.close env) ((e.close env).eval S).text)
  | .el tag as _ kids, L, env =>
    [.element (tag.name env).ns (tag.name env).name.toList (attrsDom (as.map fun a => (a.1, (a.2.close env).eval S))) []
      (viewL S kids L 0 env)]
  | .ifb c a b, L, env =>
    if ((c.close env).eval S).truthy then viewL S a (L ++ [0]) 0 env else viewL S b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    (keysOf keyed ((c.close env).eval S)).flatMap fun k =>
      viewL S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
  | .comp props script body, L, env => viewL S body L 0 (scriptEnv L (propEnv env props) script)

/-- `view` of a fragment, in order. -/
def viewL (S : Store) : List Tm → Path → Nat → Env → List (DNode Unit)
  | [], _, _, _ => []
  | t :: ts, L, i, env => view S t (L ++ [i]) env ++ viewL S ts L (i + 1) env
end

/-- The effects that the script of an instance creates: with `true` the `pre` effects, with `false` the
    others, in the order of the statements. -/
def scriptEffs (pre : Bool) (L : Path) : Nat → Env → List Stmt → List Spec
  | _, _, [] => []
  | j, env, s :: ss =>
    (match s with
      | .eff k l fn td => if (k == .pre) == pre then [specOf L j env k l fn td] else []
      | _ => []) ++ scriptEffs pre L (j + 1) (s.bind L env) ss

mutual
/-- The effects of a template node for the values of the sources `S`, in the order of the effect tree
    (sec-effect-ordering): the `pre` effects of an instance, the effects of the components in its template in
    document order, then its other effects. So the user effects of a child come before those of its parent. -/
def effs (S : Store) : Tm → Path → Env → List Spec
  | .text _, _, _ => []
  | .el _ _ _ kids, L, env => effsL S kids L 0 env
  | .ifb c a b, L, env =>
    if ((c.close env).eval S).truthy then effsL S a (L ++ [0]) 0 env else effsL S b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    (keysOf keyed ((c.close env).eval S)).flatMap fun k =>
      effsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
  | .comp props script body, L, env =>
    scriptEffs true L 0 (propEnv env props) script ++
      effsL S body L 0 (scriptEnv L (propEnv env props) script) ++
      scriptEffs false L 0 (propEnv env props) script

/-- `effs` of a fragment, in order. -/
def effsL (S : Store) : List Tm → Path → Nat → Env → List Spec
  | [], _, _, _ => []
  | t :: ts, L, i, env => effs S t (L ++ [i]) env ++ effsL S ts L (i + 1) env
end

/-! ## The programs that the machine covers -/

/-- The sources that occur in an expression. -/
def CE.srcs : CE → List Src
  | .lit _ => []
  | .get s => [s]
  | .memo _ e | .prop e | .nth e _ | .un _ e => e.srcs
  | .add a b | .cat a b | .eq a b => a.srcs ++ b.srcs
  | .cond c a b => c.srcs ++ a.srcs ++ b.srcs

/-- The sources behind the deriveds and the item variables that occur in an expression. -/
def CE.hidden : CE → List Src
  | .lit _ | .get _ => []
  | .memo _ e => e.srcs
  | .prop e | .nth e _ | .un _ e => e.hidden
  | .add a b | .cat a b | .eq a b => a.hidden ++ b.hidden
  | .cond c a b => c.hidden ++ a.hidden ++ b.hidden

/-- The item variable of an item without a key occurs in the expression. -/
def CE.item : CE → Bool
  | .lit _ | .get _ => false
  | .nth _ _ => true
  | .memo _ e | .prop e | .un _ e => e.item
  | .add a b | .cat a b | .eq a b => a.item || b.item
  | .cond c a b => c.item || a.item || b.item

/-- A derived that reads the item variable of an item without a key occurs in the expression. -/
def CE.itemDerived : CE → Bool
  | .lit _ | .get _ | .memo _ (.nth _ _) | .nth _ _ => false
  | .memo _ e => e.item
  | .prop e | .un _ e => e.itemDerived
  | .add a b | .cat a b | .eq a b => a.itemDerived || b.itemDerived
  | .cond c a b => c.itemDerived || a.itemDerived || b.itemDerived

mutual
/-- The value is no array and no array is compared, if the sources `ls` may hold arrays. -/
def CE.plain (ls : List Src) : CE → Bool
  | .lit (.list _) => false
  | .lit _ => true
  | .get s => !ls.contains s
  | .memo _ e | .prop e => e.plain ls
  | .nth e _ => e.flow ls
  | .un f e => f.scalar && e.plain ls
  | .add a b | .cat a b | .eq a b => a.plain ls && b.plain ls
  | .cond c a b => c.plain ls && a.plain ls && b.plain ls

/-- The value may be an array, but no array is compared or shown. -/
def CE.flow (ls : List Src) : CE → Bool
  | .lit _ | .get _ => true
  | .memo _ e | .prop e => e.flow ls
  | .nth e _ => e.flow ls
  | .un _ e => e.plain ls
  | .add a b | .cat a b | .eq a b => a.plain ls && b.plain ls
  | .cond c a b => c.plain ls && a.flow ls && b.flow ls
end

/-- The expression is an array literal. -/
def CE.isList : CE → Bool
  | .lit (.list _) => true
  | .prop e => e.isList
  | _ => false

/-- A place of a program where an expression is evaluated: the condition or the collection of a block (`within`: inside
    an each block without keys over the same collection), a text, an
    attribute, a derived or a `console.log` of a script, the first value of a source, the function of an effect,
    the handler of an element. -/
inductive Site where
  | cond (e : CE)
  | coll (e : CE) (within : Bool)
  | shown (e : CE)
  | init (s : Src) (e : CE)
  | eff (k : Kind) (fn : List CAct)
  | click (fn : List CAct)

/-- The places of an instance script. -/
def scriptSites (L : Path) : Env → List Stmt → List Site
  | _, [] => []
  | env, s :: ss =>
    (match s with
      | .state e => .init (L, env.length) (e.close env)
      | .derived e | .log _ e => .shown (e.close env)
      | .eff k _ fn _ => .eff k (fn.map (Act.close env))) :: scriptSites L (s.bind L env) ss

mutual
/-- The places of a template node (one item stands for all items of an each block). `cs` are the collections
    of the each blocks without keys around it. -/
def sites (cs : List CE) : Tm → Path → Env → List Site
  | .text e, _, env => [.shown (e.close env)]
  | .el _ as click kids, L, env =>
    as.map (fun a => .shown (a.2.close env)) ++ (closeOn env click).map (fun h => .click h.fn) ++
      sitesL cs kids L 0 env
  | .ifb c a b, L, env => .cond (c.close env) :: (sitesL cs a (L ++ [0]) 0 env ++ sitesL cs b (L ++ [1]) 0 env)
  | .each keyed c body, L, env => .coll (c.close env) (cs.contains (c.close env)) ::
    sitesL (if keyed then cs else c.close env :: cs) body (L ++ [0]) 0 (env ++ [itemOf L keyed (c.close env) 0])
  | .comp props script body, L, env =>
    scriptSites L (propEnv env props) script ++ sitesL cs body L 0 (scriptEnv L (propEnv env props) script)

/-- `sites` of a fragment. -/
def sitesL (cs : List CE) : List Tm → Path → Nat → Env → List Site
  | [], _, _, _ => []
  | t :: ts, L, i, env => sites cs t (L ++ [i]) env ++ sitesL cs ts L (i + 1) env
end

/-- The assignments of a function. -/
def fnSets (fn : List CAct) : List (Src × CE) := fn.filterMap fun a => match a with
  | .set s e => some (s, e)
  | _ => none

/-- The sources behind the deriveds that a function evaluates. -/
def fnHidden (fn : List CAct) : List Src := fn.flatMap fun a => match a with
  | .log _ e | .set _ e => e.hidden
  | .skip => []

/-- The places where a source gets a value, with the value. -/
def Site.sets : Site → List (Src × CE)
  | .init s e => [(s, e)]
  | .eff _ fn | .click fn => fnSets fn
  | _ => []

/-- What the machine needs at a place to do what the document specifies. `written` are the sources that effects
    assign, and `ls` those that may hold arrays:
    * no `pre` effect writes, and no effect writes a source of a block (such a block would run again at once,
      before the next user effect, sec-runeagerblocks, which the machine leaves out);
    * no handler evaluates a derived, and no effect evaluates one behind which there is a source that an effect
      writes. The specification counts the values that a derived took (its version, sec-isdirty), and the machine
      compares the last two that a reader saw: with `d` read between `x = 2` and `x = 1`, a reader of
      `d = x === 1` runs again although the value is the old one, and not in the machine;
    * arrays are only collections of each blocks: two arrays with the same items are different values in
      JavaScript, and one value in the model;
    * no block and no `pre` effect reads the item variable of an each block without keys, nor does an effect read a
      derived that reads one: if the block gives such a variable another value, they run in a second
      round of the traversal (sec-processbatch step 5.d), after what comes later in the tree. If an effect writes
      something, no effect at all reads such a variable: whether there is a second round then depends on how the
      effect was marked (sec-markreactions step 1.d);
    * no each block is inside another one without keys over the same collection: the variables of their items would
      be one variable for `Dep.renewed`. -/
def Site.ok (written ls : List Src) : Site → Bool
  | .cond e => e.srcs.all (!written.contains ·) && e.plain ls && !e.item
  | .coll e within => e.srcs.all (!written.contains ·) && e.flow ls && !e.item && !within
  | .shown e => e.plain ls && calmRead e
  | .init _ e => e.isList || e.plain ls
  | .eff k fn => (k != .pre || (fnSets fn).isEmpty) && (fnHidden fn).all (!written.contains ·) && fnOK fn &&
    fn.all fun a => match a with
      | .log _ e => calmRead e && (k != .pre || !e.item)
      | _ => true
  | .click fn => (fnHidden fn).isEmpty && fnOK fn
where
  /-- The function logs no array, and the values that it assigns are array literals or no arrays. -/
  fnOK (fn : List CAct) : Bool := fn.all fun a => match a with
    | .log _ e => e.plain ls
    | .set _ e => e.isList || e.plain ls
    | .skip => true
  /-- What an effect may read of the item variables of each blocks without keys. -/
  calmRead (e : CE) : Bool := !e.itemDerived && (written.isEmpty || !e.item)

/-- The components that the machine covers (`Site.ok`). The command refuses the others. The theorems are about the
    machine for all components, but for the others the machine is not what the document specifies. -/
def App.ok (p : App) : Bool :=
  let xs := sites [] p.tm [] []
  let written := xs.flatMap fun x => match x with
    | .eff _ fn => (fnSets fn).map (·.1)
    | _ => []
  let ls := (xs.flatMap Site.sets).filterMap fun x => if x.2.isList then some x.1 else none
  xs.all (Site.ok written ls)

/-- An instance of a component: its place, the scope of its props, its script. -/
structure Instance where
  L : Path
  env : Env
  script : List Stmt
deriving Repr

mutual
/-- The instances of a template node in document order, each one before those in its template
    (component.instance.order). -/
def insts (S : Store) : Tm → Path → Env → List Instance
  | .text _, _, _ => []
  | .el _ _ _ kids, L, env => instsL S kids L 0 env
  | .ifb c a b, L, env =>
    if ((c.close env).eval S).truthy then instsL S a (L ++ [0]) 0 env else instsL S b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    (keysOf keyed ((c.close env).eval S)).flatMap fun k =>
      instsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
  | .comp props script body, L, env =>
    ⟨L, propEnv env props, script⟩ :: instsL S body L 0 (scriptEnv L (propEnv env props) script)

/-- `insts` of a fragment. -/
def instsL (S : Store) : List Tm → Path → Nat → Env → List Instance
  | [], _, _, _ => []
  | t :: ts, L, i, env => insts S t (L ++ [i]) env ++ instsL S ts L (i + 1) env
end

/-- What `console.log` calls of a function log for the values `S`. -/
def logsOf (t : Option Tag) (S : Store) (fn : List CAct) : List Ev :=
  fn.filterMap fun a => match a with
    | .log l e => some (.log t l (e.eval S))
    | _ => none

/-- What the script of an instance does when it runs, for the values `S`: its logs and its `pre` effects, in
    the order of the statements. -/
def scriptLog (S : Store) (L : Path) : Nat → Env → List Stmt → List Ev
  | _, _, [] => []
  | j, env, s :: ss =>
    (match s with
      | .log l e => [.log (some (L, j)) l ((e.close env).eval S)]
      | .eff .pre l fn _ => .pre (L, j) l :: logsOf (some (L, j)) S (fn.map (Act.close env))
      | _ => []) ++ scriptLog S L (j + 1) (s.bind L env) ss

end SvelteSSR.Pkg00Front11
