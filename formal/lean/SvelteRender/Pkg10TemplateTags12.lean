/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: declaration tags (sec-declaration-tag-runtime) in the
  creation and the update of fragments.

  A declarator of a declaration tag, and a const tag, has one cell of the store per instance of its fragment. All
  names of the fragment refer to their cells from the start; a cell is not initialized (`uninit`) until its
  declarator is evaluated.

  * `Dcl`: a declarator or a const tag, with an expression and a binding pattern of package 09-control-flow-06;
    `Dcl.prog` is the evaluation of the initializer and BindingInitialization of the pattern;
  * `Cell`: a variable, reactive (`$state`) or plain, or a derived (`$derived`, or a const tag), which keeps what
    its last run read;
  * `get`: a read, which runs a derived if it has not run or if a signal that it read has another version;
  * `legacyOrder`: LegacyTagOrder (sec-legacytagorder); `declare`: EvaluateConstTags (sec-evaluateconsttags);
  * `Nd`, `In`, `upN`: templates, their instances, and the creation and the update of instances. A text, an if block
    and an each block keep what their expression read, and evaluate it again only if a signal among it changed;
  * `click`: an event handler that assigns, and the flush after it.

  Simplifications: there are no closures other than handlers and no `$state` proxies; `each` blocks have no key;
  `$derived` bindings are not assigned (sec-derived has the override). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat askQ evalE bindP out asks nullish truthy toText typeError
  referenceError strictEq)

set_option autoImplicit false

/-- A computation that asks for the values of names (sec-annex-d-render-javascript). -/
abbrev P := SvelteRender.Pkg09ControlFlow06.Prog

/-! ## Declarators -/

/-- What a declarator declares (sec-evaluatedeclarationtag step 1): a variable without a rune, a state variable
    (`$state`, `$state.raw`), a derived (`$derived`, `$derived.by`), or the bindings of a const tag. -/
inductive Kind where
  | plain
  | state
  | derived
  | const
deriving DecidableEq, Repr

/-- A declarator of a declaration tag, or a const tag: its pattern, its initializer (the argument of the rune), and
    the label that the generated tests log when the initializer has run. -/
structure Dcl where
  kind : Kind
  label : Option String
  pat : Pat
  init : TE

/-- The values of the names of a pattern. -/
abbrev Vals := List (String × Val)

/-- The names that a declarator declares. -/
def Dcl.names (d : Dcl) : List String := d.pat.names

/-- The evaluation of an expression of the template (sec-algorithm-runtime-semantics). -/
def exprP (e : TE) : P Val := evalE (fun x => askQ (.glob x)) e

/-- The evaluation of a declarator (decl.destructuring): the initializer, then BindingInitialization of the pattern
    with its value (ECMA-262 14.3.1.2, 14.3.3.3). -/
def Dcl.prog (d : Dcl) : P Vals := (exprP d.init).bind fun v => bindP d.names d.pat v []

/-! ## The store -/

/-- What the names of a scope refer to: the number of a cell (sec-scopes-runtime), innermost scope first. -/
abbrev Scope := List (String × Nat)

/-- What a read gives: whether it was the read of a signal, the version (the number of the changes) and the value. -/
structure Rd where
  sig : Bool
  ver : Nat
  val : Val

/-- A read of the last run of a derived or an effect: the name, its cell and what it gave. -/
structure Dep where
  name : String
  cell : Nat
  rd : Rd

/-- The values of the names of a cell with their versions. -/
structure Slots where
  vals : Vals
  ver : String → Nat

/-- No value. -/
def Slots.empty : Slots := ⟨[], fun _ => 0⟩

/-- The cell of a declarator: not initialized (decl.tdz); a variable, a signal or not (decl.state, decl.let-plain);
    or a derived with its scope, its values, and the reads of its last run, if it has run (decl.derived). -/
inductive Cell where
  | uninit
  | var (sig : Bool) (sl : Slots)
  | comp (d : Dcl) (env : Scope) (sl : Slots) (deps : Option (List Dep))

/-- The values of a cell. -/
def Cell.slots : Cell → Slots
  | .uninit => .empty
  | .var _ sl => sl
  | .comp _ _ sl _ => sl

/-- Whether a read of the cell is the read of a signal. -/
def Cell.sig : Cell → Bool
  | .uninit => false
  | .var g _ => g
  | .comp _ _ _ _ => true

/-- A run of an initializer: its cell and its label. -/
abbrev Entry := Nat × Option String

/-- The state of a component: the cells, and the runs of initializers that completed, in order. -/
structure Store where
  cells : List Cell
  log : List Entry

/-- What the cell `c` has for the name `x`; a ReferenceError if it is not initialized (decl.tdz). -/
def Store.rd (s : Store) (c : Nat) (x : String) : Except Val Rd := match s.cells[c]? with
  | some a => match a.slots.vals.lookup x with
    | some v => .ok ⟨a.sig, a.slots.ver x, v⟩
    | none => .error referenceError
  | none => .error referenceError

/-- The version of the name `x` of the cell `c`. -/
def Store.ver (s : Store) (c : Nat) (x : String) : Nat := match s.cells[c]? with
  | some a => a.slots.ver x
  | none => 0

/-- An evaluation in a store: a value or an exception, and the new store. -/
abbrev Res (α : Type) := Except Val α × Store

/-- Continue unless an exception was thrown (sec-algorithm-completions). -/
def Res.andThen {α β : Type} (r : Res α) (f : α → Store → Res β) : Res β := match r with
  | (.ok a, s) => f a s
  | (.error e, s) => (.error e, s)

/-- Where the component runs: in legacy mode (an unmarked legacy component, decl.legacy) or in runes mode; `strict`,
    if const tags run when they are created: on the server and in development mode (const.server,
    const.forward-reference-runes); and how deep derived values can nest (the size of the call stack). -/
structure Cfg where
  legacy : Bool
  strict : Bool
  depth : Nat

/-- The exception of a derived that reads itself, or of too deep a nesting. -/
def rangeError : Val := .err "RangeError"

/-! ## Reading -/

/-- Run a computation, where `rd` reads a name; the result has the reads. -/
def runP {α : Type} (rd : String → Store → Res Dep) : P α → Store → Res (α × List Dep)
  | .ret a, s => (.ok (a, []), s)
  | .throw e, s => (.error e, s)
  | .note _ k, s => runP rd k s
  | .ask (.glob x) k, s => (rd x s).andThen fun d s =>
      (runP rd (k d.rd.val) s).andThen fun r s => (.ok (r.1, d :: r.2), s)
  | .ask _ _, s => (.error referenceError, s)

/-- Read a name in a scope (sec-resolvebinding), where `g` reads a cell. -/
def look (g : Nat → String → Store → Res Rd) (env : Scope) (x : String) (s : Store) : Res Dep :=
  match env.lookup x with
  | some c => (g c x s).andThen fun r s => (.ok ⟨x, c, r⟩, s)
  | none => (.error referenceError, s)

/-- Whether no signal that the last run read has changed: they are read in order, up to the first one with another
    version. Reads of plain variables do not count (decl.let-plain). -/
def check (g : Nat → String → Store → Res Rd) : List Dep → Store → Res Bool
  | [], s => (.ok true, s)
  | d :: ds, s =>
    if d.rd.sig then (g d.cell d.name s).andThen fun r s =>
      if r.ver = d.rd.ver then check g ds s else (.ok false, s)
    else check g ds s

/-- Whether a new value of the name `x` is no change (sec-equality). What a run of a const tag with a destructuring
    pattern yields is always new. -/
def same (d : Dcl) (old new : Vals) (x : String) : Bool := match d.kind, d.pat with
  | .const, .obj _ | .const, .arr _ => false
  | _, _ => match old.lookup x, new.lookup x with
    | some a, some b => strictEq a b
    | _, _ => false

/-- The values after a run: a version changes exactly when the value changes. -/
def next (d : Dcl) (old : Slots) (V : Vals) : Slots :=
  ⟨V, fun x => if same d old.vals V x then old.ver x else old.ver x + 1⟩

/-- Put a cell. -/
def Store.put (s : Store) (c : Nat) (a : Cell) (l : List Entry) : Store := ⟨s.cells.set c a, s.log ++ l⟩

/-- The slots of the cell `c`. -/
def Store.slots (s : Store) (c : Nat) : Slots := match s.cells[c]? with
  | some a => a.slots
  | none => .empty

/-- Run the initializer of the derived with the cell `c`. -/
def rerun (g : Nat → String → Store → Res Rd) (c : Nat) (d : Dcl) (env : Scope) (s : Store) : Res Unit :=
  (runP (look g env) d.prog s).andThen fun r s =>
    (.ok (), s.put c (.comp d env (next d (s.slots c) r.1) (some r.2)) [(c, d.label)])

/-- Read the name `x` of the cell `c` (sec-get): a derived runs its initializer if it has not run, or if a signal
    that it read changed (decl.derived). `b` are the deriveds that are running. -/
def get : Nat → List Nat → Nat → String → Store → Res Rd
  | 0, _, _, _, s => (.error rangeError, s)
  | n + 1, b, c, x, s =>
    if c ∈ b then (.error rangeError, s)
    else match s.cells[c]? with
    | some (.comp d env _ none) => (rerun (get n (c :: b)) c d env s).andThen fun _ s => (s.rd c x, s)
    | some (.comp d env _ (some ds)) => (check (get n (c :: b)) ds s).andThen fun ok s =>
        if ok then (s.rd c x, s) else (rerun (get n (c :: b)) c d env s).andThen fun _ s => (s.rd c x, s)
    | _ => (s.rd c x, s)

/-- Evaluate in a scope, with the reads. -/
def Cfg.run {α : Type} (C : Cfg) (env : Scope) (p : P α) (s : Store) : Res (α × List Dep) :=
  runP (look (get C.depth []) env) p s

/-! ## The order of the tags -/

/-- A tag (sec-evaluateconsttags step 1): a const tag, or a declaration tag with its declarators. -/
inductive Tg where
  | const (label : Option String) (pat : Pat) (init : TE)
  | decl (ds : List Dcl)

/-- The declarators of a tag. -/
def Tg.dcls : Tg → List Dcl
  | .const l p e => [⟨.const, l, p, e⟩]
  | .decl ds => ds

mutual
/-- The names that an expression references, in source text order (sec-legacytagorder step 2.b). -/
def refs : TE → List String
  | .lit _ => []
  | .var x => [x]
  | .arr es => refsL es
  | .obj kvs => refsP kvs
  | .mem e _ _ => refs e
  | .idx e i => refs e ++ refs i
  | .un _ e => refs e
  | .bin _ a b => refs a ++ refs b
  | .cond c a b => refs c ++ (refs a ++ refs b)
  | .call f args => refs f ++ refsL args
/-- `refs` for a list. -/
def refsL : List TE → List String
  | [] => []
  | e :: es => refs e ++ refsL es
/-- `refs` for the properties of an object literal. -/
def refsP : List (String × TE) → List String
  | [] => []
  | (_, e) :: kvs => refs e ++ refsP kvs
end

/-- Whether the tag is a const tag that declares `x`. -/
def Tg.declares (x : String) : Tg → Bool
  | .const _ p _ => p.names.contains x
  | .decl _ => false

/-- The positions of the const tags whose bindings the initializer of the const tag number `i` references, in the
    order of the first reference; none for a declaration tag (sec-legacytagorder step 2.b). -/
def tagDeps (tags : List Tg) (i : Nat) : List Nat := match tags[i]? with
  | some (.const _ _ e) => (refs e).filterMap fun x => tags.findIdx? (·.declares x)
  | _ => []

mutual
/-- The abstract closure Visit of LegacyTagOrder (sec-legacytagorder step 2) for the tag number `i`; `res` is the
    result so far. `none` if the visits do not end, which is a cycle (const.cycle). -/
def visit (tags : List Tg) : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | n + 1, res, i => if i ∈ res then some res else (visitL tags n res (tagDeps tags i)).map (· ++ [i])
/-- `visit` for each tag of a list, in order. -/
def visitL (tags : List Tg) : Nat → List Nat → List Nat → Option (List Nat)
  | _, res, [] => some res
  | 0, _, _ => none
  | n + 1, res, i :: is => match visit tags n res i with
    | some res => visitL tags n res is
    | none => none
end

/-- Step 3 of LegacyTagOrder (sec-legacytagorder) for the tags with the numbers `is`. -/
def visitAll (tags : List Tg) (n : Nat) : List Nat → List Nat → Option (List Nat)
  | res, [] => some res
  | res, i :: is => match visit tags n res i with
    | some res => visitAll tags n res is
    | none => none

/-- A bound for the nesting of visits without a cycle. -/
def bound (tags : List Tg) : Nat :=
  (tags.length + 1) * ((List.range tags.length).foldl (fun n i => n + (tagDeps tags i).length) 2)

/-- LegacyTagOrder ( tags ) (sec-legacytagorder), as the positions of the tags. -/
def legacyOrder (tags : List Tg) : Option (List Nat) := visitAll tags (bound tags) [] (List.range tags.length)

/-- The tags in the order of their evaluation (sec-evaluateconsttags steps 1 and 2; decl.const-order). A component
    with a cycle does not compile (const.cycle), so what it does is of no importance. -/
def Cfg.order (C : Cfg) (tags : List Tg) : List Tg :=
  if C.legacy then match legacyOrder tags with
    | some l => l.filterMap (tags[·]?)
    | none => tags
  else tags

/-! ## EvaluateConstTags -/

/-- The scope of the declarators `ds`, whose first cell is `c`: all names are in scope from the start
    (sec-declaration-tag-scoping). -/
def scopeOf : Nat → List Dcl → Scope
  | _, [] => []
  | c, d :: ds => d.names.map (fun x => (x, c)) ++ scopeOf (c + 1) ds

/-- Whether the initializer runs when the declarator is evaluated: that of a derived runs when it is read
    (sec-derived), and that of a const tag, too, unless `strict`. -/
def Cfg.eager (C : Cfg) (d : Dcl) : Bool := match d.kind with
  | .plain | .state => true
  | .derived => false
  | .const => C.strict

/-- The cell of a declarator whose initializer has run (sec-evaluatedeclarationtag): a plain variable, a new state
    variable, or a derived that has run. -/
def fill (d : Dcl) (env : Scope) (V : Vals) (ds : List Dep) : Cell := match d.kind with
  | .plain => .var false ⟨V, fun _ => 0⟩
  | .state => .var true ⟨V, fun _ => 0⟩
  | _ => .comp d env (next d .empty V) (some ds)

/-- EvaluateDeclarationTag (sec-evaluatedeclarationtag) for one declarator, and step 3.b of EvaluateConstTags for a
    const tag, with the cell `c`. While the initializer runs, the cell is not initialized (decl.tdz). -/
def declare1 (C : Cfg) (c : Nat) (d : Dcl) (env : Scope) (s : Store) : Res Unit :=
  if C.eager d then (C.run env d.prog s).andThen fun r s => (.ok (), s.put c (fill d env r.1 r.2) [(c, d.label)])
  else (.ok (), s.put c (.comp d env .empty none) [])

/-- Step 3 of EvaluateConstTags (sec-evaluateconsttags): the declarators `ds`, whose first cell is `c`, in order. -/
def declareL (C : Cfg) (env : Scope) : Nat → List Dcl → Store → Res Unit
  | _, [], s => (.ok (), s)
  | c, d :: ds, s => (declare1 C c d env s).andThen fun _ s => declareL C env (c + 1) ds s

/-- New cells, not initialized. -/
def Store.reserve (s : Store) (n : Nat) : Store := ⟨s.cells ++ List.replicate n .uninit, s.log⟩

/-- The declarators of the tags of a fragment, in the order of their evaluation. -/
def Cfg.dcls (C : Cfg) (tags : List Tg) : List Dcl := (C.order tags).flatMap Tg.dcls

/-- EvaluateConstTags (sec-evaluateconsttags): the scope of a new instance of a fragment with the tags `tags`, in the
    scope `env`. -/
def declare (C : Cfg) (tags : List Tg) (env : Scope) (s : Store) : Res Scope :=
  let env' := scopeOf s.cells.length (C.dcls tags) ++ env
  (declareL C env' s.cells.length (C.dcls tags) (s.reserve (C.dcls tags).length)).andThen fun _ s => (.ok env', s)

/-! ## Templates and instances -/

/-- A node of a template (sec-annex-d-render-core). `btn` is a button whose handler makes the assignments `acts`. -/
inductive Nd where
  | text (e : TE)
  | el (tag : String) (kids : List Nd)
  | btn (name : String) (acts : List (String × TE))
  | tag (t : Tg)
  | ifb (test : TE) (cons alt : List Nd)
  | each (coll : TE) (pat : Pat) (idx : Option String) (body : List Nd)

/-- An instance (sec-instantiatefragment). `text ds t` shows the text `t`; `ifb ds b f` shows the branch `b`; `ds` are
    the reads of the last evaluation. `frag env kids` is a fragment with its scope, `item env f` an item with its
    scope. -/
inductive In where
  | none
  | text (ds : List Dep) (t : String)
  | el (f : In)
  | btn (env : Scope)
  | ifb (ds : List Dep) (b : Bool) (f : In)
  | each (ds : List Dep) (items : List In)
  | item (env : Scope) (f : In)
  | frag (env : Scope) (kids : List In)

/-- The tags that are direct children of a fragment (sec-evaluateconsttags step 1). -/
def tagsOf : List Nd → List Tg
  | [] => []
  | .tag t :: ns => t :: tagsOf ns
  | _ :: ns => tagsOf ns

/-- The text of an expression tag (sec-stringifytextvalue). -/
def textOf (v : Val) : String := if nullish v then "" else toText v

/-- The number of the items of an each block (sec-each-block). -/
def count (v : Val) : Except Val Nat := match v with
  | .undef | .null => .ok 0
  | .arr xs => .ok xs.length
  | _ => .error typeError

/-- The deriveds of item number `i` of an each block: the element at this position, bound to the pattern of the
    context, and the index (sec-createeachblock). -/
def itemDcls (coll : TE) (pat : Pat) (idx : Option String) (i : Nat) : List Dcl :=
  ⟨.const, none, pat, .idx coll (.lit (.num i))⟩ ::
    (match idx with | some x => [⟨.derived, none, .id x, .lit (.num i)⟩] | none => [])

/-- The new cells of deriveds that have not run. -/
def Store.derive (s : Store) (env : Scope) (ds : List Dcl) : Store :=
  ⟨s.cells ++ ds.map (fun d => .comp d env .empty none), s.log⟩

/-- An effect of a node (sec-reactions): evaluate `p` if there is no old result, or if a signal that the old
    evaluation read has changed. -/
def effect {α : Type} (C : Cfg) (env : Scope) (p : P α) (old : Option (List Dep × α)) (s : Store) :
    Res (List Dep × α) := match old with
  | none => (C.run env p s).andThen fun r s => (.ok (r.2, r.1), s)
  | some o => (check (get C.depth []) o.1 s).andThen fun ok s =>
    if ok then (.ok o, s) else (C.run env p s).andThen fun r s => (.ok (r.2, r.1), s)

/-- The evaluation of a text, of the test of an if block, and of the number of items of an each block. -/
def textP (e : TE) : P String := (exprP e).bind fun v => .ret (textOf v)
@[inherit_doc textP] def testP (e : TE) : P Bool := (exprP e).bind fun v => .ret (truthy v)
@[inherit_doc textP] def countP (e : TE) : P Nat := (exprP e).bind fun v => match count v with
  | .ok n => .ret n
  | .error e => .throw e

/-- Create an instance of a fragment with the tags `tags`, or update the old instance; `k` does it for its nodes
    (sec-instantiatefragment). The tags are evaluated at the creation only, before the nodes
    (decl.evaluate-once, decl.before-use). -/
def frag (C : Cfg) (tags : List Tg) (env : Scope) (k : Scope → List In → Store → Res (List In)) (old : Option In)
    (s : Store) : Res In := match old with
  | some (.frag env' kids) => (k env' kids s).andThen fun ks s => (.ok (.frag env' ks), s)
  | _ => (declare C tags env s).andThen fun env' s => (k env' [] s).andThen fun ks s => (.ok (.frag env' ks), s)

/-- Create an item of an each block or update the old instance (sec-createeachblock). -/
def item (ds : List Dcl) (env : Scope) (k : Scope → Option In → Store → Res In) (old : Option In) (s : Store) :
    Res In := match old with
  | some (.item env' f) => (k env' (some f) s).andThen fun f s => (.ok (.item env' f), s)
  | _ =>
    let env' := scopeOf s.cells.length ds ++ env
    (k env' none (s.derive env ds)).andThen fun f s => (.ok (.item env' f), s)

/-- Perform `f` for the numbers from `i` to `i + n - 1`, with the old instance at its position. -/
def loop (f : Nat → Option In → Store → Res In) : Nat → Nat → List In → Store → Res (List In)
  | _, 0, _, s => (.ok [], s)
  | i, n + 1, olds, s => (f i olds.head? s).andThen fun x s =>
      (loop f (i + 1) n olds.tail s).andThen fun xs s => (.ok (x :: xs), s)

/-- The old text. -/
def oldText : Option In → Option (List Dep × String)
  | some (.text ds t) => some (ds, t)
  | _ => none
/-- The old result of the test of an if block. -/
def oldTest : Option In → Option (List Dep × Bool)
  | some (.ifb ds b _) => some (ds, b)
  | _ => none
/-- The old instance of the branch `b`. -/
def oldIf (b : Bool) : Option In → Option In
  | some (.ifb _ b' f) => if b' = b then some f else none
  | _ => none
/-- The old number of items. -/
def oldCount : Option In → Option (List Dep × Nat)
  | some (.each ds fs) => some (ds, fs.length)
  | _ => none
/-- The old items. -/
def oldItems : Option In → List In
  | some (.each _ fs) => fs
  | _ => []
/-- The old content of an element. -/
def oldEl : Option In → Option In
  | some (.el f) => some f
  | _ => none

mutual
/-- Create an instance of a node in the scope `env`, or update the old one after assignments
    (sec-instantiatefragment, sec-flushing). -/
def upN (C : Cfg) : Nd → Scope → Option In → Store → Res In
  | .text e, env, old, s => (effect C env (textP e) (oldText old) s).andThen fun r s => (.ok (.text r.1 r.2), s)
  | .el _ kids, env, old, s =>
    (frag C (tagsOf kids) env (upL C kids) (oldEl old) s).andThen fun f s => (.ok (.el f), s)
  | .btn _ _, env, _, s => (.ok (.btn env), s)
  | .tag _, _, _, s => (.ok .none, s)
  | .ifb t a b, env, old, s => (effect C env (testP t) (oldTest old) s).andThen fun r s =>
      (match r.2 with
        | true => frag C (tagsOf a) env (upL C a) (oldIf true old) s
        | false => frag C (tagsOf b) env (upL C b) (oldIf false old) s).andThen
      fun f s => (.ok (.ifb r.1 r.2 f), s)
  | .each coll pat idx body, env, old, s => (effect C env (countP coll) (oldCount old) s).andThen fun r s =>
      (loop (fun i => item (itemDcls coll pat idx i) env (fun env' => frag C (tagsOf body) env' (upL C body)))
        0 r.2 (oldItems old) s).andThen fun fs s => (.ok (.each r.1 fs), s)
/-- `upN` for the nodes of a fragment, in order. -/
def upL (C : Cfg) : List Nd → Scope → List In → Store → Res (List In)
  | [], _, _, s => (.ok [], s)
  | nd :: ns, env, olds, s => (upN C nd env olds.head? s).andThen fun x s =>
      (upL C ns env olds.tail s).andThen fun xs s => (.ok (x :: xs), s)
end

/-- Create an instance of a fragment in the scope `env` (`none`), or update the old one. -/
def upF (C : Cfg) (ns : List Nd) (env : Scope) (old : Option In) (s : Store) : Res In :=
  frag C (tagsOf ns) env (upL C ns) old s

mutual
/-- The HTML of an instance. -/
def html : Nd → In → String
  | .text _, .text _ t => t
  | .el tag kids, .el (.frag _ xs) => "<" ++ tag ++ ">" ++ htmlL kids xs ++ "</" ++ tag ++ ">"
  | .btn name _, .btn _ => "<button>" ++ name ++ "</button>"
  | .ifb _ a b, .ifb _ t (.frag _ xs) => if t then htmlL a xs else htmlL b xs
  | .each _ _ _ body, .each _ fs => String.join (fs.map fun f => match f with
    | .item _ (.frag _ xs) => htmlL body xs
    | _ => "")
  | _, _ => ""
/-- `html` for the nodes of a fragment. -/
def htmlL : List Nd → List In → String
  | nd :: ns, x :: xs => html nd x ++ htmlL ns xs
  | _, _ => ""
end

/-! ## Events -/

/-- Assign to a variable (sec-set): a state variable changes unless the new value is equal; a plain variable has its
    new value, and nothing else happens (decl.let-plain). Other bindings are not assigned. -/
def write (c : Nat) (x : String) (v : Val) (s : Store) : Res Unit := match s.cells[c]? with
  | some (.var g sl) => match sl.vals.lookup x with
    | some w =>
      if g && strictEq w v then (.ok (), s)
      else (.ok (), s.put c (.var g ⟨sl.vals.map (fun e => if e.1 = x then (x, v) else e),
        fun y => if y = x then sl.ver y + 1 else sl.ver y⟩) [])
    | none => (.error referenceError, s)
  | some (.comp _ _ _ _) => (.error typeError, s)
  | _ => (.error referenceError, s)

/-- Evaluate an assignment expression (ECMA-262 13.15.2). -/
def assign (C : Cfg) (env : Scope) (a : String × TE) (s : Store) : Res Unit :=
  (C.run env (exprP a.2) s).andThen fun r s => match env.lookup a.1 with
    | some c => write c a.1 r.1 s
    | none => (.error referenceError, s)

/-- The assignments of a handler, in order. -/
def assigns (C : Cfg) (env : Scope) : List (String × TE) → Store → Res Unit
  | [], s => (.ok (), s)
  | a :: as, s => (assign C env a s).andThen fun _ s => assigns C env as s

mutual
/-- The buttons of an instance, in document order, each with the scope and the assignments of its handler. -/
def btns : Nd → In → List (Scope × List (String × TE))
  | .el _ kids, .el (.frag _ xs) => btnsL kids xs
  | .btn _ acts, .btn env => [(env, acts)]
  | .ifb _ a b, .ifb _ t (.frag _ xs) => if t then btnsL a xs else btnsL b xs
  | .each _ _ _ body, .each _ fs => fs.flatMap fun f => match f with
    | .item _ (.frag _ xs) => btnsL body xs
    | _ => []
  | _, _ => []
/-- `btns` for the nodes of a fragment. -/
def btnsL : List Nd → List In → List (Scope × List (String × TE))
  | nd :: ns, x :: xs => btns nd x ++ btnsL ns xs
  | _, _ => []
end

/-- The buttons of a mounted fragment. -/
def btnsF (ns : List Nd) : In → List (Scope × List (String × TE))
  | .frag _ xs => btnsL ns xs
  | _ => []

/-- Click the button number `k` of the document: run its handler, then flush (sec-flushing). An exception of the
    handler ends the handler. -/
def click (C : Cfg) (ns : List Nd) (env : Scope) (k : Nat) (x : In) (s : Store) : Res In :=
  match (btnsF ns x)[k]? with
  | some b => upF C ns env (some x) (assigns C b.1 b.2 s).2
  | none => (.ok x, s)

/-- The clicks of the buttons `ks`, one after the other. -/
def clicks (C : Cfg) (ns : List Nd) (env : Scope) : List Nat → In → Store → Res In
  | [], x, s => (.ok x, s)
  | k :: ks, x, s => (click C ns env k x s).andThen fun x s => clicks C ns env ks x s

/-- The store before the mount: the state variables of the instance script are the names of the cell 0. -/
def start (σ : Vals) : Store := ⟨[.var true ⟨σ, fun _ => 0⟩], [(0, none)]⟩

/-- The scope of the instance script. -/
def scriptScope (σ : Vals) : Scope := σ.map fun e => (e.1, 0)

/-- Mount a component with the state variables `σ` and the template `ns`, then click the buttons `ks`. -/
def session (C : Cfg) (σ : Vals) (ns : List Nd) (ks : List Nat) : Res In :=
  (upF C ns (scriptScope σ) none (start σ)).andThen (clicks C ns (scriptScope σ) ks)

end SvelteRender.Pkg10TemplateTags12
