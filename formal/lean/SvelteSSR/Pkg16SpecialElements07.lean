/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: `svelte:head`, title elements, `svelte:window`,
  `svelte:document` and `svelte:body` on the server and in hydration (sec-svelte-head-server,
  sec-svelte-head-title-server, sec-svelte-head-hydration, sec-special-elements-in-place).

  One template (`Node`) is evaluated by four functions:

  * `srvN` is the server. Its expressions are answered by an oracle with a state (`Orc`), so that an
    evaluation may do anything: log, assign variables, throw. The title is a variable that each title
    element assigns, as in the reference;
  * `mkN` creates an instance (`Inst`) on the client;
  * `claimN` instantiates it over the server-rendered nodes: a cursor in the target, and for the content of
    `svelte:head` the nodes that follow the marker of the component in `document.head`, which it looks for;
  * `updI` runs the effects of an instance for new values.

  The last three change the document only by operations on nodes that they name by identity (`Op`): set a text
  or the attributes of a node, remove nodes, insert nodes before or after a node, append nodes to
  `document.head`. The nodes of the document are trees with identities (`DN`); an instance keeps the identities
  of its nodes. So it is a theorem that the document shows what the instances record
  (`Pkg16SpecialElements07Doc.lean`), and which nodes of the server output are still there.

  Hydration markers are implementation-defined (Annex E). The model writes a comment before each text run,
  around each block, component and `{@html}` value, before each branch, and around the head content of a
  component; the comment that opens head content identifies the component. See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Serialize
import SvelteRender.Pkg16SpecialElements06

namespace SvelteSSR.Pkg16SpecialElements07

open SvelteRender.Pkg16SpecialElements06 (Val)

/-! ## Expressions and templates -/

/-- An expression of a template: its name in the environment or the oracle. -/
abbrev Ex := String

/-- A server-rendered node, without identity. -/
abbrev D := DNode Unit

/-- A part of a text run or of a title element: text, or an expression tag. -/
inductive Part where
  | txt (s : Str)
  | tag (e : Ex)
deriving Repr, DecidableEq

/-- The value of an attribute: a text or an expression. -/
inductive Arg where
  | lit (s : Str)
  | ex (e : Ex)
deriving Repr, DecidableEq

/-- `svelte:window`, `svelte:document` and `svelte:body` (sec-special-elements-in-place). -/
inductive Glob where
  | window | document | body
deriving Repr, DecidableEq

/-- A node of a template. `el` is a regular element, `html` an `{@html}` tag. `title` is a title element
    (sec-svelte-head-title): it occurs only in the content of `svelte:head`, directly or in blocks. A `block` has a branch for each key that its
    expression gives: the branch that an if block shows, the items of an each block, one key for each value of
    a key block, and one key for a render tag or an error boundary. `comp` is a component element with the identity `h` of the
    component and its template; `head` is a `svelte:head` element at the top level of such a template, at any
    position. `glob` is a `svelte:window`, `svelte:document` or `svelte:body` element with its event attributes,
    bindings, actions and attachments, each a name and an expression. -/
inductive Node where
  | text (p : List Part)
  | el (tag : Str) (ats : List (Str × Arg)) (cs : List Node)
  | html (e : Ex)
  | title (p : List Part)
  | block (e : Ex) (body : Nat → List Node)
  | comp (h : Str) (body : List Node)
  | head (content : List Node)
  | glob (g : Glob) (its : List (Str × Ex))

/-! ## The document -/

/-- A node of the document, with its identity. -/
inductive DN where
  | text (i : Nat) (s : Str)
  | com (i : Nat) (s : Str)
  | el (i : Nat) (tag : Str) (as : List (Str × Str)) (cs : List DN)
deriving Repr

/-- The identity of a node. -/
def DN.id : DN → Nat
  | .text i _ => i
  | .com i _ => i
  | .el i _ _ _ => i

mutual
/-- A node without its identity. -/
def er : DN → D
  | .text _ s => .text s
  | .com _ s => .comment s
  | .el _ t as cs => .element .html t as [] (erL cs)
/-- `er` for a list. -/
def erL : List DN → List D
  | [] => []
  | x :: xs => er x :: erL xs
end

mutual
/-- The identities in a node. -/
def idsT : DN → List Nat
  | .text i _ => [i]
  | .com i _ => [i]
  | .el i _ _ cs => i :: idsF cs
/-- `idsT` for a list. -/
def idsF : List DN → List Nat
  | [] => []
  | x :: xs => idsT x ++ idsF xs
end

mutual
/-- Whether two nodes differ at most in their identities. -/
def same : DN → DN → Bool
  | .text _ s, .text _ s' => decide (s = s')
  | .com _ s, .com _ s' => decide (s = s')
  | .el _ t as cs, .el _ t' as' cs' => decide (t = t') && decide (as = as') && sameL cs cs'
  | _, _ => false
/-- `same` for lists. -/
def sameL : List DN → List DN → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameL xs ys
  | _, _ => false
end

mutual
/-- New identities, from `n`, for the nodes of a tree. -/
def numT (n : Nat) : DN → DN × Nat
  | .text _ s => (.text n s, n + 1)
  | .com _ s => (.com n s, n + 1)
  | .el _ t as cs => (.el n t as (numF (n + 1) cs).1, (numF (n + 1) cs).2)
/-- `numT` for a list. -/
def numF (n : Nat) : List DN → List DN × Nat
  | [] => ([], n)
  | x :: xs => ((numT n x).1 :: (numF (numT n x).2 xs).1, (numF (numT n x).2 xs).2)
end

mutual
/-- The nodes that a markup gives: it has no empty Text node, and its comments are left out. -/
def markT : DN → List DN
  | .text i s => if s = [] then [] else [.text i s]
  | .com _ _ => []
  | .el i t as cs => [.el i t as (markF cs)]
/-- `markT` for a list. -/
def markF : List DN → List DN
  | [] => []
  | x :: xs => markT x ++ markF xs
end

/-- An operation on the nodes of the document, which it names by identity: set the data of a Text node, set the
    attributes of an element, remove nodes, insert nodes before or after a node; or append nodes to
    `document.head` (sec-instantiatehead step 2). -/
inductive Op where
  | text (i : Nat) (s : Str)
  | attrs (i : Nat) (as : List (Str × Str))
  | del (X : List Nat)
  | before (i : Nat) (F : List DN)
  | after (i : Nat) (F : List DN)
  | append (F : List DN)
deriving Repr

/-- The nodes that an operation names. -/
def Op.touch : Op → List Nat
  | .text i _ => [i]
  | .attrs i _ => [i]
  | .del X => X
  | .before i _ => [i]
  | .after i _ => [i]
  | .append _ => []

/-- The data of the Text node `i` after an operation. -/
def Op.data : Op → Nat → Str → Str
  | .text j s', i, s => if i = j then s' else s
  | _, _, s => s

/-- The attributes of the element `i` after an operation. -/
def Op.ats : Op → Nat → List (Str × Str) → List (Str × Str)
  | .attrs j as', i, as => if i = j then as' else as
  | _, _, as => as

/-- What is at the place of the node `x` with the identity `i` after an operation. -/
def Op.at_ (op : Op) (i : Nat) (x : DN) : List DN :=
  match op with
  | .del X => if i ∈ X then [] else [x]
  | .before j F => if i = j then F ++ [x] else [x]
  | .after j F => if i = j then x :: F else [x]
  | _ => [x]

mutual
/-- What an operation makes of a node, wherever it is in the document. -/
def homT (op : Op) : DN → List DN
  | .text i s => op.at_ i (.text i (op.data i s))
  | .com i s => op.at_ i (.com i s)
  | .el i t as cs => op.at_ i (.el i t (op.ats i as) (homF op cs))
/-- `homT` for a list. -/
def homF (op : Op) : List DN → List DN
  | [] => []
  | x :: xs => homT op x ++ homF op xs
end

/-- The nodes that an operation appends to `document.head`. -/
def Op.tail : Op → List DN
  | .append F => F
  | _ => []

/-- The document: the children of `document.head` other than the `title` element, those of the target, and the
    `title` element of the document (its identity and its text), if there is one. -/
structure Doc where
  head : List DN
  target : List DN
  title : Option (Nat × Str) := none
deriving Repr

/-- One operation on the document. -/
def Doc.op (P : Doc) (op : Op) : Doc :=
  { P with head := homF op P.head ++ op.tail, target := homF op P.target }

/-- Operations on the document, in order. -/
def Doc.ops (P : Doc) (l : List Op) : Doc := l.foldl Doc.op P

/-! ## Values on the client -/

/-- The values of the expressions on the client: a JavaScript value, the keys of the branches of a block, and the
    nodes of the markup of an `{@html}` tag. -/
structure Env where
  val : Ex → Val
  sel : Ex → List Nat
  html : Ex → List DN

/-- The String that an expression tag contributes (svelte-head.title.nullish): the empty one for undefined and null. -/
def tagText (v : Val) : Str := v.orEmpty.toStr.toList

/-- The text of a text run or of a title element (sec-svelte-head-title). -/
def textOf (E : Env) : List Part → Str
  | [] => []
  | .txt s :: ps => s ++ textOf E ps
  | .tag e :: ps => tagText (E.val e) ++ textOf E ps

/-- An attribute with a value: undefined and null leave it out. -/
def attrOf (n : Str) (v : Val) : List (Str × Str) := if v.nullish then [] else [(n, v.toStr.toList)]

/-- The attributes of an element. -/
def attrsOf (E : Env) : List (Str × Arg) → List (Str × Str)
  | [] => []
  | (n, .lit s) :: as => (n, s) :: attrsOf E as
  | (n, .ex e) :: as => attrOf n (E.val e) ++ attrsOf E as

/-- The keys of a block; each is there once (each_key_duplicate). -/
def keys (E : Env) (e : Ex) : List Nat := (E.sel e).eraseDups

/-! ## Hydration markers -/

/-- Before a text run. -/
def tO : Str := ['t']
/-- Around a block, and before each branch. -/
def bO : Str := ['[']
def bC : Str := [']']
def brO : Str := [',']
/-- Around a component. -/
def cO : Str := ['(']
def cC : Str := [')']
/-- Around an `{@html}` value. -/
def hO : Str := ['h']
def hC : Str := ['/', 'h']
/-- Around the head content of the component `h`. -/
def sO (h : Str) : Str := '#' :: h
def sC : Str := ['/', '#']

/-! ## What a template renders -/

/-- The output of a part of a template: the nodes at its position; the content of each `svelte:head` element, with
    the identity of its component; and the title texts; both in the order in which the elements are instantiated or rendered
    (sec-svelte-head-order). -/
structure Out where
  here : List D := []
  heads : List (Str × List D) := []
  titles : List Str := []

/-- One output after another. -/
def Out.add (a b : Out) : Out := ⟨a.here ++ b.here, a.heads ++ b.heads, a.titles ++ b.titles⟩

/-- An output between the markers `o` and `c`. -/
def Out.between (a : Out) (o c : Str) : Out := { a with here := .comment o :: a.here ++ [.comment c] }

/-- The output of a branch. -/
def Out.branch (a : Out) : Out := { a with here := .comment brO :: a.here }

/-- The output of a `svelte:head` element: nothing at its position. -/
def Out.asHead (a : Out) (h : Str) : Out := ⟨[], (h, a.here) :: a.heads, a.titles⟩

/-- The outputs for each key, in order. -/
def outKeys (f : Nat → Out) : List Nat → Out
  | [] => {}
  | k :: ks => (f k).branch.add (outKeys f ks)

/-- The titles of the title elements of a fragment. -/
def outTitles (E : Env) : List Node → List Str
  | [] => []
  | .title p :: ns => textOf E p :: outTitles E ns
  | _ :: ns => outTitles E ns

mutual
/-- What the client shows for a node other than a title element or a `svelte:head` element, for given values: a text run is a
    Text node, also when it is empty. The title elements of a fragment come after its other nodes. -/
def outN (E : Env) : Node → Out
  | .text p => { here := [.comment tO, .text (textOf E p)] }
  | .el tag ats cs => { outL E cs with here := [.element .html tag (attrsOf E ats) [] (outL E cs).here] }
  | .html e => { here := .comment hO :: erL (markF (E.html e)) ++ [.comment hC] }
  | .title _ => {}
  | .block e body => (outKeys (fun k => (outL E (body k)).add { titles := outTitles E (body k) }) (keys E e)).between bO bC
  | .comp h body => ((outH E h body).add (outL E body)).between cO cC
  | .head _ => {}
  | .glob _ _ => {}
/-- `outN` for a list. -/
def outL (E : Env) : List Node → Out
  | [] => {}
  | n :: ns => (outN E n).add (outL E ns)
/-- The output of the `svelte:head` elements of the template of the component `h`. -/
def outH (E : Env) (h : Str) : List Node → Out
  | [] => {}
  | .head content :: ns =>
    (((outL E content).add { titles := outTitles E content }).asHead h).add (outH E h ns)
  | _ :: ns => outH E h ns
end

/-- The output of a fragment: its title elements after its other nodes. -/
def outF (E : Env) (ns : List Node) : Out := (outL E ns).add { titles := outTitles E ns }

mutual
/-- A node without empty Text nodes, which HTML cannot express. -/
def pruneT : D → List D
  | .text s => if s = [] then [] else [.text s]
  | .comment s => [.comment s]
  | .element ns t as ls cs => [.element ns t as ls (pruneL cs)]
  | .raw r => [.raw r]
/-- `pruneT` for a list. -/
def pruneL : List D → List D
  | [] => []
  | x :: xs => pruneT x ++ pruneL xs
end

/-! ## The server -/

/-- The state of a render: that of the user code (`o`), the title, and the texts of the title elements that were
    rendered, in order (`hist`: instrumentation, which nothing reads). -/
structure SSt (σ : Type) where
  o : σ
  title : Option Str := none
  hist : List Str := []

/-- A computation on the server: it may throw a value, and it keeps the state also then. -/
abbrev Run (σ α : Type) := SSt σ → Except Val α × SSt σ

/-- The oracle for the expressions: each evaluation may change the state of the user code and throw. -/
structure Orc (σ : Type) where
  val : Ex → σ → Except Val Val × σ
  sel : Ex → σ → Except Val (List Nat) × σ
  html : Ex → σ → Except Val (List DN) × σ

section server
variable {σ α β : Type}

/-- The computation that only gives a value. -/
def ret (a : α) : Run σ α := fun s => (.ok a, s)

/-- One computation after another; an exception skips the second. -/
def andThen (m : Run σ α) (f : α → Run σ β) : Run σ β := fun s =>
  match m s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')

/-- The evaluation of an expression. -/
def ask (f : σ → Except Val α × σ) : Run σ α := fun s => ((f s.o).1, { s with o := (f s.o).2 })

/-- What the server outputs: the nodes at the position and the head content of the `svelte:head` elements. -/
structure SOut where
  here : List D := []
  heads : List (Str × List D) := []

/-- One output after another. -/
def SOut.add (a b : SOut) : SOut := ⟨a.here ++ b.here, a.heads ++ b.heads⟩

variable (O : Orc σ)

/-- The text of a text run or of a title element (sec-ssr-construct-output, svelte-head.title.server). -/
def srvText : List Part → Run σ Str
  | [] => ret []
  | .txt s :: ps => andThen (srvText ps) fun r => ret (s ++ r)
  | .tag e :: ps => andThen (ask (O.val e)) fun v => andThen (srvText ps) fun r => ret (tagText v ++ r)

/-- The attributes of an element, in order. -/
def srvAttrs : List (Str × Arg) → Run σ (List (Str × Str))
  | [] => ret []
  | (n, .lit s) :: as => andThen (srvAttrs as) fun r => ret ((n, s) :: r)
  | (n, .ex e) :: as => andThen (ask (O.val e)) fun v => andThen (srvAttrs as) fun r => ret (attrOf n v ++ r)

/-- A title element with the text `t`: it replaces the title of the render (svelte-head.title.server). -/
def setTitle (t : Str) : Run σ Unit := fun s => (.ok (), { s with title := some t, hist := s.hist ++ [t] })

/-- The title elements of a fragment, after its other nodes (sec-svelte-head-title-server). -/
def srvTitles : List Node → Run σ Unit
  | [] => ret ()
  | .title p :: ns => andThen (srvText O p) fun t => andThen (setTitle t) fun _ => srvTitles ns
  | _ :: ns => srvTitles ns

/-- The branches for the keys, in order. -/
def srvKeys (f : Nat → Run σ SOut) : List Nat → Run σ SOut
  | [] => ret {}
  | k :: ks => andThen (f k) fun a => andThen (srvKeys f ks) fun b =>
    ret (SOut.add { a with here := .comment brO :: a.here } b)

mutual
/-- The server output of a node (sec-ssr-construct-output). A `svelte:window`, `svelte:document` or `svelte:body` element
    outputs nothing, and nothing of it is evaluated (svelte-window.server, svelte-document.server, svelte-body.server); a component
    renders its `svelte:head` first (sec-svelte-head-order). -/
def srvN : Node → Run σ SOut
  | .text p => andThen (srvText O p) fun t =>
    ret { here := .comment tO :: (if t = [] then [] else [.text t]) }
  | .el tag ats cs => andThen (srvAttrs O ats) fun as => andThen (srvL cs) fun o =>
    ret { o with here := [.element .html tag as [] o.here] }
  | .html e => andThen (ask (O.html e)) fun f => ret { here := .comment hO :: erL (markF f) ++ [.comment hC] }
  | .title _ => ret {}
  | .block e body => andThen (ask (O.sel e)) fun ks =>
    andThen (srvKeys (fun k => andThen (srvL (body k)) fun o => andThen (srvTitles O (body k)) fun _ => ret o) ks.eraseDups) fun o =>
      ret { o with here := .comment bO :: o.here ++ [.comment bC] }
  | .comp h body => andThen (srvH h body) fun a => andThen (srvL body) fun b =>
    ret { here := .comment cO :: b.here ++ [.comment cC], heads := a.heads ++ b.heads }
  | .head _ => ret {}
  | .glob _ _ => ret {}
/-- `srvN` for a list. -/
def srvL : List Node → Run σ SOut
  | [] => ret {}
  | n :: ns => andThen (srvN n) fun a => andThen (srvL ns) fun b => ret (a.add b)
/-- The `svelte:head` elements of the template of the component `h`. -/
def srvH (h : Str) : List Node → Run σ SOut
  | [] => ret {}
  | .head content :: ns =>
    andThen (srvL content) fun a => andThen (srvTitles O content) fun _ => andThen (srvH h ns) fun b =>
      ret { heads := (h, a.here) :: a.heads ++ b.heads }
  | _ :: ns => srvH h ns
end

/-- The head content of a component in the server output, between its markers. -/
def headBlock (b : Str × List D) : List D := .comment (sO b.1) :: b.2 ++ [.comment sC]

/-- The `title` element of the server output (svelte-head.title.server). -/
def titleHtml (t : Str) : Str := "<title>".toList ++ escText t ++ "</title>".toList

/-- The result of `render`: the nodes and the title, and the `body` and `head` Strings (sec-ssr). -/
structure Res where
  out : SOut
  title : Option Str
  body : Str
  head : Str

/-- `render` (sec-ssr) of the component `h` with the template `body`: the head is the content of the `svelte:head` elements, then the
    title element. -/
def render (h : Str) (body : List Node) (o : σ) : Except Val Res × SSt σ :=
  match srvN O (.comp h body) { o := o } with
  | (.ok r, s) => (.ok ⟨r, s.title, serList r.here,
      serList (r.heads.flatMap headBlock) ++ (match s.title with | some t => titleHtml t | none => [])⟩, s)
  | (.error e, s) => (.error e, s)

end server

/-- The oracle that answers with the values of an environment and has no state. -/
def Env.orc (E : Env) : Orc Unit := ⟨fun e s => (.ok (E.val e), s), fun e s => (.ok (E.sel e), s), fun e s => (.ok (E.html e), s)⟩

/-! ## Instances -/

/-- What an instance is, with the identities of its nodes and what its effects wrote last. A text run has its marker and its
    Text node; an `{@html}` tag its markers and its nodes; a title element its text, and whether its effect has to assign it; a
    `svelte:window`, `svelte:document` or `svelte:body` element its listeners and bindings; a block its markers; a branch its marker and its key;
    a component its markers. `seg` is the content of a `svelte:head` element, with the comment that ends it. -/
inductive Kind where
  | text (o i : Nat) (p : List Part) (s : Str)
  | el (i : Nat) (tag : Str) (ats : List (Str × Arg)) (as : List (Str × Str))
  | html (o c : Nat) (e : Ex) (f : List DN)
  | title (p : List Part) (s : Str) (due : Bool)
  | glob (g : Glob) (its : List (Str × Ex)) (vs : List Val)
  | block (o c : Nat) (e : Ex) (body : Nat → List Node)
  | branch (a k : Nat)
  | comp (o c : Nat)
  | seg (h : Str) (c : Nat)

/-- An instance, with the instances in it. The `svelte:head` content of a component is the first of its instances. -/
inductive Inst where
  | mk (k : Kind) (cs : List Inst)

/-- The key of a branch. -/
def Inst.key : Inst → Option Nat
  | .mk (.branch _ k) _ => some k
  | _ => none

/-- The nodes at the position of an instance, when `ds` are those of the instances in it. -/
def Kind.wrap (ds : List DN) : Kind → List DN
  | .text o i _ s => [.com o tO, .text i s]
  | .el i tag _ as => [.el i tag as ds]
  | .html o c _ f => .com o hO :: f ++ [.com c hC]
  | .title .. => []
  | .glob .. => []
  | .block o c _ _ => .com o bO :: ds ++ [.com c bC]
  | .branch a _ => .com a brO :: ds
  | .comp o c => .com o cO :: ds ++ [.com c cC]
  | .seg _ _ => []

/-- The identity of the comment that ends the content of a `svelte:head` element, and the nodes of the content with that comment. -/
abbrev Seg := Nat × List DN

/-- The content of an instance in `document.head`, for a `svelte:head` element. -/
def Kind.sgs (ds : List DN) : Kind → List Seg
  | .seg _ c => [(c, ds ++ [.com c sC])]
  | _ => []

/-- The identities of an instance without those of the instances in it. -/
def Kind.ids : Kind → List Nat
  | .text o i _ _ => [o, i]
  | .el i .. => [i]
  | .html o c _ f => o :: c :: idsF f
  | .title .. => []
  | .glob .. => []
  | .block o c .. => [o, c]
  | .branch a _ => [a]
  | .comp o c => [o, c]
  | .seg _ c => [c]

mutual
/-- The nodes of an instance at its position. -/
def shape : Inst → List DN
  | .mk k cs => k.wrap (shapeL cs)
/-- `shape` for a list. -/
def shapeL : List Inst → List DN
  | [] => []
  | i :: is => shape i ++ shapeL is
end

mutual
/-- The contents of the `svelte:head` elements of an instance, in the order of their instantiation. -/
def segs : Inst → List Seg
  | .mk k cs => k.sgs (shapeL cs) ++ segsL cs
/-- `segs` for a list. -/
def segsL : List Inst → List Seg
  | [] => []
  | i :: is => segs i ++ segsL is
end

mutual
/-- The identities of an instance. -/
def ids : Inst → List Nat
  | .mk k cs => k.ids ++ idsL cs
/-- `ids` for a list. -/
def idsL : List Inst → List Nat
  | [] => []
  | i :: is => ids i ++ idsL is
end

/-! ## Creation -/

/-- The instances of the title elements of a fragment: their effects have to run. -/
def mkTitles (E : Env) : List Node → List Inst
  | [] => []
  | .title p :: ns => .mk (.title p (textOf E p) true) [] :: mkTitles E ns
  | _ :: ns => mkTitles E ns

/-- A branch for each key, in order. -/
def mkKeys (f : Nat → Nat → List Inst × Nat) : List Nat → Nat → List Inst × Nat
  | [], n => ([], n)
  | k :: ks, n =>
    let r := f k (n + 1)
    let s := mkKeys f ks r.2
    (.mk (.branch n k) r.1 :: s.1, s.2)

mutual
/-- Instantiates a node on the client (sec-instantiatefragment), with new nodes from the identity `n`. -/
def mkN (E : Env) : Node → Nat → List Inst × Nat
  | .text p, n => ([.mk (.text n (n + 1) p (textOf E p)) []], n + 2)
  | .el tag ats cs, n =>
    let r := mkL E cs (n + 1)
    ([.mk (.el n tag ats (attrsOf E ats)) r.1], r.2)
  | .html e, n =>
    let r := numF (n + 2) (markF (E.html e))
    ([.mk (.html n (n + 1) e r.1) []], r.2)
  | .title _, n => ([], n)
  | .block e body, n =>
    let r := mkKeys (fun k m => ((mkL E (body k) m).1 ++ mkTitles E (body k), (mkL E (body k) m).2)) (keys E e) (n + 2)
    ([.mk (.block n (n + 1) e body) r.1], r.2)
  | .comp h body, n =>
    let r := mkH E h body (n + 2)
    let s := mkL E body r.2
    ([.mk (.comp n (n + 1)) (r.1 ++ s.1)], s.2)
  | .head _, n => ([], n)
  | .glob g its, n => ([.mk (.glob g its (its.map fun x => E.val x.2)) []], n)
/-- `mkN` for a list. -/
def mkL (E : Env) : List Node → Nat → List Inst × Nat
  | [], n => ([], n)
  | x :: xs, n =>
    let r := mkN E x n
    let s := mkL E xs r.2
    (r.1 ++ s.1, s.2)
/-- The `svelte:head` elements of the template of the component `h` (sec-instantiatehead). -/
def mkH (E : Env) (h : Str) : List Node → Nat → List Inst × Nat
  | [], n => ([], n)
  | .head content :: ns, n =>
    let r := mkL E content (n + 1)
    let s := mkH E h ns r.2
    (.mk (.seg h n) (r.1 ++ mkTitles E content) :: s.1, s.2)
  | _ :: ns, n => mkH E h ns n
end

/-- A fragment: its title elements after its other nodes. -/
def mkF (E : Env) (ns : List Node) (n : Nat) : List Inst × Nat := ((mkL E ns n).1 ++ mkTitles E ns, (mkL E ns n).2)

/-- The contents of new `svelte:head` elements are appended to `document.head`. -/
def appends (S : List Seg) : List Op := S.map fun g => .append g.2

/-! ## Updates -/

/-- The first branch with each key, in the order of the keys. -/
def pick (ks : List Nat) (bs : List Inst) : List Inst := ks.flatMap fun k => (bs.find? fun b => b.key = some k).toList

/-- The keys of branches. -/
def keysOf (bs : List Inst) : List Nat := bs.filterMap Inst.key

/-- What a kind records for new values; the nodes of an `{@html}` tag are not numbered, and a title element has to be assigned
    if its text changes. -/
def Kind.now (E : Env) : Kind → Kind
  | .text o i p _ => .text o i p (textOf E p)
  | .el i tag ats _ => .el i tag ats (attrsOf E ats)
  | .html o c e _ => .html o c e (markF (E.html e))
  | .title p s _ => .title p (textOf E p) (!decide (s = textOf E p))
  | .glob g its _ => .glob g its (its.map fun x => E.val x.2)
  | k => k

/-- The effects of an instance itself, without its branches: each writes only what differs. -/
def Kind.upd (E : Env) (n : Nat) (k : Kind) : Kind × List Op × Nat :=
  match k with
  | .text o i p s => (.text o i p (textOf E p), if s = textOf E p then [] else [.text i (textOf E p)], n)
  | .el i tag ats as => (.el i tag ats (attrsOf E ats), if as = attrsOf E ats then [] else [.attrs i (attrsOf E ats)], n)
  | .html o c e f =>
    if sameL f (markF (E.html e)) = true then (.html o c e f, [], n)
    else (.html o c e (numF n (markF (E.html e))).1, [.del (idsF f), .before c (numF n (markF (E.html e))).1],
      (numF n (markF (E.html e))).2)
  | k => (k.now E, [], n)

/-- The effect of a block whose markers end with `c`, when the keys `ks` are not those of its branches `bs`: the branches whose
    key is gone are destroyed, their nodes and those of their `svelte:head` elements are removed (sec-destroyeffect); there are new
    ones for the new keys; and the nodes of all are in the order of the keys (those that stay are taken out and put
    back, which leaves the same nodes at the same places as fewer moves would). -/
def place (E : Env) (c : Nat) (body : Nat → List Node) (ks : List Nat) (bs : List Inst) (n : Nat) : List Inst × List Op × Nat :=
  let m := mkKeys (fun k => mkF E (body k)) (ks.filter fun k => !decide (k ∈ keysOf bs)) n
  let all := pick ks (bs ++ m.1)
  let dead := bs.filter fun b => !decide (b.key ∈ ks.map some)
  (all, .del (idsF (shapeL bs) ++ (segsL dead).flatMap fun g => idsF g.2) :: .before c (shapeL all) :: appends (segsL m.1), m.2)

mutual
/-- Runs the effects of an instance for new values (sec-flush): the instances in it first. -/
def updI (E : Env) : Inst → Nat → Inst × List Op × Nat
  | .mk k cs, n =>
    match k with
    | .block o c e body =>
      let r := updK E (keys E e) cs n
      if keys E e = keysOf cs then (.mk (.block o c e body) r.1, r.2)
      else
        let q := place E c body (keys E e) r.1 r.2.2
        (.mk (.block o c e body) q.1, r.2.1 ++ q.2.1, q.2.2)
    | k =>
      let r := updL E cs n
      let q := k.upd E r.2.2
      (.mk q.1 r.1, r.2.1 ++ q.2.1, q.2.2)
/-- `updI` for a list. -/
def updL (E : Env) : List Inst → Nat → List Inst × List Op × Nat
  | [], n => ([], [], n)
  | i :: is, n =>
    let r := updI E i n
    let s := updL E is r.2.2
    (r.1 :: s.1, r.2.1 ++ s.2.1, s.2.2)
/-- `updI` for the branches whose key is in `ks`; the effects of the others do not run. -/
def updK (E : Env) (ks : List Nat) : List Inst → Nat → List Inst × List Op × Nat
  | [], n => ([], [], n)
  | i :: is, n =>
    if i.key ∈ ks.map some then
      let r := updI E i n
      let s := updK E ks is r.2.2
      (r.1 :: s.1, r.2.1 ++ s.2.1, s.2.2)
    else
      let s := updK E ks is n
      (i :: s.1, s.2)
end

/-! ## Hydration -/

/-- The nodes before the first comment `m`, its identity, and the nodes after it. -/
def findM (m : Str) : List DN → Option (List DN × Nat × List DN)
  | [] => none
  | x :: xs =>
    match x with
    | .com i s => if s = m then some ([], i, xs) else (findM m xs).map fun r => (x :: r.1, r.2)
    | _ => (findM m xs).map fun r => (x :: r.1, r.2)

/-- What a claim gives: the instances, the nodes after the cursor, the operations, the children of `document.head` without the
    markers of the head content that has been claimed, and the next identity. -/
structure Cl where
  is : List Inst
  cur : List DN
  ops : List Op
  hd : List DN
  n : Nat

/-- The branches for the keys, each after its marker. -/
def claimKeys (f : Nat → List DN → List DN → Nat → Option Cl) : List Nat → List DN → List DN → Nat → Option Cl
  | [], cur, hd, n => some ⟨[], cur, [], hd, n⟩
  | k :: ks, .com a s :: cur, hd, n =>
    if s = brO then
      (f k cur hd n).bind fun r => (claimKeys f ks r.cur r.hd r.n).map fun q =>
        ⟨.mk (.branch a k) r.is :: q.is, q.cur, r.ops ++ q.ops, q.hd, q.n⟩
    else none
  | _ :: _, _, _, _ => none

/-- New branches for the keys, in order (`claimKeys` where the client creates nodes). -/
def newKeys (f : Nat → List DN → Nat → Option Cl) : List Nat → List DN → Nat → Option Cl
  | [], hd, n => some ⟨[], [], [], hd, n⟩
  | k :: ks, hd, n =>
    (f k hd (n + 1)).bind fun r => (newKeys f ks r.hd r.n).map fun q => ⟨.mk (.branch n k) r.is :: q.is, [], r.ops ++ q.ops, q.hd, q.n⟩

/-- The node at the cursor has to be the comment `m`. -/
def endsWith (m : Str) (r : Cl) (f : Nat → List DN → Cl) : Option Cl :=
  match r.cur with
  | .com c s :: cur => if s = m then some (f c cur) else none
  | _ => none

mutual
/-- Instantiates a node over the server-rendered nodes from the cursor `cur` (sec-hydrateroot); `hd` are the children of
    `document.head`. None is a hydration mismatch (sec-hydration-mismatch). -/
def claimN (E : Env) : Node → List DN → List DN → Nat → Option Cl
  | .text p, cur, hd, n =>
    match cur with
    | .com o s :: cur =>
      if s = tO then
        match cur with
        | .text i s :: cur => some ⟨[.mk (.text o i p (textOf E p)) []], cur, if s = textOf E p then [] else [.text i (textOf E p)], hd, n⟩
        | cur => some ⟨[.mk (.text o n p (textOf E p)) []], cur, [.after o [.text n (textOf E p)]], hd, n + 1⟩
      else none
    | _ => none
  | .el tag ats cs, cur, hd, n =>
    match cur with
    | .el i t as ks :: cur =>
      if t = tag then
        (claimL E cs ks hd n).bind fun r =>
          match r.cur with
          | [] => some ⟨[.mk (.el i tag ats (attrsOf E ats)) r.is], cur,
              (if as = attrsOf E ats then [] else [.attrs i (attrsOf E ats)]) ++ r.ops, r.hd, r.n⟩
          | _ => none
      else none
    | _ => none
  | .html e, cur, hd, n =>
    match cur with
    | .com o s :: cur => if s = hO then (findM hC cur).map fun r => ⟨[.mk (.html o r.2.1 e r.1) []], r.2.2, [], hd, n⟩ else none
    | _ => none
  | .title _, cur, hd, n => some ⟨[], cur, [], hd, n⟩
  | .block e body, cur, hd, n =>
    match cur with
    | .com o s :: cur =>
      if s = bO then
        (claimKeys (fun k cur hd n => (claimL E (body k) cur hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) })
          (keys E e) cur hd n).bind fun r => endsWith bC r fun c cur => { r with is := [.mk (.block o c e body) r.is], cur := cur }
      else none
    | _ => none
  | .comp h body, cur, hd, n =>
    match cur with
    | .com o s :: cur =>
      if s = cO then
        (claimH E h body hd n).bind fun a => (claimL E body cur a.hd a.n).bind fun b =>
          endsWith cC b fun c cur => ⟨[.mk (.comp o c) (a.is ++ b.is)], cur, a.ops ++ b.ops, b.hd, b.n⟩
      else none
    | _ => none
  | .head _, cur, hd, n => some ⟨[], cur, [], hd, n⟩
  | .glob g its, cur, hd, n => some ⟨[.mk (.glob g its (its.map fun x => E.val x.2)) []], cur, [], hd, n⟩
/-- `claimN` for a list. -/
def claimL (E : Env) : List Node → List DN → List DN → Nat → Option Cl
  | [], cur, hd, n => some ⟨[], cur, [], hd, n⟩
  | x :: xs, cur, hd, n =>
    (claimN E x cur hd n).bind fun a => (claimL E xs a.cur a.hd a.n).map fun b =>
      ⟨a.is ++ b.is, b.cur, a.ops ++ b.ops, b.hd, b.n⟩
/-- Instantiates a node with new nodes while hydrating: in head content that is not in `document.head`. The components in it still
    look for their own head content. The new nodes are not in the document yet. -/
def newN (E : Env) : Node → List DN → Nat → Option Cl
  | .text p, hd, n => some ⟨[.mk (.text n (n + 1) p (textOf E p)) []], [], [], hd, n + 2⟩
  | .el tag ats cs, hd, n => (newL E cs hd (n + 1)).map fun r => ⟨[.mk (.el n tag ats (attrsOf E ats)) r.is], [], r.ops, r.hd, r.n⟩
  | .html e, hd, n => some ⟨[.mk (.html n (n + 1) e (numF (n + 2) (markF (E.html e))).1) []], [], [], hd, (numF (n + 2) (markF (E.html e))).2⟩
  | .title _, hd, n => some ⟨[], [], [], hd, n⟩
  | .block e body, hd, n =>
    (newKeys (fun k hd n => (newL E (body k) hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) }) (keys E e) hd (n + 2)).map
      fun r => ⟨[.mk (.block n (n + 1) e body) r.is], [], r.ops, r.hd, r.n⟩
  | .comp h body, hd, n =>
    (claimH E h body hd (n + 2)).bind fun a => (newL E body a.hd a.n).map fun b =>
      ⟨[.mk (.comp n (n + 1)) (a.is ++ b.is)], [], a.ops ++ b.ops, b.hd, b.n⟩
  | .head _, hd, n => some ⟨[], [], [], hd, n⟩
  | .glob g its, hd, n => some ⟨[.mk (.glob g its (its.map fun x => E.val x.2)) []], [], [], hd, n⟩
/-- `newN` for a list. -/
def newL (E : Env) : List Node → List DN → Nat → Option Cl
  | [], hd, n => some ⟨[], [], [], hd, n⟩
  | x :: xs, hd, n =>
    (newN E x hd n).bind fun a => (newL E xs a.hd a.n).map fun b => ⟨a.is ++ b.is, [], a.ops ++ b.ops, b.hd, b.n⟩
/-- The `svelte:head` elements of the template of the component `h` (sec-svelte-head-hydration): the content claims the nodes that
    follow the first marker of `h` in `document.head`, and the marker is removed, so that the next instance of the component
    finds its own content; without such a marker the content is created and appended (sec-instantiatehead). -/
def claimH (E : Env) (h : Str) : List Node → List DN → Nat → Option Cl
  | [], hd, n => some ⟨[], [], [], hd, n⟩
  | .head content :: ns, hd, n =>
    match findM (sO h) hd with
    | some (x, m, y) =>
      (claimL E content y (x ++ y) n).bind fun r =>
        (endsWith sC r fun c _ => { r with is := [.mk (.seg h c) (r.is ++ mkTitles E content)], ops := .del [m] :: r.ops }).bind fun a =>
          (claimH E h ns a.hd a.n).map fun b => ⟨a.is ++ b.is, [], a.ops ++ b.ops, b.hd, b.n⟩
    | none =>
      (newL E content hd (n + 1)).bind fun r => (claimH E h ns r.hd r.n).map fun b =>
        ⟨.mk (.seg h n) (r.is ++ mkTitles E content) :: b.is, [], .append (shapeL r.is ++ [.com n sC]) :: r.ops ++ b.ops, b.hd, b.n⟩
  | _ :: ns, hd, n => claimH E h ns hd n
end

/-! ## The page -/

mutual
/-- The texts that the effects of title elements have to assign, in the order of the instances. -/
def dues : Inst → List Str
  | .mk k cs => (match k with | .title _ s true => [s] | _ => []) ++ duesL cs
/-- `dues` for a list. -/
def duesL : List Inst → List Str
  | [] => []
  | i :: is => dues i ++ duesL is
end

/-- A page with an instance: the document, the next identity, and whether a hydration warning was emitted. -/
structure World where
  doc : Doc
  inst : List Inst
  next : Nat
  warned : Bool := false

/-- `document.title = s` (HTML): the text of the `title` element, which is created if there is none. -/
def World.setTitle (W : World) (s : Str) : World :=
  match W.doc.title with
  | some (i, _) => { W with doc := { W.doc with title := some (i, s) } }
  | none => { W with doc := { W.doc with title := some (W.next, s) }, next := W.next + 1 }

/-- The effects of the title elements that have to run (sec-instantiatetitleelement). -/
def World.runTitles (W : World) : World := (duesL W.inst).foldl World.setTitle W

/-- `mount` (sec-mount) into the document `P`, and the flush that follows. -/
def mount (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) : World :=
  let r := mkN E (.comp h body) n
  let P' := P.ops (appends (segsL r.1))
  World.runTitles ⟨{ P' with target := P'.target ++ shapeL r.1 }, r.1, r.2, false⟩

/-- `hydrate` (sec-hydrate) over the document `P`, and the flush that follows. The target has to contain the marker of a component; if
    the nodes are not those that the client expects, hydration emits a warning, empties the target and mounts
    (api.hydrate.mismatch-recover). -/
def hydrate (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) : World :=
  match (findM cO P.target).bind fun r => claimN E (.comp h body) (.com r.2.1 cO :: r.2.2) P.head n with
  | some q => World.runTitles ⟨P.ops q.ops, q.is, q.n, false⟩
  | none => { mount E h body { P with target := [] } n with warned := true }

/-- A flush in which the expressions have the values of `E`. -/
def World.update (E : Env) (W : World) : World :=
  let r := updL E W.inst W.next
  World.runTitles { W with doc := W.doc.ops r.2.1, inst := r.1, next := r.2.2 }

/-- `unmount` (sec-unmount): the nodes of the instance and those of its `svelte:head` elements are removed. -/
def World.unmount (W : World) : World :=
  { W with doc := W.doc.op (.del (idsL W.inst)), inst := [] }

/-! ## Templates without the elements that render nothing -/

mutual
/-- A node without the `svelte:window`, `svelte:document` and `svelte:body` elements in it, at any depth (none for such an element). -/
def dropN : Node → List Node
  | .el tag ats cs => [.el tag ats (dropL cs)]
  | .block e body => [.block e fun k => dropL (body k)]
  | .comp h body => [.comp h (dropL body)]
  | .head content => [.head (dropL content)]
  | .glob _ _ => []
  | n => [n]
/-- `dropN` for a list. -/
def dropL : List Node → List Node
  | [] => []
  | n :: ns => dropN n ++ dropL ns
end

end SvelteSSR.Pkg16SpecialElements07
