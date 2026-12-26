/-
  Annex D.12 (SvelteElements), work package 22-custom-renderers-08: the renderer as an object with properties
  (sec-renderer-objects, renderer.interface.operations).

  A renderer object is a function from property names to methods, or `undefined`. `execO` runs a program of the
  implementation (`XProg`, `RendererExt.lean`) against such an object: each call reads the property with the name of
  the method, calls it with the arguments in the order of the table of sec-renderer-objects, and uses what the call
  returns. A call of a property that is undefined fails, as in JavaScript (`stuck`). The run also gives the names
  of the properties that were read, in order.

  * `reads_listed`: for every object, only the methods of the table are read, and a program without a connection
    reads neither `embed` nor `host`.
  * `unlisted_irrelevant`: two objects that agree on the properties of the table give the same run, whatever their
    other properties are.
  * `object_run`: the object of a renderer that has none of `embed` and `host` runs a program without a connection
    exactly as the renderer does (`execX`), so nothing fails and all the theorems on programs apply.
  * `content_no_connect`, `usable`: the programs that mount, update and unmount content of one renderer make no
    connection, and on the object of every lawful renderer without `embed` and `host` they show the trees of the
    reference.
-/
import SvelteElements.Pkg18SsrHydration06Doc
import SvelteElements.RendererExtBoundary

namespace SvelteElements.Pkg22CustomRenderers08.Object

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Objects -/

/-- An argument of a call of a renderer method: a node, null, a String, the value of an attribute, or a listener
    with its `capture` option. -/
inductive Arg (V N : Type) where
  | node (n : N)
  | null
  | str (s : String)
  | val (v : V)
  | listener (capture : Bool) (l : Nat)

/-- What a renderer method returns. -/
inductive Rv (V N : Type) where
  | undef
  | node (n : Option N)
  | str (s : Option String)
  | val (v : Option V)
  | bool (b : Bool)
  | type (t : NodeType)

/-- A renderer method: it takes the arguments, and returns a value or throws. -/
abbrev Method (V S N E : Type) := List (Arg V N) → S → Except E (Rv V N × S)

/-- A renderer object: the value of each property, none for `undefined`. -/
abbrev Obj (V S N E : Type) := String → Option (Method V S N E)

/-- The methods of the table of sec-renderer-objects without the optional `embed` and `host`. -/
def required : List String :=
  ["createFragment", "createElement", "createText", "createComment", "getNodeType", "getText", "setText",
   "getAttribute", "setAttribute", "removeAttribute", "hasAttribute", "getFirstChild", "getLastChild",
   "getNextSibling", "getParent", "insert", "remove", "addEventListener", "removeEventListener"]

/-- The methods of the table of sec-renderer-objects. -/
def listed : List String := required ++ ["embed", "host"]

/-- The side of a connection: the guest embeds, or the host hosts. -/
inductive Side where
  | embed
  | host
deriving DecidableEq, Repr

/-- The optional method that a connection calls. -/
def Side.name : Side → String
  | .embed => "embed"
  | .host => "host"

section
variable {V S N E : Type} [DecidableEq N]

/-- A null or a node, as an argument. -/
def optArg : Option N → Arg V N
  | none => .null
  | some n => .node n

/-- The result of a run and the names of the properties read. -/
abbrev ORes (S N V E : Type) := XRes S N V E × List String

/-- Read the property `name` of the object, call it with `args`, and go on with what it returns. A property that is
    undefined is not a function: the call fails. -/
def ask (O : Obj V S N E) (name : String) (args : List (Arg V N)) (s : S) (env : List N)
    (k : Rv V N → S → ORes S N V E) : ORes S N V E :=
  match O name with
  | none => (⟨s, env, some .stuck, []⟩, [name])
  | some f =>
    match f args s with
    | .error e => (⟨s, env, some (.thrown e), [.err e]⟩, [name])
    | .ok (v, s') => ((k v s').1, name :: (k v s').2)

/-- A run that fails without a call. -/
def fail (s : S) (env : List N) : ORes S N V E := (⟨s, env, some .stuck, []⟩, [])

/-- Add an outcome to a run. -/
def cons (o : Out V E) (r : ORes S N V E) : ORes S N V E := ({ r.1 with tr := o :: r.1.tr }, r.2)

/-- The method that creates a node. -/
def newName : NewKind → String
  | .fragment => "createFragment"
  | .element _ => "createElement"
  | .text _ => "createText"
  | .comment _ => "createComment"

/-- The arguments of the call that creates a node. -/
def newArgs : NewKind → List (Arg V N)
  | .fragment => []
  | .element name => [.str name]
  | .text t => [.str t]
  | .comment d => [.str d]

/-- **Run a program of the implementation against a renderer object** (renderer.interface.operations). -/
def execO (O : Obj V S N E) (sd : Side) (ko : S → N → Kind V) : XProg V E → S → List N → ORes S N V E
  | .done, s, env => (⟨s, env, none, []⟩, [])
  | .create k next, s, env =>
    ask O (newName k) (newArgs k) s env fun v s' =>
      match v with
      | .node (some n) => execO O sd ko next s' (env ++ [n])
      | _ => fail s' env
  | .setText x t next, s, env =>
    match env[x]? with
    | some n => ask O "setText" [.node n, .str t] s env fun _ s' => execO O sd ko next s' env
    | none => fail s env
  | .setAttribute x k v next, s, env =>
    match env[x]? with
    | some n => ask O "setAttribute" [.node n, .str k, .val v] s env fun _ s' => execO O sd ko next s' env
    | none => fail s env
  | .removeAttribute x k next, s, env =>
    match env[x]? with
    | some n => ask O "removeAttribute" [.node n, .str k] s env fun _ s' => execO O sd ko next s' env
    | none => fail s env
  | .insert p x a next, s, env =>
    match env[p]?, env[x]?, optNode env a with
    | some np, some nx, some na =>
      ask O "insert" [.node np, .node nx, optArg na] s env fun _ s' => execO O sd ko next s' env
    | _, _, _ => fail s env
  | .remove x next, s, env =>
    match env[x]? with
    | some n => ask O "remove" [.node n] s env fun _ s' => execO O sd ko next s' env
    | none => fail s env
  | .getNodeType x next, s, env =>
    match env[x]? with
    | some n => ask O "getNodeType" [.node n] s env fun v s' =>
      match v with
      | .type t => execO O sd ko (next t) s' env
      | _ => fail s' env
    | none => fail s env
  | .getText x next, s, env =>
    match env[x]? with
    | some n => ask O "getText" [.node n] s env fun v s' =>
      match v with
      | .str t => execO O sd ko (next t) s' env
      | _ => fail s' env
    | none => fail s env
  | .getAttribute x k next, s, env =>
    match env[x]? with
    | some n => ask O "getAttribute" [.node n, .str k] s env fun v s' =>
      match v with
      | .val a => execO O sd ko (next a) s' env
      | _ => fail s' env
    | none => fail s env
  | .hasAttribute x k next, s, env =>
    match env[x]? with
    | some n => ask O "hasAttribute" [.node n, .str k] s env fun v s' =>
      match v with
      | .bool b => execO O sd ko (next b) s' env
      | _ => fail s' env
    | none => fail s env
  | .getFirstChild x next, s, env =>
    match env[x]? with
    | some n => ask O "getFirstChild" [.node n] s env fun v s' =>
      match v with
      | .node m => execO O sd ko (next (m.bind (indexIn · env))) s' env
      | _ => fail s' env
    | none => fail s env
  | .getLastChild x next, s, env =>
    match env[x]? with
    | some n => ask O "getLastChild" [.node n] s env fun v s' =>
      match v with
      | .node m => execO O sd ko (next (m.bind (indexIn · env))) s' env
      | _ => fail s' env
    | none => fail s env
  | .getNextSibling x next, s, env =>
    match env[x]? with
    | some n => ask O "getNextSibling" [.node n] s env fun v s' =>
      match v with
      | .node m => execO O sd ko (next (m.bind (indexIn · env))) s' env
      | _ => fail s' env
    | none => fail s env
  | .getParent x next, s, env =>
    match env[x]? with
    | some n => ask O "getParent" [.node n] s env fun v s' =>
      match v with
      | .node m => execO O sd ko (next (m.bind (indexIn · env))) s' env
      | _ => fail s' env
    | none => fail s env
  | .addListener x t c l next, s, env =>
    match env[x]? with
    | some n => ask O "addEventListener" [.node n, .str t, .listener c l] s env fun _ s' =>
      cons .ok (execO O sd ko next s' env)
    | none => fail s env
  | .removeListener x t c l next, s, env =>
    match env[x]? with
    | some n => ask O "removeEventListener" [.node n, .str t, .listener c l] s env fun _ s' =>
      cons .ok (execO O sd ko next s' env)
    | none => fail s env
  | .connect pa a next, s, env =>
    match env[a]?, optNode env pa with
    | some na, some npa => ask O sd.name [optArg npa, .node na] s env fun v s' =>
      match v with
      | .node (some n) => cons (.node (ko s' n)) (execO O sd ko (next true) s' (env ++ [n]))
      | _ => cons .ok (execO O sd ko (next false) s' env)
    | _, _ => fail s env
  | .raise e, s, env => (⟨s, env, some (.thrown e), []⟩, [])
  | .boundary body h next, s, env =>
    let r1 := execO O sd ko body s env
    match r1.1.stop with
    | none =>
      let r := execO O sd ko next r1.1.st r1.1.env
      ({ r.1 with tr := r1.1.tr ++ r.1.tr }, r1.2 ++ r.2)
    | some .stuck => r1
    | some (.thrown e) =>
      let r2 := execO O sd ko (h e r1.1.env.length) r1.1.st r1.1.env
      match r2.1.stop with
      | none =>
        let r := execO O sd ko next r2.1.st r2.1.env
        ({ r.1 with tr := r1.1.tr ++ r2.1.tr ++ r.1.tr }, r1.2 ++ r2.2 ++ r.2)
      | some _ => ({ r2.1 with tr := r1.1.tr ++ r2.1.tr }, r1.2 ++ r2.2)

/-- A program that connects nothing: it is content that does not cross renderers. -/
def NoConnect : XProg V E → Prop
  | .done => True
  | .create _ next => NoConnect next
  | .setText _ _ next => NoConnect next
  | .setAttribute _ _ _ next => NoConnect next
  | .removeAttribute _ _ next => NoConnect next
  | .insert _ _ _ next => NoConnect next
  | .remove _ next => NoConnect next
  | .getNodeType _ next => ∀ v, NoConnect (next v)
  | .getText _ next => ∀ v, NoConnect (next v)
  | .getAttribute _ _ next => ∀ v, NoConnect (next v)
  | .hasAttribute _ _ next => ∀ v, NoConnect (next v)
  | .getFirstChild _ next => ∀ v, NoConnect (next v)
  | .getLastChild _ next => ∀ v, NoConnect (next v)
  | .getNextSibling _ next => ∀ v, NoConnect (next v)
  | .getParent _ next => ∀ v, NoConnect (next v)
  | .addListener _ _ _ _ next => NoConnect next
  | .removeListener _ _ _ _ next => NoConnect next
  | .connect _ _ _ => False
  | .raise _ => True
  | .boundary body h next => NoConnect body ∧ (∀ e n, NoConnect (h e n)) ∧ NoConnect next

/-! ## The properties that are read -/

/-- Every read of a run satisfies `P`. -/
def Only (P : String → Prop) (r : ORes S N V E) : Prop := ∀ q ∈ r.2, P q

theorem only_fail {P : String → Prop} (s : S) (env : List N) : Only P (fail s env : ORes S N V E) := by
  intro q hq; cases hq

theorem only_ask {P : String → Prop} (O : Obj V S N E) (name : String) (args : List (Arg V N)) (s : S)
    (env : List N) (k : Rv V N → S → ORes S N V E) (hn : P name) (hk : ∀ v s', Only P (k v s')) :
    Only P (ask O name args s env k) := by
  unfold ask
  split
  · intro q hq; simp only [List.mem_singleton] at hq; exact hq ▸ hn
  · split
    · intro q hq; simp only [List.mem_singleton] at hq; exact hq ▸ hn
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hn
      · exact hk _ _ q hq

theorem newName_required (k : NewKind) : newName k ∈ required := by
  cases k <;> simp [newName, required]

theorem reads_gen (P : String → Prop) (hP : ∀ q ∈ required, P q) (O : Obj V S N E) (sd : Side)
    (ko : S → N → Kind V) : ∀ (p : XProg V E), (P sd.name ∨ NoConnect p) → ∀ (s : S) (env : List N),
    Only P (execO O sd ko p s env)
  | .done, _, s, env => by intro q hq; cases hq
  | .raise e, _, s, env => by intro q hq; cases hq
  | .create k next, hc, s, env => by
    refine only_ask _ _ _ _ _ _ (hP _ (newName_required k)) (fun v s' => ?_)
    split
    · exact reads_gen P hP O sd ko next hc s' _
    · exact only_fail _ _
  | .setText x t next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .setAttribute x k v next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .removeAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .insert p x a next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .remove x next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .getNodeType x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getText x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .hasAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getFirstChild x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getLastChild x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getNextSibling x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .getParent x next, hc, s, env => by
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next _) (hc.imp id (· _)) s' _
      · exact only_fail _ _
    · exact only_fail _ _
  | .addListener x t c l next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .removeListener x t c l next, hc, s, env => by
    simp only [execO]; split
    · exact only_ask _ _ _ _ _ _ (hP _ (by simp [required])) (fun v s' => reads_gen P hP O sd ko next hc s' _)
    · exact only_fail _ _
  | .connect pa a next, hc, s, env => by
    have hs : P sd.name := hc.resolve_right (fun h => h)
    simp only [execO]; split
    · refine only_ask _ _ _ _ _ _ hs (fun v s' => ?_)
      split
      · exact reads_gen P hP O sd ko (next true) (.inl hs) s' _
      · exact reads_gen P hP O sd ko (next false) (.inl hs) s' _
    · exact only_fail _ _
  | .boundary body h next, hc, s, env => by
    have h1 := reads_gen P hP O sd ko body (hc.imp id (·.1)) s env
    simp only [execO]
    split
    · have h2 := reads_gen P hP O sd ko next (hc.imp id (·.2.2)) (execO O sd ko body s env).1.st
        (execO O sd ko body s env).1.env
      intro q hq
      exact (List.mem_append.mp hq).elim (h1 q) (h2 q)
    · exact h1
    · rename_i e _
      have h2 := reads_gen P hP O sd ko (h e (execO O sd ko body s env).1.env.length)
        (hc.imp id (·.2.1 _ _)) (execO O sd ko body s env).1.st (execO O sd ko body s env).1.env
      split
      · have h3 := reads_gen P hP O sd ko next (hc.imp id (·.2.2))
          (execO O sd ko (h e (execO O sd ko body s env).1.env.length) (execO O sd ko body s env).1.st
            (execO O sd ko body s env).1.env).1.st
          (execO O sd ko (h e (execO O sd ko body s env).1.env.length) (execO O sd ko body s env).1.st
            (execO O sd ko body s env).1.env).1.env
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact (List.mem_append.mp hq).elim (h1 q) (h2 q)
        · exact h3 q hq
      · intro q hq
        exact (List.mem_append.mp hq).elim (h1 q) (h2 q)

theorem side_listed (sd : Side) : sd.name ∈ listed := by cases sd <;> simp [listed, Side.name]

/-- **The implementation reads only the methods of the table** (renderer.interface.operations: "The implementation
    MUST NOT read any property of a renderer object other than the methods listed above"): for every program, every
    object, state and start, each property that the run reads is a method of the table, and when the program has no
    connection it is neither `embed` nor `host`. -/
theorem reads_listed (O : Obj V S N E) (sd : Side) (ko : S → N → Kind V) (p : XProg V E) (s : S) (env : List N) :
    (∀ q ∈ (execO O sd ko p s env).2, q ∈ listed) ∧
      (NoConnect p → ∀ q ∈ (execO O sd ko p s env).2, q ∈ required ∧ q ≠ "embed" ∧ q ≠ "host") := by
  refine ⟨reads_gen (· ∈ listed) (fun q h => List.mem_append_left _ h) O sd ko p (.inl (side_listed sd)) s env,
    fun hc q hq => ?_⟩
  have h := reads_gen (· ∈ required) (fun _ h => h) O sd ko p (.inr hc) s env q hq
  refine ⟨h, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-! ## The other properties do not matter -/

theorem ask_congr {O O' : Obj V S N E} {name : String} (h : O name = O' name) (args : List (Arg V N)) (s : S)
    (env : List N) {k k' : Rv V N → S → ORes S N V E} (hk : ∀ v s', k v s' = k' v s') :
    ask O name args s env k = ask O' name args s env k' := by
  have : k = k' := funext fun v => funext (hk v)
  unfold ask
  rw [h, this]

theorem congr_gen {O O' : Obj V S N E} (h : ∀ q ∈ required, O q = O' q) (sd : Side) (ko : S → N → Kind V) :
    ∀ (p : XProg V E), (O sd.name = O' sd.name ∨ NoConnect p) → ∀ (s : S) (env : List N),
      execO O sd ko p s env = execO O' sd ko p s env
  | .done, _, s, env => rfl
  | .raise e, _, s, env => rfl
  | .create k next, hc, s, env => by
    refine ask_congr (h _ (newName_required k)) _ _ _ (fun v s' => ?_)
    split
    · exact congr_gen h sd ko next hc _ _
    · rfl
  | .setText x t next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => congr_gen h sd ko next hc _ _)
    · rfl
  | .setAttribute x k v next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => congr_gen h sd ko next hc _ _)
    · rfl
  | .removeAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => congr_gen h sd ko next hc _ _)
    · rfl
  | .insert p x a next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => congr_gen h sd ko next hc _ _)
    · rfl
  | .remove x next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => congr_gen h sd ko next hc _ _)
    · rfl
  | .getNodeType x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getText x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .hasAttribute x k next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getFirstChild x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getLastChild x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getNextSibling x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .getParent x next, hc, s, env => by
    simp only [execO]; split
    · refine ask_congr (h _ (by simp [required])) _ _ _ (fun v s' => ?_)
      split
      · exact congr_gen h sd ko (next _) (hc.imp id (· _)) _ _
      · rfl
    · rfl
  | .addListener x t c l next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _
        (fun v s' => congrArg (cons .ok) (congr_gen h sd ko next hc _ _))
    · rfl
  | .removeListener x t c l next, hc, s, env => by
    simp only [execO]; split
    · exact ask_congr (h _ (by simp [required])) _ _ _
        (fun v s' => congrArg (cons .ok) (congr_gen h sd ko next hc _ _))
    · rfl
  | .connect pa a next, hc, s, env => by
    have hs : O sd.name = O' sd.name := hc.resolve_right (fun h => h)
    simp only [execO]; split
    · refine ask_congr hs _ _ _ (fun v s' => ?_)
      split
      · exact congrArg (cons _) (congr_gen h sd ko (next true) (.inl hs) _ _)
      · exact congrArg (cons _) (congr_gen h sd ko (next false) (.inl hs) _ _)
    · rfl
  | .boundary body g next, hc, s, env => by
    have h1 := congr_gen h sd ko body (hc.imp id (·.1)) s env
    have h2 := fun e n s env => congr_gen h sd ko (g e n) (hc.imp id (·.2.1 e n)) s env
    have h3 := fun s env => congr_gen h sd ko next (hc.imp id (·.2.2)) s env
    simp only [execO, h1, h2, h3]

/-- **The other properties of a renderer object do not matter** (renderer.interface.operations): two objects that
    have the same methods of the table give the same run of every program: the same calls, the same result. -/
theorem unlisted_irrelevant {O O' : Obj V S N E} (h : ∀ q ∈ listed, O q = O' q) (sd : Side) (ko : S → N → Kind V)
    (p : XProg V E) (s : S) (env : List N) : execO O sd ko p s env = execO O' sd ko p s env :=
  congr_gen (fun q hq => h q (List.mem_append_left _ hq)) sd ko p (.inl (h _ (side_listed sd))) s env

/-! ## The object of a renderer -/

/-- The node of an argument that is null or a node. -/
def Arg.opt : Arg V N → Option N
  | .node n => some n
  | _ => none

/-- The object of the renderer `R`: the methods of the table without `embed` and `host` are those of `R`, and every
    other property, `embed` and `host` among them, has the value that `other` gives. A call with other arguments than
    those of the table returns undefined and changes nothing. -/
def ofR (R : XRenderer V S N E) (other : Obj V S N E) : Obj V S N E := fun name =>
  if name = "createFragment" then some fun _ s => .ok (.node (some (R.createFragment s).1), (R.createFragment s).2)
  else if name = "createElement" then some fun
    | [.str n], s => .ok (.node (some (R.createElement n s).1), (R.createElement n s).2)
    | _, s => .ok (.undef, s)
  else if name = "createText" then some fun
    | [.str n], s => .ok (.node (some (R.createText n s).1), (R.createText n s).2)
    | _, s => .ok (.undef, s)
  else if name = "createComment" then some fun
    | [.str n], s => .ok (.node (some (R.createComment n s).1), (R.createComment n s).2)
    | _, s => .ok (.undef, s)
  else if name = "getNodeType" then some fun
    | [.node n], s => .ok (.type (R.getNodeType s n), s)
    | _, s => .ok (.undef, s)
  else if name = "getText" then some fun
    | [.node n], s => .ok (.str (R.getText s n), s)
    | _, s => .ok (.undef, s)
  else if name = "setText" then some fun
    | [.node n, .str t], s => .ok (.undef, R.setText n t s)
    | _, s => .ok (.undef, s)
  else if name = "getAttribute" then some fun
    | [.node n, .str k], s => .ok (.val (R.getAttribute s n k), s)
    | _, s => .ok (.undef, s)
  else if name = "setAttribute" then some fun
    | [.node n, .str k, .val v], s => .ok (.undef, R.setAttribute n k v s)
    | _, s => .ok (.undef, s)
  else if name = "removeAttribute" then some fun
    | [.node n, .str k], s => .ok (.undef, R.removeAttribute n k s)
    | _, s => .ok (.undef, s)
  else if name = "hasAttribute" then some fun
    | [.node n, .str k], s => .ok (.bool (R.hasAttribute s n k), s)
    | _, s => .ok (.undef, s)
  else if name = "getFirstChild" then some fun
    | [.node n], s => .ok (.node (R.getFirstChild s n), s)
    | _, s => .ok (.undef, s)
  else if name = "getLastChild" then some fun
    | [.node n], s => .ok (.node (R.getLastChild s n), s)
    | _, s => .ok (.undef, s)
  else if name = "getNextSibling" then some fun
    | [.node n], s => .ok (.node (R.getNextSibling s n), s)
    | _, s => .ok (.undef, s)
  else if name = "getParent" then some fun
    | [.node n], s => .ok (.node (R.getParent s n), s)
    | _, s => .ok (.undef, s)
  else if name = "insert" then some fun
    | [.node p, .node c, a], s => .ok (.undef, R.insert p c a.opt s)
    | _, s => .ok (.undef, s)
  else if name = "remove" then some fun
    | [.node n], s => .ok (.undef, R.remove n s)
    | _, s => .ok (.undef, s)
  else if name = "addEventListener" then some fun
    | [.node n, .str t, .listener c l], s => (R.addEventListener n t c l s).map (.undef, ·)
    | _, s => .ok (.undef, s)
  else if name = "removeEventListener" then some fun
    | [.node n, .str t, .listener c l], s => (R.removeEventListener n t c l s).map (.undef, ·)
    | _, s => .ok (.undef, s)
  else other name

theorem opt_optArg (a : Option N) : (optArg a : Arg V N).opt = a := by cases a <;> rfl

/-- **A renderer object behaves as its renderer on content that does not cross** (renderer.interface.operations):
    for every renderer `R` and every value of the other properties of its object (`embed` and `host` may be
    undefined), a program without a connection has the result that `execX` gives with `R`. -/
theorem object_run (R : XRenderer V S N E) (other : Obj V S N E) (sd : Side) (ko : S → N → Kind V) :
    ∀ (p : XProg V E), NoConnect p → ∀ (s : S) (env : List N),
      (execO (ofR R other) sd ko p s env).1 = execX R ko p s env
  | .done, _, s, env => rfl
  | .raise e, _, s, env => rfl
  | .create k next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    cases k <;> simp [execO, execX, ask, newName, newArgs, ofR, Renderer.create, h]
  | .setText x t next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .setAttribute x k v next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .removeAttribute x k next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .insert p x a next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]
    cases env[p]? <;> cases env[x]? <;> cases optNode env a <;> simp [fail, ask, ofR, h, opt_optArg]
  | .remove x next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getNodeType x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getText x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getAttribute x k next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .hasAttribute x k next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getFirstChild x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getLastChild x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getNextSibling x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .getParent x next, hc, s, env => by
    have h := fun v s' env' => object_run R other sd ko (next v) (hc v) s' env'
    simp only [execO, execX]; cases env[x]? <;> simp [fail, ask, ofR, h]
  | .addListener x t c l next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]
    cases env[x]? with
    | none => simp [fail]
    | some n => cases hr : R.addEventListener n t c l s <;> simp [ask, ofR, hr, Except.map, cons, h]
  | .removeListener x t c l next, hc, s, env => by
    have h := fun s' env' => object_run R other sd ko next hc s' env'
    simp only [execO, execX]
    cases env[x]? with
    | none => simp [fail]
    | some n => cases hr : R.removeEventListener n t c l s <;> simp [ask, ofR, hr, Except.map, cons, h]
  | .connect pa a next, hc, s, env => hc.elim
  | .boundary body g next, hc, s, env => by
    have h1 := object_run R other sd ko body hc.1 s env
    have h2 := fun e n s env => object_run R other sd ko (g e n) (hc.2.1 e n) s env
    have h3 := fun s env => object_run R other sd ko next hc.2.2 s env
    simp only [execO, execX, h1]
    split <;> rename_i hq
    · simp only [h3, hq]
    · simp only [h1, hq]
    · simp only [h2, hq]
      split <;> rename_i hq'
      · simp only [h3, hq']
      · simp only [hq']

end

/-! ## Content of one renderer -/

theorem upd_noConnect {E : Type} {b : Nat} : ∀ (p : XProg String E), Pkg18SsrHydration06Doc.Upd b p → NoConnect p
  | .done, _ => trivial
  | .create _ next, h => upd_noConnect next h.2
  | .setText _ _ next, h => upd_noConnect next h
  | .setAttribute _ _ _ next, h => upd_noConnect next h
  | .removeAttribute _ _ next, h => upd_noConnect next h
  | .insert _ _ _ next, h => upd_noConnect next h.2.2
  | .remove _ next, h => upd_noConnect next h
  | .addListener _ _ _ _ next, h => upd_noConnect next h
  | .getNodeType _ _, h => h.elim
  | .getText _ _, h => h.elim
  | .getAttribute _ _ _, h => h.elim
  | .hasAttribute _ _ _, h => h.elim
  | .getFirstChild _ _, h => h.elim
  | .getLastChild _ _, h => h.elim
  | .getNextSibling _ _, h => h.elim
  | .getParent _ _, h => h.elim
  | .removeListener _ _ _ _ _, h => h.elim
  | .connect _ _ _, h => h.elim
  | .raise _, h => h.elim
  | .boundary _ _ _, h => h.elim

/-- The whole life of content of one renderer: create the target, mount the first template in it, update to each of
    the following templates, and, when `gone`, remove what is in the target. -/
def life {E : Type} (target : NewKind) (first : List INode) (rest : List (List INode)) (gone : Bool) :
    XProg String E :=
  .create target (runProg 0 first rest 1 fun _ =>
    if gone then unmountProg ((resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).1.map PN.pos)
    else .done)

theorem upd_unmount {E : Type} {b : Nat} : ∀ rs : List Nat, Pkg18SsrHydration06Doc.Upd b (unmountProg rs : XProg String E)
  | [] => trivial
  | _ :: rs => upd_unmount rs

/-- **Content of one renderer makes no connection** (renderer.interface.operations): the program that mounts any
    template of text and elements, with attributes and events, updates it to any further templates (blocks switch,
    items are added, moved and removed), and unmounts it, connects nothing. -/
theorem content_no_connect {E : Type} (target : NewKind) (first : List INode) (rest : List (List INode))
    (gone : Bool) : NoConnect (life target first rest gone : XProg String E) := by
  show NoConnect (runProg 0 first rest 1 _)
  refine upd_noConnect (b := 1) _ (Pkg18SsrHydration06Doc.upd_runProg 0 first rest _ fun l _ => ?_)
  split
  · exact upd_unmount _
  · trivial

/-- A `svelte:boundary` whose content, `failed` snippet and following content do not cross renderers does not cross
    renderers (renderer.interface.operations, renderer.construct.boundary). -/
theorem boundary_no_connect {V E : Type} (start : Nat) (body next : XProg V E) (failed : E → XProg V E)
    (h1 : NoConnect body) (h2 : ∀ e, NoConnect (failed e)) (h3 : NoConnect next) :
    NoConnect (svBoundary start body failed next) := by
  refine ⟨h1, fun e n => ?_, h3⟩
  dsimp only
  generalize List.range' start (n - start) = l
  induction l with
  | nil => exact h2 e
  | cons _ _ ih => exact ih

/-- **A renderer with neither `embed` nor `host` is usable for content that does not cross renderers**
    (renderer.interface.operations): let `R` be any renderer that satisfies the contract of sec-renderer-objects, and
    `O` its object, whose `embed` and `host` are undefined. Then the life of any content (`life`) reads no property
    outside the required methods of the table, so neither `embed` nor `host`, and no call fails: it stops as the
    reference does, binds the same nodes, and shows at each of them the tree of the reference, with the same
    listeners. The reference takes the outcomes of the calls of `R` that may throw. -/
theorem usable {S N E : Type} [DecidableEq N] (R : XRenderer String S N E) (L : XLawful R) (other : Obj String S N E)
    (hno : other "embed" = none ∧ other "host" = none) (sd : Side)
    (target : NewKind) (first : List INode) (rest : List (List INode)) (gone : Bool)
    (s : S) (hs : L.inv s) (hl : L.labs s = []) (B : XRef String) (len : Nat) (e : Option E)
    (h : execRefX (life target first rest gone) (Store.empty, []) 0
      (execO (ofR R other) sd (koOf L) (life target first rest gone) s []).1.tr = some (B, len, e, [])) :
    ofR R other "embed" = none ∧ ofR R other "host" = none ∧
    let r := execO (ofR R other) sd (koOf L) (life target first rest gone) s []
    (∀ q ∈ r.2, q ∈ required ∧ q ≠ "embed" ∧ q ≠ "host") ∧
    r.1.stop = e.map Stop.thrown ∧ r.1.env.length = len ∧
    (∀ j n, r.1.env[j]? = some n → ∀ k, (L.abs r.1.st).view k n = B.1.view k j) ∧
    LRel (RegRel r.1.env) (L.labs r.1.st) B.2 := by
  have hc : NoConnect (life target first rest gone : XProg String E) := content_no_connect target first rest gone
  have hr := object_run R other sd (koOf L) _ hc s []
  rw [hr] at h
  obtain ⟨h1, _, h3, h4, h5⟩ := x_renderer_independence R L _ s hs hl B len e h
  refine ⟨by simp [ofR, hno.1], by simp [ofR, hno.2], (reads_listed _ sd _ _ s []).2 hc, ?_⟩
  rw [hr]
  exact ⟨h1, h3, h4, h5⟩

/-! ## The renderer of the executable -/

/-- The state of the DOM as a renderer. -/
abbrev DSt := (Store Nat String × Nat) × List (Reg Nat)

/-- The records of a store in a table, and a store that is read from a table (for the executable). -/
def tblS (k : Nat) (s : Store Nat String) : Array (Option (Rec Nat String)) := Array.ofFn (n := k) fun i => s i.val
def lookS (t : Array (Option (Rec Nat String))) (s : Store Nat String) : Store Nat String := fun n => if h : n < t.size then t[n] else s n

def norm (s : DSt) : DSt := ((lookS (tblS s.1.2 s.1.1) s.1.1, s.1.2), s.2)

theorem norm_eq (s : DSt) : norm s = s := by
  have : lookS (tblS s.1.2 s.1.1) s.1.1 = s.1.1 := by
    funext n; unfold lookS tblS; split <;> simp
  unfold norm; rw [this]

/-- The DOM as a renderer, with a table after every call that changes the nodes. -/
def domT {E : Type} : XRenderer String DSt Nat E :=
  { (domX : XRenderer String DSt Nat E) with
    createFragment := fun s => (((domX (E := E)).createFragment s).1, norm ((domX (E := E)).createFragment s).2)
    createElement := fun n s => (((domX (E := E)).createElement n s).1, norm ((domX (E := E)).createElement n s).2)
    createText := fun n s => (((domX (E := E)).createText n s).1, norm ((domX (E := E)).createText n s).2)
    setText := fun n t s => norm ((domX (E := E)).setText n t s)
    setAttribute := fun n k v s => norm ((domX (E := E)).setAttribute n k v s)
    removeAttribute := fun n k s => norm ((domX (E := E)).removeAttribute n k s)
    insert := fun p c a s => norm ((domX (E := E)).insert p c a s)
    remove := fun n s => norm ((domX (E := E)).remove n s) }

/-- It is `domX`, which satisfies the contract (`domXLawful`), so `usable` is about what the executable runs. -/
theorem domT_eq {E : Type} : (domT : XRenderer String DSt Nat E) = domX := by
  simp only [domT, norm_eq, Prod.eta]

end SvelteElements.Pkg22CustomRenderers08.Object
