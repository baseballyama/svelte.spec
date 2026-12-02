/-
  Annex D.1: Lean model of the Svelte 5 reactivity machine.
  Basic vocabulary: signals, statuses, reaction programs, dependency records.

  Clause references are to `spec/07-reactivity` (ids `sec-...`).
-/

namespace SvelteReactivity

/-- A signal (sec-reactivity-signals): a source or a derived, identified by an index.
  Effects are not signals; they are identified by their own index space. -/
inductive Sig where
  | src (i : Nat)
  | der (i : Nat)
  deriving DecidableEq, Repr

/-- A reaction as an element of a [[Reactions]] list (sec-reactivity-signals): a derived
  or an effect, by index. -/
inductive Rx where
  | der (k : Nat)
  | eff (e : Nat)
  deriving DecidableEq, Repr

/-- The variant of step 2 of RemoveReaction (sec-removereaction) that decides whether a
  derived whose last reaction was removed is disconnected.
  * `allRuns`: unless it is among the reads of any run in progress (the specification).
  * `innermost`: unless it is among the reads of the run in progress of ActiveReaction
    only (svelte 5.59.2, `remove_reaction` in `runtime.js`). This variant loses updates;
    it is kept only to check that counterexample (`Examples.lean`). -/
inductive Removal where
  | allRuns
  | innermost
  deriving DecidableEq, Repr

/-- [[Status]] of a reaction (sec-reactivity-reactions). -/
inductive Status where
  | clean
  | maybeDirty
  | dirty
  deriving DecidableEq, Repr

/-- The function [[Fn]] of a derived, as a program over an abstract value type `V`.
  `read s k` is `Get(s)` followed by the continuation `k` applied to the value read.
  The continuation may branch on the value, so dependencies are dynamic
  (reactivity.get.dynamic), exactly as for a JavaScript function. -/
inductive Prog (V : Type) where
  | pure (v : V)
  | read (s : Sig) (k : V → Prog V)

/-- The function [[Fn]] of an effect: it may read signals and write sources
  (writes by effects are allowed, reactivity.set.effects-may-write). -/
inductive Eff (V : Type) where
  | done
  | read (s : Sig) (k : V → Eff V)
  | write (i : Nat) (v : V) (next : Eff V)

/-- An element of [[Deps]]: a (signal, version) pair (sec-commitdependencies).
  `val` is a ghost field: the value of the signal when it was read. It is never
  consulted by the operations of the machine, only by the invariants. -/
structure Dep (V : Type) where
  sig : Sig
  ver : Nat
  val : V

/-- The static part of a program: the functions of deriveds and effects.
  Effects are numbered `0 .. nEff - 1`; their numbering is their tree order
  (sec-reactivity-effect-records). Deriveds and sources have unbounded index spaces. -/
structure Graph (V : Type) where
  fn : Nat → Prog V
  eff : Nat → Eff V
  nEff : Nat
  /-- Not part of the program: the variant of RemoveReaction that the machine runs. Every
    theorem assumes the specification's variant, `allRuns`. -/
  removal : Removal := .allRuns

/-- Pointwise function update. -/
def fset {α : Type} (f : Nat → α) (a : Nat) (b : α) : Nat → α :=
  fun x => if x = a then b else f x

@[simp] theorem fset_same {α : Type} (f : Nat → α) (a : Nat) (b : α) : fset f a b a = b := by
  simp [fset]

theorem fset_ne {α : Type} (f : Nat → α) {a x : Nat} (b : α) (h : x ≠ a) : fset f a b x = f x := by
  simp [fset, h]

theorem fset_apply {α : Type} (f : Nat → α) (a : Nat) (b : α) (x : Nat) :
    fset f a b x = if x = a then b else f x := rfl

/-- Pointwise update of a function on signals. -/
def sset {α : Type} (f : Sig → α) (a : Sig) (b : α) : Sig → α :=
  fun x => if x = a then b else f x

@[simp] theorem sset_same {α : Type} (f : Sig → α) (a : Sig) (b : α) : sset f a b a = b := by
  simp [sset]

theorem sset_apply {α : Type} (f : Sig → α) (a : Sig) (b : α) (x : Sig) :
    sset f a b x = if x = a then b else f x := rfl

/-- The runs in progress, innermost first: for each, the signals it has read so far
  ([[Reads]] of the run records of sec-updatereaction). -/
abbrev Stk := List (List Sig)

/-- Step 2 of RemoveReaction: whether `s` is protected from disconnection by the reads of
  the runs in progress. -/
def inRuns : Removal → Stk → Sig → Bool
  | .allRuns, stk, s => stk.any (fun r => r.contains s)
  | .innermost, [], _ => false
  | .innermost, r :: _, s => r.contains s

/-- First recorded value for a signal in a dependency list. -/
def lookup {V : Type} : List (Dep V) → Sig → Option V
  | [], _ => none
  | d :: ds, s => if d.sig = s then some d.val else lookup ds s

theorem lookup_mem {V : Type} : ∀ {l : List (Dep V)} {s : Sig} {v : V},
    lookup l s = some v → ∃ d ∈ l, d.sig = s ∧ d.val = v
  | [], _, _, h => by simp [lookup] at h
  | d :: ds, s, v, h => by
    unfold lookup at h
    by_cases hs : d.sig = s
    · simp [hs] at h
      exact ⟨d, by simp, hs, h⟩
    · simp [hs] at h
      obtain ⟨d', hm, h1, h2⟩ := lookup_mem h
      exact ⟨d', by simp [hm], h1, h2⟩

theorem lookup_isSome_of_mem {V : Type} : ∀ {l : List (Dep V)} {d : Dep V},
    d ∈ l → (lookup l d.sig).isSome
  | [], _, h => by simp at h
  | d' :: ds, d, h => by
    unfold lookup
    by_cases hs : d'.sig = d.sig
    · simp [hs]
    · simp [hs]
      simp at h
      rcases h with h | h
      · subst h; exact absurd rfl hs
      · exact lookup_isSome_of_mem h

theorem lookup_append_of_isSome {V : Type} : ∀ {l : List (Dep V)} {s : Sig} (l' : List (Dep V)),
    (lookup l s).isSome → lookup (l ++ l') s = lookup l s
  | [], _, _, h => by simp [lookup] at h
  | d :: ds, s, l', h => by
    simp only [List.cons_append, lookup]
    by_cases hs : d.sig = s
    · simp [hs]
    · have h' : (lookup ds s).isSome := by simpa [lookup, hs] using h
      simp [hs]
      exact lookup_append_of_isSome l' h'

theorem lookup_append_of_none {V : Type} : ∀ {l : List (Dep V)} {s : Sig} (l' : List (Dep V)),
    lookup l s = none → lookup (l ++ l') s = lookup l' s
  | [], _, _, _ => by simp
  | d :: ds, s, l', h => by
    simp only [List.cons_append, lookup]
    by_cases hs : d.sig = s
    · simp [lookup, hs] at h
    · simp [lookup, hs] at h ⊢
      exact lookup_append_of_none l' h

/-- The oracle that answers reads from a dependency list (the values recorded by a run). -/
def oracle {V : Type} [Inhabited V] (l : List (Dep V)) : Sig → V :=
  fun s => (lookup l s).getD default

namespace Prog

variable {V : Type}

/-- Result of a program when every read of `s` is answered by `o s`. -/
def eval (o : Sig → V) : Prog V → V
  | pure v => v
  | read s k => eval o (k (o s))

/-- The signals read, in order, by a program when reads are answered by `o`. -/
def reads (o : Sig → V) : Prog V → List Sig
  | pure _ => []
  | read s k => s :: reads o (k (o s))

/-- Every derived read on every path of the program has an index below `n`.
  This is how acyclicity of the dependency graph is expressed: a graph is acyclic iff
  its deriveds can be numbered so that each derived only reads deriveds with a smaller
  number (a topological numbering). -/
def Below (n : Nat) : Prog V → Prop
  | pure _ => True
  | read s k => (∀ j, s = .der j → j < n) ∧ ∀ v, Below n (k v)

/-- A program's result and reads depend only on the answers to the reads it makes. -/
theorem eval_congr (o₁ o₂ : Sig → V) : ∀ (p : Prog V),
    (∀ s ∈ p.reads o₁, o₁ s = o₂ s) → p.eval o₁ = p.eval o₂ ∧ p.reads o₁ = p.reads o₂
  | pure _, _ => by simp [eval, reads]
  | read s k, h => by
    have hs : o₁ s = o₂ s := h s (by simp [reads])
    have ih := eval_congr o₁ o₂ (k (o₁ s)) (fun s' hs' => h s' (by simp [reads, hs']))
    simp only [eval, reads, ← hs]
    exact ⟨ih.1, by rw [ih.2]⟩

theorem below_reads {n : Nat} (o : Sig → V) : ∀ (p : Prog V), p.Below n →
    ∀ j, .der j ∈ p.reads o → j < n
  | pure _, _, j, h => by simp [reads] at h
  | read s k, hb, j, h => by
    simp only [reads, List.mem_cons] at h
    rcases h with h | h
    · exact hb.1 j h.symm
    · exact below_reads o (k (o s)) (hb.2 _) j h

end Prog

namespace Eff

variable {V : Type}

/-- An effect function that never writes a source. -/
def NoWrite : Eff V → Prop
  | done => True
  | read _ k => ∀ v, NoWrite (k v)
  | write _ _ _ => False

end Eff

/-- The graph is acyclic (with deriveds numbered topologically). -/
def Graph.Acyclic {V : Type} (g : Graph V) : Prop := ∀ d, (g.fn d).Below d

/-- Source store: [[Value]] and [[Version]] of every source (sec-reactivity-sources). -/
structure Src (V : Type) where
  val : Nat → V
  ver : Nat → Nat

/-- The mathematical meaning of a derived: its function evaluated on the current values of
  the sources, with derived reads answered by the meaning of the derived read.
  Reads of a derived with an index not below `d` (impossible in an acyclic graph) are
  answered with `default`. -/
def trueDer {V : Type} [Inhabited V] (g : Graph V) (σ : Src V) (d : Nat) : V :=
  (g.fn d).eval (fun s => match s with
    | .src i => σ.val i
    | .der j => if _h : j < d then trueDer g σ j else default)
termination_by d

/-- The current mathematical value of any signal. -/
def trueVal {V : Type} [Inhabited V] (g : Graph V) (σ : Src V) : Sig → V
  | .src i => σ.val i
  | .der j => trueDer g σ j

/-- In an acyclic graph, the meaning of a derived is its function evaluated on the meanings
  of the signals it reads. -/
theorem trueDer_eq {V : Type} [Inhabited V] (g : Graph V) (hg : g.Acyclic) (σ : Src V) (d : Nat) :
    trueDer g σ d = (g.fn d).eval (trueVal g σ) := by
  rw [trueDer]
  apply (Prog.eval_congr _ _ _ _).1
  intro s hs
  cases s with
  | src i => rfl
  | der j =>
    have := Prog.below_reads _ _ (hg d) j hs
    simp [this, trueVal]

end SvelteReactivity
