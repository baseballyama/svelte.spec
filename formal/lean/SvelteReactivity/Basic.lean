/-
  Annex D.1: Lean model of the Svelte 5 reactivity machine.
  Basic vocabulary: signals, statuses, reaction programs, dependency records.

  Clause references are to `spec/07-reactivity` (ids `sec-...`).
-/

namespace SvelteReactivity

/-- Membership in a list, decided by comparing the elements in order. The definitions of
  the model use this instance, whose proofs need no axiom, instead of the one of the core
  library (which uses `propext`), so that the axiom audit of `Axioms.lean` is as small as
  possible. -/
def decMem {α : Type} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | b :: l =>
    if h : a = b then isTrue (h ▸ List.Mem.head l)
    else match decMem a l with
      | isTrue h' => isTrue (List.Mem.tail b h')
      | isFalse h' => isFalse (fun hm => by
          cases hm with
          | head => exact h rfl
          | tail _ hm' => exact h' hm')

instance (priority := high) instDecMem {α : Type} [DecidableEq α] (a : α) (l : List α) :
    Decidable (a ∈ l) := decMem a l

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

/-- The variant of the algorithms that the machine runs. Every theorem assumes the
  specification, `spec`; the other two exist only for the counterexamples of `Examples.lean`.
  * `spec`: the specification. Step 2 of RemoveReaction (sec-removereaction) leaves a derived
    connected if it is among the reads of any run in progress, and step 3 of
    CommitDependencies (sec-commitdependencies) records, for each dependency of an effect, the
    version that the first read of the run saw (step 4 of sec-get).
  * `innermost`: as `spec`, except that step 2 of RemoveReaction only looks at the reads of
    the run in progress of ActiveReaction (svelte 5.59.2, `remove_reaction` in `runtime.js`).
    This variant loses updates (sec-annex-f-inv-disconnected).
  * `atCommit`: as `spec`, except that CommitDependencies records, for each dependency of an
    effect, the version it has when the run ends (svelte 5.59.2, `update_dependencies` in
    `runtime.js`; the variant `versions-at-commit` of the executable model). This variant loses
    updates (sec-annex-f-inv-read-version).
  * `keepDeps`: as `spec`, except that step 1.e of SuspendOwnedEffects
    (sec-suspendownedeffects) removes the effect from the [[Reactions]] of its dependencies but
    keeps its [[Deps]] (svelte 5.59.2, `freeze_derived_effects` in `deriveds.js`). This variant
    loses updates (sec-annex-f-owned-effect-reconnect). -/
inductive Variant where
  | spec
  | innermost
  | atCommit
  | keepDeps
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
  (writes by effects are allowed, reactivity.set.effects-may-write). `readU s k` is a read made
  inside `untrack` (sec-untrack): Get with Untracking true, which records no dependency and
  connects no derived (steps 1 and 3.a of sec-get). The same type is used for teardown functions
  (sec-runteardown), whose reads are made with ActiveReaction null and see the teardown view
  (sec-teardown-view); for them `read` and `readU` are the same. -/
inductive Eff (V : Type) where
  | done
  | read (s : Sig) (k : V → Eff V)
  | write (i : Nat) (v : V) (next : Eff V)
  | readU (s : Sig) (k : V → Eff V)
  /-- The function throws an exception (step 6 of sec-updatereaction completes abruptly). The
    model does not distinguish exceptions: what an error boundary does with the exception
    (`onerror`, the `failed` snippet) is outside the reactivity model. -/
  | throw

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds). Eager effects are not modelled. -/
inductive Kind where
  | root
  | branch
  | block
  | render
  | pre
  | user
  deriving DecidableEq, Repr

/-- An element of [[Deps]]: a (signal, version) pair (sec-commitdependencies).
  `val` is a ghost field: the value of the signal when it was read. It is never
  consulted by the operations of the machine, only by the invariants. -/
structure Dep (V : Type) where
  sig : Sig
  ver : Nat
  val : V

/-- The static part of a program: the functions of deriveds and effects, and the effect tree.
  Effects are numbered `0 .. nEff - 1`; their numbering is their tree order
  (sec-reactivity-effect-records): a depth-first, pre-order numbering, in which a parent comes
  before its children and the children of an effect come in the order of [[Children]].
  Deriveds and sources have unbounded index spaces.

  The tree is static: effect `e` is always created by a run of `parent e` (or at the start, if
  `parent e = none`), and every run of an effect creates all its children that do not exist
  (sec-createeffect). `kind e` is its [[Kind]], and `teardown e acc` is the teardown that a run
  of `e` returns when it read `acc` (`none`: the run returns no function,
  reactivity.effect.non-function-return); a teardown function is a program whose reads see the
  teardown view (sec-runteardown, sec-teardown-view). -/
structure Graph (V : Type) where
  fn : Nat → Prog V
  eff : Nat → Eff V
  nEff : Nat
  /-- [[Parent]] of each effect when it is created (sec-createeffect). -/
  parent : Nat → Option Nat := fun _ => none
  /-- [[Kind]] of each effect (sec-reactivity-effect-kinds). -/
  kind : Nat → Kind := fun _ => .user
  /-- The teardown returned by a run of the effect that read the given dependencies
    (step 8.a of sec-runeffect). -/
  teardown : Nat → List (Dep V) → Option (Eff V) := fun _ _ => none
  /-- [[Equals]] of each source (sec-reactivity-equality, sec-createsource): `srcEq i v old`
    tells whether writing `v` to source `i`, whose value is `old`, is not a change (step 1 of
    sec-internalset). `none` stands for identity of the abstract values (`=` on `V`); a graph
    over a value type with JavaScript values gives StrictEquals (sec-strictequals) or SafeEquals
    (sec-safeequals) here, which need not be reflexive (`NaN`) and may relate distinct values
    (`+0` and `-0`). -/
  srcEq : Option (Nat → V → V → Bool) := none
  /-- [[Equals]] of each derived (sec-reactivity-equality, sec-createderived): `derEq k v old`
    tells whether the new value `v` of derived `k`, whose value is `old`, is not a change (step 2
    of sec-setderivedvalue). `none` stands for identity. The theorems require that it relates
    only identical values among the results of the function of the derived (`Graph.Std`); it
    need not be reflexive. -/
  derEq : Option (Nat → V → V → Bool) := none
  /-- Whether the effect is the effect of an error boundary that handles exceptions (a
    `<svelte:boundary>` with an `onerror` handler or a `failed` snippet, sec-reactivity-errors,
    sec-svelte-boundary). Its children are the content of the boundary. -/
  boundary : Nat → Bool := fun _ => false
  /-- Not part of the program: the variant of the algorithms that the machine runs. Every
    theorem assumes the specification, `spec`. -/
  variant : Variant := .spec

/-- Equals(v, old) of source `i` (step 1 of sec-internalset). -/
def Graph.srcEquals {V : Type} [DecidableEq V] (g : Graph V) (i : Nat) (v old : V) : Bool :=
  match g.srcEq with
  | none => decide (v = old)
  | some f => f i v old

/-- Equals(v, old) of derived `k` (step 2 of sec-setderivedvalue). -/
def Graph.derEquals {V : Type} [DecidableEq V] (g : Graph V) (k : Nat) (v old : V) : Bool :=
  match g.derEq with
  | none => decide (v = old)
  | some f => f k v old

/-- An event of the lifecycle of an effect, as recorded by the instrumentation `St.ev` of the
  model (not in the specification): the effect is created (sec-createeffect), runs (UpdateReaction
  in sec-runeffect; `td` tells whether the run returned a teardown), its teardown is called by
  RunTeardown (sec-runteardown) from RunEffect (step 4 of sec-runeffect, `destroying` false) or
  from DestroyEffect (step 5 of sec-destroyeffect, `destroying` true), it is destroyed (step 6 of
  sec-destroyeffect), or it is suspended (sec-suspendownedeffects, which calls its teardown
  directly). -/
inductive Event where
  | create (e : Nat)
  | run (e : Nat) (td : Bool)
  | teardown (e : Nat) (destroying : Bool)
  | destroy (e : Nat)
  | suspend (e : Nat)
  deriving DecidableEq, Repr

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
def inRuns : Variant → Stk → Sig → Bool
  | .spec, stk, s => stk.any (fun r => r.contains s)
  | .atCommit, stk, s => stk.any (fun r => r.contains s)
  | .keepDeps, stk, s => stk.any (fun r => r.contains s)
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

/-- A replay of a run of an effect up to its first write or untracked read: the signals that the
  program reads before it writes, when every read of `s` is answered by `o s`. An untracked read
  ends the replay: its value is not recorded, so the replay cannot answer it. -/
def pre (o : Sig → V) : Eff V → List Sig
  | done => []
  | read s k => s :: pre o (k (o s))
  | write _ _ _ => []
  | readU _ _ => []
  | throw => []

/-- Whether the replay with the answers `o` reaches a write, an untracked read or a throw. -/
def reachesWrite (o : Sig → V) : Eff V → Bool
  | done => false
  | read s k => reachesWrite o (k (o s))
  | write _ _ _ => true
  | readU _ _ => true
  | throw => true

/-- The replay up to the first write depends only on the answers to the reads it makes. -/
theorem pre_congr (o₁ o₂ : Sig → V) : ∀ (p : Eff V),
    (∀ s ∈ p.pre o₁, o₁ s = o₂ s) → p.pre o₁ = p.pre o₂ ∧ p.reachesWrite o₁ = p.reachesWrite o₂
  | done, _ => ⟨rfl, rfl⟩
  | write _ _ _, _ => ⟨rfl, rfl⟩
  | readU _ _, _ => ⟨rfl, rfl⟩
  | throw, _ => ⟨rfl, rfl⟩
  | read s k, h => by
    have hs : o₁ s = o₂ s := h s (by simp [pre])
    have ih := pre_congr o₁ o₂ (k (o₁ s)) (fun s' hs' => h s' (by simp [pre, hs']))
    simp only [pre, reachesWrite, ← hs]
    exact ⟨by rw [ih.1], ih.2⟩

/-- An effect function that never writes a source and completes normally (it never throws). -/
def NoWrite : Eff V → Prop
  | done => True
  | read _ k => ∀ v, NoWrite (k v)
  | write _ _ _ => False
  | readU _ k => ∀ v, NoWrite (k v)
  | throw => False

end Eff

/-- The graph is acyclic (with deriveds numbered topologically). -/
def Graph.Acyclic {V : Type} (g : Graph V) : Prop := ∀ d, (g.fn d).Below d

/-- The hypothesis of the theorems about the algorithms: the machine runs the algorithms of the
  specification (`g.variant = .spec`), and the equality function of every derived relates only
  identical values among the values that its function can return (for some answers to its
  reads). An equality that relates two distinct results of the function, such as StrictEquals on
  `+0` and `-0` for `$derived(x * 0)`, makes the derived keep a value that is not the result of
  its function (step 2 of sec-setderivedvalue; see Annex D.1). So a graph whose deriveds use
  StrictEquals satisfies it when no derived can return both `+0` and `-0` (example `noNegZero`).
  The equality functions of sources are unrestricted, and neither needs to be reflexive. -/
def Graph.Std {V : Type} [DecidableEq V] (g : Graph V) : Prop :=
  g.variant = .spec ∧ ∀ k v w, g.derEquals k v w = true →
    (∃ ρ : Sig → V, (g.fn k).eval ρ = v) → (∃ ρ : Sig → V, (g.fn k).eval ρ = w) → v = w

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
