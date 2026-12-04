/-
  Annex D.10 (SvelteStdlib), area "r1920b-react": reactions over the heap of URL objects of
  sec-annex-d-stdlib-el-int, whose reads of the sources of a `SvelteURL` (Get of its component
  sources, and Get of the [[VersionSource]] of its `searchParams` by the reading methods) are
  operations of the heap that record the sources with their versions, and a flush that runs again
  the reactions whose recorded versions changed (sec-svelteurl-getters,
  sec-svelteurlsearchparams-reading step 3, lib.reactivity.url.component,
  lib.reactivity.params.read; sec-get records a dependency, sec-flush runs the dirty effects).
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-r1920b-react).

  `R20URL.heap_no_lost_change` states, for a read recorded in a reachable heap, that unchanged
  versions in a later heap mean an unchanged value; which dependencies a reaction has was the
  definition `FullURL.deps`. Here the dependencies are recorded by the reads a reaction performs on
  the heap while it runs, and the theorems hold for every program of heap operations, runs of new
  reactions and flushes: `react_inv` (every recorded read is either still the current value or its
  reaction is notified), `flush_clean` and `flush_fresh` (after a flush no reaction is notified and
  every reaction has seen the current value of every read it made), and `changed_notified` (a
  reaction that saw a value that differs from the current one is notified).

  The URL Standard stays an oracle (`FullURL.Oracle`, `Laws`, `Parser`, `Reparse`).
-/
import SvelteStdlib.R20URL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace R1920BReact

open FullURL ELIntURL R20URL

variable {U : Type}

/-- A read that a reaction makes (sec-svelteurl-getters, sec-svelteurlsearchparams-reading): a
    getter of the `SvelteURL` at index `k` (Get of the sources of its table), or a reading
    method of the `searchParams` of the `SvelteURL` at `k`, of that object itself, or of a standalone
    `SvelteURLSearchParams` at `k` (Get of [[VersionSource]], step 3). -/
structure RRead where
  k : Nat
  r : FullURL.Read
deriving DecidableEq, Repr

/-- The reads that record a dependency in this model: a component (sec-svelteurl-getters step 3)
    or the list (sec-svelteurlsearchparams-reading step 3). -/
def RRead.ok (x : RRead) : Prop := x.r = .params ∨ ∃ c, x.r = .comp c

/-- A read recorded by a reaction: the read, and the state of the object it read when it read it
    (whose versions, `FullURL.deps`, are the dependencies Get records, sec-get, and whose value is
    the value the reaction saw). -/
structure Rec (U : Type) where
  x : RRead
  σ : St U

/-- A reaction (an effect of the program, sec-createeffect): its reads, in order, and the record
    of each read that succeeded (sec-get, sec-commitdependencies). -/
structure Rx (U : Type) where
  reads : List RRead
  recs : List (Rec U)

/-- The state (sec-annex-d-stdlib-el-int, sec-annex-d-stdlib-r1920b-react): the heap, the
    reactions, and the heap operations of the program so far. -/
structure RSt (U : Type) where
  h : ELIntURL.Heap U
  rx : List (Rx U)
  past : List HOp

/-- An operation of the program: a heap operation (sec-annex-d-stdlib-el-int), the first run of a
    new reaction that makes the given reads, and a flush (sec-flush). -/
inductive ROp where
  | heap (o : HOp)
  | run (reads : List RRead)
  | flush

variable (O : FullURL.Oracle U) (P : Parser U) (u0 : U)

/-- A run of a reaction on the heap `h` (sec-get): each read of an object that has the sources
    (`holder`) records the state it read; a read of any other object throws a TypeError (the brand
    checks of sec-svelteurl-getters step 2 and sec-svelteurlsearchparams-reading step 2) and records
    nothing. -/
def runRx (h : ELIntURL.Heap U) (reads : List RRead) : Rx U :=
  { reads, recs := reads.filterMap fun x => (holder h x.k).map fun σ => ⟨x, σ⟩ }

/-- Whether a reaction is notified in heap `h` (its effect is dirty, sec-markreactions,
    sec-isdirty): a version that one of its reads recorded changed (`FullURL.Notified`). -/
def dirty (h : ELIntURL.Heap U) (ρ : Rx U) : Bool :=
  ρ.recs.any fun e => match holder h e.x.k with
    | some σ' => decide (FullURL.Notified σ' (FullURL.deps e.σ e.x.r))
    | none => true

/-- One operation. A heap operation is `hstep`; a run records its reads; a flush runs again every
    reaction that is notified (sec-flush, the dirty effects run). -/
def rstep (s : RSt U) : ROp → RSt U
  | .heap o => { s with h := (hstep O P u0 s.h o).1, past := s.past ++ [o] }
  | .run reads => { s with rx := s.rx ++ [runRx s.h reads] }
  | .flush => { s with rx := s.rx.map fun ρ => if dirty s.h ρ then runRx s.h ρ.reads else ρ }

/-- A run of a program (sec-annex-d-stdlib-r1920b-react: `rstep` for each operation). -/
def rrun (s : RSt U) (os : List ROp) : RSt U := os.foldl (rstep O P u0) s

/-- The empty heap without reactions (sec-annex-d-stdlib-el-int `Heap.empty`). -/
def RSt.empty : RSt U := ⟨ELIntURL.Heap.empty, [], []⟩

/-! ## The invariant -/

/-- The invariant (sec-get: a record is the state Get read): every record was made in a reachable
    heap of which the current heap is a continuation, and the current heap is the heap of the
    program's heap operations. -/
def RInv (s : RSt U) : Prop :=
  s.h = (hrun O P u0 ELIntURL.Heap.empty s.past).1 ∧
  ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, ∃ os1 os2, s.past = os1 ++ os2 ∧
    holder (hrun O P u0 ELIntURL.Heap.empty os1).1 e.x.k = some e.σ

theorem rinv_empty : RInv O P u0 (RSt.empty : RSt U) := by
  simp [RInv, RSt.empty, hrun]

theorem runRx_rec (h : ELIntURL.Heap U) (reads : List RRead) (e : Rec U) (he : e ∈ (runRx h reads).recs) :
    holder h e.x.k = some e.σ := by
  simp only [runRx, List.mem_filterMap, Option.map_eq_some_iff] at he
  obtain ⟨x, _, σ, hσ, rfl⟩ := he
  exact hσ

theorem rstep_inv (s : RSt U) (o : ROp) (hi : RInv O P u0 s) : RInv O P u0 (rstep O P u0 s o) := by
  obtain ⟨hh, hr⟩ := hi
  cases o with
  | heap op =>
    refine ⟨?_, ?_⟩
    · simp only [rstep]
      rw [hrun_append, hh]; simp [hrun]
    · intro ρ hρ e he
      obtain ⟨os1, os2, hp, hσ⟩ := hr ρ hρ e he
      exact ⟨os1, os2 ++ [op], by simp [rstep, hp], hσ⟩
  | run reads =>
    refine ⟨hh, ?_⟩
    intro ρ hρ e he
    simp only [rstep, List.mem_append, List.mem_singleton] at hρ
    rcases hρ with hρ | rfl
    · exact hr ρ hρ e he
    · exact ⟨s.past, [], by simp [rstep], by rw [← hh]; exact runRx_rec _ _ e he⟩
  | flush =>
    refine ⟨hh, ?_⟩
    intro ρ hρ e he
    simp only [rstep, List.mem_map] at hρ
    obtain ⟨ρ0, hρ0, rfl⟩ := hρ
    split at he
    · exact ⟨s.past, [], by simp [rstep], by rw [← hh]; exact runRx_rec _ _ e he⟩
    · exact hr ρ0 hρ0 e he

theorem rrun_inv : ∀ (os : List ROp) (s : RSt U), RInv O P u0 s → RInv O P u0 (rrun O P u0 s os)
  | [], _, h => h
  | o :: os, s, h => rrun_inv os _ (rstep_inv O P u0 s o h)

theorem rrun_append (s : RSt U) (a b : List ROp) :
    rrun O P u0 s (a ++ b) = rrun O P u0 (rrun O P u0 s a) b := by
  simp [rrun, List.foldl_append]

/-! ## Theorems -/

/-- **Every recorded read is current unless its reaction is notified** (lib.reactivity.url.component,
    lib.reactivity.params.read, sec-svelteurl-getters, sec-svelteurlsearchparams-reading step 3,
    sec-get). In every state reached from the empty heap by any program of heap operations (objects
    of every kind created, setters and writing methods called on any object), runs of reactions
    and flushes: for every read of a component or of the list that a reaction recorded, the object
    it read still has its sources, and if none of the versions that the read recorded changed, the
    read gives the value the reaction saw. -/
theorem react_inv (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty prog
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok →
      ∃ σ', holder s.h e.x.k = some σ' ∧
        (¬ FullURL.Notified σ' (FullURL.deps e.σ e.x.r) → FullURL.result O σ' e.x.r = FullURL.result O e.σ e.x.r) := by
  intro s ρ hρ e he hok
  obtain ⟨hh, hr⟩ := rrun_inv O P u0 prog _ (rinv_empty O P u0)
  obtain ⟨os1, os2, hp, hσ⟩ := hr ρ hρ e he
  obtain ⟨σ', h', hc⟩ := heap_no_lost_change O P u0 hl hrp os1 os2 e.x.k e.σ hσ e.x.r hok
  refine ⟨σ', ?_, hc⟩
  show holder (rrun O P u0 RSt.empty prog).h e.x.k = some σ'
  rw [hh, hp, hrun_append]; exact h'

/-- **A reaction that saw a value that has changed is notified** (the contrapositive of
    `react_inv`): its effect is dirty, so the next flush runs it again. -/
theorem changed_notified (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty prog
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok → ∀ σ', holder s.h e.x.k = some σ' →
      FullURL.result O σ' e.x.r ≠ FullURL.result O e.σ e.x.r → dirty s.h ρ = true := by
  intro s ρ hρ e he hok σ' hσ' hne
  obtain ⟨σ'', h'', hc⟩ := react_inv O P u0 hl hrp prog ρ hρ e he hok
  rw [hσ'] at h''; cases h''
  have hn : FullURL.Notified σ' (FullURL.deps e.σ e.x.r) := by
    apply Classical.byContradiction; intro hn; exact hne (hc hn)
  simp only [dirty, List.any_eq_true]
  exact ⟨e, he, by rw [hσ']; simpa using hn⟩

theorem runRx_clean (h : ELIntURL.Heap U) (reads : List RRead) : dirty h (runRx h reads) = false := by
  cases hd : dirty h (runRx h reads) with
  | false => rfl
  | true =>
    simp only [dirty, List.any_eq_true] at hd
    obtain ⟨e, he, hn⟩ := hd
    rw [runRx_rec h reads e he] at hn
    simp only [decide_eq_true_eq] at hn
    obtain ⟨d, hd, hv⟩ := hn
    simp only [FullURL.deps, List.mem_map] at hd
    obtain ⟨src, _, rfl⟩ := hd
    exact absurd rfl hv

/-- **After a flush no reaction is notified** (sec-flush: every dirty effect ran). -/
theorem flush_clean (prog : List ROp) :
    let s := rrun O P u0 RSt.empty (prog ++ [.flush])
    ∀ ρ ∈ s.rx, dirty s.h ρ = false := by
  intro s ρ hρ
  have hs : s = rstep O P u0 (rrun O P u0 RSt.empty prog) .flush := by
    show rrun O P u0 RSt.empty (prog ++ [.flush]) = _
    rw [rrun_append]; rfl
  rw [hs] at hρ ⊢
  generalize rrun O P u0 RSt.empty prog = t at hρ ⊢
  simp only [rstep, List.mem_map] at hρ ⊢
  obtain ⟨ρ0, _, rfl⟩ := hρ
  split
  · exact runRx_clean _ _
  · next hd => simpa using hd

/-- **After a flush every reaction has seen the current value of every read it made**
    (lib.reactivity.url.component, lib.reactivity.params.read): no change of a `SvelteURL` or of a
    `searchParams` list made by any program is lost by a reaction that read it. -/
theorem flush_fresh (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty (prog ++ [.flush])
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok →
      ∃ σ', holder s.h e.x.k = some σ' ∧ FullURL.result O σ' e.x.r = FullURL.result O e.σ e.x.r := by
  intro s ρ hρ e he hok
  obtain ⟨σ', h', hc⟩ := react_inv O P u0 hl hrp (prog ++ [.flush]) ρ hρ e he hok
  refine ⟨σ', h', hc ?_⟩
  intro hn
  have hd := flush_clean O P u0 prog ρ hρ
  simp only [dirty, List.any_eq_false] at hd
  have := hd e he
  rw [h'] at this
  simp only [decide_eq_true_eq] at this
  exact this hn

end R1920BReact
end SvelteStdlib
