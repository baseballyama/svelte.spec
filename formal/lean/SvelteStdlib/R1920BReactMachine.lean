/-
  Annex D.10 (SvelteStdlib), area "r1920b-react": reactions over the heap of URL objects of
  sec-annex-d-stdlib-el-int run as effects of the effect machine of Annex D.1 (`SvelteReactivity`),
  not by a flush of their own (sec-annex-d-stdlib-r1920b-react).

  The sources of the heap become sources of the machine: each component source of a `SvelteURL`
  (sec-svelteurl) and the [[VersionSource]] of its `searchParams` (sec-svelteurlsearchparams), read
  through the object at index `k` (`holder` of R20URL: the `SvelteURL` itself, its `searchParams`
  object, or a standalone `SvelteURLSearchParams`), is the machine source `enc k s`, whose value
  is the value of the source (`cellVal`; for [[VersionSource]] its counter together with the list,
  which the counter versions). A reaction is an effect of the machine whose function reads, with
  Get (sec-get), the sources of each of its reads (the table of sec-svelteurl-getters,
  sec-svelteurlsearchparams-reading step 3). A heap operation is followed by Set (sec-set,
  sec-internalset) of every source of the heap to its new value: InternalSet step 1 makes a Set of
  an unchanged value do nothing, so exactly the sources that the operation changed get a new
  version and mark their reactions (sec-markreactions). A flush is the flush of the machine
  (sec-flush, any round limit and outcome).

  The theorems are Theorem G and Theorem H of Annex D.1 (`dirty_scheduled`,
  `clean_effects_current`, `no_lost_updates`) transported to the heap through the invariant
  `Mirror` (every machine source holds the value of its heap source in every reached state), with
  `flush_ostep` (a flush whose effects never write keeps the sources). The URL Standard stays an
  oracle (`FullURL.Oracle`, `Parser`): no hypothesis on it is needed here.
-/
import SvelteStdlib.R1920BReact
import SvelteReactivity.Rows0507OnceFlush

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace R1920BReactM

open FullURL ELIntURL R20URL R1920BReact

variable {U : Type}

/-! ## Sources of the heap as sources of the machine -/

/-- The values of the machine's sources: the string of a component source (sec-svelteurl), and
    the counter of a [[VersionSource]] with the list of the `searchParams` whose changes it counts
    (sec-svelteurlsearchparams, sec-incrementsource); `none` for a source of no object. -/
inductive UV where
  | none
  | str (s : String)
  | par (n : Nat) (L : PList)
deriving DecidableEq, Repr

instance : Inhabited UV := ⟨.none⟩

/-- The position of a component in the table of sec-svelteurl. -/
def cidx : Comp → Nat
  | .protocol => 0 | .username => 1 | .password => 2 | .hostname => 3
  | .port => 4 | .pathname => 5 | .hash => 6 | .search => 7

/-- The position of a source of a `SvelteURL` (sec-svelteurl: the component sources, then the
    [[VersionSource]] of its `searchParams`). -/
def sidx : FullURL.Src → Nat
  | .comp c => cidx c
  | .params => 8

/-- The machine source of source `s` read through the object at index `k` of the heap
    (sec-reactivity-sources: a source per component and per [[VersionSource]]). -/
def enc (k : Nat) (s : FullURL.Src) : Nat := 9 * k + sidx s

theorem sidx_lt (s : FullURL.Src) : sidx s < 9 := by
  cases s with
  | comp c => cases c <;> decide
  | params => decide

theorem sidx_inj {s s' : FullURL.Src} (h : sidx s = sidx s') : s = s' := by
  cases s with
  | comp c => cases s' with
    | comp c' => cases c <;> cases c' <;> simp_all [sidx, cidx]
    | params => cases c <;> simp_all [sidx, cidx]
  | params => cases s' with
    | comp c' => cases c' <;> simp_all [sidx, cidx]
    | params => rfl

theorem enc_inj {k k' : Nat} {s s' : FullURL.Src} (h : enc k s = enc k' s') : k = k' ∧ s = s' := by
  have h1 := sidx_lt s
  have h2 := sidx_lt s'
  unfold enc at h
  have hk : k = k' := by omega
  subst hk
  exact ⟨rfl, sidx_inj (by omega)⟩

/-- The value of a source of the state σ of a `SvelteURL` (sec-svelteurl: [[Value]] of a component
    source; sec-svelteurlsearchparams: [[VersionSource]] with the list it versions). -/
def cellVal (σ : FullURL.St U) : FullURL.Src → UV
  | .comp c => .str (σ.cs c).val
  | .params => .par σ.pv.val σ.list

/-- The function of a reaction (sec-get, sec-svelteurl-getters, sec-svelteurlsearchparams-reading
    step 3): it reads the given machine sources in order. -/
def readsEff : List Nat → SvelteReactivity.Eff UV
  | [] => .done
  | i :: is => .read (.src i) (fun _ => readsEff is)

/-- The machine sources that a read of a reaction reads (the table of sec-svelteurl-getters). -/
def rsrcs (x : RRead) : List Nat := (FullURL.srcs x.r).map (enc x.k)

/-- The graph of the machine (sec-reactivity-signals, sec-createeffect): one top-level `user`
    effect per reaction, whose function reads the sources of its reads; no derived, no teardown,
    StrictEquals on these values for InternalSet step 1 (`srcEq` none: identity). -/
def graphOf (rxs : List (List RRead)) : SvelteReactivity.Graph UV :=
  { fn := fun _ => .pure default, eff := fun e => readsEff ((rxs.getD e []).flatMap rsrcs),
    nEff := rxs.length }

theorem readsEff_pre (o : SvelteReactivity.Sig → UV) : ∀ is : List Nat,
    (readsEff is).pre o = is.map SvelteReactivity.Sig.src
  | [] => rfl
  | i :: is => by simp [readsEff, SvelteReactivity.Eff.pre, readsEff_pre o is]

theorem readsEff_noset : ∀ is : List Nat, SvelteReactivity.Once.NoSetE (readsEff is)
  | [] => trivial
  | _ :: is => fun _ => readsEff_noset is

theorem graphOf_acyclic (rxs : List (List RRead)) : (graphOf rxs).Acyclic := fun _ => trivial

theorem graphOf_std (rxs : List (List RRead)) : (graphOf rxs).Std := by
  refine ⟨rfl, ?_⟩
  intro k v w h _ _
  simpa [SvelteReactivity.Graph.derEquals, graphOf] using h

theorem graphOf_nosets (rxs : List (List RRead)) : SvelteReactivity.Once.NoSets (graphOf rxs) :=
  ⟨fun _ => readsEff_noset _, fun _ _ _ h => by simp [graphOf] at h⟩

/-! ## Set of every source of the heap -/

theorem set_val (rxs : List (List RRead)) (st : SvelteReactivity.St UV) (i : Nat) (v : UV) (j : Nat) :
    (SvelteReactivity.set (graphOf rxs) st i v).src.val j = if j = i then v else st.src.val j := by
  unfold SvelteReactivity.set
  split
  · next heq =>
    simp only [SvelteReactivity.Graph.srcEquals, graphOf, decide_eq_true_eq] at heq
    split
    · next hj => subst hj; exact heq.symm
    · rfl
  · rfl

/-- Set (sec-set) of each source of a list to its value, in order. -/
def setAll (g : SvelteReactivity.Graph UV) (st : SvelteReactivity.St UV) (us : List (Nat × UV)) :
    SvelteReactivity.St UV :=
  us.foldl (fun st u => SvelteReactivity.set g st u.1 u.2) st

theorem setAll_other (rxs : List (List RRead)) : ∀ (us : List (Nat × UV)) (st : SvelteReactivity.St UV)
    (j : Nat), (∀ u ∈ us, u.1 ≠ j) → (setAll (graphOf rxs) st us).src.val j = st.src.val j
  | [], _, _, _ => rfl
  | u :: us, st, j, h => by
    have := setAll_other rxs us (SvelteReactivity.set (graphOf rxs) st u.1 u.2) j
      (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))
    simp only [setAll, List.foldl_cons] at this ⊢
    rw [this, set_val]
    split
    · next hj => exact absurd hj.symm (h u List.mem_cons_self)
    · rfl

theorem setAll_last (rxs : List (List RRead)) : ∀ (us : List (Nat × UV)) (st : SvelteReactivity.St UV)
    (j : Nat) (w : UV), (∀ u ∈ us, u.1 = j → u.2 = w) → (∃ u ∈ us, u.1 = j) →
    (setAll (graphOf rxs) st us).src.val j = w
  | [], _, _, _, _, hex => by obtain ⟨u, hu, _⟩ := hex; cases hu
  | u :: us, st, j, w, hw, hex => by
    by_cases hin : ∃ u' ∈ us, u'.1 = j
    · have := setAll_last rxs us (SvelteReactivity.set (graphOf rxs) st u.1 u.2) j w
        (fun u' hu' => hw u' (List.mem_cons_of_mem _ hu')) hin
      simpa only [setAll, List.foldl_cons] using this
    · have hno : ∀ u' ∈ us, u'.1 ≠ j := fun u' hu' he => hin ⟨u', hu', he⟩
      have := setAll_other rxs us (SvelteReactivity.set (graphOf rxs) st u.1 u.2) j hno
      simp only [setAll, List.foldl_cons] at this ⊢
      rw [this, set_val]
      obtain ⟨u', hu', hj⟩ := hex
      have hu1 : u.1 = j := by
        rcases List.mem_cons.mp hu' with h | h
        · rw [← h]; exact hj
        · exact absurd ⟨u', h, hj⟩ hin
      split
      · exact hw u List.mem_cons_self hu1
      · next hj => exact absurd hu1.symm hj

theorem setAll_reach (rxs : List (List RRead)) : ∀ (us : List (Nat × UV)) (st : SvelteReactivity.St UV),
    SvelteReactivity.Reachable (graphOf rxs) st →
    SvelteReactivity.Reachable (graphOf rxs) (setAll (graphOf rxs) st us)
  | [], _, h => h
  | u :: us, st, h => by
    simp only [setAll, List.foldl_cons]
    exact setAll_reach rxs us _ (SvelteReactivity.Reachable.set u.1 u.2 h)

/-- Every source of the heap with its value (sec-svelteurl, sec-svelteurlsearchparams). -/
def allSrcs : List FullURL.Src := Comp.all.map FullURL.Src.comp ++ [.params]

theorem mem_allSrcs (s : FullURL.Src) : s ∈ allSrcs := by
  cases s with
  | comp c => exact List.mem_append_left _ (List.mem_map.mpr ⟨c, Comp.mem_all c, rfl⟩)
  | params => exact List.mem_append_right _ List.mem_cons_self

/-- The Sets that follow a heap operation: every source of every object of the heap, with its
    value (sec-set; InternalSet step 1 makes those of unchanged values do nothing). -/
def ups (h : ELIntURL.Heap U) : List (Nat × UV) :=
  (List.range h.objs.length).flatMap fun k => match holder h k with
    | some σ => allSrcs.map fun s => (enc k s, cellVal σ s)
    | none => []

theorem holder_lt {h : ELIntURL.Heap U} {k : Nat} {σ : FullURL.St U} (hh : holder h k = some σ) :
    k < h.objs.length := by
  apply Classical.byContradiction; intro hk
  have h0 : h.objs[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  simp [holder, h0] at hh

theorem ups_mem {h : ELIntURL.Heap U} {k : Nat} {σ : FullURL.St U} (hh : holder h k = some σ)
    (s : FullURL.Src) : (enc k s, cellVal σ s) ∈ ups h := by
  unfold ups
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (holder_lt hh), ?_⟩
  simp only [hh]
  exact List.mem_map.mpr ⟨s, mem_allSrcs s, rfl⟩

theorem ups_of {h : ELIntURL.Heap U} {u : Nat × UV} (hu : u ∈ ups h) :
    ∃ k σ s, holder h k = some σ ∧ u = (enc k s, cellVal σ s) := by
  unfold ups at hu
  obtain ⟨k, _, hm⟩ := List.mem_flatMap.mp hu
  cases hk : holder h k with
  | none => simp [hk] at hm
  | some σ =>
    simp only [hk] at hm
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨k, σ, s, hk, rfl⟩

/-- Every machine source of an object of the heap holds the value of its heap source
    (sec-reactivity-sources: [[Value]] of the component sources of sec-svelteurl and of
    [[VersionSource]] of sec-svelteurlsearchparams). -/
def Mirror (h : ELIntURL.Heap U) (m : SvelteReactivity.St UV) : Prop :=
  ∀ k σ, holder h k = some σ → ∀ s, m.src.val (enc k s) = cellVal σ s

theorem setAll_mirror (rxs : List (List RRead)) (h : ELIntURL.Heap U) (m : SvelteReactivity.St UV) :
    Mirror h (setAll (graphOf rxs) m (ups h)) := by
  intro k σ hh s
  apply setAll_last rxs _ m _ _ _ ⟨_, ups_mem hh s, rfl⟩
  intro u hu hj
  obtain ⟨k', σ', s', hh', rfl⟩ := ups_of hu
  obtain ⟨rfl, rfl⟩ := enc_inj hj
  rw [hh] at hh'
  cases hh'
  rfl

/-! ## Runs: heap operations and flushes of the machine -/

/-- An operation of the program: a heap operation (sec-annex-d-stdlib-el-int) followed by the Sets
    of its sources, or `flushSync()` with round limit `n` (sec-flush). -/
inductive MOp where
  | heap (o : HOp)
  | flush (n : Nat)

/-- A state (sec-annex-d-stdlib-el-int, sec-reactivity-invariants): the heap and the state of the
    machine. -/
structure MS (U : Type) where
  h : ELIntURL.Heap U
  m : SvelteReactivity.St UV

/-- The state of the machine after a flush, whatever its outcome (sec-flush, batch.depth-exceeded,
    reactivity.error.effect-no-boundary). -/
def outSt : SvelteReactivity.Outcome UV → SvelteReactivity.St UV
  | .ok st => st
  | .depthExceeded st => st
  | .error st => st

variable (O : FullURL.Oracle U) (P : Parser U) (u0 : U) (rxs : List (List RRead))

/-- One operation (sec-annex-d-stdlib-r1920b-react): `hstep` and the Sets of the sources of the
    heap after it, or the flush of the machine. -/
def mstep (s : MS U) : MOp → MS U
  | .heap o =>
    let h' := (hstep O P u0 s.h o).1
    ⟨h', setAll (graphOf rxs) s.m (ups h')⟩
  | .flush n => ⟨s.h, outSt (SvelteReactivity.flush (graphOf rxs) n s.m)⟩

/-- A run (sec-annex-d-stdlib-r1920b-react). -/
def mrun (s : MS U) (os : List MOp) : MS U := os.foldl (mstep O P u0 rxs) s

/-- The start: the empty heap, and the machine with every reaction created and scheduled
    (sec-createeffect: a top-level effect is created dirty and scheduled; `init` of Annex D.1). -/
def MS.init : MS U := ⟨ELIntURL.Heap.empty, SvelteReactivity.init (graphOf rxs) (fun _ => default)⟩

/-- The invariant of every reached state (sec-reactivity-invariants): the machine state is
    reachable (Annex D.1) and mirrors the heap. -/
def MInv (s : MS U) : Prop := SvelteReactivity.Reachable (graphOf rxs) s.m ∧ Mirror s.h s.m

theorem minv_init : MInv rxs (MS.init rxs : MS U) := by
  refine ⟨.init _, ?_⟩
  intro k σ hh
  simp [MS.init, holder, ELIntURL.Heap.empty] at hh

theorem mstep_inv (s : MS U) (o : MOp) (hi : MInv rxs s) : MInv rxs (mstep O P u0 rxs s o) := by
  cases o with
  | heap op => exact ⟨setAll_reach rxs _ _ hi.1, setAll_mirror rxs _ _⟩
  | flush n =>
    have hgr := graphOf_acyclic rxs
    have hrm := graphOf_std rxs
    have hns := graphOf_nosets rxs
    have hmir : ∀ st' : SvelteReactivity.St UV, st'.src = s.m.src → Mirror s.h st' := by
      intro st' hsrc k σ hh s'
      rw [hsrc]; exact hi.2 k σ hh s'
    cases hf : SvelteReactivity.flush (graphOf rxs) n s.m with
    | ok st' =>
      have hsrc := (SvelteReactivity.Once.flush_ostep (graphOf rxs) hgr hrm hns hi.1 n st' (Or.inl hf)).1
      simp only [MInv, mstep, hf, outSt]
      exact ⟨.flushOk n hi.1 hf, hmir st' hsrc⟩
    | depthExceeded st' =>
      have hsrc := (SvelteReactivity.Once.flush_ostep (graphOf rxs) hgr hrm hns hi.1 n st'
        (Or.inr (Or.inl hf))).1
      simp only [MInv, mstep, hf, outSt]
      exact ⟨.flushDepth n hi.1 hf, hmir st' hsrc⟩
    | error st' =>
      have hsrc := (SvelteReactivity.Once.flush_ostep (graphOf rxs) hgr hrm hns hi.1 n st'
        (Or.inr (Or.inr hf))).1
      simp only [MInv, mstep, hf, outSt]
      exact ⟨.flushError n hi.1 hf, hmir st' hsrc⟩

theorem mrun_inv : ∀ (os : List MOp) (s : MS U), MInv rxs s → MInv rxs (mrun O P u0 rxs s os)
  | [], _, h => h
  | o :: os, s, h => by
    simp only [mrun, List.foldl_cons]
    exact mrun_inv os _ (mstep_inv O P u0 rxs s o h)

theorem mem_pre (o : SvelteReactivity.Sig → UV) (e : Nat) (x : RRead) (hx : x ∈ rxs.getD e [])
    (src : FullURL.Src) (hs : src ∈ FullURL.srcs x.r) :
    SvelteReactivity.Sig.src (enc x.k src) ∈ ((graphOf rxs).eff e).pre o := by
  show _ ∈ (readsEff ((rxs.getD e []).flatMap rsrcs)).pre o
  rw [readsEff_pre]
  exact List.mem_map.mpr ⟨enc x.k src,
    List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨src, hs, rfl⟩⟩, rfl⟩

/-! ## Theorems -/

/-- **Every reaction saw the current values or will run** (lib.reactivity.url.component,
    lib.reactivity.params.read, sec-svelteurl-getters, sec-svelteurlsearchparams-reading step 3;
    sec-markreactions, sec-scheduleeffect; Theorems G and H of Annex D.1). In every state reached
    from the empty heap by any program of heap operations (objects of every kind created, setters
    and writing methods called on any object) and flushes of the machine with any round limit and
    any outcome, every reaction that exists and whose last run did not throw (Annex D.1 leaves
    those out) is either clean, and then its last run read through Get, for every source of every
    read of an object of the heap, the current value of that source, or not clean, and then, unless
    it is inert, it is scheduled for the next flush (or was dropped by an earlier flush that hit the
    round limit, `held`). -/
theorem machine_react_current (prog : List MOp) :
    let s := mrun O P u0 rxs (MS.init rxs) prog
    ∀ e < rxs.length, s.m.dead e = false → (s.m.susp e = false ∨ s.m.effDeps e ≠ []) →
      e ∉ s.m.failed →
      (s.m.effStatus e = .clean ∧ ∀ x ∈ rxs.getD e [], ∀ σ, holder s.h x.k = some σ →
        ∀ src ∈ FullURL.srcs x.r,
          SvelteReactivity.lookup (s.m.effDeps e) (.src (enc x.k src)) = some (cellVal σ src)) ∨
      (s.m.effStatus e ≠ .clean ∧ (s.m.inert e = false → e ∈ s.m.sched ∨ e ∈ s.m.held)) := by
  intro s e he hd hs hfl
  obtain ⟨hr, hmir⟩ := mrun_inv O P u0 rxs prog _ (minv_init rxs)
  by_cases hc : s.m.effStatus e = .clean
  · left
    obtain ⟨_, _, hpre, _⟩ := SvelteReactivity.clean_effects_current (graphOf_acyclic rxs)
      (graphOf_std rxs) hr e he hd hs hc hfl
    refine ⟨hc, fun x hx σ hh src hsrc => ?_⟩
    have := hpre _ (mem_pre rxs _ e x hx src hsrc)
    rw [this]
    exact congrArg some (hmir x.k σ hh src)
  · right
    refine ⟨hc, fun hin => ?_⟩
    exact SvelteReactivity.dirty_scheduled (graphOf_acyclic rxs) (graphOf_std rxs) hr e
      (by simp only [SvelteReactivity.St.live, Bool.and_eq_true, Bool.not_eq_true']; exact ⟨hd, hin⟩) hc

/-- **After a flush every reaction has seen the current values** (lib.reactivity.url.component,
    lib.reactivity.params.read; sec-flush; Theorem H' of Annex D.1, reactivity.inv.no-lost-updates).
    For every program from the empty heap, a flush of the machine that completes leaves every
    reaction that exists, is not inert, was not dropped by an earlier flush (`held`), and whose
    last run did not throw (the exclusions of reactivity.inv.no-lost-updates) clean, run, and
    having read through Get, for every source of every read of an object of the heap, its current
    value: a change of a `SvelteURL` or of a `searchParams` list made by any program is never lost
    by a reaction that read it. -/
theorem machine_flush_fresh (prog : List MOp) (n : Nat) :
    let s := mrun O P u0 rxs (MS.init rxs) prog
    ∀ st', SvelteReactivity.flush (graphOf rxs) n s.m = .ok st' →
    ∀ e < rxs.length, st'.live e = true → e ∉ st'.held → (st'.susp e = false ∨ st'.effDeps e ≠ []) →
      e ∉ st'.failed → st'.effStatus e = .clean ∧ st'.effRan e = true ∧
      ∀ x ∈ rxs.getD e [], ∀ σ, holder s.h x.k = some σ → ∀ src ∈ FullURL.srcs x.r,
        SvelteReactivity.lookup (st'.effDeps e) (.src (enc x.k src)) = some (cellVal σ src) := by
  intro s st' hf e he hl hh hs hfl
  obtain ⟨hr, hmir⟩ := mrun_inv O P u0 rxs prog _ (minv_init rxs)
  have hsrc := (SvelteReactivity.Once.flush_ostep (graphOf rxs) (graphOf_acyclic rxs)
    (graphOf_std rxs) (graphOf_nosets rxs) hr n st' (Or.inl hf)).1
  obtain ⟨hc, hran, _, hpre, _⟩ := SvelteReactivity.no_lost_updates (graphOf_acyclic rxs)
    (graphOf_std rxs) hr n hf e he hl hh hs hfl
  refine ⟨hc, hran, fun x hx σ hh' src hs' => ?_⟩
  rw [(hpre _ (mem_pre rxs _ e x hx src hs')).1]
  show some (st'.src.val (enc x.k src)) = _
  rw [hsrc]
  exact congrArg some (hmir x.k σ hh' src)

/-- What a value of a source tells a read: the string of a component, the list of a
    `searchParams` (sec-svelteurl-getters step 3, sec-svelteurlsearchparams-reading). -/
def resOf : UV → Option FullURL.Res
  | .str v => some (.str v)
  | .par _ L => some (.list L)
  | .none => none

/-- **After a flush every reaction has seen the current result of each of its reads** (the
    corollary of `machine_flush_fresh` for the reads of a component and of a `searchParams` list,
    lib.reactivity.url.component, lib.reactivity.params.read): the value its last run recorded
    for the source of the read gives the result that the read gives now. -/
theorem machine_flush_seen (prog : List MOp) (n : Nat) :
    let s := mrun O P u0 rxs (MS.init rxs) prog
    ∀ st', SvelteReactivity.flush (graphOf rxs) n s.m = .ok st' →
    ∀ e < rxs.length, st'.live e = true → e ∉ st'.held → (st'.susp e = false ∨ st'.effDeps e ≠ []) →
      e ∉ st'.failed → ∀ x ∈ rxs.getD e [], x.ok → ∀ σ, holder s.h x.k = some σ →
        ∃ src ∈ FullURL.srcs x.r, ∃ v, SvelteReactivity.lookup (st'.effDeps e) (.src (enc x.k src)) = some v ∧
          resOf v = some (FullURL.result O σ x.r) := by
  intro s st' hf e he hl hh hs hfl x hx hok σ hσ
  have hfr := (machine_flush_fresh O P u0 rxs prog n st' hf e he hl hh hs hfl).2.2 x hx σ hσ
  rcases hok with hp | ⟨c, hcx⟩
  · refine ⟨.params, by simp [hp, FullURL.srcs], _, hfr .params (by simp [hp, FullURL.srcs]), ?_⟩
    simp [cellVal, resOf, hp, FullURL.result]
  · refine ⟨.comp c, by simp [hcx, FullURL.srcs], _, hfr (.comp c) (by simp [hcx, FullURL.srcs]), ?_⟩
    simp [cellVal, resOf, hcx, FullURL.result]

end R1920BReactM
end SvelteStdlib
