/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: the invariant of the state of the agent
  (Pkg20StdlibReactivity04.lean) and what each primitive of the reactivity model does to it.

  `Inv` says who owns a source: a run owns the sources of the instances that it created, and no others;
  a run records no dependency on them. `Tri` is a specification of a step of an algorithm that keeps the
  invariant; `Par` says that a step does not depend on the runs in progress; `Rd S` says that a step
  records dependencies only on sources of the instances `S`, and none while IsTrackingContext is false. Each
  is closed under sequencing, so the methods (Pkg20StdlibReactivity04Methods.lean) are handled by their
  steps.
-/
import SvelteStdlib.Pkg20StdlibReactivity04

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04

open FullURL (Comp Setter POp PList affected)

variable {U α β : Type}

/-! ### Sequencing -/

@[simp] theorem pure_eq (a : α) (c : Core U) : (pure a : M U α) c = (.ok a, c) := rfl

theorem bind_ok {m : M U α} {f : α → M U β} {c c' : Core U} {a : α} (h : m c = (.ok a, c')) :
    (m >>= f) c = f a c' := by
  show M.bind m f c = _
  simp only [M.bind, h]

theorem bind_error {m : M U α} {f : α → M U β} {c c' : Core U} {e : Err} (h : m c = (.error e, c')) :
    (m >>= f) c = (.error e, c') := by
  show M.bind m f c = _
  simp only [M.bind, h]

theorem bind_cases (m : M U α) (f : α → M U β) (c : Core U) :
    (∃ e, (m c).1 = .error e ∧ (m >>= f) c = (.error e, (m c).2)) ∨
    (∃ a, (m c).1 = .ok a ∧ (m >>= f) c = f a (m c).2) := by
  rcases h : m c with ⟨r, c'⟩
  cases r with
  | error e => exact .inl ⟨e, rfl, bind_error h⟩
  | ok a => exact .inr ⟨a, rfl, bind_ok h⟩

/-! ### The invariant -/

/-- A source that the constructor creates, as opposed to one that CreateInstanceSource creates later. -/
def Role.base : Role → Bool
  | .key _ _ | .meth _ => false
  | _ => true

/-- The sources whose owner the rule settles: all that a run can own, or under `written` those of the constructor. -/
def cov (E : Env U) (r : Role) : Prop := (E.rule = .fixed ∨ r.base = true) ∧ r.ownable E = true

theorem cov_base {E : Env U} {r : Role} (h : r.base = true) : cov E r :=
  ⟨.inr h, by cases r <;> first | rfl | cases h⟩

/-- With the corrected rule and outside experimental async mode, the owner of every source is settled. -/
theorem cov_sync {E : Env U} (hR : E.rule = .fixed) (hA : E.async = false) (r : Role) : cov E r :=
  ⟨.inl hR, by cases r <;> simp [Role.ownable, hA]⟩

/-- The sources of an instance with these slots. -/
def Body.roles : Body U → List Role
  | .map m => .ver :: .size :: m.ks.map fun p => .key p.1 p.2
  | .set m => .ver :: .size :: m.ks.map fun p => .key p.1 p.2
  | .date _ ms => .time :: ms.map fun p => .meth p.1
  | .url _ _ => Comp.all.map .comp ++ [.href, .origin]
  | .params _ _ _ => [.ver]

/-- What no method changes of the slots: the class, [[SearchParams]] and [[URLObject]]. -/
inductive Tag where
  | map
  | set
  | date
  | url (p : Nat)
  | params (u : Option Nat)
deriving DecidableEq, Repr

def Body.tag : Body U → Tag
  | .map _ => .map
  | .set _ => .set
  | .date _ _ => .date
  | .url _ p => .url p
  | .params _ u _ => .params u

/-- The sources that the constructor of a class creates. -/
def Tag.base : Tag → List Role
  | .map | .set => [.ver, .size]
  | .date => [.time]
  | .url _ => Comp.all.map .comp ++ [.href, .origin]
  | .params _ => [.ver]

theorem Tag.base_base (t : Tag) (r : Role) (h : r ∈ t.base) : r.base = true := by
  cases r <;> first | rfl | (cases t <;> simp [Tag.base, Comp.all] at h)

theorem Tag.base_roles (b : Body U) (r : Role) (h : r ∈ b.tag.base) : r ∈ b.roles := by
  cases b with
  | map m | set m =>
    simp only [Tag.base, Body.tag, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp [Body.roles, h]
  | date t ms => simp only [Tag.base, Body.tag, List.mem_singleton] at h; simp [Body.roles, h]
  | url u p => exact h
  | params L u upd => exact h

def creL (I : List (Inst U)) (o : Nat) : Option Nat := I[o]?.bind (·.cre)

theorem creL_some {I : List (Inst U)} {o : Nat} {i : Inst U} (h : I[o]? = some i) : creL I o = i.cre := by
  simp [creL, h]

theorem cre_eq (c : Core U) (o : Nat) : c.cre o = creL c.insts o := rfl

theorem creL_lt {I : List (Inst U)} {o n : Nat} (h : creL I o = some n) : ∃ i, I[o]? = some i ∧ i.cre = some n := by
  unfold creL at h
  cases hi : I[o]? with
  | none => simp [hi] at h
  | some i => exact ⟨i, rfl, by simpa [hi] using h⟩

/-- What holds for a run in progress: its number is not one of a later run; it owns only sources of the instances
    that it created; it owns those of their sources that the rule settles, if runs of its kind own sources;
    it depends only on sources of instances that exist, and on none of those that it created. -/
structure FrameOK (E : Env U) (I : List (Inst U)) (n : Nat) (f : Frame) : Prop where
  lt : f.id < n
  own1 : ∀ s ∈ f.own, f.owns E = true ∧ creL I s.obj = some f.id
  own2 : f.owns E = true → ∀ (o : Nat) (i : Inst U), I[o]? = some i → i.cre = some f.id → ∀ r ∈ i.body.roles, cov E r → ⟨o, r⟩ ∈ f.own
  reads : ∀ x ∈ f.reads, x.1.obj < I.length ∧ (f.owns E = true → cov E x.1.role → creL I x.1.obj ≠ some f.id)

/-- A `SvelteURL` and its [[SearchParams]] refer to each other and were created by the same run. -/
def Links (I : List (Inst U)) : Prop :=
  ∀ (o : Nat) (i : Inst U), I[o]? = some i →
    (∀ p, i.body.tag = .url p → ∃ j, I[p]? = some j ∧ j.body.tag = .params (some o) ∧ j.cre = i.cre) ∧
    (∀ u, i.body.tag = .params (some u) → ∃ j, I[u]? = some j ∧ j.body.tag = .url o ∧ j.cre = i.cre)

/-- The source `s` belongs to an instance that exists, and the run in progress that created this instance owns `s`, if
    the rule settles its owner. This stays true when `delete` or `clear` removes the source from the slots. -/
def Held (E : Env U) (I : List (Inst U)) (F : List Frame) (s : Sig) : Prop :=
  s.obj < I.length ∧ ∀ f ∈ F, f.owns E = true → cov E s.role → creL I s.obj = some f.id → s ∈ f.own

/-- The invariant without `Links`, which does not hold while a `SvelteURL` is under construction. `writes`: every
    source that a run in progress, or a run nested in it, wrote is `Held`. -/
structure InvB (E : Env U) (c : Core U) : Prop where
  nodup : (c.frames.map (·.id)).Nodup
  frames : ∀ f ∈ c.frames, FrameOK E c.insts c.nextRun f
  cre : ∀ i ∈ c.insts, ∀ n, i.cre = some n → n < c.nextRun
  writes : ∀ g ∈ c.frames, ∀ w ∈ g.writes, Held E c.insts c.frames w

structure Inv (E : Env U) (c : Core U) : Prop extends InvB E c where
  links : Links c.insts

def Frame.shape (f : Frame) : Nat × Kind × Bool := (f.id, f.kind, f.runes)

/-- What a step keeps: the runs in progress and their owned sources, Untracking, the class and [[CreationRun]] of every
    instance. -/
structure Ext (c c' : Core U) : Prop where
  shape : c'.frames.map Frame.shape = c.frames.map Frame.shape
  untr : c'.untracking = c.untracking
  insts : ∀ (o : Nat) (i : Inst U), c.insts[o]? = some i → ∃ i', c'.insts[o]? = some i' ∧ i'.cre = i.cre ∧ i'.body.tag = i.body.tag
  next : c.nextRun ≤ c'.nextRun
  own : ∀ f' ∈ c'.frames, ∃ f ∈ c.frames, f.id = f'.id ∧ f.kind = f'.kind ∧ ∀ s ∈ f.own, s ∈ f'.own

theorem Ext.refl (c : Core U) : Ext c c := ⟨rfl, rfl, fun _ i h => ⟨i, h, rfl, rfl⟩, Nat.le_refl _, fun f h => ⟨f, h, rfl, rfl, fun _ h => h⟩⟩

theorem Ext.trans {c1 c2 c3 : Core U} (a : Ext c1 c2) (b : Ext c2 c3) : Ext c1 c3 := by
  refine ⟨b.shape.trans a.shape, b.untr.trans a.untr, fun o i h => ?_, Nat.le_trans a.next b.next, fun f'' h => ?_⟩
  · obtain ⟨i', h1, h2, h3⟩ := a.insts o i h
    obtain ⟨i'', k1, k2, k3⟩ := b.insts o i' h1
    exact ⟨i'', k1, k2.trans h2, k3.trans h3⟩
  · obtain ⟨f', h1, h2, h3, h4⟩ := b.own f'' h
    obtain ⟨f, k1, k2, k3, k4⟩ := a.own f' h1
    exact ⟨f, k1, k2.trans h2, k3.trans h3, fun s hs => h4 s (k4 s hs)⟩

theorem ids_of_shape {l l' : List Frame} (h : l'.map Frame.shape = l.map Frame.shape) : l'.map (·.id) = l.map (·.id) := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def, Frame.shape] using this

/-- Whether the current reaction may not write the instance `o` (lib.reactivity.unsafe-mutation): outside
    `untrack` (an eager effect: also inside), in runes mode, a derived, block effect, async reaction or eager
    effect, whose run did not create `o` or, in experimental async mode, is not that of a derived. -/
def blk (E : Env U) (c : Core U) (o : Nat) : Bool :=
  match c.frames with
  | [] => false
  | f :: _ => (!c.untracking || f.kind = .eager) && f.runes && f.kind.pure && !(f.owns E && decide (c.cre o = some f.id))

/-- The instance `o` exists and has the source `r`. -/
def Live (c : Core U) (s : Sig) : Prop := ∃ i, c.insts[s.obj]? = some i ∧ s.role ∈ i.body.roles

theorem owned_iff {E : Env U} {c : Core U} (hi : InvB E c) {f : Frame} (hf : f ∈ c.frames) {s : Sig} (hl : Live c s)
    (hb : cov E s.role) : s ∈ f.own ↔ f.owns E = true ∧ c.cre s.obj = some f.id := by
  constructor
  · exact (hi.frames f hf).own1 s
  · rintro ⟨h1, h2⟩
    obtain ⟨i, h3, h4⟩ := hl
    rw [cre_eq, creL_some h3] at h2
    exact (hi.frames f hf).own2 h1 s.obj i h3 h2 s.role h4 hb

/-- CheckMutation of a source of the constructor depends only on the instance. -/
theorem blocked_eq {E : Env U} {c : Core U} (hi : InvB E c) {s : Sig} (hl : Live c s) (hb : s.role.base = true) :
    c.blocked s = blk E c s.obj := by
  unfold Core.blocked blk
  cases hf : c.frames with
  | nil => rfl
  | cons f fs =>
    have := owned_iff hi (f := f) (by simp [hf]) hl (cov_base hb)
    simp only
    congr 2
    by_cases h : s ∈ f.own
    · have := this.mp h; simp [h, this]
    · by_cases h1 : f.owns E = true
      · by_cases h2 : c.cre s.obj = some f.id
        · exact absurd (this.mpr ⟨h1, h2⟩) h
        · simp [h, h2]
      · simp [h, h1]

theorem blk_cre {E : Env U} {c : Core U} {o o' : Nat} (h : c.cre o' = c.cre o) : blk E c o' = blk E c o := by
  unfold blk; simp only [h]

theorem Ext.cre {c c' : Core U} (h : Ext c c') {o : Nat} {i : Inst U} (hi : c.insts[o]? = some i) : c'.cre o = c.cre o := by
  obtain ⟨i', h1, h2, _⟩ := h.insts o i hi
  rw [cre_eq, cre_eq, creL_some hi, creL_some h1, h2]

theorem Held.ext {E : Env U} {c c' : Core U} (h : Ext c c') {s : Sig} (hs : Held E c.insts c.frames s) : Held E c'.insts c'.frames s := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨i', k1, _, _⟩ := h.insts s.obj _ (List.getElem?_eq_getElem h1)
  refine ⟨(List.getElem?_eq_some_iff.mp k1).1, fun f' hf' ho hc hr => ?_⟩
  obtain ⟨f, l1, l2, l3, l4⟩ := h.own f' hf'
  have hcre : creL c'.insts s.obj = creL c.insts s.obj := h.cre (List.getElem?_eq_getElem h1)
  exact l4 s (h2 f l1 (by simpa [Frame.owns, l3] using ho) hc (by rw [← hcre, hr, l2]))

/-- The sources that an instance has are held. -/
theorem Live.held {E : Env U} {c : Core U} (hi : InvB E c) {s : Sig} (hl : Live c s) : Held E c.insts c.frames s := by
  refine ⟨by obtain ⟨i, h, _⟩ := hl; exact (List.getElem?_eq_some_iff.mp h).1, fun f hf ho hc hr => ?_⟩
  exact (owned_iff hi hf hl hc).mpr ⟨ho, hr⟩

theorem blk_ext {E : Env U} {c c' : Core U} (h : Ext c c') {o : Nat} {i : Inst U} (hi : c.insts[o]? = some i) :
    blk E c' o = blk E c o := by
  have hs := h.shape
  unfold blk
  rw [h.cre hi, h.untr]
  cases hf : c.frames with
  | nil => rw [hf] at hs; simp at hs; simp [hs]
  | cons f fs =>
    rw [hf] at hs
    cases hf' : c'.frames with
    | nil => rw [hf'] at hs; simp at hs
    | cons f' fs' =>
      rw [hf'] at hs
      simp only [List.map_cons, List.cons.injEq, Frame.shape, Prod.mk.injEq] at hs
      obtain ⟨⟨h1, h2, h3⟩, _⟩ := hs
      simp only [h1, h2, h3, Frame.owns]

theorem blk_false_ext {E : Env U} {c c' : Core U} (h : Ext c c') {o : Nat} (hb : blk E c o = false) :
    blk E c' o = false := by
  cases hi : c.insts[o]? with
  | some i => rw [blk_ext h hi]; exact hb
  | none =>
    have hs := h.shape
    have hc : c.cre o = none := by simp [Core.cre, hi]
    unfold blk at hb ⊢
    rw [h.untr]
    cases hf : c.frames with
    | nil => rw [hf] at hs; simp at hs; simp [hs]
    | cons f fs =>
      rw [hf] at hs hb
      cases hf' : c'.frames with
      | nil => rfl
      | cons f' fs' =>
        rw [hf'] at hs
        simp only [List.map_cons, List.cons.injEq, Frame.shape, Prod.mk.injEq] at hs
        obtain ⟨⟨h1, h2, h3⟩, _⟩ := hs
        simp only [hc, reduceCtorEq, decide_false, Bool.and_false, Bool.not_false, Bool.and_true] at hb
        simp only [h2, h3, hb, Bool.false_and]

/-! ### Changes of the state that keep the invariant -/

theorem inv_step {E : Env U} {c c' : Core U} (hi : InvB E c)
    (hs : c'.frames.map Frame.shape = c.frames.map Frame.shape) (hn : c'.nextRun = c.nextRun) (hu : c'.untracking = c.untracking)
    (hf : ∀ f' ∈ c'.frames, ∃ f ∈ c.frames, f'.id = f.id ∧ f'.kind = f.kind ∧ (∀ s ∈ f.own, s ∈ f'.own) ∧
      (∀ s ∈ f'.own, s ∈ f.own ∨ f.owns E = true ∧ c.cre s.obj = some f.id) ∧
      (∀ x ∈ f'.reads, x ∈ f.reads ∨ x.1.obj < c.insts.length ∧ (f.owns E = true → cov E x.1.role → c.cre x.1.obj ≠ some f.id)))
    (hl : c'.insts.length = c.insts.length)
    (hI : ∀ (o : Nat) (i' : Inst U), c'.insts[o]? = some i' → ∃ i, c.insts[o]? = some i ∧ i'.cre = i.cre ∧ i'.body.tag = i.body.tag ∧
      ∀ r ∈ i'.body.roles, r ∈ i.body.roles ∨ ¬ cov E r ∨
        ∀ f' ∈ c'.frames, f'.owns E = true → i.cre = some f'.id → ⟨o, r⟩ ∈ f'.own)
    (hw : ∀ g' ∈ c'.frames, ∀ w ∈ g'.writes, (∃ g ∈ c.frames, w ∈ g.writes) ∨ Held E c.insts c.frames w) :
    InvB E c' ∧ Ext c c' ∧ (Links c.insts → Links c'.insts) := by
  have hex : ∀ (o : Nat) (i : Inst U), c.insts[o]? = some i → ∃ i', c'.insts[o]? = some i' ∧ i'.cre = i.cre ∧ i'.body.tag = i.body.tag := by
    intro o i h
    have : o < c'.insts.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨j, h1, h2, h3, _⟩ := hI o _ (List.getElem?_eq_getElem this)
    rw [h] at h1; cases h1
    exact ⟨_, List.getElem?_eq_getElem this, h2, h3⟩
  have hcre : ∀ o, creL c'.insts o = creL c.insts o := by
    intro o
    cases h : c.insts[o]? with
    | some i => obtain ⟨i', h1, h2, _⟩ := hex o i h; rw [creL_some h, creL_some h1, h2]
    | none =>
      have : c'.insts[o]? = none := by
        rw [List.getElem?_eq_none_iff] at h ⊢; omega
      simp [creL, h, this]
  have hE : Ext c c' := ⟨hs, hu, hex, by omega, fun f' h' => by
    obtain ⟨f, h1, h2, h3, h4, _⟩ := hf f' h'; exact ⟨f, h1, h2.symm, h3.symm, h4⟩⟩
  refine ⟨⟨by rw [ids_of_shape hs]; exact hi.nodup, fun f' h' => ?_, fun i' h' n hc => ?_, fun g' hg' w hw' => ?_⟩, hE, fun hL o i' h' => ?_⟩
  rotate_left 2
  · rcases hw g' hg' w hw' with ⟨g, h1, h2⟩ | h
    · exact (hi.writes g h1 w h2).ext hE
    · exact h.ext hE
  rotate_left 1
  · obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := hf f' h'
    have hk := hi.frames f h1
    have ho : f'.owns E = f.owns E := by simp [Frame.owns, h3]
    refine ⟨by rw [h2, hn]; exact hk.lt, fun s hs => ?_, fun hw o i' hi' hc r hr hb => ?_, fun x hx => ?_⟩
    · rw [ho, h2, hcre]
      rcases h5 s hs with h | h
      · exact hk.own1 s h
      · exact h
    · obtain ⟨i, k1, k2, k3, k4⟩ := hI o i' hi'
      rcases k4 r hr with h | h | h
      · exact h4 _ (hk.own2 (ho ▸ hw) o i k1 (by rw [← k2, hc, h2]) r h hb)
      · exact absurd hb h
      · exact h f' h' hw (by rw [← k2, hc])
    · rw [hcre, hl, h2, ho]
      rcases h6 x hx with h | h
      · exact hk.reads x h
      · exact h
  · obtain ⟨o, ho⟩ := List.getElem?_of_mem h'
    obtain ⟨i, k1, k2, _⟩ := hI o i' ho
    rw [hn]
    exact hi.cre i (List.mem_of_getElem? k1) n (by rw [← k2, hc])
  · obtain ⟨i, k1, k2, k3, _⟩ := hI o i' h'
    obtain ⟨a, b⟩ := hL o i k1
    refine ⟨fun p hp => ?_, fun u hu => ?_⟩
    · obtain ⟨j, j1, j2, j3⟩ := a p (by rw [← k3, hp])
      obtain ⟨j', l1, l2, l3⟩ := hex p j j1
      exact ⟨j', l1, l3.trans j2, by rw [l2, j3, k2]⟩
    · obtain ⟨j, j1, j2, j3⟩ := b u (by rw [← k3, hu])
      obtain ⟨j', l1, l2, l3⟩ := hex u j j1
      exact ⟨j', l1, l3.trans j2, by rw [l2, j3, k2]⟩

/-- Steps that change neither instances nor frames other than their writes. -/
theorem inst_same {E : Env U} {c c' : Core U} (h : c'.insts = c.insts) : ∀ (o : Nat) (i' : Inst U), c'.insts[o]? = some i' →
    ∃ i, c.insts[o]? = some i ∧ i'.cre = i.cre ∧ i'.body.tag = i.body.tag ∧
      ∀ r ∈ i'.body.roles, r ∈ i.body.roles ∨ ¬ cov E r ∨
        ∀ f' ∈ c'.frames, f'.owns E = true → i.cre = some f'.id → ⟨o, r⟩ ∈ f'.own := by
  intro o i' h'
  rw [h] at h'
  exact ⟨i', h', rfl, rfl, fun r hr => .inl hr⟩

/-- A change of the current run that adds no write. -/
theorem top_writes {c : Core U} {g : Frame → Frame} (hg : ∀ f, (g f).writes = f.writes) :
    ∀ g' ∈ (c.top g).frames, ∀ w ∈ g'.writes, ∃ f ∈ c.frames, w ∈ f.writes := by
  intro g' h w hw
  unfold Core.top at h
  cases hf : c.frames with
  | nil => simp [hf] at h
  | cons f fs =>
    simp only [hf, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact ⟨f, by simp, hg f ▸ hw⟩
    · exact ⟨g', by simp [h], hw⟩

/-! ### Triples -/

/-- What user code can see of the instances: their slots without [[CreationRun]], and the sources. -/
structure View (U : Type) where
  bodies : List (Body U)
  cells : Sig → Cell Val
  gen : Nat

def Core.view (c : Core U) : View U := ⟨c.insts.map (·.body), c.cells, c.gen⟩

/-- A step that starts in a state with `P`: it keeps the invariant; if the current reaction may write the
    instance `o`, it does not throw `state_unsafe_mutation`, and has the result and the effect on the
    instances that it has outside every reaction; and a result satisfies `Q`. -/
def Tri (E : Env U) (o : Nat) (P : Core U → Prop) (m : M U α) (Q : α → Core U → Prop) : Prop :=
  ∀ c, Inv E c → P c → Inv E (m c).2 ∧ Ext c (m c).2 ∧
    (blk E c o = false → (m c).1 ≠ .error .unsafeMutation ∧
      ∀ c', c'.view = c.view → c'.frames = [] → (m c').1 = (m c).1 ∧ (m c').2.view = (m c).2.view ∧ (m c').2.frames = []) ∧
    ∀ a, (m c).1 = .ok a → Q a (m c).2

variable {E : Env U} {o : Nat}

theorem Tri.pure {Q : α → Core U → Prop} (a : α) : Tri E o (Q a) (Pure.pure a : M U α) Q := by
  intro c hi hp
  exact ⟨hi, Ext.refl c, fun _ => ⟨by simp, fun c' h1 h2 => ⟨rfl, h1, h2⟩⟩, fun b hb => by cases hb; exact hp⟩

theorem Tri.fail {P : Core U → Prop} {Q : α → Core U → Prop} (e : Err) (he : e ≠ .unsafeMutation) :
    Tri E o P (fail e : M U α) Q := by
  intro c hi hp
  exact ⟨hi, Ext.refl c, fun _ => ⟨by simp [Pkg20StdlibReactivity04.fail, he], fun c' h1 h2 => ⟨rfl, h1, h2⟩⟩, fun b hb => by cases hb⟩

theorem Tri.bind {P : Core U → Prop} {Q : α → Core U → Prop} {R : β → Core U → Prop} {m : M U α} {f : α → M U β}
    (h1 : Tri E o P m Q) (h2 : ∀ a, Tri E o (Q a) (f a) R) : Tri E o P (m >>= f) R := by
  intro c hi hp
  obtain ⟨a1, a2, a3, a4⟩ := h1 c hi hp
  rcases bind_cases m f c with ⟨e, k1, k2⟩ | ⟨a, k1, k2⟩
  · rw [k2]
    refine ⟨a1, a2, fun hb => ?_, fun b hb => by cases hb⟩
    obtain ⟨b1, b2⟩ := a3 hb
    refine ⟨by rw [k1] at b1; exact fun h => b1 (by simpa using h), fun c' e1 e2 => ?_⟩
    obtain ⟨d1, d2, d3⟩ := b2 c' e1 e2
    rcases bind_cases m f c' with ⟨e', l1, l2⟩ | ⟨a', l1, l2⟩
    · rw [d1, k1] at l1; cases l1
      rw [l2]; exact ⟨rfl, d2, d3⟩
    · rw [d1, k1] at l1; cases l1
  · obtain ⟨g1, g2, g3, g4⟩ := h2 a _ a1 (a4 a k1)
    rw [k2]
    refine ⟨g1, a2.trans g2, fun hb => ?_, g4⟩
    obtain ⟨b1, b2⟩ := a3 hb
    obtain ⟨m1, m2⟩ := g3 (blk_false_ext a2 hb)
    refine ⟨m1, fun c' e1 e2 => ?_⟩
    obtain ⟨d1, d2, d3⟩ := b2 c' e1 e2
    rcases bind_cases m f c' with ⟨e', l1, l2⟩ | ⟨a', l1, l2⟩
    · rw [d1, k1] at l1; cases l1
    · rw [d1, k1] at l1; cases l1
      rw [l2]; exact m2 _ d2 d3

theorem Tri.mono {P P' : Core U → Prop} {Q Q' : α → Core U → Prop} {m : M U α} (h : Tri E o P m Q)
    (hp : ∀ c, P' c → P c) (hq : ∀ a c, Q a c → Q' a c) : Tri E o P' m Q' := by
  intro c hi h'
  obtain ⟨a1, a2, a3, a4⟩ := h c hi (hp c h')
  exact ⟨a1, a2, a3, fun a ha => hq a _ (a4 a ha)⟩

/-- An assertion that no step invalidates. -/
def Stable (R : Core U → Prop) : Prop := ∀ c c', Ext c c' → R c → R c'

theorem Tri.frame {P R : Core U → Prop} {Q : α → Core U → Prop} {m : M U α} (h : Tri E o P m Q) (hr : Stable R) :
    Tri E o (fun c => P c ∧ R c) m (fun a c => Q a c ∧ R c) := by
  intro c hi hp
  obtain ⟨a1, a2, a3, a4⟩ := h c hi hp.1
  exact ⟨a1, a2, a3, fun a ha => ⟨a4 a ha, hr c _ a2 hp.2⟩⟩

theorem Tri.each {γ : Type} {P : Core U → Prop} {f : γ → M U Unit} {l : List γ}
    (h : ∀ x ∈ l, Tri E o P (f x) (fun _ => P)) : Tri E o P (each f l) (fun _ => P) := by
  induction l with
  | nil => exact Tri.pure (Q := fun _ => P) ()
  | cons x l ih => exact (h x (by simp)).bind fun _ => ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Tri.when {P : Core U → Prop} {b : Bool} {m : M U Unit} (h : Tri E o P m (fun _ => P)) :
    Tri E o P (when b m) (fun _ => P) := by
  unfold Pkg20StdlibReactivity04.when; split
  · exact h
  · exact Tri.pure (Q := fun _ => P) _

/-- A step that changes nothing. -/
theorem Tri.ro {P : Core U → Prop} {Q : α → Core U → Prop} {m : M U α} (h1 : ∀ c, (m c).2 = c)
    (h2 : ∀ c, (m c).1 ≠ .error .unsafeMutation) (h3 : ∀ c c', c'.view = c.view → (m c').1 = (m c).1)
    (h4 : ∀ c a, P c → (m c).1 = .ok a → Q a c) : Tri E o P m Q := by
  intro c hi hp
  rw [h1]
  exact ⟨hi, Ext.refl c, fun _ => ⟨h2 c, fun c' e1 e2 => ⟨h3 c c' e1, by rw [h1]; exact e1, by rw [h1]; exact e2⟩⟩, fun a ha => h4 c a hp ha⟩

/-- The instance `x` exists with the tag `t` and was created by the run that created `o`. -/
def Peer (o x : Nat) (t : Tag) (c : Core U) : Prop :=
  ∃ i j, c.insts[o]? = some i ∧ c.insts[x]? = some j ∧ j.body.tag = t ∧ j.cre = i.cre

theorem peer_stable (o x : Nat) (t : Tag) : Stable (Peer (U := U) o x t) := by
  rintro c c' h ⟨i, j, h1, h2, h3, h4⟩
  obtain ⟨i', a1, a2, _⟩ := h.insts o i h1
  obtain ⟨j', b1, b2, b3⟩ := h.insts x j h2
  exact ⟨i', j', a1, b1, b3.trans h3, by rw [b2, h4, a2]⟩

theorem Peer.live {x : Nat} {t : Tag} {c : Core U} (h : Peer o x t c) {r : Role} (hr : r ∈ t.base) : Live c ⟨x, r⟩ := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  exact ⟨j, h2, Tag.base_roles _ _ (h3 ▸ hr)⟩

theorem Peer.cre {x : Nat} {t : Tag} {c : Core U} (h : Peer o x t c) : c.cre x = c.cre o := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  rw [cre_eq, cre_eq, creL_some h1, creL_some h2, h4]

/-- Two instances of the same `SvelteURL`. -/
theorem Peer.url_params {x p : Nat} {c : Core U} (hi : Links c.insts) (h : Peer o x (.url p) c) : Peer o p (.params (some x)) c := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  obtain ⟨k, k1, k2, k3⟩ := (hi x j h2).1 p h3
  exact ⟨i, k, h1, k1, k2, by rw [k3, h4]⟩

theorem Peer.params_url {x u : Nat} {c : Core U} (hi : Links c.insts) (h : Peer o x (.params (some u)) c) : Peer o u (.url x) c := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  obtain ⟨k, k1, k2, k3⟩ := (hi x j h2).2 u h3
  exact ⟨i, k, h1, k1, k2, by rw [k3, h4]⟩

/-! ### The primitives -/

theorem top_shape (c : Core U) (g : Frame → Frame) (hg : ∀ f, (g f).shape = f.shape) :
    (c.top g).frames.map Frame.shape = c.frames.map Frame.shape := by
  unfold Core.top; cases c.frames <;> simp [hg]

theorem top_mem {c : Core U} {g : Frame → Frame} {f' : Frame} (h : f' ∈ (c.top g).frames) :
    (∃ f fs, c.frames = f :: fs ∧ f' = g f) ∨ f' ∈ c.frames := by
  unfold Core.top at h
  cases hf : c.frames with
  | nil => simp [hf] at h
  | cons f fs =>
    simp only [hf, List.mem_cons] at h
    rcases h with h | h
    · exact .inl ⟨f, fs, rfl, h⟩
    · exact .inr (List.mem_cons_of_mem _ h)

theorem view_outside {c c' : Core U} (h : c'.view = c.view) : c'.cells = c.cells ∧ c'.gen = c.gen ∧
    ∀ (o : Nat), (c'.insts[o]?).map Inst.body = (c.insts[o]?).map Inst.body := by
  simp only [Core.view, View.mk.injEq] at h
  refine ⟨h.2.1, h.2.2, fun o => ?_⟩
  have := congrArg (·[o]?) h.1
  simpa using this

theorem top_nil {c : Core U} (g : Frame → Frame) (h : c.frames = []) : (c.top g).frames = [] := by simp [Core.top, h]

@[simp] theorem top_view (c : Core U) (g : Frame → Frame) : (c.top g).view = c.view := rfl
@[simp] theorem top_insts (c : Core U) (g : Frame → Frame) : (c.top g).insts = c.insts := rfl
@[simp] theorem top_untracking (c : Core U) (g : Frame → Frame) : (c.top g).untracking = c.untracking := rfl
@[simp] theorem top_nextRun (c : Core U) (g : Frame → Frame) : (c.top g).nextRun = c.nextRun := rfl

theorem get_inv {c : Core U} (hi : InvB E c) {s : Sig} (hl : Live c s) :
    InvB E (get s c).2 ∧ Ext c (get s c).2 ∧ (Links c.insts → Links (get s c).2.insts) ∧ (get s c).2.insts = c.insts := by
  have hlen : s.obj < c.insts.length := by obtain ⟨i, h, _⟩ := hl; exact (List.getElem?_eq_some_iff.mp h).1
  unfold get
  by_cases ht : c.tracking = true
  · simp only [ht, ↓reduceIte]
    have := inv_step (c' := c.top fun f => if s ∈ f.own ∨ s ∈ f.reads.map (·.1) then f
        else { f with reads := f.reads ++ [(s, (c.cells s).ver)] }) hi
      (top_shape _ _ fun f => by split <;> rfl) rfl rfl (fun f' hf' => ?_) rfl (inst_same rfl)
      (fun g' hg' w hw => .inl (top_writes (fun f => by split <;> rfl) g' hg' w hw))
    · exact ⟨this.1, this.2.1, this.2.2, rfl⟩
    · rcases top_mem hf' with ⟨f, fs, h1, h2⟩ | h
      · have hf : f ∈ c.frames := by simp [h1]
        refine ⟨f, hf, ?_⟩
        subst h2
        split
        · exact ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
        · rename_i hno
          refine ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun x hx => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact .inl hx
          · subst hx
            refine .inr ⟨hlen, fun ho hb hc => hno (.inl ?_)⟩
            exact (owned_iff hi hf hl hb).mpr ⟨ho, hc⟩
      · exact ⟨f', h, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
  · simp only [ht]
    exact ⟨hi, Ext.refl c, id, rfl⟩

/-- Get of a source of an instance; `I` is the list of the instances, which it does not change. -/
theorem Tri.get {s : Sig} (I : List (Inst U)) :
    Tri E o (fun c => c.insts = I ∧ Live c s) (get s) (fun _ c => c.insts = I) := by
  rintro c hi ⟨h1, hl⟩
  obtain ⟨a, b, l, d⟩ := get_inv hi.toInvB hl
  refine ⟨⟨a, l hi.links⟩, b, fun _ => ⟨by simp [Pkg20StdlibReactivity04.get], fun c' e1 e2 => ?_⟩, fun _ _ => d.trans h1⟩
  obtain ⟨v1, _, _⟩ := view_outside e1
  have : c'.tracking = false := by simp [Core.tracking, e2]
  simp only [Pkg20StdlibReactivity04.get, v1, this]
  refine ⟨trivial, ?_, e2⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> simpa using e1

theorem Tri.get' {s : Sig} {R : Core U → Prop} (hr : Stable R) :
    Tri E o (fun c => Live c s ∧ R c) (Pkg20StdlibReactivity04.get s) (fun _ => R) := by
  intro c hi hp
  obtain ⟨a, b, l, d⟩ := Tri.get (E := E) (o := o) (s := s) c.insts c hi ⟨rfl, hp.1⟩
  exact ⟨a, b, l, fun _ _ => hr c _ b hp.2⟩

theorem Tri.check {s : Sig} {t : Tag} (hr : s.role ∈ t.base) :
    Tri E o (Peer o s.obj t) (check s) (fun _ => Peer o s.obj t) := by
  intro c hi hp
  have hb : c.blocked s = blk E c o := by
    rw [blocked_eq hi.toInvB (hp.live hr) (Tag.base_base _ _ hr), blk_cre hp.cre]
  have h2 : (Pkg20StdlibReactivity04.check s c).2 = c := by unfold Pkg20StdlibReactivity04.check; split <;> rfl
  rw [h2]
  refine ⟨hi, Ext.refl c, fun h => ?_, fun _ _ => hp⟩
  have h1 : (Pkg20StdlibReactivity04.check s c).1 = .ok () := by simp [Pkg20StdlibReactivity04.check, hb, h]
  rw [h1]
  refine ⟨by simp, fun c' e1 e2 => ?_⟩
  have : c'.blocked s = false := by simp [Core.blocked, e2]
  simp [Pkg20StdlibReactivity04.check, this, e1, e2]

theorem iset_fields (s : Sig) (v : Val) (c : Core U) : (iset s v c).2.insts = c.insts ∧
    (iset s v c).2.nextRun = c.nextRun ∧ (iset s v c).2.untracking = c.untracking ∧ (iset s v c).2.gen = c.gen := by
  unfold iset; simp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem Tri.iset {R : Core U → Prop} (hr : Stable R) {s : Sig} (v : Val) (hl : ∀ c, Inv E c → R c → Held E c.insts c.frames s) :
    Tri E o R (iset s v) (fun _ => R) := by
  intro c hi hp
  have key : InvB E (Pkg20StdlibReactivity04.iset s v c).2 ∧ Ext c (Pkg20StdlibReactivity04.iset s v c).2 ∧
      (Links c.insts → Links (Pkg20StdlibReactivity04.iset s v c).2.insts) := by
    unfold Pkg20StdlibReactivity04.iset; simp only
    split
    · exact ⟨hi.toInvB, Ext.refl c, id⟩
    · refine inv_step hi.toInvB (top_shape _ _ fun f => by split <;> rfl) rfl rfl (fun f' hf' => ?_) rfl (inst_same rfl) (fun g' hg' w hw => ?_)
      rotate_left
      · rcases top_mem hg' with ⟨f, fs, h1, h2⟩ | h
        · subst h2
          have hf : f ∈ c.frames := by simp at h1; simp [h1]
          split at hw
          · simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | hw
            · exact .inl ⟨f, hf, hw⟩
            · subst hw; exact .inr (hl c hi hp)
          · exact .inl ⟨f, hf, hw⟩
        · exact .inl ⟨g', h, hw⟩
      rcases top_mem hf' with ⟨f, fs, h1, h2⟩ | h
      · subst h2
        refine ⟨f, by simp at h1; simp [h1], ?_⟩
        split <;> exact ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
      · exact ⟨f', h, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
  refine ⟨⟨key.1, key.2.2 hi.links⟩, key.2.1, fun _ => ⟨by simp [Pkg20StdlibReactivity04.iset], fun c' e1 e2 => ⟨rfl, ?_, ?_⟩⟩,
    fun _ _ => hr c _ key.2.1 hp⟩
  · obtain ⟨v1, _, _⟩ := view_outside e1
    simp only [Pkg20StdlibReactivity04.iset, v1]
    split
    · exact e1
    · simp only [top_view]
      simp only [Core.view, View.mk.injEq] at e1 ⊢
      exact ⟨e1.1, trivial, e1.2.2⟩
  · unfold Pkg20StdlibReactivity04.iset; simp only
    split
    · exact e2
    · exact top_nil _ e2

theorem Tri.increment {R : Core U → Prop} (hr : Stable R) {s : Sig} (hl : ∀ c, Inv E c → R c → Held E c.insts c.frames s) :
    Tri E o R (increment s) (fun _ => R) := by
  intro c hi hp
  obtain ⟨a, b, d, e⟩ := Tri.iset (E := E) (o := o) hr (Pkg20StdlibReactivity04.next (c.cells s).val) hl c hi hp
  refine ⟨a, b, fun h => ⟨(d h).1, fun c' e1 e2 => ?_⟩, e⟩
  have := (d h).2 c' e1 e2
  obtain ⟨v1, _, _⟩ := view_outside e1
  simp only [Pkg20StdlibReactivity04.increment, v1] at this ⊢
  exact this

theorem update_get (x : Nat) (g : Body U → Body U) (c : Core U) (k : Nat) :
    (update x g c).2.insts[k]? = (c.insts[k]?).map fun i => if x = k then { i with body := g i.body } else i := by
  simp only [update, List.getElem?_modify]
  cases c.insts[k]? <;> simp

theorem update_view (x : Nat) (g : Body U → Body U) (c c' : Core U) (h : c'.view = c.view) :
    (update x g c').2.view = (update x g c).2.view := by
  have hm : ∀ c : Core U, (update x g c).2.insts.map (·.body) = (c.insts.map (·.body)).modify x g := by
    intro c
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map, update_get, List.getElem?_modify, Option.map_map]
    cases c.insts[k]? <;> simp
    split <;> rfl
  simp only [Core.view, View.mk.injEq] at h ⊢
  rw [hm, hm, h.1]
  exact ⟨rfl, h.2.1, h.2.2⟩

theorem Tri.update {R : Core U → Prop} (hr : Stable R) (x : Nat) (g : Body U → Body U) (ht : ∀ b, (g b).tag = b.tag)
    (hg : ∀ b, ∀ r ∈ (g b).roles, r ∈ b.roles) : Tri E o R (update x g) (fun _ => R) := by
  intro c hi hp
  have key : InvB E (Pkg20StdlibReactivity04.update x g c).2 ∧ Ext c (Pkg20StdlibReactivity04.update x g c).2 ∧
      (Links c.insts → Links (Pkg20StdlibReactivity04.update x g c).2.insts) := by
    refine inv_step hi.toInvB rfl rfl rfl (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩)
      (by simp [Pkg20StdlibReactivity04.update]) (fun k i' h' => ?_) (fun g hg w hw => .inl ⟨g, hg, hw⟩)
    rw [update_get] at h'
    cases hk : c.insts[k]? with
    | none => simp [hk] at h'
    | some i =>
      simp only [hk, Option.map_some, Option.some.injEq] at h'
      subst h'
      refine ⟨i, rfl, ?_⟩
      split
      · exact ⟨rfl, ht _, fun r hr => .inl (hg _ r hr)⟩
      · exact ⟨rfl, rfl, fun r hr => .inl hr⟩
  exact ⟨⟨key.1, key.2.2 hi.links⟩, key.2.1, fun _ => ⟨by simp [Pkg20StdlibReactivity04.update],
    fun c' e1 e2 => ⟨rfl, update_view x g c c' e1, e2⟩⟩, fun _ _ => hr c _ key.2.1 hp⟩

theorem adopt_shape (n : Option Nat) (s : Sig) (f : Frame) : (f.adopt E n s).shape = f.shape := by
  unfold Frame.adopt; split <;> rfl

theorem createInstance_frames (s : Sig) (v : Val) (c : Core U) :
    (createInstance E s v c).2.frames.map Frame.shape = c.frames.map Frame.shape ∧
    ∀ f' ∈ (createInstance E s v c).2.frames, ∃ f ∈ c.frames, (f' = f ∧ E.rule = .written ∨ f' = f.adopt E (c.cre s.obj) s) := by
  unfold createInstance; simp only
  cases E.rule with
  | written =>
    refine ⟨top_shape _ _ (adopt_shape _ _), fun f' hf' => ?_⟩
    rcases top_mem hf' with ⟨f, fs, h1, h2⟩ | h
    · exact ⟨f, by simp at h1; simp [h1], .inr h2⟩
    · exact ⟨f', h, .inl ⟨rfl, rfl⟩⟩
  | fixed =>
    refine ⟨by simp [List.map_map, Function.comp_def, adopt_shape], fun f' hf' => ?_⟩
    simp only [List.mem_map] at hf'
    obtain ⟨f, h1, h2⟩ := hf'
    exact ⟨f, h1, .inr h2.symm⟩

theorem createInstance_fields (s : Sig) (v : Val) (c : Core U) :
    (createInstance E s v c).2.insts = c.insts ∧ (createInstance E s v c).2.nextRun = c.nextRun ∧
    (createInstance E s v c).2.untracking = c.untracking ∧ (createInstance E s v c).2.gen = c.gen ∧
    (createInstance E s v c).2.cells = setCell c.cells s ⟨v, 0⟩ := by
  unfold createInstance; simp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CreateInstanceSource and the entry of the new source in the slots of its instance. -/
theorem add_inv {c : Core U} (hi : Inv E c) (x : Nat) (r : Role) (hb : r.base = false) (v : Val) (g : Body U → Body U)
    (ht : ∀ b, (g b).tag = b.tag) (hg : ∀ b, ∀ r' ∈ (g b).roles, r' ∈ b.roles ∨ r' = r) :
    Inv E (update x g (createInstance E ⟨x, r⟩ v c).2).2 ∧ Ext c (update x g (createInstance E ⟨x, r⟩ v c).2).2 := by
  obtain ⟨f1, f2⟩ := createInstance_frames (E := E) ⟨x, r⟩ v c
  obtain ⟨g1, g2, g3, g4, g5⟩ := createInstance_fields (E := E) ⟨x, r⟩ v c
  have key := inv_step (c' := (update x g (createInstance E ⟨x, r⟩ v c).2).2) hi.toInvB f1 g2 g3 (fun f' hf' => ?_)
    (by simp [update, g1]) (fun k i' h' => ?_) (fun g' hg' w hw => ?_)
  rotate_right
  · obtain ⟨f, h1, h2⟩ := f2 g' hg'
    refine .inl ⟨f, h1, ?_⟩
    rcases h2 with ⟨h2, _⟩ | h2 <;> subst h2
    · exact hw
    · unfold Frame.adopt at hw; split at hw <;> exact hw
  · exact ⟨⟨key.1, key.2.2 hi.links⟩, key.2.1⟩
  · obtain ⟨f, h1, h2⟩ := f2 f' hf'
    refine ⟨f, h1, ?_⟩
    rcases h2 with ⟨h2, _⟩ | h2
    · subst h2; exact ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
    · subst h2
      unfold Frame.adopt; split
      · rename_i h
        refine ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun s hs => ?_, fun _ h => .inl h⟩
        rcases List.mem_cons.mp hs with hs | hs
        · subst hs; exact .inr ⟨h.2.1, h.1⟩
        · exact .inl hs
      · exact ⟨rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h => .inl h⟩
  · rw [update_get, g1] at h'
    cases hk : c.insts[k]? with
    | none => simp [hk] at h'
    | some i =>
      simp only [hk, Option.map_some, Option.some.injEq] at h'
      subst h'
      refine ⟨i, rfl, ?_⟩
      split
      · rename_i hxk
        subst hxk
        refine ⟨rfl, ht _, fun r' hr' => ?_⟩
        rcases hg _ r' hr' with h | h
        · exact .inl h
        · subst h
          refine .inr ?_
          cases hR : E.rule with
          | written => exact .inl (by simp [cov, hR, hb])
          | fixed =>
            by_cases how : r'.ownable E = true
            rotate_left
            · exact .inl fun h => how h.2
            refine .inr fun f' hf' ho hc => ?_
            obtain ⟨f, h1, h2⟩ := f2 f' hf'
            rcases h2 with ⟨_, h2⟩ | h2
            · rw [hR] at h2; cases h2
            · subst h2
              have hid : (f.adopt E (c.cre x) ⟨x, r'⟩).id = f.id := by
                have := adopt_shape (E := E) (c.cre x) ⟨x, r'⟩ f; simp only [Frame.shape, Prod.mk.injEq] at this; exact this.1
              have hkind : (f.adopt E (c.cre x) ⟨x, r'⟩).kind = f.kind := by
                have := adopt_shape (E := E) (c.cre x) ⟨x, r'⟩ f; simp only [Frame.shape, Prod.mk.injEq] at this; exact this.2.1
              rw [hid] at hc
              have ho' : f.owns E = true := by simpa [Frame.owns, hkind] using ho
              have hcre : c.cre x = some f.id := by rw [cre_eq, creL_some hk]; exact hc
              unfold Frame.adopt
              simp [hcre, ho', how]
      · exact ⟨rfl, rfl, fun r hr => .inl hr⟩

theorem createInstance_view (s : Sig) (v : Val) (c c' : Core U) (h : c'.view = c.view) :
    (createInstance E s v c').2.view = (createInstance E s v c).2.view := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := createInstance_fields (E := E) s v c
  obtain ⟨k1, k2, k3, k4, k5⟩ := createInstance_fields (E := E) s v c'
  simp only [Core.view, View.mk.injEq] at h ⊢
  rw [g1, k1, g4, k4, g5, k5, h.2.1]
  exact ⟨h.1, rfl, h.2.2⟩

theorem createInstance_nil (s : Sig) (v : Val) (c : Core U) (h : c.frames = []) : (createInstance E s v c).2.frames = [] := by
  unfold createInstance; simp only; split <;> simp [Core.top, h]

/-! ### Independence of the runs in progress -/

/-- The step has the same result and the same effect on the instances whichever runs are in progress, and
    whether or not Untracking is true. -/
def Par (m : M U α) : Prop := ∀ c c', c'.view = c.view → (m c').1 = (m c).1 ∧ (m c').2.view = (m c).2.view

theorem Par.pure (a : α) : Par (Pure.pure a : M U α) := fun _ _ h => ⟨rfl, h⟩
theorem Par.fail (e : Err) : Par (fail e : M U α) := fun _ _ h => ⟨rfl, h⟩

theorem Par.bind {m : M U α} {f : α → M U β} (h1 : Par m) (h2 : ∀ a, Par (f a)) : Par (m >>= f) := by
  intro c c' h
  obtain ⟨a, b⟩ := h1 c c' h
  rcases bind_cases m f c with ⟨e, k1, k2⟩ | ⟨x, k1, k2⟩ <;> rcases bind_cases m f c' with ⟨e', l1, l2⟩ | ⟨x', l1, l2⟩ <;>
    rw [a, k1] at l1 <;> cases l1 <;> rw [k2, l2]
  · exact ⟨rfl, b⟩
  · exact h2 _ _ _ b

theorem Par.get (s : Sig) : Par (U := U) (get s) := by
  intro c c' h
  have h' := h
  simp only [Core.view, View.mk.injEq] at h
  refine ⟨by simp [Pkg20StdlibReactivity04.get, h.2.1], ?_⟩
  unfold Pkg20StdlibReactivity04.get; simp only
  split <;> split <;> simpa using h'

theorem slots_view {c c' : Core U} (h : c'.view = c.view) (x : Nat) : (slots x c').1 = (slots x c).1 := by
  have := (view_outside h).2.2 x
  unfold slots
  cases h1 : c'.insts[x]? <;> cases h2 : c.insts[x]? <;> simp [h1, h2] at this ⊢
  exact this

theorem slots_state (x : Nat) (c : Core U) : (slots x c).2 = c := by unfold slots; split <;> rfl

theorem Par.slots (x : Nat) : Par (U := U) (slots x) := fun c c' h => ⟨slots_view h x, by rw [slots_state, slots_state]; exact h⟩
theorem Par.version (s : Sig) : Par (U := U) (version s) := fun c c' h =>
  ⟨by simp [Pkg20StdlibReactivity04.version, (view_outside h).1], h⟩
theorem Par.peek (s : Sig) : Par (U := U) (peek s) := fun c c' h =>
  ⟨by simp [Pkg20StdlibReactivity04.peek, (view_outside h).1], h⟩

theorem Par.each {γ : Type} {f : γ → M U Unit} (h : ∀ x, Par (f x)) (l : List γ) : Par (each f l) := by
  induction l with
  | nil => exact Par.pure _
  | cons x l ih => exact (h x).bind fun _ => ih

theorem coll_eq (x : Nat) (c : Core U) : coll x c = ((match (slots x c).1 with
    | .ok (.map m) => .ok m
    | .ok (.set m) => .ok m
    | .ok _ => .error .typeError
    | .error e => .error e), c) := by
  show M.bind (slots x) (fun | .map m => Pure.pure m | .set m => Pure.pure m | _ => fail .typeError) c = _
  have h2 := slots_state x c
  rcases h : slots x c with ⟨r, c'⟩
  rw [h] at h2
  cases h2
  simp only [M.bind, h]
  cases r with
  | error e => rfl
  | ok b => cases b <;> rfl

theorem Par.coll (x : Nat) : Par (U := U) (coll x) := by
  intro c c' h
  rw [coll_eq, coll_eq, slots_view h]
  exact ⟨rfl, h⟩

theorem newKey_eq (x : Nat) (k v : Val) (c : Core U) : newKey E x k v c = (.ok c.gen,
    (update x (Body.onColl fun m => { m with ks := m.ks ++ [(k, c.gen)] })
      (createInstance E ⟨x, .key k c.gen⟩ v { c with gen := c.gen + 1 }).2).2) := rfl

theorem gen_view {c c' : Core U} (h : c'.view = c.view) :
    ({ c' with gen := c'.gen + 1 } : Core U).view = ({ c with gen := c.gen + 1 } : Core U).view := by
  simp only [Core.view, View.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, by rw [h.2.2]⟩

theorem Par.newKey (x : Nat) (k v : Val) : Par (newKey E x k v) := by
  intro c c' h
  have hg := (view_outside h).2.1
  have h' := gen_view h
  simp only [newKey_eq, hg] at h' ⊢
  exact ⟨trivial, update_view _ _ _ _ (createInstance_view _ _ _ _ h')⟩

theorem Par.construct (b : Body U) : Par (construct E b) := by
  have hc : ∀ (s : Sig) (v : Val) (c c' : Core U), c'.view = c.view → (createSource E s v c').2.view = (createSource E s v c).2.view := by
    intro s v c c' h
    simp only [createSource, top_view]
    simp only [Core.view, View.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2.1], h.2.2⟩
  have he : ∀ (o : Nat) (l : List (Role × Val)) (c c' : Core U), c'.view = c.view →
      (Pkg20StdlibReactivity04.each (fun p => createSource E ⟨o, p.1⟩ p.2) l c').2.view =
      (Pkg20StdlibReactivity04.each (fun p => createSource E ⟨o, p.1⟩ p.2) l c).2.view := by
    intro o l
    induction l with
    | nil => exact fun _ _ h => h
    | cons p l ih => exact fun c c' h => ih _ _ (hc _ _ _ _ h)
  intro c c' h
  have hl : c'.insts.length = c.insts.length := by
    simp only [Core.view, View.mk.injEq] at h
    simpa using congrArg List.length h.1
  refine ⟨by simp [Pkg20StdlibReactivity04.construct, hl], ?_⟩
  simp only [Pkg20StdlibReactivity04.construct, hl]
  apply he
  simp only [Core.view, View.mk.injEq, alloc, List.map_append] at h ⊢
  exact ⟨by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-! ### Dependencies -/

def Core.rds (c : Core U) : List (List (Sig × Nat)) := c.frames.map (·.reads)

/-- The dependencies `l` recorded for the current run. -/
def addTop (l : List (Sig × Nat)) : List (List (Sig × Nat)) → List (List (Sig × Nat))
  | [] => []
  | r :: rs => (r ++ l) :: rs

@[simp] theorem addTop_nil (R : List (List (Sig × Nat))) : addTop [] R = R := by cases R <;> simp [addTop]
theorem addTop_addTop (l l' : List (Sig × Nat)) (R : List (List (Sig × Nat))) : addTop l' (addTop l R) = addTop (l ++ l') R := by
  cases R <;> simp [addTop]

/-- The step records only dependencies of the current run on sources of the instances `S`, and none while
    IsTrackingContext is false. -/
def Rd (S : List Nat) (m : M U α) : Prop := ∀ c, (m c).2.tracking = c.tracking ∧
  ∃ l, (∀ x ∈ l, x.1.obj ∈ S ∧ c.tracking = true) ∧ (m c).2.rds = addTop l c.rds

variable {S : List Nat}

theorem Rd.quiet {m : M U α} (h : ∀ c, (m c).2.tracking = c.tracking ∧ (m c).2.rds = c.rds) : Rd S m := fun c =>
  ⟨(h c).1, [], by simp, by simp [(h c).2]⟩

theorem Rd.pure (a : α) : Rd S (Pure.pure a : M U α) := Rd.quiet fun _ => ⟨rfl, rfl⟩
theorem Rd.fail (e : Err) : Rd S (fail e : M U α) := Rd.quiet fun _ => ⟨rfl, rfl⟩

theorem Rd.bind {m : M U α} {f : α → M U β} (h1 : Rd S m) (h2 : ∀ a, Rd S (f a)) : Rd S (m >>= f) := by
  intro c
  obtain ⟨a, l, b, d⟩ := h1 c
  rcases bind_cases m f c with ⟨e, k1, k2⟩ | ⟨x, k1, k2⟩
  · rw [k2]; exact ⟨a, l, b, d⟩
  · rw [k2]
    obtain ⟨a', l', b', d'⟩ := h2 x (m c).2
    refine ⟨a'.trans a, l ++ l', fun y hy => ?_, by rw [d', d, addTop_addTop]⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact b y hy
    · exact ⟨(b' y hy).1, a ▸ (b' y hy).2⟩

theorem Rd.mono {S' : List Nat} {m : M U α} (h : Rd S m) (hs : ∀ x ∈ S, x ∈ S') : Rd S' m := fun c => by
  obtain ⟨a, l, b, d⟩ := h c
  exact ⟨a, l, fun x hx => ⟨hs _ (b x hx).1, (b x hx).2⟩, d⟩

theorem top_tracking (c : Core U) (g : Frame → Frame) : (c.top g).tracking = c.tracking := by
  unfold Core.top Core.tracking; cases c.frames <;> rfl

theorem top_rds (c : Core U) (g : Frame → Frame) (h : ∀ f, (g f).reads = f.reads) : (c.top g).rds = c.rds := by
  unfold Core.top Core.rds; cases c.frames <;> simp [h]

theorem Rd.get {s : Sig} (hs : s.obj ∈ S) : Rd (U := U) S (get s) := by
  intro c
  unfold Pkg20StdlibReactivity04.get
  by_cases ht : c.tracking = true
  · simp only [ht, ↓reduceIte]
    refine ⟨(top_tracking _ _).trans ht, ?_⟩
    cases hf : c.frames with
    | nil => simp [Core.tracking, hf] at ht
    | cons f fs =>
      by_cases h : s ∈ f.own ∨ s ∈ f.reads.map (·.1)
      · exact ⟨[], by simp, by simp only [Core.top, Core.rds, hf, h, ↓reduceIte, addTop_nil]⟩
      · exact ⟨[(s, (c.cells s).ver)], by simp [hs], by simp only [Core.top, Core.rds, hf, h, ↓reduceIte]; rfl⟩
  · have ht' : c.tracking = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, [], by simp, by simp⟩

theorem Rd.check (s : Sig) : Rd (U := U) S (check s) := Rd.quiet fun c => by unfold Pkg20StdlibReactivity04.check; split <;> exact ⟨rfl, rfl⟩

theorem Rd.iset (s : Sig) (v : Val) : Rd (U := U) S (iset s v) := Rd.quiet fun c => by
  unfold Pkg20StdlibReactivity04.iset; simp only; split
  · exact ⟨rfl, rfl⟩
  · exact ⟨top_tracking _ _, top_rds _ _ fun f => by split <;> rfl⟩

theorem Rd.increment (s : Sig) : Rd (U := U) S (increment s) := fun c => Rd.iset s _ c
theorem Rd.slots (x : Nat) : Rd (U := U) S (slots x) := Rd.quiet fun c => by rw [slots_state]; exact ⟨rfl, rfl⟩
theorem Rd.coll (x : Nat) : Rd (U := U) S (coll x) := Rd.quiet fun c => by rw [coll_eq]; exact ⟨rfl, rfl⟩
theorem Rd.version (s : Sig) : Rd (U := U) S (version s) := Rd.quiet fun _ => ⟨rfl, rfl⟩
theorem Rd.peek (s : Sig) : Rd (U := U) S (peek s) := Rd.quiet fun _ => ⟨rfl, rfl⟩
theorem Rd.update (x : Nat) (g : Body U → Body U) : Rd S (update x g) := Rd.quiet fun _ => ⟨rfl, rfl⟩

theorem adopt_reads (n : Option Nat) (s : Sig) (f : Frame) : (f.adopt E n s).reads = f.reads := by
  unfold Frame.adopt; split <;> rfl

theorem createInstance_rds (s : Sig) (v : Val) (c : Core U) :
    (createInstance E s v c).2.tracking = c.tracking ∧ (createInstance E s v c).2.rds = c.rds := by
  unfold createInstance; simp only; split
  · exact ⟨top_tracking _ _, top_rds _ _ fun f => adopt_reads _ _ f⟩
  · refine ⟨by simp [Core.tracking], ?_⟩
    simp only [Core.rds, List.map_map]
    exact List.map_congr_left fun f _ => adopt_reads _ _ f

theorem Rd.newKey (x : Nat) (k v : Val) : Rd S (newKey E x k v) := Rd.quiet fun c => by
  rw [newKey_eq]
  exact createInstance_rds (E := E) ⟨x, .key k c.gen⟩ v { c with gen := c.gen + 1 }

theorem Rd.each {γ : Type} {f : γ → M U Unit} (h : ∀ x, Rd S (f x)) (l : List γ) : Rd S (each f l) := by
  induction l with
  | nil => exact Rd.pure _
  | cons x l ih => exact (h x).bind fun _ => ih

theorem Rd.when {b : Bool} {m : M U Unit} (h : Rd S m) : Rd S (when b m) := by
  unfold Pkg20StdlibReactivity04.when; split
  · exact h
  · exact Rd.pure _

theorem Rd.createSource (s : Sig) (v : Val) : Rd S (createSource E s v) := Rd.quiet fun c =>
  ⟨top_tracking _ _, top_rds _ _ fun f => by split <;> rfl⟩

theorem Rd.construct (b : Body U) : Rd S (construct E b) := by
  intro c
  exact Rd.each (S := S) (fun p => Rd.createSource (E := E) ⟨c.insts.length, p.1⟩ p.2) (b.initial E) (alloc b c).2

end Pkg20StdlibReactivity04
end SvelteStdlib
