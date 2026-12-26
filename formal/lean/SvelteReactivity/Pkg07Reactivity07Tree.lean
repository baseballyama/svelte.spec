/-
  Annex D.1, package 07-reactivity-07: the invariant of the effect tree, and what a step of the machine
  (`Pkg07Reactivity07Machine.lean`) can change (`Fr`).

  Clause references: sec-reactivity-effect-records, sec-destroyeffect, sec-markreactions, sec-scheduleeffect.
-/
import SvelteReactivity.Pkg07Reactivity07Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-! ### Positions -/

/-- `p` comes before `q` in a depth-first, pre-order traversal: `p` is a proper prefix of `q`, or they differ
  first at a place where `p` has the smaller number (sec-reactivity-effect-records). -/
def Prec : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: p, b :: q => a < b ∨ (a = b ∧ Prec p q)

/-- `p` comes before `q` and is not a prefix of it. -/
def Left : List Nat → List Nat → Prop
  | a :: p, b :: q => a < b ∨ (a = b ∧ Left p q)
  | _, _ => False

theorem Left.prec : ∀ {p q : List Nat}, Left p q → Prec p q
  | [], [], h => h
  | [], _ :: _, _ => trivial
  | _ :: _, [], h => h
  | _ :: _, _ :: _, h => h.imp id (fun h => ⟨h.1, h.2.prec⟩)

theorem Left.app : ∀ {p q : List Nat} (r r' : List Nat), Left p q → Left (p ++ r) (q ++ r')
  | [], [], _, _, h => h.elim
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, r, r', h => h.imp id (fun h => ⟨h.1, h.2.app r r'⟩)

theorem Left.sib : ∀ (p : List Nat) {a b : Nat} (q r : List Nat), a < b → Left (p ++ a :: q) (p ++ b :: r)
  | [], _, _, _, _, h => Or.inl h
  | _ :: p, _, _, q, r, h => Or.inr ⟨rfl, Left.sib p q r h⟩

theorem Prec.ext : ∀ (p : List Nat) (a : Nat) (q : List Nat), Prec p (p ++ a :: q)
  | [], _, _ => trivial
  | _ :: p, a, q => Or.inr ⟨rfl, Prec.ext p a q⟩

theorem Prec.app : ∀ {p q : List Nat} (r : List Nat), Prec p q → Prec p (q ++ r)
  | [], [], _, h => h.elim
  | [], _ :: _, _, _ => trivial
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, r, h => h.imp id (fun h => ⟨h.1, h.2.app r⟩)

theorem Prec.irrefl : ∀ (p : List Nat), ¬ Prec p p
  | [], h => h
  | _ :: p, h => h.elim (Nat.lt_irrefl _) (fun h => Prec.irrefl p h.2)

theorem Prec.trans : ∀ {p q r : List Nat}, Prec p q → Prec q r → Prec p r
  | [], [], _, h, _ => h.elim
  | [], _ :: _, [], _, h => h.elim
  | [], _ :: _, _ :: _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | a :: p, b :: q, c :: r, h1, h2 => by
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem Prec.asymm {p q : List Nat} (h : Prec p q) : ¬ Prec q p := fun h' => Prec.irrefl p (h.trans h')

/-! ### The invariant -/

/-- Effect `v` exists: it has been created and is not destroyed. -/
def Live (s : St V X) (v : Nat) : Prop := v < s.next ∧ (s.effs v).dead = false

/-- The invariant of the effect tree (sec-reactivity-effect-records): the children of an effect are the live
  effects whose [[Parent]] it is, in the order of their keys; a position is that of the parent and the key; the
  parent of a live effect is live; an effect has a greater number than its parent; a branch has no dependency. -/
structure WF (s : St V X) : Prop where
  kid : ∀ v < s.next, ∀ c ∈ (s.effs v).kids, c < s.next ∧ (s.effs c).parent = some v ∧
    ((s.effs v).dead = false → (s.effs c).dead = false)
  par : ∀ c < s.next, ∀ p, (s.effs c).parent = some p → p < c ∧ (s.effs c).path = (s.effs p).path ++ [(s.effs c).key] ∧
    ((s.effs c).dead = false → (s.effs p).dead = false ∧ c ∈ (s.effs p).kids)
  root : ∀ c < s.next, (s.effs c).parent = none → c = 0
  sorted : ∀ v < s.next, (s.effs v).kids.Pairwise (fun a b => (s.effs a).key < (s.effs b).key)
  cnt : ∀ v < s.next, (s.effs v).kind ≠ .block → ∀ c ∈ (s.effs v).kids, (s.effs c).key < (s.effs v).cnt
  deps : ∀ v < s.next, (s.effs v).kind = .branch → (s.effs v).deps = []

theorem WF.kidLt {s : St V X} (h : WF s) {v c : Nat} (hv : v < s.next) (hc : c ∈ (s.effs v).kids) : v < c ∧ c < s.next :=
  ⟨(h.par c (h.kid v hv c hc).1 v (h.kid v hv c hc).2.1).1, (h.kid v hv c hc).1⟩

/-- The fields of an effect record that never change. -/
structure SameS (a b : ER V X) : Prop where
  kind : b.kind = a.kind
  nm : b.nm = a.nm
  parent : b.parent = a.parent
  key : b.key = a.key
  path : b.path = a.path
  fn : b.fn = a.fn

theorem SameS.refl (a : ER V X) : SameS a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem SameS.trans {a b c : ER V X} (h : SameS a b) (h' : SameS b c) : SameS a c :=
  ⟨h'.kind.trans h.kind, h'.nm.trans h.nm, h'.parent.trans h.parent, h'.key.trans h.key, h'.path.trans h.path,
    h'.fn.trans h.fn⟩

/-- The record has the same place in the tree. -/
structure SameT (a b : ER V X) : Prop extends SameS a b where
  kids : b.kids = a.kids
  cnt : b.cnt = a.cnt
  dead : b.dead = a.dead

theorem SameT.refl (a : ER V X) : SameT a a := ⟨SameS.refl a, rfl, rfl, rfl⟩

/-- The effects of [[Unprocessed]]. -/
def keys (l : List (Nat × Status)) : List Nat := l.map (·.1)

/-- What holds of [[Previous]] of the current batch and of TeardownView in a flush, when `v0` are the values of the
  sources before the first write of the batch: a source without an entry has not been written, and an entry holds
  the value before the batch, also in TeardownView (sec-recordpreviousvalue, sec-teardown-view). -/
def VI (v0 : Nat → V) (s : St V X) : Prop := ∀ i, (s.prev i = none → s.ds.sval i = v0 i) ∧
  ∀ p, s.prev i = some p → p.1 = v0 i ∧ ∀ w, s.view = some w → w i = some p

/-- TeardownView is that of the current batch alone (after step 12 of sec-processbatch). -/
def VP (s : St V X) : Prop := s.view = some s.prev

/-- CurrentBatch is not null while it holds effects. -/
def Opn (s : St V X) : Prop := (s.unproc ≠ [] ∨ s.sched ≠ []) → s.bopen = true

/-- `v` is in one of the lists of the batches in progress. -/
def Qd (s : St V X) (v : Nat) : Prop :=
  v ∈ s.sched ∨ v ∈ keys s.unproc ∨ v ∈ s.upds.getD [] ∨ v ∈ s.coll.getD []

/-- The lists hold effects that exist, and no branch. -/
def Lst (s : St V X) : Prop := ∀ v, Qd s v → v < s.next ∧ (s.effs v).kind ≠ .branch

theorem Lst.step {s t : St V X} (hn : s.next ≤ t.next) (hk : ∀ v < s.next, (t.effs v).kind = (s.effs v).kind)
    (hq : ∀ v, Qd t v → Qd s v ∨ (v < t.next ∧ (t.effs v).kind ≠ .branch)) (h : Lst s) : Lst t := by
  intro v hv
  rcases hq v hv with hv | hv
  · have := h v hv
    exact ⟨Nat.lt_of_lt_of_le this.1 hn, by rw [hk v this.1]; exact this.2⟩
  · exact hv

/-- [[Unprocessed]] gives no effect the status `clean`. -/
def Ust (s : St V X) : Prop := ∀ p ∈ s.unproc, p.2 ≠ .clean

/-- Where a user effect waits after its creation (step 4 of sec-createeffect): in CollectedEffects during a
  traversal, in the current batch otherwise. -/
def Listed (s : St V X) (v : Nat) : Prop :=
  match s.coll with
  | some l => v ∈ l
  | none => if s.comm = true then v ∈ keys s.unproc else v ∈ s.sched

/-- What MarkReactions does with an effect that it reaches (steps 1.d.i and 1.d.ii of sec-markreactions, steps 3 to 6
  of sec-scheduleeffect): during a traversal it is in TraversalUpdates; while a batch commits, it is in
  [[Unprocessed]] of the current batch and, if it is a block effect, in EagerBlocks; otherwise it is scheduled in the
  current batch. -/
def Got (s : St V X) (v : Nat) : Prop :=
  match s.upds with
  | some u => v ∈ u ∧ (s.effs v).status ≠ .clean
  | none => if s.comm = true then v ∈ keys s.unproc ∧ ((s.effs v).kind = .block → ∀ t d, s.eag = some (t, d) → v ∈ t ∨ v ∈ d)
    else v ∈ s.sched ∧ (s.effs v).status ≠ .clean

/-- EagerBlocks gets block effects at its end. -/
def EGrow (s t : St V X) : Prop := (s.eag = none → t.eag = none) ∧ ∀ a d, s.eag = some (a, d) →
  ∃ l, t.eag = some (a ++ l, d) ∧ ∀ b ∈ l, b < t.next ∧ (t.effs b).kind = .block

theorem EGrow.refl (s : St V X) : EGrow s s :=
  ⟨id, fun a d h => ⟨[], by rw [List.append_nil]; exact h, fun _ h => nomatch h⟩⟩

theorem EGrow.of {s t : St V X} (h : t.eag = s.eag) : EGrow s t :=
  ⟨fun h' => h.trans h', fun a d h' => ⟨[], by rw [List.append_nil, h]; exact h', fun _ h => nomatch h⟩⟩

theorem Got.commit {s : St V X} {v : Nat} (hu : s.upds = none) (hc : s.comm = true) (h : v ∈ keys s.unproc)
    (h' : (s.effs v).kind = .block → ∀ t d, s.eag = some (t, d) → v ∈ t ∨ v ∈ d) : Got s v := by
  unfold Got; rw [hu]; dsimp only; rw [ite_eq_left hc]; exact ⟨h, h'⟩

theorem Got.idle {s : St V X} {v : Nat} (hu : s.upds = none) (hc : ¬ s.comm = true) (h : v ∈ s.sched)
    (h' : (s.effs v).status ≠ .clean) : Got s v := by
  unfold Got; rw [hu]; dsimp only; rw [ite_eq_right hc]; exact ⟨h, h'⟩

theorem EGrow.trans {a b c : St V X} (h1 : EGrow a b) (h2 : EGrow b c) (hn : b.next ≤ c.next)
    (hk : ∀ v < b.next, (c.effs v).kind = (b.effs v).kind) : EGrow a c := by
  refine ⟨fun h => h2.1 (h1.1 h), fun x d h => ?_⟩
  obtain ⟨l, h, hl⟩ := h1.2 x d h
  obtain ⟨l', h', hl'⟩ := h2.2 _ d h
  refine ⟨l ++ l', by rw [h', List.append_assoc], fun b hb => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact ⟨Nat.lt_of_lt_of_le (hl b hb).1 hn, by rw [hk b (hl b hb).1]; exact (hl b hb).2⟩
  · exact hl' b hb

theorem Got.mono {s t : St V X} {v : Nat} (hu : ∃ l, t.upds = s.upds.map (· ++ l)) (hs : ∃ l, t.sched = s.sched ++ l)
    (hn : v ∈ keys s.unproc → v ∈ keys t.unproc) (hc : t.comm = s.comm) (he : EGrow s t)
    (hst : (s.effs v).status ≠ .clean → (t.effs v).status ≠ .clean) (hk : (t.effs v).kind = (s.effs v).kind)
    (h : Got s v) : Got t v := by
  unfold Got at h ⊢
  obtain ⟨l, hu⟩ := hu
  obtain ⟨l', hs⟩ := hs
  cases hsu : s.upds with
  | some u => rw [hsu] at hu h; rw [hu]; exact ⟨List.mem_append_left _ h.1, hst h.2⟩
  | none =>
    rw [hsu] at hu h; rw [hu]
    dsimp only [Option.map_none] at h ⊢
    rw [hc]
    split
    · rename_i hh; rw [ite_eq_left hh] at h
      refine ⟨hn h.1, fun hb t' d ht => ?_⟩
      have h2 := h.2 (hk.symm.trans hb)
      cases hse : s.eag with
      | none => rw [he.1 hse] at ht; exact nomatch ht
      | some p =>
        obtain ⟨l, hl, _⟩ := he.2 p.1 p.2 hse
        rw [hl] at ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        exact (h2 _ _ hse).imp (List.mem_append_left _) id
    · rename_i hh; rw [ite_eq_right hh] at h; rw [hs]; exact ⟨List.mem_append_left _ h.1, hst h.2⟩

/-- What happens to effect `v` when the sources change: its status changes only when it is reached (`Got`), and it is
  reached when a source changes on which it depends, unless it is `dirty` already (step 1.a of sec-markreactions). -/
def Chg (s t : St V X) (v : Nat) : Prop :=
  ((t.effs v).status = (s.effs v).status ∨ Got t v) ∧
  ((t.effs v).dead = false → ∀ p ∈ (s.effs v).deps, ∀ i, p.sig = .src i → t.ds.sver i ≠ s.ds.sver i →
    (s.effs v).status = .dirty ∨ Got t v)

theorem Chg.refl (s : St V X) (v : Nat) : Chg s s v := ⟨Or.inl rfl, fun _ _ _ _ _ h => absurd rfl h⟩

theorem Chg.still {s t : St V X} {v : Nat} (h : (t.effs v).status = (s.effs v).status) (hd : t.ds.sver = s.ds.sver) :
    Chg s t v := ⟨Or.inl h, fun _ _ _ i _ h => absurd (congrFun hd i) h⟩

theorem Chg.trans {a b c : St V X} {v : Nat} (h1 : Chg a b v) (h2 : Chg b c v) (hm : Got b v → Got c v)
    (hd : (c.effs v).dead = false → (b.effs v).dead = false) (hp : (b.effs v).deps = (a.effs v).deps) : Chg a c v := by
  refine ⟨?_, fun hl p hpm i hi hne => ?_⟩
  · rcases h2.1 with h | h
    · exact h1.1.imp h.trans hm
    · exact Or.inr h
  · by_cases hab : b.ds.sver i = a.ds.sver i
    · rcases h2.2 hl p (hp ▸ hpm) i hi (by rw [hab]; exact hne) with h | h
      · exact h1.1.imp (fun h' => h'.symm.trans h) hm
      · exact Or.inr h
    · exact (h1.2 (hd hl) p hpm i hi hab).imp id hm

section
variable [Inhabited V] [DecidableEq V] (g : XGraph V X Unit)

/-- What a step of the machine can change, when only the effects of `E` run (are active or visited) and the
  effects that they create:
  * `next`, `stat`, `dead`: effects are not removed, and keep their kind, function and place; a destroyed effect
    stays destroyed;
  * `kids`, `kidsE`: only an effect of `E` gets or loses children, and a child that it loses is destroyed;
  * `down`: the children of an effect that is destroyed are destroyed;
  * `die`: an effect is destroyed only below an effect of `E` (which has a smaller number);
  * `stB`, `brc`: the status of a branch does not change, and in any case it does not leave `clean`;
  * `ncl`, `drt`: an effect that is not `clean`, or that is `dirty`, stays so, until it runs or is checked;
  * `quiet`: while a batch commits, the status of an effect that is not a block does not change (step 3 of
    sec-scheduleeffect);
  * `deps`, `cnt`: only a run changes [[Deps]] and the number of the next child;
  * `acts`: only a run of a block changes which of its branches are skipped;
  * `log`: only the functions of effects of `E` and of new effects that are not user effects are called, and that
    of each new effect that is not a user effect is called;
  * `fresh`: a new user effect is `dirty` and waits;
  * `coll`, `upds`, `sched`, `un`: nothing is removed from the lists;
  * `bop`: the current batch does not become null;
  * `lst`, `ust`: the lists hold no branch, and [[Unprocessed]] no status `clean`;
  * `vp`, `vw`: TeardownView stays that of the current batch, and does not become null; `svl`: a source with the same version has the same value;
  * `shn`: only a run of a block puts branches in place;
  * `acl`: the recorded actions are those of effects that exist;
  * `chg`: `Chg`; `eag`: `EGrow`;
  * `new`: a new effect is a child of an effect of `E` or of a new one, and a new branch is `clean`;
  * `ds`: versions do not decrease, and `VI` stays. -/
structure Fr (E : Nat → Prop) (s t : St V X) : Prop where
  next : s.next ≤ t.next
  stat : ∀ v < s.next, SameS (s.effs v) (t.effs v)
  dead : ∀ v < s.next, (s.effs v).dead = true → (t.effs v).dead = true
  kids : ∀ v < s.next, ¬ E v → (t.effs v).dead = false → (t.effs v).kids = (s.effs v).kids
  kidsE : ∀ v < s.next, (t.effs v).dead = false → ∀ c ∈ (s.effs v).kids, c ∈ (t.effs v).kids ∨ (t.effs c).dead = true
  down : ∀ v < s.next, (s.effs v).dead = false → (t.effs v).dead = true → ∀ c ∈ (s.effs v).kids, (t.effs c).dead = true
  die : ∀ v < s.next, (s.effs v).dead = false → (t.effs v).dead = true → ∃ w, E w ∧ w < v
  stB : ∀ v < s.next, ¬ E v → (s.effs v).kind = .branch → (t.effs v).status = (s.effs v).status
  brc : ∀ v < s.next, (s.effs v).kind = .branch → (s.effs v).status = .clean → (t.effs v).status = .clean
  ncl : ∀ v < s.next, ¬ E v → (s.effs v).status ≠ .clean → (t.effs v).status ≠ .clean
  drt : ∀ v < s.next, ¬ E v → (s.effs v).status = .dirty → (t.effs v).status = .dirty
  quiet : s.comm = true → s.upds = none → ∀ v < s.next, ¬ E v → (s.effs v).kind ≠ .block →
    (t.effs v).status = (s.effs v).status
  deps : ∀ v < s.next, ¬ E v → (t.effs v).deps = (s.effs v).deps
  cnt : ∀ v < s.next, ¬ E v → (t.effs v).cnt = (s.effs v).cnt
  acts : ∀ v < s.next, (∀ p, (s.effs v).parent = some p → ¬ E p) → isSkip t v = isSkip s v
  log : ∃ l, t.log = s.log ++ l ∧
    (∀ v, Ev.run v ∈ l → E v ∨ (s.next ≤ v ∧ v < t.next ∧ (t.effs v).kind ≠ .user)) ∧
    ∀ v, s.next ≤ v → v < t.next → (t.effs v).kind ≠ .user → Ev.run v ∈ l
  fresh : ∀ v, s.next ≤ v → v < t.next → (t.effs v).kind = .user → (t.effs v).status = .dirty ∧ Listed t v
  coll : ∃ l, t.coll = s.coll.map (· ++ l)
  upds : ∃ l, t.upds = s.upds.map (· ++ l)
  sched : ∃ l, t.sched = s.sched ++ l
  un : ∀ v ∈ keys s.unproc, v ∈ keys t.unproc
  bop : (s.bopen = true → t.bopen = true) ∧ (Opn s → Opn t)
  lst : Lst s → Lst t
  ust : Ust s → Ust t
  vp : VP s → VP t
  vw : s.view.isSome = true → t.view.isSome = true
  svl : Inv g s.ds → ∀ i, t.ds.sver i = s.ds.sver i → t.ds.sval i = s.ds.sval i
  acl : (∀ a ∈ s.acts, a.block < s.next) → ∀ a ∈ t.acts, a.block < t.next
  comm : t.comm = s.comm
  dfr : t.dfr = s.dfr
  early : t.early = s.early
  eag : EGrow s t
  stuck : t.stuck = s.stuck
  chg : Inv g s.ds → ∀ v < s.next, ¬ E v → Chg s t v
  shn : ∀ v < s.next, ¬ E v → (∀ p, (s.effs v).parent = some p → ¬ E p) → (t.effs v).shown = (s.effs v).shown
  new : ∀ v, s.next ≤ v → v < t.next → ((t.effs v).kind = .branch → (t.effs v).status = .clean) ∧
    ∃ p, (t.effs v).parent = some p ∧ (E p ∨ s.next ≤ p)
  ds : Inv g s.ds → Inv g t.ds ∧ s.ds.wv ≤ t.ds.wv ∧ (∀ i, s.ds.sver i ≤ t.ds.sver i) ∧
    ∀ v0, VI v0 s → VI v0 t

variable {g}

theorem Fr.weaken {E F : Nat → Prop} {s t : St V X} (h : Fr g E s t) (hE : ∀ v, E v → F v) : Fr g F s t :=
  { h with
    kids := fun v hv hn => h.kids v hv (fun e => hn (hE v e))
    die := fun v hv a b => let ⟨w, x, y⟩ := h.die v hv a b; ⟨w, hE w x, y⟩
    stB := fun v hv hn => h.stB v hv (fun e => hn (hE v e))
    ncl := fun v hv hn => h.ncl v hv (fun e => hn (hE v e))
    drt := fun v hv hn => h.drt v hv (fun e => hn (hE v e))
    quiet := fun a b v hv hn => h.quiet a b v hv (fun e => hn (hE v e))
    deps := fun v hv hn => h.deps v hv (fun e => hn (hE v e))
    cnt := fun v hv hn => h.cnt v hv (fun e => hn (hE v e))
    shn := fun v hv hn hp => h.shn v hv (fun e => hn (hE v e)) (fun p x e => hp p x (hE p e))
    chg := fun hi v hv hn => h.chg hi v hv (fun e => hn (hE v e))
    acts := fun v hv hn => h.acts v hv (fun p hp e => hn p hp (hE p e))
    log := let ⟨l, a, b, c⟩ := h.log; ⟨l, a, fun v hv => (b v hv).imp (hE v) id, c⟩
    new := fun v a b => ⟨(h.new v a b).1, let ⟨p, x, y⟩ := (h.new v a b).2; ⟨p, x, y.imp (hE p) id⟩⟩ }

/-- The function of an effect that existed and is not in `E` is not called. -/
theorem Fr.norun {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) :
    ∃ l, t.log = s.log ++ l ∧ ∀ v < s.next, ¬ E v → Ev.run v ∉ l := by
  obtain ⟨l, x, y, _⟩ := h.log
  exact ⟨l, x, fun v hv he hr => (y v hr).elim he (fun h => absurd h.1 (by omega))⟩

theorem Listed.mono {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) {v : Nat} (hl : Listed s v) : Listed t v := by
  unfold Listed at hl ⊢
  obtain ⟨l, hc⟩ := h.coll
  obtain ⟨l', hs⟩ := h.sched
  cases hsc : s.coll with
  | some m =>
    rw [hsc] at hl hc
    rw [hc]; exact List.mem_append_left _ hl
  | none =>
    rw [hsc] at hl hc
    rw [hc]
    simp only [Option.map_none] at hl ⊢
    rw [h.comm]
    split
    · rename_i hh; rw [ite_eq_left hh] at hl; exact h.un v hl
    · rename_i hh; rw [ite_eq_right hh] at hl; rw [hs]; exact List.mem_append_left _ hl

/-- Steps compose: the second one may also run effects that the first one created. -/
theorem Fr.trans {E F : Nat → Prop} {a b c : St V X} (wa : WF a) (h1 : Fr g E a b) (h2 : Fr g F b c)
    (hF : ∀ v < a.next, F v → E v) (hN : ∀ v, a.next ≤ v → F v → (E v ∨ v < b.next) ∧ (v < b.next → (b.effs v).kind ≠ .user)) : Fr g E a c := by
  have hn := h1.next
  have lt : ∀ {v}, v < a.next → v < b.next := fun h => Nat.lt_of_lt_of_le h hn
  have nF : ∀ v < a.next, ¬ E v → ¬ F v := fun v hv h x => h (hF v hv x)
  have aliveB : ∀ v < a.next, (c.effs v).dead = false → (b.effs v).dead = false := fun v hv h => by
    cases hb : (b.effs v).dead with
    | false => rfl
    | true => rw [h2.dead v (lt hv) hb] at h; exact absurd h (by decide)
  constructor
  case next => exact Nat.le_trans hn h2.next
  case stat => exact fun v hv => (h1.stat v hv).trans (h2.stat v (lt hv))
  case dead => exact fun v hv h => h2.dead v (lt hv) (h1.dead v hv h)
  case kids =>
    intro v hv he hd
    rw [h2.kids v (lt hv) (nF v hv he) hd, h1.kids v hv he (aliveB v hv hd)]
  case kidsE =>
    intro v hv hd c' hc
    rcases h1.kidsE v hv (aliveB v hv hd) c' hc with h | h
    · exact h2.kidsE v (lt hv) hd c' h
    · exact Or.inr (h2.dead c' (lt (wa.kid v hv c' hc).1) h)
  case down =>
    intro v hv ha hd c' hc
    have hc' := lt (wa.kid v hv c' hc).1
    cases hb : (b.effs v).dead with
    | true => exact h2.dead c' hc' (h1.down v hv ha hb c' hc)
    | false =>
      rcases h1.kidsE v hv hb c' hc with h | h
      · exact h2.down v (lt hv) hb hd c' h
      · exact h2.dead c' hc' h
  case die =>
    intro v hv ha hd
    cases hb : (b.effs v).dead with
    | true => exact h1.die v hv ha hb
    | false =>
      obtain ⟨w, x, y⟩ := h2.die v (lt hv) hb hd
      exact ⟨w, hF w (Nat.lt_trans y hv) x, y⟩
  case stB =>
    intro v hv he hk
    rw [h2.stB v (lt hv) (nF v hv he) ((h1.stat v hv).kind.trans hk), h1.stB v hv he hk]
  case brc => exact fun v hv hk h => h2.brc v (lt hv) ((h1.stat v hv).kind.trans hk) (h1.brc v hv hk h)
  case ncl => exact fun v hv he h => h2.ncl v (lt hv) (nF v hv he) (h1.ncl v hv he h)
  case drt => exact fun v hv he h => h2.drt v (lt hv) (nF v hv he) (h1.drt v hv he h)
  case quiet =>
    intro hc hu v hv he hk
    have hu' : b.upds = none := by obtain ⟨l, h⟩ := h1.upds; rw [h, hu]; rfl
    rw [h2.quiet (h1.comm.trans hc) hu' v (lt hv) (nF v hv he) (fun h => hk ((h1.stat v hv).kind.symm.trans h)),
      h1.quiet hc hu v hv he hk]
  case deps => exact fun v hv he => (h2.deps v (lt hv) (nF v hv he)).trans (h1.deps v hv he)
  case cnt => exact fun v hv he => (h2.cnt v (lt hv) (nF v hv he)).trans (h1.cnt v hv he)
  case acts =>
    intro v hv hp
    rw [h2.acts v (lt hv) (fun p h => nF p ?_ (hp p ((h1.stat v hv).parent.symm.trans h))), h1.acts v hv hp]
    exact Nat.lt_trans (wa.par v hv p ((h1.stat v hv).parent.symm.trans h)).1 hv
  case log =>
    obtain ⟨l, x, y, z⟩ := h1.log
    obtain ⟨l', x', y', z'⟩ := h2.log
    refine ⟨l ++ l', by rw [x', x, List.append_assoc], fun v h => ?_, fun v hv hc hk => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · refine (y v h).imp id (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2.1 h2.next, ?_⟩)
        rw [(h2.stat v h.2.1).kind]; exact h.2.2
      · rcases y' v h with h' | h'
        · by_cases hv : v < a.next
          · exact Or.inl (hF v hv h')
          · obtain ⟨hb, hk⟩ := hN v (by omega) h'
            by_cases hb : v < b.next
            case neg => exact Or.inl (by rename_i hh; exact hh.resolve_right hb)
            have hk := hk hb
            refine Or.inr ⟨by omega, Nat.lt_of_lt_of_le hb h2.next, ?_⟩
            rw [(h2.stat v hb).kind]; exact hk
        · exact Or.inr ⟨Nat.le_trans hn h'.1, h'.2⟩
    · by_cases hb : v < b.next
      · exact List.mem_append_left _ (z v hv hb (by rw [← (h2.stat v hb).kind]; exact hk))
      · exact List.mem_append_right _ (z' v (by omega) hc hk)
  case fresh =>
    intro v hv hc hk
    by_cases hb : v < b.next
    · have hk' := (h2.stat v hb).kind.symm.trans hk
      obtain ⟨x, y⟩ := h1.fresh v hv hb hk'
      exact ⟨h2.drt v hb (fun h => (hN v hv h).2 hb hk') x, y.mono h2⟩
    · exact h2.fresh v (by omega) hc hk
  case coll =>
    obtain ⟨l, x⟩ := h1.coll
    obtain ⟨l', x'⟩ := h2.coll
    exact ⟨l ++ l', by rw [x', x]; cases a.coll <;> simp⟩
  case upds =>
    obtain ⟨l, x⟩ := h1.upds
    obtain ⟨l', x'⟩ := h2.upds
    exact ⟨l ++ l', by rw [x', x]; cases a.upds <;> simp⟩
  case sched =>
    obtain ⟨l, x⟩ := h1.sched
    obtain ⟨l', x'⟩ := h2.sched
    exact ⟨l ++ l', by rw [x', x, List.append_assoc]⟩
  case un => exact fun v h => h2.un v (h1.un v h)
  case bop => exact ⟨fun h => h2.bop.1 (h1.bop.1 h), fun h => h2.bop.2 (h1.bop.2 h)⟩
  case lst => exact fun h => h2.lst (h1.lst h)
  case ust => exact fun h => h2.ust (h1.ust h)
  case vp => exact fun h => h2.vp (h1.vp h)
  case vw => exact fun h => h2.vw (h1.vw h)
  case svl =>
    intro hi i h
    obtain ⟨x, _, y, _⟩ := h1.ds hi
    obtain ⟨_, _, z, _⟩ := h2.ds x
    have hy := y i
    have hz := z i
    have e1 : b.ds.sver i = a.ds.sver i := by omega
    exact (h2.svl x i (by omega)).trans (h1.svl hi i e1)
  case shn =>
    intro v hv he hp
    refine (h2.shn v (lt hv) (nF v hv he) (fun p hq hf => ?_)).trans (h1.shn v hv he hp)
    have hq := (h1.stat v hv).parent.symm.trans hq
    exact hp p hq (hF p (Nat.lt_trans (wa.par v hv p hq).1 hv) hf)
  case acl => exact fun h => h2.acl (h1.acl h)
  case comm => exact h2.comm.trans h1.comm
  case dfr => exact h2.dfr.trans h1.dfr
  case early => exact h2.early.trans h1.early
  case eag => exact h1.eag.trans h2.eag h2.next (fun v hv => (h2.stat v hv).kind)
  case stuck => exact h2.stuck.trans h1.stuck
  case chg =>
    intro hi v hv he
    have hb := lt hv
    exact (h1.chg hi v hv he).trans (h2.chg (h1.ds hi).1 v hb (nF v hv he))
      (Got.mono h2.upds h2.sched (h2.un v) h2.comm h2.eag (h2.ncl v hb (nF v hv he)) (h2.stat v hb).kind)
      (aliveB v hv) (h1.deps v hv he)
  case new =>
    intro v hv hc
    by_cases hb : v < b.next
    · obtain ⟨x, p, y, z⟩ := h1.new v hv hb
      have hs := h2.stat v hb
      exact ⟨fun hk => h2.brc v hb (hs.kind.symm.trans hk) (x (hs.kind.symm.trans hk)), p, hs.parent.trans y, z⟩
    · obtain ⟨x, p, y, z⟩ := h2.new v (by omega) hc
      refine ⟨x, p, y, ?_⟩
      rcases z with z | z
      · by_cases hp : p < a.next
        · exact Or.inl (hF p hp z)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  case ds =>
    intro h
    obtain ⟨x, y, z, u⟩ := h1.ds h
    obtain ⟨x', y', z', u'⟩ := h2.ds x
    exact ⟨x', Nat.le_trans y y', fun i => Nat.le_trans (z i) (z' i), fun v0 h => u' v0 (u v0 h)⟩

/-- A step that keeps the tree: it changes statuses, [[Deps]] and teardowns, the lists of the batch, the log, and
  the signals. -/
structure Soft0 (g : XGraph V X Unit) (E : Nat → Prop) (s t : St V X) : Prop where
  drt : ∀ v < s.next, ¬ E v → (s.effs v).status = .dirty → (t.effs v).status = .dirty
  shn : ∀ v < s.next, ¬ E v → (t.effs v).shown = (s.effs v).shown
  next : t.next = s.next
  same : ∀ v, SameT (s.effs v) (t.effs v)
  st : ∀ v < s.next, (t.effs v).status = (s.effs v).status ∨
    ((s.effs v).kind ≠ .branch ∧ (s.comm = true → s.upds = none → (s.effs v).kind = .block) ∧ (t.effs v).status ≠ .clean) ∨
    (E v ∧ ((s.effs v).kind = .branch → (s.effs v).status = .clean → (t.effs v).status = .clean))
  dep : ∀ v < s.next, (t.effs v).deps = (s.effs v).deps ∨ (E v ∧ ((s.effs v).kind = .branch → (t.effs v).deps = []))
  acts : t.acts = s.acts
  log : ∃ l, t.log = s.log ++ l ∧ ∀ v, Ev.run v ∈ l → E v
  coll : ∃ l, t.coll = s.coll.map (· ++ l)
  upds : ∃ l, t.upds = s.upds.map (· ++ l)
  sched : ∃ l, t.sched = s.sched ++ l
  un : ∀ v ∈ keys s.unproc, v ∈ keys t.unproc
  bop : (s.bopen = true → t.bopen = true) ∧ (Opn s → Opn t)
  lst : Lst s → Lst t
  ust : Ust s → Ust t
  vp : VP s → VP t
  vw : s.view.isSome = true → t.view.isSome = true
  svl : Inv g s.ds → ∀ i, t.ds.sver i = s.ds.sver i → t.ds.sval i = s.ds.sval i
  comm : t.comm = s.comm
  dfr : t.dfr = s.dfr
  early : t.early = s.early
  eag : EGrow s t
  stuck : t.stuck = s.stuck
  ds : Inv g s.ds → Inv g t.ds ∧ s.ds.wv ≤ t.ds.wv ∧ (∀ i, s.ds.sver i ≤ t.ds.sver i) ∧
    ∀ v0, VI v0 s → VI v0 t

/-- `Soft0`, with what happens to the effects that depend on a source that changes. -/
structure Soft (g : XGraph V X Unit) (E : Nat → Prop) (s t : St V X) : Prop extends Soft0 g E s t where
  chg : Inv g s.ds → ∀ v < s.next, ¬ E v → Chg s t v

theorem isSkip_congr {s t : St V X} (ha : t.acts = s.acts) {v : Nat} (hb : (t.effs v).kind = (s.effs v).kind) (hp : (t.effs v).parent = (s.effs v).parent)
    (hk : (t.effs v).key = (s.effs v).key) : isSkip t v = isSkip s v := by
  unfold isSkip; rw [ha, hp, hk, hb]

theorem Soft.fr {E : Nat → Prop} {s t : St V X} (h : Soft g E s t) : Fr g E s t where
  next := by rw [h.next]; exact Nat.le_refl _
  stat v _ := (h.same v).toSameS
  dead v _ x := (h.same v).dead.trans x
  kids v _ _ _ := (h.same v).kids
  kidsE v _ _ c hc := Or.inl (by rw [(h.same v).kids]; exact hc)
  down v _ a b := by rw [(h.same v).dead, a] at b; exact absurd b (by decide)
  die v _ a b := by rw [(h.same v).dead, a] at b; exact absurd b (by decide)
  stB v hv he hk := by
    rcases h.st v hv with x | x | x
    · exact x
    · exact absurd hk x.1
    · exact absurd x.1 he
  brc v hv hk hc := by
    rcases h.st v hv with x | x | x
    · exact x.trans hc
    · exact absurd hk x.1
    · exact x.2 hk hc
  ncl v hv he hn := by
    rcases h.st v hv with x | x | x
    · rw [x]; exact hn
    · exact x.2.2
    · exact absurd x.1 he
  drt := h.drt
  quiet a b v hv he hk := by
    rcases h.st v hv with x | x | x
    · exact x
    · exact absurd (x.2.1 a b) hk
    · exact absurd x.1 he
  deps v hv he := by
    rcases h.dep v hv with x | x
    · exact x
    · exact absurd x.1 he
  cnt v _ _ := (h.same v).cnt
  acts v _ _ := isSkip_congr h.acts (h.same v).kind (h.same v).parent (h.same v).key
  log := let ⟨l, x, y⟩ := h.log; ⟨l, x, fun v hv => Or.inl (y v hv), fun v a b => by rw [h.next] at b; omega⟩
  fresh v a b := by rw [h.next] at b; omega
  coll := h.coll
  upds := h.upds
  sched := h.sched
  un := h.un
  bop := h.bop
  lst := h.lst
  ust := h.ust
  vp := h.vp
  vw := h.vw
  svl := h.svl
  shn v hv he _ := h.shn v hv he
  acl x a ha := by rw [h.acts] at ha; rw [h.next]; exact x a ha
  comm := h.comm
  dfr := h.dfr
  early := h.early
  eag := h.eag
  stuck := h.stuck
  chg := h.chg
  new v a b := by rw [h.next] at b; omega
  ds := h.ds

/-- The invariant of the tree only depends on the places of the effects. -/
theorem WF.congr {s t : St V X} (w : WF s) (hn : t.next = s.next) (h : ∀ v, SameT (s.effs v) (t.effs v))
    (hd : ∀ v < s.next, (t.effs v).deps = (s.effs v).deps ∨ ((s.effs v).kind = .branch → (t.effs v).deps = [])) : WF t where
  kid v hv c hc := by
    rw [hn] at hv ⊢; rw [(h v).kids] at hc; rw [(h c).parent, (h v).dead, (h c).dead]; exact w.kid v hv c hc
  par c hc p hp := by
    rw [hn] at hc; rw [(h c).parent] at hp
    rw [(h c).path, (h p).path, (h c).key, (h c).dead, (h p).dead, (h p).kids]; exact w.par c hc p hp
  root c hc hp := by rw [hn] at hc; rw [(h c).parent] at hp; exact w.root c hc hp
  sorted v hv := by
    rw [hn] at hv; rw [(h v).kids]
    exact (w.sorted v hv).imp (fun {a b} x => by rw [(h a).key, (h b).key]; exact x)
  cnt v hv hk c hc := by
    rw [hn] at hv; rw [(h v).kind] at hk; rw [(h v).kids] at hc; rw [(h c).key, (h v).cnt]; exact w.cnt v hv hk c hc
  deps v hv hk := by
    rw [hn] at hv; rw [(h v).kind] at hk
    rcases hd v hv with x | x
    · rw [x]; exact w.deps v hv hk
    · exact x hk

theorem Soft.wf {E : Nat → Prop} {s t : St V X} (h : Soft g E s t) (w : WF s) : WF t :=
  w.congr h.next h.same (fun v hv => (h.dep v hv).imp id (·.2))

theorem Soft.refl (E : Nat → Prop) (s : St V X) : Soft g E s s where
  next := rfl
  drt _ _ _ h := h
  same v := SameT.refl _
  st v _ := Or.inl rfl
  dep v _ := Or.inl rfl
  acts := rfl
  log := ⟨[], (List.append_nil _).symm, fun _ h => nomatch h⟩
  coll := ⟨[], by cases s.coll <;> simp⟩
  upds := ⟨[], by cases s.upds <;> simp⟩
  sched := ⟨[], (List.append_nil _).symm⟩
  un _ h := h
  bop := ⟨id, id⟩
  lst := id
  ust := id
  vp := id
  vw := id
  svl _ _ _ := rfl
  shn _ _ _ := rfl
  comm := rfl
  dfr := rfl
  early := rfl
  eag := EGrow.refl s
  stuck := rfl
  chg _ v _ _ := Chg.refl s v
  ds h := ⟨h, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ h => h⟩

theorem Fr.refl (E : Nat → Prop) (s : St V X) : Fr g E s s := (Soft.refl E s).fr

end

/-! ### The descendants -/

theorem desc_eq (s : St V X) (e : Nat) :
    desc s e = (s.effs e).kids.flatMap (fun c => if e < c ∧ c < s.next then desc s c else []) ++ [e] := by
  rw [desc]
  congr 1
  rw [List.flatMap_subtype (g := fun c => if e < c ∧ c < s.next then desc s c else []) (by intro x h; rfl)]
  simp

theorem mem_desc {s : St V X} {e v : Nat} :
    v ∈ desc s e ↔ v = e ∨ ∃ c ∈ (s.effs e).kids, e < c ∧ c < s.next ∧ v ∈ desc s c := by
  rw [desc_eq, List.mem_append, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro (⟨c, hc, h⟩ | h)
    · split at h
      · rename_i hh; exact Or.inr ⟨c, hc, hh.1, hh.2, h⟩
      · exact absurd h List.not_mem_nil
    · exact Or.inl h
  · rintro (h | ⟨c, hc, h1, h2, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨c, hc, by rw [ite_eq_left ⟨h1, h2⟩]; exact h⟩

theorem desc_self (s : St V X) (e : Nat) : e ∈ desc s e := mem_desc.mpr (Or.inl rfl)

/-- An induction on the number of effects after `e`. -/
theorem desc_ind {s : St V X} {P : Nat → Prop} (h : ∀ e, (∀ c, e < c → c < s.next → P c) → P e) (e : Nat) : P e :=
  h e (fun c _ _ => desc_ind h c)
termination_by s.next - e

theorem desc_le {s : St V X} : ∀ (e : Nat), ∀ v ∈ desc s e, e ≤ v ∧ (e < s.next → v < s.next) := by
  refine desc_ind (s := s) (fun e ih v hv => ?_)
  rcases mem_desc.mp hv with h | ⟨c, _, h1, h2, h⟩
  · subst h; exact ⟨Nat.le_refl _, id⟩
  · have := ih c h1 h2 v h
    exact ⟨by omega, fun _ => this.2 h2⟩

/-- The descendants are closed under children. -/
theorem desc_kids {s : St V X} (w : ∀ v < s.next, ∀ c ∈ (s.effs v).kids, v < c ∧ c < s.next) : ∀ (e : Nat), e < s.next → ∀ v ∈ desc s e, ∀ c ∈ (s.effs v).kids, c ∈ desc s e := by
  refine desc_ind (s := s) (fun e ih he v hv c hc => ?_)
  rcases mem_desc.mp hv with h | ⟨d, hd, h1, h2, h⟩
  · subst h
    have := w _ he c hc
    exact mem_desc.mpr (Or.inr ⟨c, hc, this.1, this.2, desc_self s c⟩)
  · exact mem_desc.mpr (Or.inr ⟨d, hd, h1, h2, ih d h1 h2 h2 v h c hc⟩)

/-- A descendant of `e` other than `e` is a child of a descendant. -/
theorem desc_parent {s : St V X} : ∀ (e : Nat), e < s.next → ∀ v ∈ desc s e, v = e ∨
    ∃ p ∈ desc s e, v ∈ (s.effs p).kids := by
  refine desc_ind (s := s) (fun e ih he v hv => ?_)
  rcases mem_desc.mp hv with h | ⟨d, hd, h1, h2, h⟩
  · exact Or.inl h
  · rcases ih d h1 h2 h2 v h with h' | ⟨p, hp, h'⟩
    · subst h'; exact Or.inr ⟨e, desc_self s e, hd⟩
    · exact Or.inr ⟨p, mem_desc.mpr (Or.inr ⟨d, hd, h1, h2, hp⟩), h'⟩

/-! ### Tree order -/

theorem preorder_eq (s : St V X) (e : Nat) :
    preorder s e = e :: (s.effs e).kids.flatMap (fun c => if e < c ∧ c < s.next then preorder s c else []) := by
  rw [preorder]
  congr 1
  rw [List.flatMap_subtype (g := fun c => if e < c ∧ c < s.next then preorder s c else []) (by intro x h; rfl)]
  simp

theorem preorder_path {s : St V X} (w : WF s) : ∀ (e : Nat), e < s.next → ∀ v ∈ preorder s e, v < s.next ∧
    ∃ q, (s.effs v).path = (s.effs e).path ++ q := by
  refine desc_ind (s := s) (fun e ih he v hv => ?_)
  rw [preorder_eq, List.mem_cons, List.mem_flatMap] at hv
  rcases hv with h | ⟨c, hc, h⟩
  · subst h; exact ⟨he, [], (List.append_nil _).symm⟩
  · have hl := w.kidLt he hc
    rw [ite_eq_left hl] at h
    obtain ⟨hv, q, hq⟩ := ih c hl.1 hl.2 hl.2 v h
    have hp := (w.par c hl.2 e (w.kid e he c hc).2.1).2.1
    exact ⟨hv, [(s.effs c).key] ++ q, by rw [hq, hp, List.append_assoc]⟩

/-- **The order of the positions is tree order**: in the depth-first, pre-order traversal of the tree in which the
  children of an effect are visited in the order of [[Children]] (sec-reactivity-effect-records), the positions
  of the effects are increasing. -/
theorem preorder_sorted {s : St V X} (w : WF s) : ∀ (e : Nat), e < s.next →
    (preorder s e).Pairwise (fun a b => Prec (s.effs a).path (s.effs b).path) := by
  refine desc_ind (s := s) (fun e ih he => ?_)
  rw [preorder_eq, List.pairwise_cons]
  constructor
  · intro v hv
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hv
    have hl := w.kidLt he hc
    rw [ite_eq_left hl] at h
    obtain ⟨_, q, hq⟩ := preorder_path w c hl.2 v h
    rw [hq, (w.par c hl.2 e (w.kid e he c hc).2.1).2.1, List.append_assoc]
    exact Prec.ext _ _ _
  · rw [List.pairwise_flatMap]
    constructor
    · intro c hc
      have hl := w.kidLt he hc
      rw [ite_eq_left hl]
      exact ih c hl.1 hl.2 hl.2
    · refine (List.Pairwise.and_mem.mp (w.sorted e he)).imp (fun {a b} h x hx y hy => ?_)
      obtain ⟨ha, hb, h⟩ := h
      have la := w.kidLt he ha
      have lb := w.kidLt he hb
      rw [ite_eq_left la] at hx
      rw [ite_eq_left lb] at hy
      obtain ⟨_, q, hq⟩ := preorder_path w a la.2 x hx
      obtain ⟨_, r, hr⟩ := preorder_path w b lb.2 y hy
      rw [hq, hr, (w.par a la.2 e (w.kid e he a ha).2.1).2.1, (w.par b lb.2 e (w.kid e he b hb).2.1).2.1]
      exact (Left.app q r (Left.sib _ [] [] h)).prec

/-- Every live effect is in the traversal from the root. -/
theorem mem_preorder {s : St V X} (w : WF s) : ∀ (v : Nat), Live s v → v ∈ preorder s 0 := by
  have step : ∀ (e : Nat), e < s.next → ∀ v ∈ preorder s e, ∀ c ∈ (s.effs v).kids, c ∈ preorder s e := by
    refine desc_ind (s := s) (fun e ih he v hv c hc => ?_)
    rw [preorder_eq, List.mem_cons, List.mem_flatMap] at hv
    rw [preorder_eq, List.mem_cons, List.mem_flatMap]
    rcases hv with h | ⟨d, hd, h⟩
    · subst h
      refine Or.inr ⟨c, hc, ?_⟩
      rw [ite_eq_left (w.kidLt he hc), preorder_eq]; exact List.mem_cons_self
    · refine Or.inr ⟨d, hd, ?_⟩
      have hl := w.kidLt he hd
      rw [ite_eq_left hl] at h ⊢
      exact ih d hl.1 hl.2 hl.2 v h c hc
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv
    cases hp : (s.effs v).parent with
    | none => rw [w.root v hv.1 hp, preorder_eq]; exact List.mem_cons_self
    | some p =>
      obtain ⟨h1, _, h2⟩ := w.par v hv.1 p hp
      obtain ⟨h3, h4⟩ := h2 hv.2
      exact step 0 (by have := hv.1; omega) p (ih p h1 ⟨Nat.lt_trans h1 hv.1, h3⟩) v h4

end SvelteReactivity.Pkg07Reactivity07
