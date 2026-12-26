/-
  Annex D.1, package 07-reactivity-07: ProcessBatch as a whole (`process_spec`), and the invariant `PI` of all states
  between batches, in particular of all states that a program reaches (`reach_pi`).

  Clause references: sec-processbatch, sec-flushbatch, sec-flush, sec-mount.
-/
import SvelteReactivity.Pkg07Reactivity07Users

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-- What holds between two batches: the tree is well formed, every branch is `clean` (unless a loop ran out of fuel), the
  lists of the current batch hold effects that exist, and there is no traversal and no eager re-run in progress. -/
structure PI (g : XGraph V X Unit) (s : St V X) : Prop where
  wf : WF s
  pos : 0 < s.next
  ds : Inv g s.ds
  cl : s.stuck = false → ∀ b, Live s b → (s.effs b).kind = .branch → (s.effs b).status = .clean
  lst : Lst s
  ust : Ust s
  opn : Opn s
  acl : ∀ a ∈ s.acts, a.block < s.next
  coll : s.coll = none
  upds : s.upds = none
  dfr : s.dfr = none
  eag : s.eag = none

theorem UI.pi {s : St V X} (i : UI g s) : PI g s :=
  ⟨i.wf, i.pos, i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩

/-! ### Step 1 to 4 -/

theorem openB_status (s : St V X) (v : Nat) : ((openB s).effs v).status = (s.effs v).status ∨
    ∃ p ∈ s.unproc, p.1 = v ∧ ((openB s).effs v).status = p.2 := by
  unfold openB
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i p hp
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, rfl⟩

theorem openB_same (s : St V X) (v : Nat) : SameT (s.effs v) ((openB s).effs v) ∧ ((openB s).effs v).deps = (s.effs v).deps := by
  unfold openB
  dsimp only
  split
  · exact ⟨SameT.refl _, rfl⟩
  · split
    · exact ⟨SameT.refl _, rfl⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

/-- An effect of [[Unprocessed]] is not `clean` when the batch is processed. -/
theorem openB_un {s : St V X} (h : Ust s) {v : Nat} (hv : v ∈ keys s.unproc) : ((openB s).effs v).status ≠ .clean := by
  unfold openB
  dsimp only
  split
  · rename_i hn
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hv
    exact absurd (by simpa using he) (List.find?_eq_none.mp hn p hp)
  · rename_i p hp
    split
    · rename_i hd; rw [hd]; exact fun h => nomatch h
    · exact h p (List.mem_of_find?_eq_some hp)

theorem openB_rj {s : St V X} (i : PI g s) : RJ g (openB s) ∧ (s.stuck = false → Jh (openB s)) := by
  have w : WF (openB s) := i.wf.congr rfl (fun v => (openB_same s v).1) (fun v _ => Or.inl (openB_same s v).2)
  refine ⟨⟨w, i.pos, i.ds, ?_, (fun _ h => nomatch h), ?_, i.acl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, i.dfr, i.eag, fun _ => rfl⟩, ?_⟩
  · refine Lst.step (s := s) (Nat.le_refl _) (fun v _ => (openB_same s v).1.kind) (fun v hv => Or.inl ?_) i.lst
    rcases hv with hv | hv | hv | hv
    · exact (List.mem_append.mp hv).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact nomatch hv
    · exact nomatch hv
    · exact nomatch hv
  · intro h
    refine i.opn ?_
    rcases h with h | h
    · exact absurd rfl h
    · by_cases hu : s.unproc = []
      · right; intro hs; apply h; show s.sched ++ s.unproc.map _ = []; rw [hu, hs]; rfl
      · exact Or.inl hu
  · intro hst b hb hk hc
    exfalso
    have hk' := (openB_same s b).1.kind.symm.trans hk
    have hl : Live s b := ⟨hb.1, by rw [← (openB_same s b).1.dead]; exact hb.2⟩
    rcases openB_status s b with h | ⟨p, hp, h, _⟩
    · exact hc (h.trans (i.cl hst b hl hk'))
    · exact (i.lst b (Or.inr (Or.inl (h ▸ List.mem_map_of_mem hp)))).2 hk'

/-! ### The whole batch -/

theorem rounds_rj (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → RJ g (rounds g n m s)
  | 0, s, i => by
    unfold rounds
    exact ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos, i.ds, i.lst, i.ust, i.opn, i.acl, i.coll,
      i.upds, i.comm, i.dfr, i.eag, i.sc⟩
  | m + 1, s, i => by
    unfold rounds
    split
    · exact i
    · exact rounds_rj hg n m _ (round_rj hg n i)

/-- The state after the rounds of the traversal (step 5 of ProcessBatch). -/
def afterTrav (g : XGraph V X Unit) (n : Nat) (s : St V X) : St V X := rounds g n n (openB s)

/-- The user effects that the batch collected. -/
def collected (g : XGraph V X Unit) (n : Nat) (s : St V X) : List Nat := (afterTrav g n s).coll.getD []

/-- The state after the user effects (step 9 of ProcessBatch). -/
def afterUsers (g : XGraph V X Unit) (n : Nat) (s : St V X) : St V X :=
  (collected g n s).foldl (userVisit g n) (commitB g (afterTrav g n s))

theorem process_eq (n : Nat) (s : St V X) : process g n s = pruneV (afterUsers g n s) := rfl

theorem pruneV_pi {s : St V X} (i : PI g s) : PI g (pruneV s) :=
  ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos, i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll,
    i.upds, i.dfr, i.eag⟩

theorem process_spec (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) :
    RJ g (afterTrav g n s) ∧ UI g (commitB g (afterTrav g n s)) ∧ (∀ e ∈ collected g n s, e < (commitB g (afterTrav g n s)).next) ∧
    UI g (afterUsers g n s) ∧ PI g (process g n s) ∧ (process g n s).comm = true ∧
    ((process g n s).stuck = false → (afterTrav g n s).stuck = false ∧ (afterUsers g n s).stuck = false ∧ s.stuck = false ∧
      RI g (openB s)) := by
  obtain ⟨j, jh⟩ := openB_rj i
  have rj := rounds_rj hg n n _ j
  have back : (afterTrav g n s).stuck = false → s.stuck = false := by
    intro h
    cases hs : s.stuck with
    | false => rfl
    | true => exact absurd (h.symm.trans (rounds_stuck hg n n _ j hs)) (by decide)
  have jh' : (afterTrav g n s).stuck = false → Jh (afterTrav g n s) := fun h =>
    (rounds_ind hg n (P := fun _ => True) (fun _ _ _ _ _ => trivial) n (openB s) { j with jh := jh (back h) } trivial h).1.jh
  obtain ⟨u, g1, _⟩ := commitB_spec rj jh'
  have lt : ∀ e ∈ collected g n s, e < (commitB g (afterTrav g n s)).next := fun e he =>
    Nat.lt_of_lt_of_le (rj.lst e (Or.inr (Or.inr (Or.inr he)))).1 g1.1.next
  obtain ⟨u2, g2, h2⟩ := users_go hg n (collected g n s) _ u lt
  refine ⟨rj, u, lt, u2, pruneV_pi u2.pi, u2.comm, fun h => ?_⟩
  have h : (afterUsers g n s).stuck = false := h
  have h' : (afterTrav g n s).stuck = false := g1.1.stuck.symm.trans (h2 h)
  exact ⟨h', h, back h', { j with jh := jh (back h') }⟩

/-! ### Reachable states -/

/-- Steps from outside a batch keep `PI`. -/
theorem Go.pi {E : Nat → Prop} {s t : St V X} (h : Go g E s t) (i : PI g s) : PI g t := by
  have fr := h.1
  refine ⟨h.2, Nat.lt_of_lt_of_le i.pos fr.next, (fr.ds i.ds).1, fun hst b hb hk => ?_, fr.lst i.lst, fr.ust i.ust, fr.bop.2 i.opn,
    fr.acl i.acl, ?_, ?_, fr.dfr.trans i.dfr, fr.eag.1 i.eag⟩
  · by_cases hbs : b < s.next
    · have hk' := (fr.stat b hbs).kind.symm.trans hk
      exact fr.brc b hbs hk' (i.cl (fr.stuck.symm.trans hst) b (live_mono fr hbs hb) hk')
    · exact (fr.new b (Nat.le_of_not_lt hbs) hb.1).1 hk
  · obtain ⟨l, x⟩ := fr.coll; rw [x, i.coll]; rfl
  · obtain ⟨l, x⟩ := fr.upds; rw [x, i.upds]; rfl

/-- The state in which the root of the tree starts to run. -/
def root0 (f : Fn V X) (vals : Nat → V) : St V X :=
  { St.init vals with
    effs := fset (St.init (X := X) vals).effs 0 ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩
    next := 1 }

theorem mount_eq (f : Fn V X) (vals : Nat → V) : mount g f (St.init vals) =
    (finish 0 (exec g f 0 (Run.new (root0 f vals)) (begin 0 (root0 f vals))).2
      (exec g f 0 (Run.new (root0 f vals)) (begin 0 (root0 f vals))).1).up 0 (fun x => { x with shown := true }) := rfl

/-- What `mount` can change: the root and the effects that it creates run. -/
theorem mount_go (hg : g.Acyclic) (f : Fn V X) (vals : Nat → V) : WF (root0 f vals) ∧
    Go g (· = 0) (begin 0 (root0 f vals)) (mount g f (St.init vals)) := by
  have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
    fset_same (St.init (X := X) vals).effs 0 _
  have n1 : (root0 f vals).next = 1 := rfl
  have z : ∀ {v}, v < (root0 f vals).next → v = 0 := fun h => by rw [n1] at h; omega
  have w : WF (root0 f vals) := by
    constructor
    · intro v hv c hc; rw [z hv, e0] at hc; exact nomatch hc
    · intro c hc p hp; rw [z hc, e0] at hp; exact nomatch hp
    · exact fun c hc _ => z hc
    · intro v hv; rw [z hv, e0]; exact List.Pairwise.nil
    · intro v hv _ c hc; rw [z hv, e0] at hc; exact nomatch hc
    · intro v hv _; rw [z hv, e0]
  have h1 := (soft_begin (g := g) (E := (· = 0)) (root0 f vals) 0 rfl).go w
  have hl : Live (begin 0 (root0 f vals)) 0 := h1.live ⟨by rw [n1]; exact Nat.one_pos, by rw [e0]⟩
  have h2 := exec_go hg f 0 (Run.new (root0 f vals)) _ h1.2 hl
  have h3 := (soft_finish (g := g) (E := (· = 0)) _ 0 (exec g f 0 (Run.new (root0 f vals)) (begin 0 (root0 f vals))).2 rfl
    (h2.live hl).1).go h2.2
  have h4 := (soft_up (g := g) (E := (· = 0)) _ 0 (fun x => { x with shown := true }) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => h) (Or.inl rfl)).go h3.2
  exact ⟨w, h2.seq h1.2 (h3.seq h2.2 h4 (h2.live hl)) hl⟩

theorem mount_pi (hg : g.Acyclic) (f : Fn V X) (vals : Nat → V) : PI g (mount g f (St.init vals)) := by
  obtain ⟨w, h⟩ := mount_go hg f vals
  have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
    fset_same (St.init (X := X) vals).effs 0 _
  refine h.pi ⟨(soft_begin (g := g) (E := (· = 0)) (root0 f vals) 0 rfl).wf w, Nat.one_pos, init_inv g vals, ?_, ?_,
    (fun _ h => nomatch h), (fun h => h.elim (fun h => absurd rfl h) (fun h => absurd rfl h)), (fun _ h => nomatch h), rfl, rfl, rfl, rfl⟩
  · intro _ b hb _
    have : b = 0 := by have : b < 1 := hb.1; omega
    subst this; rw [begin_self]
  · rintro v (h | h | h | h) <;> exact nomatch h

/-- The batches of a flush. -/
theorem batches_pi (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), PI g s → PI g (batches g n m s) ∧
    ((batches g n m s).stuck = false → s.stuck = false ∧ (batches g n m s).bopen = false)
  | 0, s, i => by
    unfold batches
    exact ⟨⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos, i.ds, fun h => i.cl (Bool.or_eq_false_iff.mp h).1,
      i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩, fun h => Bool.or_eq_false_iff.mp h⟩
  | m + 1, s, i => by
    unfold batches
    split
    · obtain ⟨_, _, _, _, p, _, st⟩ := process_spec hg n i
      obtain ⟨a, b⟩ := batches_pi hg n m _ p
      exact ⟨a, fun h => ⟨(st (b h).1).2.2.1, (b h).2⟩⟩
    · rename_i h; exact ⟨i, fun h' => ⟨h', by simpa using h⟩⟩

theorem flush_pi (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hc : s.comm = false) : PI g (flush g n s) ∧
    (flush g n s).comm = false ∧ ((flush g n s).stuck = false → s.stuck = false ∧ (flush g n s).bopen = false) := by
  unfold flush
  split
  · have i' : PI g { s with view := some s.prev } := ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos, i.ds, i.cl,
      i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩
    obtain ⟨a, b⟩ := batches_pi hg n n _ i'
    exact ⟨⟨a.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), a.pos, a.ds, a.cl, a.lst, a.ust, a.opn, a.acl, a.coll,
      a.upds, a.dfr, a.eag⟩, rfl, b⟩
  · rename_i h; exact ⟨i, hc, fun h' => ⟨h', by simpa using h⟩⟩

/-- **Every state that a program reaches between operations satisfies the invariant.** -/
theorem reach_pi (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Reach g f vals n s) :
    PI g s ∧ s.comm = false := by
  induction h with
  | mount => exact ⟨mount_pi hg f vals, (mount_go (g := g) hg f vals).2.1.comm⟩
  | step op _ ih =>
    cases op with
    | set i v => exact ⟨((soft_write (g := g) (E := fun _ => False) none i v _ ih.1.wf (fun _ h => nomatch h)).go ih.1.wf).pi ih.1,
        ((soft_write (g := g) (E := fun _ => False) none i v _ ih.1.wf (fun _ h => nomatch h))).comm.trans ih.2⟩
    | flush => have := flush_pi hg n ih.1 ih.2; exact ⟨this.1, this.2.1⟩

/-- The state in which a flush processes a batch. -/
inductive Batch (g : XGraph V X Unit) (f : Fn V X) (vals : Nat → V) (n : Nat) : St V X → Prop where
  | first {s : St V X} : Reach g f vals n s → s.bopen = true → Batch g f vals n { s with view := some s.prev }
  | next {s : St V X} : Batch g f vals n s → (process g n s).bopen = true → Batch g f vals n (process g n s)

/-- **Every state in which a batch is processed satisfies the invariant.** -/
theorem batch_pi (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Batch g f vals n s) : PI g s := by
  induction h with
  | first h _ =>
    have i := (reach_pi hg h).1
    exact ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos, i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll, i.upds,
      i.dfr, i.eag⟩
  | next _ _ ih => exact (process_spec hg n ih).2.2.2.2.1

end SvelteReactivity.Pkg07Reactivity07
