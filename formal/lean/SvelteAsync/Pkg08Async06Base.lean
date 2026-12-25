/-
  Annex D.9 (SvelteAsync), work package 08-async-06: the runs of reaction bodies, the values that reactions
  read, the operations, and the invariants of the runs and signals of reactions
  (sec-async-dependency-tracking, sec-getabortsignal, sec-runeffect).
-/
import SvelteAsync.Pkg08Async06
import SvelteAsync.Pkg08Async03Refine

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync (W Rid srcVal)
open SvelteAsync.Full.Conn (Cmtd)
open SvelteAsync.Full.Pkg08Async03
  (Comp FEvent fstart ffirst fadvance finit0 fpre Live FLoop StillOr Still commitsOf mem_commitsOf Quiet Keep)
open SvelteAsync.Full.Pkg08Async05 (TSt mark tstep tinit TReach TLoop TOp TLater)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Bodies -/

theorem run_reads {P : RKey → Prop} {po : RKey → Option V} : ∀ {p : RP V}, p.Reads P → ∀ {d : List (RKey × V)} {s : Bool} {v : V},
    p.run po = some (d, s, v) → ∀ q ∈ d, P q.1
  | .pure _, _, d, s, v, h => by simp only [RP.run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; simp
  | .read k c, hr, d, s, v, h => by
    simp only [RP.run] at h
    split at h
    · cases h
    · rename_i x _
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
      cases h2
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hr.1
      · exact run_reads (hr.2 x) h1 q hq
  | .signal c, hr, d, s, v, h => by
    simp only [RP.run, Option.map_eq_some_iff] at h
    obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
    cases h2
    exact run_reads (p := c) hr h1

/-- A run read the values that the oracle gives. -/
theorem run_deps {po : RKey → Option V} : ∀ {p : RP V} {d : List (RKey × V)} {s : Bool} {v : V},
    p.run po = some (d, s, v) → ∀ q ∈ d, po q.1 = some q.2
  | .pure _, d, s, v, h => by simp only [RP.run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; simp
  | .read k c, d, s, v, h => by
    simp only [RP.run] at h
    split at h
    · cases h
    · rename_i x hx
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
      cases h2
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hx
      · exact run_deps h1 q hq
  | .signal c, d, s, v, h => by
    simp only [RP.run, Option.map_eq_some_iff] at h
    obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
    cases h2
    exact run_deps (p := c) h1

/-- A body gives the same result in a world in which the values that it read are the same. -/
theorem run_cons {po po' : RKey → Option V} : ∀ {p : RP V} {d : List (RKey × V)} {s : Bool} {v : V},
    p.run po = some (d, s, v) → (∀ q ∈ d, po' q.1 = some q.2) → p.run po' = some (d, s, v)
  | .pure _, d, s, v, h, _ => h
  | .read k c, d, s, v, h, hc => by
    simp only [RP.run] at h
    split at h
    · cases h
    · rename_i x hx
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
      cases h2
      have h3 := hc (k, x) (by simp)
      simp only at h3
      have h4 := run_cons h1 (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      simp only [RP.run, h3, h4, Option.map_some]
  | .signal c, d, s, v, h, hc => by
    simp only [RP.run, Option.map_eq_some_iff] at h
    obtain ⟨⟨d', s', v'⟩, h1, h2⟩ := h
    cases h2
    simp only [RP.run, run_cons (p := c) h1 hc, Option.map_some]

theorem run_congr {P : RKey → Prop} {po po' : RKey → Option V} (h : ∀ k, P k → po k = po' k) :
    ∀ {p : RP V}, p.Reads P → p.run po = p.run po'
  | .pure _, _ => rfl
  | .read k c, hr => by
    simp only [RP.run, h k hr.1]
    split
    · rfl
    · rename_i x _; rw [run_congr h (hr.2 x)]
  | .signal c, hr => by simp only [RP.run]; rw [run_congr (p := c) h hr]

theorem run_total {P : RKey → Prop} {po : RKey → Option V} (h : ∀ k, P k → (po k).isSome = true) :
    ∀ {p : RP V}, p.Reads P → (p.run po).isSome = true
  | .pure _, _ => rfl
  | .read k c, hr => by
    simp only [RP.run]
    have := h k hr.1
    split
    · rename_i hn; rw [hn] at this; cases this
    · rename_i x _; rw [Option.isSome_map]; exact run_total h (hr.2 x)
  | .signal c, hr => by simp only [RP.run, Option.isSome_map]; exact run_total (p := c) h hr

theorem reads_mono {P P' : RKey → Prop} (h : ∀ k, P k → P' k) : ∀ {p : RP V}, p.Reads P → p.Reads P'
  | .pure _, _ => trivial
  | .read k _, hr => ⟨h k hr.1, fun x => reads_mono h (hr.2 x)⟩
  | .signal c, hr => reads_mono (p := c) h hr

section
variable [DecidableEq V] [Inhabited V]

theorem consR_iff {po : RKey → Option V} {d : List (RKey × V)} : consR po d = true ↔ ∀ q ∈ d, po q.1 = some q.2 := by
  simp [consR, List.all_eq_true]

/-! ## Well-formed programs -/

/-- What code of the content of unit `U` can read (sec-async-dependency-tracking): the async signals and deriveds
  of its own content and of the content that encloses it; `P` restricts the deriveds. -/
def Vis (Q : Prog V) (U : Nat) (P : Nat → Prop) : RKey → Prop
  | .key (.sig _) => True
  | .key (.asy k) => k < Q.P.A.nA ∧ AncU Q.P.A (Q.P.A.pb k) U
  | .pend _ => True
  | .drv d => P d ∧ AncU Q.P.A (Q.du d) U

/-- Well-formedness: that of the component; a derived reads deriveds declared before it; the script steps
  that precede a reaction are in its content or the content around it. -/
structure Prog.WF (Q : Prog V) : Prop where
  comp : Q.P.WF
  drv : ∀ d, (Q.drv d).Reads (Vis Q (Q.du d) (fun e => e < d))
  body : ∀ i, (Q.rx i).body.Reads (Vis Q (Q.rx i).unit (fun _ => True))
  gate : ∀ i, ∀ g ∈ (Q.rx i).gate, g < Q.P.A.nA ∧ AncU Q.P.A (Q.P.A.pb g) (Q.rx i).unit

/-- The value of a derived is that of its body for the current values (sec-get). -/
theorem dval_eq {Q : Prog V} (hQ : Q.WF) (s : Pkg08Async03.FSt V) (pc : Nat → Nat) (d : Nat) :
    dval Q s pc d = ((Q.drv d).run (wo Q s pc)).map (·.2.2) := by
  rw [dval]
  congr 1
  refine run_congr (P := Vis Q (Q.du d) (fun e => e < d)) (fun k hk => ?_) (hQ.drv d)
  cases k with
  | key k => rfl
  | pend B => rfl
  | drv e => simp only [wo, dite_eq_left hk.1]

/-! ## Values of shown content -/

theorem anc_rev {A : App V} {st : St V} (h : Base A st) {U B : Nat} (ha : AncU A U B) (hB : B ∈ st.rev) : U ∈ st.rev := by
  induction ha with
  | refl => exact hB
  | up h0 _ ih =>
    rcases h.revTop _ hB with h1 | h1
    · exact absurd h1 h0
    · exact ih h1

/-- The async signals of content that shows have their committed values. -/
theorem ko_shown {Q : Prog V} {s : Pkg08Async03.FSt V} (h : Base Q.P.A s.st) {k : Nat} (hk : k < Q.P.A.nA)
    (hr : Q.P.A.pb k ∈ s.st.rev) : ∃ c, s.st.shown k = some c ∧ ko Q s (.asy k) = some c.val := by
  obtain ⟨c, hc, _⟩ := h.coh k hk hr
  exact ⟨c, hc, by simp only [ko, hO, ite_eq_left hr, hc, Option.map_some]⟩

theorem dval_total {Q : Prog V} (hQ : Q.WF) {s : Pkg08Async03.FSt V} (h : Base Q.P.A s.st) (pc : Nat → Nat) :
    ∀ d, Q.du d ∈ s.st.rev → (dval Q s pc d).isSome = true := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    rw [dval_eq hQ, Option.isSome_map]
    refine run_total (fun k hk => ?_) (hQ.drv d)
    match k with
    | .key (.sig _) => rfl
    | .key (.asy k) => obtain ⟨c, _, h2⟩ := ko_shown h hk.1 (anc_rev h hk.2 hd); simp only [wo, h2]; rfl
    | .pend _ => rfl
    | .drv e => exact ih e hk.1 (anc_rev h hk.2 hd)

theorem wo_total {Q : Prog V} (hQ : Q.WF) {s : Pkg08Async03.FSt V} (h : Base Q.P.A s.st) (pc : Nat → Nat) {U : Nat}
    (hU : U ∈ s.st.rev) {P : Nat → Prop} : ∀ k, Vis Q U P k → (wo Q s pc k).isSome = true := by
  intro k hk
  match k with
  | .key (.sig _) => rfl
  | .key (.asy k) => obtain ⟨c, _, h2⟩ := ko_shown h hk.1 (anc_rev h hk.2 hU); simp only [wo, h2]; rfl
  | .pend _ => rfl
  | .drv e => exact dval_total hQ h pc e (anc_rev h hk.2 hU)

/-- A reaction of content that shows runs to its end. -/
theorem body_total {Q : Prog V} (hQ : Q.WF) {s : Pkg08Async03.FSt V} (h : Base Q.P.A s.st) (pc : Nat → Nat) {i : Nat}
    (hU : (Q.rx i).unit ∈ s.st.rev) : ((Q.rx i).body.run (wo Q s pc)).isSome = true :=
  run_total (wo_total hQ h pc hU) (hQ.body i)

theorem created_shown {Q : Prog V} (hQ : Q.WF) {s : Pkg08Async03.FSt V} (h : Base Q.P.A s.st) {i : Nat}
    (hU : (Q.rx i).unit ∈ s.st.rev) : created Q s i = true := by
  simp only [created, List.all_eq_true]
  intro g hg
  obtain ⟨h1, h2⟩ := hQ.gate i g hg
  obtain ⟨c, _, h3⟩ := ko_shown h h1 (anc_rev h h2 hU)
  rw [h3]; rfl

/-! ## Operations -/

/-- One step between two visits of the reactions: an operation of the machine, the microtask of the counts, or
  the destruction of reactions. -/
inductive XOp (Q : Prog V) : XSt V → XSt V → Prop where
  | op {x : XSt V} {t' : TSt V} : TOp Q.P x.t t' → XOp Q x (put Q x t')
  | tick (x : XSt V) : XOp Q x (tick Q x)
  | destroy (x : XSt V) (is : List Nat) : XOp Q x (destroy x is)

/-- Every state after a visit of the reactions, also in the middle of an input. -/
inductive XLoop (Q : Prog V) : XSt V → Prop where
  | init : XLoop Q (xinit0 Q)
  | step {x x' : XSt V} : XLoop Q x → XOp Q x x' → XLoop Q x'

/-- `x'` is reached from `x` by such steps. -/
inductive XLater (Q : Prog V) (x : XSt V) : XSt V → Prop where
  | refl : XLater Q x x
  | step {x' x'' : XSt V} : XLater Q x x' → XOp Q x' x'' → XLater Q x x''

theorem XLater.trans {Q : Prog V} {a b c : XSt V} (h1 : XLater Q a b) (h2 : XLater Q b c) : XLater Q a c := by
  induction h2 with
  | refl => exact h1
  | step _ o ih => exact .step ih o

theorem xlater_loop {Q : Prog V} {x x' : XSt V} (h : XLoop Q x) (l : XLater Q x x') : XLoop Q x' := by
  induction l with
  | refl => exact h
  | step _ o ih => exact .step ih o

theorem xop_t {Q : Prog V} {x x' : XSt V} (o : XOp Q x x') : x'.t = x.t ∨ TOp Q.P x.t x'.t := by
  cases o with
  | op o => right; rw [put_t]; exact o
  | tick => exact .inl (foldl_t Q _ _).1
  | destroy is => exact .inl rfl

theorem xloop_t {Q : Prog V} {x : XSt V} (h : XLoop Q x) : TLoop Q.P x.t := by
  induction h with
  | init => rw [show (xinit0 Q).t = _ from put_t _ _ _]; exact .init
  | step _ o ih =>
    rcases xop_t o with h1 | h1
    · rw [h1]; exact ih
    · exact (Pkg08Async05.top_loop h1).2

theorem xlater_t {Q : Prog V} {x x' : XSt V} (l : XLater Q x x') : TLater Q.P x.t x'.t := by
  induction l with
  | refl => exact .refl
  | step _ o ih =>
    rcases xop_t o with h1 | h1
    · rw [h1]; exact ih
    · exact .step ih h1

theorem xstab_later {Q : Prog V} : ∀ (n : Nat) {x : XSt V}, TLoop Q.P x.t → XLater Q x (xstab Q n x)
  | 0, _, _ => .refl
  | n + 1, x, h => by
    simp only [xstab]
    split
    · exact .refl
    · rename_i s' he
      have o : TOp Q.P x.t (mark Q.P s' x.t.cm) := .next h he
      refine (XLater.step .refl (.op o)).trans (xstab_later n ?_)
      rw [put_t]; exact (Pkg08Async05.top_loop o).2

theorem xdo_later {Q : Prog V} {x : XSt V} (h : TReach Q.P x.t) (e : XIn V) : XLater Q x (xdo Q x e) := by
  cases e with
  | tick => exact .step .refl (.tick x)
  | destroy is => exact .step .refl (.destroy x is)
  | inp e =>
    have o1 : TOp Q.P x.t (mark Q.P (fstart Q.P x.t.s e) x.t.cm) := .start e h
    have o2 : TOp Q.P (put Q x (mark Q.P (fstart Q.P x.t.s e) x.t.cm)).t
        (mark Q.P (ffirst Q.P x.t.s e) (put Q x (mark Q.P (fstart Q.P x.t.s e) x.t.cm)).t.cm) := by
      rw [put_t]; exact .first e h
    refine (XLater.step (.step .refl (.op o1)) (.op o2)).trans (xstab_later _ ?_)
    rw [put_t]; exact (Pkg08Async05.top_loop o2).2

theorem xreach_loop {Q : Prog V} {x : XSt V} (h : XReach Q x) : XLoop Q x := by
  induction h with
  | init =>
    refine xlater_loop .init (xstab_later _ ?_)
    rw [show (xinit0 Q).t = _ from put_t _ _ _]; exact .init
  | step e hr ih => exact xlater_loop ih (xdo_later (xreach_t hr) e)

theorem xrun_later {Q : Prog V} : ∀ (es : List (XIn V)) {x : XSt V}, XReach Q x → XLater Q x (xrun Q x es)
  | [], _, _ => .refl
  | e :: es, _, h => (xdo_later (xreach_t h) e).trans (xrun_later es (.step e h))

/-! ## What operations keep -/

/-- An operation keeps the committed writes and the log. -/
theorem top_keep {P : Comp V} (hP : P.WF) {t t' : TSt V} (o : TOp P t t') : Keep t.s.st t'.s.st := by
  cases o with
  | start e h => exact Pkg08Async03.keep_fstart (Pkg08Async03.freach_inv hP (Pkg08Async05.treach_freach h)) e
  | @first t0 e h =>
    have i := Pkg08Async03.fstart_inv hP (Pkg08Async03.freach_inv hP (Pkg08Async05.treach_freach h)) e
    show Keep (fstart P t0.s e).st (ffirst P t0.s e).st
    rcases Pkg08Async05.ffirst_cases (P := P) t0.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact (Pkg08Async03.keep_op i.inv o).trans (Pkg08Async03.keep_revalAll P.A s0)
    · rw [he]; exact .refl _
  | next h he =>
    have i := Pkg08Async03.floop_inv hP (Pkg08Async05.tloop_floop h)
    obtain ⟨s0, o, hs⟩ := Pkg08Async05.fadvance_cases he
    subst hs
    exact (Pkg08Async03.keep_op i.inv o).trans (Pkg08Async03.keep_revalAll P.A s0)

theorem top_rev {P : Comp V} {t t' : TSt V} (o : TOp P t t') : ∀ B ∈ t.s.st.rev, B ∈ t'.s.st.rev := by
  cases o with
  | start e h =>
    intro B hB
    show B ∈ (fpre P t.s e).st.rev
    rw [(Pkg08Async03.fpre_shown P t.s e).1]; exact hB
  | @first t0 e h =>
    intro B hB
    show B ∈ (ffirst P t0.s e).st.rev
    rcases Pkg08Async05.ffirst_cases (P := P) t0.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact Pkg08Async03.op_rev o B hB
    · rw [he]; exact hB
  | next h he =>
    obtain ⟨s0, o, hs⟩ := Pkg08Async05.fadvance_cases he
    subst hs
    intro B hB
    exact Pkg08Async03.op_rev o B hB

theorem tlater_keep {P : Comp V} (hP : P.WF) {t t' : TSt V} (l : TLater P t t') : Keep t.s.st t'.s.st := by
  induction l with
  | refl => exact .refl _
  | step _ o ih => exact ih.trans (top_keep hP o)

theorem tlater_rev {P : Comp V} {t t' : TSt V} (l : TLater P t t') : ∀ B ∈ t.s.st.rev, B ∈ t'.s.st.rev := by
  induction l with
  | refl => exact fun _ h => h
  | step _ o ih => exact fun B h => top_rev o B (ih B h)

theorem tlater_cmtd {P : Comp V} (hP : P.WF) {t t' : TSt V} (l : TLater P t t') {n : Nat} (h : Cmtd t.s.st n) : Cmtd t'.s.st n := by
  obtain ⟨_, ext, he, _⟩ := tlater_keep hP l
  exact Pkg08Async03.cmtd_log ⟨ext, he⟩ h

/-- An operation commits a batch, or nothing that shows changes. -/
theorem top_still {P : Comp V} (hP : P.WF) {t t' : TSt V} (o : TOp P t t') : StillOr P t.s t'.s := by
  cases o with
  | start e h => exact .inl (Pkg08Async03.fstart_still hP (Pkg08Async05.treach_freach h) e)
  | @first t0 e h =>
    show StillOr P (fstart P t0.s e) (ffirst P t0.s e)
    have hr := Pkg08Async05.treach_freach h
    cases hc : Pkg08Async03.forkReady (fstart P t0.s e) e with
    | none => unfold ffirst; rw [hc]; exact .inl (.refl P _)
    | some c => exact Pkg08Async03.opStep_still hP (.start e hr) (.fork hr hc)
  | next h he => exact Pkg08Async03.opStep_still hP (Pkg08Async05.tloop_floop h) (.adv he)

theorem tlater_still {P : Comp V} (hP : P.WF) {t t' : TSt V} (l : TLater P t t') : StillOr P t.s t'.s := by
  induction l with
  | refl => exact .inl (.refl P _)
  | step _ o ih => exact ih.trans (top_still hP o)

/-! ## The invariants of runs and signals -/

/-- Every run is recorded with its inputs, the last run of a reaction is the one with the highest number,
  and the signal of a run is aborted exactly when the run requested it and a later run or the destruction of the
  reaction has replaced the run (sec-getabortsignal). -/
structure LInv (Q : Prog V) (x : XSt V) : Prop where
  cur : ∀ i c, x.cur i = some c → c.i = i ∧ .run c ∈ x.log
  run : ∀ r, .run r ∈ x.log → ∃ c, x.cur r.i = some c ∧ r.gen ≤ c.gen ∧ (r.gen = c.gen → r = c)
  ab : ∀ i g, .abort i g ∈ x.log ↔ ∃ r, .run r ∈ x.log ∧ r.i = i ∧ r.gen = g ∧ r.sig = true ∧
    (x.dead i = true ∨ ∃ c, x.cur i = some c ∧ c.gen ≠ g)
  rcd : ∀ r, .run r ∈ x.log → (Q.rx r.i).body.run (wo Q r.s r.pc) = some (r.deps, r.sig, r.val) ∧
    ((Q.rx r.i).kind.deferred = true → (Q.rx r.i).unit ∈ r.s.st.rev) ∧ ∃ t0, TLoop Q.P t0 ∧ r.s = t0.s ∧ TLater Q.P t0 x.t

theorem mem_abortOf {o : Option (Rec V)} {i g : Nat} :
    XEv.abort i g ∈ abortOf o ↔ ∃ c, o = some c ∧ c.sig = true ∧ i = c.i ∧ g = c.gen := by
  unfold abortOf
  cases o with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left']
    cases c.sig <;> simp

theorem run_not_abortOf {o : Option (Rec V)} {r : Rec V} : XEv.run r ∉ abortOf o := by
  unfold abortOf; split
  · split <;> simp
  · simp

theorem mayRun_spec {Q : Prog V} {x : XSt V} {i : Nat} (h : mayRun Q x i = true) :
    x.dead i = false ∧ ((Q.rx i).kind.deferred = true → (Q.rx i).unit ∈ x.t.s.st.rev) := by
  simp only [mayRun, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hd => ?_⟩
  rcases h.2 with h2 | h2
  · rw [hd] at h2; cases h2
  · exact h2

theorem fire_inv {Q : Prog V} {x : XSt V} (h : LInv Q x) (ht : TLoop Q.P x.t) {i : Nat} (hm : mayRun Q x i = true) :
    LInv Q (fire Q x i) := by
  obtain ⟨hd, hu⟩ := mayRun_spec hm
  unfold fire
  split
  · exact h
  · rename_i d s v hrun
    generalize hg : nextGen (x.cur i) = g
    -- the number is new
    have hnew : ∀ r, XEv.run r ∈ x.log → r.i = i → r.gen < g := by
      intro r hr hi
      obtain ⟨c, h1, h2, _⟩ := h.run r hr
      rw [hi] at h1; rw [h1] at hg; simp only [nextGen] at hg; omega
    have hmem : ∀ {r : Rec V} {nr : Rec V}, XEv.run r ∈ x.log ++ abortOf (x.cur i) ++ [.run nr] ↔ XEv.run r ∈ x.log ∨ r = nr := by
      intro r nr
      simp only [List.mem_append, List.mem_singleton, XEv.run.injEq]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact .inl h1
        · exact absurd h1 run_not_abortOf
        · exact .inr h1
      · rintro (h1 | h1)
        · exact .inl (.inl h1)
        · exact .inr h1
    refine ⟨fun k c hc => ?_, fun r hr => ?_, fun k g' => ?_, fun r hr => ?_⟩
    · simp only at hc
      split at hc
      · rename_i hk; cases hc; exact ⟨hk.symm, hmem.2 (.inr rfl)⟩
      · obtain ⟨h1, h2⟩ := h.cur k c hc; exact ⟨h1, hmem.2 (.inl h2)⟩
    · simp only
      rcases hmem.1 hr with hr | rfl
      · by_cases hi : r.i = i
        · rw [ite_eq_left hi]
          have := hnew r hr hi
          exact ⟨_, rfl, by simp only; omega, fun he => by simp only at he; omega⟩
        · rw [ite_eq_right hi]; exact h.run r hr
      · exact ⟨_, ite_eq_left rfl, Nat.le_refl _, fun _ => rfl⟩
    · simp only
      rw [List.mem_append, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h1 | h1) | h1)
        · obtain ⟨r, h2, h3, h4, h5, h6⟩ := (h.ab k g').1 h1
          refine ⟨r, hmem.2 (.inl h2), h3, h4, h5, ?_⟩
          rcases h6 with h6 | ⟨c, h6, h7⟩
          · exact .inl h6
          · by_cases hk : k = i
            · rw [ite_eq_left hk]
              have := hnew r h2 (h3.trans hk)
              exact .inr ⟨_, rfl, by simp only; omega⟩
            · rw [ite_eq_right hk]; exact .inr ⟨c, h6, h7⟩
        · obtain ⟨c, h2, h3, h4, h5⟩ := mem_abortOf.1 h1
          obtain ⟨h6, h7⟩ := h.cur i c h2
          refine ⟨c, hmem.2 (.inl h7), h4.symm, h5.symm, h3, .inr ⟨_, ite_eq_left (h4.trans h6), ?_⟩⟩
          have := hnew c h7 h6
          simp only; omega
        · cases h1
      · rintro ⟨r, h2, h3, h4, h5, h6⟩
        rcases hmem.1 h2 with h2x | rfl
        · by_cases hk : k = i
          · subst hk
            obtain ⟨c, h7, h8, h9⟩ := h.run r h2x
            rw [h3] at h7
            by_cases he : r.gen = c.gen
            · have := h9 he
              subst this
              exact .inl (.inr (mem_abortOf.2 ⟨r, h7, h5, h3.symm, h4.symm⟩))
            · exact .inl (.inl ((h.ab k g').2 ⟨r, h2x, h3, h4, h5, .inr ⟨c, h7, fun hc => he (h4.trans hc.symm)⟩⟩))
          · rw [ite_eq_right hk] at h6
            exact .inl (.inl ((h.ab k g').2 ⟨r, h2x, h3, h4, h5, h6⟩))
        · simp only at h3 h4
          subst h3
          rcases h6 with h6 | ⟨c, h6, h7⟩
          · rw [hd] at h6; cases h6
          · rw [ite_eq_left rfl] at h6; cases h6; exact absurd h4 h7
    · rcases hmem.1 hr with hr | rfl
      · exact h.rcd r hr
      · exact ⟨hrun, hu, x.t, ht, rfl, .refl⟩

theorem visit_inv {Q : Prog V} {x : XSt V} (h : LInv Q x) (ht : TLoop Q.P x.t) (i : Nat) : LInv Q (visit Q x i) := by
  unfold visit
  split
  · rename_i hm
    repeat' split
    all_goals first
      | exact h
      | exact fire_inv h ht hm
  · exact h

theorem fold_inv {Q : Prog V} : ∀ (l : List Nat) {x : XSt V}, LInv Q x → TLoop Q.P x.t → LInv Q (l.foldl (visit Q) x)
  | [], _, h, _ => h
  | i :: l, x, h, ht => fold_inv l (visit_inv h ht i) (by rw [(visit_t Q x i).1]; exact ht)

theorem linv_move {Q : Prog V} {x : XSt V} (h : LInv Q x) {t' : TSt V} (pc : Nat → Nat) (hl : TLater Q.P x.t t') :
    LInv Q { x with t := t', pc := pc } :=
  ⟨h.cur, h.run, h.ab, fun r hr => by
    obtain ⟨h1, h2, t0, h3, h4, h5⟩ := h.rcd r hr
    exact ⟨h1, h2, t0, h3, h4, h5.trans hl⟩⟩

theorem destroy_inv {Q : Prog V} {x : XSt V} (h : LInv Q x) (is : List Nat) : LInv Q (destroy x is) := by
  have hmem : ∀ {r : Rec V}, XEv.run r ∈ (destroy x is).log ↔ XEv.run r ∈ x.log := by
    intro r
    simp only [destroy, List.mem_append, List.mem_flatten, List.mem_map]
    refine ⟨?_, .inl⟩
    rintro (h1 | ⟨l, ⟨i, _, rfl⟩, h1⟩)
    · exact h1
    · exact absurd h1 run_not_abortOf
  refine ⟨fun i c hc => ⟨(h.cur i c hc).1, hmem.2 (h.cur i c hc).2⟩, fun r hr => h.run r (hmem.1 hr), fun i g => ?_,
    fun r hr => h.rcd r (hmem.1 hr)⟩
  constructor
  · intro ha
    simp only [destroy, List.mem_append, List.mem_flatten, List.mem_map, List.mem_filter, List.mem_eraseDups] at ha
    rcases ha with ha | ⟨l, ⟨k, ⟨hk, _⟩, rfl⟩, h1⟩
    · obtain ⟨r, h2, h3, h4, h5, h6⟩ := (h.ab i g).1 ha
      refine ⟨r, hmem.2 h2, h3, h4, h5, ?_⟩
      rcases h6 with h6 | h6
      · exact .inl (by simp [destroy, h6])
      · exact .inr h6
    · obtain ⟨c, h2, h3, h4, h5⟩ := mem_abortOf.1 h1
      obtain ⟨h6, h7⟩ := h.cur k c h2
      exact ⟨c, hmem.2 h7, h4.symm, h5.symm, h3, .inl (by simp [destroy, h4, h6, hk])⟩
  · rintro ⟨r, h2, h3, h4, h5, h6⟩
    have h2' := hmem.1 h2
    simp only [destroy, List.mem_append]
    by_cases hold : x.dead i = true ∨ ∃ c, x.cur i = some c ∧ c.gen ≠ g
    · exact .inl ((h.ab i g).2 ⟨r, h2', h3, h4, h5, hold⟩)
    · right
      rcases h6 with h6 | h6
      · have hd : x.dead i = false := by
          cases hx : x.dead i with
          | true => exact absurd (.inl hx) hold
          | false => rfl
        simp only [destroy, hd, Bool.false_or, decide_eq_true_eq] at h6
        obtain ⟨c, h7, _, h9⟩ := h.run r h2'
        rw [h3] at h7
        have hg : c.gen = g := Classical.byContradiction (fun hne => hold (.inr ⟨c, h7, hne⟩))
        have := h9 (h4.trans hg.symm)
        subst this
        exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_eraseDups.2 h6, by rw [hd]; rfl⟩, rfl⟩,
          mem_abortOf.2 ⟨r, h7, h5, h3.symm, h4.symm⟩⟩
      · exact absurd (.inr h6) hold

theorem xop_inv {Q : Prog V} {x x' : XSt V} (h : LInv Q x) (ht : TLoop Q.P x.t) (o : XOp Q x x') : LInv Q x' := by
  cases o with
  | op o =>
    exact fold_inv _ (linv_move h x.pc (.step .refl o)) (Pkg08Async05.top_loop o).2
  | tick => exact fold_inv _ (linv_move h _ .refl) ht
  | destroy is => exact destroy_inv h is

theorem xloop_inv {Q : Prog V} {x : XSt V} (h : XLoop Q x) : LInv Q x := by
  induction h with
  | init =>
    refine fold_inv (x := { t := mark Q.P (finit0 Q.P) [] }) _ ⟨by simp, by simp, by simp, by simp⟩ .init
  | step hl o ih => exact xop_inv ih (xloop_t hl) o

/-! ## After a visit, nothing is left to run -/

/-- Reaction `i` has nothing to do: its last run read the current values; or it has not run, and its declaration
  has not been reached; or it waits for an async signal. -/
def Idle (Q : Prog V) (x : XSt V) (i : Nat) : Prop :=
  match x.cur i with
  | some c => consR (wo Q x.t.s x.pc) c.deps = true ∨ (Q.rx i).body.run (wo Q x.t.s x.pc) = none
  | none => created Q x.t.s i = false ∨ (Q.rx i).body.run (wo Q x.t.s x.pc) = none

def Fresh (Q : Prog V) (x : XSt V) : Prop := ∀ i < Q.nR, mayRun Q x i = true → Idle Q x i

theorem visit_cur {Q : Prog V} {x : XSt V} {i j : Nat} (h : j ≠ i) : (visit Q x i).cur j = x.cur j := by
  unfold visit
  repeat' split
  all_goals first
    | rfl
    | (unfold fire; split; · rfl
       · simp only [ite_eq_right h])

theorem idle_visit {Q : Prog V} {x : XSt V} {i : Nat} (hm : mayRun Q x i = true) : Idle Q (visit Q x i) i := by
  have hfire : Idle Q (fire Q x i) i := by
    unfold fire
    cases hr : (Q.rx i).body.run (wo Q x.t.s x.pc) with
    | none => simp only [Idle]; split <;> exact .inr hr
    | some p =>
      obtain ⟨d, s, v⟩ := p
      simp only [Idle, ite_true]
      exact .inl (consR_iff.2 (run_deps hr))
  unfold visit
  rw [ite_eq_left hm]
  split
  · rename_i c hc
    split
    · rename_i h1; simp only [Idle, hc]; exact .inl h1
    · exact hfire
  · rename_i hc
    split
    · exact hfire
    · rename_i h1; simp only [Idle, hc]; exact .inl (by simpa using h1)

theorem idle_congr {Q : Prog V} {x x' : XSt V} {i : Nat} (ht : x'.t = x.t) (hp : x'.pc = x.pc) (hc : x'.cur i = x.cur i)
    (h : Idle Q x i) : Idle Q x' i := by unfold Idle at h ⊢; rw [ht, hp, hc]; exact h

theorem fold_idle {Q : Prog V} : ∀ (l : List Nat) (x : XSt V) (i : Nat), mayRun Q x i = true → (i ∈ l ∨ Idle Q x i) →
    Idle Q (l.foldl (visit Q) x) i
  | [], x, i, _, h => by
    rcases h with h | h
    · cases h
    · exact h
  | j :: l, x, i, hm, h => by
    obtain ⟨t1, t2, t3⟩ := visit_t Q x j
    have hm' : mayRun Q (visit Q x j) i = true := by unfold mayRun at hm ⊢; rw [t1, t3]; exact hm
    refine fold_idle l _ i hm' ?_
    by_cases hij : i = j
    · subst hij; exact .inr (idle_visit hm)
    · rcases h with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h hij
        · exact .inl h
      · exact .inr (idle_congr t1 t2 (visit_cur hij) h)

theorem mem_order {Q : Prog V} {i : Nat} : i ∈ order Q ↔ i < Q.nR := by
  simp only [order, List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
  cases (Q.rx i).kind.deferred <;> simp

theorem react_fresh (Q : Prog V) (x : XSt V) : Fresh Q (react Q x) := by
  intro i hi hm
  obtain ⟨t1, _, t3⟩ := foldl_t Q (order Q) x
  refine fold_idle _ _ i ?_ (.inl (mem_order.2 hi))
  unfold mayRun react at hm
  unfold mayRun; rw [t1, t3] at hm; exact hm

theorem xloop_fresh {Q : Prog V} {x : XSt V} (h : XLoop Q x) : Fresh Q x := by
  induction h with
  | init => exact react_fresh Q _
  | step _ o ih =>
    cases o with
    | op _ => exact react_fresh Q _
    | tick => exact react_fresh Q _
    | destroy is =>
      intro i hi hm
      refine idle_congr rfl rfl rfl (ih i hi ?_)
      simp only [mayRun, destroy, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hm ⊢
      exact ⟨hm.1.1, hm.2⟩

end

end SvelteAsync.Full.Pkg08Async06
