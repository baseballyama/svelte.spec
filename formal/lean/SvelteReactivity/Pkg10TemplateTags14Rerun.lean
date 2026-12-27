/-
  Annex D.1, package 10-template-tags-14: when a debug tag logs again (req debug.rerun, req debug.legacy-rerun).

  * `Logs`: how many entries of a debug tag a flush writes. `flush_count`: one if the tag is due, and none otherwise.
  * `Last`: the last run of the effect of the tag: what it logged, and what it depends on. `mount_last`, `flush_last`: the runs of an instantiation and of a flush.
  * `var_dep`: the tag depends on the signal of each argument, in both modes. `deep_dep`: in runes mode it depends on the source of each property that it copied from a
    state proxy, at any depth.
  * `rerun_iff`, `var_rerun`, `deep_rerun`, `legacy_rerun`, `other_silent`.

  Clause references: sec-renderdebugtag, sec-flush, sec-isdirty, sec-commitdependencies, sec-get, sec-internalset, sec-annex-f-debug-legacy.
-/
import SvelteReactivity.Pkg10TemplateTags14Log
import SvelteReactivity.Pkg10TemplateTags14Other
import SvelteReactivity.Pkg10TemplateTags14Far
import SvelteReactivity.Pkg04State08

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt EnvStays SrcInv SrcAt SrcGrow EnvSrc prm_src prm_stays Sourced OwnInv OwnAt EnvOwn prm_own Born)
open SvelteReactivity.Pkg06Props08 (changes derive Der CV)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {md : Mode}

/-! ### The number of entries -/

/-- In the state `s` a flush that completes adds entries to the console of which `k` are of the debug tag number `i`; each of them has the object that the effect of the tag makes of
  the arguments at that time (`Printed`): the values of the signals are those of `s`. -/
def Logs (C : Ctx P) (md : Mode) (n : Nat) (s : S P) (i k : Nat) : Prop :=
  ∃ L, (flush C md (n + 1) s).2.log = s.log ++ L ∧ (L.filter (fun en => en.tag == i)).length = k ∧
    ∀ en ∈ L, en.tag = i → ∃ t h, s.tags[i]? = some t ∧ Kept s.h h ∧ Printed C md t.args h s.σ en

theorem filter_one {α : Type} (f : α → Nat) (i : Nat) : ∀ (L : List α), (L.filter (fun a => f a == i)).length = (L.map f).count i
  | [] => rfl
  | a :: L => by
    rw [List.filter_cons, List.map_cons, List.count_cons]
    by_cases h : f a = i
    · simp [h, filter_one f i L]
    · simp [h, filter_one f i L]

/-- **A debug tag logs once in a flush if its effect is due, and otherwise not** (sec-flush, sec-runeffect), however many changes made it due. -/
theorem flush_count (n : Nat) {s : S P} (hd : DerOk s) (hR : ReadsAll C s) (h : (flush C md (n + 1) s).1 = none) (i : Nat) : Logs C md n s i (if s.due C.E i then 1 else 0) := by
  obtain ⟨_, _, L, h1, h2⟩ := flush_reads (C := C) (md := md) n hd hR h
  refine ⟨L, h1, ?_, fun en he hi => ?_⟩
  · rw [filter_one (fun en => en.tag) i L, h2.tags]
    have hn : ((List.range s.tags.length).filter (s.due C.E)).Nodup := List.nodup_range.filter _
    rw [hn.count]
    simp only [List.mem_filter, List.mem_range]
    by_cases hx : s.due C.E i = true
    · simp [hx, due_lt hx]
    · simp [hx]
  · obtain ⟨t, h', a, _, b, c⟩ := h2.objs en he
    exact ⟨t, h', hi ▸ a, b, c⟩

/-- The code of the program keeps the proxies and the signals that exist (`Pkg04State06.prm_evalStm`: every program without `$state` in a run does). -/
def Handlers (ms : List (M P Unit)) : Prop := ∀ m ∈ ms, Ev StaysAt m

theorem act_kept {m : M P Unit} (hm : Ev StaysAt m) (s : S P) : Kept s.h (act C md m s).h := by
  have := Prg.All.exec (Q := fun r : Res P Unit => Stays (endRun s.h) r.mem) (eqOf C.E.O md) s.σ _ (hm (endRun s.h))
  exact (Kept.of this).outside

theorem acts_kept : ∀ {ms : List (M P Unit)}, Handlers ms → ∀ (s : S P), Kept s.h (acts C md ms s).h ∧ (acts C md ms s).ders = s.ders ∧ (acts C md ms s).log = s.log ∧ (acts C md ms s).tags.length = s.tags.length
  | [], _, s => ⟨.refl _, rfl, rfl, rfl⟩
  | m :: ms, hm, s => by
    obtain ⟨a, b, c, d⟩ := acts_kept (ms := ms) (fun m' h => hm m' (.tail _ h)) (act C md m s)
    exact ⟨(act_kept (hm m (.head _)) s).trans a, b, c, by rw [show acts C md (m :: ms) s = acts C md ms (act C md m s) from rfl, d, act_tags, List.length_map]⟩

theorem acts_derOk {ms : List (M P Unit)} (hm : Handlers ms) {s : S P} (hd : DerOk s) : DerOk (acts C md ms s) := fun d h => by
  obtain ⟨a, b, _⟩ := acts_kept (C := C) (md := md) hm s
  exact Nat.lt_of_lt_of_le (hd d (b ▸ h)) a.nsrc

theorem acts_readsAll {ms : List (M P Unit)} (hm : Handlers ms) {s : S P} (hR : ReadsAll C s) : ReadsAll C (acts C md ms s) := fun i t hi hl => by
  obtain ⟨_, _, _, d⟩ := acts_kept (C := C) (md := md) hm s
  have hlt : i < s.tags.length := by rw [← d]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨b, h1, _⟩ := acts_tag (C := C) (md := md) ms (List.getElem?_eq_getElem hlt)
  rw [hi] at h1; cases h1
  exact hR i s.tags[i] (List.getElem?_eq_getElem hlt) hl

/-- A change by one of several pieces of code. -/
theorem touched_mid {m : M P Unit} {x : Nat} : ∀ (pre post : List (M P Unit)) (s : S P), x ∈ changes (eqOf C.E.O md) (acts C md pre s).σ (m (endRun (acts C md pre s).h)) →
    Touched C md (pre ++ m :: post) s x
  | [], post, s, h => .inl h
  | m' :: pre, post, s, h => .inr (touched_mid pre post (act C md m' s) h)

/-- The state before the handlers and the flush after them: the entries that the debug tag number `i` writes. -/
def Again (C : Ctx P) (md : Mode) (n : Nat) (ms : List (M P Unit)) (s : S P) (i k : Nat) : Prop :=
  (acts C md ms s).log = s.log ∧ Logs C md n (acts C md ms s) i k

open Classical in
/-- **A debug tag logs again, once per flush, exactly in a flush before which a signal changed that its last run depends on** (req debug.rerun). The tag number `i` is
  instantiated and not dirty in `s`; `ms` is any code of the program (event handlers and so on) that runs before the next flush. The number of entries of the tag is one if this
  code changed a source on which the tag depends, or a derived on which it depends now has another value, and it is zero otherwise. -/
theorem rerun_iff (n : Nat) {ms : List (M P Unit)} (hm : Handlers ms) {s : S P} (hd : DerOk s) (hR : ReadsAll C s) {i : Nat} {t : Tag P} (ht : s.tags[i]? = some t) (hl : t.live = true)
    (hs : t.rcd.stale = false) (h : (flush C md (n + 1) (acts C md ms s)).1 = none) :
    Again C md n ms s i (if (∃ x ∈ t.rcd.deps, Touched C md ms s x) ∨ (∃ x ∈ t.rcd.deps, (acts C md ms s).moved C.E t.rcd x = true) then 1 else 0) := by
  have h1 := flush_count n (acts_derOk hm hd) (acts_readsAll hm hR) h i
  refine ⟨(acts_kept hm s).2.2.1, ?_⟩
  have h2 := due_acts (C := C) (md := md) ms ht hl hs
  by_cases hx : (acts C md ms s).due C.E i = true
  · rw [ite_eq_left hx] at h1; rw [ite_eq_left (h2.1 hx)]; exact h1
  · rw [ite_eq_right hx] at h1; rw [ite_eq_right (fun h => hx (h2.2 h))]; exact h1

/-! ### What the run of the effect of a debug tag reads -/

/-- The program of a debug tag, for its dependencies: the functions of the program and the evaluation of the arguments keep the kinds of the objects, the sources of the proxies, and
  the run. -/
structure Follows (C : Ctx P) (args : List (Arg P)) : Prop where
  keeps : Keeps C.E
  own : EnvOwn C.E
  src : ∀ a ∈ args, Ev SrcAt a.read
  argOwn : ∀ a ∈ args, Ev OwnAt a.read
  stays : ∀ a ∈ args, Ev StaysAt a.read

/-- The memory `h1` belongs to a run that is in progress and that started in the memory `h`. -/
structure Entered (h h1 : H P) : Prop where
  inrun : InRun h1
  own : OwnInv h1
  run : h1.run = h.run
  stays : Stays h h1
  owned : ∀ s ∈ h1.owned, s ∈ h.owned ∨ h.nsrc ≤ s

theorem Entered.refl {h : H P} (hi : InRun h) (ho : OwnInv h) : Entered h h := ⟨hi, ho, rfl, .refl _, fun _ h => .inl h⟩

theorem Entered.step {eq : Nat → SV P → SV P → Bool} {α : Type} {m : M P α} {h0 : H P} {s s' : Cf P} {a : α} {B : Acts P} (e : Entered h0 s.h) (h1 : Ev SrcAt m) (ho : Ev OwnAt m) (h2 : Ev StaysAt m) (r : Run eq m s a B s') :
    Entered h0 s'.h := by
  unfold Run at r
  have g1 := Prg.All.exec eq s.σ _ (h1 s.h e.inrun.srcs)
  have g2 := Prg.All.exec eq s.σ _ (h2 s.h)
  have g0 := Prg.All.exec eq s.σ _ (ho s.h e.own)
  rw [r] at g0 g1 g2
  obtain ⟨g3, _, g4⟩ := g1
  exact ⟨⟨by rw [show s'.h.rx = s.h.rx from g4.rx]; exact e.inrun.rx, (show s'.h.untrack = s.h.untrack from g4.untrack).trans e.inrun.untrack, g3⟩, g0.1, (show s'.h.run = s.h.run from g4.run).trans e.run,
    e.stays.trans g2, fun x hx => (g4.newOwned x hx).elim (e.owned x) (fun h => .inr (Nat.le_trans e.stays.nsrc h))⟩

theorem src_untrack {α : Type} {m : M P α} (hm : Ev SrcAt m) : Ev SrcAt (untrack m) := fun h hi =>
  Prg.All.bind (Q := fun r : Res P α => SrcInv r.mem ∧ SrcGrow { h with untrack := true } r.mem ∧ SameRun { h with untrack := true } r.mem) (fun r ⟨a, b, c⟩ => by
    cases r <;> exact ⟨⟨a.owned, a.src, a.foreign⟩, b, ⟨c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩⟩) _ (hm { h with untrack := true } ⟨hi.owned, hi.src, hi.foreign⟩)

theorem src_copy (hE : EnvSrc C.E) (md : Mode) (v : XJ P) : Ev SrcAt (copyOf C md v) := by
  have hs : Ev SrcAt (snapshotCall C [] v) := by
    refine SrcAt.bind (fun q h => ?_) (Prm.clone (prm_src hE) (fun hm h hi => Prg.All.bind (fun r hr => by cases r <;> exact hr) _ (hm h hi)) _ _ _ _)
    exact .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases md with
  | runes => exact hs
  | legacy => exact src_untrack hs

theorem own_untrack {α : Type} {m : M P α} (hm : Ev OwnAt m) : Ev OwnAt (untrack m) := fun h hi =>
  Prg.All.bind (Q := fun r : Res P α => OwnInv r.mem ∧ Born { h with untrack := true } r.mem ∧ SameRun { h with untrack := true } r.mem) (fun r ⟨a, b, c⟩ => by
    cases r <;> exact ⟨⟨a.owned, a.ver, a.own⟩, b, ⟨c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩⟩) _ (hm { h with untrack := true } ⟨hi.owned, hi.ver, hi.own⟩)

theorem own_copy (hE : EnvOwn C.E) (md : Mode) (v : XJ P) : Ev OwnAt (copyOf C md v) := by
  have hs : Ev OwnAt (snapshotCall C [] v) := by
    refine OwnAt.bind (fun q h => ?_) (Prm.clone (prm_own hE) (fun hm h hi => Prg.All.bind (fun r hr => by cases r <;> exact hr) _ (hm h hi)) _ _ _ _)
    exact .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases md with
  | runes => exact hs
  | legacy => exact own_untrack hs

/-- **The evaluation of one argument and the copy of its value, within the run of the effect** `s`, `s'`, whose operations are `B`. -/
def Within (C : Ctx P) (md : Mode) (eq : Nat → SV P → SV P → Bool) (s s' : Cf P) (B : Acts P) (a : Arg P) (v w : XJ P) : Prop :=
  ∃ s1 s2 s3 B1 B2, Run eq a.read s1 v B1 s2 ∧ Run eq (copyOf C md v) s2 w B2 s3 ∧ Entered s.h s1.h ∧ Entered s.h s2.h ∧ Stays s3.h s'.h ∧
    (∀ x ∈ Prg.Act.tracked B1, x ∈ Prg.Act.tracked B) ∧ ∀ x ∈ Prg.Act.tracked B2, x ∈ Prg.Act.tracked B

theorem logged_within {eq : Nat → SV P → SV P → Bool} {s0 : Cf P} {s s' : Cf P} {as : List (Arg P)} {l : List (XJ P × XJ P)} {B : Acts P} (h : Logged C md eq s as l B s') (hf : Follows C as) (e : Entered s0.h s.h) :
    Stays s.h s'.h ∧ ∀ (j : Nat) a v w, as[j]? = some a → l[j]? = some (v, w) → Within C md eq s0 s' B a v w := by
  induction h with
  | nil => exact ⟨.refl _, fun j a v w h => by simp at h⟩
  | @cons s s1 s2 s' a as v w l B1 B2 B3 r1 r2 _ ih =>
    have e1 := e.step (hf.src a (.head _)) (hf.argOwn a (.head _)) (hf.stays a (.head _)) r1
    have e2 := e1.step (src_copy hf.keeps.src md v) (own_copy hf.own md v) (stays_copy hf.keeps.stays md v) r2
    obtain ⟨h1, h2⟩ := ih ⟨hf.keeps, hf.own, fun b hb => hf.src b (.tail _ hb), fun b hb => hf.argOwn b (.tail _ hb), fun b hb => hf.stays b (.tail _ hb)⟩ e2
    have k1 : Stays s.h s1.h := by
      have := Prg.All.exec eq s.σ _ (hf.stays a (.head _) s.h); unfold Run at r1; rw [r1] at this; exact this
    have k2 : Stays s1.h s2.h := by
      have := Prg.All.exec eq s1.σ _ (stays_copy hf.keeps.stays md v s1.h); unfold Run at r2; rw [r2] at this; exact this
    refine ⟨(k1.trans k2).trans h1, fun j a' v' w' ha hl => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at ha hl
      obtain ⟨rfl, rfl⟩ := hl
      subst ha
      exact ⟨s, s1, s2, B1, B2, r1, r2, e, e1, h1, fun x hx => by rw [tracked_append]; exact List.mem_append_left _ hx, fun x hx => by
        rw [tracked_append, tracked_append]; exact List.mem_append_right _ (List.mem_append_left _ hx)⟩
    | succ j =>
      obtain ⟨t1, t2, t3, D1, D2, q1, q2, q3, q4, q5, q6, q7⟩ := h2 j a' v' w' (by simpa using ha) (by simpa using hl)
      have up : ∀ x, x ∈ Prg.Act.tracked B3 → x ∈ Prg.Act.tracked (B1 ++ (B2 ++ B3)) := fun x hx => by
        rw [tracked_append, tracked_append]; exact List.mem_append_right _ (List.mem_append_right _ hx)
      exact ⟨t1, t2, t3, D1, D2, q1, q2, q3, q4, q5, fun x hx => up x (q6 x hx), fun x hx => up x (q7 x hx)⟩

/-- **The last run of the effect of the debug tag number `i`**: it started with the memory `h0` and the values `σ0`, evaluated the arguments to `l`, and performed the operations
  `B` on signals, and its record has the signals that it read with a Get (sec-commitdependencies). The proxies and signals of its memory `h1` are still there. -/
structure Last (C : Ctx P) (md : Mode) (s : S P) (i : Nat) (t : Tag P) (h0 : H P) (σ0 : Nat → SV P) (l : List (XJ P × XJ P)) (B : Acts P) (h1 : H P) : Prop where
  tag : s.tags[i]? = some t
  live : t.live = true
  fresh : t.rcd.stale = false
  deps : t.rcd.deps = Prg.Act.tracked B
  run : ∃ σ1, Logged C md (eqOf C.E.O md) ⟨startRun .effect h0, σ0⟩ t.args l B ⟨h1, σ1⟩
  kept : Kept h1 s.h

/-- The memory outside a run: the sources and the [[Version]] of the state proxies exist, and no later run created one. -/
structure SrcsOk (h : H P) : Prop where
  srcs : ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc
  vers : ∀ i r, prxAt h i = some r → r.version < h.nsrc
  born : ∀ i r, prxAt h i = some r → r.born ≤ h.run

theorem Entered.start {h : H P} (hs : SrcsOk h) : Entered (startRun .effect h) (startRun .effect h) :=
  .refl (InRun.start hs.srcs .effect) ⟨fun _ h => absurd h List.not_mem_nil, hs.vers, fun _ => ⟨Nat.succ_ne_zero _, fun i r hr => ⟨fun h => absurd h List.not_mem_nil, fun h =>
    absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le (hs.born i r hr)))⟩⟩⟩

theorem goes_own {eq : Nat → SV P → SV P → Bool} (hE : EnvOwn C.E) {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : OwnInv s.h → OwnInv s'.h ∧ s'.h.run = s.h.run ∧ s'.h.rx = s.h.rx := by
  refine goes_rel (R := fun h h' => OwnInv h → OwnInv h' ∧ h'.run = h.run ∧ h'.rx = h.rx) (fun _ h => ⟨h, rfl, rfl⟩) (fun a b c h1 h2 h => ?_) (prm_own hE) (fun hm h hi => ?_) (fun h p σ hp hi => ?_) g
  · obtain ⟨a1, a2, a3⟩ := h1 h
    obtain ⟨b1, b2, b3⟩ := h2 a1
    exact ⟨b1, b2.trans a2, b3.trans a3⟩
  · exact Prg.All.bind (fun r hr => by cases r <;> exact hr) _ (hm h hi)
  · obtain ⟨h1, _, h3⟩ := Prg.All.exec eq σ p (hp hi)
    exact ⟨h1, h3.run, h3.rx⟩

/-- **The snapshot of a state proxy of a plain object reads its set of keys with a Get** of [[Version]], also when a read of the snapshot created the proxy (`Pkg04State11.keys_tracked` is about a proxy that
  existed when the snapshot started). -/
theorem version_tracked {eq : Nat → SV P → SV P → Bool} {warn : Bool} {v w : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P} (hK : Keeps C.E) (hO : EnvOwn C.E) (T : Taken C eq warn v s w A s' W c)
    (hi : InRun s.h) (ho : OwnInv s.h) {x : XJ P} {i : Nat} (hx : proxyOf C.E x = some i) (hbase : C.K.base x = .prx i) {rc : PR P} (hr : prxAt W.s1.h i = some rc) (hb : rc.born ≠ s.h.run) {ks : List PKey}
    (hd : Rd C eq W x (vKeys C.E x) ks) : rc.version ∈ Prg.Act.tracked A := by
  obtain ⟨s2, A0, B, A1, s3, g0, hrun, g1, hA, s0, B0, B1, g2, g3, hc⟩ := hd
  have hreal : real C s2.h x = true := (getProto_kept (goes_kind hK.kind g3) (cls_real hc (by cases x <;> first | rfl | cases hbase))).2.2
  obtain ⟨r0, hr0⟩ : ∃ r0, prxAt s2.h i = some r0 := by
    unfold real at hreal; rw [hbase] at hreal
    cases hp : prxAt s2.h i with
    | none => simp only [hp] at hreal; cases hreal
    | some r0 => exact ⟨r0, rfl⟩
  have g2' : Goes C eq s2 (B ++ A1) W.s1 := .step (.keys x) hrun g1
  obtain ⟨r1, e1, e2, e3⟩ := (goes_kind hK.kind g2').prx i r0 hr0
  rw [hr] at e1; cases e1
  rw [T.s0] at g0
  obtain ⟨_, _, _, k4, _⟩ := goes_src hK.src g0 hi.srcs
  obtain ⟨o1, o2, o3⟩ := goes_own hO g0 ho
  obtain ⟨r3, b1, b2, _⟩ := (goes_stays hK.stays g2').prx i r0 hr0
  rw [hr] at b1; cases b1
  have hov : r0.version ∉ s2.h.owned := fun h => hb (by rw [e3, ← o2]; exact (o1.own (by rw [o3]; exact hi.rx)).2 i r0 hr0 |>.1 h)
  obtain ⟨tk, B1, s4, B2, r1, _, rfl⟩ := (show Run eq (M.bind (vOwnKeys C.E x) (vKeys.go C.E x)) s2 ks B s3 from hrun).bind
  have h3 : rc.version ∈ Prg.Act.tracked B1 := by
    unfold Run at r1
    rw [Pkg04State08.vOwnKeys_eq hx] at r1
    unfold pownKeys at r1
    simp only [hr0, M.bind_eq, M.bind, M.getS, k4.trans hi.untrack, hov, Bool.false_eq_true, or_self, ite_false, Prg.bind, Prg.exec] at r1
    have := congrArg (fun q => q.2.1) r1
    simp only at this
    rw [← this, b2]
    simp [Prg.Act.tracked]
  rw [← T.acts, hA]
  exact tracked_mid (by rw [tracked_append]; exact List.mem_append_left _ h3)

section last
variable {s : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P}

/-- **The debug tag depends on the signal of each argument** (req debug.rerun, req debug.legacy-rerun): the read of a state variable, a derived or a prop is tracked, in legacy mode too:
  only the reads of the copy are untracked there. -/
theorem var_dep (L : Last C md s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) {a : Arg P} (ha : a ∈ t.args) {x : Nat} (hx : a.read = getVar x) (hlt : x < h0.nsrc) : x ∈ t.rcd.deps := by
  obtain ⟨σ1, r⟩ := L.run
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hl : j < l.length := by rw [r.length]; exact hj
  obtain ⟨_, h⟩ := logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)
  obtain ⟨s1, s2, s3, B1, B2, q1, _, e, _, _, q2, _⟩ := h j _ _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hl)
  rw [L.deps]
  refine q2 x ?_
  have ho : x ∉ s1.h.owned := fun h => (e.owned x h).elim (fun h => by cases h) (fun h => Nat.not_lt.2 h hlt)
  rw [hx] at q1
  obtain ⟨_, A1, _, A2, r1, _, rfl⟩ := Run.bind (m := M.getS x) q1
  unfold Run M.getS at r1
  simp only [e.inrun.untrack, ho, Bool.false_eq_true, or_self, ite_false, Prg.exec, Prod.mk.injEq] at r1
  rw [tracked_append, ← r1.2.1]
  exact List.mem_append_left _ (.head _)

/-- **In runes mode the debug tag depends on every property that it copied from a state proxy, at any depth** (req debug.rerun). The argument number `j` had the value `v`. Of the
  snapshot `W` of `v`: `x` is a state proxy that it met (`Under`: `v` itself, or a value inside it), or a user Proxy over one, `y` is the copy of `x`, and `r` is the record of the
  proxy, which existed before the run (`hb`). For a plain object and for an array, the source `n` of each property `k` that the copy has is in [[Deps]]; for an array also that of `length`, and for a plain object also its [[Version]], which stands for its set of keys. Such a
  property that has no source is an accessor, not writable or inherited (`Sourced`), and changes otherwise than through the proxy or by its getter. -/
theorem deep_dep (L : Last C .runes s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) {j : Nat} {v w : XJ P} (hj : l[j]? = some (v, w)) :
    ∃ W c s2 s3 B2, Taken C (eqOf C.E.O .runes) C.E.dev v s2 w B2 s3 W c ∧ Kept h0 W.s1.h ∧ Kept W.s1.h s.h ∧ ∀ {x y : XJ P} {i' : Nat} {r : PR P}, proxyOf C.E x = some i' → C.K.base x = .prx i' →
      prxAt W.s1.h i' = some r → r.born ≠ h0.run + 1 → Under C (eqOf C.E.O .runes) W v x → Cp C (eqOf C.E.O .runes) W x y →
        (Is C (eqOf C.E.O .runes) W x .plain → ∃ p ps, y = .ho p ∧ s3.h.objs[p]? = some (.ord false ps 0) ∧ r.version ∈ t.rcd.deps ∧
          ∀ k ∈ ps.map (·.1), (∃ n ∈ t.rcd.deps, srcOf r.sources k = some n) ∨ During C (eqOf C.E.O .runes) W (fun h => ∃ r0, prxAt h i' = some r0 ∧ r0.target = r.target ∧ ¬ Sourced C.E h r0 k)) ∧
        (Is C (eqOf C.E.O .runes) W x .array → ∃ p ps len, y = .ho p ∧ s3.h.objs[p]? = some (.ord true ps len) ∧
          ∀ k, k = PKey.length ∨ k ∈ ps.map (·.1) → (∃ n ∈ t.rcd.deps, srcOf r.sources k = some n) ∨ During C (eqOf C.E.O .runes) W (fun h => ∃ r0, prxAt h i' = some r0 ∧ r0.target = r.target ∧ ¬ Sourced C.E h r0 k)) := by
  obtain ⟨σ1, r⟩ := L.run
  have hlt : j < t.args.length := by rw [← r.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, h⟩ := logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)
  obtain ⟨s1, s2, s3, B1, B2, _, q1, _, e, q3, _, q2⟩ := h j _ _ _ (List.getElem?_eq_getElem hlt) hj
  have q1 : Run (eqOf C.E.O .runes) (snapshotCall C [] v) s2 w B2 s3 := q1
  obtain ⟨W, c, T⟩ := snapshot_taken C _ (show Run (eqOf C.E.O .runes) (snapshot C C.E.dev v) s2 w B2 s3 by simpa [snapshotCall] using q1)
  have k1 : Stays s2.h W.s1.h := by have := goes_stays hf.keeps.stays T.goes; exact this
  have k2 : Kept W.s1.h s3.h := by rw [T.mem]; exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩
  have k0 : Kept h0 s2.h := by have := Kept.of e.stays; exact ⟨this.nsrc, this.inits, this.prx⟩
  refine ⟨W, c, s2, s3, B2, T, k0.trans (.of k1), (k2.trans (.of q3)).trans L.kept, fun {x y i' rc} hx hbase hr hb hu hcp => ?_⟩
  have hb' : rc.born ≠ s2.h.run := by rw [e.run]; exact hb
  obtain ⟨g1, g2⟩ := copied_tracked hf.keeps T e.inrun hx hbase hr hb' hcp
  have go : ∀ k, Tracked C (eqOf C.E.O .runes) W B2 i' rc k → (∃ n ∈ t.rcd.deps, srcOf rc.sources k = some n) ∨ During C (eqOf C.E.O .runes) W (fun h => ∃ r0, prxAt h i' = some r0 ∧ r0.target = rc.target ∧ ¬ Sourced C.E h r0 k) :=
    fun k h => h.imp (fun ⟨n, a, b⟩ => ⟨n, by rw [L.deps]; exact q2 n b, a⟩) id
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, ps, a, b, d⟩ := g1 h
    obtain ⟨_, _, ks, _, _, f, _⟩ := plain_copied hf.keeps.kind T h hcp
    exact ⟨p, ps, a, b, by rw [L.deps]; exact q2 _ (version_tracked hf.keeps hf.own T e.inrun e.own hx hbase hr hb' f), fun k hk => go k (d k hk)⟩
  · obtain ⟨p, ps, len, a, b, d, f⟩ := g2 h
    exact ⟨p, ps, len, a, b, fun k hk => go k (hk.elim (fun h => h ▸ d) (f k))⟩

/-- **A debug tag does not depend on state that is not an argument**: a state variable or a derived `y` that is no source of a proxy (`Off`), that no argument reads, that no function of
  the program that the copies call reads, and that no `SvelteDate` has. -/
theorem other_dep (L : Last C md s i t h0 σ0 l B h1) {y : Nat} (hE : AvoidEnv C.E y) (hS : ∀ a n, C.S.slot a = .sdate n → n ≠ y) (ha : ∀ a ∈ t.args, Ev (AvoidAt y) a.read) (ho : Off y h0) :
    y ∉ t.rcd.deps := by
  obtain ⟨σ1, r⟩ := L.run
  have key : ∀ {s s' : Cf P} {as : List (Arg P)} {l : List (XJ P × XJ P)} {B : Acts P}, Logged C md (eqOf C.E.O md) s as l B s' → (∀ a ∈ as, Ev (AvoidAt y) a.read) → Off y s.h → y ∉ Prg.Act.tracked B := by
    intro s s' as l B h
    induction h with
    | nil => intro _ _ h; cases h
    | @cons s s1 s2 s' a as v w l B1 B2 B3 r1 r2 _ ih =>
      intro ha ho
      have st : ∀ {m : M P (XJ P)} {s s1 : Cf P} {v : XJ P} {B : Acts P}, Ev (AvoidAt y) m → Run (eqOf C.E.O md) m s v B s1 → Off y s.h → y ∉ Prg.Act.tracked B ∧ Off y s1.h := fun {m s s1 v B} hm r ho => by
        obtain ⟨a, b⟩ := hm s.h ho
        have c := NoGet.tracked (eqOf C.E.O md) _ s.σ a
        have d := Prg.All.exec (eqOf C.E.O md) s.σ _ b
        unfold Run at r
        rw [r] at c d
        exact ⟨c, d.1⟩
      obtain ⟨a1, a2⟩ := st (ha a (.head _)) r1 ho
      obtain ⟨b1, b2⟩ := st (avoid_copy hE hS md v) r2 a2
      have c1 := ih (fun b hb => ha b (.tail _ hb)) b2
      rw [tracked_append, tracked_append]
      simp only [List.mem_append, not_or]
      exact ⟨a1, b1, c1⟩
  rw [L.deps]
  exact key r ha (ho.same rfl rfl)

/-- **The same for state that is in a state proxy, at any depth**: `y` is the source of a property, a [[Version]] or a state variable that is out of reach of the arguments. `N` is a set of values
  that has the values of the arguments (`ha`; `near_var` for a state variable) and that is closed under what a snapshot can read (`Zone`, `Inv`: the targets and the current values of its state proxies, the properties
  of its objects, the items of its Maps and Sets, what its getters return), and `y` belongs to none of its state proxies. -/
theorem far_dep (L : Last C md s i t h0 σ0 l B h1) {N : XJ P → Prop} {V : Nat → Prop} {y : Nat} (Z : Zone C N V h0.prx.length σ0 y) (I : Inv C N V h0.prx.length σ0 y h0)
    (ha : ∀ a ∈ t.args, NearAt C N V h0.prx.length σ0 y (fun _ r => N r) a.read) : y ∉ t.rcd.deps := by
  obtain ⟨σ1, r⟩ := L.run
  have key : ∀ {s s' : Cf P} {as : List (Arg P)} {l : List (XJ P × XJ P)} {B : Acts P}, Logged C md (eqOf C.E.O md) s as l B s' → (∀ a ∈ as, NearAt C N V h0.prx.length σ0 y (fun _ r => N r) a.read) →
      s.σ = σ0 → Inv C N V h0.prx.length σ0 y s.h → y ∉ Prg.Act.tracked B := by
    intro s s' as l B h
    induction h with
    | nil => intro _ _ _ h; cases h
    | @cons s s1 s2 s' a as v w l B1 B2 B3 r1 r2 _ ih =>
      intro ha hσ I
      have st : ∀ {m : M P (XJ P)} {Q : XJ P → Prop} {s s1 : Cf P} {v : XJ P} {B : Acts P}, NearAt C N V h0.prx.length σ0 y (fun _ => Q) m → Run (eqOf C.E.O md) m s v B s1 → s.σ = σ0 → Inv C N V h0.prx.length σ0 y s.h →
          y ∉ Prg.Act.tracked B ∧ s1.σ = σ0 ∧ Inv C N V h0.prx.length σ0 y s1.h ∧ Q v := fun {m Q s s1 v B} hm r hσ I => by
        have h := Walk.exec (eqOf C.E.O md) _ (hm s.h I)
        unfold Run at r
        rw [hσ] at r
        rw [r] at h
        exact ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨a1, a2, a3, a4⟩ := st (Q := N) (ha a (.head _)) r1 hσ I
      obtain ⟨b1, b2, b3, _⟩ := st (Q := fun _ => True) (near_copy Z md a4) r2 a2 a3
      have c1 := ih (fun b hb => ha b (.tail _ hb)) b2 b3
      rw [tracked_append, tracked_append]
      simp only [List.mem_append, not_or]
      exact ⟨a1, b1, c1⟩
  rw [L.deps]
  exact key r ha rfl (I.congr rfl rfl rfl rfl)
end last

end SvelteReactivity.Pkg10TemplateTags14
