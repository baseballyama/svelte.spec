/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the microtask queue of a flush and the events that change
  no manager (sec-flush, sec-transition-deferred).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Trans

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The invariant does not depend on the scheduled intros and the queue in the state. -/
theorem Inv.cast {C : Ctx F} {S S' : St F} {E : List Nat} {K : List Task} {P : List Nat} {X Y : Option Nat}
    (I : Inv C S E K P X Y) (h1 : S'.u = S.u) (h2 : S'.ds = S.ds) (h3 : S'.loc = S.loc) (h4 : S'.inserted = S.inserted)
    (h5 : S'.hist = S.hist) (h6 : S'.confs = S.confs) (h7 : S'.objs = S.objs) : Inv C S' E K P X Y := by
  obtain ⟨u, ds, loc, ins, hist, effs, tasks, confs, objs⟩ := S
  obtain ⟨u', ds', loc', ins', hist', effs', tasks', confs', objs'⟩ := S'
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  exact ⟨I.valid, I.env, I.src, I.dinv, I.dasg, I.loc, I.cfg, I.nconfs, I.confs, I.objs, I.reqs, I.runs, I.defs, I.info,
    I.prog, I.rr, I.nothrow, I.doc, I.effs, I.live, I.tasks, I.tnd⟩

/-- The events that say what the flush does with content. -/
def Silent : Ev → Prop
  | .flushStart | .flushEnd | .pause _ _ | .resume _ _ | .drain => True
  | _ => False

/-- An event that changes no manager, variable or configuration. -/
theorem Inv.silent {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {P P' : List Nat} (I : Inv C S E K P none none)
    (hR : Ready S.hist) {e : Ev} (he : Silent e) (hok : Ok C S.hist e) (hs : e = .flushStart → E = [] ∧ K = [])
    (hP : ∀ m ∈ P, m ∈ P') (hpa : ∀ es ms, e = .pause es ms → ∀ m ∈ ms, m ∈ P') :
    Inv C { S with hist := e :: S.hist } E K P' none none ∧ Ready (e :: S.hist) := by
  have hseg : e ≠ .flushStart → seg (e :: S.hist) = e :: seg S.hist := by
    intro h; cases e <;> first | rfl | exact absurd rfl h
  have hmem : ∀ {e'}, ¬ Silent e' → (e' ∈ e :: S.hist ↔ e' ∈ S.hist) := by
    intro e' h
    constructor
    · intro h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact absurd he h
      · exact h'
    · exact List.mem_cons_of_mem _
  have e1 : ∀ v, valOf (e :: S.hist) v = valOf S.hist v := by intro v; cases e <;> first | rfl | exact he.elim
  have e2 : ∀ m, cfgOf (e :: S.hist) m = cfgOf S.hist m := by intro v; cases e <;> first | rfl | exact he.elim
  have e3 : ncalls (e :: S.hist) = ncalls S.hist := by cases e <;> first | rfl | exact he.elim
  have e4 : ∀ m, lastRun (e :: S.hist) m = lastRun S.hist m := by intro v; cases e <;> first | rfl | exact he.elim
  have e5 : ∀ r, ndef (e :: S.hist) r = ndef S.hist r := by intro v; cases e <;> first | rfl | exact he.elim
  have e6 : ∀ iid d, lastLoc C (e :: S.hist) iid d = lastLoc C S.hist iid d := by intro v w; cases e <;> first | rfl | exact he.elim
  refine ⟨?_, fun _ => by cases e <;> first | trivial | exact he.elim⟩
  constructor
  · exact ⟨hok, hR _, I.valid⟩
  · intro v; rw [e1]; exact I.env v
  · intro v; rw [e1]; exact I.src v
  · exact I.dinv
  · exact I.dasg
  · intro iid d; rw [e6]; exact I.loc iid d
  · intro m y hy; rw [e2]; exact I.cfg m y hy
  · rw [e3]; exact I.nconfs
  · intro m c h; exact I.confs m c ((hmem id).mp h)
  · intro m c id' h; exact I.objs m c id' ((hmem id).mp h)
  · intro m el d i h; exact I.reqs m el d i ((hmem id).mp h)
  · intro r m i cid h; exact I.runs r m i cid ((hmem id).mp h)
  · intro r i c h; exact I.defs r i c ((hmem id).mp h)
  · intro r x hx
    obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
    refine ⟨m, cid, y, h1, List.mem_cons_of_mem _ h2, h3, h4, h5, fun h => ?_⟩
    have := h6 h
    unfold Res at this ⊢; rw [e5]; exact this
  · intro r x m h1 h2 h3 h4 h5 h6; rw [e4]; exact I.prog r x m h1 h2 h3 h4 h5 h6
  · exact I.rr
  · exact I.nothrow.trans ⟨fun g m c h => g m c ((hmem id).mp h), fun g m c h => g m c (List.mem_cons_of_mem _ h)⟩
  · exact I.doc
  · intro m hm
    have hne : e ≠ .flushStart := fun h => by rw [(hs h).1] at hm; cases hm
    obtain ⟨y, hy, h1, h2, es, ms, h3, h4⟩ := I.effs m hm
    refine ⟨y, hy, h1, fun ho r => by rw [e4]; exact h2 ho r, es, ms, h3, ?_⟩
    rw [hseg hne]; exact h4.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · intro hf
    by_cases hne : e = .flushStart
    · subst hne; exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · obtain ⟨l1, l2⟩ := I.live hf
      show (∀ es ms, .insert es ms ∈ seg (e :: S.hist) → _) ∧ (∀ es ms, .pause es ms ∈ seg (e :: S.hist) → _)
      rw [hseg hne]
      refine ⟨fun es ms h m hm => ?_, fun es ms h m hm => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · rw [← h] at he; exact he.elim
        · rcases l1 es ms h m hm with h | ⟨el, d, h⟩
          · exact .inl h
          · exact .inr ⟨el, d, List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp h with h | h
        · exact .inl (hpa es ms h.symm m hm)
        · rcases l2 es ms h m hm with h | ⟨el, d, h⟩
          · exact .inl (hP m h)
          · exact .inr ⟨el, d, List.mem_cons_of_mem _ h⟩
  · intro t ht
    have hne : e ≠ .flushStart := fun h => by rw [(hs h).2] at ht; cases ht
    obtain ⟨x, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t ht
    exact ⟨x, m, cid, h1, h2, by rw [hseg hne]; exact List.mem_cons_of_mem _ h3, h4, by rw [e5]; exact h5⟩
  · exact I.tnd

/-! ## Runs in a history -/

theorem Valid.run_unique {C : Ctx F} {h : List Ev} (hv : Valid C h) {r m m' c c' : Nat} {i i' : Bool}
    (h1 : .run r m i c ∈ h) (h2 : .run r m' i' c' ∈ h) : m = m' ∧ i = i' ∧ c = c' := by
  induction h with
  | nil => cases h1
  | cons e h ih =>
    have hok := hv.1
    rcases List.mem_cons.mp h1 with g1 | g1 <;> rcases List.mem_cons.mp h2 with g2 | g2
    · rw [← g1] at g2; cases g2; exact ⟨rfl, rfl, rfl⟩
    · rw [← g1] at hok; exact absurd (hok.2.1 _ _ _ _ g2) (Nat.lt_irrefl _)
    · rw [← g2] at hok; exact absurd (hok.2.1 _ _ _ _ g1) (Nat.lt_irrefl _)
    · exact ih hv.2.2 g1 g2

theorem Valid.call_request {C : Ctx F} {h : List Ev} (hv : Valid C h) {m : Nat} {c : Call} (h1 : .call m c ∈ h) :
    ∃ h1 h2 el d i, h = h1 ++ .call m c :: .request m el d i :: h2 := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h1
  obtain ⟨el, d, i, h', e, _⟩ := hv.split.1
  exact ⟨p, h', el, d, i, by rw [e]⟩

theorem Valid.run_call {C : Ctx F} {h : List Ev} (hv : Valid C h) {r m cid : Nat} {i : Bool}
    (h1 : .run r m i cid ∈ h) : ∃ c, .call m c ∈ h ∧ c.cid = cid ∧ c.ret ≠ .throws := by
  induction h with
  | nil => cases h1
  | cons e h ih =>
    rcases List.mem_cons.mp h1 with h1 | h1
    · subst h1
      obtain ⟨c, a, b, d⟩ := cfgOf_call hv.1.1
      exact ⟨c, List.mem_cons_of_mem _ a, b, d⟩
    · obtain ⟨c, a, b, d⟩ := ih hv.2.2 h1
      exact ⟨c, List.mem_cons_of_mem _ a, b, d⟩

/-! ## Draining the queue -/

/-- A step of the queue: it only calls deferred configurations and moves runs. -/
structure Lq (S S' : St F) : Prop where
  same : Same S S'
  failed : S'.u.failed = S.u.failed
  info : S'.u.info = S.u.info
  tree : S'.u.tree = S.u.tree
  effs : S'.effs = S.effs
  tasks : S'.tasks = S.tasks
  hist : ∃ p, S'.hist = p ++ S.hist ∧ ∀ e ∈ p, (∃ m r, e = .introEnd m r) ∨ ∃ r i c, e = .deferred r i c

theorem Lq.refl (S : St F) : Lq S S := ⟨.refl S, rfl, rfl, rfl, rfl, rfl, [], rfl, by simp⟩
theorem Lq.trans {S1 S2 S3 : St F} (h1 : Lq S1 S2) (h2 : Lq S2 S3) : Lq S1 S3 := by
  obtain ⟨p1, e1, q1⟩ := h1.hist
  obtain ⟨p2, e2, q2⟩ := h2.hist
  refine ⟨h1.same.trans h2.same, h2.failed.trans h1.failed, h2.info.trans h1.info, h2.tree.trans h1.tree,
    h2.effs.trans h1.effs, h2.tasks.trans h1.tasks, p2 ++ p1, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact q2 e h
  · exact q1 e h
theorem Qt.lq {S S' : St F} (h : Qt S S') : Lq S S' := by
  obtain ⟨p, e, q⟩ := h.hist
  exact ⟨h.same, h.failed, h.info, h.tree, h.effs, h.tasks, p, e, fun e he => .inl (q e he)⟩
theorem Lq.fr {S S' : St F} (h : Lq S S') (M D : Nat → Prop) : Fr S S' M D := by
  obtain ⟨p, e, q⟩ := h.hist
  refine .of h.same h.info (by rw [h.failed]; exact id) h.effs e (fun hm => ?_) (fun _ m _ hn => ?_)
  · rcases q _ hm with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e
  · unfold NI
    rw [e, lastRun_append (fun r i c hm => by rcases q _ hm with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)]; exact hn

/-- The call of the deferred configuration of a run (sec-runtransition step 2.b). -/
theorem Inv.task {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {t : Task} (I : Inv C S E (t :: K) [] none none)
    (hR : Ready S.hist) (hD : Drn S.hist) {x : URun F} (hx : S.u.runs[t.r]? = some x) :
    Inv C (S.ev (.deferred t.r x.intro (if x.intro then t.cIn else t.cOut))) E K [] none (some t.r) := by
  obtain ⟨z, m, cid, e1, e2, e3, e4, e5⟩ := I.tasks t (List.mem_cons_self ..)
  rw [hx] at e1; cases e1
  have hnd := List.nodup_cons.mp (show (t.r :: K.map (·.r)).Nodup from I.tnd)
  have hKr : ∀ t' ∈ K, t'.r ≠ t.r := fun t' ht' e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem ht')
  have hm : ∀ {e' : Ev}, (∀ r i c, e' ≠ .deferred r i c) →
      e' ∈ (S.ev (.deferred t.r x.intro (if x.intro then t.cIn else t.cOut))).hist → e' ∈ S.hist := by
    intro e' h h'
    rcases List.mem_cons.mp h' with h' | h'
    · exact absurd h' (h _ _ _)
    · exact h'
  have hn : ∀ r, r ≠ t.r → ndef (S.ev (.deferred t.r x.intro (if x.intro then t.cIn else t.cOut))).hist r = ndef S.hist r :=
    fun r h => ite_eq_right (Ne.symm h)
  obtain ⟨c, c1, c2, c3⟩ := I.valid.run_call (seg_sub e3)
  have hc := I.confs m c c1
  rw [c2, e4] at hc
  constructor
  · exact ⟨⟨hD.1, hD.2, e5, m, cid, t.cIn, t.cOut, e3, ⟨m, c, c1, c2, (Option.some.inj hc).symm⟩, rfl⟩, hR _, I.valid⟩
  · exact I.env
  · exact I.src
  · exact I.dinv
  · exact I.dasg
  · exact I.loc
  · exact I.cfg
  · exact I.nconfs
  · intro m c h; exact I.confs m c (hm (fun _ _ _ h => by cases h) h)
  · intro m c id' h; exact I.objs m c id' (hm (fun _ _ _ h => by cases h) h)
  · intro m el d i h; exact I.reqs m el d i (hm (fun _ _ _ h => by cases h) h)
  · intro r m i cid h; exact I.runs r m i cid (hm (fun _ _ _ h => by cases h) h)
  · intro r i c h
    rcases List.mem_cons.mp h with h | h
    · cases h; exact (List.getElem?_eq_some_iff.mp hx).1
    · exact I.defs r i c h
  · intro r x' hx'
    obtain ⟨m', cid', y, h1, h2, h3, h4, h5, h6⟩ := I.info r x' hx'
    refine ⟨m', cid', y, h1, List.mem_cons_of_mem _ h2, h3, h4, h5, fun h => ?_⟩
    have hr : r ≠ t.r := fun e => h (by rw [e])
    have := h6 (fun h => nomatch h)
    unfold Res at this ⊢
    rw [hn r hr]
    rcases this with h | ⟨a', b', g1, ⟨g2, g3⟩ | g2 | g2⟩
    · exact .inl h
    · rcases List.mem_cons.mp g2 with g2 | g2
      · exact absurd (by rw [← g2]) hr
      · exact .inr ⟨a', b', g1, .inl ⟨g2, g3⟩⟩
    · exact .inr ⟨a', b', g1, .inr (.inl g2)⟩
    · exact .inr ⟨a', b', g1, .inr (.inr g2)⟩
  · exact I.prog
  · exact I.rr
  · exact I.nothrow.trans ⟨fun g m c h => g m c (hm (fun _ _ _ h => by cases h) h), fun g m c h => g m c (List.mem_cons_of_mem _ h)⟩
  · exact I.doc
  · intro m hm
    obtain ⟨y, hy, h1, h2, es, ms, h3, h4⟩ := I.effs m hm
    exact ⟨y, hy, h1, h2, es, ms, h3, h4.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
  · intro hf; have := I.live hf; simpa [St.ev, seg] using this
  · intro t' ht'
    obtain ⟨x', m', cid', h1, h2, h3, h4, h5⟩ := I.tasks t' (List.mem_cons_of_mem _ ht')
    exact ⟨x', m', cid', h1, h2, List.mem_cons_of_mem _ h3, h4, by rw [hn _ (hKr t' ht')]; exact h5⟩
  · exact hnd.2

theorem doTask_ok {C : Ctx F} {S : St F} {E : List Nat} {K : List Task} {t : Task} (I : Inv C S E (t :: K) [] none none)
    (hR : Ready S.hist) (hD : Drn S.hist) :
    Inv C (doTask C S t) E K [] none none ∧ Ready (doTask C S t).hist ∧ Drn (doTask C S t).hist ∧ Lq S (doTask C S t) := by
  obtain ⟨x, m, cid, e1, e2, e3, e4, e5⟩ := I.tasks t (List.mem_cons_self ..)
  unfold doTask
  simp only [UState.run?, e1]
  cases ha : x.aborted with
  | true =>
    simp only [↓reduceIte]
    exact ⟨I.skip e1 ha, hR, hD, .refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have I1 := I.task hR hD e1
    have hnd := List.nodup_cons.mp (show (t.r :: K.map (·.r)).Nodup from I.tnd)
    obtain ⟨I2, hR2, q⟩ := begin_ok (c := if x.intro then t.cIn else t.cOut) I1 e1 e2 ha (fun _ => trivial)
      (fun t' ht' e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem ht'))
      (fun m' cid' h x' h1 h2 => by
        obtain ⟨rfl, _, rfl⟩ := I1.valid.run_unique h (List.mem_cons_of_mem _ (seg_sub e3))
        refine .inr ⟨t.cIn, t.cOut, e4, .inr (.inl ⟨by rw [h1]; exact h2, ?_⟩)⟩
        show ndef (.deferred t.r _ _ :: S.hist) t.r = 1
        simp only [ndef, ↓reduceIte, e5])
    have q0 : Lq S (S.ev (.deferred t.r x.intro (if x.intro then t.cIn else t.cOut))) :=
      ⟨.refl S, rfl, rfl, rfl, rfl, rfl, [_], rfl, fun e he => .inr ⟨_, _, _, List.mem_singleton.mp he⟩⟩
    have q1 := q0.trans q.lq
    obtain ⟨p, hp, hp'⟩ := q1.hist
    exact ⟨I2, hR2, by rw [hp]; exact hD.append hp', q1⟩

/-- Draining the microtask queue of a flush (sec-flush, transition.fn.deferred). -/
theorem drain_ok {C : Ctx F} {S : St F} (I : Inv C S [] S.tasks [] none none) (hR : Ready S.hist) :
    let S' := drain C S
    Inv C S' [] [] [] none none ∧ Ready S'.hist ∧ Fr S S' (fun _ => False) (fun _ => False) ∧
      S'.u.tree = S.u.tree ∧ S'.effs = S.effs ∧ S'.tasks = [] ∧ Same S S' ∧ S'.u.info = S.u.info := by
  obtain ⟨I1, hR1⟩ := I.silent (P' := []) hR (e := .drain) trivial trivial (fun h => by cases h) (fun _ => id) (fun _ _ h => by cases h)
  have I2 : Inv C { S with tasks := [], hist := .drain :: S.hist } [] S.tasks [] none none := I1.cast rfl rfl rfl rfl rfl rfl rfl
  have hD : Drn (.drain :: S.hist) := ⟨List.mem_cons_self .., fun e h => by cases h⟩
  have key : ∀ (K : List Task) (S1 : St F), Inv C S1 [] K [] none none → Ready S1.hist → Drn S1.hist →
      Inv C (K.foldl (doTask C) S1) [] [] [] none none ∧ Ready (K.foldl (doTask C) S1).hist ∧ Lq S1 (K.foldl (doTask C) S1) := by
    intro K
    induction K with
    | nil => intro S1 I hR _; exact ⟨I, hR, .refl _⟩
    | cons t K ih =>
      intro S1 I hR hD
      obtain ⟨I', hR', hD', q⟩ := doTask_ok I hR hD
      obtain ⟨I'', hR'', q'⟩ := ih _ I' hR' hD'
      exact ⟨I'', hR'', q.trans q'⟩
  obtain ⟨I3, hR3, q⟩ := key _ _ I2 hR1 hD
  refine ⟨I3, hR3, Fr.trans ?_ (q.fr _ _), q.tree, q.effs, q.tasks, q.same, q.info⟩
  exact .of (.refl S) rfl id rfl (p := [.drain]) rfl (by simp) (fun _ _ _ h => h)

end SvelteRender.Pkg13Transitions03
