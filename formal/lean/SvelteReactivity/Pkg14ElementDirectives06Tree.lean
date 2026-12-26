/-
  Annex D.1, package 14-element-directives-06: the destruction, the runs and the visits of effect
  nodes: the effects that the code of an action, of `update` or of an attachment creates, and the
  user effect of an attachment.

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect,
  sec-runusereffects, sec-isdirty, reactivity.effect.teardown-on-destroy.
-/
import SvelteReactivity.Pkg14ElementDirectives06Exec

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### Events since a memory -/

/-- The events that `b` has after those of `a`. -/
def since (a b : Mem V X R) : List (Ev V X) := b.log.drop a.log.length

theorem since_eq {a b : Mem V X R} {t : List (Ev V X)} (hb : b.log = a.log ++ t) : since a b = t := by
  simp [since, hb]

theorem Step.since {E : Ev V X → Prop} {a b : Mem V X R} (hs : Step g E a b) :
    b.log = a.log ++ since a b ∧ ∀ e ∈ since a b, E e := by
  obtain ⟨t, ht, hE⟩ := hs.log
  rw [since_eq ht]; exact ⟨ht, hE⟩

theorem since_trans {E F : Ev V X → Prop} {a b c : Mem V X R} (h1 : Step g E a b) (h2 : Step g F b c) :
    since a c = since a b ++ since b c := by
  apply since_eq
  rw [h2.since.1, h1.since.1, List.append_assoc, since_eq h1.since.1, since_eq h2.since.1]

theorem since_same {a b : Mem V X R} (hl : b.log = a.log) : since a b = [] := since_eq (by simp [hl])

theorem since_push (a : Mem V X R) (e : Ev V X) : since a (a.push e) = [e] := since_eq rfl

/-- The events of effects of user code: what the code prints, and the runs, teardowns and
  destructions of the effects that it creates. -/
def Ev.isUser {V X : Type} : Ev V X → Prop
  | .print _ => True
  | .run .user _ => True
  | .td .user _ => True
  | .kill .user _ => True
  | _ => False

theorem print_user {V X : Type} (e : Ev V X) (he : e.isPrint) : e.isUser := by
  cases e <;> simp_all [Ev.isPrint, Ev.isUser]

/-- Effect `n` was destroyed in a list of events. -/
def Killed {V X : Type} (n : Nat) (t : List (Ev V X)) : Prop := ∃ w, Ev.kill w n ∈ t
/-- Effect `n` ran in a list of events. -/
def Ran {V X : Type} (n : Nat) (t : List (Ev V X)) : Prop := ∃ w, Ev.run w n ∈ t

theorem Killed.left {n : Nat} {a b : List (Ev V X)} (hk : Killed n a) : Killed n (a ++ b) :=
  hk.imp fun _ hw => List.mem_append_left _ hw
theorem Killed.right {n : Nat} {a b : List (Ev V X)} (hk : Killed n b) : Killed n (a ++ b) :=
  hk.imp fun _ hw => List.mem_append_right _ hw
theorem Ran.left {n : Nat} {a b : List (Ev V X)} (hk : Ran n a) : Ran n (a ++ b) :=
  hk.imp fun _ hw => List.mem_append_left _ hw
theorem Ran.right {n : Nat} {a b : List (Ev V X)} (hk : Ran n b) : Ran n (a ++ b) :=
  hk.imp fun _ hw => List.mem_append_right _ hw

/-! ### Predicates on trees of effects -/

mutual
/-- An effect of user code whose recorded dependencies are valid, with numbers below `n`, and the same
  for its children (sec-reactivity-effect-records). -/
def Eff.Good (d : DS V X R) (n : Nat) : Eff V X → Prop
  | .mk i w _ _ dps _ ks => w = .user ∧ i < n ∧ VR d dps ∧ GoodL d n ks
/-- The same for a list. -/
def GoodL (d : DS V X R) (n : Nat) : List (Eff V X) → Prop
  | [] => True
  | e :: es => e.Good d n ∧ GoodL d n es
end

mutual
/-- An effect that has run, whose dependencies are all up to date with the versions that its last run
  read, and the same for its children: a flush has nothing to do (sec-isdirty). -/
def Eff.Clean (d : DS V X R) : Eff V X → Prop
  | .mk _ _ _ r dps _ ks => r = true ∧ (∀ p ∈ dps, fresh d p.sig ∧ d.curVer p.sig = p.ver) ∧ CleanL d ks
/-- The same for a list. -/
def CleanL (d : DS V X R) : List (Eff V X) → Prop
  | [] => True
  | e :: es => e.Clean d ∧ CleanL d es
end

mutual
/-- The effects of a tree: the effect and those below it. -/
def Eff.nodes : Eff V X → List (Eff V X)
  | .mk i w b r dps td ks => .mk i w b r dps td ks :: nodesL ks
/-- The effects of a list of trees. -/
def nodesL : List (Eff V X) → List (Eff V X)
  | [] => []
  | e :: es => e.nodes ++ nodesL es
end

mutual
theorem Eff.Good.step {d d' : DS V X R} {n n' : Nat} (hv : VerStep d d') (hn : n ≤ n') :
    ∀ (e : Eff V X), e.Good d n → e.Good d' n'
  | .mk _ _ _ _ _ _ ks, he => by
    rw [Eff.Good] at he ⊢
    exact ⟨he.1, Nat.lt_of_lt_of_le he.2.1 hn, he.2.2.1.step hv, GoodL.step hv hn ks he.2.2.2⟩
theorem GoodL.step {d d' : DS V X R} {n n' : Nat} (hv : VerStep d d') (hn : n ≤ n') :
    ∀ (l : List (Eff V X)), GoodL d n l → GoodL d' n' l
  | [], _ => by rw [GoodL]; trivial
  | e :: es, he => by
    rw [GoodL] at he ⊢
    exact ⟨Eff.Good.step hv hn e he.1, GoodL.step hv hn es he.2⟩
end

mutual
theorem Eff.Clean.frame {d d' : DS V X R} (hf : Frame d d') : ∀ (e : Eff V X), e.Clean d → e.Clean d'
  | .mk _ _ _ _ _ _ ks, he => by
    rw [Eff.Clean] at he ⊢
    exact ⟨he.1, fun p hp => ⟨fresh_frame hf _ (he.2.1 p hp).1,
      by rw [(frame_cur hf (he.2.1 p hp).1).2]; exact (he.2.1 p hp).2⟩, CleanL.frame hf ks he.2.2⟩
theorem CleanL.frame {d d' : DS V X R} (hf : Frame d d') : ∀ (l : List (Eff V X)), CleanL d l → CleanL d' l
  | [], _ => by rw [CleanL]; trivial
  | e :: es, he => by
    rw [CleanL] at he ⊢
    exact ⟨Eff.Clean.frame hf e he.1, CleanL.frame hf es he.2⟩
end

theorem goodL_append {d : DS V X R} {n : Nat} : ∀ {a b : List (Eff V X)}, GoodL d n a → GoodL d n b → GoodL d n (a ++ b)
  | [], _, _, hb => hb
  | e :: es, b, ha, hb => by
    rw [GoodL] at ha
    rw [List.cons_append, GoodL]; exact ⟨ha.1, goodL_append ha.2 hb⟩

theorem goodL_new {d : DS V X R} {n : Nat} : ∀ {l : List (Eff V X)}, (∀ e ∈ l, e.New ∧ e.id < n) → GoodL d n l
  | [], _ => by rw [GoodL]; trivial
  | e :: es, hl => by
    rw [GoodL]
    refine ⟨?_, goodL_new (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨⟨i, b, he⟩, hi⟩ := hl e (List.mem_cons_self ..)
    subst he
    rw [Eff.Good]
    exact ⟨rfl, hi, fun _ hp => by simp at hp, by rw [GoodL]; trivial⟩

mutual
theorem Eff.Good.ids {d : DS V X R} {n : Nat} : ∀ (e : Eff V X), e.Good d n → ∀ i ∈ e.ids, i < n
  | .mk j _ _ _ _ _ ks, he, i, hi => by
    rw [Eff.Good] at he
    rw [Eff.ids] at hi
    rcases List.mem_cons.mp hi with hi | hi
    · subst hi; exact he.2.1
    · exact GoodL.ids ks he.2.2.2 i hi
theorem GoodL.ids {d : DS V X R} {n : Nat} : ∀ (l : List (Eff V X)), GoodL d n l → ∀ i ∈ idsL l, i < n
  | [], _, i, hi => by simp [idsL] at hi
  | e :: es, he, i, hi => by
    rw [GoodL] at he
    rw [idsL] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact Eff.Good.ids e he.1 i hi
    · exact GoodL.ids es he.2 i hi
end

/-- The effects that a run creates are good. -/
theorem ExecOK.good {tr : Bool} {acc : List (Dep (Except X V))} {ks : List (Eff V X)} {m : Mem V X R}
    {o : Out V X R} (ho : ExecOK (g := g) tr acc ks m o) (hk : GoodL m.ds m.next ks) : GoodL o.m.ds o.m.next o.kids := by
  obtain ⟨t, ht, hn⟩ := ho.kids
  rw [ht]
  exact goodL_append (GoodL.step ho.step.vs ho.step.next _ hk) (goodL_new (fun e he => ⟨(hn e he).1, (hn e he).2.2⟩))

/-! ### Destruction -/

theorem runTd_ok (hg : g.Acyclic) (w : Who V) (n : Nat) (td : Option (Code V X)) (m : Mem V X R) (hi : Inv g m.ds) :
    Step g (fun e => e.isPrint ∨ e = .td w n) m (runTd g h w n td m) ∧
    (runTd g h w n td m).runs = m.runs ∧ (runTd g h w n td m).exc = m.exc ∧
    since m (runTd g h w n td m) = (if td.isSome then [.td w n] else []) ++ (since m (runTd g h w n td m)).filter (fun e => match e with | .print _ => true | _ => false) := by
  cases td with
  | none => exact ⟨Step.refl hi, rfl, rfl, by simp [runTd, since]⟩
  | some c =>
    have q := exec_ok h hg false false c [] [] (m.push (.td w n)) hi
    have s1 : Step g (fun e => e.isPrint ∨ e = .td w n) m (m.push (.td w n)) := Step.push hi (Or.inr rfl)
    refine ⟨s1.trans (q.step.mono (fun e he => Or.inl he)), q.runs, q.exc, ?_⟩
    have hs := since_trans s1 q.step
    simp only [runTd]
    rw [hs, since_push]
    have hp := q.step.since.2
    simp only [Option.isSome_some, ↓reduceIte, List.cons_append, List.nil_append, List.filter_cons,
      Bool.false_eq_true]
    congr 1
    rw [List.filter_eq_self.mpr]
    intro e he
    have := hp e he
    cases e <;> simp_all [Ev.isPrint]

mutual
/-- **What a destruction does** (sec-destroyeffect): every effect of the tree is destroyed; no effect
  runs, and no exception propagates. -/
theorem kill_ok (hg : g.Acyclic) : ∀ (e : Eff V X) (m : Mem V X R), Inv g m.ds → GoodL m.ds m.next e.kids →
    Step g (fun v => v.isUser ∨ v = .td e.who e.id ∨ v = .kill e.who e.id) m (kill g h e m) ∧
    (kill g h e m).runs = m.runs ∧ (kill g h e m).exc = m.exc ∧
    ∀ n ∈ e.ids, Killed n (since m (kill g h e m))
  | .mk n w b r dps td ks, m, hi, hk => by
    obtain ⟨a1, a2, a3, a4⟩ := killL_ok hg ks m hi hk
    obtain ⟨b1, b2, b3, _⟩ := runTd_ok h hg w n td (killL g h ks m) a1.inv
    have s1 : Step g (fun v => v.isUser ∨ v = .td w n ∨ v = .kill w n) m (killL g h ks m) := a1.mono (fun _ he => Or.inl he)
    have s2 : Step g (fun v => v.isUser ∨ v = .td w n ∨ v = .kill w n) (killL g h ks m) (runTd g h w n td (killL g h ks m)) :=
      b1.mono (fun e he => he.elim (fun he => Or.inl (print_user e he)) (fun he => Or.inr (Or.inl he)))
    have s3 : Step g (fun v => v.isUser ∨ v = .td w n ∨ v = .kill w n) (runTd g h w n td (killL g h ks m)) (kill g h (.mk n w b r dps td ks) m) := by
      rw [kill]; exact Step.push b1.inv (Or.inr (Or.inr rfl))
    refine ⟨(s1.trans s2).trans s3, ?_, ?_, fun i hin => ?_⟩
    · rw [kill]; simp only [Mem.push]; rw [b2, a2]
    · rw [kill]; simp only [Mem.push]; rw [b3, a3]
    · rw [since_trans (s1.trans s2) s3, since_trans s1 s2]
      rw [Eff.ids] at hin
      rcases List.mem_cons.mp hin with hin | hin
      · subst hin
        refine Killed.right ⟨w, ?_⟩
        rw [kill, since_push]; simp
      · exact (Killed.left (a4 i hin)).left
/-- The same for a list of effects of user code (sec-destroyeffectchildren). -/
theorem killL_ok (hg : g.Acyclic) : ∀ (l : List (Eff V X)) (m : Mem V X R), Inv g m.ds → GoodL m.ds m.next l →
    Step g Ev.isUser m (killL g h l m) ∧ (killL g h l m).runs = m.runs ∧ (killL g h l m).exc = m.exc ∧
    ∀ n ∈ idsL l, Killed n (since m (killL g h l m))
  | [], m, hi, _ => by rw [killL]; exact ⟨Step.refl hi, rfl, rfl, fun n hn => by simp [idsL] at hn⟩
  | .mk n w b r dps td ks :: es, m, hi, hk => by
    rw [GoodL, Eff.Good] at hk
    obtain ⟨a1, a2, a3, a4⟩ := kill_ok hg (.mk n w b r dps td ks) m hi hk.1.2.2.2
    have a1' : Step g Ev.isUser m (kill g h (.mk n w b r dps td ks) m) := a1.mono (fun e he => by
      have hw := hk.1.1
      subst hw
      rcases he with he | he | he
      · exact he
      · subst he; trivial
      · subst he; trivial)
    obtain ⟨b1, b2, b3, b4⟩ := killL_ok hg es _ a1.inv (GoodL.step a1.vs a1.next es hk.2)
    rw [killL]
    refine ⟨a1'.trans b1, by rw [b2, a2], by rw [b3, a3], fun i hin => ?_⟩
    rw [since_trans a1' b1]
    rw [idsL] at hin
    rcases List.mem_append.mp hin with hin | hin
    · exact (a4 i hin).left
    · exact (b4 i hin).right
end

/-! ### A run -/

/-- The run of `body` with ActiveEffect from the memory `m0` recorded `deps`, and `d` is a later state of
  the signals (sec-commitdependencies). -/
def FromRun (g : XGraph V X R) (h : Host V X) (body : Code V X) (deps : List (Dep (Except X V))) (d : DS V X R) : Prop :=
  ∃ m0 : Mem V X R, Inv g m0.ds ∧ deps = (exec g h true true body [] [] m0).acc ∧
    VerStep (exec g h true true body [] [] m0).m.ds d

theorem finish_ok {tr : Bool} {acc : List (Dep (Except X V))} {ks : List (Eff V X)} {m : Mem V X R}
    {o : Out V X R} (ho : ExecOK (g := g) tr acc ks m o) :
    Step g Ev.isPrint m o.finish ∧ o.finish.ds = o.m.ds ∧ o.finish.next = o.m.next ∧ o.finish.log = o.m.log ∧
      o.finish.runs = m.runs ∧ (o.finish.exc = none → m.exc = none) := by
  unfold Out.finish
  split
  · exact ⟨⟨ho.step.vs, ho.step.inv, ho.step.next, ho.step.runs, ho.step.log⟩, rfl, rfl, rfl, ho.runs,
      fun hx => by simp [Mem.raise] at hx⟩
  · exact ⟨ho.step, rfl, rfl, rfl, ho.runs, fun hx => by rw [← ho.exc]; exact hx⟩

/-- **What a run of an effect does** (sec-runeffect). The events are: those of the destruction of its
  children, every one of which is destroyed; its teardown, if the previous run returned one; the
  run; and what its function prints. The dependencies recorded are valid, and the new children are
  new effects. -/
theorem runNode_ok (hg : g.Acyclic) (e : Eff V X) (m : Mem V X R) (hi : Inv g m.ds) (hk : GoodL m.ds m.next e.kids) :
    ∃ t1 t2, since m (runNode g h e m).2 = t1 ++ (if e.td.isSome then [.td e.who e.id] else []) ++ t2 ∧
      (∀ v ∈ t1, v.isUser) ∧ (∀ n ∈ idsL e.kids, Killed n t1) ∧
      (∃ t3 t4, t2 = t3 ++ .run e.who e.id :: t4 ∧ (∀ v ∈ t3, v.isPrint) ∧ (∀ v ∈ t4, v.isPrint)) ∧
      Step g (fun v => v.isUser ∨ v = .td e.who e.id ∨ v = .run e.who e.id) m (runNode g h e m).2 ∧
      VR (runNode g h e m).2.ds (runNode g h e m).1.deps ∧
      GoodL (runNode g h e m).2.ds (runNode g h e m).2.next (runNode g h e m).1.kids ∧
      (∀ n ∈ idsL (runNode g h e m).1.kids, m.next ≤ n) ∧
      (runNode g h e m).1.id = e.id ∧ (runNode g h e m).1.who = e.who ∧ (runNode g h e m).1.body = e.body ∧
      (runNode g h e m).1.ran = true ∧ (runNode g h e m).2.runs = m.runs + 1 ∧
      ((runNode g h e m).2.exc = none → m.exc = none) ∧
      FromRun g h e.body (runNode g h e m).1.deps (runNode g h e m).2.ds := by
  obtain ⟨a1, a2, a3, a4⟩ := killL_ok h hg e.kids m hi hk
  obtain ⟨b1, b2, b3, b4⟩ := runTd_ok h hg e.who e.id e.td (killL g h e.kids m) a1.inv
  generalize hT : runTd g h e.who e.id e.td (killL g h e.kids m) = mT at b1 b2 b3 b4
  have c1 : Step g (fun v => v = .run e.who e.id) mT (mT.push (.run e.who e.id)) := Step.push b1.inv rfl
  have c2 : Step g Ev.isPrint (mT.push (.run e.who e.id)) (mT.push (.run e.who e.id)).tick :=
    Step.same b1.inv rfl (Nat.le_refl _) (Nat.le_succ _) rfl
  have q := exec_ok h hg true true e.body [] [] (mT.push (.run e.who e.id)).tick b1.inv
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := finish_ok q
  have hr : runNode g h e m = (.mk e.id e.who e.body true (exec g h true true e.body [] [] (mT.push (.run e.who e.id)).tick).acc
      (exec g h true true e.body [] [] (mT.push (.run e.who e.id)).tick).res.td
      (exec g h true true e.body [] [] (mT.push (.run e.who e.id)).tick).kids,
      (exec g h true true e.body [] [] (mT.push (.run e.who e.id)).tick).finish) := by
    simp only [runNode, hT]
  rw [hr]
  let F : Ev V X → Prop := fun v => v.isUser ∨ v = .td e.who e.id ∨ v = .run e.who e.id
  have s1 : Step g F m (killL g h e.kids m) := a1.mono (fun _ he => Or.inl he)
  have s2 : Step g F (killL g h e.kids m) mT := b1.mono (fun e he => he.elim (fun he => Or.inl (print_user e he)) (fun he => Or.inr (Or.inl he)))
  have s3 : Step g F mT (mT.push (.run e.who e.id)) := c1.mono (fun _ he => Or.inr (Or.inr he))
  have s4 := (c2.trans f1).mono (F := F) (fun e he => Or.inl (print_user e he))
  refine ⟨since m (killL g h e.kids m),
    (since (killL g h e.kids m) mT).filter (fun e => match e with | .print _ => true | _ => false) ++
      .run e.who e.id :: since (mT.push (.run e.who e.id)) (exec g h true true e.body [] [] (mT.push (.run e.who e.id)).tick).finish,
    ?_, a1.since.2, a4, ⟨_, _, rfl, ?_, (c2.trans f1).since.2⟩, (((s1.trans s2).trans s3).trans s4), ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [since_trans ((s1.trans s2).trans s3) s4, since_trans (s1.trans s2) s3, since_trans s1 s2, since_push]
    have e : ∀ (a b b' c d e' : List (Ev V X)), b = c ++ d → a ++ b ++ [.run e.who e.id] ++ e' = a ++ c ++ (d ++ .run e.who e.id :: e') := by
      intro a b _ c d e' hb; subst hb; simp only [List.append_assoc, List.singleton_append]
    exact e _ _ [] _ _ _ b4
  · intro v hv
    have := (List.mem_filter.mp hv).2
    clear b4 a4 hT
    cases v <;> simp_all [Ev.isPrint]
  · show VR (Out.finish _).ds _
    rw [f2]; exact q.vr (fun _ hp => by simp at hp)
  · show GoodL (Out.finish _).ds (Out.finish _).next _
    rw [f2, f3]; exact q.good (by rw [GoodL]; trivial)
  · intro n hn
    obtain ⟨t, ht, hnew⟩ := q.kids
    simp only [Eff.kids, ht, List.nil_append] at hn
    have hm : m.next ≤ (mT.push (.run e.who e.id)).tick.next := Nat.le_trans a1.next b1.next
    have : ∀ (l : List (Eff V X)), (∀ x ∈ l, x.New ∧ (mT.push (.run e.who e.id)).tick.next ≤ x.id) → ∀ n ∈ idsL l, m.next ≤ n := by
      intro l
      induction l with
      | nil => intro _ n hn; simp [idsL] at hn
      | cons x xs ih =>
        intro hl n hn
        rw [idsL] at hn
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨⟨i, b, hx⟩, hle⟩ := hl x (List.mem_cons_self ..)
          subst hx
          simp [Eff.ids, idsL] at hn
          subst hn; exact Nat.le_trans hm hle
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) n hn
    exact this t (fun x hx => ⟨(hnew x hx).1, (hnew x hx).2.1⟩) n hn
  · show (Out.finish _).runs = _
    rw [f5]; simp only [Mem.tick, Mem.push]; rw [b2, a2]
  · intro hx
    have := f6 hx
    simp only [Mem.tick, Mem.push] at this
    rw [← a3, ← b3]; exact this
  · refine ⟨(mT.push (.run e.who e.id)).tick, b1.inv, rfl, ?_⟩
    show VerStep _ (Out.finish _).ds
    rw [f2]; exact VerStep.refl (curVer_le q.step.inv)

/-! ### Visits -/

/-- What a visit of effects of user code does: only events of such effects; every effect of the tree
  is still in it or has been destroyed; if no exception propagates, an effect one of whose recorded
  signals has another version has run or has been destroyed; and if nothing ran, the tree is as it
  was, only deriveds were brought up to date, and every effect is clean. -/
structure VisitOK (es : List (Eff V X)) (m : Mem V X R) (es' : List (Eff V X)) (m' : Mem V X R) : Prop where
  step : Step g Ev.isUser m m'
  good : GoodL m'.ds m'.next es'
  keeps : ∀ n ∈ idsL es, n ∈ idsL es' ∨ Killed n (since m m')
  exc : m'.exc = none → m.exc = none
  moved : m'.exc = none → ∀ x ∈ nodesL es, ∀ p ∈ x.deps, m.ds.curVer p.sig ≠ p.ver →
    Ran x.id (since m m') ∨ Killed x.id (since m m')
  quiet : m'.runs = m.runs → es' = es ∧ m'.exc = m.exc ∧ Frame m.ds m'.ds ∧ (m.exc = none → CleanL m'.ds es)

mutual
theorem nodes_ids : ∀ (e x : Eff V X), x ∈ e.nodes → x.id ∈ e.ids
  | .mk i w b r dps td ks, x, hx => by
    rw [Eff.nodes] at hx
    rw [Eff.ids]
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (nodesL_ids ks x hx)
theorem nodesL_ids : ∀ (l : List (Eff V X)) (x : Eff V X), x ∈ nodesL l → x.id ∈ idsL l
  | [], x, hx => by simp [nodesL] at hx
  | e :: es, x, hx => by
    rw [nodesL] at hx
    rw [idsL]
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (nodes_ids e x hx)
    · exact List.mem_append_right _ (nodesL_ids es x hx)
end

/-- The visit of the user effect of an attachment, or of an effect of user code: the statement of
  `VisitOK` for the node, whose events may be those of `e.who`. -/
structure NodeOK (e : Eff V X) (m : Mem V X R) (e' : Eff V X) (m' : Mem V X R) : Prop where
  step : Step g (fun v => v.isUser ∨ v = .td e.who e.id ∨ v = .run e.who e.id) m m'
  vr : VR m'.ds e'.deps
  good : GoodL m'.ds m'.next e'.kids
  same : e'.id = e.id ∧ e'.who = e.who ∧ e'.body = e.body
  /-- Either the effect did not run, and its children are still in the tree or destroyed, or the first
    event of the effect comes after the destruction of its children. -/
  life : (Step g Ev.isUser m m' ∧ e'.ran = e.ran ∧ e'.deps = e.deps ∧ e'.td = e.td ∧
      ∀ n ∈ idsL e.kids, n ∈ idsL e'.kids ∨ Killed n (since m m')) ∨
    (e'.ran = true ∧ FromRun g h e.body e'.deps m'.ds ∧ ∃ t1 t2, since m m' = t1 ++ (if e.td.isSome then [.td e.who e.id] else []) ++ t2 ∧
      (∀ v ∈ t1, v.isUser) ∧ (∀ n ∈ idsL e.kids, Killed n t1) ∧
      ∃ t3 t4, t2 = t3 ++ .run e.who e.id :: t4 ∧ (∀ v ∈ t3, v.isPrint) ∧ (∀ v ∈ t4, v.isPrint))
  exc : m'.exc = none → m.exc = none
  first : m'.exc = none → e.ran = false → Ran e.id (since m m')
  moved : m'.exc = none → ∀ x ∈ e.nodes, ∀ p ∈ x.deps, m.ds.curVer p.sig ≠ p.ver →
    Ran x.id (since m m') ∨ Killed x.id (since m m')
  quiet : m'.runs = m.runs → e' = e ∧ m'.exc = m.exc ∧ Frame m.ds m'.ds ∧ (m.exc = none → e.Clean m'.ds)

/-- A run satisfies the statement of a visit; the check of the dependencies before it is `d'`. -/
theorem node_run (hg : g.Acyclic) (e : Eff V X) (m : Mem V X R)
    (hk : GoodL m.ds m.next e.kids) (d' : DS V X R) (hv : VerStep m.ds d') (hi' : Inv g d') :
    NodeOK (g := g) h e m (runNode g h e { m with ds := d' }).1 (runNode g h e { m with ds := d' }).2 := by
  obtain ⟨t1, t2, a0, a1, a2, a3, a4, a5, a6, _, a7, a8, a9, a10, a11, a12, a13⟩ :=
    runNode_ok h hg e { m with ds := d' } hi' (GoodL.step hv (Nat.le_refl _) _ hk)
  have s0 : Step g (fun v => v.isUser ∨ v = .td e.who e.id ∨ v = .run e.who e.id) m { m with ds := d' } :=
    ⟨hv, hi', Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩
  have hs : since m (runNode g h e { m with ds := d' }).2 = since { m with ds := d' } (runNode g h e { m with ds := d' }).2 := rfl
  have hran : Ran e.id (since m (runNode g h e { m with ds := d' }).2) := by
    obtain ⟨t3, t4, ht, _⟩ := a3
    rw [hs, a0, ht]
    exact ⟨e.who, by simp⟩
  refine ⟨s0.trans a4, a5, a6, ⟨a7, a8, a9⟩, Or.inr ⟨a10, a13, t1, t2, hs.trans a0, a1, a2, a3⟩, a12, fun _ _ => hran, ?_, fun hr => ?_⟩
  · intro _ x hx p _ _
    cases e with
    | mk i w b r dps td ks =>
      rw [Eff.nodes] at hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx; exact Or.inl hran
      · refine Or.inr ?_
        rw [hs, a0]
        exact (Killed.left (a2 _ (nodesL_ids ks x hx))).left
  · rw [a11] at hr; exact absurd hr (Nat.succ_ne_self _)

mutual
theorem visit_ok (hg : g.Acyclic) : ∀ (e : Eff V X) (m : Mem V X R), Inv g m.ds → VR m.ds e.deps →
    GoodL m.ds m.next e.kids → NodeOK (g := g) h e m (visit g h e m).1 (visit g h e m).2
  | .mk i w b r dps td ks, m, hi, hr, hk => by
    rw [visit]
    split
    · rename_i hx
      refine ⟨Step.refl hi, hr, hk, ⟨rfl, rfl, rfl⟩, Or.inl ⟨Step.refl hi, rfl, rfl, rfl, fun n hn => Or.inl hn⟩, id, ?_, ?_, ?_⟩
      · intro h0; rw [h0] at hx; simp at hx
      · intro h0; rw [h0] at hx; simp at hx
      · intro _
        exact ⟨rfl, rfl, Frame.refl _, fun h0 => by rw [h0] at hx; simp at hx⟩
    · rename_i hx
      split
      · exact node_run h hg _ m hk m.ds (VerStep.refl (curVer_le hi)) hi
      · rename_i hran
        obtain ⟨a1, a2, a3, a4⟩ := stale_ok hg dps m.ds hi
        dsimp only
        split
        · exact node_run h hg _ m hk _ a2 a3
        · rename_i hst
          have hst' : (stale g dps m.ds).1 = false := by simpa using hst
          have q := visitL_ok hg ks { m with ds := (stale g dps m.ds).2 } a3 (GoodL.step a2 (Nat.le_refl _) _ hk)
          have s0 : Step g Ev.isUser m { m with ds := (stale g dps m.ds).2 } :=
            ⟨a2, a3, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩
          have hr' : r = true := by simpa using hran
          refine ⟨(s0.trans q.step).mono (fun _ he => Or.inl he), (VR.step hr a2).step q.step.vs, q.good, ⟨rfl, rfl, rfl⟩,
            Or.inl ⟨s0.trans q.step, rfl, rfl, rfl, q.keeps⟩, q.exc, ?_, ?_, ?_⟩
          · intro _ hf; simp only [Eff.ran] at hf; rw [hr'] at hf; cases hf
          · intro h0 x hx p hp hne
            rw [Eff.nodes] at hx
            rcases List.mem_cons.mp hx with hx | hx
            · subst hx
              have : (stale g dps m.ds).1 = true := stale_moved hg hi hr hp hne
              rw [this] at hst'; cases hst'
            · refine q.moved h0 x hx p hp ?_
              exact moved_step a2 (goodL_deps ks hk x hx p hp) hne
          · intro hrun
            obtain ⟨b1, b2, b3, b4⟩ := q.quiet hrun
            refine ⟨by dsimp only; rw [b1], b2, a1.trans b3, fun h0 => ?_⟩
            rw [Eff.Clean]
            refine ⟨hr', fun p hp => ?_, b4 h0⟩
            obtain ⟨c1, c2⟩ := a4 hst' p hp
            exact ⟨fresh_frame b3 _ c1, by rw [(frame_cur b3 c1).2]; exact c2⟩
theorem visitL_ok (hg : g.Acyclic) : ∀ (l : List (Eff V X)) (m : Mem V X R), Inv g m.ds → GoodL m.ds m.next l →
    VisitOK (g := g) l m (visitL g h l m).1 (visitL g h l m).2
  | [], m, hi, _ => by
    rw [visitL]
    exact ⟨Step.refl hi, by rw [GoodL]; trivial, fun n hn => by simp [idsL] at hn, id,
      fun _ x hx => by simp [nodesL] at hx, fun _ => ⟨rfl, rfl, Frame.refl _, fun _ => by rw [CleanL]; trivial⟩⟩
  | .mk i w b r dps td ks :: es, m, hi, hk => by
    rw [GoodL, Eff.Good] at hk
    have a := visit_ok hg (.mk i w b r dps td ks) m hi hk.1.2.2.1 hk.1.2.2.2
    have hw := hk.1.1
    subst hw
    have b1 := visitL_ok hg es _ a.step.inv (GoodL.step a.step.vs a.step.next es hk.2)
    have a1 : Step g Ev.isUser m (visit g h (.mk i .user b r dps td ks) m).2 := a.step.mono (fun e he => by
      rcases he with he | he | he
      · exact he
      · subst he; trivial
      · subst he; trivial)
    have hsi := since_trans a1 b1.step
    rw [visitL]
    refine ⟨a1.trans b1.step, ?_, fun n hn => ?_, fun h0 => a.exc (b1.exc h0), fun h0 x hx p hp hne => ?_, fun hrun => ?_⟩
    · rw [GoodL]
      refine ⟨?_, b1.good⟩
      have hs := a.same
      have hv := a.vr
      have hg' := a.good
      generalize hq : (visit g h (.mk i .user b r dps td ks) m).1 = e' at hs hv hg'
      cases e' with
      | mk i' w' b' r' dps' td' ks' =>
        rw [Eff.Good]
        refine ⟨hs.2.1, ?_, hv.step b1.step.vs, GoodL.step b1.step.vs b1.step.next _ hg'⟩
        have : i' = i := hs.1
        rw [this]
        exact Nat.lt_of_lt_of_le hk.1.2.1 (Nat.le_trans a1.next b1.step.next)
    · rw [hsi]
      rw [idsL] at hn
      have hself : ∀ e' : Eff V X, e'.id ∈ e'.ids := fun e' => by cases e' with | mk => rw [Eff.ids]; exact List.mem_cons_self ..
      have hsub : ∀ (e' : Eff V X) n, n ∈ idsL e'.kids → n ∈ e'.ids := fun e' n hn => by
        cases e' with | mk => rw [Eff.ids]; exact List.mem_cons_of_mem _ hn
      dsimp only
      rw [idsL]
      rcases List.mem_append.mp hn with hn | hn
      · rw [Eff.ids] at hn
        rcases List.mem_cons.mp hn with hn | hn
        · subst hn
          refine Or.inl (List.mem_append_left _ ?_)
          have := hself (visit g h (.mk n .user b r dps td ks) m).1
          rw [a.same.1] at this; exact this
        · rcases a.life with ⟨_, _, _, _, hl⟩ | ⟨_, _, t1, t2, ht, _, hl, _⟩
          · rcases hl n hn with hl | hl
            · exact Or.inl (List.mem_append_left _ (hsub _ _ hl))
            · exact Or.inr hl.left
          · exact Or.inr (by rw [ht]; exact ((hl n hn).left.left).left)
      · rcases b1.keeps n hn with hl | hl
        · exact Or.inl (List.mem_append_right _ hl)
        · exact Or.inr hl.right
    · rw [hsi]
      rw [nodesL] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases a.moved (b1.exc h0) x hx p hp hne with hl | hl
        · exact Or.inl hl.left
        · exact Or.inr hl.left
      · have hne' := moved_step a1.vs (goodL_deps es hk.2 x hx p hp) hne
        rcases b1.moved h0 x hx p hp hne' with hl | hl
        · exact Or.inl hl.right
        · exact Or.inr hl.right
    · have h1 : (visit g h (.mk i .user b r dps td ks) m).2.runs = m.runs :=
        Nat.le_antisymm (by have := b1.step.runs; dsimp only at hrun; omega) a1.runs
      obtain ⟨c1, c2, c3, c4⟩ := a.quiet h1
      obtain ⟨d1, d2, d3, d4⟩ := b1.quiet (by dsimp only at hrun; rw [hrun, h1])
      refine ⟨by dsimp only; rw [c1, d1], by dsimp only; rw [d2, c2], c3.trans d3, fun h0 => ?_⟩
      rw [CleanL]
      exact ⟨Eff.Clean.frame d3 _ (c4 h0), d4 (by rw [c2, h0])⟩
theorem good_deps : ∀ (e : Eff V X) {d : DS V X R} {n : Nat}, e.Good d n → ∀ x ∈ e.nodes, ∀ p ∈ x.deps, p.ver ≤ d.wv
  | .mk _ _ _ _ dps _ ks, d, n, he, x, hx, p, hp => by
    rw [Eff.Good] at he
    rw [Eff.nodes] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact (he.2.2.1 p hp).1
    · exact goodL_deps ks he.2.2.2 x hx p hp
theorem goodL_deps : ∀ (l : List (Eff V X)) {d : DS V X R} {n : Nat}, GoodL d n l → ∀ x ∈ nodesL l, ∀ p ∈ x.deps, p.ver ≤ d.wv
  | [], _, _, _, x, hx, _, _ => by simp [nodesL] at hx
  | e :: es, d, n, he, x, hx, p, hp => by
    rw [GoodL] at he
    rw [nodesL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact good_deps e he.1 x hx p hp
    · exact goodL_deps es he.2 x hx p hp
end

end SvelteReactivity.Pkg14ElementDirectives06
