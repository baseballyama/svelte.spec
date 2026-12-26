/-
  Annex D.1, package 07-reactivity-07: the requirements on user effects and on the first run of effects.

  reactivity.effect.invalidated-during-user-effects, reactivity.effect.nested-user-order,
  reactivity.effect.user-after-mount, reactivity.effect.pre-during-init, reactivity.effect.pre-sees-old-dom,
  reactivity.inv.effect-order (the order between components).
-/
import SvelteReactivity.Pkg07Reactivity07Order2

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### Requirement invalidated-during-user-effects -/

/-- A user effect that is `clean` while a batch commits stays so, and does not run, whatever the user effects before it
  write. -/
theorem clean_stays (hg : g.Acyclic) (n : Nat) {u : Nat} : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) → u < s.next →
    (s.effs u).kind = .user → (s.effs u).status = .clean →
    let t := l.foldl (userVisit g n) s
    NR u s t ∧ (t.effs u).status = .clean ∧ (t.effs u).deps = (s.effs u).deps
  | [], s, _, _, _, _, h => ⟨NR.refl u s, h, rfl⟩
  | e :: l, s, i, hl, hu, hk, h => by
    have he := hl e List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i he
    have hl' : ∀ x ∈ l, x < (userVisit g n s e).next := fun x hx => Nat.lt_of_lt_of_le (hl x (List.mem_cons_of_mem _ hx)) h2.1.next
    have key : NR u s (userVisit g n s e) ∧ ((userVisit g n s e).effs u).status = .clean ∧ ((userVisit g n s e).effs u).deps = (s.effs u).deps := by
      by_cases hue : u = e
      · subst hue
        have : userVisit g n s u = s := by
          unfold userVisit isDirty
          rw [h]
          split
          · rfl
          · rfl
        rw [this]; exact ⟨NR.refl u s, h, rfl⟩
      · have hE : ¬ Eu (· = e) (userVisit g n s e) u := by
          rintro (h' | h')
          · exact hue h'
          · have : ((userVisit g n s e).effs u).kind = .user := (h2.1.stat u hu).kind.trans hk
            exact absurd (this.symm.trans h'.2) (by decide)
        refine ⟨h2.1.nr hE (Or.inl hu), ?_, h2.1.deps u hu hE⟩
        exact (h2.1.quiet i.comm i.upds u hu hE (by show (s.effs u).kind ≠ _; rw [hk]; decide)).trans h
    obtain ⟨a, b, c⟩ := clean_stays hg n l _ h1 hl' (Nat.lt_of_lt_of_le hu h2.1.next) ((h2.1.stat u hu).kind.trans hk) key.2.1
    exact ⟨key.1.trans a, b, c.trans key.2.2⟩

/-- **A user effect that a user effect before it invalidates runs in the next batch**
  ([[ref:reactivity.effect.invalidated-during-user-effects]]). In the turn of the user effect `e`, MarkReactions reaches the user effect `u`
  (`write_reaches`, `Fr.got`: a write to a source on which `u` depends, directly or through deriveds), and `u` is `clean` then: the
  writes of the batch itself did not invalidate it. Then the function of `u` is not called in the rest of the batch, although `u`
  may be collected; the next batch is not null and `u` waits in it, so `due_user_any` gives its turn in that batch, after the
  traversals of that batch and so after all user effects of this one. -/
theorem reached_by_user (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s)
    {e : Nat} {se : St V X} (h : (e, se) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)))
    {u : Nat} (hl : u < se.next) (hk : (se.effs u).kind = .user) (hc : (se.effs u).status = .clean)
    (hG : Got (userVisit g n se e) u) :
    NR u se (process g n s) ∧ (process g n s).bopen = true ∧ Due (process g n s) u ∧ ((process g n s).effs u).kind = .user ∧
      ((process g n s).effs u).deps = (se.effs u).deps ∧ ∀ j, (userVisit g n se e).ds.sver j ≤ (process g n s).ds.sver j := by
  obtain ⟨_, ui, lt, _, pi, _⟩ := process_spec hg n i
  obtain ⟨ue, he, l1, l2, h1, h2, _, h4⟩ := uturn_at hg n ui lt h
  have h4 : afterUsers g n s = l2.foldl (userVisit g n) (userVisit g n se e) := h4
  obtain ⟨v1, v2, _⟩ := userVisit_go hg n ue he
  have hle : ∀ x ∈ l2, x < se.next := by
    intro x hx
    have := lt x (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    refine Nat.lt_of_lt_of_le this ?_
    rw [h2]
    exact (users_go hg n l1 _ ui (fun y hy => lt y (by rw [h1]; exact List.mem_append_left _ hy))).2.1.1.next
  have hall := clean_stays hg n (u := u) (e :: l2) se ue (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ he) (hle x)) hl hk hc
  rw [List.foldl_cons, ← h4] at hall
  have g2 := (users_go hg n l2 _ v1 (fun x hx => Nat.lt_of_lt_of_le (hle x hx) v2.1.next)).2.1
  rw [← h4] at g2
  have got : u ∈ keys (userVisit g n se e).unproc := by
    unfold Got at hG
    rw [v1.upds] at hG; dsimp only at hG; rw [ite_eq_left v1.comm] at hG
    exact hG.1
  have hin : u ∈ keys (process g n s).unproc := g2.1.un u got
  have hnx : se.next ≤ (process g n s).next := Nat.le_trans v2.1.next g2.1.next
  refine ⟨hall.1, pi.opn (Or.inl (fun hh => by rw [hh] at hin; exact nomatch hin)), ⟨Nat.lt_of_lt_of_le hl hnx, Or.inl hin⟩, ?_, hall.2.2,
    (g2.1.ds v1.ds).2.2.1⟩
  exact ((g2.1.stat u (Nat.lt_of_lt_of_le hl v2.1.next)).kind.trans (v2.1.stat u hl).kind).trans hk

/-- `reached_by_user` for a write to a source on which `u` depends directly: `u` waits in the next batch and the source has changed, so
  `due_user` says that `u` runs there. -/
theorem invalidated_by_user (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hdk : DK s)
    {e : Nat} {se : St V X} (h : (e, se) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)))
    {u : Nat} (hl : u < se.next) (hk : (se.effs u).kind = .user) (hc : (se.effs u).status = .clean) (hne : u ≠ e)
    {p : Dep (Except X V)} (hp : p ∈ (se.effs u).deps) {j : Nat} (hs : p.sig = .src j)
    (hw : (userVisit g n se e).ds.sver j ≠ se.ds.sver j) (hlv : ((userVisit g n se e).effs u).dead = false) :
    NR u se (process g n s) ∧ (process g n s).bopen = true ∧ Due (process g n s) u ∧ ((process g n s).effs u).kind = .user ∧
      Stl g u (process g n s) := by
  obtain ⟨_, ui, lt, _, pi, _⟩ := process_spec hg n i
  obtain ⟨ue, he, _⟩ := uturn_at hg n ui lt h
  have dk := (users_dk hg n _ _ ui lt (process_dk hg n i hdk).2.2.1).2 e se h
  obtain ⟨_, v2, _⟩ := userVisit_go hg n ue he
  have hE : ¬ Eu (· = e) (userVisit g n se e) u := by
    rintro (h' | h')
    · exact hne h'
    · have : ((userVisit g n se e).effs u).kind = .user := (v2.1.stat u hl).kind.trans hk
      exact absurd (this.symm.trans h'.2) (by decide)
  have hG : Got (userVisit g n se e) u := by
    rcases (v2.1.chg ue.ds u hl hE).2 hlv p hp j hs hw with h' | h'
    · exact absurd (hc.symm.trans h') (by decide)
    · obtain ⟨v1, _⟩ := userVisit_go hg n ue he
      have h' : Got (nz (userVisit g n se e)) u := h'
      unfold Got at h' ⊢
      have q1 : (nz (userVisit g n se e)).upds = none := v1.upds
      have q2 : (nz (userVisit g n se e)).comm = true := v1.comm
      rw [q1] at h'; dsimp only at h'; rw [ite_eq_left q2] at h'
      rw [v1.upds]; dsimp only; rw [ite_eq_left v1.comm]
      exact ⟨h'.1, fun _ t d ht => by rw [v1.eag] at ht; exact nomatch ht⟩
  obtain ⟨a, b, c, d, f, k⟩ := reached_by_user hg n i h hl hk hc hG
  refine ⟨a, b, c, d, pi.ds, p, by rw [f]; exact hp, j, hs, ?_⟩
  have x := dk u hl p hp j hs
  have y : se.ds.sver j ≤ (userVisit g n se e).ds.sver j := (v2.1.ds ue.ds).2.2.1 j
  have z := k j
  omega

/-! ### Requirement nested-user-order -/

/-- **A user effect that a user effect creates runs in the next batch** ([[ref:reactivity.effect.nested-user-order]]). `u` is a
  user effect that is created in the turn of the user effect `e`. Its function is not called in the rest of the batch, so the
  remaining user effects run before it; the next batch is not null, `u` waits in it and is `dirty`, so `due_user` gives its turn
  in that batch. -/
theorem nested_user (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s)
    {e : Nat} {se : St V X} (h : (e, se) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)))
    {u : Nat} (hl : se.next ≤ u) (hl' : u < (userVisit g n se e).next) (hk : ((userVisit g n se e).effs u).kind = .user) :
    NR u se (process g n s) ∧ (process g n s).bopen = true ∧ Due (process g n s) u ∧ ((process g n s).effs u).kind = .user ∧
      ((process g n s).effs u).status = .dirty := by
  obtain ⟨_, ui, lt, _, pi, _⟩ := process_spec hg n i
  obtain ⟨ue, he, l1, l2, h1, h2, _, h4⟩ := uturn_at hg n ui lt h
  have h4 : afterUsers g n s = l2.foldl (userVisit g n) (userVisit g n se e) := h4
  obtain ⟨v1, v2, _⟩ := userVisit_go hg n ue he
  have hle : ∀ x ∈ l2, x < se.next := by
    intro x hx
    have := lt x (by rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    refine Nat.lt_of_lt_of_le this ?_
    rw [h2]
    exact (users_go hg n l1 _ ui (fun y hy => lt y (by rw [h1]; exact List.mem_append_left _ hy))).2.1.1.next
  have g2 := (users_go hg n l2 _ v1 (fun x hx => Nat.lt_of_lt_of_le (hle x hx) v2.1.next)).2.1
  rw [← h4] at g2
  have hkT : ((afterUsers g n s).effs u).kind = .user := (g2.1.stat u hl').kind.trans hk
  have hE1 : ¬ Eu (· = e) (userVisit g n se e) u := by
    rintro (h' | h')
    · omega
    · exact absurd (hk.symm.trans h'.2) (by decide)
  have hE2 : ¬ Eu (· ∈ l2) (afterUsers g n s) u := by
    rintro (h' | h')
    · have := hle u h'; omega
    · exact absurd (hkT.symm.trans h'.2) (by decide)
  obtain ⟨d, li⟩ := v2.1.fresh u hl hl' hk
  have hin0 : u ∈ keys (userVisit g n se e).unproc := by
    unfold Listed at li
    have q1 : (nz (userVisit g n se e)).coll = none := v1.coll
    have q2 : (nz (userVisit g n se e)).comm = true := v1.comm
    rw [q1] at li; dsimp only at li; rw [ite_eq_left q2] at li
    exact li
  have hin : u ∈ keys (process g n s).unproc := g2.1.un u hin0
  have nr1 : NR u se (userVisit g n se e) := v2.1.nr hE1 (Or.inr hk)
  have nr2 : NR u (userVisit g n se e) (afterUsers g n s) := g2.1.nr hE2 (Or.inl hl')
  exact ⟨nr1.trans nr2, pi.opn (Or.inl (fun hh => by rw [hh] at hin; exact nomatch hin)), ⟨Nat.lt_of_lt_of_le hl' g2.1.next, Or.inl hin⟩, hkT,
    g2.1.drt u hl' hE2 d⟩

/-! ### Requirement user-after-mount -/

/-- **A user effect does not run when it is created** ([[ref:reactivity.effect.user-after-mount]]): whatever function runs, in
  whatever state, the function of a user effect that it creates is not called; the effect is `dirty` and waits. -/
theorem created_user (hg : g.Acyclic) (f : Fn V X) (e : Nat) (r : Run V X) {s : St V X} (w : WF s) (he : Live s e) {u : Nat}
    (hl : s.next ≤ u) (hl' : u < (exec g f e r s).1.next) (hk : ((exec g f e r s).1.effs u).kind = .user) :
    NR u s (exec g f e r s).1 ∧ ((exec g f e r s).1.effs u).status = .dirty ∧ Listed (exec g f e r s).1 u := by
  have h := (exec_go hg f e r s w he).1
  have := h.fresh u hl hl' hk
  exact ⟨h.nr (fun h => by have := he.1; omega) (Or.inr hk), this.1, this.2⟩

/-- **After `mount`** ([[ref:reactivity.effect.user-after-mount]]): the user effects of the component have not run; they wait in
  the current batch, which the next flush processes. -/
theorem mounted_user (hg : g.Acyclic) (f : Fn V X) (vals : Nat → V) {u : Nat} (hl : u < (mount g f (St.init vals)).next)
    (hk : ((mount g f (St.init vals)).effs u).kind = .user) :
    Ev.run u ∉ (mount g f (St.init vals)).log ∧ (mount g f (St.init vals)).bopen = true ∧ Due (mount g f (St.init vals)) u ∧
      ((mount g f (St.init vals)).effs u).status = .dirty := by
  obtain ⟨_, h⟩ := mount_go hg f vals
  have pi := mount_pi hg f vals
  have hu0 : u ≠ 0 := by
    intro hh; subst hh
    have := (h.1.stat 0 (Nat.one_pos)).kind
    rw [hk, begin_self] at this
    have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
      fset_same (St.init (X := X) vals).effs 0 _
    rw [e0] at this; exact nomatch this
  have hn : (begin 0 (root0 f vals)).next ≤ u := Nat.one_le_iff_ne_zero.mpr hu0
  obtain ⟨d, li⟩ := h.1.fresh u hn hl hk
  have hin : u ∈ (mount g f (St.init vals)).sched := by
    unfold Listed at li
    have hc : (mount g f (St.init vals)).comm = false := h.1.comm
    rw [pi.coll] at li; dsimp only at li; rw [ite_eq_right (by rw [hc]; decide)] at li
    exact li
  obtain ⟨l, x, y⟩ := h.1.nr hu0 (Or.inr hk)
  refine ⟨?_, pi.opn (Or.inr (fun hh => by rw [hh] at hin; exact nomatch hin)), ⟨hl, Or.inr ⟨hin, by rw [d]; decide⟩⟩, d⟩
  rw [x]
  intro hh
  rcases List.mem_append.mp hh with hh | hh
  · have : Ev.run u ∈ [Ev.run (V := V) 0] := hh
    rw [List.mem_singleton] at this
    injection this with this
    exact hu0 this
  · exact y hh

/-- Writes between `mount` and the flush leave it waiting. -/
theorem waits_write (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Reach g f vals n s) (j : Nat) (v : V) {u : Nat}
    (hu : Due s u) (hd : (s.effs u).status = .dirty) (hb : s.bopen = true) :
    Due (write g none j v s) u ∧ ((write g none j v s).effs u).status = .dirty ∧ (write g none j v s).bopen = true ∧
      ((write g none j v s).effs u).kind = (s.effs u).kind ∧ (write g none j v s).log = s.log := by
  obtain ⟨i, _⟩ := reach_pi hg h
  have hs := (soft_write (g := g) (E := fun _ => False) none j v s i.wf (fun _ h => nomatch h))
  have fr := hs.fr
  have d := fr.drt u hu.1 (fun h => h) hd
  refine ⟨⟨Nat.lt_of_lt_of_le hu.1 fr.next, hu.2.imp (fr.un u) (fun h => ?_)⟩, d, fr.bop.1 hb, (fr.stat u hu.1).kind, ?_⟩
  · obtain ⟨l, x⟩ := fr.sched
    exact ⟨by rw [x]; exact List.mem_append_left _ h.1, by rw [d]; decide⟩
  · unfold write; split
    · rfl
    · unfold mark; dsimp only
      split
      · rfl
      · split
        · split <;> rfl
        · rfl

/-- **The first run of a user effect** ([[ref:reactivity.effect.user-after-mount]]): it is in the user effects of the batch, so after all
  traversals; and every render effect (and pre and block effect) that waits in the batch has been visited by then, and run if
  IsDirty says so, or is destroyed: the DOM that the user effect sees is up to date. -/
theorem user_sees_dom (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) {u : Nat} (h : Due s u)
    (hu : (s.effs u).kind = .user) (hd : (s.effs u).status = .dirty) :
    (((commitB g (afterTrav g n s)).effs u).dead = true ∨ ∃ su, (u, su) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)) ∧
      ((su.effs u).dead = true ∨ skipped su u = true ∨ RunIn u su (userVisit g n su u))) ∧
    ∀ v, Due s v → (s.effs v).kind = .render → (∃ r ∈ starts g n n (openB s), ∃ sv, (v, sv) ∈ rtrace g n r ∧
      ((isDirty g v sv).1 = true → Runs g v sv)) ∨ ((commitB g (afterTrav g n s)).effs v).dead = true := by
  constructor
  · obtain ⟨_, ui, lt, _⟩ := process_spec hg n i
    rcases due_user hg n i hs h hu (Or.inr hd) with h | ⟨_, _, su, _, _, _, h1, h2⟩
    · exact Or.inl h
    · right
      obtain ⟨a, b, _⟩ := uturn_at hg n ui lt h1
      exact ⟨su, h1, h2.imp id (fun h => h.imp id (uvisit_log hg n a b).1)⟩
  · intro v hv hk
    rcases due_visit hg n i hs hv (by rw [hk]; decide) (by rw [hk]; decide) with ⟨r, a, sv, b, c, _⟩ | h
    · exact Or.inl ⟨r, a, sv, b, c.mpr⟩
    · exact Or.inr h

/-! ### Requirement pre-during-init -/

/-- **A pre effect runs when it is created** ([[ref:reactivity.effect.pre-during-init]]): when the function of an effect that is
  not a block effect creates a pre effect, the function of the new effect is called before the rest of the function. -/
theorem pre_at_creation (hg : g.Acyclic) (nm : Nat) (body next : Fn V X) (e : Nat) (r : Run V X) {s : St V X} (w : WF s) (he : Live s e)
    (hk : (s.effs e).kind ≠ .block) : ∃ r' s', exec g (.spawn .pre nm body next) e r s = exec g next e r' s' ∧
      RunIn s.next s s' ∧ (s'.effs s.next).kind = .pre ∧ (s'.effs s.next).parent = some e := by
  rw [exec_spawn, ite_eq_right hk, ite_eq_right (by decide)]
  have h1 := child_go (kd := .pre) (nm := nm) (exec_go hg body) (by decide) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
  refine ⟨_, _, rfl, ?_⟩
  have g1 := start_go (g := g) (kd := .pre) (nm := nm) (body := body) (by decide) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
  have hl : Live (begin s.next (create .pre nm body e (s.effs e).cnt s)) s.next := by
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [begin_self]; exact (create_live he.1).2
  have g2 := exec_go hg body s.next (Run.new (create .pre nm body e (s.effs e).cnt s)) _ g1.2 hl
  have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create .pre nm body e (s.effs e).cnt s))
    (begin s.next (create .pre nm body e (s.effs e).cnt s))).2 rfl (g2.live hl).1).go g2.2
  have g4 := g2.seq g1.2 g3 hl
  have st := g4.1.stat s.next hl.1
  have hb : (begin s.next (create .pre nm body e (s.effs e).cnt s)).effs s.next = _ := begin_self _ _
  rw [create_new he.1] at hb
  obtain ⟨l, x, _⟩ := g4.1.log
  refine ⟨⟨Ev.run s.next :: l, ?_, List.mem_cons_self⟩, ?_, ?_⟩
  · refine Eq.trans x ?_
    show (s.log ++ [Ev.run s.next]) ++ l = _
    rw [List.append_assoc]; rfl
  · refine Eq.trans st.kind ?_; rw [hb]
  · refine Eq.trans st.parent ?_; rw [hb]

end SvelteReactivity.Pkg07Reactivity07
