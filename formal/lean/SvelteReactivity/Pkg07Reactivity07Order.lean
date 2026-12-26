/-
  Annex D.1, package 07-reactivity-07: whole traversals of the machine of `Pkg07Reactivity07Machine.lean`: the visits
  are in tree order (`trace_order`), an effect is visited after all its ancestors (`trace_anc`), every effect that the
  traversal can get to is visited (`trav_rch`), and a branch that is `clean` is not entered (`trace_clean`).

  Clause references: sec-resolveroots, sec-traverseeffecttree.
-/
import SvelteReactivity.Pkg07Reactivity07Trav

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-- The visits of a traversal (`trav`), in order: the effect, and the state in which it is visited. -/
def trace (g : XGraph V X Unit) : Nat → List Nat × St V X → List (Nat × St V X)
  | 0, _ => []
  | _ + 1, ([], _) => []
  | n + 1, (e :: w, s) => (e, s) :: trace g n (tstep g (e :: w, s))

/-- The effects that the traversal visits and that are not user effects. -/
def Vd (g : XGraph V X Unit) (n : Nat) (c : List Nat × St V X) : Nat → Prop :=
  fun v => ∃ sv, (v, sv) ∈ trace g n c ∧ (sv.effs v).kind ≠ .user ∧ (sv.effs v).dead = false

theorem trace_cons (n e : Nat) (w : List Nat) (s : St V X) :
    trace g (n + 1) (e :: w, s) = (e, s) :: trace g n (tstep g (e :: w, s)) := rfl

theorem trav_cons (n e : Nat) (w : List Nat) (s : St V X) :
    trav g (n + 1) (e :: w, s) = trav g n (tstep g (e :: w, s)) := rfl

/-- Induction along a traversal: a property of the configurations that every visit keeps holds at each visit and at the
  end. -/
theorem trav_ind (hg : g.Acyclic) {P : List Nat → St V X → Prop} {Q : Nat → St V X → Prop}
    (hv : ∀ e w s ks t, TI (e :: w) s → P (e :: w) s → Vis g e s ks t → P (ks ++ w) t)
    (hq : ∀ e w s, TI (e :: w) s → P (e :: w) s → Q e s) :
    ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s → P w s →
      TI (trav g n (w, s)).1 (trav g n (w, s)).2 ∧ P (trav g n (w, s)).1 (trav g n (w, s)).2 ∧
      ∀ e sv, (e, sv) ∈ trace g n (w, s) → Q e sv ∧ ∃ w', TI (e :: w') sv ∧ P (e :: w') sv := by
  intro n
  induction n with
  | zero => exact fun w s i p => ⟨i, p, fun _ _ h => nomatch h⟩
  | succ n ih =>
    intro w s i p
    cases w with
    | nil => exact ⟨i, p, fun _ _ h => nomatch h⟩
    | cons e w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt e List.mem_cons_self)
      rw [trav_cons, trace_cons]
      obtain ⟨x, y, z⟩ := ih (ks ++ w) t (h.ti i) (hv e w s ks t i p h)
      refine ⟨by rw [heq]; exact x, by rw [heq]; exact y, fun e' sv hm => ?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact ⟨hq _ _ _ i p, w, i, p⟩
      · rw [heq] at hm; exact z e' sv hm

/-- The effects do not move during a traversal. -/
theorem trace_stat (hg : g.Acyclic) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) {e : Nat} {sv : St V X}
    (h : (e, sv) ∈ trace g n (w, s)) : WF sv ∧ e < sv.next ∧ s.next ≤ sv.next ∧
      ∀ v < s.next, SameS (s.effs v) (sv.effs v) ∧ ((s.effs v).dead = true → (sv.effs v).dead = true) := by
  obtain ⟨_, _, h3⟩ := trav_ind hg (P := fun _ s' => s.next ≤ s'.next ∧
      ∀ v < s.next, SameS (s.effs v) (s'.effs v) ∧ ((s.effs v).dead = true → (s'.effs v).dead = true))
    (Q := fun _ _ => True) (fun e w s1 ks t _ hp hv => ⟨Nat.le_trans hp.1 hv.go.1.next, fun v h =>
      have h' := Nat.lt_of_lt_of_le h hp.1
      ⟨(hp.2 v h).1.trans (hv.go.1.stat v h'), fun hd => hv.go.1.dead v h' ((hp.2 v h).2 hd)⟩⟩)
    (fun _ _ _ _ _ => trivial) n w s i ⟨Nat.le_refl _, fun _ _ => ⟨SameS.refl _, id⟩⟩
  obtain ⟨_, w', hi, hp⟩ := h3 e sv h
  exact ⟨hi.wf, hi.lt e List.mem_cons_self, hp⟩

/-- **What a traversal can change.** -/
theorem trav_go (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s →
    Go g (Vd g n (w, s)) s (trav g n (w, s)).2 := by
  intro n
  induction n with
  | zero => exact fun w s i => Go.refl i.wf
  | succ n ih =>
    intro w s i
    cases w with
    | nil => exact Go.refl i.wf
    | cons e w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt e List.mem_cons_self)
      rw [trav_cons, heq]
      have h2 := ih (ks ++ w) t (h.ti i)
      have hsub : ∀ v, Vd g n (ks ++ w, t) v → Vd g (n + 1) (e :: w, s) v := by
        rintro v ⟨sv, hm, hk⟩
        exact ⟨sv, by rw [trace_cons, heq]; exact List.mem_cons_of_mem _ hm, hk⟩
      have h1 : Go g (Vd g (n + 1) (e :: w, s)) s t := h.go.weaken (fun v hv => by
        obtain ⟨rfl, hk⟩ := hv
        exact ⟨s, by rw [trace_cons]; exact List.mem_cons_self, hk⟩)
      refine h1.trans i.wf h2 (fun v _ => hsub v) (fun v _ hv => ⟨Or.inl (hsub v hv), fun hlt hk => ?_⟩)
      obtain ⟨sv, hm, hk'⟩ := hv
      exact hk'.1 (((trace_stat hg (h.ti i) hm).2.2.2 v hlt).1.kind.trans hk)

/-- A bound of the positions of the list is a bound of the positions of all later visits. -/
theorem trace_after (hg : g.Acyclic) (p : List Nat) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s)
    (h : ∀ x ∈ w, Prec p (s.effs x).path) : ∀ x sx, (x, sx) ∈ trace g n (w, s) → Prec p (sx.effs x).path := by
  have := (trav_ind hg (P := fun w s => ∀ x ∈ w, Prec p (s.effs x).path) (Q := fun x sx => Prec p (sx.effs x).path)
    (fun e w s1 ks t hi hp hv x hx => ?_) (fun e w s1 _ hp => hp e List.mem_cons_self) n w s i h).2.2
  · exact fun x sx hx => (this x sx hx).1
  · have fr := hv.go.1
    have he := hi.lt e List.mem_cons_self
    rcases List.mem_append.mp hx with hx | hx
    · rcases hv.ks with ⟨hks, _⟩ | ⟨hks, _⟩
      · rw [hks] at hx
        have het := Nat.lt_of_lt_of_le he fr.next
        obtain ⟨a, b, _⟩ := hv.go.2.kid e het x hx
        rw [(hv.go.2.par x a e b).2.1, (fr.stat e he).path]
        exact (hp e List.mem_cons_self).app _
      · rw [hks] at hx; exact nomatch hx
    · rw [(fr.stat x (hi.lt x (List.mem_cons_of_mem _ hx))).path]
      exact hp x (List.mem_cons_of_mem _ hx)

/-- **A traversal visits effects in tree order** (step 2 of sec-traverseeffecttree): the positions of its visits
  increase, so that no effect is visited twice and the order is that of `preorder_sorted`. -/
theorem trace_order (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s →
    (trace g n (w, s)).Pairwise (fun a b => Prec (a.2.effs a.1).path (b.2.effs b.1).path) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => List.Pairwise.nil
  | succ n ih =>
    intro w s i
    cases w with
    | nil => exact List.Pairwise.nil
    | cons e w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt e List.mem_cons_self)
      rw [trace_cons, heq, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih _ _ (h.ti i)⟩
      refine trace_after hg (s.effs e).path (h.ti i) (fun x hx => ?_) b.1 b.2 hb
      have he := i.lt e List.mem_cons_self
      rcases List.mem_append.mp hx with hx | hx
      · rcases h.ks with ⟨hks, _⟩ | ⟨hks, _⟩
        · rw [hks] at hx
          obtain ⟨a, b, _⟩ := h.go.2.kid e (Nat.lt_of_lt_of_le he h.go.1.next) x hx
          rw [(h.go.2.par x a e b).2.1, (h.go.1.stat e he).path]
          exact Prec.ext _ _ _
        · rw [hks] at hx; exact nomatch hx
      · rw [(h.go.1.stat x (i.lt x (List.mem_cons_of_mem _ hx))).path]
        exact ((List.pairwise_cons.mp i.ord).1 x hx).prec

/-- **Which effects a traversal gets to.** An effect `x` to which the traversal can get (`Rch`), and for which `P` holds
  as long as it is not run, is visited while `P` holds, or it is destroyed before its turn, or it is below a branch that
  is skipped until the end. -/
theorem trav_rch (hg : g.Acyclic) {P : St V X → Prop} {x : Nat}
    (hP : ∀ {E s t}, WF s → Fr g E s t → ¬ E x → x < s.next → P s → P t) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s →
    x < s.next → Rch w s x → P s →
    (∃ sx, (x, sx) ∈ trace g n (w, s) ∧ Live sx x ∧ isSkip sx x = false ∧ P sx) ∨
      Rch (trav g n (w, s)).1 (trav g n (w, s)).2 x := by
  intro n
  induction n with
  | zero => exact fun w s _ _ h _ => Or.inr h
  | succ n ih =>
    intro w s i hx hr hp
    cases w with
    | nil => exact Or.inr hr
    | cons e w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt e List.mem_cons_self)
      rw [trav_cons, trace_cons, heq]
      have hx' := Nat.lt_of_lt_of_le hx h.go.1.next
      have more : Rch (ks ++ w) t x → P t → (∃ sx, (x, sx) ∈ (e, s) :: trace g n (ks ++ w, t) ∧ Live sx x ∧
          isSkip sx x = false ∧ P sx) ∨ Rch (trav g n (ks ++ w, t)).1 (trav g n (ks ++ w, t)).2 x := by
        intro h1 h2
        exact (ih _ t (h.ti i) hx' h1 h2).imp (fun ⟨sx, a, b⟩ => ⟨sx, List.mem_cons_of_mem _ a, b⟩) id
      by_cases hxe : x = e
      · subst hxe
        cases hsk : isSkip s x with
        | true =>
          rcases h.ks with ⟨_, _, _, h', _⟩ | ⟨_, hts, _⟩
          · rw [hsk] at h'; exact absurd h' (by decide)
          · exact more (h.rch i.wf hx hr (Or.inr hsk)) (hts ▸ hp)
        | false =>
          cases hd : (s.effs x).dead with
          | true => exact more (Or.inl (h.go.1.dead x hx hd)) (by
              rcases h.ks with ⟨_, h', _⟩ | ⟨_, hts, _⟩
              · rw [hd] at h'; exact absurd h' (by decide)
              · exact hts ▸ hp)
          | false => exact Or.inl ⟨s, List.mem_cons_self, ⟨hx, hd⟩, hsk, hp⟩
      · exact more (h.rch i.wf hx hr (Or.inl hxe)) (hP i.wf h.go.1 (fun h' => hxe h'.1) hx hp)

/-- **All ancestors first**: every ancestor of an effect that is visited has been visited (and is earlier in the
  traversal, by `trace_order`), unless it is above the effects from which the traversal starts. -/
theorem trace_anc (hg : g.Acyclic) {a : Nat} : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s →
    ∀ x sx, (x, sx) ∈ trace g n (w, s) → Anc sx a x → a ≠ x →
      (∃ sa, (a, sa) ∈ trace g n (w, s) ∧ Live sa a) ∨ ∃ y ∈ w, Anc s a y ∧ a ≠ y := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => nomatch h
  | succ n ih =>
    intro w s i x sx hm ha hne
    cases w with
    | nil => exact nomatch hm
    | cons e w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt e List.mem_cons_self)
      rw [trace_cons, heq] at hm ⊢
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact Or.inr ⟨x, List.mem_cons_self, ha, hne⟩
      · rcases ih _ t (h.ti i) x sx hm ha hne with ⟨sa, h1, h2⟩ | ⟨y, hy, h1, h2⟩
        · exact Or.inl ⟨sa, List.mem_cons_of_mem _ h1, h2⟩
        · have fr := h.go.1
          have par : ∀ v < s.next, (t.effs v).parent = (s.effs v).parent := fun v hv => (fr.stat v hv).parent
          have he := i.lt e List.mem_cons_self
          rcases List.mem_append.mp hy with hy | hy
          · rcases h.ks with ⟨hks, hd, _⟩ | ⟨hks, _⟩
            · rw [hks] at hy
              obtain ⟨_, b, _⟩ := h.go.2.kid e (Nat.lt_of_lt_of_le he fr.next) y hy
              cases h1 with
              | refl => exact absurd rfl h2
              | step hq h1 =>
                rw [b] at hq; obtain rfl := Option.some.inj hq
                have h1 := (Anc.congr i.wf par he).mp h1
                by_cases hae : a = e
                · subst hae; exact Or.inl ⟨s, List.mem_cons_self, he, hd⟩
                · exact Or.inr ⟨e, List.mem_cons_self, h1, hae⟩
            · rw [hks] at hy; exact nomatch hy
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, (Anc.congr i.wf par (i.lt y (List.mem_cons_of_mem _ hy))).mp h1, h2⟩

/-- **A branch that is `clean` is not entered** (step 2.a of sec-traverseeffecttree): no effect below it is visited. -/
theorem trace_clean (hg : g.Acyclic) {b : Nat} {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) (hb : b < s.next)
    (hk : (s.effs b).kind = .branch) (hc : (s.effs b).status = .clean) (hw : ∀ x ∈ w, ¬ (Anc s b x ∧ b ≠ x)) :
    ∀ x sx, (x, sx) ∈ trace g n (w, s) → ¬ (Anc sx b x ∧ b ≠ x) := by
  have := (trav_ind hg (P := fun w s => b < s.next ∧ (s.effs b).kind = .branch ∧ (s.effs b).status = .clean ∧
      ∀ x ∈ w, ¬ (Anc s b x ∧ b ≠ x)) (Q := fun x sx => ¬ (Anc sx b x ∧ b ≠ x))
    (fun e w s1 ks t hi hp hv => ?_) (fun e w s1 _ hp => hp.2.2.2 e List.mem_cons_self) n w s i ⟨hb, hk, hc, hw⟩).2.2
  · exact fun x sx hx => (this x sx hx).1
  · obtain ⟨hb, hk, hc, hw⟩ := hp
    have fr := hv.go.1
    have he := hi.lt e List.mem_cons_self
    refine ⟨Nat.lt_of_lt_of_le hb fr.next, (fr.stat b hb).kind.trans hk, fr.brc b hb hk hc, fun x hx hh => ?_⟩
    have par : ∀ v < s1.next, (t.effs v).parent = (s1.effs v).parent := fun v hv => (fr.stat v hv).parent
    rcases List.mem_append.mp hx with hx | hx
    · rcases hv.ks with ⟨hks, _, hn, _⟩ | ⟨hks, _⟩
      · rw [hks] at hx
        obtain ⟨_, q, _⟩ := hv.go.2.kid e (Nat.lt_of_lt_of_le he fr.next) x hx
        cases hh.1 with
        | refl => exact hh.2 rfl
        | step hq h1 =>
          rw [q] at hq; obtain rfl := Option.some.inj hq
          have h1 := (Anc.congr hi.wf par he).mp h1
          by_cases hae : b = e
          · subst hae; exact hn hk hc
          · exact hw e List.mem_cons_self ⟨h1, hae⟩
      · rw [hks] at hx; exact nomatch hx
    · exact hw x (List.mem_cons_of_mem _ hx) ⟨(Anc.congr hi.wf par (hi.lt x (List.mem_cons_of_mem _ hx))).mp hh.1, hh.2⟩

theorem key_inj {f : Nat → Nat} : ∀ {l : List Nat}, l.Pairwise (fun a b => f a < f b) → ∀ {c d : Nat}, c ∈ l → d ∈ l →
    f c = f d → c = d
  | [], _, _, _, h, _, _ => nomatch h
  | a :: l, h, c, d, hc, hd, he => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hc with hc | hc <;> rcases List.mem_cons.mp hd with hd | hd
    · rw [hc, hd]
    · have := h1 d hd; rw [hc] at he; omega
    · have := h1 c hc; rw [hd] at he; omega
    · exact key_inj h2 hc hd he

/-- **What is still to visit**: at the visit of `e`, the list has the effect at the top of the way to each `v` that is
  later in tree order and not below `e`. -/
theorem TI.later {e : Nat} {w : List Nat} {s : St V X} (i : TI (e :: w) s) (he : Live s e) {v : Nat} (hv : Live s v)
    (hp : Prec (s.effs e).path (s.effs v).path) (hn : ¬ Anc s e v) : ∃ c ∈ w, Anc s c v ∧ ¬ Anc s c e := by
  have wf := i.wf
  -- the topmost ancestor of `v` that is not one of `e`
  have top : ∀ (v : Nat), v < s.next → ¬ Anc s v e → ∃ c p, (s.effs c).parent = some p ∧ Anc s p e ∧ Anc s c v ∧ ¬ Anc s c e := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv h
      cases hq : (s.effs v).parent with
      | none => exact absurd (by rw [wf.root v hv hq]; exact Anc.root wf e he.1) h
      | some p =>
        by_cases hpe : Anc s p e
        · exact ⟨v, p, hq, hpe, .refl, h⟩
        · have hlt := (wf.par v hv p hq).1
          obtain ⟨c, q, a, b, d, f⟩ := ih p hlt (by omega) hpe
          exact ⟨c, q, a, b, .step hq d, f⟩
  have hve : ¬ Anc s v e := by
    intro h
    by_cases hh : v = e
    · subst hh; exact Prec.irrefl _ hp
    · exact Prec.asymm hp (h.prec wf he.1 hh)
  obtain ⟨c, p, hc, hpe, hcv, hce⟩ := top v hv.1 hve
  have lc := hcv.live wf hv
  have hpne : p ≠ e := fun h => hn (.trans (.step hc (h ▸ .refl)) hcv)
  rcases hpe.child with h | ⟨d, hd, hde⟩
  · exact absurd h hpne
  have ld := hde.live wf he
  have hcp := (wf.par c lc.1 p hc).2.1
  have hdp := (wf.par d ld.1 p hd).2.1
  have hlt : (s.effs d).key < (s.effs c).key := by
    obtain ⟨q, hq, _⟩ := hde.path wf he.1
    obtain ⟨r, hr, _⟩ := hcv.path wf hv.1
    rw [hq, hr, hdp, hcp, List.append_assoc, List.append_assoc] at hp
    have hp : Prec ((s.effs d).key :: q) ((s.effs c).key :: r) := by
      generalize (s.effs p).path = l at hp
      induction l with
      | nil => exact hp
      | cons a l ih => exact ih (hp.elim (fun h => absurd h (Nat.lt_irrefl _)) (·.2))
    rcases hp with h | ⟨h, _⟩
    · exact h
    · -- the same key is the same child
      exfalso
      have m1 := ((wf.par c lc.1 p hc).2.2 lc.2).2
      have m2 := ((wf.par d ld.1 p hd).2.2 ld.2).2
      have srt := wf.sorted p (Nat.lt_trans (wf.par c lc.1 p hc).1 lc.1)
      have : c = d := key_inj srt m1 m2 h.symm
      exact hce (this ▸ hde)
  have hleft : Left (s.effs e).path (s.effs c).path := by
    obtain ⟨q, hq, _⟩ := hde.path wf he.1
    rw [hq, hdp, hcp, List.append_assoc]
    exact Left.sib _ _ _ hlt
  have hm := i.sib e List.mem_cons_self p hpe hpne c lc hc hleft
  rcases List.mem_cons.mp hm with h | h
  · exact absurd (h ▸ .refl) hce
  · exact ⟨c, h, hcv, hce⟩

end SvelteReactivity.Pkg07Reactivity07
