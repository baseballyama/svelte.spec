/-
  Annex D.1, package 07-reactivity-04: a boundary that is able to handle errors handles every exception of its
  content, and a destruction that ends normally has called every teardown.

  * `handled` (req reactivity.error.effect-boundary): BoundaryHandleError of a live boundary that has completed
    its first run and is able to handle errors never throws, whatever the teardowns of its content throw;
  * `teardowns_run`, `teardowns_run_kids`, `destroy_in_boundary` (req reactivity.error.teardown): if the
    exceptions of the teardowns of a destruction are handled, every teardown of the destruction runs, and with
    a boundary above that is able to handle errors they are all handled.

  Clause references: sec-invokeerrorboundary, sec-boundaryhandleerror, sec-destroyeffect,
  sec-destroyeffectchildren, sec-runteardown.
-/
import SvelteReactivity.Pkg07Reactivity04Errors

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R}

/-- A further triple `J'`, `K'`, given that all tasks that satisfy `J` satisfy `K`; in the proof, what is known of
  a task that is performed includes that it ends in this state. -/
theorem hoare_add2 {J J' : T V X → BS V X R → Prop} {K K' : T V X → BS V X R → BS V X R → Prop}
    (h : ∀ t st, J t st → (stepB g t st).All J K (K t st))
    (h' : ∀ t st, J t st → J' t st → (stepB g t st).All J' (fun t st s => run g t st = some s ∧ K t st s ∧ J t st ∧ K' t st s) (K' t st))
    {t : T V X} {st s : BS V X R} (hr : run g t st = some s) (hj : J t st) (hj' : J' t st) : K' t st s := by
  have key : ∀ {Q Q' : BS V X R → Prop} (p : Pr V X R), p.All J K Q → p.All J' (fun t st s => run g t st = some s ∧ K t st s ∧ J t st ∧ K' t st s) Q' →
      p.All (fun t st => J t st ∧ J' t st) (fun t st s => run g t st = some s ∧ K t st s ∧ J t st ∧ K' t st s) Q' := by
    intro Q Q' p
    induction p with
    | done s => exact fun _ h' => h'
    | call t st k ih => exact fun h h' => ⟨⟨h.1, h'.1⟩, fun s hs => ih s (h.2 s hs.2.1) (h'.2 s hs)⟩
  obtain ⟨n, hn⟩ := (run_iff g).1 hr
  clear hr
  induction n generalizing t st s with
  | zero => simp [goB] at hn
  | succ n ih =>
    rw [goB] at hn
    exact all_interp (J := fun t st => J t st ∧ J' t st) (K := fun t st s => run g t st = some s ∧ K t st s ∧ J t st ∧ K' t st s) (r := goB g n)
      (fun t st s h1 h2 => ⟨run_goB g h1, hoare g h (run_goB g h1) h2.1, h2.1, ih h2.1 h2.2 h1⟩) _ _ (key _ (h t st hj) (h' t st hj hj')) hn

/-- Whether effect `b` is a boundary with an `onerror` or a `failed` property (step 1 of
  sec-boundaryhandleerror). -/
def ableB (g : BG V X R) (m : MS V X R) (b : Nat) : Bool := match m.effs b with | some r => (g.handler r.t).able | none => false

/-- `b` is a live boundary that has completed its first run and is able to handle errors. -/
structure GoodB (g : BG V X R) (st : BS V X R) (b : Nat) : Prop where
  live : liveB g st b = true
  ran : ranB st.m b = true
  able : ableB g st.m b = true

/-- What a destruction does to the tree, seen from a boundary above it. -/
structure Sv (g : BG V X R) (st s : BS V X R) : Prop where
  kind : ∀ a, kindOf g s.m a = kindOf g st.m a
  able : ∀ a, ableB g s.m a = ableB g st.m a
  ran : ∀ a, ranB s.m a = ranB st.m a
  par : ∀ a, kindOf g st.m a ≠ some .root → parentOf s.m a = parentOf st.m a
  live : ∀ a, liveB g s a = true → liveB g st a = true

theorem Sv.refl (st : BS V X R) : Sv g st st := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h⟩
theorem Sv.trans {a b c : BS V X R} (h : Sv g a b) (k : Sv g b c) : Sv g a c :=
  ⟨fun x => (k.kind x).trans (h.kind x), fun x => (k.able x).trans (h.able x), fun x => (k.ran x).trans (h.ran x),
   fun x hx => (k.par x (by rw [h.kind]; exact hx)).trans (h.par x hx), fun x hx => h.live x (k.live x hx)⟩

theorem Sv.of_em {P L : List Nat} {st s : BS V X R} (h : Em g P L st.m s.m) (ht : TI g st.m) (hp : ∀ c ∈ P, kindOf g st.m c = some .root)
    (hy : ∀ a, st.dying a = true → s.dying a = true) : Sv g st s := by
  have key : ∀ a, (st.m.effs a = none ∧ s.m.effs a = none) ∨ ∃ r r', st.m.effs a = some r ∧ s.m.effs a = some r' ∧ keyOf r' = keyOf r ∧ r'.t = r.t ∧
      (r.dead = true → r'.dead = true) := by
    intro a
    cases hr : st.m.effs a with
    | none => exact .inl ⟨rfl, h.back a hr⟩
    | some r =>
      obtain ⟨r', h1, h2, h3⟩ := h.rc a r hr
      obtain ⟨r'', h4, _, h5⟩ := h.keep.effs a r hr
      rw [h1] at h4; cases h4
      exact .inr ⟨r, r', rfl, h1, h2, h3, h5⟩
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a ha => h.par ht a (fun hc => ha (hp a hc)), fun a ha => ?_⟩
  · unfold kindOf; rcases key a with ⟨h1, h2⟩ | ⟨r, r', h1, h2, _, h3, _⟩ <;> simp [h1, h2]
    rw [h3]
  · unfold ableB; rcases key a with ⟨h1, h2⟩ | ⟨r, r', h1, h2, _, h3, _⟩ <;> simp [h1, h2]
    rw [h3]
  · unfold ranB; rcases key a with ⟨h1, h2⟩ | ⟨r, r', h1, h2, h3, _⟩ <;> simp [h1, h2]
    exact congrArg (·.2.1) h3
  · unfold liveB at ha ⊢; rcases key a with ⟨h1, h2⟩ | ⟨r, r', h1, h2, _, h3, h4⟩
    · rw [h2] at ha; cases ha
    · rw [h2] at ha; rw [h1]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ha ⊢
      refine ⟨⟨h3 ▸ ha.1.1, ?_⟩, ?_⟩
      · cases hd : r.dead with
        | false => rfl
        | true => rw [h4 hd] at ha; exact absurd ha.1.2 (by simp)
      · cases hd : st.dying a with
        | false => rfl
        | true => rw [hy a hd] at ha; exact absurd ha.2 (by simp)

/-- `a` is `b`, or an effect below `b` that is not separated from it by an effect root, where every live
  boundary on the way has completed its first run. -/
inductive Chain (g : BG V X R) (st : BS V X R) (b : Nat) : Nat → Prop
  | here : Chain g st b b
  | up {a p : Nat} : parentOf st.m a = some p → kindOf g st.m a ≠ some .root → (liveB g st a = true → ranB st.m a = true) →
      Chain g st b p → Chain g st b a

/-- `a` is below `b`, strictly. -/
def Below (g : BG V X R) (st : BS V X R) (b a : Nat) : Prop :=
  ∃ p, parentOf st.m a = some p ∧ kindOf g st.m a ≠ some .root ∧ (liveB g st a = true → ranB st.m a = true) ∧ Chain g st b p

theorem Below.chain {st : BS V X R} {b a : Nat} (h : Below g st b a) : Chain g st b a := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h; exact .up h1 h2 h3 h4

theorem Chain.sv {st s : BS V X R} {b a : Nat} (h : Chain g st b a) (k : Sv g st s) : Chain g s b a := by
  induction h with
  | here => exact .here
  | up h1 h2 h3 _ ih => exact .up ((k.par _ h2).trans h1) (by rw [k.kind]; exact h2) (fun hl => (k.ran _).trans (h3 (k.live _ hl))) ih

theorem Below.sv {st s : BS V X R} {b a : Nat} (h : Below g st b a) (k : Sv g st s) : Below g s b a := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, (k.par _ h2).trans h1, by rw [k.kind]; exact h2, fun hl => (k.ran _).trans (h3 (k.live _ hl)), h4.sv k⟩

theorem parentOf_lt {m : MS V X R} (ht : TI g m) {a p : Nat} (h : parentOf m a = some p) : p < a := by
  unfold parentOf at h
  cases hr : m.effs a with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact (ht.lt a r p hr h).1

theorem Chain.le {st : BS V X R} (ht : TI g st.m) {b a : Nat} (h : Chain g st b a) : b ≤ a := by
  induction h with
  | here => exact Nat.le_refl _
  | up h1 _ _ _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (parentOf_lt ht h1))

theorem Below.lt {st : BS V X R} (ht : TI g st.m) {b a : Nat} (h : Below g st b a) : b < a := by
  obtain ⟨p, h1, _, _, h4⟩ := h; exact Nat.lt_of_le_of_lt (h4.le ht) (parentOf_lt ht h1)

/-- The children of an effect of the chain. -/
theorem kids_below {st : BS V X R} (ht : TI g st.m) {b a c : Nat} (h : Chain g st b a) (hc : c ∈ kidsOf st.m a) :
    kindOf g st.m c = some .root ∨ Below g st b c := by
  by_cases hk : kindOf g st.m c = some .root
  · exact .inl hk
  unfold kidsOf at hc
  cases hr : st.m.effs a with
  | none => rw [hr] at hc; cases hc
  | some r =>
    rw [hr] at hc
    obtain ⟨rc, h1, h2, h3⟩ := ht.kid a r c hr hc
    refine .inr ⟨a, by unfold parentOf; rw [h1]; exact h2, hk, fun hl => ?_, h⟩
    unfold liveB at hl; rw [h1] at hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hl
    unfold ranB; rw [h1]
    rcases h3 with h3 | h3 | h3
    · exact h3
    · rw [h3] at hl; exact absurd hl.1.2 (by simp)
    · rw [h3] at hl; exact absurd hl.1.1 (by simp)

/-- What the tasks of a destruction below `b` require. -/
def BJ (g : BG V X R) (b : Nat) (t : T V X) (st : BS V X R) : Prop :=
  GoodB g st b ∧ match t with
  | .kids cs => ∀ c ∈ cs, kindOf g st.m c = some .root ∨ Below g st b c
  | .destroy c | .tear c => Below g st b c
  | .invoke _ a | .up _ a => ∃ a', a = some a' ∧ Chain g st b a'
  | .handle a _ => Chain g st b a ∧ liveB g st a = true ∧ ranB st.m a = true
  | _ => False

/-- What they guarantee: `b` stays good, and only a boundary that is not able to handle errors fails. -/
def BK (g : BG V X R) (b : Nat) (t : T V X) (st s : BS V X R) : Prop :=
  GoodB g s b ∧ Sv g st s ∧ match t with
  | .handle a _ => s.err ≠ none → ableB g st.m a = false
  | _ => s.err = none

theorem GoodB.sv {st s : BS V X R} {b : Nat} (h : GoodB g st b) (k : Sv g st s) (hl : liveB g s b = true) : GoodB g s b :=
  ⟨hl, (k.ran b).trans h.ran, (k.able b).trans h.able⟩

/-- A step that destroys no effect and starts no destruction keeps the live boundaries. -/
theorem liveB_same {st s : BS V X R} {b : Nat} (h : ∀ r, st.m.effs b = some r → ∃ r', s.m.effs b = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead)
    (hy : s.dying b = st.dying b) (hl : liveB g st b = true) : liveB g s b = true := by
  unfold liveB at hl ⊢
  cases hr : st.m.effs b with
  | none => rw [hr] at hl; cases hl
  | some r =>
    obtain ⟨r', h1, h2, h3⟩ := h r hr
    rw [hr] at hl; rw [h1]; simp only [h2, h3, hy]; exact hl

variable (hg : g.x.Acyclic)
include hg

theorem step_below (b : Nat) (t : T V X) (st : BS V X R) (hj : Bs g st ∧ Pre t st) (hj' : BJ g b t st) :
    (stepB g t st).All (BJ g b) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ BK g b t st s) (BK g b t st) := by
  obtain ⟨hb, hp⟩ := hj
  obtain ⟨gb, hj'⟩ := hj'
  have ht := hb.ti
  have r0 : Sv g st st := .refl st
  -- the start of a destruction of the children of `e`
  have clr : ∀ (e : Nat) (st1 : BS V X R), st1.m = clearKids e st.m → (∀ a, st.dying a = true → st1.dying a = true) → st1.dying b = st.dying b →
      Chain g st b e → GoodB g st1 b ∧ Sv g st st1 ∧ ∀ c ∈ kidsOf st.m e, kindOf g st1.m c = some .root ∨ Below g st1 b c := by
    intro e st1 h1 h2 h3 h4
    have sv : Sv g st st1 := Sv.of_em (by rw [h1]; exact clearKids_em hg hb.good e) ht (fun _ h => by cases h) h2
    refine ⟨gb.sv sv (liveB_same (fun r hr => ?_) h3 gb.live), sv, fun c hc => ?_⟩
    · rw [h1]; unfold clearKids
      by_cases hbe : b = e
      · subst hbe; rw [hr]; exact ⟨{ r with kids := [] }, by simp [oset], rfl, rfl⟩
      · cases he : st.m.effs e with
        | none => exact ⟨r, hr, rfl, rfl⟩
        | some re => exact ⟨r, by simp [oset, hbe, hr], rfl, rfl⟩
    · rcases kids_below ht h4 hc with h | h
      · exact .inl (by rw [sv.kind]; exact h)
      · exact .inr (h.sv sv)
  cases t with
  | invoke x a =>
    obtain ⟨a', rfl, hc⟩ := hj'
    rw [step_invoke]; dsimp only; split
    · exact ⟨gb, r0, hb.err⟩
    · exact ⟨⟨gb, a', rfl, hc⟩, fun s h => h.2.2.2⟩
  | up x a =>
    obtain ⟨a', rfl, hc⟩ := hj'
    rw [step_up]; dsimp only
    have next : ∀ (st1 : BS V X R) (y : Err X), GoodB g st1 b → Sv g st st1 → a' ≠ b →
        Pr.All (BJ g b) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ BK g b t st s) (BK g b (.up x (some a')) st) (perform (.up y (parentOf st1.m a')) st1) := by
      intro st1 y h1 h2 hne
      have hc1 := hc.sv h2
      cases hc1 with
      | here => exact absurd rfl hne
      | up h3 _ _ h4 => rw [h3]; exact ⟨⟨h1, _, rfl, h4⟩, fun s ⟨_, _, _, h⟩ => ⟨h.1, h2.trans h.2.1, h.2.2⟩⟩
    split
    · rename_i hl
      have hr : ranB st.m a' = true := by
        cases hc with
        | here => exact gb.ran
        | up _ _ h3 _ => exact h3 hl
      simp only [hr, ↓reduceIte, all_bind, all_perform]
      refine ⟨⟨gb, hc, hl, hr⟩, fun s ⟨_, _, _, h1, h2, h3⟩ => ?_⟩
      split
      · rename_i he; exact ⟨h1, h2, he⟩
      · rename_i y he
        have hn : a' ≠ b := fun h => by
          have := h3 (by rw [he]; simp); rw [h, gb.able] at this; cases this
        exact next (s.throwing none) y ⟨h1.live, h1.ran, h1.able⟩ ⟨h2.kind, h2.able, h2.ran, h2.par, h2.live⟩ hn
    · rename_i hl
      exact next st x gb r0 (fun h => hl (h ▸ gb.live))
  | handle a x =>
    obtain ⟨hc, _, _⟩ := hj'
    rw [step_handle]; dsimp only
    by_cases ha : ableB g st.m a = true
    · have : (match st.m.effs a with | some r => (g.handler r.t).able | none => false) = true := ha
      rw [ite_eq_left (by exact this)]
      obtain ⟨h1, h2, h3⟩ := clr a ((st.emit (.pass a x)).up (clearKids a)) rfl (fun _ h => h) rfl hc
      simp only [all_seqE, all_perform, all_done]
      refine ⟨⟨h1, h3⟩, fun s ⟨_, _, _, h4, h5, h6⟩ => ⟨fun h => absurd h6 h, fun _ => ?_⟩⟩
      exact ⟨⟨h4.live, h4.ran, h4.able⟩, ⟨(h2.trans h5).kind, (h2.trans h5).able, (h2.trans h5).ran, (h2.trans h5).par, (h2.trans h5).live⟩, fun h => absurd h6 h⟩
    · have : ¬ (match st.m.effs a with | some r => (g.handler r.t).able | none => false) = true := ha
      rw [ite_eq_right (by exact this)]
      exact ⟨⟨gb.live, gb.ran, gb.able⟩, ⟨r0.kind, r0.able, r0.ran, r0.par, r0.live⟩, fun _ => by simpa using ha⟩
  | tear e =>
    have hj' : Below g st b e := hj'
    rw [step_tear]; split
    · exact ⟨gb, r0, hb.err⟩
    · rename_i r hr
      dsimp only; split
      · have sv : Sv g st ((st.up (teardownE g.mg e)).emit (.td e)) := Sv.of_em (teardownE_em hg hb.good e) ht (fun _ h => by cases h) (fun _ h => h)
        have gb1 : GoodB g ((st.up (teardownE g.mg e)).emit (.td e)) b := gb.sv sv ((((teardownE_effs (g := g) hr b).1 st.dying)).trans gb.live)
        split
        · obtain ⟨p, h1, _, _, h2⟩ := hj'
          have hp : r.parent = some p := by unfold parentOf at h1; rw [hr] at h1; exact h1
          rw [hp]
          exact ⟨⟨gb1, p, rfl, h2.sv sv⟩, fun s ⟨_, _, _, h⟩ => ⟨h.1, sv.trans h.2.1, h.2.2⟩⟩
        · exact ⟨gb1, sv, hb.err⟩
      · exact ⟨gb, r0, hb.err⟩
  | kids cs =>
    rw [step_kids]; cases cs with
    | nil => exact ⟨gb, r0, hb.err⟩
    | cons c cs =>
      have hcs : ∀ c' ∈ cs, kindOf g st.m c' = some .root ∨ Below g st b c' := fun c' h => hj' c' (by simp [h])
      have rest : ∀ s, GoodB g s b → Sv g st s → Pr.All (BJ g b) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ BK g b t st s) (BK g b (.kids (c :: cs)) st) (perform (.kids cs) s) :=
        fun s h1 h2 => ⟨⟨h1, fun c' h => (hcs c' h).imp (fun h => (h2.kind c').trans h) (fun h => h.sv h2)⟩, fun s' ⟨_, _, _, h⟩ => ⟨h.1, h2.trans h.2.1, h.2.2⟩⟩
      dsimp only; split
      · rename_i hk
        have sv : Sv g st (st.up (detach c)) := Sv.of_em (detach_em hg hb.good c (hp c (by simp)).2) ht (fun x h => by simp at h; rw [h]; exact hk) (fun _ h => h)
        refine rest _ (gb.sv sv (liveB_same (st := st) (fun r hr => ?_) rfl gb.live)) sv
        show ∃ r', (detach c st.m).effs b = some r' ∧ _
        unfold detach
        by_cases hbc : b = c
        · subst hbc; rw [hr]; exact ⟨{ r with parent := none }, by simp [oset], rfl, rfl⟩
        · cases hc : st.m.effs c with
          | none => exact ⟨r, hr, rfl, rfl⟩
          | some re => exact ⟨r, by simp [oset, hbc, hr], rfl, rfl⟩
      · rename_i hk
        simp only [all_seqE, all_perform]
        exact ⟨⟨gb, (hj' c (by simp)).resolve_left hk⟩, fun s ⟨_, _, _, h1, h2, h3⟩ => ⟨fun h => absurd h3 h, fun _ => rest s h1 h2⟩⟩
  | destroy e =>
    have hj' : Below g st b e := hj'
    have hne : b ≠ e := Nat.ne_of_lt (hj'.lt ht)
    rw [step_destroy]; split
    · obtain ⟨h1, h2, h3⟩ := clr e { st with m := clearKids e st.m, dying := fset st.dying e true } rfl
        (fun a h => by simp only [fset]; split <;> simp_all) (by simp [fset, hne]) hj'.chain
      obtain ⟨_, bs1, pre1, _⟩ := hb.clear hg e [] (st1 := { st with m := clearKids e st.m, dying := fset st.dying e true }) rfl (by simp) hb.err
      simp only [all_seqE, all_perform, all_done]
      refine ⟨⟨h1, h3⟩, fun s ⟨_, p1, _, h4, h5, h6⟩ => ⟨fun h => absurd h6 h, fun _ => ?_⟩⟩
      have sv1 := h2.trans h5
      have bs2 := Sm.bs p1 bs1 h6
      refine ⟨⟨h4, hj'.sv sv1⟩, fun s' ⟨_, p2, _, h7, h8, h9⟩ => ⟨fun h => absurd h9 h, fun _ => ?_⟩⟩
      have bs3 := Sm.bs p2 bs2 h9
      have sv2 : Sv g st (s'.up (markDead e)) := (sv1.trans h8).trans (Sv.of_em (markDead_em hg bs3.good e) bs3.ti (fun _ h => by cases h) (fun _ h => h))
      refine ⟨gb.sv sv2 (liveB_same (st := s') (fun r hr => ?_) rfl h7.live), sv2, h9⟩
      show ∃ r', (markDead e s'.m).effs b = some r' ∧ _
      obtain ⟨r1, q1, q2, q3⟩ := unlink_rec s'.m e b r hr
      unfold markDead kill
      cases he : (unlink e s'.m).effs e with
      | none => exact ⟨r1, q1, q2, q3⟩
      | some re => exact ⟨r1, by simp [oset, hne, q1], q2, q3⟩
    · exact ⟨gb, r0, hb.err⟩
  | _ => cases hj'

theorem below_ok (b : Nat) {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) (hj : BJ g b t st) : BK g b t st s :=
  hoare_add2 (step_ok hg) (step_below hg b) h ⟨hb, hp⟩ hj

/-- **A live boundary that is able to handle errors handles the exception** (req
  reactivity.error.effect-boundary): BoundaryHandleError ends normally, even if teardowns of the content throw,
  and queues the boundary task for `x`. So InvokeErrorBoundary ends there, and the exception goes no further
  (`effect_boundary`). -/
theorem handled {st s : BS V X R} {b : Nat} {x : Err X} (h : run g (.handle b x) st = some s) (hb : Bs g st) (gb : GoodB g st b) :
    s.err = none ∧ GoodB g s b ∧ ∃ ts, s.tasks = ts ++ [(b, x)] := by
  have k := below_ok hg b h hb trivial ⟨gb, .here, gb.live, gb.ran⟩
  have he : s.err = none := by
    cases he : s.err with
    | none => rfl
    | some y => have := k.2.2 (by rw [he]; simp); rw [gb.able] at this; cases this
  refine ⟨he, k.1, ?_⟩
  rw [run_eq, step_handle] at h
  dsimp only at h
  have : (match st.m.effs b with | some r => (g.handler r.t).able | none => false) = true := gb.able
  rw [ite_eq_left (by exact this), interp_seqE, seqO_some] at h
  rcases h with ⟨_, h1⟩ | ⟨a, _, _, h1⟩
  · exact absurd he h1
  · cases h1; exact ⟨a.tasks, rfl⟩

/-! ### Every teardown of a destruction -/

/-- Since the log `l0`, the teardown of `a` has been called. -/
def Torn (l0 l1 : List (BE X)) (a : Nat) : Prop := ∃ l, l1 = l0 ++ l ∧ .td a ∈ l

omit [Inhabited V] [DecidableEq V] hg in
theorem Torn.pre {l0 l1 l2 : List (BE X)} {a : Nat} (h : Torn l0 l1 a) (k : ∃ l, l2 = l1 ++ l) : Torn l0 l2 a := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := k
  exact ⟨l ++ l', by rw [h3, h1, List.append_assoc], List.mem_append_left _ h2⟩

omit [Inhabited V] [DecidableEq V] hg in
theorem Torn.post {l0 l1 l2 : List (BE X)} {a : Nat} (h : Torn l1 l2 a) (k : ∃ l, l1 = l0 ++ l) : Torn l0 l2 a := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := k
  exact ⟨l' ++ l, by rw [h1, h3, List.append_assoc], List.mem_append_right _ h2⟩

/-- What the tasks of a destruction do to the records: a teardown disappears only by being called, an effect
  that they destroy has no teardown and no children left, and lists of children only lose elements. -/
structure Dz (a : MS V X R) (la : List (BE X)) (b : MS V X R) (lb : List (BE X)) : Prop where
  log : ∃ l, lb = la ++ l
  rc : ∀ e r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.t = r.t ∧ (r.dead = true → r'.dead = true) ∧
    (r'.td = r.td ∨ (r'.td = none ∧ Torn la lb e)) ∧ (∀ c ∈ r'.kids, c ∈ r.kids) ∧
    (r.dead = false → r'.dead = true → r'.td = none ∧ r'.kids = [])

/-- Every child of an effect outside `K` is still its child, or is destroyed, or is a root effect. -/
def Kp (g : BG V X R) (K : Nat → Prop) (a b : MS V X R) : Prop :=
  ∀ e r c, ¬ K e → a.effs e = some r → c ∈ r.kids → kindOf g a c ≠ some .root → (∃ r', b.effs e = some r' ∧ c ∈ r'.kids) ∨ b.dead c = true

omit [Inhabited V] [DecidableEq V] hg in
theorem Dz.refl (a : MS V X R) (la : List (BE X)) : Dz a la a la :=
  ⟨⟨[], by simp⟩, fun _ r h => ⟨r, h, rfl, id, .inl rfl, fun _ h => h, fun h h' => absurd h' (by simp [h])⟩⟩

omit [Inhabited V] [DecidableEq V] hg in
theorem Dz.trans {a b c : MS V X R} {la lb lc : List (BE X)} (h : Dz a la b lb) (k : Dz b lb c lc) : Dz a la c lc := by
  refine ⟨?_, fun e r hr => ?_⟩
  · obtain ⟨l, h1⟩ := h.log; obtain ⟨l', h2⟩ := k.log
    exact ⟨l ++ l', by rw [h2, h1, List.append_assoc]⟩
  · obtain ⟨r1, h1, h2, h3, h4, h5, h6⟩ := h.rc e r hr
    obtain ⟨r2, k1, k2, k3, k4, k5, k6⟩ := k.rc e r1 h1
    refine ⟨r2, k1, k2.trans h2, fun h => k3 (h3 h), ?_, fun c hc => h5 c (k5 c hc), fun hd hd2 => ?_⟩
    · rcases k4 with k4 | ⟨k4, k7⟩
      · rcases h4 with h4 | ⟨h4, h7⟩
        · exact .inl (k4.trans h4)
        · exact .inr ⟨k4.trans h4, h7.pre k.log⟩
      · exact .inr ⟨k4, k7.post h.log⟩
    · cases hd1 : r1.dead with
      | false => exact k6 hd1 hd2
      | true =>
        obtain ⟨h7, h8⟩ := h6 hd hd1
        refine ⟨?_, ?_⟩
        · rcases k4 with k4 | ⟨k4, _⟩
          · exact k4.trans h7
          · exact k4
        · rw [h8] at k5; cases hk : r2.kids with
          | nil => rfl
          | cons c cs => rw [hk] at k5; exact absurd (k5 c (by simp)) (by simp)

omit [Inhabited V] [DecidableEq V] hg in
theorem Dz.kind {a b : MS V X R} {la lb : List (BE X)} (h : Dz a la b lb) {e : Nat} (he : (a.effs e).isSome = true) : kindOf g b e = kindOf g a e := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨r', h1, h2, _⟩ := h.rc e r hr
  unfold kindOf; rw [h1, hr]; simp [h2]

omit [Inhabited V] [DecidableEq V] hg in
theorem Dz.dead {a b : MS V X R} {la lb : List (BE X)} (h : Dz a la b lb) {e : Nat} (he : a.dead e = true) : b.dead e = true := by
  unfold MS.dead at he ⊢
  cases hr : a.effs e with
  | none => rw [hr] at he; cases he
  | some r => rw [hr] at he; obtain ⟨r', h1, _, h3, _⟩ := h.rc e r hr; rw [h1]; exact h3 he

omit [Inhabited V] [DecidableEq V] hg in
theorem Kp.trans {K : Nat → Prop} {a b c : MS V X R} {lb lc : List (BE X)} {la : List (BE X)} (ht : TI g a) (hz : Dz a la b lb) (h : Kp g K a b) (hz' : Dz b lb c lc) (k : Kp g K b c) : Kp g K a c := by
  intro e r x hK hr hx hk
  rcases h e r x hK hr hx hk with ⟨r', h1, h2⟩ | h1
  · obtain ⟨rc, h3, _⟩ := ht.kid e r x hr hx
    exact k e r' x hK h1 h2 (by rw [hz.kind (by simp [h3])]; exact hk)
  · exact .inr (hz'.dead h1)

omit [Inhabited V] [DecidableEq V] hg in
theorem Kp.refl (K : Nat → Prop) (a : MS V X R) : Kp g K a a := fun _ r _ _ hr hc _ => .inl ⟨r, hr, hc⟩

/-- What the tasks of a destruction require (`DJ`) and guarantee (`DK`). -/
def DJ (g : BG V X R) (t : T V X) (st : BS V X R) : Prop := match t with
  | .kids cs => ∀ c ∈ cs, (st.m.effs c).isSome = true
  | .destroy _ | .tear _ | .invoke _ _ | .up _ _ => True
  | .handle a _ => liveB g st a = true ∧ ranB st.m a = true
  | _ => False

@[inherit_doc DJ] def DK (g : BG V X R) (t : T V X) (st s : BS V X R) : Prop :=
  Dz st.m st.log s.m s.log ∧ (s.err = none → Kp g (fun _ => False) st.m s.m) ∧ match t with
  | .kids cs => s.err = none → ∀ c ∈ cs, kindOf g st.m c ≠ some .root → s.m.dead c = true
  | .destroy c => s.err = none → (st.m.effs c).isSome = true → s.m.dead c = true
  | .handle _ _ => s.err ≠ none → s.m = st.m
  | .tear e => s.err = none → ∀ r, s.m.effs e = some r → r.td = none
  | _ => True

omit [Inhabited V] [DecidableEq V] hg in
theorem clearKids_dz (e : Nat) (m : MS V X R) (l l' : List (BE X)) : Dz m l (clearKids e m) (l ++ l') ∧ Kp g (fun a => a = e) m (clearKids e m) := by
  refine ⟨⟨⟨l', rfl⟩, fun a r hr => ?_⟩, fun a r c hK hr hc _ => .inl ?_⟩
  · unfold clearKids
    by_cases ha : a = e
    · subst ha; rw [hr]; exact ⟨{ r with kids := [] }, by simp [oset], rfl, id, .inl rfl, fun _ h => (nomatch h), fun h h' => absurd h' (by simp [h])⟩
    · refine ⟨r, ?_, rfl, id, .inl rfl, fun _ h => h, fun h h' => absurd h' (by simp [h])⟩
      split
      · simp [oset, ha, hr]
      · exact hr
  · refine ⟨r, ?_, hc⟩
    unfold clearKids; split
    · simp [oset, show a ≠ e from hK, hr]
    · exact hr

/-- The children of `e` are all destroyed: nothing is lost with the list of its children. -/
theorem Kp.clear {st : BS V X R} (hb : Bs g st) (e : Nat) {l lc : List (BE X)} {c : MS V X R} (hz : Dz (clearKids e st.m) l c lc)
    (h : Kp g (fun _ => False) (clearKids e st.m) c) (hd : ∀ x ∈ kidsOf st.m e, kindOf g (clearKids e st.m) x ≠ some .root → c.dead x = true) :
    Kp g (fun _ => False) st.m c := by
  intro a r x _ hr hx hk
  obtain ⟨rc, h3, _⟩ := hb.ti.kid a r x hr hx
  have hk' : kindOf g (clearKids e st.m) x ≠ some .root := by
    rw [((clearKids_dz (g := g) e st.m [] []).1).kind (by simp [h3])]; exact hk
  by_cases ha : a = e
  · subst ha; exact .inr (hd x (by unfold kidsOf; rw [hr]; exact hx) hk')
  · rcases (clearKids_dz (g := g) e st.m [] []).2 a r x ha hr hx hk with ⟨r', h1, h2⟩ | h1
    · exact h a r' x id h1 h2 hk'
    · exact .inr (hz.dead h1)

theorem step_destr (t : T V X) (st : BS V X R) (hj : Bs g st ∧ Pre t st) (hj' : DJ g t st) :
    (stepB g t st).All (DJ g) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ DK g t st s) (DK g t st) := by
  obtain ⟨hb, hp⟩ := hj
  have ht := hb.ti
  have z0 : Dz st.m st.log st.m st.log := .refl _ _
  have k0 : Kp g (fun _ => False) st.m st.m := .refl _ _
  have zl : ∀ l, Dz st.m st.log st.m (st.log ++ l) := fun l => ⟨⟨l, rfl⟩, fun _ r h => ⟨r, h, rfl, id, .inl rfl, fun _ h => h, fun h h' => absurd h' (by simp [h])⟩⟩
  have kl : ∀ e, ∀ c ∈ kidsOf st.m e, ((clearKids e st.m).effs c).isSome = true := by
    intro e c hc
    unfold kidsOf at hc
    cases he : st.m.effs e with
    | none => rw [he] at hc; cases hc
    | some re =>
      rw [he] at hc; obtain ⟨rc, h1, _⟩ := ht.kid e re c he hc
      obtain ⟨r', h2, _⟩ := ((clearKids_dz (g := g) e st.m [] []).1).rc c rc h1
      simp [h2]
  cases t with
  | invoke x a =>
    rw [step_invoke]
    have : ∀ a, Pr.All (DJ g) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ DK g t st s) (DK g (.invoke x a) st) (perform (.up x a) st) :=
      fun a => ⟨trivial, fun s ⟨_, _, _, h⟩ => ⟨h.1, h.2.1, trivial⟩⟩
    split
    · exact this _
    · split
      · exact ⟨z0, fun _ => k0, trivial⟩
      · exact this _
  | up x a =>
    rw [step_up]; split
    · exact ⟨z0, fun _ => k0, trivial⟩
    · split
      · rename_i hl
        split
        · rename_i hr
          simp only [all_bind, all_perform]
          refine ⟨⟨hl, hr⟩, fun s ⟨_, p1, _, h1, h2, h3⟩ => ?_⟩
          split
          · exact ⟨h1, h2, trivial⟩
          · rename_i y he
            have hm : s.m = st.m := h3 (by rw [he]; simp)
            refine ⟨trivial, fun s' ⟨_, p2, _, h4, h5, _⟩ => ⟨h1.trans h4, fun he' => ?_, trivial⟩⟩
            have := h5 he'
            show Kp g _ st.m s'.m
            rw [← hm]; exact this
        · exact ⟨z0, fun _ => k0, trivial⟩
      · exact ⟨trivial, fun s ⟨_, _, _, h⟩ => ⟨h.1, h.2.1, trivial⟩⟩
  | handle b x =>
    rw [step_handle]; dsimp only
    by_cases ha : ableB g st.m b = true
    · have : (match st.m.effs b with | some r => (g.handler r.t).able | none => false) = true := ha
      rw [ite_eq_left (by exact this)]
      obtain ⟨_, _, _, h4⟩ := hb.clear hg b [.pass b x] (st1 := (st.emit (.pass b x)).up (clearKids b)) rfl rfl hb.err
      have z1 := (clearKids_dz (g := g) b st.m st.log [.pass b x]).1
      simp only [all_seqE, all_perform, all_done]
      refine ⟨kl b, fun s ⟨hrun, _, hpre, h1, h2, h3⟩ => ⟨fun he => ?_, fun he => ?_⟩⟩
      · -- a boundary that is able to handle errors does not fail
        have gb : GoodB g st b := ⟨hj'.1, hj'.2, ha⟩
        have sv : Sv g st ((st.emit (.pass b x)).up (clearKids b)) := Sv.of_em (clearKids_em hg hb.good b) ht (fun _ h => nomatch h) (fun _ h => h)
        have gb1 : GoodB g ((st.emit (.pass b x)).up (clearKids b)) b := gb.sv sv (liveB_same (st := st) (fun r hr => by
          show ∃ r', (clearKids b st.m).effs b = some r' ∧ _
          unfold clearKids; rw [hr]; exact ⟨{ r with kids := [] }, by simp [oset], rfl, rfl⟩) rfl gb.live)
        have := below_ok hg b hrun hpre.1 hpre.2 ⟨gb1, fun c hc => (kids_below ht .here hc).imp (fun h => (sv.kind c).trans h) (fun h => h.sv sv)⟩
        exact absurd this.2.2 he
      · refine ⟨z1.trans h1, fun _ => ?_, fun h => absurd he h⟩
        exact Kp.clear hg hb b h1 (h2 he) (h3 he)
    · have : ¬ (match st.m.effs b with | some r => (g.handler r.t).able | none => false) = true := ha
      rw [ite_eq_right (by exact this)]
      exact ⟨zl _, fun h => (nomatch h), fun _ => rfl⟩
  | tear e =>
    rw [step_tear]; split
    · rename_i hn; exact ⟨z0, fun _ => k0, fun _ r hr => by rw [hn] at hr; cases hr⟩
    · rename_i r hr
      dsimp only; split
      · rename_i htd
        have form : ∃ r', r'.t = r.t ∧ r'.dead = r.dead ∧ r'.kids = r.kids ∧ r'.td = none ∧ (teardownE g.mg e st.m).effs = oset st.m.effs e r' := by
          rcases Pkg07Reactivity03.teardownE_form g.mg e st.m with ⟨_, h⟩ | ⟨r', h1, _, h2⟩
          · rw [h r hr] at htd; cases htd
          · rw [hr] at h1; cases h1; exact ⟨{ r with td := none }, rfl, rfl, rfl, rfl, h2.effs⟩
        obtain ⟨r', f1, f2, f3, f4, f5⟩ := form
        have z1 : Dz st.m st.log (teardownE g.mg e st.m) (st.log ++ [.td e]) := by
          refine ⟨⟨_, rfl⟩, fun a q hq => ?_⟩
          by_cases ha : a = e
          · subst ha; rw [hr] at hq; cases hq
            exact ⟨r', by simp [f5, oset], f1, fun h => f2.trans h, .inr ⟨f4, [.td a], rfl, by simp⟩, fun c hc => f3 ▸ hc, fun h h' => absurd h' (by simp [f2, h])⟩
          · exact ⟨q, by simp [f5, oset, ha, hq], rfl, id, .inl rfl, fun _ h => h, fun h h' => absurd h' (by simp [h])⟩
        have k1 : Kp g (fun _ => False) st.m (teardownE g.mg e st.m) := by
          intro a q c _ hq hc _
          by_cases ha : a = e
          · subst ha; rw [hr] at hq; cases hq; exact .inl ⟨r', by simp [f5, oset], f3 ▸ hc⟩
          · exact .inl ⟨q, by simp [f5, oset, ha, hq], hc⟩
        split
        · refine ⟨trivial, fun s ⟨_, _, _, h1, h2, _⟩ => ⟨z1.trans h1, fun he => k1.trans ht z1 h1 (h2 he), fun _ q hq => ?_⟩⟩
          obtain ⟨q', q1, _, _, q2, _⟩ := h1.rc e r' (by show (teardownE g.mg e st.m).effs e = _; simp [f5, oset])
          rw [hq] at q1; cases q1
          rcases q2 with q2 | q2
          · exact q2.trans f4
          · exact q2.1
        · refine ⟨z1, fun _ => k1, fun _ q hq => ?_⟩
          have hq : (teardownE g.mg e st.m).effs e = some q := hq
          rw [f5] at hq; simp [oset] at hq; subst hq; exact f4
      · rename_i htd
        exact ⟨z0, fun _ => k0, fun _ q hq => by rw [hr] at hq; cases hq; simpa using htd⟩
  | kids cs =>
    rw [step_kids]; cases cs with
    | nil => exact ⟨z0, fun _ => k0, fun _ c hc => by cases hc⟩
    | cons c cs =>
      have hcs : ∀ c' ∈ cs, (st.m.effs c').isSome = true := fun c' h => hj' c' (by simp [h])
      have hc0 : (st.m.effs c).isSome = true := hj' c (by simp)
      have rest : ∀ s, Dz st.m st.log s.m s.log → Kp g (fun _ => False) st.m s.m → (kindOf g st.m c ≠ some .root → s.m.dead c = true) →
          Pr.All (DJ g) (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ DK g t st s) (DK g (.kids (c :: cs)) st) (perform (.kids cs) s) := by
        intro s h1 h2 h3
        have ex : ∀ c' ∈ cs, (s.m.effs c').isSome = true := fun c' h => by
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hcs c' h)
          obtain ⟨r', h4, _⟩ := h1.rc c' r hr; simp [h4]
        refine ⟨ex, fun s' ⟨_, _, _, h4, h5, h6⟩ => ⟨h1.trans h4, fun he => h2.trans ht h1 h4 (h5 he), fun he c' hc' hk => ?_⟩⟩
        rcases List.mem_cons.mp hc' with h | h
        · subst h; exact h4.dead (h3 hk)
        · exact h6 he c' h (by rw [h1.kind (hcs c' h)]; exact hk)
      dsimp only; split
      · rename_i hk
        have key : ∀ a r, st.m.effs a = some r → ∃ r', (detach c st.m).effs a = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead ∧ r'.td = r.td ∧ r'.kids = r.kids := by
          intro a r hr
          unfold detach
          by_cases ha : a = c
          · subst ha; rw [hr]; exact ⟨{ r with parent := none }, by simp [oset], rfl, rfl, rfl, rfl⟩
          · refine ⟨r, ?_, rfl, rfl, rfl, rfl⟩
            split
            · simp [oset, ha, hr]
            · exact hr
        refine rest (st.up (detach c)) ⟨⟨[], by simp [BS.up]⟩, fun a r hr => ?_⟩ (fun a r x _ hr hx _ => ?_) (fun h => absurd hk h)
        · obtain ⟨r', h1, h2, h3, h4, h5⟩ := key a r hr
          exact ⟨r', h1, h2, fun h => h3.trans h, .inl h4, fun x hx => h5 ▸ hx, fun h h' => absurd h' (by simp [h3, h])⟩
        · obtain ⟨r', h1, _, _, _, h5⟩ := key a r hr
          exact .inl ⟨r', h1, h5 ▸ hx⟩
      · simp only [all_seqE, all_perform]
        exact ⟨trivial, fun s ⟨hrun, _, hpre, h1, h2, h3⟩ => ⟨fun h => ⟨h1, fun h' => absurd h' h, fun h' => absurd h' h⟩, fun he => rest s h1 (h2 he) (fun _ => h3 he hc0)⟩⟩
  | destroy e =>
    rw [step_destroy]; split
    · rename_i hl
      have z1 := (clearKids_dz (g := g) e st.m st.log []).1
      rw [List.append_nil] at z1
      obtain ⟨_, bs1, pre1, _⟩ := hb.clear hg e [] (st1 := { st with m := clearKids e st.m, dying := fset st.dying e true }) rfl (by simp) hb.err
      simp only [all_seqE, all_perform, all_done]
      refine ⟨kl e, fun s ⟨_, p1, _, h1, h2, h3⟩ => ⟨fun he => ⟨z1.trans h1, fun h => absurd h he, fun h => absurd h he⟩, fun he => ?_⟩⟩
      have z2 := z1.trans h1
      have k2 := Kp.clear hg hb e h1 (h2 he) (h3 he)
      have bs2 := Sm.bs p1 bs1 he
      refine ⟨trivial, fun s' ⟨_, p2, _, h4, h5, h6⟩ => ⟨fun he' => ⟨z2.trans h4, fun h => absurd h he', fun h => absurd h he'⟩, fun he' => ?_⟩⟩
      have z3 := z2.trans h4
      have k3 := k2.trans ht z2 h4 (h5 he')
      obtain ⟨re, hre, _⟩ := live_some hl
      -- the record of `e` at the end: no teardown and no child
      obtain ⟨r1, e1, _, _, _, e2, _⟩ := (h1.trans h4).rc e { re with kids := [] } (by show (clearKids e st.m).effs e = _; unfold clearKids; rw [hre]; simp [oset])
      have e3 : r1.kids = [] := by
        cases hk : r1.kids with
        | nil => rfl
        | cons c cs => rw [hk] at e2; exact absurd (e2 c (by simp)) (by simp)
      have e4 : r1.td = none := h6 he' r1 e1
      have form : ∀ a r, s'.m.effs a = some r → ∃ r', (markDead e s'.m).effs a = some r' ∧ r'.t = r.t ∧ r'.td = r.td ∧ (r.dead = true → r'.dead = true) ∧
          (a ≠ e → r'.dead = r.dead) ∧ (∀ c ∈ r'.kids, c ∈ r.kids) ∧ (∀ c ∈ r.kids, c ≠ e → c ∈ r'.kids) := by
        intro a r hr
        obtain ⟨r', q1, q2, q3, q4, q5, q6⟩ := unlink_full s'.m e a r hr
        unfold markDead kill
        cases he : (unlink e s'.m).effs e with
        | none => exact ⟨r', q1, q2, q4, fun h => q3.trans h, fun _ => q3, q5, q6⟩
        | some re =>
          by_cases ha : a = e
          · subst ha; rw [q1] at he; cases he
            exact ⟨{ r' with dead := true }, by simp [oset], q2, q4, fun _ => rfl, fun h => absurd rfl h, q5, q6⟩
          · exact ⟨r', by simp [oset, ha, q1], q2, q4, fun h => q3.trans h, fun _ => q3, q5, q6⟩
      have hde : (markDead e s'.m).dead e = true := by
        obtain ⟨r', q1, _⟩ := unlink_full s'.m e e r1 e1
        unfold markDead kill MS.dead; rw [q1]; simp [oset]
      have z4 : Dz s'.m s'.log (markDead e s'.m) s'.log := by
        refine ⟨⟨[], by simp⟩, fun a r hr => ?_⟩
        obtain ⟨r', q1, q2, q3, q4, q5, q6, _⟩ := form a r hr
        refine ⟨r', q1, q2, q4, .inl q3, q6, fun h h' => ?_⟩
        by_cases ha : a = e
        · subst ha; rw [e1] at hr; cases hr
          refine ⟨q3.trans e4, ?_⟩
          rw [e3] at q6; cases hk : r'.kids with
          | nil => rfl
          | cons c cs => rw [hk] at q6; exact absurd (q6 c (by simp)) (by simp)
        · rw [q5 ha, h] at h'; cases h'
      have k4 : Kp g (fun _ => False) s'.m (markDead e s'.m) := by
        intro a r c _ hr hc _
        obtain ⟨r', q1, _, _, _, _, _, q7⟩ := form a r hr
        by_cases hce : c = e
        · subst hce; exact .inr hde
        · exact .inl ⟨r', q1, q7 c hc hce⟩
      exact ⟨z3.trans z4, fun _ => k3.trans ht z3 z4 k4, fun _ _ => hde⟩
    · rename_i hl
      refine ⟨z0, fun _ => k0, fun _ h => ?_⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
      unfold MS.live at hl; rw [hr] at hl; unfold MS.dead; rw [hr]; simpa using hl
  | _ => cases hj'

theorem destr_ok {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) (hj : DJ g t st) : DK g t st s :=
  hoare_add2 (step_ok hg) (step_destr hg) h ⟨hb, hp⟩ hj

/-- `x` is `e` or a live effect below it that is destroyed with it: no effect root is on the way (step 2.b of
  sec-destroyeffectchildren). -/
inductive Sub (g : BG V X R) (m : MS V X R) (e : Nat) : Nat → Prop
  | refl : Sub g m e e
  | kid {p x : Nat} : Sub g m e p → x ∈ kidsOf m p → kindOf g m x ≠ some .root → m.live x = true → Sub g m e x

omit hg in
/-- The whole subtree of a destroyed effect is destroyed, and every teardown in it has been called. -/
theorem sub_torn {st s : BS V X R} (hz : Dz st.m st.log s.m s.log) (hk : Kp g (fun _ => False) st.m s.m) {e x : Nat}
    (he : st.m.live e = true) (hd : s.m.dead e = true) (h : Sub g st.m e x) :
    s.m.dead x = true ∧ ∀ r, st.m.effs x = some r → r.td.isSome = true → Torn st.log s.log x := by
  -- a live effect that is destroyed has no child left
  have fin : ∀ y, s.m.dead y = true → ∀ r, st.m.effs y = some r → r.dead = false → ∃ r', s.m.effs y = some r' ∧ r'.kids = [] ∧ r'.td = none ∧
      (r'.td = r.td ∨ (r'.td = none ∧ Torn st.log s.log y)) := by
    intro y hy r hr hrd
    obtain ⟨r', h1, _, _, h2, _, h3⟩ := hz.rc y r hr
    unfold MS.dead at hy; rw [h1] at hy
    exact ⟨r', h1, (h3 hrd hy).2, (h3 hrd hy).1, h2⟩
  have all : s.m.dead x = true ∧ st.m.live x = true := by
    induction h with
    | refl => exact ⟨hd, he⟩
    | @kid p x _ hx hn hl ih =>
      obtain ⟨r, hr, hrd⟩ := live_some ih.2
      obtain ⟨r', h1, h2, _⟩ := fin p ih.1 r hr hrd
      refine ⟨?_, hl⟩
      unfold kidsOf at hx; rw [hr] at hx
      rcases hk p r x id hr hx hn with ⟨q, h3, h4⟩ | h3
      · rw [h1] at h3; cases h3; rw [h2] at h4; cases h4
      · exact h3
  refine ⟨all.1, fun r hr ht => ?_⟩
  obtain ⟨r0, hr0, hrd⟩ := live_some all.2
  rw [hr] at hr0; cases hr0
  obtain ⟨r', _, _, h2, h3⟩ := fin x all.1 r hr hrd
  rcases h3 with h3 | h3
  · rw [← h3, h2] at ht; cases ht
  · exact h3.2

/-- **req reactivity.error.teardown** (second sentence). If the destruction of a live effect `e` ends normally,
  that is, if every exception of a teardown in it was handled by an error boundary or there was none, then
  every live effect of its subtree is destroyed and every teardown of the subtree has been called. (An
  exception that is not handled ends the destruction with it, `teardown_no_boundary`.) -/
theorem teardowns_run {st s : BS V X R} {e : Nat} (h : run g (.destroy e) st = some s) (hb : Bs g st) (hl : st.m.live e = true)
    (he : s.err = none) {x : Nat} (hx : Sub g st.m e x) :
    s.m.dead x = true ∧ ∀ r, st.m.effs x = some r → r.td.isSome = true → Torn st.log s.log x := by
  obtain ⟨h1, h2, h3⟩ := destr_ok hg h hb trivial trivial
  exact sub_torn h1 (h2 he) hl (h3 he (live_isSome hl)) hx

/-- The same for the destruction of the children of an effect that re-runs or of the content of a boundary
  (sec-destroyeffectchildren). -/
theorem teardowns_run_kids {st s : BS V X R} {cs : List Nat} (h : run g (.kids cs) st = some s) (hb : Bs g st)
    (hp : ∀ c ∈ cs, c < st.m.next ∧ Un st.m c) (he : s.err = none) {c x : Nat} (hc : c ∈ cs) (hk : kindOf g st.m c ≠ some .root)
    (hi : ∀ c ∈ cs, (st.m.effs c).isSome = true) (hl : st.m.live c = true) (hx : Sub g st.m c x) :
    s.m.dead x = true ∧ ∀ r, st.m.effs x = some r → r.td.isSome = true → Torn st.log s.log x := by
  obtain ⟨h1, h2, h3⟩ := destr_ok hg h hb hp hi
  exact sub_torn h1 (h2 he) hl (h3 he c hc hk) hx

/-- With a boundary above the effect that is able to handle errors, every exception of a teardown is handled,
  whatever the boundaries in between do: the destruction ends normally, so all its teardowns run. -/
theorem destroy_in_boundary {st s : BS V X R} {b e : Nat} (h : run g (.destroy e) st = some s) (hb : Bs g st) (gb : GoodB g st b)
    (hbe : Below g st b e) (hl : st.m.live e = true) :
    s.err = none ∧ ∀ x, Sub g st.m e x → s.m.dead x = true ∧ ∀ r, st.m.effs x = some r → r.td.isSome = true → Torn st.log s.log x := by
  have he : s.err = none := (below_ok hg b h hb trivial ⟨gb, hbe⟩).2.2
  exact ⟨he, fun x hx => teardowns_run hg h hb hl he hx⟩

end SvelteReactivity.Pkg07Reactivity04
