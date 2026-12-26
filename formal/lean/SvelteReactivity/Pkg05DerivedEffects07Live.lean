/-
  Annex D.1, package 05-derived-effects-07: a flush that ends normally leaves nothing to do, and after every other
  change a flush is in the queue of microtasks (`go_live`, `reach_live`).
-/
import SvelteReactivity.Pkg05DerivedEffects07Fresh

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- The recorded reads of the current run are up to date. -/
def AccOk (st : St) : Prop := ∀ p ∈ st.acc, Fresh st p

/-- No flush has thrown, and nothing has changed. -/
def Calm (st st' : St) : Prop := st'.bad = false ∧ st'.wc = st.wc

/-- What the operations give, besides `L`. -/
def Sp : Task → St → Res → Prop
  | .exec c _, st, r | .get c _, st, r => (Calm st r.1 → AccOk st → AccOk r.1) ∧ (c.tracks = false → r.1.acc = st.acc)
  | .update _ d, st, r => r.1.acc = st.acc ∧ (∀ x, r.2 = .error x → r.1.bad = true) ∧
      (∀ o, r.2 = .ok o → Calm st r.1 → Fresh r.1 (r.1.dp d)) ∧
      (Fresh st (st.dp d) → r.1.bad = true ∨ r = (st, .ok .unit))
  | .check _ ps, st, r => r.1.acc = st.acc ∧ (∀ x, r.2 = .error x → r.1.bad = true) ∧
      (∀ o, r.2 = .ok o → o = .dirty true ∨ (o = .dirty false ∧ (Calm st r.1 → ∀ p ∈ ps, Fresh r.1 p))) ∧
      ((∀ p ∈ ps, Fresh st p) → r.1.bad = true ∨ r = (st, .ok (.dirty false)))
  | .runE _ e, st, r => r.1.acc = st.acc ∧ (∀ o, r.2 = .ok o → Calm st r.1 → e < st.ne → EffOk r.1 e)
  | .runF _ e, st, r => r.1.acc = st.acc ∧ (Calm st r.1 → e < st.ne → EffOk r.1 e)
  | .visit u es, st, r => r.1.acc = st.acc ∧ (∀ o, r.2 = .ok o → Calm st r.1 → ∀ e ∈ es, e < st.ne →
      decide ((st.effs e).kind = .user) = u → EffOk r.1 e)
  | .loop, st, r => r.1.acc = st.acc ∧ (∀ o, r.2 = .ok o → r.1.bad = false → Settled r.1)
  | .flush _, st, r => r.1.acc = st.acc ∧ (r.1.bad = false → Settled r.1) ∧ (∀ x, r.2 = .error x → r.1.bad = true)
  | _, st, r => r.1.acc = st.acc

theorem Calm.split {a b c : St} (h : L a b) (h' : L b c) (hc : Calm a c) : Calm a b ∧ Calm b c := by
  have h1 := h.wc
  have h2 := h'.wc
  have h3 := hc.2
  exact ⟨⟨not_bad h'.bad hc.1, by omega⟩, hc.1, by omega⟩

theorem AccOk.step {st st' : St} (h : L st st') (hc : Calm st st') (ha : st'.acc = st.acc) (ho : AccOk st) :
    AccOk st' := fun p hp => h.fresh hc.1 hc.2 p (ho p (ha ▸ hp))

/-- The end of an update of derived `d`, which was not up to date. -/
theorem L.close {st s2 s4 : St} {d : Nat} (h : L (push d st) s2) (hd : d ∉ st.evals)
    (hf : Calm st s2 → ¬ Fresh st (st.dp d)) (h1 : s4.bad = s2.bad) (h2 : s4.evals = st.evals) (h3 : s4.nd = s2.nd)
    (h4 : s4.ne = s2.ne) (h5 : s4.effs = s2.effs) (h6 : s4.jobs = s2.jobs) (h7 : s4.wc = s2.wc) (h8 : s4.armed = s2.armed)
    (h9 : ∀ s, s ≠ .der d → s4.ver s = s2.ver s) (h10 : ∀ k, k ≠ d → s4.ders k = s2.ders k) : L st s4 := by
  have hm : ∀ p, Fresh s2 p → Fresh s4 p := fun p hp => by
    have he : s2.evals = d :: st.evals := h.evals
    exact fresh_mono (fun s hs => h9 s (hs d (by rw [he]; exact .head _)))
      (fun k _ hk => h10 k (fun hh => hk (by rw [he, hh]; exact .head _)))
      (fun k hk => by rw [h2] at hk; rw [he]; exact .tail _ hk) (Nat.le_of_eq h3.symm) hp
  refine ⟨fun hb => h1 ▸ h.bad hb, h2, h3 ▸ h.nd, h4 ▸ h.ne, fun e he => by rw [h5]; exact h.kind e he,
    fun e he => by rw [h5]; exact h.run e he, h6 ▸ h.jobs,
    h7 ▸ h.wc, fun ha hh => ?_, fun ha hn => ?_, fun k hk hl => ?_, fun hb hw p hp => ?_, fun hb hw e he => ?_⟩
  · rw [h6]; exact h.arm ha (h8 ▸ hh)
  · rw [h6]; exact h.jw ha (h7 ▸ hn)
  · have hn : k ≠ d := fun hh => hd (hh ▸ hk)
    have := h.prot k (.tail _ hk) hl
    exact ⟨(h10 k hn).trans this.1, (h9 _ (by simpa using hn)).trans this.2⟩
  · have hc : Calm st s2 := ⟨h1 ▸ hb, h7 ▸ hw⟩
    exact hm p (h.fresh hc.1 hc.2 p (fresh_push (hf hc) hp))
  · have hc : Calm st s2 := ⟨h1 ▸ hb, h7 ▸ hw⟩
    rcases h.eff hc.1 hc.2 e (h4 ▸ he) with h' | ⟨h', h''⟩
    · exact .inl (h'.of_work (by rw [h5]) hm)
    · exact .inr ⟨h', by rw [h5]; exact h''⟩

theorem l_beginD (d : Nat) (st : St) : L st (beginD d st) :=
  .same (.inl rfl) rfl (Nat.le_refl _) rfl (fun _ => ⟨rfl, rfl, .inr rfl⟩) ⟨[], (List.append_nil _).symm⟩ rfl rfl rfl
    (fun _ _ => rfl)

/-- A read that is not tracked is not recorded. -/
theorem note_acc {c : Ctx} (st : St) (s : Sig) (h : c.tracks = false) : (note c s st).acc = st.acc := by
  simp [note, St.emit, records, h]

section
variable {rec : Task → St → Res} (ih : ∀ t st, L st (rec t st).1 ∧ Sp t st (rec t st))
include ih

theorem exec_live (c : Ctx) (p : Prog) (st : St) : L st (body rec (.exec c p) st).1 ∧
    Sp (.exec c p) st (body rec (.exec c p) st) := by
  have q : ∀ (st1 : St) (p' : Prog), L st st1 →
      (Calm st st1 → AccOk st → AccOk st1) ∧ (c.tracks = false → st1.acc = st.acc) →
      L st (rec (.exec c p') st1).1 ∧ Sp (.exec c p) st (rec (.exec c p') st1) := by
    intro st1 p' h1 h2
    have a := ih (.exec c p') st1
    refine ⟨h1.trans a.1, fun hc ho => ?_, fun ht => (a.2.2 ht).trans (h2.2 ht)⟩
    have hs := Calm.split h1 a.1 hc
    exact a.2.1 hs.2 (h2.1 hs.1 ho)
  have q' : ∀ (st1 : St) (p' : Prog), L st st1 → st1.acc = st.acc →
      L st (rec (.exec c p') st1).1 ∧ Sp (.exec c p) st (rec (.exec c p') st1) :=
    fun st1 p' h1 h2 => q st1 p' h1 ⟨fun hc ho => ho.step h1 hc h2, fun _ => h2⟩
  cases p with
  | ret v => exact ⟨.refl _, fun _ h => h, fun _ => rfl⟩
  | throw x => exact ⟨.refl _, fun _ h => h, fun _ => rfl⟩
  | say p next => exact q' _ _ (l_emit _ _) rfl
  | read s k => have a := ih (.get c s) st; exact q _ _ a.1 a.2
  | write i v k =>
    simp only [body]
    split
    · split
      · split
        · exact q' _ _ (.refl _) rfl
        · exact q' _ _ (l_setSrc i v st) rfl
      · exact q' _ _ (.refl _) rfl
    · exact q' _ _ (.refl _) rfl
  | mkSrc v k => exact q' _ _ (l_newSrc c v st) rfl
  | mkDer fn k => exact q' _ _ (l_newDer c fn st) rfl
  | mkEff kind fn k => have a := ih (.mk c kind fn) st; exact q' _ _ a.1 a.2
  | stop e k =>
    simp only [body]
    split
    · have a := ih (.destroy c e) st; exact q' _ _ a.1 a.2
    · exact q' _ _ (.refl _) rfl
  | tracking k => exact q' _ _ (l_emit _ _) rfl
  | pending k =>
    simp only [body]
    split
    · split
      · exact q' _ _ (l_emit _ _) rfl
      · exact q' _ _ (l_emit _ _) rfl
    · split
      · exact q' _ _ (l_emit _ _) rfl
      · next b _ =>
        refine q _ _ ((l_note c (.cnt b) st).trans (l_emit _ _)) ⟨fun _ ho p hp => ?_, fun ht => ?_⟩
        have hm : ∀ p, Fresh st p → Fresh ((note c (.cnt b) st).emit (.pend (some (st.cval b)))) p := fun p hp =>
          fresh_mono (st := st) (st' := (note c (.cnt b) st).emit (.pend (some (st.cval b)))) (fun _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ h => h) (Nat.le_refl st.nd) hp
        have hp : p ∈ (if records c (.cnt b) st then st.acc ++ [⟨.cnt b, st.ver (.cnt b)⟩] else st.acc) := hp
        split at hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact hm p (ho p hp)
          · rw [List.mem_singleton.mp hp]; exact hm _ (fresh_ver (fun _ => nofun))
        · exact hm p (ho p hp)
        · exact note_acc st _ ht
  | call u f cl k =>
    simp only [body]
    split
    · have a := ih (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl))
      have l1 : L st (st.emit (.enter .untrack cl)) := l_emit _ _
      refine q _ _ ((l1.trans a.1).trans (l_emit _ _)) ⟨fun hc ho => ?_, fun _ => a.2.2 (by simp [Ctx.tracks, ctxU])⟩
      have a2 := a.2.1
      have h1 := a2 hc (ho.step l1 ⟨not_bad a.1.bad hc.1, rfl⟩ rfl)
      exact h1.step (l_emit _ _) ⟨hc.1, rfl⟩ rfl
    · have a := ih (.exec c (bodyOf f cl)) st
      exact q _ _ a.1 a.2
  | await k => exact ⟨l_job _ st _, fun hc ho => ho.step (l_job (.call (.fn fun _ => k)) st (st.np + 1)) hc rfl, fun _ => rfl⟩
  | micro f k => exact q' _ _ (l_job (.call f) st st.np) rfl
  | on f k => exact q' _ _ (l_on f st) rfl
  | start k =>
    refine q' _ _ (l_startWork c st) ?_
    unfold startWork; split <;> rfl
  | flushSync k => have a := ih (.flush true) st; exact q' _ _ a.1 a.2.1

theorem get_live (c : Ctx) (s : Sig) (st : St) : L st (body rec (.get c s) st).1 ∧
    Sp (.get c s) st (body rec (.get c s) st) := by
  have q : ∀ st1 : St, AccOk st1 → Fresh st1 ⟨s, st1.ver s⟩ → AccOk (note c s st1) := by
    intro st1 ho hf p hp
    have hm : ∀ p, Fresh st1 p → Fresh (note c s st1) p := fun p hp =>
      fresh_mono (st := st1) (st' := note c s st1) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h)
        (Nat.le_refl st1.nd) hp
    have hp : p ∈ (if records c s st1 then st1.acc ++ [⟨s, st1.ver s⟩] else st1.acc) := hp
    split at hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact hm p (ho p hp)
      · rw [List.mem_singleton.mp hp]; exact hm _ hf
    · exact hm p (ho p hp)
  cases s with
  | src i =>
    simp only [body]
    split
    · exact ⟨l_note _ _ _, fun _ ho => q st ho (fresh_ver (fun _ => nofun)), note_acc st _⟩
    · exact ⟨.refl _, fun _ h => h, fun _ => rfl⟩
  | der d =>
    have a := ih (.update c d) st
    obtain ⟨a1, a2, a3, -⟩ := a.2
    refine ⟨a.1.trans (l_note _ _ _), fun hc ho => ?_, fun ht => (note_acc _ _ ht).trans a1⟩
    have hc' : Calm st (rec (.update c d) st).1 := hc
    refine q _ (ho.step a.1 hc' a1) ?_
    cases hr : (rec (.update c d) st).2 with
    | ok o => exact a3 o hr hc'
    | error x => have := a2 x hr; rw [hc'.1] at this; cases this
  | cnt b => exact ⟨.refl _, fun _ h => h, fun _ => rfl⟩

theorem update_live (c : Ctx) (d : Nat) (st : St) : L st (body rec (.update c d) st).1 ∧
    Sp (.update c d) st (body rec (.update c d) st) := by
  simp only [body]
  split
  · next hd =>
    exact ⟨l_bad st, rfl, fun _ _ => rfl, fun _ h => (nomatch h), fun _ => .inl rfl⟩
  · next hd =>
    have hd : d < st.nd := by simpa using hd
    split
    · exact ⟨l_bad st, rfl, fun _ _ => rfl, fun _ h => (nomatch h), fun _ => .inl rfl⟩
    · next he =>
      -- the check of the dependencies
      have a : ∀ r : Res, r = (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
          else rec (.check c (st.ders d).deps) (push d st)) → L (push d st) r.1 ∧ r.1.acc = st.acc ∧
          (∀ x, r.2 = .error x → r.1.bad = true) ∧
          (∀ o, r.2 = .ok o → o = .dirty true ∨ (o = .dirty false ∧ (st.ders d).val.isSome = true ∧
            (Calm (push d st) r.1 → ∀ p ∈ (st.ders d).deps, Fresh r.1 p))) ∧
          (Fresh st (st.dp d) → r.1.bad = true ∨ r = (push d st, .ok (.dirty false))) := by
        intro r hr
        subst hr
        split
        · next hv =>
          refine ⟨.refl _, rfl, fun _ h => (nomatch h), fun o h => .inl (by cases h; rfl), fun hf => ?_⟩
          have := (fresh_deps hf).2.2.1
          cases hh : (st.ders d).val <;> simp [hh] at hv this
        · next hv =>
          have a := ih (.check c (st.ders d).deps) (push d st)
          obtain ⟨a1, a2, a3, a4⟩ := a.2
          refine ⟨a.1, a1, a2, fun o h => ?_, fun hf => a4 (fresh_deps hf).2.2.2⟩
          rcases a3 o h with h | ⟨h, h'⟩
          · exact .inl h
          · refine .inr ⟨h, ?_, h'⟩
            cases hh : (st.ders d).val with
            | none => simp [hh] at hv
            | some _ => rfl
      generalize (if (st.ders d).val.isNone then ((push d st, .ok (.dirty true)) : Res)
          else rec (.check c (st.ders d).deps) (push d st)) = r at a ⊢
      obtain ⟨l1, a1, a2, a3, a4⟩ := a r rfl
      -- the update ends without an evaluation
      have hpop : ∀ o, r.2 = .ok o → o ≠ .dirty true → L st (pop r.1) ∧
          Sp (.update c d) st (pop r.1, .ok .unit) := by
        intro o ho hn
        obtain ⟨hv, hf⟩ : (st.ders d).val.isSome = true ∧ (Calm (push d st) r.1 → ∀ p ∈ (st.ders d).deps, Fresh r.1 p) := by
          rcases a3 o ho with h | ⟨_, h⟩
          · exact absurd h hn
          · exact h
        have key : Fresh st (st.dp d) → r.1.bad = true ∨ r.1 = push d st := fun h => by
          rcases a4 h with h | h
          · exact .inl h
          · exact .inr (by rw [h])
        by_cases hd' : r.1 = push d st
        · have hp : pop r.1 = st := by rw [hd']; rfl
          rw [hp]
          refine ⟨.refl _, rfl, fun _ h => (nomatch h), fun _ _ hc => ?_, fun _ => .inr rfl⟩
          rw [hd'] at hf
          refine fresh_der hd he hv (fun q hq => ?_)
          exact fresh_mono (st := push d st) (st' := st) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => .tail _ h)
            (Nat.le_refl st.nd) (hf ⟨hc.1, rfl⟩ q hq)
        · have hev : r.1.evals = d :: st.evals := l1.evals
          have l2 : L st (pop r.1) := l1.close he
            (fun hc hh => by
              rcases key hh with h | h
              · rw [hc.1] at h; cases h
              · exact hd' h) rfl (by simp [pop, hev]) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
          have hpr := l1.prot d (.head _) hd
          refine ⟨l2, a1, fun _ h => (nomatch h), fun _ _ hc => ?_, fun hh => .inl ?_⟩
          · refine fresh_der (Nat.lt_of_lt_of_le hd l1.nd) ?_ ?_ (fun q hq => ?_)
            · simpa [pop, hev] using he
            · show (r.1.ders d).val.isSome = true
              rw [hpr.1]; exact hv
            · have hq : q ∈ (r.1.ders d).deps := hq
              rw [hpr.1] at hq
              exact fresh_mono (st := r.1) (st' := pop r.1) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => List.mem_of_mem_tail h)
                (Nat.le_refl r.1.nd) (hf hc q hq)
          · rcases key hh with h | h
            · exact h
            · exact absurd h hd'
      split
      · next x hx =>
        have hb := a2 x hx
        have hev : r.1.evals = d :: st.evals := l1.evals
        have l2 : L st (pop r.1) := l1.close he (fun hc => by rw [hc.1] at hb; cases hb)
          rfl (by simp [pop, hev]) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
        exact ⟨l2, a1, fun _ _ => hb, fun _ h => (nomatch h), fun _ => .inl hb⟩
      · next hx =>
        -- the evaluation
        have hn : r.1.bad = false → ¬ Fresh st (st.dp d) := by
          intro hb hh
          rcases a4 hh with h | h
          · rw [hb] at h; cases h
          · rw [h] at hx; cases hx
        unfold evalD
        have a := ih (.exec (ctxD c (r.1.ders d).owner r.1.nr) (bodyOf (r.1.ders d).fn .plain)) (beginD d r.1)
        generalize rec (.exec (ctxD c (r.1.ders d).owner r.1.nr) (bodyOf (r.1.ders d).fn .plain)) (beginD d r.1) = w at a ⊢
        have lb := l_beginD d r.1
        have l2 : L (push d st) w.1 := (l1.trans lb).trans a.1
        have hev : w.1.evals = d :: st.evals := l2.evals
        have l3 : L st (pop (endD d r.1.acc w.2 w.1)) := l2.close he (fun hc => hn (not_bad (lb.trans a.1).bad hc.1))
          rfl (by simp [pop, endD, St.emit, hev]) rfl rfl rfl rfl rfl rfl
          (fun s hs => by simp only [pop, endD, St.emit]; split <;> simp [upd, hs])
          (fun k hk => by simp [pop, endD, St.emit, upd, hk])
        refine ⟨l3, a1, fun _ h => (nomatch h), fun _ _ hc => ?_, fun hh => .inl ?_⟩
        · have hc2 : Calm (push d st) w.1 := hc
          have hc3 := (Calm.split (l1.trans lb) a.1 hc2).2
          have ha2 := a.2.1
          have ho := ha2 hc3 (fun p hp => (nomatch hp))
          have hds : (pop (endD d r.1.acc w.2 w.1)).ders d =
              { w.1.ders d with deps := w.1.acc, val := some (asPrim w.2) } := by simp [pop, endD, St.emit, upd]
          have hevs : (pop (endD d r.1.acc w.2 w.1)).evals = st.evals := by simp [pop, endD, St.emit, hev]
          refine fresh_der (Nat.lt_of_lt_of_le hd l2.nd) (by rw [hevs]; exact he) (by rw [hds]; rfl) (fun q hq => ?_)
          rw [hds] at hq
          refine fresh_mono (st := w.1) (st' := pop (endD d r.1.acc w.2 w.1)) (fun s hs => ?_) (fun k _ hk => ?_)
            (fun k hk => by rw [hevs] at hk; rw [hev]; exact .tail _ hk) (Nat.le_refl w.1.nd) (ho q hq)
          · have : s ≠ .der d := hs d (by rw [hev]; exact .head _)
            simp only [pop, endD, St.emit]; split <;> simp [upd, this]
          · have : k ≠ d := fun h => hk (by rw [hev, h]; exact .head _)
            simp [pop, endD, St.emit, upd, this]
        · show w.1.bad = true
          cases hb : r.1.bad with
          | false => exact absurd hh (hn hb)
          | true => exact (lb.trans a.1).bad hb
      · next o hn ho => exact hpop o ho hn

theorem check_live (c : Ctx) (ps : List Dp) (st : St) : L st (body rec (.check c ps) st).1 ∧
    Sp (.check c ps) st (body rec (.check c ps) st) := by
  cases ps with
  | nil => exact ⟨.refl _, rfl, fun _ h => (nomatch h), fun o h => .inr ⟨by cases h; rfl, fun _ _ h => (nomatch h)⟩, fun _ => .inr rfl⟩
  | cons p ps =>
    -- the rest, once `p` is up to date
    have rest : ∀ st1, (Calm st st1 → Fresh st1 p) → L st st1 → st1.acc = st.acc →
        (Fresh st p → st1.bad = true ∨ st1 = st) →
        L st (rec (.check c ps) st1).1 ∧ Sp (.check c (p :: ps)) st (rec (.check c ps) st1) := by
      intro st1 h1 h2 h3 h4
      have a := ih (.check c ps) st1
      obtain ⟨a1, a2, a3, a4⟩ := a.2
      refine ⟨h2.trans a.1, a1.trans h3, a2, fun o ho => ?_, fun hf => ?_⟩
      · rcases a3 o ho with h | ⟨h, h'⟩
        · exact .inl h
        · refine .inr ⟨h, fun hc q hq => ?_⟩
          have hs := Calm.split h2 a.1 hc
          cases hq with
          | head => exact a.1.fresh hs.2.1 hs.2.2 _ (h1 hs.1)
          | tail _ hq => exact h' hs.2 q hq
      · rcases h4 (hf p (.head _)) with h | h
        · exact .inl (a.1.bad h)
        · subst h; exact a4 (fun q hq => hf q (.tail _ hq))
    simp only [body]
    split
    · next k hk =>
      have a := ih (.update c k) st
      obtain ⟨a1, a2, a3, a4⟩ := a.2
      have hp : ∀ s : St, s.ver p.sig = p.ver → s.dp k = p := fun s h => by
        cases p with | mk x v => cases hk; simp only at h; rw [← h]; rfl
      have hn : Fresh st p → (rec (.update c k) st).1.bad = true ∨ rec (.update c k) st = (st, .ok .unit) :=
        fun hf => a4 (by rw [hp st hf.ver]; exact hf)
      generalize rec (.update c k) st = r at a a1 a2 a3 hn ⊢
      rcases r with ⟨st1, x | o⟩
      · have hb := a2 x rfl
        exact ⟨a.1, a1, fun _ _ => hb, fun _ h => (nomatch h), fun _ => .inl hb⟩
      · show L st (if _ then _ else _ : Res).1 ∧ _
        simp only [andThen]
        split
        · next hv =>
          refine rest st1 (fun hc => ?_) a.1 a1 (fun hf => ?_)
          · have := a3 o rfl hc
            rw [hp st1 hv] at this; exact this
          · rcases hn hf with h | h
            · exact .inl h
            · exact .inr (congrArg Prod.fst h)
        · next hv =>
          refine ⟨a.1, a1, fun _ h => (nomatch h), fun o h => .inl (by cases h; rfl), fun hf => .inl ?_⟩
          rcases hn (hf p (.head _)) with h | h
          · exact h
          · have h : st1 = st := congrArg Prod.fst h
            rw [h] at hv
            exact absurd (hf p (.head _)).ver hv
    · next hk =>
      split
      · next hv =>
        refine rest st (fun _ => ?_) (.refl _) rfl (fun _ => .inr rfl)
        cases p with
        | mk s v => simp only at hv; rw [← hv]; exact fresh_ver (fun d hd => hk d hd)
      · next hv =>
        refine ⟨.refl _, rfl, fun _ h => (nomatch h), fun o h => .inl (by cases h; rfl), fun hf => ?_⟩
        exact absurd (hf p (.head _)).ver hv

theorem runF_live (c : Ctx) (e : Nat) (st : St) : L st (body rec (.runF c e) st).1 ∧
    Sp (.runF c e) st (body rec (.runF c e) st) := by
  have a := ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)
  generalize hw : rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st) = w at a
  have ha := a.2.1
  have hx : ∀ x, (beginE e st).effs x = upd st.effs e { st.effs e with pending := false, running := true } x := fun _ => rfl
  have hy : ∀ x, (endE e st.acc (st.effs e).running w.2 w.1).effs x = upd w.1.effs e { w.1.effs e with
        deps := if (w.1.effs e).dead then (w.1.effs e).deps else w.1.acc, td := tdOf w.2,
        pending := false, running := (st.effs e).running } x := fun _ => rfl
  have hm : ∀ p, Fresh w.1 p → Fresh (endE e st.acc (st.effs e).running w.2 w.1) p := fun p hp =>
    fresh_mono (st := w.1) (st' := endE e st.acc (st.effs e).running w.2 w.1) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h)
      (Nat.le_refl w.1.nd) hp
  have ok : Calm st w.1 → e < w.1.ne → EffOk (endE e st.acc (st.effs e).running w.2 w.1) e := by
    intro hc hne
    have ho := ha hc (fun p hp => (nomatch hp))
    have hr : (endE e st.acc (st.effs e).running w.2 w.1).effs e = { w.1.effs e with
        deps := if (w.1.effs e).dead then (w.1.effs e).deps else w.1.acc, td := tdOf w.2,
        pending := false, running := (st.effs e).running } := by
      rw [hy]; simp [upd]
    cases hd : (w.1.effs e).dead with
    | true => exact .inl (by rw [hr]; exact hd)
    | false =>
      refine .inr (.inr ⟨by rw [hr], fun p hp => ?_⟩)
      rw [hr] at hp
      have hp : p ∈ (if (w.1.effs e).dead then (w.1.effs e).deps else w.1.acc) := hp
      rw [hd] at hp
      exact hm p (ho p hp)
  have hl : L st (endE e st.acc (st.effs e).running w.2 w.1) := by
    refine ⟨a.1.bad, a.1.evals, a.1.nd, a.1.ne, fun x hx' => ?_, fun x hx' => ?_, a.1.jobs, a.1.wc, a.1.arm, a.1.jw, a.1.prot,
      fun hb hw' p hp => ?_, fun hb hw' x hx' => ?_⟩
    · have h1 := a.1.kind x hx'
      rw [hx] at h1
      rw [hy]
      simp only [upd] at h1 ⊢
      split
      · next hh => subst hh; rw [ite_eq_left rfl] at h1; exact h1
      · next hh => rw [ite_eq_right hh] at h1; exact h1
    · have h1 := a.1.run x
      rw [hx] at h1
      rw [hy]
      simp only [upd] at h1 ⊢
      split
      · next hh => subst hh; exact hx'
      · next hh => rw [ite_eq_right hh] at h1; exact h1 hx'
    · exact hm p (a.1.fresh hb hw' p
        (fresh_mono (st := st) (st' := beginE e st) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h)
          (Nat.le_refl st.nd) hp))
    · by_cases hh : x = e
      · exact .inl (hh ▸ ok ⟨hb, hw'⟩ (hh ▸ hx'))
      · have hsame : (endE e st.acc (st.effs e).running w.2 w.1).effs x = w.1.effs x := by rw [hy]; simp [upd, hh]
        rcases a.1.eff hb hw' x hx' with h | ⟨h1, h2⟩
        · exact .inl (h.of_work (by rw [hsame]) hm)
        · refine .inr ⟨h1, ?_⟩
          rw [hsame, h2, hx]; simp [upd, hh]
  have he : Calm st (endE e st.acc (st.effs e).running w.2 w.1) → e < st.ne → EffOk (endE e st.acc (st.effs e).running w.2 w.1) e :=
    fun hc hh => ok hc (Nat.lt_of_lt_of_le hh a.1.ne)
  simp only [body, hw]
  split
  · exact ⟨hl, rfl, he⟩
  · split
    · have t := ih (.tear c e) (endE e st.acc (st.effs e).running w.2 w.1)
      refine ⟨hl.trans t.1, t.2, fun hc hh => ?_⟩
      have hs := Calm.split hl t.1 hc
      have h1 : e < (endE e st.acc (st.effs e).running w.2 w.1).ne := Nat.lt_of_lt_of_le hh hl.ne
      exact t.1.ok hs.2.1 hs.2.2 (Nat.lt_of_lt_of_le h1 t.1.ne) (fun _ => he hs.1 hh)
    · exact ⟨hl, rfl, he⟩

omit ih in
theorem andThen_l {st : St} {r : Res} {f : Out → St → Res} (h : L st r.1 ∧ r.1.acc = st.acc)
    (hf : ∀ o st1, r = (st1, .ok o) → L st1 (f o st1).1 ∧ (f o st1).1.acc = st1.acc) :
    L st (andThen r f).1 ∧ (andThen r f).1.acc = st.acc := by
  rcases r with ⟨st1, x | o⟩
  · exact h
  · have := hf o st1 rfl
    exact ⟨h.1.trans this.1, this.2.trans h.2⟩

omit ih in
/-- An operation that ends normally did all its steps. -/
theorem andThen_okv {r : Res} {f : Out → St → Res} {o : Out} (h : (andThen r f).2 = .ok o) :
    ∃ o1, r = (r.1, .ok o1) ∧ andThen r f = f o1 r.1 := by
  rcases r with ⟨st1, x | o1⟩
  · cases h
  · exact ⟨o1, rfl, rfl⟩

theorem runE_live (c : Ctx) (e : Nat) (st : St) : L st (body rec (.runE c e) st).1 ∧
    Sp (.runE c e) st (body rec (.runE c e) st) := by
  simp only [body]
  have a := ih (.destroyL { c with ae := some e } (st.effs e).kids) (clearKids e st)
  have la := (l_clearKids e st).trans a.1
  have b : ∀ st1, L st1 (andThen (rec (.tear { c with ae := some e } e) st1) fun _ st =>
      if (st.effs e).dead then (st, .ok .unit) else rec (.runF c e) st).1 ∧
      Sp (.runE c e) st1 (andThen (rec (.tear { c with ae := some e } e) st1) fun _ st =>
      if (st.effs e).dead then (st, .ok .unit) else rec (.runF c e) st) := by
    intro st1
    have b := ih (.tear { c with ae := some e } e) st1
    have hb := andThen_l (f := fun _ st => if (st.effs e).dead then (st, .ok .unit) else rec (.runF c e) st) ⟨b.1, b.2⟩
      (fun o st2 _ => by
        split
        · exact ⟨.refl _, rfl⟩
        · have := ih (.runF c e) st2; exact ⟨this.1, this.2.1⟩)
    refine ⟨hb.1, hb.2, fun o ho hc hh => ?_⟩
    obtain ⟨o1, -, h2⟩ := andThen_okv ho
    rw [h2] at hc ⊢
    split at hc
    · next hd => rw [ite_eq_left hd]; exact .inl hd
    · next hd =>
      rw [ite_eq_right hd]
      have r := ih (.runF c e) (rec (.tear { c with ae := some e } e) st1).1
      exact r.2.2 (Calm.split b.1 r.1 hc).2 (Nat.lt_of_lt_of_le hh b.1.ne)
  have h0 := andThen_l (st := st) (r := rec (.destroyL { c with ae := some e } (st.effs e).kids) (clearKids e st))
    ⟨la, a.2⟩ (fun _ st1 _ => ⟨(b st1).1, (b st1).2.1⟩)
  refine ⟨h0.1, h0.2, fun o ho hc hh => ?_⟩
  obtain ⟨o1, -, h2⟩ := andThen_okv ho
  rw [h2] at ho hc ⊢
  have b' := b (rec (.destroyL { c with ae := some e } (st.effs e).kids) (clearKids e st)).1
  exact b'.2.2 o ho (Calm.split la b'.1 hc).2 (Nat.lt_of_lt_of_le hh la.ne)

theorem mk_live (c : Ctx) (kind : EKind) (fn : Val) (st : St) : L st (body rec (.mk c kind fn) st).1 ∧
    (body rec (.mk c kind fn) st).1.acc = st.acc := by
  have h0 : L st (newEff c kind fn st) ∧ (newEff c kind fn st).acc = st.acc := by
    refine ⟨l_newEff c kind fn st, ?_⟩
    unfold newEff addKid; split <;> (split <;> rfl)
  simp only [body]
  split
  · exact ⟨.refl _, rfl⟩
  · split
    · exact ⟨.refl _, rfl⟩
    · split
      · exact h0
      · have a := ih (.runF c st.ne) (newEff c kind fn st)
        have ha : L st _ ∧ _ = st.acc := ⟨h0.1.trans a.1, a.2.1.trans h0.2⟩
        split
        · exact ha
        · have b := ih (.destroy c st.ne) (rec (.runF c st.ne) (newEff c kind fn st)).1
          exact andThen_l ⟨ha.1.trans b.1, (show _ = _ from b.2).trans ha.2⟩ (fun _ _ _ => ⟨.refl _, rfl⟩)

theorem destroy_live (c : Ctx) (e : Nat) (st : St) : L st (body rec (.destroy c e) st).1 ∧
    (body rec (.destroy c e) st).1.acc = st.acc := by
  simp only [body]
  split
  · exact ⟨.refl _, rfl⟩
  · have a := ih (.destroyL c (st.effs e).kids) (kill e st)
    exact andThen_l ⟨(l_kill e st).trans a.1, a.2⟩ (fun _ st1 _ => ih (.tear c e) st1)

theorem destroyL_live (c : Ctx) (es : List Nat) (st : St) : L st (body rec (.destroyL c es) st).1 ∧
    (body rec (.destroyL c es) st).1.acc = st.acc := by
  cases es with
  | nil => exact ⟨.refl _, rfl⟩
  | cons e es =>
    simp only [body]
    split
    · exact ih (.destroyL c es) st
    · exact andThen_l (ih (.destroy c e) st) (fun _ st1 _ => ih (.destroyL c es) st1)

theorem visit_live (u : Bool) (es : List Nat) (st : St) : L st (body rec (.visit u es) st).1 ∧
    Sp (.visit u es) st (body rec (.visit u es) st) := by
  cases es with
  | nil => exact ⟨.refl _, rfl, fun _ _ _ _ h => (nomatch h)⟩
  | cons e es =>
    -- the rest, once `e` has nothing to do
    have rest : ∀ st1, L st st1 → st1.acc = st.acc →
        (Calm st st1 → e < st.ne → decide ((st.effs e).kind = .user) = u → EffOk st1 e) →
        L st (rec (.visit u es) st1).1 ∧ Sp (.visit u (e :: es)) st (rec (.visit u es) st1) := by
      intro st1 h1 h2 h3
      have a := ih (.visit u es) st1
      refine ⟨h1.trans a.1, a.2.1.trans h2, fun o ho hc x hx hl hk => ?_⟩
      have hs := Calm.split h1 a.1 hc
      have hl1 := Nat.lt_of_lt_of_le hl h1.ne
      cases hx with
      | head => exact a.1.ok hs.2.1 hs.2.2 (Nat.lt_of_lt_of_le hl1 a.1.ne) (fun _ => h3 hs.1 hl hk)
      | tail _ hx => exact a.2.2 o ho hs.2 x hx hl1 (by rw [h1.kind x hl]; exact hk)
    have run : ∀ st0, L st st0 → st0.acc = st.acc →
        L st (andThen (rec (.runE .top e) st0) fun _ st => rec (.visit u es) st).1 ∧
        Sp (.visit u (e :: es)) st (andThen (rec (.runE .top e) st0) fun _ st => rec (.visit u es) st) := by
      intro st0 h1 h2
      have a := ih (.runE .top e) st0
      have a2 := a.2
      generalize rec (.runE .top e) st0 = r at a a2 ⊢
      rcases r with ⟨st1, x | o⟩
      · exact ⟨h1.trans a.1, a2.1.trans h2, fun _ h => (nomatch h)⟩
      · refine rest st1 (h1.trans a.1) (a2.1.trans h2) (fun hc hl _ => ?_)
        exact a2.2 o rfl (Calm.split h1 a.1 hc).2 (Nat.lt_of_lt_of_le hl h1.ne)
    simp only [body]
    split
    · next hd =>
      refine rest st (.refl _) rfl (fun _ _ hk => ?_)
      rw [hk] at hd
      have hd : (st.effs e).dead = true ∨ (st.effs e).running = true := by simpa using hd
      rcases hd with hd | hd
      · exact .inl hd
      · exact .inr (.inl hd)
    · split
      · exact run st (.refl _) rfl
      · next hp =>
        have a := ih (.check .top (st.effs e).deps) st
        have a2 := a.2
        generalize rec (.check .top (st.effs e).deps) st = r at a a2 ⊢
        rcases r with ⟨st1, x | o⟩
        · exact ⟨a.1, a2.1, fun _ h => (nomatch h)⟩
        · simp only [andThen]
          split
          · exact run st1 a.1 a2.1
          · next hn =>
            refine rest st1 a.1 a2.1 (fun hc hl _ => ?_)
            rcases a2.2.2.1 o rfl with h | ⟨_, h⟩
            · exact absurd h hn
            · rcases a.1.eff hc.1 hc.2 e (Nat.lt_of_lt_of_le hl a.1.ne) with h1 | ⟨_, h1⟩
              · exact h1
              · simp only [ER.work, Prod.mk.injEq] at h1
                exact .inr (.inr ⟨by rw [h1.2.2.1]; simpa using hp, fun p hh => h hc p (h1.2.2.2 ▸ hh)⟩)

theorem loop_live (st : St) : L st (body rec .loop st).1 ∧ Sp .loop st (body rec .loop st) := by
  simp only [body]
  have a := ih (.visit false (order st)) st
  have a2 := a.2
  generalize rec (.visit false (order st)) st = r at a a2 ⊢
  rcases r with ⟨st1, x | o⟩
  · exact ⟨a.1, a2.1, fun _ h => (nomatch h)⟩
  simp only [andThen]
  have b := ih (.visit true (order st1)) st1
  have b2 := b.2
  generalize rec (.visit true (order st1)) st1 = r at b b2 ⊢
  rcases r with ⟨st2, x | o'⟩
  · exact ⟨a.1.trans b.1, b2.1.trans a2.1, fun _ h => (nomatch h)⟩
  simp only
  split
  · next hw =>
    refine ⟨a.1.trans b.1, b2.1.trans a2.1, fun _ _ hb e he => ?_⟩
    have hs := Calm.split a.1 b.1 ⟨hb, hw⟩
    by_cases hk : e < st1.ne ∧ (st1.effs e).kind = .user
    · exact b2.2 o' rfl hs.2 e (mem_order hk.1) hk.1 (by simp [hk.2])
    · refine b.1.ok hb hs.2.2 he (fun h1 => ?_)
      by_cases h0 : e < st.ne
      · refine a2.2 o rfl hs.1 e (mem_order h0) h0 ?_
        have : (st.effs e).kind ≠ .user := fun h => hk ⟨h1, (a.1.kind e h0).trans h⟩
        simp [this]
      · exact a.1.ok hs.1.1 hs.1.2 h1 (fun h => absurd h h0)
  · have d := ih .loop st2
    exact ⟨(a.1.trans b.1).trans d.1, (d.2.1.trans b2.1).trans a2.1, d.2.2⟩

theorem flush_live (sync : Bool) (st : St) : L st (body rec (.flush sync) st).1 ∧
    Sp (.flush sync) st (body rec (.flush sync) st) := by
  let s0 : St := { st with armed := false }.emit (.enter (.flush sync) .plain)
  have a := ih .loop s0
  have a2 := a.2
  have e1 : s0.wc = st.wc := rfl
  have e2 : s0.jobs = st.jobs := rfl
  have key : ∀ s1 : St, s1.ver = (rec .loop s0).1.ver → s1.ders = (rec .loop s0).1.ders →
      s1.evals = (rec .loop s0).1.evals → s1.nd = (rec .loop s0).1.nd → ∀ p, Fresh (rec .loop s0).1 p → Fresh s1 p :=
    fun s1 h1 h2 h3 h4 p hp => fresh_mono (st := (rec .loop s0).1) (st' := s1) (fun _ _ => by rw [h1])
      (fun _ _ _ => by rw [h2]) (fun _ h => by rw [h3] at h; exact h) (Nat.le_of_eq h4.symm) hp
  have hl : ∀ s1 : St, (s1.bad = (rec .loop s0).1.bad ∨ s1.bad = true) → s1.ver = (rec .loop s0).1.ver →
      s1.ders = (rec .loop s0).1.ders → s1.evals = (rec .loop s0).1.evals → s1.nd = (rec .loop s0).1.nd →
      s1.ne = (rec .loop s0).1.ne → s1.effs = (rec .loop s0).1.effs → s1.jobs = (rec .loop s0).1.jobs →
      s1.wc = (rec .loop s0).1.wc → s1.armed = false → L st s1 := by
    intro s1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hb : s1.bad = false → (rec .loop s0).1.bad = false := fun h => by
      rcases h1 with h1 | h1
      · rw [← h1]; exact h
      · rw [h1] at h; cases h
    refine ⟨fun h => ?_, h4.trans a.1.evals, h5 ▸ a.1.nd, h6 ▸ a.1.ne, fun e he => by rw [h7]; exact a.1.kind e he,
      fun e he => by rw [h7]; exact a.1.run e he,
      by rw [h8]; exact a.1.jobs, by rw [h9]; exact a.1.wc, fun _ h => (nomatch h10.symm.trans h), fun _ hn => ?_, fun d hd hh => ?_,
      fun h hw p hp => ?_, fun h hw e he => ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; exact a.1.bad h
      · exact h1
    · rw [h8]; exact a.1.jw (fun h => (nomatch (show false = true from h))) (by rw [← h9]; exact hn)
    · rw [h3, h2]; exact a.1.prot d hd hh
    · exact key s1 h2 h3 h4 h5 p (a.1.fresh (hb h) (by rw [← h9]; exact hw) p
        (fresh_mono (st := st) (st' := s0) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h) (Nat.le_refl st.nd) hp))
    · rcases a.1.eff (hb h) (by rw [← h9]; exact hw) e (h6 ▸ he) with h' | ⟨h', h''⟩
      · exact .inl (h'.of_work (by rw [h7]) (key s1 h2 h3 h4 h5))
      · exact .inr ⟨h', by rw [h7]; exact h''⟩
  simp only [body]
  split
  · next o ho =>
    refine ⟨hl _ (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl, a2.1, fun hb e he => ?_, fun _ h => (nomatch h)⟩
    exact (a2.2 o ho hb e he).of_work (st := (rec .loop s0).1) (st' := St.emit { (rec .loop s0).1 with armed := false } _) rfl
      (key _ rfl rfl rfl rfl)
  · exact ⟨hl _ (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl, a2.1, fun hb => (nomatch (show true = false from hb)), fun _ _ => rfl⟩

theorem tear_live (c : Ctx) (e : Nat) (st : St) :
    L st (body rec (.tear c e) st).1 ∧ (body rec (.tear c e) st).1.acc = st.acc := by
  simp only [body]
  split
  · exact ⟨.refl _, rfl⟩
  · next f hf =>
    have a := ih (.exec (ctxT c) (f .teardown)) (beginT e c.ae st)
    exact ⟨((l_beginT e c.ae st).trans a.1).trans (l_emit _ _), a.2.2 rfl⟩

theorem body_live (t : Task) (st : St) : L st (body rec t st).1 ∧ Sp t st (body rec t st) := by
  cases t with
  | exec c p => exact exec_live ih c p st
  | get c s => exact get_live ih c s st
  | update c d => exact update_live ih c d st
  | check c ps => exact check_live ih c ps st
  | runE c e => exact runE_live ih c e st
  | runF c e => exact runF_live ih c e st
  | mk c kind fn => exact mk_live ih c kind fn st
  | destroy c e => exact destroy_live ih c e st
  | destroyL c es => exact destroyL_live ih c es st
  | tear c e => exact tear_live ih c e st
  | visit u es => exact visit_live ih u es st
  | loop => exact loop_live ih st
  | flush sync => exact flush_live ih sync st

end

theorem go_live : ∀ (n : Nat) (t : Task) (st : St), L st (go n t st).1 ∧ Sp t st (go n t st)
  | 0, t, st => by
    refine ⟨l_bad st, ?_⟩
    cases t <;> simp [Sp, go, St.setBad, Calm]
  | n + 1, t, st => body_live (go_live n) t st

/-! ### The host -/

/-- Unless a flush threw: a flush is in the queue of microtasks, or no effect has anything to do. -/
structure Live (st : St) : Prop where
  arm : Armed st
  evals : st.evals = []
  run : ∀ e, (st.effs e).running = false
  live : st.bad = false → Job.flush ∈ st.jobs ∨ Settled st

/-- No derived is being updated when the host is in control, and what an operation leaves to do is in the queue. -/
theorem Live.step {st st' : St} (h : Live st) (l : L st st') : Live st' := by
  refine ⟨l.arm h.arm, l.evals.trans h.evals, fun e => l.run e (h.run e), fun hb => ?_⟩
  by_cases hw : st'.wc = st.wc
  · rcases h.live (not_bad l.bad hb) with h1 | h1
    · obtain ⟨m, e⟩ := l.jobs
      exact .inl (by rw [e]; exact List.mem_append_left _ h1)
    · exact .inr (fun e he => l.ok hb hw he (h1 e))
  · exact .inl (l.jw h.arm hw)

theorem hostCall_l (n : Nat) (p : Prog) (st : St) : L st (hostCall n p st) :=
  (((l_emit _ _).trans (go_live n (.exec .top p) _).1).trans (l_emit _ _)).trans (l_emit _ _)

theorem live_init : Live init := ⟨fun h => (nomatch h), rfl, fun _ => rfl, fun _ => .inr (fun _ h => (nomatch h))⟩

end SvelteReactivity.Pkg05DerivedEffects07
