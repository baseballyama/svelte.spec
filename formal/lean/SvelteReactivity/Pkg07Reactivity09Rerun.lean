/-
  Annex D.1, package 07-reactivity-09: a write schedules the effects that depend on the source, and they run again
  (reactivity.set.effects-may-write, reactivity.owned.nested-effect).

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Owned

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-! ### A write schedules -/

/-- **A write marks and schedules every effect that MarkReactions reaches**, whatever code makes it: an effect that exists, that
  depends on the source, directly or through deriveds, and that is not the running ActiveEffect
  (reactivity.set.effects-may-write). An eager effect is not scheduled: the write itself runs it (`next_write`). -/
theorem write_schedules {st : St V} (h : Inv st) {i x : Nat} {v : V} (hi : i < st.ns) (hh : hits i (put i v st) x = true)
    (hk : (st.effs x).kind ≠ .eager) (hl : (st.effs x).lost = false) :
    ((wr i v st).effs x).status ≠ .clean ∧ (x ∈ (wr i v st).sched ∨ x ∈ (wr i v st).coll) := by
  have he : (wr i v st).effs x = { st.effs x with status := marked i (st.effs x) } := by
    unfold wr; rw [(noteWrite_rest i _).1, mark_effs, ite_eq_left hh]; rfl
  have hd : (st.effs x).dead = false := by
    unfold hits at hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh; exact hh.1.1.2
  have hI : Inv (wr i v st) := (Step.one (cf := { undef := v, eqv := fun _ _ => true, truthy := fun _ => true }) (fl := false) (.wr i v hi)).inv h
  have hs : ((wr i v st).effs x).status ≠ .clean := by rw [he]; exact marked_ne _ _
  exact ⟨hs, (hI.v.eff x (by rw [he]; exact hd) (by rw [he]; exact hk) (by rw [he]; exact hl)).1 hs⟩

/-- The same without the condition on the last run, for an effect that is not waiting to run: also an effect whose last run threw
  runs again when a dependency of that run changes. -/
theorem write_schedules_clean {st : St V} {i x : Nat} {v : V} (hh : hits i (put i v st) x = true) (hk : (st.effs x).kind ≠ .eager)
    (hs : (st.effs x).status ≠ .dirty) : ((wr i v st).effs x).status ≠ .clean ∧ x ∈ (wr i v st).sched := by
  constructor
  · unfold wr; rw [(noteWrite_rest i _).1, mark_effs, ite_eq_left hh]; exact marked_ne _ _
  · unfold wr; rw [(noteWrite_rest i _).2.2.2.2.2.2.2.2.2.2.1]; exact mark_sched hh hk hs

/-! ### The states after a write -/

/-- What can follow: the primitive changes, the end of an operation, and the end of a flush with an exception. -/
inductive Later (cf : Cfg V) : St V → St V → Prop
  | refl {a : St V} : Later cf a a
  | step {a b c : St V} (h : Later cf a b) (s : Step cf true b c) : Later cf a c
  | out {a b : St V} (h : Later cf a b) (x : Option (Err V)) : Later cf a (b.emit (.out x))
  | abandon {a b : St V} (h : Later cf a b) : Later cf a (abandon b)

theorem Later.trans {a b c : St V} (h1 : Later cf a b) (h2 : Later cf b c) : Later cf a c := by
  induction h2 with
  | refl => exact h1
  | step _ s ih => exact .step ih s
  | out _ x ih => exact .out ih x
  | abandon _ ih => exact .abandon ih

theorem Steps.later {fl : Bool} {a b : St V} (h : Steps cf fl a b) : Later cf a b := by
  induction h with
  | refl => exact .refl
  | snoc _ s ih =>
    refine .step ih ?_
    cases fl
    · exact s.up
    · exact s

theorem step_later (n : Nat) (o : Op V) (st : St V) : Later cf st (step cf n o st) := by
  cases o with
  | handler p => exact .out (go_steps cf n (.exec p) st).later _
  | flush =>
    have := (go_steps cf n .flush st).later
    simp only [step]; split <;> (rename_i he; rw [he] at this)
    · exact .out this _
    · exact .out (.abandon this) _

/-- Everything that the machine does after a state is later. -/
theorem steps_later (n : Nat) (ops : List (Op V)) (st : St V) : Later cf st (steps cf n ops st) := by
  induction ops generalizing st with
  | nil => exact .refl
  | cons o ops ih => exact (step_later n o st).trans (ih _)

theorem Later.inv {a b : St V} (h : Later cf a b) (hI : Inv a) : Inv b := by
  induction h with
  | refl => exact hI
  | step _ s ih => exact s.one.inv ih
  | out _ x ih => exact emit_inv ih x
  | abandon _ ih => exact abandon_inv ih

theorem step_log {fl : Bool} {a b : St V} (m : Step cf fl a b) : ∃ l, b.log = a.log ++ l := by
  have R : ∀ {l : List (Ev V)}, l = a.log → ∃ l', l = a.log ++ l' := fun h => ⟨[], by simp [h]⟩
  cases m with
  | say v => exact ⟨_, rfl⟩
  | beginD d => exact ⟨_, rfl⟩
  | beginE e => exact ⟨_, rfl⟩
  | newEff | kill | prune | takeUsers => exact R rfl
  | newSrc v => unfold newSrc ownS; split <;> first | exact ⟨_, rfl⟩ | exact R rfl
  | newDer fn => unfold newDer ownS; split <;> first | exact ⟨_, rfl⟩ | exact R rfl
  | attach e => unfold attach; split <;> exact R rfl
  | record => unfold record; split <;> first | exact ⟨_, rfl⟩ | exact R rfl
  | wr i v => unfold wr; rw [(noteWrite_rest i _).2.2.1]; exact ⟨[.wrote a.ae i v], rfl⟩
  | endD => unfold endD; split <;> exact R rfl
  | endE => unfold endE; repeat' split
            all_goals exact R rfl
  | endErr => unfold endErr; repeat' split
              all_goals first | exact R rfl | exact ⟨_, rfl⟩
  | drop e => unfold drop; split <;> exact R rfl
  | settle e => unfold settle drop; repeat' split
                all_goals exact R rfl

/-- Effect `c` is live, is not running and saw another version of source `i` than the current one in its last run. -/
def Stale (c i : Nat) (b : St V) : Prop :=
  c < b.ne ∧ i < b.ns ∧ (b.effs c).kind ≠ .eager ∧ (b.effs c).lost = false ∧ b.runningRx (.eff c) = false ∧
    ∃ p ∈ (b.effs c).deps, p.sig = .src i ∧ p.ver < b.sver i

/-- What becomes of the effect `c` after the log `log0`, once it is stale: a run of it starts, or it is destroyed, or a flush
  that would have run it, or a run of it, ends with an exception; otherwise it is still stale. -/
def Waits (log0 : List (Ev V)) (c i : Nat) (b : St V) : Prop :=
  ∃ l, b.log = log0 ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ (c < b.ne ∧ (b.effs c).dead = true) ∨ Ev.fail c ∈ l ∨ Stale c i b)

theorem Stale.keep {c i : Nat} {a b : St V} (h : Stale c i a) (h1 : a.ne ≤ b.ne) (h2 : a.ns ≤ b.ns) (h3 : (b.effs c).kind = (a.effs c).kind)
    (h4 : (b.effs c).lost = (a.effs c).lost) (h5 : (b.effs c).deps = (a.effs c).deps)
    (h6 : b.runningRx (.eff c) = true → a.runningRx (.eff c) = true) (h7 : a.sver i ≤ b.sver i) : Stale c i b := by
  obtain ⟨x1, x2, x3, x4, x5, p, x6, x7, x8⟩ := h
  refine ⟨Nat.lt_of_lt_of_le x1 h1, Nat.lt_of_lt_of_le x2 h2, by rw [h3]; exact x3, h4.trans x4, ?_, p, by rw [h5]; exact x6, x7, Nat.lt_of_lt_of_le x8 h7⟩
  cases hr : b.runningRx (.eff c) with
  | false => rfl
  | true => rw [h6 hr] at x5; cases x5

theorem running_tail {a b : St V} {F : Run} {rest : List Run} (hr : a.runs = F :: rest) (hb : b.runs.map Run.vcore = rest.map Run.vcore) {x : Rx}
    (h : b.runningRx x = true) : a.runningRx x = true := by
  obtain ⟨G, hG, e⟩ := running_iff.mp h
  obtain ⟨G', h1, e1, _⟩ := vcore_mem hb hG
  exact running_iff.mpr ⟨G', by rw [hr]; exact List.mem_cons_of_mem _ h1, e1.trans e⟩

/-- A destroyed effect stays destroyed. -/
theorem step_dead {fl : Bool} {c : Nat} {a b : St V} (m : Step cf fl a b) (hc : c < a.ne) (hd : (a.effs c).dead = true) :
    c < b.ne ∧ (b.effs c).dead = true := by
  refine ⟨Nat.lt_of_lt_of_le hc (step_kind m).1, ?_⟩
  have F : ∀ (x : Nat) (r : ER V), r.dead = (a.effs x).dead → (fset a.effs x r c).dead = true :=
    fun x r h => (fset_same_fields (·.dead) a.effs x r h c).trans hd
  cases m with
  | say | prune | takeUsers | beginD => exact hd
  | newSrc | newDer => simp only [newSrc, newDer, (ownS_fields _ _).2.2.1]; exact hd
  | newEff kind fn => simp only [newEff, fset_ne _ _ (Nat.ne_of_lt hc)]; exact hd
  | attach e => unfold attach; split <;> first | exact F _ _ (by rfl) | exact hd
  | record => unfold record; split <;> exact hd
  | wr j v => unfold wr; rw [(noteWrite_rest j _).1, mark_effs]; split <;> exact hd
  | beginE e => exact F e { a.effs e with status := .clean, begun := true, lost := false } rfl
  | endD => unfold endD; split <;> exact hd
  | endE => unfold endE; repeat' split
            all_goals first | exact hd | exact F _ _ (by rfl)
  | endErr => unfold endErr; repeat' split
              all_goals first | exact hd | exact F _ _ (by rfl)
  | kill self e => simp only [kill]; split <;> first | exact rfl | exact hd
  | drop e => unfold drop; split <;> exact hd
  | settle e =>
    unfold settle; split
    · unfold drop; split <;> exact F e { a.effs e with status := .clean } rfl
    · exact hd

/-- A stale effect stays so until a run of it starts. -/
theorem step_stale {fl : Bool} {c i : Nat} {a b : St V} (m : Step cf fl a b) (hV : InvV a) (h : Stale c i a) :
    Stale c i b ∨ ∃ r, b.log = a.log ++ [.start r (.eff c)] := by
  have K : ∀ {β : Type} (g : ER V → β) (x : Nat) (r : ER V), g r = g (a.effs x) → g (fset a.effs x r c) = g (a.effs c) :=
    fun g x r hg => fset_same_fields g a.effs x r hg c
  have hc := h.1
  have hi := h.2.1
  have hrun := h.2.2.2.2.1
  have L := Nat.le_refl
  have S : ∀ {F : Run} {rest : List Run}, a.runs = F :: rest → F.rx ≠ .eff c := by
    intro F rest hr he
    rw [running_iff.mpr ⟨F, by rw [hr]; exact List.mem_cons_self, he⟩] at hrun; cases hrun
  cases m with
  | say | prune | takeUsers => exact .inl (h.keep (L _) (L _) rfl rfl rfl id (L _))
  | newSrc v =>
    have hr : (newSrc v a).effs = a.effs := (ownS_fields _ _).2.2.1
    refine .inl (h.keep ?_ ?_ (by rw [hr]) (by rw [hr]) (by rw [hr]) (fun hx => ?_) ?_)
    · simp only [newSrc, (ownS_fields _ _).2.2.2.1]; exact L _
    · unfold newSrc ownS; split <;> exact Nat.le_succ _
    · exact shape_running (show Shape a (newSrc v a) from ownS_shape _ _) _ ▸ hx
    · have : (newSrc v a).sver i = a.sver i := by unfold newSrc ownS; split <;> simp [St.emit, fset_ne _ _ (Nat.ne_of_lt hi)]
      rw [this]; exact L _
  | newDer fn =>
    have hr : (newDer fn a).effs = a.effs := (ownS_fields _ _).2.2.1
    refine .inl (h.keep ?_ ?_ (by rw [hr]) (by rw [hr]) (by rw [hr]) (fun hx => ?_) ?_)
    · simp only [newDer, (ownS_fields _ _).2.2.2.1]; exact L _
    · unfold newDer ownS; split <;> exact L _
    · exact shape_running (show Shape a (newDer fn a) from ownS_shape _ _) _ ▸ hx
    · unfold newDer ownS; split <;> exact L _
  | newEff kind fn =>
    have hr : (newEff kind fn a).effs c = a.effs c := by simp [newEff, fset_ne _ _ (Nat.ne_of_lt hc)]
    exact .inl (h.keep (Nat.le_succ _) (L _) (by rw [hr]) (by rw [hr]) (by rw [hr]) id (L _))
  | attach e =>
    unfold attach; split
    · exact .inl (h.keep (L _) (L _) (K (·.kind) _ _ (by rfl)) (K (·.lost) _ _ (by rfl)) (K (·.deps) _ _ (by rfl)) id (L _))
    · exact .inl h
  | record u s hs =>
    have hx := shape_running (record_shape u s a) (.eff c)
    refine .inl (h.keep ?_ ?_ ?_ ?_ ?_ (fun hy => hx ▸ hy) ?_) <;> (unfold record; split <;> first | exact L _ | rfl)
  | wr j v hj =>
    obtain ⟨e1, _, _, _, e5, _, e7, e8, _⟩ := noteWrite_rest j (mark j (put j v a))
    have hx := shape_running (wr_shape j v a) (.eff c)
    have M : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, ∀ s, g { r with status := s } = g r) → g ((wr j v a).effs c) = g (a.effs c) := by
      intro β g hg; unfold wr; rw [e1, mark_effs]; split
      · exact hg _ _
      · rfl
    refine .inl (h.keep ?_ ?_ (M (·.kind) (fun _ _ => rfl)) (M (·.lost) (fun _ _ => rfl)) (M (·.deps) (fun _ _ => rfl)) (fun hy => hx ▸ hy) ?_)
    · unfold wr; rw [e7]; exact L _
    · unfold wr; rw [e5]; exact L _
    · have hsv : (wr j v a).sver i = if i = j then a.wv + 1 else a.sver i := by unfold wr; rw [e8]; rfl
      rw [hsv]; split
      · exact Nat.le_succ_of_le (hV.vle i)
      · exact L _
  | beginD d =>
    refine .inl (h.keep (L _) (L _) rfl rfl rfl (fun hx => ?_) (L _))
    have : (beginD d a).runningRx (.eff c) = a.runningRx (.eff c) := by simp [St.runningRx, beginD, St.emit]
    exact this ▸ hx
  | beginE e =>
    by_cases he : e = c
    · subst he; exact .inr ⟨_, rfl⟩
    · have hr : (beginE e a).effs c = a.effs c := by simp [beginE, St.emit, fset_ne _ _ (Ne.symm he)]
      have : (beginE e a).runningRx (.eff c) = a.runningRx (.eff c) := by simp [St.runningRx, beginE, St.emit, he]
      exact .inl (h.keep (L _) (L _) (by rw [hr]) (by rw [hr]) (by rw [hr]) (fun hx => this ▸ hx) (L _))
  | endD v =>
    unfold endD; split
    · rename_i hr
      refine .inl (h.keep (L _) (L _) rfl rfl rfl (running_tail hr ?_) (L _))
      split
      · exact pass_vcore _ _
      · rfl
    · exact .inl h
  | endE =>
    unfold endE; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have he : c ≠ e := fun hh => S hr (hh ▸ hrx)
        refine .inl (h.keep (L _) (L _) ?_ ?_ ?_ (running_tail hr (pass_vcore _ _)) (L _)) <;> (dsimp only; rw [fset_ne _ _ he])
      · exact .inl h
    · exact .inl h
  | endErr =>
    unfold endErr; split
    · rename_i F rest hr
      split
      · rename_i e hrx
        have he : c ≠ e := fun hh => S hr (hh ▸ hrx)
        refine .inl (h.keep (L _) (L _) ?_ ?_ ?_ (running_tail hr rfl) (L _)) <;> (simp only [St.emit]; rw [fset_ne _ _ he])
      · exact .inl h
    · exact .inl h
  | kill self e =>
    refine .inl (h.keep (L _) (L _) ?_ ?_ ?_ id (L _)) <;> (simp only [kill]; split <;> rfl)
  | drop e => unfold drop; split <;> first | exact .inl (h.keep (L _) (L _) rfl rfl rfl id (L _)) | exact .inl h
  | settle e =>
    unfold settle; split
    · have h' : Stale c i (a.setE e { a.effs e with status := .clean }) :=
        h.keep (L _) (L _) (K (·.kind) _ _ (by rfl)) (K (·.lost) _ _ (by rfl)) (K (·.deps) _ _ (by rfl)) id (L _)
      unfold drop; split <;> first | exact .inl (h'.keep (L _) (L _) rfl rfl rfl id (L _)) | exact .inl h'
    · exact .inl h

theorem later_waits {log0 : List (Ev V)} {c i : Nat} {a b : St V} (m : Later cf a b) (hI : Inv a) (h : Waits log0 c i a) : Waits log0 c i b := by
  induction m with
  | refl => exact h
  | step m s ih =>
    obtain ⟨l, e, h⟩ := ih
    have hI' := m.inv hI
    obtain ⟨l', e'⟩ := step_log s
    refine ⟨l ++ l', by rw [e', e, List.append_assoc], ?_⟩
    rcases h with ⟨r, h⟩ | ⟨h1, h2⟩ | h | h
    · exact .inl ⟨r, List.mem_append_left _ h⟩
    · exact .inr (.inl (step_dead s h1 h2))
    · exact .inr (.inr (.inl (List.mem_append_left _ h)))
    · rcases step_stale s hI'.v h with h | ⟨r, h⟩
      · exact .inr (.inr (.inr h))
      · rw [h] at e'; rw [← List.append_cancel_left e']; exact .inl ⟨r, by simp⟩
  | out m x ih =>
    obtain ⟨l, e, h⟩ := ih
    refine ⟨l ++ [.out x], by simp [St.emit, e], ?_⟩
    rcases h with ⟨r, h⟩ | h | h | h
    · exact .inl ⟨r, List.mem_append_left _ h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (List.mem_append_left _ h)))
    · exact .inr (.inr (.inr h))
  | @abandon b m ih =>
    obtain ⟨l, e, h⟩ := ih
    refine ⟨l ++ (b.sched ++ b.coll).map .fail, by simp [abandon, e], ?_⟩
    rcases h with ⟨r, h⟩ | ⟨h1, h2⟩ | h | h
    · exact .inl ⟨r, List.mem_append_left _ h⟩
    · refine .inr (.inl ⟨h1, ?_⟩); rw [abandon_effs]; split <;> exact h2
    · exact .inr (.inr (.inl (List.mem_append_left _ h)))
    · by_cases hc : (b.sched ++ b.coll).contains c = true
      · exact .inr (.inr (.inl (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.contains_iff_mem.mp hc, rfl⟩))))
      · have hr : (abandon b).effs c = b.effs c := by rw [abandon_effs, ite_eq_right hc]
        exact .inr (.inr (.inr (h.keep (Nat.le_refl _) (Nat.le_refl _) (by rw [hr]) (by rw [hr]) (by rw [hr]) id (Nat.le_refl _))))

/-! ### After a flush -/

/-- A flush that completes leaves nothing scheduled. -/
theorem flush_empty : ∀ (n : Nat) {st st' : St V} {o : Out V}, go cf n .flush st = (st', .ok o) → st'.sched = [] ∧ st'.coll = [] := by
  intro n
  induction n with
  | zero => intro st st' o h; cases h
  | succ n ih =>
    intro st st' o h
    change body cf (go cf n) _ _ = _ at h
    have K : ∀ {r : Res V} {f : Out V → St V → Res V}, andThen r f = (st', .ok o) → ∃ o' s, f o' s = (st', .ok o) := by
      intro r f h; obtain ⟨s, x | x⟩ := r
      · cases h
      · exact ⟨x, s, h⟩
    simp only [body] at h
    split at h
    · rename_i he
      simp only [Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      rw [← h.1]; exact he
    · obtain ⟨o', s, h⟩ := K h
      split at h
      · exact ih h
      · obtain ⟨o', s, h⟩ := K h
        exact ih h

/-- **After a flush that completes, every live effect has seen the current value of every source that it depends on**: it ran
  again after every write of such a source. `hr`: the flush is not made inside a run. Its last run or a flush did not end
  with an exception since. -/
theorem flushed_current {n : Nat} {st st' : St V} {o : Out V} (h : Inv st) (hr : st.runs = []) (hf : go cf n .flush st = (st', .ok o)) {c : Nat}
    (hd : (st'.effs c).dead = false) (hk : (st'.effs c).kind ≠ .eager) (hl : (st'.effs c).lost = false) :
    (st'.effs c).status = .clean ∧ ∀ p ∈ (st'.effs c).deps, ∀ i, p.sig = .src i → p.ver = st'.sver i := by
  have hI : Inv st' := by have := go_inv (cf := cf) n .flush h; rw [hf] at this; exact this
  have hr' : st'.runs = [] := by have := (go_shape cf n .flush st).nil hr; rw [hf] at this; exact this
  obtain ⟨h1, h2⟩ := flush_empty n hf
  obtain ⟨K, J⟩ := hI.v.eff c hd hk hl
  have hs : (st'.effs c).status = .clean := by
    refine Classical.byContradiction (fun hs => ?_)
    rcases K hs with hm | hm
    · rw [h1] at hm; cases hm
    · rw [h2] at hm; cases hm
  exact ⟨hs, fun p hp i hi => Classical.byContradiction (fun hv => J (by simp [St.runningRx, hr']) p hp i hi hv hs)⟩

/-- **A write makes every effect that depends on the source run again** (reactivity.set.effects-may-write,
  reactivity.owned.nested-effect). `st` is any state in which code writes a new value to source `i`: an event handler, an
  effect of any kind in a flush or at its first run, or a derived in `untrack`; `c` is a live effect that is not running and
  has the source among its dependencies. `s1` is any later state outside every run, whatever happened in between (other
  writes, runs, flushes, exceptions). If a flush then completes, a run of `c` has started since the write, unless `c` was
  destroyed, or its run or a flush that would have run it ended with an exception. -/
theorem written_reruns {n : Nat} {st s1 s2 : St V} {o : Out V} {i c : Nat} {v : V} (h : Inv st) (hi : i < st.ns)
    (hd : (st.effs c).dead = false) (hk : (st.effs c).kind ≠ .eager) (hl : (st.effs c).lost = false) (hr : st.runningRx (.eff c) = false)
    (hc : hasSig (st.effs c).deps (.src i) = true)
    (hs : Later cf (wr i v st) s1) (hid : s1.runs = []) (hf : go cf n .flush s1 = (s2, .ok o)) :
    ∃ l, s2.log = (wr i v st).log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ (s2.effs c).dead = true ∨ Ev.fail c ∈ l) := by
  have hw : Step cf false st (wr i v st) := .wr i v hi
  have hI := hw.one.inv h
  obtain ⟨p, hp, hq⟩ := hasSig_iff.mp hc
  have hsv : (wr i v st).sver i = st.wv + 1 := by unfold wr; rw [(noteWrite_rest i _).2.2.2.2.2.2.2.1]; simp [mark, put, St.emit]
  have hlt : p.ver < st.sver i ∨ p.ver ≤ st.wv := .inr (h.v.depv c p hp i hq)
  have he : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, ∀ s, g { r with status := s } = g r) → g ((wr i v st).effs c) = g (st.effs c) := by
    intro β g hg; unfold wr; rw [(noteWrite_rest i _).1, mark_effs]; split
    · exact hg _ _
    · rfl
  have hstale : Stale c i (wr i v st) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, p, ?_, hq, ?_⟩
    · exact Nat.lt_of_lt_of_le (live_lt h hd) (step_kind hw).1
    · unfold wr; rw [(noteWrite_rest i _).2.2.2.2.1]; exact hi
    · rw [he (·.kind) (fun _ _ => rfl)]; exact hk
    · rw [he (·.lost) (fun _ _ => rfl)]; exact hl
    · rw [shape_running (wr_shape i v st)]; exact hr
    · rw [he (·.deps) (fun _ _ => rfl)]; exact hp
    · rw [hsv]; exact Nat.lt_succ_of_le (h.v.depv c p hp i hq)
  have hfl : Later cf s1 s2 := by have := (go_steps cf n .flush s1).later; rw [hf] at this; exact this
  obtain ⟨l, e, H⟩ := later_waits (hs.trans hfl) hI (log0 := (wr i v st).log) ⟨[], by simp, .inr (.inr (.inr hstale))⟩
  refine ⟨l, e, ?_⟩
  rcases H with H | ⟨_, H⟩ | H | H
  · exact .inl H
  · exact .inr (.inl H)
  · exact .inr (.inr H)
  · obtain ⟨_, _, x3, x4, _, q, x6, x7, x8⟩ := H
    cases hdead : (s2.effs c).dead with
    | true => exact .inr (.inl rfl)
    | false => exact absurd ((flushed_current (hs.inv hI) hid hf hdead x3 x4).2 q x6 i x7) (Nat.ne_of_lt x8)

/-- After a write of a function that `runE` runs, the rest of the run is later: the write of an effect in a flush. -/
theorem write_in_run {n m : Nat} {fl : Bool} {e : Nat} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V}
    (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true)
    (ha : Arrives cf n (st.effs e).fn (beginE e st) (m + 1) (.write u i v k) st') (hc : checkMutation u i st' = none) (hi : i < st'.ns)
    (hv : cf.eqv v (st'.sval i) = false) : Later cf (wr i v st') (go cf (n + 1) (.runE fl e) st).1 := by
  have hw : Later cf (wr i v st') (go cf n (.exec (st.effs e).fn) (beginE e st)).1 := by
    rw [ha.exec]
    show Later cf _ (body cf (go cf m) _ _).1
    simp only [body, next_write hc hi hv]
    exact (go_steps cf m (.eagers (eagerHits i st')) (wr i v st')).later.trans (go_steps cf m _ _).later
  rw [runE_eq hd hf]
  split
  · exact .step hw .endE
  · exact .step hw .endErr

/-- The same for a function that is called outside every reaction. -/
theorem write_in_handler {n m : Nat} {p : Prog V} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V}
    (ha : Arrives cf n p st (m + 1) (.write u i v k) st') (hc : checkMutation u i st' = none) (hi : i < st'.ns)
    (hv : cf.eqv v (st'.sval i) = false) : Later cf (wr i v st') (step cf n (.handler p) st) := by
  simp only [step]
  rw [ha.exec]
  refine .out ?_ _
  show Later cf _ (body cf (go cf m) _ _).1
  simp only [body, next_write hc hi hv]
  exact (go_steps cf m (.eagers (eagerHits i st')) (wr i v st')).later.trans (go_steps cf m _ _).later

end SvelteReactivity.Pkg07Reactivity09
