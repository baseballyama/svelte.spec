/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: a run of the machine makes only the changes of `Change` (`run_steps`), so that the invariant holds after it, and its
  result does not depend on the bound of the depth (`run_det`).
-/
import SvelteStdlib.Pkg20StdlibReactivity10Steps

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Store (upd)

variable {H : User} {b m k : Nat} {w w' : World} {r : Res}

theorem andThen_some {x : Out} {f : Value → World → Out} (h : x.andThen f = some (r, w')) :
    (∃ e, x = some (.err e, w') ∧ r = .err e) ∨ ∃ v w1, x = some (.ok v, w1) ∧ f v w1 = some (r, w') := by
  unfold Out.andThen at h
  split at h
  · cases h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, h⟩

theorem finish_some {y : Why} {x : Out} (h : finish y x = some (r, w')) :
    (∃ v w1, r = .ok v ∧ x = some (.ok v, w1) ∧ w' = w1.note (.ret y v)) ∨ ∃ e w1, r = .err e ∧ x = some (.err e, w1) ∧ w' = w1.note (.threw y) := by
  unfold finish at h
  split at h
  · cases h; exact .inl ⟨_, _, rfl, rfl, rfl⟩
  · cases h; exact .inr ⟨_, _, rfl, rfl, rfl⟩
  · cases h

/-- The result of a run is not changed by a greater bound of the depth. -/
theorem run_mono {k k' : Nat} (hk : k ≤ k') {task : Task} (h : run H k task w = some (r, w')) : run H k' task w = some (r, w') := by
  have A : ∀ {x x' : Out} {f f' : Value → World → Out}, (∀ r w, x = some (r, w) → x' = some (r, w)) → (∀ v w r w', f v w = some (r, w') → f' v w = some (r, w')) →
      ∀ r w', x.andThen f = some (r, w') → x'.andThen f' = some (r, w') := by
    intro x x' f f' h1 h2 r w' h
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · rw [h1 _ _ e1]; rfl
    · rw [h1 _ _ e1]; exact h2 _ _ _ _ e2
  have B : ∀ {y : Why} {x x' : Out}, (∀ r w, x = some (r, w) → x' = some (r, w)) → ∀ r w', finish y x = some (r, w') → finish y x' = some (r, w') := by
    intro y x x' h1 r w' h
    rcases finish_some h with ⟨v, w1, rfl, h9, rfl⟩ | ⟨e, w1, rfl, h9, rfl⟩ <;> rw [h1 _ _ h9] <;> rfl
  have S : ∀ (go go' : Task → World → Out), (∀ t w r w', go t w = some (r, w') → go' t w = some (r, w')) → ∀ t w r w', step H go t w = some (r, w') → step H go' t w = some (r, w') := by
    intro go go' hg t w r w' h
    cases t with
    | call y f args =>
      simp only [step] at h ⊢
      refine B (fun r w h => ?_) _ _ h
      split at h
      · next e => rw [ite_eq_left e]; split at h; exact hg _ _ _ _ h; cases h
      · next e => rw [ite_eq_right e]; exact h
    | body g args =>
      cases g <;> simp only [step] at h ⊢
      case update => exact A (hg _ _) (fun _ _ => hg _ _) _ _ h
      all_goals exact hg _ _ _ _ h
    | code c =>
      cases c <;> simp only [step] at h ⊢
      case ret => exact h
      case throw => exact h
      case call f args c =>
        split at h
        · cases h
        · next e => rw [hg _ _ _ _ e]; exact hg _ _ _ _ h
      case subscribe s run c =>
        split at h
        · cases h
        · next r1 w1 e =>
          cases s with
          | store s =>
            dsimp only at e ⊢
            split at e
            · next h' => rw [ite_eq_left h', hg _ _ _ _ e]; exact hg _ _ _ _ h
            · next h' => rw [ite_eq_right h', e]; exact hg _ _ _ _ h
          | _ => cases e; exact hg _ _ _ _ h
      all_goals exact hg _ _ _ _ h
    | set s v =>
      simp only [step] at h ⊢
      split at h
      · next e => rw [ite_eq_left e]; exact h
      · next e =>
        rw [ite_eq_right e]
        split at h
        · next e => rw [ite_eq_left e]; exact hg _ _ _ _ h
        · next e => rw [ite_eq_right e]; exact h
    | drain =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · exact A (hg _ _) (fun _ _ => hg _ _) _ _ h
    | fire y sid v =>
      simp only [step] at h ⊢
      split at h
      · exact hg _ _ _ _ h
      · split at h
        · next e => rw [ite_eq_left e]; exact hg _ _ _ _ h
        · next e => rw [ite_eq_right e]; exact h
    | sub s t =>
      simp only [step] at h ⊢
      split at h
      · next e =>
        rw [ite_eq_left e]
        exact A (hg _ _) (fun _ _ => A (hg _ _) (fun _ _ _ _ h => h)) _ _ h
      · next e =>
        rw [ite_eq_right e]
        exact A (hg _ _) (fun _ _ _ _ h => h) _ _ h
    | start s =>
      simp only [step] at h ⊢
      split at h
      · split at h
        · next e => rw [ite_eq_left e]; exact h
        · next e => rw [ite_eq_right e]; exact hg _ _ _ _ h
      · exact A (hg _ _) (fun _ _ => hg _ _) _ _ h
    | loop p i =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · split at h
        · next e => rw [ite_eq_left e]; exact A (hg _ _) (fun _ _ => hg _ _) _ _ h
        · next e => rw [ite_eq_right e]; exact h
      · exact h
    | sync p =>
      simp only [step] at h ⊢
      split at h
      · next e => rw [ite_eq_left e]; exact h
      · next e =>
        rw [ite_eq_right e]
        split at h
        · exact h
        · refine A (fun r w h => ?_) (fun _ _ => A (hg _ _) fun _ _ _ _ h => ?_) _ _ h
          · split at h
            · exact h
            · exact hg _ _ _ _ h
          · split at h
            · next e => rw [ite_eq_left e]; exact hg _ _ _ _ h
            · next e => rw [ite_eq_right e]; exact h
    | unsub sid =>
      simp only [step] at h ⊢
      split at h
      · next e =>
        rw [ite_eq_left e]
        split at h
        · exact h
        · exact h
        · exact A (hg _ _) (fun _ _ _ _ h => h) _ _ h
        · exact A (hg _ _) (fun _ _ _ _ h => h) _ _ h
      · next e => rw [ite_eq_right e]; exact h
    | stop p =>
      simp only [step] at h ⊢
      refine A (hg _ _) (fun _ _ => A (fun r w h => ?_) fun _ _ _ _ h => h) _ _ h
      split at h
      · exact h
      · exact hg _ _ _ _ h
    | drop l =>
      simp only [step] at h ⊢
      split at h
      · exact h
      · exact A (hg _ _) (fun _ _ => hg _ _) _ _ h
  have One : ∀ k t w r w', run H k t w = some (r, w') → run H (k + 1) t w = some (r, w') := by
    intro k
    induction k with
    | zero => intro t w r w' h; cases h
    | succ k ih => exact fun t w r w' h => S _ _ ih t w r w' h
  induction hk with
  | refl => exact h
  | step _ ih => exact One _ _ _ _ _ ih

/-- A task has at most one result. -/
theorem run_det {k k' : Nat} {task : Task} {r' : Res} {w2 : World} (h : run H k task w = some (r, w')) (h' : run H k' task w = some (r', w2)) : r = r' ∧ w' = w2 := by
  rcases Nat.le_total k k' with hk | hk
  · have := run_mono hk h; rw [h'] at this; cases this; exact ⟨rfl, rfl⟩
  · have := run_mono hk h'; rw [h] at this; cases this; exact ⟨rfl, rfl⟩

/-! ## The changes of a run -/

/-- The condition in which the algorithms perform a task. -/
def Pre (b : Nat) (w : World) : Task → Prop
  | .call y f args => ∀ m, Change b m w (w.note (.call y f args))
  | .body (.user _) _ | .code _ | .drain => True
  | .body (.set s) args => s < w.nstore ∧ ∃ y, w.log.getLast? = some (.call y (.fn (.set s)) args)
  | .body (.update s) args => s < w.nstore ∧ ∃ y, w.log.getLast? = some (.call y (.fn (.update s)) args)
  | .body (.unsub sid) _ => sid < w.nsub ∧ (w.sub sid).out = true
  | .set s v => s < w.nstore ∧ Origin w.log s v
  | .fire y sid _ => sid < w.nsub ∧ (y = .first sid ∨ y = .deliver sid)
  | .sub s t => s < w.nstore ∧ TgtOk b w s t
  | .start s => s < w.nstore ∧ ∃ a sid t, w.log = a ++ [.join s sid t] ∧ subsAt a s = []
  | .loop p i => b ≤ p ∧ p < w.nper ∧ .ready p ∉ w.log ∧ (w.per p).unsubs.length = i ∧ i ≤ (w.deps p).length ∧
      ∀ sid, sid < w.nsub → ∀ j, (w.sub sid).tgt = .dep p j → (w.per p).unsubs[j]? = some sid
  | .sync p => p < w.nper ∧ (w.per p).started = true
  | .unsub sid => sid < w.nsub ∧ ((w.sub sid).out = true ∨ ∃ p i, (w.sub sid).tgt = .dep p i ∧ .closing p ∈ w.log)
  | .stop p => (w.store (w.per p).store).stop = some (.period p) ∧ (w.store (w.per p).store).subs = []
  | .drop l => ∀ sid, sid ∈ l → sid < w.nsub ∧ ∃ p i, (w.sub sid).tgt = .dep p i ∧ .closing p ∈ w.log

/-- What a task did when it completed normally. -/
def Post (w : World) (v : Value) (w' : World) : Task → Prop
  | .call y f args => ∃ l, w'.log = w.log ++ .call y f args :: l ++ [.ret y v]
  | .sub _ t => ∀ p i, t = .dep p i → (w'.sub w.nsub).tgt = .dep p i ∧ w.nsub < w'.nsub ∧ (w'.per p).vals i ≠ none ∧ (w'.per p).unsubs = (w.per p).unsubs ∧ .ready p ∉ w'.log ∧
      ∀ x, x < w'.nsub → ∀ j, (w'.sub x).tgt = .dep p j → x < w.nsub ∨ x = w.nsub
  | .start s => ∀ ds sg f a, (w.store s).kind = .derived ds sg f a → .ready w.nper ∈ w'.log ∧ (w'.per w.nper).store = s
  | .loop p _ => (w'.per p).unsubs.length = (w'.deps p).length ∧ .ready p ∉ w'.log ∧ ∀ sid, sid < w'.nsub → ∀ j, (w'.sub sid).tgt = .dep p j → (w'.per p).unsubs[j]? = some sid
  | .unsub sid => sid ∉ (w'.store (w.sub sid).store).subs
  | .stop p => .over p ∈ w'.log
  | .drop l => ∀ sid, sid ∈ l → sid ∉ (w'.store (w.sub sid).store).subs
  | _ => True

theorem last_note (w : World) (e : Ev) : (w.note e).log.getLast? = some e := by simp [World.note]

theorem deps_frame (F : Frame b m w w') (V : View w) {p : Nat} (hp : p < w.nper) : w'.deps p = w.deps p := by
  simp only [World.deps, F.store p hp, F.kind _ (V.opened' p hp).2.1]

theorem Frame.mem (F : Frame b m w w') {e : Ev} (h : e ∈ w.log) : e ∈ w'.log := by
  obtain ⟨l, hl⟩ := F.log; rw [hl]; exact List.mem_append_left _ h

theorem run_steps : ∀ (k : Nat) (task : Task) {b m : Nat} {w w' : World} {r : Res}, Inv w → b ≤ w.nper → m ≤ w.nsub → Pre b w task → run H k task w = some (r, w') →
    Steps b m w w' ∧ ∀ v, r = .ok v → Post w v w' task := by
  intro k
  induction k with
  | zero => intro task b m w w' r _ _ _ _ h; cases h
  | succ k ih =>
  intro task b m w w' r I hb hm hp h
  have ⟨L, V, S, Q⟩ := I
  -- a call inside the task
  have goB : ∀ {t : Task} {w1 w2 : World} {r1 : Res} (b1 : Nat), b ≤ b1 → b1 ≤ w1.nper → Steps b m w w1 → Pre b1 w1 t → run H k t w1 = some (r1, w2) →
      Steps b m w w2 ∧ Frame b1 w1.nsub w1 w2 ∧ Inv w2 ∧ ∀ v, r1 = .ok v → Post w1 v w2 t := by
    intro t w1 w2 r1 b1 h3 h4 g hp h
    have I1 := g.inv I
    have F := g.frame I
    obtain ⟨h1, h2⟩ := ih t (b := b1) (m := w1.nsub) I1 h4 (Nat.le_refl _) hp h
    exact ⟨g.trans (h1.mono h3 (Nat.le_trans hm F.nsub)), h1.frame I1, h1.inv I1, h2⟩
  have go : ∀ {t : Task} {w1 w2 : World} {r1 : Res}, Steps b m w w1 → Pre w1.nper w1 t → run H k t w1 = some (r1, w2) →
      Steps b m w w2 ∧ Frame w1.nper w1.nsub w1 w2 ∧ Inv w2 ∧ ∀ v, r1 = .ok v → Post w1 v w2 t :=
    fun g => goB _ (Nat.le_trans hb (g.frame I).nper) (Nat.le_refl _) g
  simp only [run] at h
  cases task with
  | call y f args =>
    simp only [step] at h
    have c := Steps.one (hp m)
    have done : ∀ {w1 : World} {r1 : Res}, Steps b m w w1 → (∃ l, w1.log = (w.note (.call y f args)).log ++ l) → finish y (some (r1, w1)) = some (r, w') →
        Steps b m w w' ∧ ∀ v, r = .ok v → Post w v w' (.call y f args) := by
      rintro w1 r1 g ⟨l, hl⟩ h
      have hc : .call y f args ∈ w1.log := by rw [hl]; simp [World.note]
      rcases finish_some h with ⟨v, w2, rfl, h1, rfl⟩ | ⟨e, w2, rfl, h1, rfl⟩ <;> cases h1
      · refine ⟨.tail g (.note _ _ ?_), fun v' e => ?_⟩
        · cases y <;> first | trivial | exact ⟨f, args, hc⟩
        · cases e; exact ⟨l, by simp [World.note, hl]⟩
      · exact ⟨.tail g (.note _ _ trivial), fun _ h => (nomatch h)⟩
    split at h
    · next hf =>
      cases f with
      | fn g =>
        dsimp only at h
        cases hx : run H k (.body g args) (w.note (.call y (.fn g) args)) with
        | none => rw [hx] at h; cases h
        | some x =>
          obtain ⟨r1, w1⟩ := x
          rw [hx] at h
          have hq : Pre (w.note (.call y (.fn g) args)).nper (w.note (.call y (.fn g) args)) (.body g args) := by
            cases g with
            | user n => trivial
            | set s => exact ⟨of_decide_eq_true hf, y, last_note _ _⟩
            | update s => exact ⟨of_decide_eq_true hf, y, last_note _ _⟩
            | unsub sid => obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf; exact ⟨of_decide_eq_true h1, h2⟩
          obtain ⟨g1, F, _, _⟩ := go c hq hx
          exact done g1 F.log h
      | _ => simp [World.callable] at hf
    · exact done c ⟨[], by simp⟩ h
  | body g args =>
    cases g with
    | user n => exact ⟨(go (.refl w) (by trivial) h).1, fun _ _ => trivial⟩
    | set s => obtain ⟨h1, y, h2⟩ := hp; exact ⟨(go (.refl w) (t := .set _ _) ⟨h1, .inl ⟨y, args, h2, rfl⟩⟩ h).1, fun _ _ => trivial⟩
    | unsub sid => exact ⟨(go (.refl w) (t := .unsub _) ⟨hp.1, .inl hp.2⟩ h).1, fun _ _ => trivial⟩
    | update s =>
      obtain ⟨h1, y, h2⟩ := hp
      simp only [step] at h
      have hq : Pre w.nper w (.call (.upd s) (arg args 0) [(w.store s).value]) := fun _ => .note _ _ ⟨y, args, h2⟩
      refine ⟨?_, fun _ _ => trivial⟩
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · exact (go (.refl w) hq e1).1
      · obtain ⟨g1, F, _, P⟩ := go (.refl w) hq e1
        obtain ⟨l, hl⟩ := P v rfl
        exact (go g1 (t := .set s v) ⟨Nat.lt_of_lt_of_le h1 F.nstore, .inr (.inl (by rw [hl]; exact List.getLast?_concat))⟩ e2).1
  | code c =>
    refine ⟨?_, fun _ _ => trivial⟩
    cases c with
    | ret v => cases h; exact .refl _
    | throw e => cases h; exact .refl _
    | call f args c =>
      simp only [step] at h
      split at h
      · cases h
      · next r1 w1 e => exact (go (go (.refl w) (t := .call .user f args) (fun _ => .note _ _ trivial) e).1 (t := .code _) trivial h).1
    | writable v start c => exact (go (.one (.make w (.writable start) v fun _ _ _ h => (nomatch h))) (t := .code _) trivial h).1
    | derived stores fn init c =>
      refine (go (t := .code _) ?_ trivial h).1
      unfold World.derive; split
      · exact .refl _
      · dsimp only; split <;> first | exact .refl _ | (refine .one (.make _ _ _ fun ds f a h => ?_); cases stores <;> simp [Stores.single, Stores.deps] at h ⊢; simp [← h.1])
    | subscribe s run c =>
      simp only [step] at h
      split at h
      · cases h
      · next r1 w1 e =>
        refine (go (t := .code _) (w1 := w1) ?_ trivial h).1
        split at e
        · split at e
          · next hs => exact (go (.refl w) (t := .sub _ _) ⟨hs, by intro p i h; cases h⟩ e).1
          · cases e; exact .refl _
        · cases e; exact .refl _
    | read v c => exact (go (.refl w) (t := .code _) trivial h).1
  | set s v =>
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [step] at h
    split at h
    · cases h; exact .refl _
    · have c := Steps.one (b := b) (m := m) (.publish w s v hp.1 hp.2)
      split at h
      · exact (go c (t := .drain) trivial h).1
      · cases h; exact c
  | drain =>
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [step] at h
    split at h
    · next e => cases h; exact .one (.clear w e)
    · next sid v e =>
      have c := Steps.one (b := b) (m := m) (.take w sid v e)
      have hs : sid < (w.pop.reach sid v).nsub := by rw [(reach_facts _ _ _).2.2.1]; exact (Q.queue _ (List.mem_iff_getElem?.2 ⟨_, e⟩)).1
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v', w1, e1, e2⟩
      · exact (go c (t := .fire _ _ _) ⟨hs, .inr rfl⟩ e1).1
      · exact (go (go c (t := .fire _ _ _) ⟨hs, .inr rfl⟩ e1).1 (t := .drain) trivial e2).1
  | fire y sid v =>
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [step] at h
    split at h
    · refine (go (.refl w) (t := .call _ _ _) (fun _ => .note _ _ ?_) h).1
      rcases hp.2 with rfl | rfl <;> trivial
    · next p i ht =>
      split at h
      · next hs => exact (go (.refl w) (t := .sync p) ⟨(S.dep sid hp.1 p i ht).1, hs⟩ h).1
      · cases h; exact .refl _
  | sub s t =>
    obtain ⟨hs, ht⟩ := hp
    simp only [step] at h
    have hu : (w.join s t).sub w.nsub = ⟨s, t, false⟩ := by simp [World.join, upd]
    have hR : ∀ p, .ready p ∈ (w.join s t).log → .ready p ∈ w.log := fun p h => by simpa using (join_mem w s t _ (by simp)).1 h
    have hJ : ∀ p x, x < w.nsub + 1 → ∀ j, ((w.join s t).sub x).tgt = .dep p j → x < w.nsub ∨ x = w.nsub := fun p x h _ _ => by omega
    -- `w1` is the state in which the first value was received
    have rest : ∀ {w1 : World} {y : Value}, Steps b m w w1 → w.nsub < w1.nsub → (w1.sub w.nsub).tgt = t →
        (∀ p i, t = .dep p i → (w1.per p).vals i ≠ none ∧ (w1.per p).unsubs = (w.per p).unsubs ∧ .ready p ∉ w1.log ∧ ∀ x, x < w1.nsub → ∀ j, (w1.sub x).tgt = .dep p j → x < w.nsub ∨ x = w.nsub) →
        Out.andThen (run H k (.fire (.first w.nsub) w.nsub y) w1) (fun _ w' => match t with | .user _ => ok (.fn (.unsub w.nsub)) (w'.give w.nsub) | .dep _ _ => ok .undef w') = some (r, w') →
        Steps b m w w' ∧ ∀ v, r = .ok v → Post w v w' (.sub s t) := by
      intro w1 y g1 h1 h2 h3 h
      have G := g1.frame I
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w2, e1, e2⟩
      · exact ⟨(go g1 (t := .fire _ _ _) ⟨h1, .inl rfl⟩ e1).1, fun _ h => (nomatch h)⟩
      · obtain ⟨g2, F, I2, _⟩ := go g1 (t := .fire _ _ _) ⟨h1, .inl rfl⟩ e1
        have h4 := (F.sub _ h1).2
        cases t with
        | user f =>
          cases e2
          exact ⟨.tail g2 (.give _ _ hm (Nat.lt_of_lt_of_le h1 F.nsub) fun p i h => by rw [h4, h2] at h; cases h), fun _ _ p i h => by cases h⟩
        | dep p i =>
          cases e2
          obtain ⟨h5, h6, h7, h8⟩ := h3 p i rfl
          have hp : p < w1.nper := Nat.lt_of_lt_of_le (ht p i rfl).2.1 G.nper
          refine ⟨g2, fun _ _ q j h => ?_⟩
          cases h
          refine ⟨by rw [h4, h2], Nat.lt_of_lt_of_le h1 F.nsub, F.vals p i h5, by rw [(F.per p hp hp).1, h6], fun h => h7 ((F.per p hp hp).2 h), fun x hx j h => ?_⟩
          have hx' := F.recs p hp x hx j h
          exact h8 x hx' j (by rw [← (F.sub x hx').2]; exact h)
    split at h
    · next he =>
      have c := Steps.one (b := b) (m := m) (.join w s t hs he ht)
      have hj : Pre (w.join s t).nper (w.join s t) (.start s) := by
        obtain ⟨es, h1, h2, _⟩ := join_log w s t
        refine ⟨hs, w.log ++ es, w.nsub, t, h1, ?_⟩
        have h0 : subsAt w.log s = [] := by rw [← V.subs]; exact he
        rcases h2 with rfl | ⟨rfl, _⟩
        · simpa using h0
        · rw [subsAt_snoc]; exact h0
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w2, e1, e2⟩
      · exact ⟨(go c hj e1).1, fun _ h => (nomatch h)⟩
      · obtain ⟨g2, F, I2, P⟩ := go c hj e1
        have hO : Outstanding (w.join s t).nper (w.join s t).nsub (w.join s t) s w.nsub [] := by
          refine ⟨by simp [World.join, upd, he], Nat.lt_succ_self _, by rw [hu], fun p i h => ?_⟩
          rw [hu] at h; have := ht p i h; exact ⟨this.2.1, fun h => this.2.2.1 (hR p h)⟩
        obtain ⟨l', K1, K2, K3, K4⟩ := F.kept _ _ _ hO
        have h1 : w.nsub < w2.nsub := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) F.nsub
        have h2 : (w2.sub w.nsub).tgt = t := by rw [(F.sub _ (Nat.lt_succ_self _)).2, hu]
        have hM : ¬ Messy w2.log → ¬ Messy (w.join s t).log := by
          obtain ⟨l, hl⟩ := F.log; exact fun h h' => h (by rw [hl]; exact messy_mono h')
        have hB : Change b m w2 ((w2.begin s (stopOf (w.store s).kind v w.nper)).reach w.nsub (w2.store s).value) := by
          refine .begin w2 s _ w.nsub l' hm K1 (fun h p i ht' => ?_) (fun _ => K4 fun x hx => (nomatch hx)) ?_ (fun p hf => ?_)
          · rw [h2] at ht'
            refine K3 h p i (by rw [hu]; exact ht') (Classical.byContradiction fun h' => ?_)
            obtain ⟨x, hx, hx'⟩ := heard L V (p := p) (i := i) h'
            exact (ht p i ht').2.2.2.2 x hx hx'
          · by_cases hmes : Messy w2.log
            · exact .inr hmes
            · exact .inl (K2 hmes (by simpa [World.join, upd] using (messy_join (hM hmes)).2 he))
          · cases hk : (w.store s).kind with
            | writable f => rw [hk] at hf; simp only [stopOf] at hf; split at hf <;> cases hf
            | derived ds sg f a => rw [hk] at hf; cases hf; exact P v rfl ds sg f a (by simp [World.join, upd, hk])
        obtain ⟨R1, R2, R3, R4, R5, ⟨l0, R6, R7⟩, R8, R9⟩ := reach_facts (w2.begin s (stopOf (w.store s).kind v w.nper)) w.nsub (w2.store s).value
        have hval : ((w2.begin s (stopOf (w.store s).kind v w.nper)).store s).value = (w2.store s).value := by simp [World.begin, upd]
        rw [hval] at e2
        refine rest (.tail g2 hB) (by rw [R3]; exact h1) (by rw [R2]; exact h2) (fun p i e => ?_) e2
        have hp := ht p i e
        have F1 := F.per p hp.2.1 hp.2.1
        refine ⟨?_, by rw [(R8 p).2]; exact F1.1, fun h => ?_, fun x hx j h => ?_⟩
        · rw [R9, ite_eq_left (by rw [← e]; exact h2)]; simp
        · obtain ⟨es, h3, h4⟩ := begin_log w2 s (stopOf (w.store s).kind v w.nper)
          rw [R6, h3] at h; simp only [List.mem_append] at h
          rcases h with (h | h) | h
          · exact hp.2.2.1 (hR p (F1.2 h))
          · rcases h4 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at h
          · exact R7 p h
        · rw [R3] at hx; rw [R2] at h
          have := F.recs p hp.2.1 x hx j h
          exact Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this)
    · next he =>
      have c := Steps.one (b := b) (m := m) (.enter w s t hs he ht)
      obtain ⟨R1, R2, R3, R4, R5, ⟨l0, R6, R7⟩, R8, R9⟩ := reach_facts (w.join s t) w.nsub (w.store s).value
      have hval : ((w.join s t).store s).value = (w.store s).value := by simp [World.join, upd]
      rw [hval] at h
      refine rest c (by rw [R3]; exact Nat.lt_succ_self _) (by rw [R2, hu]) (fun p i e => ?_) h
      refine ⟨?_, (R8 p).2, fun h => ?_, fun x hx j h => ?_⟩
      · rw [R9, hu, ite_eq_left e]; simp
      · rw [R6] at h; exact (List.mem_append.1 h).elim (fun h => (ht p i e).2.2.1 (hR p h)) (R7 p)
      · rw [R3] at hx; exact Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx)
  | start s =>
    obtain ⟨hs, hj⟩ := hp
    simp only [step] at h
    split at h
    · next f hk =>
      refine ⟨?_, fun _ _ ds sg g a h => by rw [hk] at h; cases h⟩
      split at h
      · cases h; exact .refl _
      · exact (go (.refl w) (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) h).1
    · next ds sg f a hk =>
      have hk' : ∃ deps single fn auto, (w.store s).kind = .derived deps single fn auto := ⟨ds, sg, f, a, hk⟩
      have c := Steps.one (b := b) (m := m) (.openPer w s hs hk' hj)
      have I1 := c.inv I
      have hP : (w.openPer s).per w.nper = ⟨s, false, fun _ => none, fun _ => false, [], none⟩ := by simp [World.openPer, upd]
      have hl : Pre w.nper (w.openPer s) (.loop w.nper 0) := by
        refine ⟨Nat.le_refl _, Nat.lt_succ_self _, fun h => ?_, by rw [hP]; rfl, Nat.zero_le _, fun sid hx j h => ?_⟩
        · have h : .ready w.nper ∈ w.log := by simpa [World.openPer] using h
          exact Nat.lt_irrefl _ (S.ready _ h).1
        · exact absurd (S.dep sid hx _ j h).1 (Nat.lt_irrefl _)
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · exact ⟨(goB w.nper hb (Nat.le_succ _) c hl e1).1, fun _ h => (nomatch h)⟩
      · obtain ⟨g1, F, I2, P⟩ := goB w.nper hb (Nat.le_succ _) c hl e1
        obtain ⟨P1, P2, P3⟩ := P v rfl
        have hp : w.nper < w1.nper := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) F.nper
        have g2 := Steps.tail g1 (.ready w1 w.nper hb hp P2 P1 P3)
        obtain ⟨g3, F3, _, _⟩ := go g2 (t := .sync w.nper) ⟨hp, by simp [World.ready, upd]⟩ e2
        refine ⟨g3, fun _ _ _ _ _ _ _ => ⟨F3.mem (by simp [World.ready]), ?_⟩⟩
        rw [F3.store _ hp]
        have := F.store w.nper (Nat.lt_succ_self _); rw [hP] at this
        simp [World.ready, upd, this]
  | loop p i =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    simp only [step] at h
    split at h
    · next e =>
      cases h
      have := List.getElem?_eq_none_iff.1 e
      exact ⟨.refl _, fun _ _ => ⟨by omega, h3, h6⟩⟩
    · next s e =>
      split at h
      · next hs =>
        have hq : Pre b w (.sub s (.dep p i)) := by
          refine ⟨Nat.lt_trans hs (V.opened' p h2).2.1, fun q j h => ?_⟩
          cases h
          refine ⟨h1, h2, h3, e, fun sid hx h => ?_⟩
          have := h6 sid hx i h; rw [List.getElem?_eq_none (Nat.le_of_eq h4)] at this; cases this
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
        · exact ⟨(goB b (Nat.le_refl _) hb (.refl w) hq e1).1, fun _ h => (nomatch h)⟩
        · obtain ⟨g1, F, I1, P⟩ := goB b (Nat.le_refl _) hb (.refl w) hq e1
          obtain ⟨P1, P2, P3, P4, P5, P6⟩ := P v rfl p i rfl
          have hp : p < w1.nper := Nat.lt_of_lt_of_le h2 F.nper
          have hl : (w1.per p).unsubs.length = i := by rw [P4]; exact h4
          have g2 := Steps.tail g1 (.keep w1 p w.nsub h1 hp P5 P2 (by rw [hl]; exact P1) (by rw [hl]; exact P3))
          have hd : (w1.keep p w.nsub).deps p = w.deps p := (deps_congr (w := w1) (w' := w1.keep p w.nsub) (by simp [World.keep, upd]) fun _ => rfl).trans (deps_frame F V h2)
          have hU : ((w1.keep p w.nsub).per p).unsubs = (w.per p).unsubs ++ [w.nsub] := by simp [World.keep, upd, P4]
          have hq : Pre b (w1.keep p w.nsub) (.loop p (i + 1)) := by
            refine ⟨h1, hp, P5, by rw [hU]; simp [h4], by rw [hd]; exact (List.getElem?_eq_some_iff.1 e).1, fun x hx j h => ?_⟩
            rw [hU]
            rcases P6 x hx j h with hx' | rfl
            · have h7 := h6 x hx' j (by rw [← (F.sub x hx').2]; exact h)
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h7).1]; exact h7
            · have h : (w1.sub w.nsub).tgt = _ := h
              rw [P1] at h; cases h; rw [← h4]; simp
          obtain ⟨g3, _, _, P'⟩ := goB (w1 := w1.keep p w.nsub) b (Nat.le_refl _) (Nat.le_trans hb F.nper) g2 hq e2
          exact ⟨g3, P'⟩
      · cases h; exact ⟨.refl _, fun _ h => (nomatch h)⟩
    · cases h; exact ⟨.refl _, fun _ h => (nomatch h)⟩
  | sync p =>
    refine ⟨?_, fun _ _ => trivial⟩
    obtain ⟨h1, h2⟩ := hp
    simp only [step] at h
    split at h
    · cases h; exact .refl _
    · next hn =>
      split at h
      · cases h; exact .refl _
      · next ds sg f a hk =>
        have c := Steps.one (b := b) (m := m) (.sync w p h2 (by simpa using hn))
        -- the call of the callback
        have rest : ∀ {w1 : World}, Steps b m w w1 → Checked w1.log p a →
            (Out.andThen (run H k (.call (.fn p (w1.elems p)) f [if sg then ((w1.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]) w1) fun r w' =>
              if a then run H k (.set (w.per p).store r) w' else ok .undef (w'.setCleanup p (if w'.callable r then some r else none))) = some (r, w') → Steps b m w w' := by
          intro w1 g1 hc h
          have F := g1.frame I
          have hst := F.store p h1
          have hp1 : p < w1.nper := Nat.lt_of_lt_of_le h1 F.nper
          have hs := (V.opened' p h1).2.1
          have hk1 : (w1.store (w1.per p).store).kind = .derived ds sg f a := by rw [hst, F.kind _ hs]; exact hk
          have hq : Pre w1.nper w1 (.call (.fn p (w1.elems p)) f [if sg then ((w1.per p).vals 0).getD .undef else .values p, .fn (.set (w.per p).store), .fn (.update (w.per p).store)]) := by
            intro m'; have := Change.callFn (b := w1.nper) (m := m') w1 p f ds sg a hp1 hk1 hc; rw [hst] at this; exact this
          rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w2, e1, e2⟩
          · exact (go g1 hq e1).1
          · obtain ⟨g2, F2, I2, P⟩ := go g1 hq e1
            have G := g2.frame I
            have hp2 : p < w2.nper := Nat.lt_of_lt_of_le h1 G.nper
            have hk2 : (w2.store (w2.per p).store).kind = .derived ds sg f a := by rw [G.store p h1, G.kind _ hs]; exact hk
            obtain ⟨h3, h4, _⟩ := I2.view.opened' p hp2
            obtain ⟨u, h5⟩ := I2.view.made' _ h4
            split at e2
            · next ha =>
              subst ha
              obtain ⟨l, hl⟩ := P v rfl
              refine (go g2 (t := .set _ _) ⟨by rw [← G.store p h1]; exact h4, .inr (.inr ⟨p, w1.elems p, _, ds, sg, f, u, by rw [hl]; exact List.getLast?_concat, by rw [← G.store p h1]; exact h3, ?_⟩)⟩ e2).1
              rw [← G.store p h1, ← hk2]; exact h5
            · next ha =>
              cases e2
              refine .tail g2 (.setCleanup w2 p _ hp2 ⟨ds, sg, f, ?_⟩)
              rw [hk2]; simpa using ha
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
        · split at e1
          · cases e1
          · exact (go c (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e1).1
        · split at e1
          · cases e1; exact rest c ⟨w.log, [], by simp [World.note], .inl rfl⟩ e2
          · next g hg =>
            obtain ⟨g1, _, _, P⟩ := go c (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e1
            obtain ⟨l, hl⟩ := P v rfl
            refine rest g1 ⟨w.log, .call (.cleanup p) g [] :: l ++ [.ret (.cleanup p) v], by rw [hl]; simp [World.note], .inr ⟨?_, g, l, v, rfl⟩⟩ e2
            cases a with
            | false => rfl
            | true => rw [S.auto p ds sg f hk] at hg; cases hg
  | unsub sid =>
    obtain ⟨hs, ho⟩ := hp
    simp only [step] at h
    have c := Steps.one (b := b) (m := m) (.leave w sid hs ho)
    have F := c.frame I
    have hg : sid ∉ ((w.leave sid).store (w.sub sid).store).subs := by
      rcases leave_eq w sid with ⟨e, h'⟩ | ⟨_, _, T, _⟩
      · rw [e]; exact h'
      · rw [T]; simp
    -- `w1` is the state after the call of the stop function
    have rest : ∀ {w1 : World} {f : Stop}, Steps b m w w1 → sid ∉ (w1.store (w.sub sid).store).subs → (∀ p, f = .period p → .over p ∈ w1.log) → ok .undef (w1.halt (w.sub sid).store f) = some (r, w') →
        Steps b m w w' ∧ ∀ v, r = .ok v → Post w v w' (.unsub sid) := by
      intro w1 f g1 h1 h2 h
      cases h
      refine ⟨.tail g1 (.halt w1 _ f h2), fun _ _ => ?_⟩
      show sid ∉ ((w1.halt (w.sub sid).store f).store (w.sub sid).store).subs
      simpa [World.halt, upd] using h1
    have stay : ∀ {w1 : World}, Frame (w.leave sid).nper (w.leave sid).nsub (w.leave sid) w1 → sid ∉ (w1.store (w.sub sid).store).subs := by
      intro w1 G
      have h1 := G.gone sid (Nat.lt_of_lt_of_le hs F.nsub) (by rw [(F.sub sid hs).1]; exact hg)
      rw [(F.sub sid hs).1] at h1; exact h1
    split at h
    · next he =>
      split at h
      · cases h; exact ⟨c, fun _ _ => hg⟩
      · exact rest c hg (by simp) h
      · next f hf =>
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
        · exact ⟨(go c (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e1).1, fun _ h => (nomatch h)⟩
        · obtain ⟨g1, G, _, _⟩ := go c (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e1
          exact rest g1 (stay G) (by simp) e2
      · next p hf =>
        have I1 := c.inv I
        have hq : Pre (w.leave sid).nper (w.leave sid) (.stop p) := by
          have := (I1.shape.began _ _ (I1.shape.stop _ _ hf)).2
          exact ⟨by rw [this]; exact hf, by rw [this]; exact he⟩
        rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
        · exact ⟨(go c hq e1).1, fun _ h => (nomatch h)⟩
        · obtain ⟨g1, G, _, P⟩ := go c hq e1
          exact rest g1 (stay G) (fun q h => by cases h; exact P v rfl) e2
    · cases h; exact ⟨c, fun _ _ => hg⟩
  | stop p =>
    simp only [step] at h
    have c := Steps.one (b := b) (m := m) (.closing w p hp.1 hp.2)
    have hr := (S.began _ _ (S.stop _ _ hp.1)).1
    have hp' := (S.ready p hr).1
    have hq : Pre w.nper (w.note (.closing p)) (.drop (w.per p).unsubs) := by
      intro sid h
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
      obtain ⟨h1, h2, _⟩ := S.unsubs p j sid hj
      exact ⟨h1, p, j, h2, by simp [World.note]⟩
    rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
    · exact ⟨(go c hq e1).1, fun _ h => (nomatch h)⟩
    · obtain ⟨g1, F1, I1, P⟩ := go c hq e1
      have P := P v rfl
      -- `w2` is the state after the call of the cleanup function
      have rest : ∀ {w2 : World}, Steps b m w w2 → Frame w1.nper w1.nsub w1 w2 → ok .undef (w2.over p) = some (r, w') → Steps b m w w' ∧ ∀ v, r = .ok v → Post w v w' (.stop p) := by
        intro w2 g2 F2 h
        cases h
        have hp1 : p < w1.nper := Nat.lt_of_lt_of_le hp' F1.nper
        refine ⟨.tail g2 (.over w2 p (F2.mem (F1.mem (by simp [World.note]))) fun sid h => ?_), fun _ _ => by show _ ∈ (w2.over p).log; simp [World.over]⟩
        have hU : (w2.per p).unsubs = (w.per p).unsubs := (F2.per p hp1 hp1).1.trans (F1.per p hp' hp').1
        rw [hU] at h
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
        have h1 := (S.unsubs p j sid hj).1
        have h2 : (w1.sub sid).store = (w.sub sid).store := (F1.sub sid h1).1
        have h3 := F2.gone sid (Nat.lt_of_lt_of_le h1 F1.nsub) (by rw [h2]; exact P sid h)
        rw [(F2.sub sid (Nat.lt_of_lt_of_le h1 F1.nsub)).1]; exact h3
      rcases andThen_some e2 with ⟨e, e3, rfl⟩ | ⟨v', w2, e3, e4⟩
      · split at e3
        · cases e3
        · exact ⟨(go g1 (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e3).1, fun _ h => (nomatch h)⟩
      · split at e3
        · cases e3; exact rest g1 (.refl _ _ _) e4
        · obtain ⟨g2, F2, _, _⟩ := go g1 (t := .call _ _ _) (fun _ => .note _ _ (by trivial)) e3
          exact rest g2 F2 e4
  | drop l =>
    simp only [step] at h
    split at h
    · cases h; exact ⟨.refl _, fun _ _ sid h => (nomatch h)⟩
    · next sid l =>
      have h1 := hp sid List.mem_cons_self
      have hq : Pre w.nper w (.unsub sid) := ⟨h1.1, .inr h1.2⟩
      rcases andThen_some h with ⟨e, e1, rfl⟩ | ⟨v, w1, e1, e2⟩
      · exact ⟨(go (.refl w) hq e1).1, fun _ h => (nomatch h)⟩
      · obtain ⟨g1, F1, _, P⟩ := go (.refl w) hq e1
        have hq' : Pre w1.nper w1 (.drop l) := by
          intro x hx
          obtain ⟨h2, p, i, h3, h4⟩ := hp x (List.mem_cons_of_mem _ hx)
          exact ⟨Nat.lt_of_lt_of_le h2 F1.nsub, p, i, by rw [(F1.sub x h2).2]; exact h3, F1.mem h4⟩
        obtain ⟨g2, F2, _, P'⟩ := go g1 hq' e2
        refine ⟨g2, fun v' h x hx => ?_⟩
        have h2 := (hp x hx).1
        rcases List.mem_cons.1 hx with rfl | hx
        · have h3 : (w1.sub x).store = (w.sub x).store := (F1.sub x h2).1
          have := F2.gone x (Nat.lt_of_lt_of_le h2 F1.nsub) (by rw [h3]; exact P v rfl)
          rw [h3] at this; exact this
        · have := P' v' h x hx; rw [(F1.sub x h2).1] at this; exact this

end Pkg20StdlibReactivity10
end SvelteStdlib
