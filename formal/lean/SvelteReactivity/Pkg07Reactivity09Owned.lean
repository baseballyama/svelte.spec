/-
  Annex D.1, package 07-reactivity-09: the owned sources of a run.

  * `run_deps`, `effect_deps`, `derived_deps`: the dependencies of a reaction are the signals that its run read outside
    `untrack` and did not create (reactivity.owned.derived, reactivity.owned.effect-sync, reactivity.owned.nested-effect).
  * `owned_writes_quiet`: a run of an effect in which only sources that it created are written leaves the effect clean and
    not scheduled; `own_write_inert`, `endStatus_blame`: in a run that writes other sources too, a write to an owned source
    never marks the effect, and the end of the run schedules it only for another source (reactivity.owned.effect-sync).

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Check

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-! ### The dependencies of a reaction -/

/-- While a run is in progress, it records exactly the signals that it read outside `untrack` and did not create. -/
theorem run_deps {st : St V} (h : Inv st) {F : Run} (hF : F ∈ st.runs) (s : Sig) :
    hasSig F.acc s = true ↔ Ev.read F.id s false ∈ st.log ∧ Ev.own F.id s ∉ st.log := h.l.acc F hF s

/-- The dependencies of an effect are the signals that its last run, `r`, read outside `untrack` and did not create. -/
theorem effect_deps {st : St V} (h : Inv st) {e r : Nat} (hr : (st.effs e).last = some r) (s : Sig) :
    hasSig (st.effs e).deps s = true ↔ Ev.read r s false ∈ st.log ∧ Ev.own r s ∉ st.log := by
  have := h.l.effs e; rw [hr] at this; exact this.2.2 s

/-- The same for a derived and its last evaluation. -/
theorem derived_deps {st : St V} (h : Inv st) {d r : Nat} (hr : (st.ders d).last = some r) (s : Sig) :
    hasSig (st.ders d).deps s = true ↔ Ev.read r s false ∈ st.log ∧ Ev.own r s ∉ st.log := by
  have := h.l.ders d; rw [hr] at this; exact this.2.2 s

/-- A read of a source is in the log as a read of the innermost run, and gives the current value. -/
theorem read_logged {n : Nat} {u : Bool} {i : Nat} {k : Except (Err V) V → Prog V} {st : St V} {F : Run} {rest : List Run}
    (hr : st.runs = F :: rest) (hi : i < st.ns) : ∃ s1, next cf (go cf (n + 1)) (.read u (.src i) k) st = some (k (.ok (st.sval i)), s1) ∧
      Ev.read F.id (.src i) u ∈ s1.log ∧ s1.sval = st.sval := by
  refine ⟨record u (.src i) st, ?_, ?_, ?_⟩
  · have hg : go cf (n + 1) (.get u (.src i)) st = (record u (.src i) st, .ok (.val (st.sval i))) := by
      show body cf _ _ _ = _
      simp only [body, St.has, hi, decide_true, ite_true]
    simp only [next, hg, asVal]
  · simp [record, hr, St.emit]
  · simp [record, hr, St.emit]

/-- `let x = $state(v)` in a run makes the source an owned source of the run. -/
theorem create_logged {v : V} {st : St V} {F : Run} {rest : List Run} (hr : st.runs = F :: rest) :
    Ev.own F.id (.src st.ns) ∈ (newSrc v st).log := by simp [newSrc, ownS, hr, St.emit]

/-! ### A run of an effect that writes only what it created -/

/-- What holds while run `r` of effect `e` is in progress: `log0` is the log before the run, `w` WriteVersion at its start, `D`
  the dependencies of the effect until then; `l` is what has happened since; `P` holds for the sources that the run creates. -/
structure Fr (P : Nat → Prop) (log0 : List (Ev V)) (D : List Dp) (e r w : Nat) (l : List (Ev V)) (b : St V) : Prop where
  log : b.log = log0 ++ l
  nr : r < b.nr
  lt : e < b.ne
  live : (b.effs e).dead = false
  begun : (b.effs e).begun = true
  kind : (b.effs e).kind ≠ .eager
  deps : (b.effs e).deps = D
  wv : w ≤ b.wv
  runs : ∃ top F rest, b.runs = top ++ F :: rest ∧ F.id = r ∧ F.rx = .eff e ∧ F.start = w ∧ (∀ G ∈ top, G.rx ≠ .eff e) ∧
    (∀ G ∈ top ++ [F], ∀ i ∈ G.ws, ∃ a v, Ev.wrote a i v ∈ l)
  vers : ∀ i, w < b.sver i → ∃ a v, Ev.wrote a i v ∈ l
  quiet : (∀ a i v, Ev.wrote a i v ∈ l → P i) → (b.effs e).status = .clean ∧ e ∉ b.sched ∧ e ∉ b.coll

/-- The run has ended. -/
def Gone (r : Nat) (b : St V) : Prop := r ∉ b.runs.map (·.id) ∧ r < b.nr

variable {P : Nat → Prop}

theorem Fr.running {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {b : St V} (h : Fr P log0 D e r w l b) : b.runningRx (.eff e) = true := by
  obtain ⟨top, F, rest, h1, _, h3, _⟩ := h.runs
  exact running_iff.mpr ⟨F, by rw [h1]; simp, h3⟩

/-- A change creates only sources that did not exist: a source that exists has its owner, if any, in the log already. -/
theorem step_own_old {fl : Bool} {a b : St V} (m : Step cf fl a b) :
    a.ns ≤ b.ns ∧ ∀ r i, i < a.ns → Ev.own r (.src i) ∈ b.log → Ev.own r (.src i) ∈ a.log := by
  have L := Nat.le_refl a.ns
  cases m with
  | say v => exact ⟨L, fun r i _ h => by simpa [St.emit] using h⟩
  | beginD d => exact ⟨L, fun r i _ h => by simpa [beginD, St.emit] using h⟩
  | beginE e => exact ⟨L, fun r i _ h => by simpa [beginE, St.emit] using h⟩
  | newEff | kill | prune | takeUsers => exact ⟨L, fun _ _ _ h => h⟩
  | newSrc v =>
    unfold newSrc ownS; split
    · refine ⟨Nat.le_succ _, fun r i hi h => ?_⟩
      simp only [St.emit, List.mem_append, List.mem_singleton, Ev.own.injEq, Sig.src.injEq] at h
      exact h.resolve_right (fun hh => Nat.ne_of_lt hi hh.2)
    · exact ⟨Nat.le_succ _, fun _ _ _ h => h⟩
  | newDer fn =>
    unfold newDer ownS; split
    · exact ⟨L, fun r i hi h => by simpa [St.emit] using h⟩
    · exact ⟨L, fun _ _ _ h => h⟩
  | attach e => unfold attach; split <;> exact ⟨L, fun _ _ _ h => h⟩
  | record => unfold record; split
              · exact ⟨L, fun r i _ h => by simpa [St.emit] using h⟩
              · exact ⟨L, fun _ _ _ h => h⟩
  | wr j v =>
    unfold wr; rw [(noteWrite_rest j _).2.2.1, (noteWrite_rest j _).2.2.2.2.1]
    exact ⟨L, fun r i _ h => by simpa [mark, put, St.emit] using h⟩
  | endD => unfold endD; split <;> exact ⟨L, fun _ _ _ h => h⟩
  | endE => unfold endE; repeat' split
            all_goals exact ⟨L, fun _ _ _ h => h⟩
  | endErr => unfold endErr; repeat' split
              all_goals first | exact ⟨L, fun _ _ _ h => h⟩ | exact ⟨L, fun r i _ h => by simpa [St.emit] using h⟩
  | drop e => unfold drop; split <;> exact ⟨L, fun _ _ _ h => h⟩
  | settle e => unfold settle drop; repeat' split
                all_goals exact ⟨L, fun _ _ _ h => h⟩

/-- **A write to a source that a run in progress of an effect owns does not mark the effect and does not schedule it**
  (reactivity.owned.effect-sync), whatever code makes the write (the function of the effect, a derived, a child effect), and
  whatever the effect depended on before. -/
theorem own_write_inert {st : St V} {F : Run} {e i : Nat} {v : V} (hF : F ∈ st.runs) (hx : F.rx = .eff e) (ho : Sig.src i ∈ F.own) :
    (wr i v st).effs e = st.effs e ∧ (e ∈ (wr i v st).sched ↔ e ∈ st.sched) ∧ (wr i v st).coll = st.coll := by
  have hown : (put i v st).ownsRunning e i = true :=
    List.any_eq_true.mpr ⟨F, hF, by rw [hx, List.contains_iff_mem.mpr ho]; simp⟩
  have hh : hits i (put i v st) e = false := by unfold hits; rw [hown]; simp
  obtain ⟨e1, _, _, _, _, _, _, _, _, _, e11, e12⟩ := noteWrite_rest i (mark i (put i v st))
  refine ⟨by unfold wr; rw [e1, mark_effs, hh]; rfl, ?_, by unfold wr; rw [e12]; rfl⟩
  unfold wr; rw [e11]
  refine ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hm
  · have := (List.mem_filter.mp hm).2; rw [hh] at this; simp at this

theorem foreign_reach {st : St V} {F : Run} : ∀ (n : Nat) {ps : List Dp} {p : Dp}, p ∈ ps → foreign st F n p.sig = true →
    ∃ j, Sig.src j ∉ F.own ∧ F.start < st.sver j ∧ reach st n ps (.src j) = true := by
  have hs : ∀ {n : Nat} {ps : List Dp} {p : Dp} {i : Nat}, p ∈ ps → p.sig = .src i → foreign st F n (.src i) = true →
      ∃ j, Sig.src j ∉ F.own ∧ F.start < st.sver j ∧ reach st n ps (.src j) = true := by
    intro n ps p i hp hi h
    have h' : (decide (F.start < st.sver i) && !F.own.contains (.src i)) = true := by cases n <;> exact h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h'
    refine ⟨i, fun hm => ?_, h'.1, reach_direct _ _ (hasSig_iff.mpr ⟨p, hp, hi⟩)⟩
    rw [List.contains_iff_mem.mpr hm] at h'; cases h'.2
  intro n
  induction n with
  | zero =>
    intro ps p hp h
    cases hq : p.sig with
    | src i => exact hs hp hq (hq ▸ h)
    | der d => rw [hq] at h; cases h
  | succ n ih =>
    intro ps p hp h
    cases hq : p.sig with
    | src i => exact hs hp hq (hq ▸ h)
    | der d =>
      rw [hq] at h
      obtain ⟨q, hq1, hq2⟩ := List.any_eq_true.mp (show (st.ders d).deps.any (fun p => foreign st F n p.sig) = true from h)
      obtain ⟨j, h1, h2, h3⟩ := ih hq1 hq2
      refine ⟨j, h1, h2, ?_⟩
      simp only [reach, Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨p, hp, by rw [hq]; exact h3⟩)

/-- **If the end of a run schedules the effect, a source that the run does not own is the reason** (reactivity.owned.effect-sync): a
  source `j` that the run wrote, or that was written since it started, and that the effect depends on, directly or through
  deriveds. The effect is `clean` until then, that is, no write marked it (`own_write_inert`). -/
theorem endStatus_blame {st : St V} {F : Run} (h : endStatus st F .clean ≠ .clean) :
    ∃ j, Sig.src j ∉ F.own ∧ (j ∈ F.ws ∨ F.start < st.sver j) ∧ reach st (st.nd + 1) F.acc (.src j) = true := by
  have up : ∀ (n : Nat) (ps : List Dp) (s : Sig), reach st n ps s = true → reach st (n + 1) ps s = true := by
    intro n
    induction n with
    | zero => intro ps s hr; exact reach_direct _ _ hr
    | succ n ih =>
      intro ps s hr
      simp only [reach, Bool.or_eq_true] at hr
      show (hasSig ps s || ps.any _) = true
      rw [Bool.or_eq_true]
      refine hr.imp id (fun hr => ?_)
      obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hr
      refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
      cases hs : p.sig with
      | src i => rw [hs] at hq; cases hq
      | der d => rw [hs] at hq; exact ih _ _ hq
  have W : ∀ {j : Nat}, j ∈ F.ws.filter (fun i => !F.own.contains (.src i)) → j ∈ F.ws ∧ Sig.src j ∉ F.own := by
    intro j hj
    obtain ⟨x, y⟩ := List.mem_filter.mp hj
    refine ⟨x, fun hm => ?_⟩
    rw [List.contains_iff_mem.mpr hm] at y; cases y
  simp only [endStatus] at h
  split at h
  · rename_i hc
    obtain ⟨j, hj, hq⟩ := List.any_eq_true.mp hc
    exact ⟨j, (W hj).2, .inl (W hj).1, reach_direct _ _ hq⟩
  · split at h
    · rename_i hc
      obtain ⟨j, hj, hq⟩ := List.any_eq_true.mp hc
      exact ⟨j, (W hj).2, .inl (W hj).1, up _ _ _ hq⟩
    · split at h
      · rename_i hc
        obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hc
        rw [Bool.and_eq_true] at hq
        obtain ⟨j, h1, h2, h3⟩ := foreign_reach _ hp hq.2
        exact ⟨j, h1, .inr h2, h3⟩
      · exact absurd rfl h

/-- The runs change only in their head, which gets the writes `ws`. -/
theorem Fr.head {l l' : List (Ev V)} {e r w : Nat} {top rest : List Run} {F H H' : Run} {tl : List Run}
    (hs : ∀ x, x ∈ l → x ∈ l') (hr : H :: tl = top ++ F :: rest) (h2 : F.id = r) (h3 : F.rx = .eff e) (h4 : F.start = w)
    (h5 : ∀ G ∈ top, G.rx ≠ .eff e) (h6 : ∀ G ∈ top ++ [F], ∀ i ∈ G.ws, ∃ a v, Ev.wrote a i v ∈ l)
    (e1 : H'.id = H.id) (e2 : H'.rx = H.rx) (e3 : H'.start = H.start) (e4 : ∀ i ∈ H'.ws, i ∈ H.ws ∨ ∃ a v, Ev.wrote a i v ∈ l') :
    ∃ top F rest, H' :: tl = top ++ F :: rest ∧ F.id = r ∧ F.rx = .eff e ∧ F.start = w ∧ (∀ G ∈ top, G.rx ≠ .eff e) ∧
      (∀ G ∈ top ++ [F], ∀ i ∈ G.ws, ∃ a v, Ev.wrote (V := V) a i v ∈ l') := by
  have up : ∀ i, (∃ a v, Ev.wrote a i v ∈ l) → ∃ a v, Ev.wrote a i v ∈ l' := fun i ⟨a, v, h⟩ => ⟨a, v, hs _ h⟩
  cases top with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨[], H', tl, rfl, e1.trans h2, e2.trans h3, e3.trans h4, fun G hG => (by cases hG), fun G hG i hi => ?_⟩
    rw [List.nil_append, List.mem_singleton] at hG; subst hG
    exact (e4 i hi).elim (fun h => up i (h6 H (by simp) i h)) id
  | cons T top =>
    simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨H' :: top, F, rest, rfl, h2, h3, h4, fun G hG => ?_, fun G hG i hi => ?_⟩
    · rcases List.mem_cons.mp hG with rfl | hG
      · rw [e2]; exact h5 H List.mem_cons_self
      · exact h5 G (List.mem_cons_of_mem _ hG)
    · rcases List.mem_cons.mp hG with rfl | hG
      · exact (e4 i hi).elim (fun h => up i (h6 H (by simp) i h)) id
      · exact up i (h6 G (List.mem_cons_of_mem _ hG) i hi)

theorem noteWrite_head (i : Nat) {st : St V} {H : Run} {tl : List Run} (hr : st.runs = H :: tl) :
    ∃ H', (noteWrite i st).runs = H' :: tl ∧ H'.id = H.id ∧ H'.rx = H.rx ∧ H'.start = H.start ∧ ∀ j ∈ H'.ws, j ∈ H.ws ∨ j = i := by
  simp only [noteWrite, hr]
  refine ⟨_, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
  have X : ∀ b : Bool, j ∈ (if b then H.ws ++ [i] else H.ws) → j ∈ H.ws ∨ j = i := by
    intro b; cases b
    · exact .inl
    · intro h; exact (List.mem_append.mp h).imp id List.mem_singleton.mp
  exact X _ hj

/-- The innermost run ends, and its writes go to the run around it: either it is the run `r`, which has ended, or the run `r`
  goes on. -/
theorem Fr.popped {l l' : List (Ev V)} {e r w : Nat} {top rest : List Run} {F H : Run} {tl : List Run} {ws : List Nat}
    (hs : ∀ x, x ∈ l → x ∈ l') (hr : H :: tl = top ++ F :: rest) (h2 : F.id = r) (h3 : F.rx = .eff e) (h4 : F.start = w)
    (h5 : ∀ G ∈ top, G.rx ≠ .eff e) (h6 : ∀ G ∈ top ++ [F], ∀ i ∈ G.ws, ∃ a v, Ev.wrote a i v ∈ l) (hw : ∀ i ∈ ws, i ∈ H.ws) :
    (H = F ∧ tl = rest ∧ top = []) ∨ (H.rx ≠ .eff e ∧ ∃ top F rest, pass ws tl = top ++ F :: rest ∧ F.id = r ∧ F.rx = .eff e ∧ F.start = w ∧
      (∀ G ∈ top, G.rx ≠ .eff e) ∧ (∀ G ∈ top ++ [F], ∀ i ∈ G.ws, ∃ a v, Ev.wrote (V := V) a i v ∈ l')) := by
  cases top with
  | nil => simp only [List.nil_append, List.cons.injEq] at hr; exact .inl ⟨hr.1, hr.2, rfl⟩
  | cons T top =>
    simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, hr⟩ := hr
    refine .inr ⟨h5 H List.mem_cons_self, ?_⟩
    have hH := h6 H (by simp)
    cases tl with
    | nil => cases top <;> cases hr
    | cons K tl' =>
      refine Fr.head (H := K) (H' := { K with ws := K.ws ++ ws }) hs hr h2 h3 h4 (fun G hG => h5 G (List.mem_cons_of_mem _ hG))
        (fun G hG => h6 G (List.mem_cons_of_mem _ hG)) rfl rfl rfl (fun i hi => ?_)
      rcases List.mem_append.mp hi with hi | hi
      · exact .inl hi
      · obtain ⟨a, v, h⟩ := hH i (hw i hi); exact .inr ⟨a, v, hs _ h⟩

theorem Fr.end_ {b : St V} {r : Nat} (hL : InvL b) {F : Run} {rest : List Run} (hr : b.runs = F :: rest) (h : F.id = r) :
    r ∉ rest.map (·.id) := by
  have := hL.nodup; rw [hr, List.map_cons, List.nodup_cons] at this; rw [← h]; exact this.1

/-- A change that leaves the runs, the versions and the record of `e`, and puts `e` in no list. -/
theorem Fr.keep {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {b c : St V} (h : Fr P log0 D e r w l b) {l2 : List (Ev V)}
    (hl : c.log = b.log ++ l2) (hn : c.nr = b.nr) (hne : b.ne ≤ c.ne) (hr : c.runs = b.runs)
    (hv : c.sver = b.sver) (hw : c.wv = b.wv) (e1 : (c.effs e).dead = (b.effs e).dead) (e2 : (c.effs e).begun = (b.effs e).begun)
    (e3 : (c.effs e).kind = (b.effs e).kind) (e4 : (c.effs e).deps = (b.effs e).deps)
    (e5 : (b.effs e).status = .clean → (c.effs e).status = .clean) (e6 : e ∈ c.sched → e ∈ b.sched) (e7 : e ∈ c.coll → e ∈ b.sched ∨ e ∈ b.coll) :
    Fr P log0 D e r w (l ++ l2) c := by
  have down : ∀ a i v, Ev.wrote a i v ∈ l → Ev.wrote a i v ∈ l ++ l2 := fun a i v h => List.mem_append_left _ h
  obtain ⟨top, F, rest, r1, r2, r3, r4, r5, r6⟩ := h.runs
  exact {
    log := by rw [hl, h.log, List.append_assoc]
    nr := by rw [hn]; exact h.nr
    lt := Nat.lt_of_lt_of_le h.lt hne
    live := e1.trans h.live
    begun := e2.trans h.begun
    kind := by rw [e3]; exact h.kind
    deps := e4.trans h.deps
    wv := by rw [hw]; exact h.wv
    runs := ⟨top, F, rest, hr.trans r1, r2, r3, r4, r5, fun G hG i hi => by obtain ⟨a, v, x⟩ := r6 G hG i hi; exact ⟨a, v, down a i v x⟩⟩
    vers := fun i hi => by rw [hv] at hi; obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down a i v x⟩
    quiet := fun hx => by
      obtain ⟨x, y, z⟩ := h.quiet (fun a i v hh => hx a i v (down a i v hh))
      exact ⟨e5 x, fun hm => y (e6 hm), fun hm => (e7 hm).elim y z⟩ }

theorem Fr.drop {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {b : St V} (h : Fr P log0 D e r w l b) (x : Nat) :
    ∃ l', Fr P log0 D e r w l' (drop x b) := by
  unfold Pkg07Reactivity09.drop; split
  · exact ⟨l ++ [], h.keep (l2 := []) (by simp) rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl id (fun hm => (List.mem_filter.mp hm).1)
      (fun hm => .inr (List.mem_filter.mp hm).1)⟩
  · exact ⟨l, h⟩

theorem Fr.ownS {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {b : St V} (h : Fr P log0 D e r w l b) (s : Sig) :
    ∃ l', Fr P log0 D e r w l' (ownS s b) := by
  obtain ⟨top, F, rest, r1, r2, r3, r4, r5, r6⟩ := h.runs
  unfold Pkg07Reactivity09.ownS; split
  · rename_i H tl hr
    have down : ∀ x, x ∈ l → x ∈ l ++ [Ev.own H.id s] := fun x h => List.mem_append_left _ h
    refine ⟨l ++ [.own H.id s], ⟨by simp [St.emit, h.log], h.nr, h.lt, h.live, h.begun, h.kind, h.deps, h.wv, ?_, fun i hi => ?_, fun hx => ?_⟩⟩
    · exact Fr.head (H := H) down (hr.symm.trans r1) r2 r3 r4 r5 r6 rfl rfl rfl (fun i hi => .inl hi)
    · obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down _ x⟩
    · exact h.quiet (fun a i v hh => hx a i v (down _ hh))
  · exact ⟨l, h⟩

/-- **Every primitive change keeps the frame, until the run ends.** -/
theorem step_fr {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {a b : St V} (m : Step cf false a b) (hL : InvL a)
    (hP : ∀ i, i < a.ns → P i → Ev.own r (.src i) ∈ a.log) (h : Fr P log0 D e r w l a) :
    (∃ l', Fr P log0 D e r w l' b) ∨ Gone r b := by
  obtain ⟨top, F, rest, r1, r2, r3, r4, r5, r6⟩ := h.runs
  have K : ∀ {β : Type} (g : ER V → β) (x : Nat) (r : ER V), g r = g (a.effs x) → g (fset a.effs x r e) = g (a.effs e) :=
    fun g x r hg => fset_same_fields g a.effs x r hg e
  cases m with
  | say v => exact .inl ⟨_, h.keep (l2 := [.say v]) rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl id id .inr⟩
  | newSrc v =>
    refine .inl ?_
    unfold newSrc
    refine Fr.ownS (l := l) (b := { a with sval := fset a.sval a.ns v, sver := fset a.sver a.ns 0, ns := a.ns + 1 })
      ⟨h.log, h.nr, h.lt, h.live, h.begun, h.kind, h.deps, h.wv, h.runs, fun i hi => ?_, h.quiet⟩ _
    by_cases hx : i = a.ns
    · subst hx; simp at hi
    · simp only [fset_ne _ _ hx] at hi; exact h.vers i hi
  | newDer fn =>
    refine .inl ?_
    unfold newDer
    exact Fr.ownS (l := l) (b := { a with ders := fset a.ders a.nd { fn := fn, owner := a.ae }, nd := a.nd + 1 })
      ⟨h.log, h.nr, h.lt, h.live, h.begun, h.kind, h.deps, h.wv, h.runs, h.vers, h.quiet⟩ _
  | newEff kind fn =>
    have hne : e ≠ a.ne := Nat.ne_of_lt h.lt
    have hr : (newEff kind fn a).effs e = a.effs e := by simp [newEff, fset_ne _ _ hne]
    refine .inl ⟨_, h.keep (l2 := []) (by simp [newEff]) rfl (Nat.le_succ _) rfl rfl rfl (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
      (by rw [hr]; exact id) (fun hm => ?_) .inr⟩
    simp only [newEff] at hm; split at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · exact absurd (List.mem_singleton.mp hm) hne
    · exact hm
  | attach x =>
    unfold attach; split
    · rename_i p _
      refine .inl ⟨_, h.keep (l2 := []) (by simp [St.setE]) rfl (Nat.le_refl _) rfl rfl rfl (K (·.dead) _ _ (by rfl)) (K (·.begun) _ _ (by rfl))
        (K (·.kind) _ _ (by rfl)) (K (·.deps) _ _ (by rfl)) (fun hc => (K (·.status) _ _ (by rfl)).trans hc) id .inr⟩
    · exact .inl ⟨l, h⟩
  | record u s hs =>
    unfold record; split
    · rename_i H tl hr
      have down : ∀ x, x ∈ l → x ∈ l ++ [Ev.read H.id s u] := fun x h => List.mem_append_left _ h
      refine .inl ⟨l ++ [.read H.id s u], ⟨by simp [St.emit, h.log], h.nr, h.lt, h.live, h.begun, h.kind, h.deps, h.wv, ?_, fun i hi => ?_, fun hx => ?_⟩⟩
      · exact Fr.head (H := H) down (hr.symm.trans r1) r2 r3 r4 r5 r6 rfl rfl rfl (fun i hi => .inl hi)
      · obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down _ x⟩
      · exact h.quiet (fun a i v hh => hx a i v (down _ hh))
    · exact .inl ⟨l, h⟩
  | wr i v hi =>
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := noteWrite_rest i (mark i (put i v a))
    have down : ∀ x, x ∈ l → x ∈ l ++ [Ev.wrote a.ae i v] := fun x h => List.mem_append_left _ h
    have ev : Ev.wrote a.ae i v ∈ l ++ [Ev.wrote a.ae i v] := by simp
    have M : ∀ {β : Type} (g : ER V → β), (∀ r : ER V, ∀ s, g { r with status := s } = g r) → g ((wr i v a).effs e) = g (a.effs e) := by
      intro β g hg; unfold wr; rw [e1, mark_effs]; split
      · exact hg _ _
      · rfl
    refine .inl ⟨l ++ [.wrote a.ae i v], {
      log := by unfold wr; rw [e3]; simp [mark, put, St.emit, h.log]
      nr := by unfold wr; rw [e4]; exact h.nr
      lt := by unfold wr; rw [e7]; exact h.lt
      live := (M (·.dead) (fun _ _ => rfl)).trans h.live
      begun := (M (·.begun) (fun _ _ => rfl)).trans h.begun
      kind := by rw [M (·.kind) (fun _ _ => rfl)]; exact h.kind
      deps := (M (·.deps) (fun _ _ => rfl)).trans h.deps
      wv := by unfold wr; rw [e10]; exact Nat.le_succ_of_le h.wv
      runs := ?_
      vers := ?_
      quiet := ?_ }⟩
    · cases hr : a.runs with
      | nil => rw [r1] at hr; simp at hr
      | cons H tl =>
        obtain ⟨H', n1, n2, n3, n4, n5⟩ := noteWrite_head i (st := mark i (put i v a)) hr
        unfold wr; rw [n1]
        exact Fr.head (H := H) down (hr.symm.trans r1) r2 r3 r4 r5 r6 n2 n3 n4 (fun j hj => (n5 j hj).imp id (fun hh => ⟨a.ae, v, by rw [hh]; exact ev⟩))
    · intro j hj
      have hsv : (wr i v a).sver j = if j = i then a.wv + 1 else a.sver j := by unfold wr; rw [e8]; rfl
      rw [hsv] at hj; split at hj
      · rename_i hh; subst hh; exact ⟨_, _, ev⟩
      · obtain ⟨x, y, z⟩ := h.vers j hj; exact ⟨x, y, down _ z⟩
    · intro hx
      obtain ⟨x, y, z⟩ := h.quiet (fun a i v hh => hx a i v (down _ hh))
      have hF : F ∈ a.runs := by rw [r1]; simp
      obtain ⟨hs, hc, hk⟩ := own_write_inert (v := v) hF r3 ((hL.own F hF _).mpr (r2 ▸ hP i hi (hx _ _ _ ev)))
      exact ⟨by rw [hs]; exact x, fun hm => y (hc.mp hm), fun hm => z (hk ▸ hm)⟩
  | beginD d =>
    have down : ∀ x, x ∈ l → x ∈ l ++ [Ev.start a.nr (.der d)] := fun x h => List.mem_append_left _ h
    refine .inl ⟨l ++ [.start a.nr (.der d)], ⟨by simp [beginD, St.emit, h.log], Nat.lt_succ_of_lt h.nr, h.lt, h.live, h.begun, h.kind, h.deps, h.wv, ?_,
      fun i hi => ?_, fun hx => ?_⟩⟩
    · refine ⟨_ :: top, F, rest, by simp only [beginD, St.emit, r1]; rfl, r2, r3, r4, fun G hG => ?_, fun G hG i hi => ?_⟩
      · rcases List.mem_cons.mp hG with rfl | hG
        · simp
        · exact r5 G hG
      · rcases List.mem_cons.mp hG with rfl | hG
        · cases hi
        · obtain ⟨x, y, z⟩ := r6 G hG i hi; exact ⟨x, y, down _ z⟩
    · obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down _ x⟩
    · exact h.quiet (fun a i v hh => hx a i v (down _ hh))
  | beginE x hf hd =>
    have hne : e ≠ x := by
      intro hh; subst hh
      rcases hf with hf | hf
      · cases hf
      · simp [fresh, h.begun, h.kind] at hf
    have hr : (beginE x a).effs e = a.effs e := by simp [beginE, St.emit, fset_ne _ _ hne]
    have down : ∀ y, y ∈ l → y ∈ l ++ [Ev.start a.nr (.eff x)] := fun x h => List.mem_append_left _ h
    refine .inl ⟨l ++ [.start a.nr (.eff x)], ⟨by simp [beginE, St.emit, h.log], Nat.lt_succ_of_lt h.nr, h.lt, by rw [hr]; exact h.live, by rw [hr]; exact h.begun,
      by rw [hr]; exact h.kind, by rw [hr]; exact h.deps, h.wv, ?_, fun i hi => ?_, fun hx => ?_⟩⟩
    · refine ⟨_ :: top, F, rest, by simp only [beginE, St.emit, r1]; rfl, r2, r3, r4, fun G hG => ?_, fun G hG i hi => ?_⟩
      · rcases List.mem_cons.mp hG with rfl | hG
        · intro hh; injection hh with hh; exact hne hh.symm
        · exact r5 G hG
      · rcases List.mem_cons.mp hG with rfl | hG
        · cases hi
        · obtain ⟨x, y, z⟩ := r6 G hG i hi; exact ⟨x, y, down _ z⟩
    · obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down _ x⟩
    · obtain ⟨p, q, t⟩ := h.quiet (fun a i v hh => hx a i v (down _ hh))
      exact ⟨by rw [hr]; exact p, fun hm => q (List.mem_filter.mp hm).1, fun hm => t (List.mem_filter.mp hm).1⟩
  | endD v =>
    unfold endD; split
    · rename_i id d ae s acc own ws tl hr
      have A := Fr.popped (l' := l) (fun _ h => h) (hr.symm.trans r1) r2 r3 r4 r5 r6 (ws := ws) (fun _ h => h)
      have B := Fr.popped (l' := l) (fun _ h => h) (hr.symm.trans r1) r2 r3 r4 r5 r6 (ws := []) (fun _ h => by cases h)
      have hp : pass [] tl = tl := by cases tl <;> simp [pass]
      rw [hp] at B
      rcases A with ⟨h1, _, _⟩ | ⟨_, A⟩
      · rw [← h1] at r3; cases r3
      rcases B with ⟨h1, _, _⟩ | ⟨_, B⟩
      · rw [← h1] at r3; cases r3
      refine .inl ⟨l, ⟨h.log, h.nr, h.lt, h.live, h.begun, h.kind, h.deps, ?_, ?_, h.vers, h.quiet⟩⟩
      · dsimp only; have := h.wv; split <;> omega
      · cases v with
        | ok _ => exact A
        | error _ => exact B
    · exact .inl ⟨l, h⟩
  | endE =>
    unfold endE; split
    · rename_i H tl hr
      split
      · rename_i x hrx
        rcases Fr.popped (l' := l) (fun _ h => h) (hr.symm.trans r1) r2 r3 r4 r5 r6 (ws := H.ws) (fun _ h => h) with ⟨h1, _, _⟩ | ⟨hne, h1⟩
        · refine .inr ⟨?_, h.nr⟩
          show r ∉ (pass H.ws tl).map (·.id)
          rw [core_ids (pass_core _ _)]
          exact Fr.end_ hL hr (h1 ▸ r2)
        · have hx : e ≠ x := fun hh => hne (hh ▸ hrx)
          dsimp only
          generalize (if (a.effs x).kind = .eager then Status.clean else endStatus a H (a.effs x).status) = s
          refine .inl ⟨l, ⟨h.log, h.nr, h.lt, ?_, ?_, ?_, ?_, h.wv, h1, h.vers, fun hq => ?_⟩⟩ <;> dsimp only <;> rw [fset_ne _ _ hx]
          · exact h.live
          · exact h.begun
          · exact h.kind
          · exact h.deps
          · obtain ⟨p, q, t⟩ := h.quiet hq
            refine ⟨p, ?_, t⟩
            split
            · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨q, hx⟩
            · exact q
      · exact .inl ⟨l, h⟩
    · exact .inl ⟨l, h⟩
  | endErr =>
    unfold endErr; split
    · rename_i H tl hr
      split
      · rename_i x hrx
        have down : ∀ y, y ∈ l → y ∈ l ++ [Ev.fail x] := fun x h => List.mem_append_left _ h
        rcases Fr.popped (l' := l ++ [Ev.fail x]) down (hr.symm.trans r1) r2 r3 r4 r5 r6 (ws := []) (fun _ h => by cases h) with ⟨h1, _, _⟩ | ⟨hne, h1⟩
        · exact .inr ⟨Fr.end_ hL hr (h1 ▸ r2), h.nr⟩
        · have hx : e ≠ x := fun hh => hne (hh ▸ hrx)
          have hp : pass [] tl = tl := by cases tl <;> simp [pass]
          rw [hp] at h1
          refine .inl ⟨l ++ [.fail x], ⟨by simp [St.emit, h.log], h.nr, h.lt, ?_, ?_, ?_, ?_, h.wv, (by exact h1), fun i hi => ?_, fun hq => ?_⟩⟩
          · simp only [St.emit]; rw [fset_ne _ _ hx]; exact h.live
          · simp only [St.emit]; rw [fset_ne _ _ hx]; exact h.begun
          · simp only [St.emit]; rw [fset_ne _ _ hx]; exact h.kind
          · simp only [St.emit]; rw [fset_ne _ _ hx]; exact h.deps
          · obtain ⟨a, v, x⟩ := h.vers i hi; exact ⟨a, v, down _ x⟩
          · simp only [St.emit]; rw [fset_ne _ _ hx]; exact h.quiet (fun a i v hh => hq a i v (down _ hh))
      · exact .inl ⟨l, h⟩
    · exact .inl ⟨l, h⟩
  | kill self x =>
    have hr : (kill self x a).effs e = a.effs e := by simp [kill, h.running]
    exact .inl ⟨_, h.keep (l2 := []) (by simp [kill]) rfl (Nat.le_refl _) rfl rfl rfl (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
      (by rw [hr]; exact id) id .inr⟩
  | drop x => exact .inl (h.drop x)
  | settle x =>
    unfold settle; split
    · refine .inl (Fr.drop (h.keep (c := a.setE x { a.effs x with status := .clean }) (l2 := []) (by simp [St.setE]) rfl (Nat.le_refl _) rfl rfl rfl
        (K (·.dead) _ _ (by rfl)) (K (·.begun) _ _ (by rfl)) (K (·.kind) _ _ (by rfl)) (K (·.deps) _ _ (by rfl)) (fun hc => ?_) id .inr) x)
      by_cases hx : e = x
      · subst hx; simp [St.setE]
      · simp [St.setE, fset_ne _ _ hx, hc]
    · exact .inl ⟨l, h⟩
  | prune =>
    exact .inl ⟨_, h.keep (l2 := []) (by simp [prune]) rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl id (fun hm => (List.mem_filter.mp hm).1) .inr⟩
  | takeUsers =>
    refine .inl ⟨_, h.keep (l2 := []) (by simp [takeUsers]) rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl id (fun hm => (List.mem_filter.mp hm).1) (fun hm => ?_)⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact .inr hm
    · exact .inl (List.contains_iff_mem.mp (List.mem_filter.mp hm).2)

/-- A run that has ended does not start again. -/
theorem step_gone {fl : Bool} {r : Nat} {a b : St V} (m : Step cf fl a b) (h : Gone r a) : Gone r b := by
  obtain ⟨h1, h2⟩ := h
  have S : ∀ {b : St V}, b.runs.map Run.key = a.runs.map Run.key → b.nr = a.nr → Gone r b := by
    intro b hk hn
    refine ⟨?_, by rw [hn]; exact h2⟩
    have := congrArg (List.map (fun x : Nat × Rx × Option Nat × Nat => x.1)) hk
    simp only [List.map_map, Function.comp_def, Run.key] at this
    rw [this]; exact h1
  have P : ∀ {F : Run} {tl l : List Run}, a.runs = F :: tl → l.map Run.core = tl.map Run.core → r ∉ l.map (·.id) := by
    intro F tl l hr hl
    rw [core_ids hl]; rw [hr, List.map_cons, List.mem_cons, not_or] at h1; exact h1.2
  cases m with
  | say | newEff | kill | prune | takeUsers => exact ⟨h1, h2⟩
  | newSrc v => exact S (ownS_shape _ _) (by simp only [newSrc]; exact (ownS_fields _ _).2.2.2.2.1)
  | newDer fn => exact S (ownS_shape _ _) (by simp only [newDer]; exact (ownS_fields _ _).2.2.2.2.1)
  | attach x => exact S (attach_shape _ _) (by unfold attach; split <;> rfl)
  | record u s _ => exact S (record_shape _ _ _) (by unfold record; split <;> rfl)
  | wr i v _ => exact S (wr_shape _ _ _) (by unfold wr; rw [(noteWrite_rest i _).2.2.2.1]; rfl)
  | beginD d => refine ⟨?_, Nat.lt_succ_of_lt h2⟩; simp only [beginD, St.emit, List.map_cons, List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt h2, h1⟩
  | beginE e => refine ⟨?_, Nat.lt_succ_of_lt h2⟩; simp only [beginE, St.emit, List.map_cons, List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt h2, h1⟩
  | endD v =>
    unfold endD; split
    · rename_i hr
      refine ⟨P hr ?_, h2⟩
      split
      · exact pass_core _ _
      · rfl
    · exact ⟨h1, h2⟩
  | endE =>
    unfold endE; split
    · rename_i hr
      split
      · exact ⟨P hr (pass_core _ _), h2⟩
      · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  | endErr =>
    unfold endErr; split
    · rename_i hr
      split
      · exact ⟨P hr rfl, h2⟩
      · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  | drop e => exact S (drop_shape _ _) (by unfold drop; split <;> rfl)
  | settle e =>
    refine S (settle_shape _ _) ?_
    unfold settle; split
    · unfold drop; split <;> rfl
    · rfl

theorem steps_fr {log0 l : List (Ev V)} {D : List Dp} {e r w : Nat} {a b : St V} (m : Steps cf false a b) (hI : Inv a)
    (hP : ∀ i, i < b.ns → P i → Ev.own r (.src i) ∈ b.log) (h : Fr P log0 D e r w l a) :
    (∃ l', Fr P log0 D e r w l' b) ∨ Gone r b := by
  induction m with
  | refl => exact .inl ⟨l, h⟩
  | snoc m s ih =>
    obtain ⟨h1, h2⟩ := step_own_old s
    have hP' := fun i hi hp => h2 r i hi (hP i (Nat.lt_of_lt_of_le hi h1) hp)
    rcases ih hP' with ⟨l', ih⟩ | ih
    · exact step_fr s (m.inv hI).l hP' ih
    · exact .inr (step_gone s ih)

theorem foreign_false {st : St V} {F : Run} (h : ∀ i, F.start < st.sver i → Sig.src i ∈ F.own) : ∀ (n : Nat) (s : Sig), foreign st F n s = false := by
  have hs : ∀ i, (decide (F.start < st.sver i) && !F.own.contains (.src i)) = false := by
    intro i
    by_cases hi : F.start < st.sver i
    · rw [List.contains_iff_mem.mpr (h i hi)]; simp
    · simp [hi]
  intro n
  induction n with
  | zero => intro s; cases s with
    | src i => exact hs i
    | der d => rfl
  | succ n ih => intro s; cases s with
    | src i => exact hs i
    | der d => simp only [foreign, ih]; simp

/-- **A run of an effect in which only sources that it created are written leaves the effect clean, and does not schedule it**
  (reactivity.owned.effect-sync): for every function, whatever it reads, also deriveds created elsewhere that read
  the sources (`foreign_false`), before and after the writes, and whatever child effects it creates and deriveds it
  evaluates. `e` is not an eager effect and is not running. `l` is what happens during the run; `hw`: every
  write in it is to a source that the run created. The first run and every later one, and a write of the function, of a
  derived or of a child effect are the same. -/
theorem owned_writes_quiet {n : Nat} {fl : Bool} {e : Nat} {st s1 : St V} {o : Out V} {l : List (Ev V)} (h : Inv st) (hd : (st.effs e).dead = false)
    (hf : fl = true ∨ fresh (st.effs e) = true) (hk : (st.effs e).kind ≠ .eager)
    (hr : go cf (n + 1) (.runE fl e) st = (s1, .ok o)) (hl : s1.log = st.log ++ l)
    (hw : ∀ a i v, Ev.wrote a i v ∈ l → Ev.own st.nr (.src i) ∈ s1.log) :
    (s1.effs e).status = .clean ∧ e ∉ s1.sched ∧ e ∉ s1.coll ∧ (s1.effs e).last = some st.nr := by
  rw [runE_eq hd hf] at hr
  have hI := beginE_inv h hd hf
  have hst := go_steps cf n (.exec (st.effs e).fn) (beginE e st)
  have hsh := go_shape cf n (.exec (st.effs e).fn) (beginE e st)
  generalize hq : go cf n (.exec (st.effs e).fn) (beginE e st) = q at hr hst hsh
  obtain ⟨q, x⟩ := q
  dsimp only at hr hst hsh
  cases x with
  | error x => cases hr
  | ok x =>
  dsimp only at hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hr, _⟩ := hr
  have hb : (beginE e st).effs e = { st.effs e with status := .clean, begun := true, lost := false } := by simp [beginE, St.emit]
  have h0 : Fr (fun i => Ev.own st.nr (.src i) ∈ q.log) st.log (st.effs e).deps e st.nr st.wv [.start st.nr (.eff e)] (beginE e st) := {
    log := rfl
    nr := Nat.lt_succ_self _
    lt := live_lt h hd
    live := by rw [hb]; exact hd
    begun := by rw [hb]
    kind := by rw [hb]; exact hk
    deps := by rw [hb]
    wv := Nat.le_refl _
    runs := ⟨[], _, st.runs, rfl, rfl, rfl, rfl, fun G hG => (by cases hG), fun G hG i hi => by
      rw [List.nil_append, List.mem_singleton] at hG; subst hG; cases hi⟩
    vers := fun i hi => absurd (h.v.vle i) (Nat.not_le_of_lt hi)
    quiet := fun _ => ⟨by rw [hb], by simp [beginE, St.emit], by simp [beginE, St.emit]⟩ }
  have hIq := hst.inv hI
  obtain ⟨G, tl, g1, g2, _⟩ := hsh.cons rfl
  simp only [Run.key, Prod.mk.injEq] at g2
  rcases steps_fr hst hI (fun _ _ h => h) h0 with ⟨l', H⟩ | H
  · obtain ⟨top, F, rest, r1, r2, r3, r4, r5, r6⟩ := H.runs
    have htop : top = [] := by
      cases top with
      | nil => rfl
      | cons T top =>
        exfalso
        rw [g1] at r1; simp only [List.cons_append, List.cons.injEq] at r1
        exact r5 T List.mem_cons_self (r1.1 ▸ g2.2.1)
    subst htop
    rw [List.nil_append] at r1
    have hlog : s1.log = q.log := by rw [← hr]; unfold endE; rw [r1]; dsimp only; rw [r3]
    have hll : l' = l := by have := H.log; rw [← hlog, hl] at this; exact (List.append_cancel_left this).symm
    subst hll
    have hown : ∀ i, (∃ a v, Ev.wrote a i v ∈ l') → Sig.src i ∈ F.own := by
      intro i ⟨a, v, hh⟩
      have := hw a i v hh; rw [hlog] at this
      exact (hIq.l.own F (by rw [r1]; exact List.mem_cons_self) _).mpr (by rw [r2]; exact this)
    obtain ⟨p, p2, p3⟩ := H.quiet (fun a i v hh => hlog ▸ hw a i v hh)
    have hws : F.ws.filter (fun i => !F.own.contains (.src i)) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi
      rw [List.contains_iff_mem.mpr (hown i (r6 F (by simp) i hi))]; simp
    have hs : endStatus q F .clean = .clean := by
      have hfo := foreign_false (st := q) (F := F) (fun i hi => hown i (H.vers i (by rw [← r4]; exact hi)))
      simp only [endStatus, hws, List.any_nil, hfo, Bool.and_false, Bool.false_eq_true, ite_false]
      simp
    rw [← hr]; unfold endE; rw [r1]; dsimp only; rw [r3]; dsimp only
    rw [p, ite_eq_right H.kind, hs]
    exact ⟨by simp, by simpa using p2, p3, by simp [r2]⟩
  · exact absurd (List.mem_map.mpr ⟨G, by rw [g1]; exact List.mem_cons_self, g2.1⟩) H.1

/-- A flush with nothing to run runs nothing. -/
theorem flush_idle {n : Nat} {st : St V} (h1 : st.sched = []) (h2 : st.coll = []) : (go cf (n + 1) .flush st).1.log = st.log := by
  show (body cf _ _ _).1.log = _
  simp [body, h1, h2]

end SvelteReactivity.Pkg07Reactivity09
