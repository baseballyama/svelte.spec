/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the microtask queue, the animation frames, and what
  is true in every state that the client reaches.
-/
import SvelteRender.Pkg21StdlibMotion06Tasks

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey at_put callDeferred flip)
open Pkg21StdlibMotion03 (Val)

variable {C : Ctx}

/-! ### The tasks in sequence -/

theorem Mid.shift {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) :
    Mid C M I0 D S.tasks none { S with tasks := [] } := by
  have e : ∀ t, t ∈ S.tasks ++ [] ↔ t ∈ [] ++ S.tasks := fun t => by simp
  exact ⟨(h.core.congr C (S' := { S with tasks := [] }) Rat.le_refl rfl rfl rfl).1, h.len, fun r hr => h.pend r ((e _).1 hr), by simpa using h.nodup, fun r hr => h.begin_ r ((e _).1 hr),
    fun r x hx ha hp hh => (h.task r x hx ha hp hh).imp (fun h => ⟨h.1, (e _).2 h.2⟩) (e _).2, h.play, h.refs, h.base, h.cps,
    fun r hr => h.item r ((e _).1 hr), h.log, h.uniq, h.made⟩

/-- The items of the tasks that run ApplyAnimation are shown. -/
def ApplyOk (S : St) (l : List Task) : Prop := ∀ b mv, Task.apply b mv ∈ l → ∀ x ∈ mv, (x.1, x.2.1) ∈ S.shownIds b

theorem ApplyOk.calm {S S' : St} {l : List Task} (h : ApplyOk S l) (c : Calm S S') : ApplyOk S' l := fun b mv hm x hx => by
  rw [c.skel.shown]; exact h b mv hm x hx

theorem Calm.doc {S S' : St} (c : Calm S S') : S'.doc = S.doc := funext c.skel.dom

theorem apply_fold {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {b : Nat} {par : Nat → Nat} (hb : (C.blocks b).anim = some par) :
    ∀ (mv : List (Nat × Nat × (String → Dbl))) (S : St), Mid C M I0 D rem none S → (∀ x ∈ mv, (x.1, x.2.1) ∈ S.shownIds b) →
    let S' := mv.foldl (applyAnimation C b par) S
    Mid C M I0 D rem none S' ∧ Calm S S' ∧ S'.maps = S.maps ∧
      ∀ x ∈ mv, ∃ S0, (∃ m1 m2, mv = m1 ++ x :: m2 ∧ S0 = measured b (m1.foldl (applyAnimation C b par) S) x) ∧ S0.now = S.now ∧ S0.doc = S.doc ∧
        FlipRun C S0 S' M b x.1 x.2.1 x.2.2 par
  | [], S, h, _ => ⟨h, .refl S, rfl, fun _ h => by cases h⟩
  | m :: mv, S, h, hm => by
    obtain ⟨h1, c1, e1, S0, s0, n0, d0, f0⟩ := applyAnimation_mid h hb m (hm m List.mem_cons_self)
    obtain ⟨h2, c2, e2, f2⟩ := apply_fold hb mv _ h1 fun x hx => by rw [c1.skel.shown]; exact hm x (List.mem_cons_of_mem _ hx)
    refine ⟨h2, c1.trans c2, e2.trans e1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨S0, ⟨[], mv, rfl, s0⟩, n0, d0, f0.mono c2.le⟩
    · obtain ⟨S1, ⟨m1, m2, e, s1⟩, n1, d1, f1⟩ := f2 x hx
      exact ⟨S1, ⟨m :: m1, m2, by rw [e]; rfl, s1⟩, n1.trans c1.now, d1.trans c1.doc, f1⟩

/-- One task. -/
theorem doTask_mid {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {t : Task} (h : Mid C M I0 D (t :: rem) none S)
    (ha : ApplyOk S (t :: rem)) : Mid C M I0 D rem none (doTask C S t) ∧ Calm S (doTask C S t) := by
  cases t with
  | deferred r =>
    obtain ⟨_, _, _, _, _, _, m, c, _⟩ := doTask_deferred h
    exact ⟨m, c⟩
  | begin r =>
    obtain ⟨m, c, _⟩ := doTask_begin h
    exact ⟨m, c⟩
  | apply b mv =>
    have h := h.skip fun r x e _ => by rcases e with e | e <;> cases e
    cases hb : (C.blocks b).anim with
    | none =>
      rw [show doTask C S (.apply b mv) = S by unfold doTask; simp only [hb]]
      exact ⟨h, .refl S⟩
    | some par =>
      rw [show doTask C S (.apply b mv) = mv.foldl (applyAnimation C b par) S by unfold doTask; simp only [hb]]
      obtain ⟨m, c, _⟩ := apply_fold hb mv S h (ha b mv List.mem_cons_self)
      exact ⟨m, c⟩

theorem ApplyOk.tail {S : St} {t : Task} {l : List Task} (h : ApplyOk S (t :: l)) : ApplyOk S l := fun b mv hm => h b mv (List.mem_cons_of_mem _ hm)

theorem tasks_mid {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} : ∀ (l : List Task) (S : St), Mid C M I0 D l none S → ApplyOk S l →
    Mid C M I0 D [] none (l.foldl (doTask C) S) ∧ Calm S (l.foldl (doTask C) S)
  | [], S, h, _ => ⟨h, .refl S⟩
  | t :: l, S, h, ha => by
    obtain ⟨h1, c1⟩ := doTask_mid h ha
    obtain ⟨h2, c2⟩ := tasks_mid l _ h1 (ha.tail.calm c1)
    exact ⟨h2, c1.trans c2⟩

/-- The beginnings of delays queue nothing. -/
theorem begins_mid {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} : ∀ (l : List Task) (S : St), Mid C M I0 D l none S → (∀ t ∈ l, ∃ r, t = Task.begin r) →
    Mid C M I0 D [] none (l.foldl (doTask C) S) ∧ Calm S (l.foldl (doTask C) S) ∧ (l.foldl (doTask C) S).tasks = S.tasks ∧ (l.foldl (doTask C) S).maps = S.maps
  | [], S, h, _ => ⟨h, .refl S, rfl, rfl⟩
  | t :: l, S, h, hl => by
    obtain ⟨r, rfl⟩ := hl t List.mem_cons_self
    obtain ⟨h1, c1, m1, t1⟩ := doTask_begin h
    obtain ⟨h2, c2, t2, m2⟩ := begins_mid l _ h1 fun t ht => hl t (List.mem_cons_of_mem _ ht)
    exact ⟨h2, c1.trans c2, t2.trans t1, m2.trans m1⟩

/-! ### The maps while the queue runs -/

/-- A call of `send` (`w` false) or `receive` with this key waits in the queue. -/
def Waits (C : Ctx) (S : St) (l : List Task) (i : Nat) (κ : Val) (w : Bool) : Prop :=
  ∃ (r : Nat) (x : Run) (n p : Nat), Task.deferred r ∈ l ∧ S.runs[r]? = some x ∧ x.got = .later i (clos w n p) ∧ normKey (keyOf C.H p) = normKey κ

/-- Under each key, both maps are empty, or an entry of either map will be removed: by the calls of its own
    side, or by a call of the other side. -/
def Clears (C : Ctx) (S : St) (l : List Task) : Prop := ∀ i κ, (∀ w, (S.maps i).at w κ = none) ∨ (∀ w, (S.maps i).at w κ ≠ none → Waits C S l i κ w) ∨
  ∃ w, (S.maps i).at w κ = none ∧ Waits C S l i κ w

theorem Waits.step {S S' : St} {t : Task} {l : List Task} {i : Nat} {κ : Val} {w : Bool} (h : Waits C S (t :: l) i κ w) (le : Le S S') :
    Waits C S' l i κ w ∨ ∃ r x n p, t = Task.deferred r ∧ S.runs[r]? = some x ∧ x.got = .later i (clos w n p) ∧ normKey (keyOf C.H p) = normKey κ := by
  obtain ⟨r, x, n, p, h1, h2, h3, h4⟩ := h
  rcases List.mem_cons.1 h1 with e | h1
  · exact .inr ⟨r, x, n, p, e.symm, h2, h3, h4⟩
  · obtain ⟨y, hy, k⟩ := le.runs r x h2
    exact .inl ⟨r, y, n, p, h1, hy, k.got.trans h3, h4⟩

theorem at_norm (st : Pkg21StdlibMotion05.St) (w : Bool) {a b : Val} (h : normKey a = normKey b) : st.at w a = st.at w b := by
  unfold Pkg21StdlibMotion05.St.at; rw [h]

theorem Clears.same {S S' : St} {t : Task} {l : List Task} (h : Clears C S (t :: l)) (le : Le S S') (hm : S'.maps = S.maps) (ht : ∀ r, t ≠ .deferred r) :
    Clears C S' l := fun i κ => by
  have f : ∀ w, Waits C S (t :: l) i κ w → Waits C S' l i κ w := fun w hw => (hw.step le).resolve_right fun ⟨r, _, _, _, e, _⟩ => ht r e
  rw [hm]
  rcases h i κ with h | h | ⟨w, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl fun w hw => f w (h w hw))
  · exact .inr (.inr ⟨w, h1, f w h2⟩)

theorem doTask_clears {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {t : Task} (h : Mid C M I0 D (t :: rem) none S)
    (ha : ApplyOk S (t :: rem)) (hc : Clears C S (t :: rem)) : Clears C (doTask C S t) rem := by
  cases t with
  | begin r =>
    obtain ⟨_, c, m, _⟩ := doTask_begin h
    exact hc.same c.le m fun _ e => by cases e
  | apply b mv =>
    have h' := h.skip fun r x e _ => by rcases e with e | e <;> cases e
    refine hc.same (doTask_mid h ha).2.le ?_ fun _ e => by cases e
    cases hb : (C.blocks b).anim with
    | none => rw [show doTask C S (.apply b mv) = S by unfold doTask; simp only [hb]]
    | some par =>
      rw [show doTask C S (.apply b mv) = mv.foldl (applyAnimation C b par) S by unfold doTask; simp only [hb]]
      exact (apply_fold hb mv S h' (ha b mv List.mem_cons_self)).2.2.1
  | deferred r =>
    obtain ⟨x, i0, w0, p, hx, hg, _, c, hm, _⟩ := doTask_deferred h
    intro i κ
    by_cases hk : i = i0 ∧ normKey κ = normKey (keyOf C.H p)
    · obtain ⟨rfl, hk⟩ := hk
      have get : ∀ w, ((doTask C S (.deferred r)).maps i).at w κ = if w = (if ((S.maps i).at (!w0) κ).isSome then !w0 else w0) then none else (S.maps i).at w κ := fun w => by
        rw [hm]
        dsimp only
        rw [ite_eq_left rfl, at_put, at_norm (S.maps i) (!w0) hk]
        simp only [hk, and_true]
      have f : ∀ w, Waits C S (.deferred r :: rem) i κ w → w ≠ w0 → Waits C (doTask C S (.deferred r)) rem i κ w := fun w hw hne =>
        (hw.step c.le).resolve_right fun ⟨r', x', n, p', e, hx', hg', _⟩ => by
          injection e with e; subst e
          obtain rfl := Option.some.inj (hx.symm.trans hx')
          rw [hg] at hg'; injection hg' with _ e
          exact hne (clos_inj e).1.symm
      have cases' : ∀ w : Bool, w = w0 ∨ w = !w0 := fun w => by cases w <;> cases w0 <;> simp
      have ne : (!w0) ≠ w0 := by cases w0 <;> simp
      cases hs : (S.maps i).at (!w0) κ with
      | none =>
        refine .inl fun w => ?_
        rw [get, hs]
        rcases cases' w with rfl | rfl
        · simp
        · rw [hs]; simp
      | some o =>
        have hoth : ((doTask C S (.deferred r)).maps i).at (!w0) κ = none := by rw [get, hs]; simp
        rcases hc i κ with h | h | ⟨w, h1, h2⟩
        · rw [h] at hs; cases hs
        · exact .inr (.inr ⟨!w0, hoth, f _ (h _ (by rw [hs]; exact fun e => by cases e)) ne⟩)
        · rcases cases' w with rfl | rfl
          · refine .inl fun w' => ?_
            rcases cases' w' with rfl | rfl
            · rw [get, hs, h1]; simp
            · exact hoth
          · rw [h1] at hs; cases hs
    · have get : ∀ w, ((doTask C S (.deferred r)).maps i).at w κ = (S.maps i).at w κ := fun w => by
        rw [hm]
        dsimp only
        split
        · next e =>
          subst e
          rw [at_put, ite_eq_right fun h => hk ⟨rfl, h.2⟩]
        · rfl
      have f : ∀ w, Waits C S (.deferred r :: rem) i κ w → Waits C (doTask C S (.deferred r)) rem i κ w := fun w hw =>
        (hw.step c.le).resolve_right fun ⟨r', x', n, p', e, hx', hg', hk'⟩ => by
          injection e with e; subst e
          obtain rfl := Option.some.inj (hx.symm.trans hx')
          rw [hg] at hg'; injection hg' with e1 e2
          obtain ⟨_, _, rfl⟩ := clos_inj e2
          exact hk ⟨e1.symm, hk'.symm⟩
      rcases hc i κ with h | h | ⟨w, h1, h2⟩
      · exact .inl fun w => by rw [get, h]
      · exact .inr (.inl fun w hw => f w (h w (by rw [← get]; exact hw)))
      · exact .inr (.inr ⟨w, by rw [get, h1], f w h2⟩)

/-- When the queue is empty, so are the maps. (sec-makecrossfadetransition) -/
theorem tasks_clear {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} : ∀ (l : List Task) (S : St), Mid C M I0 D l none S → ApplyOk S l → Clears C S l →
    ∀ i w κ, ((l.foldl (doTask C) S).maps i).at w κ = none
  | [], S, _, _, hc, i, w, κ => by
    rcases hc i κ with h | h | ⟨_, _, _, _, _, _, h, _⟩
    · exact h w
    · cases e : (S.maps i).at w κ with
      | none => exact e
      | some v =>
        obtain ⟨_, _, _, _, h, _⟩ := h w (by rw [e]; exact fun e => by cases e)
        cases h
    · cases h
  | t :: l, S, h, ha, hc, i, w, κ => by
    obtain ⟨h1, c1⟩ := doTask_mid h ha
    exact tasks_clear l _ h1 (ha.tail.calm c1) (doTask_clears h ha hc) i w κ

theorem Ent.clears {S : St} (h : Ent C S) : Clears C { S with tasks := [] } S.tasks := fun i κ => by
  refine .inr (.inl fun w hw => ?_)
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hw
  obtain ⟨r, x, p, h1, h2, _, h4, h5⟩ := h.1 i w κ n hn
  exact ⟨r, x, n, p, h1, h2, h4, h5⟩

/-! ### Time -/

/-- What is true of a state in which no task waits. -/
structure Calmed (C : Ctx) (S : St) : Prop where
  core : Core C S
  tasks : S.tasks = []
  begun : ∀ (r : Nat) (x : Run), S.runs[r]? = some x → x.aborted = none → x.phase ≠ .task
  maps : ∀ i w κ, (S.maps i).at w κ = none

/-- What is true in every state that the client reaches: also, no run is overdue. -/
structure Rest (C : Ctx) (S : St) : Prop extends Calmed C S where
  due : ∀ (r : Nat) (x : Run) d, S.runs[r]? = some x → x.due = some d → S.now < d

theorem due_some {x : Run} {d : Rat} (h : x.due = some d) : x.aborted = none ∧ (x.phase = .delay d ∨ ∃ tm, x.phase = .play tm ∧ d = tm.start + tm.dur.val) := by
  unfold Run.due at h
  split at h
  · next h1 h2 => exact ⟨h1, .inl (by rw [h2]; injection h with h; rw [h])⟩
  · next h1 h2 => exact ⟨h1, .inr ⟨_, h2, by injection h with h; exact h.symm⟩⟩
  · cases h

theorem Soft.due {y y' : Run} (h : Soft y y') {d : Rat} (hd : y'.due = some d) : y.due = some d := by
  obtain ⟨h1, h2⟩ := due_some hd
  unfold Run.due at hd ⊢
  rw [h.phase] at hd
  rw [h.aborted h1]
  rw [h1] at hd
  exact hd

theorem insertDue_perm (a : Nat × Rat) : ∀ l, (insertDue a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold insertDue
    split
    · exact .refl _
    · exact ((insertDue_perm a l).cons b).trans (.swap a b l)

theorem sortDue_perm : ∀ l : List (Nat × Rat), (l.foldr insertDue []).Perm l
  | [] => .refl _
  | a :: l => (insertDue_perm a _).trans ((sortDue_perm l).cons a)

theorem mem_dueRuns {S : St} {T : Rat} {r : Nat} : r ∈ dueRuns S T ↔ ∃ x d, S.runs[r]? = some x ∧ x.due = some d ∧ d ≤ T := by
  unfold dueRuns
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, d⟩, h, rfl⟩
    rw [(sortDue_perm _).mem_iff] at h
    obtain ⟨r, _, h⟩ := List.mem_filterMap.1 h
    split at h
    · next x hx =>
      split at h
      · next d' hd =>
        split at h
        · next hle =>
          injection h with h; injection h with h1 h2
          subst h1; subst h2; exact ⟨x, _, hx, hd, hle⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨x, d, hx, hd, hle⟩
    refine ⟨(r, d), (sortDue_perm _).mem_iff.2 (List.mem_filterMap.2 ⟨r, List.mem_range.2 (run_lt hx), ?_⟩), rfl⟩
    rw [hx]; dsimp only; rw [hd]; dsimp only; rw [ite_eq_left hle]

theorem dueRuns_nodup (S : St) (T : Rat) : (dueRuns S T).Nodup := by
  unfold dueRuns
  dsimp only
  refine ((sortDue_perm _).map _).nodup_iff.2 ?_
  have : ∀ l : List Nat, l.Nodup → ((l.filterMap fun r => match S.runs[r]? with
      | some x => match x.due with
        | some d => if d ≤ T then some (r, d) else none
        | none => none
      | none => none).map (·.1)).Nodup ∧ ∀ a ∈ (l.filterMap fun r => match S.runs[r]? with
      | some x => match x.due with
        | some d => if d ≤ T then some (r, d) else none
        | none => none
      | none => none).map (·.1), a ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨List.nodup_nil, fun _ h => h⟩
    | cons r l ih =>
      intro h
      rw [List.nodup_cons] at h
      obtain ⟨i1, i2⟩ := ih h.2
      rw [List.filterMap_cons]
      split
      · exact ⟨i1, fun a ha => List.mem_cons_of_mem _ (i2 a ha)⟩
      · next v hv =>
        have hv : v.1 = r := by
          split at hv
          · split at hv
            · split at hv
              · injection hv with hv; rw [← hv]
              · cases hv
            · cases hv
          · cases hv
        rw [List.map_cons, List.nodup_cons, hv]
        refine ⟨⟨fun m => h.1 (i2 _ m), i1⟩, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (i2 a ha)
  exact (this _ List.nodup_range).1

/-- During a frame, the runs that are due are those of the list. -/
structure Framing (C : Ctx) (rem : List Nat) (S : St) : Prop extends Calmed C S where
  nodup : rem.Nodup
  due : ∀ (r : Nat) (x : Run) d, S.runs[r]? = some x → x.due = some d → (d ≤ S.now ↔ r ∈ rem)

/-- A step after which the runs other than `r` are as before, or were aborted. -/
theorem Framing.next {S S' : St} {r : Nat} {rem : List Nat} (h : Framing C (r :: rem) S) (c : Core C S') (now : S'.now = S.now) (tasks : S'.tasks = S.tasks) (maps : S'.maps = S.maps)
    (other : ∀ (r' : Nat) (y' : Run), r' ≠ r → S'.runs[r']? = some y' → ∃ y, S.runs[r']? = some y ∧ (y' = y ∨ Soft y y'))
    (self : ∀ y, S'.runs[r]? = some y → (y.aborted = none → y.phase ≠ .task) ∧ ∀ d, y.due = some d → S.now < d) : Framing C rem S' := by
  have hn := h.nodup
  rw [List.nodup_cons] at hn
  refine ⟨⟨c, tasks.trans h.tasks, fun r' y hy ha hp => ?_, fun i w κ => by rw [maps]; exact h.maps i w κ⟩, hn.2, fun r' y d hy hd => ?_⟩
  · by_cases e : r' = r
    · subst e; exact (self y hy).1 ha hp
    · obtain ⟨z, hz, o⟩ := other r' y e hy
      rcases o with rfl | o
      · exact h.begun r' y hz ha hp
      · exact h.begun r' z hz (o.aborted ha) (o.phase ▸ hp)
  · rw [now]
    by_cases e : r' = r
    · subst e
      exact ⟨fun hle => absurd ((self y hy).2 d hd) (Rat.not_lt.2 hle), fun m => absurd m hn.1⟩
    · obtain ⟨z, hz, o⟩ := other r' y e hy
      have hd' : z.due = some d := by
        rcases o with rfl | o
        · exact hd
        · exact o.due hd
      rw [h.due r' z d hz hd', List.mem_cons]
      exact ⟨fun h => h.resolve_left e, .inr⟩

theorem stepDue_frame {S : St} {r : Nat} {rem : List Nat} (h : Framing C (r :: rem) S) : Framing C rem (stepDue C S r) ∧ Le S (stepDue C S r) ∧
    SameSkel S (stepDue C S r) := by
  have quiet : (∀ x, S.runs[r]? = some x → x.due = none) → Framing C rem S := fun hq =>
    h.next h.core rfl rfl rfl (fun _ y' _ hy => ⟨y', hy, .inl rfl⟩) fun y hy => ⟨h.begun r y hy, fun d hd => by rw [hq y hy] at hd; cases hd⟩
  cases hx : S.runs[r]? with
  | none =>
    rw [show stepDue C S r = S by unfold stepDue; simp only [hx]]
    exact ⟨quiet fun x e => (by rw [hx] at e; cases e), .refl S, .refl S⟩
  | some x =>
    cases ha : x.aborted with
    | some w =>
      rw [show stepDue C S r = S by unfold stepDue; simp only [hx, ha, Option.isSome_some, ite_true]]
      refine ⟨quiet fun y e => ?_, .refl S, .refl S⟩
      obtain rfl := Option.some.inj (hx.symm.trans e)
      unfold Run.due; rw [ha]
    | none =>
      have ok := (h.core.runs r x hx).phase
      unfold PhaseOk at ok
      cases hp : x.phase with
      | task => exact absurd hp (h.begun r x hx ha)
      | fin =>
        rw [show stepDue C S r = S by unfold stepDue; simp only [hx, ha, hp, Option.isSome_none, Bool.false_eq_true, ite_false]]
        refine ⟨quiet fun y e => ?_, .refl S, .refl S⟩
        obtain rfl := Option.some.inj (hx.symm.trans e)
        unfold Run.due; rw [ha, hp]
      | delay d =>
        rw [show stepDue C S r = startRun C S r by unfold stepDue; simp only [hx, ha, hp, Option.isSome_none, Bool.false_eq_true, ite_false]]
        rw [hp] at ok
        obtain ⟨cf, W, hc, hi, hd, _⟩ := ok
        have hle : d ≤ S.now := (h.due r x d hx (by unfold Run.due; rw [ha, hp])).2 List.mem_cons_self
        obtain ⟨c, l, e, t, y, hy, hph⟩ := start_core C h.core (cf := cf) ⟨hx, ha, hc, fun h => (by rw [hi] at h; cases h), fun _ => hd ▸ hle⟩
        refine ⟨h.next c e.now t e.maps (fun r' y' hr hy => ?_) (fun z hz => ?_), l, e.skel⟩
        · obtain ⟨y, hy, o⟩ := e.other r' y' hr hy
          exact ⟨y, hy, o.imp id (·.2)⟩
        · obtain rfl := Option.some.inj (hz.symm.trans hy)
          rcases hph with hph | ⟨tm, hph, hlt⟩
          · refine ⟨fun _ e => (by rw [hph] at e; cases e), fun d' hd' => ?_⟩
            obtain ⟨_, h2 | ⟨tm, h2, _⟩⟩ := due_some hd' <;> rw [hph] at h2 <;> cases h2
          · refine ⟨fun _ e => (by rw [hph] at e; cases e), fun d' hd' => ?_⟩
            obtain ⟨_, h2 | ⟨tm', h2, h3⟩⟩ := due_some hd' <;> rw [hph] at h2 <;> cases h2
            rw [h3]; exact hlt
      | play tm =>
        rw [show stepDue C S r = finishRun S r by unfold stepDue; simp only [hx, ha, hp, Option.isSome_none, Bool.false_eq_true, ite_false]]
        rw [hp] at ok
        obtain ⟨cf, W, hc, htm, _, hpos, hfr⟩ := ok
        have hle : tm.start + tm.dur.val ≤ S.now := (h.due r x _ hx (by unfold Run.due; rw [ha, hp])).2 List.mem_cons_self
        obtain ⟨c, l, e, t, y, hy, hph⟩ := finish_play C h.core hx ⟨cf, tm, hc, htm, hle, W, .inl ⟨hpos, hfr⟩⟩
        refine ⟨h.next c e.now t e.maps (fun r' y' hr hy => ?_) (fun z hz => ?_), l, e.skel⟩
        · obtain ⟨y, hy, o⟩ := e.other r' y' hr hy
          exact ⟨y, hy, o.imp id (·.2)⟩
        · obtain rfl := Option.some.inj (hz.symm.trans hy)
          refine ⟨fun _ e => (by rw [hph] at e; cases e), fun d' hd' => ?_⟩
          obtain ⟨_, h2 | ⟨tm, h2, _⟩⟩ := due_some hd' <;> rw [hph] at h2 <;> cases h2

theorem sweep_soft {S : St} {r : Nat} {y : Run} (hy : (sweep C S).runs[r]? = some y) : ∃ x, S.runs[r]? = some x ∧ Soft x y := by
  rw [sweep_get] at hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
  refine ⟨x, hx, ?_⟩
  split
  · exact abort_soft _ x
  · exact .refl x

theorem sweep_calmed {S : St} (h : Calmed C S) : Calmed C (sweep C S) :=
  ⟨(sweep_core h.core).1, h.tasks, fun r y hy ha hp => by
    obtain ⟨x, hx, s⟩ := sweep_soft hy
    exact h.begun r x hx (s.aborted ha) (s.phase ▸ hp), h.maps⟩

theorem sweep_frame {S : St} {rem : List Nat} (h : Framing C rem S) : Framing C rem (sweep C S) :=
  ⟨sweep_calmed h.toCalmed, h.nodup, fun r y d hy hd => by
    obtain ⟨x, hx, s⟩ := sweep_soft hy
    exact h.due r x d hx (s.due hd)⟩

/-- An animation frame: every run that is due starts or ends, and none is overdue afterwards. (sec-transition-run) -/
theorem frame_rest {S : St} (h : Calmed C S) {T : Rat} (hT : S.now ≤ T) : Rest C (frame C S T) ∧ Le S (frame C S T) ∧ (frame C S T).now = T ∧
    ∀ b, (frame C S T).shownIds b = S.shownIds b := by
  obtain ⟨c0, l0⟩ := h.core.congr C (S' := { S with now := T }) hT rfl rfl rfl
  have f0 : Framing C (dueRuns S T) { S with now := T } := ⟨⟨c0, h.tasks, h.begun, h.maps⟩, dueRuns_nodup S T, fun r x d hx hd => by
    rw [mem_dueRuns]
    refine ⟨fun hle => ⟨x, d, hx, hd, hle⟩, fun ⟨x', d', hx', hd', hle⟩ => ?_⟩
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    exact hle⟩
  have key : ∀ (l : List Nat) (S1 : St), Framing C l S1 → Framing C [] (l.foldl (fun S r => sweep C (stepDue C S r)) S1) ∧
      Le S1 (l.foldl (fun S r => sweep C (stepDue C S r)) S1) ∧ (l.foldl (fun S r => sweep C (stepDue C S r)) S1).now = S1.now ∧
      ∀ b, (l.foldl (fun S r => sweep C (stepDue C S r)) S1).shownIds b = S1.shownIds b := by
    intro l
    induction l with
    | nil => exact fun S1 h => ⟨h, .refl S1, rfl, fun _ => rfl⟩
    | cons r l ih =>
      intro S1 h
      obtain ⟨h1, l1, k1⟩ := stepDue_frame h
      have h2 := sweep_frame h1
      obtain ⟨h3, l3, n3, k3⟩ := ih _ h2
      refine ⟨h3, (l1.trans (sweep_core h1.core).2).trans l3, n3.trans ?_, fun b => (k3 b).trans (k1.shown b)⟩
      show (stepDue C S1 r).now = S1.now
      unfold stepDue
      split
      · rfl
      · next x hx =>
        have hn : ∀ S : St, ∀ r, (finishRun S r).now = S.now := fun S r => by
          unfold finishRun
          split
          · rfl
          · dsimp only
            split
            · rfl
            · split
              · rfl
              · split <;> rfl
        split
        · rfl
        · split
          · unfold startRun
            simp only [hx]
            split
            · rfl
            · split
              · rw [hn]; cases x.cp <;> rfl
              · cases x.cp <;> rfl
          · exact hn _ _
          · rfl
  obtain ⟨h1, l1, n1, k1⟩ := key _ _ f0
  refine ⟨⟨h1.toCalmed, fun r x d hx hd => ?_⟩, l0.trans l1, n1, k1⟩
  exact Rat.not_le.1 fun hle => by have := (h1.due r x d hx hd).1 hle; cases this

/-! ### The first state -/

theorem empty_core {S : St} (h : ∀ b, S.blocks b = ⟨[], [], []⟩) (hr : S.runs = []) : Core C S := by
  have hi : ∀ b, S.ids b = [] := fun b => by simp only [St.ids, St.shownIds, St.outIds, h]; rfl
  refine ⟨⟨fun b => by rw [hi]; exact List.nodup_nil, fun b b' p p' hp => (by rw [hi] at hp; cases hp), fun b p hp => (by rw [hi] at hp; cases hp),
    fun b p hp => (by rw [hi] at hp; cases hp), fun b => by simp only [St.shownIds, h]; rfl⟩, fun r x e => (by rw [hr] at e; cases e), fun b i hi => ?_, fun b i hi => ?_, fun b i hi => ?_⟩
    <;> rw [h] at hi <;> cases hi

theorem mount_rest (want : Nat → List Nat) (hw : ∀ b, (want b).Nodup) : Rest C (mount C want) ∧ ∀ b, b < C.n → ((mount C want).shownIds b).map (·.1) = want b := by
  have key : ∀ m, let S := (List.range m).foldl (fun S b => updDom C b (want b) S) ⟨0, 0, 0, fun _ => ⟨[], [], []⟩, [], fun _ => .empty, []⟩
      Core C S ∧ S.runs = [] ∧ (∀ i, S.maps i = .empty) ∧ ∀ b, b < m → (S.shownIds b).map (·.1) = want b := by
    intro m
    induction m with
    | zero => exact ⟨empty_core (fun _ => rfl) rfl, rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro S
      obtain ⟨i1, i2, i3, i4⟩ := ih
      have e : S = updDom C m (want m) ((List.range m).foldl (fun S b => updDom C b (want b) S) ⟨0, 0, 0, fun _ => ⟨[], [], []⟩, [], fun _ => .empty, []⟩) := by
        show (List.range (m + 1)).foldl _ _ = _
        rw [List.range_succ, List.foldl_append]; rfl
      rw [e]
      refine ⟨updDom_core i1 m _ (hw m), i2, i3, fun b hb => ?_⟩
      by_cases hbm : b = m
      · subst hbm; rw [St.shownIds, List.map_map]; exact updDom_shown C _ b _
      · simp only [St.shownIds, updDom_other C _ _ hbm]; exact i4 b (by omega)
  obtain ⟨c, hr, hm, hk⟩ := key C.n
  obtain ⟨c', _⟩ := c.congr C (S' := mount C want) Rat.le_refl rfl rfl rfl
  refine ⟨⟨⟨c', rfl, fun r x e => ?_, fun i w κ => ?_⟩, fun r x d e => ?_⟩, hk⟩
  · rw [show (mount C want).runs = [] from hr] at e; cases e
  · rw [show (mount C want).maps i = .empty from hm i]; cases w <;> rfl
  · rw [show (mount C want).runs = [] from hr] at e; cases e

end Pkg21StdlibMotion06
end SvelteRender
