/-
  Annex D.9 (SvelteAsync), work package 08-async-04: what an evaluation with suspension points records
  (`Pkg08Async04.lean`), for every program, every number and order of resumptions, all values and all
  states of the world: its dependencies (async.expr.context-restored,
  async.expr.function-not-restored), the results of `getAbortSignal()` (async.abort.after-await) and
  of the creation of effects (async.script.function-context-lost), and the warning
  `await_reactivity_loss` (async.warn.reactivity-loss and its three companions).
-/
import SvelteAsync.Pkg08Async04Trace

namespace SvelteAsync.Full.Pkg08Async04

open SvelteAsync (Rid)

variable {V : Type}

/-- The creation of an effect (async.script.function-context-lost). -/
def Lab.isEffect : Lab V → Bool
  | .use .effect (.ok _) => true
  | _ => false

/-- What a call of `getAbortSignal()` must give (async.abort.after-await): an error in a function without
  the context; the error `get_abort_signal_after_await` with the context, when the expression has
  passed an await; a signal, when no await has been passed. -/
def SigOk : Trace V → Nat × Lab V → Prop := fun t1 l => ∀ r, l.2 = .sig r →
  (¬ Tracked t1 l.1 ∧ r = .error "get_abort_signal_outside_reaction") ∨
  (Tracked t1 l.1 ∧ OwnAwait t1 ∧ r = .error "get_abort_signal_after_await") ∨
  (Tracked t1 l.1 ∧ ¬ HasAwait t1 ∧ ∃ x, r = .ok x)

/-- What a use of the context of a component must give (async.script.function-context-lost). -/
def UseOk : Trace V → Nat × Lab V → Prop := fun t1 l => ∀ u r, l.2 = .use u r →
  (¬ Tracked t1 l.1 ∧ r = .error u.code) ∨ (Tracked t1 l.1 ∧ r = .ok ())

/-- What holds of every state of an evaluation of `p` (sec-async-dependency-tracking): its trace is a
  trace of `p`, and its records are those that the positions of the trace determine. -/
structure Core (dev : Bool) (p : EP V) (e : E V) : Prop where
  walk : Walk p e.tr (e.ths.map (·.2))
  acts : ∀ i, i < e.ths.length → e.act i = level e.tr i
  num : Numbered e.tr
  bound : ∀ i l, (i, l) ∈ e.tr → i < e.ths.length ∧ ∀ j, l = .spawn j → j < e.ths.length
  sync : e.sync = false ↔ HasAwait e.tr
  deps : ∀ s v, (s, v) ∈ e.deps ↔ At (IsDep s v) e.tr
  once : e.warns ≤ 1
  prod : dev = false → e.warns = 0
  warn : dev = true → (e.warns = 1 ↔ At IsLoss e.tr)
  sigs : All SigOk e.tr
  uses : All UseOk e.tr
  effs : e.effs = e.tr.countP (·.2.isEffect)

/-- The code has stopped (sec-async-dependency-tracking): it waits, or it has ended. -/
def EP.stopped : EP V → Bool
  | .ret _ | .throw _ | .await _ _ _ | .join _ _ _ => true
  | _ => false

/-! ## Threads -/

theorem code_lt {e : E V} {i : Nat} {q : EP V} (h : e.code i = some q) : i < e.ths.length := by
  simp only [E.code, Option.map_eq_some_iff] at h
  obtain ⟨a, h, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 h).1

theorem code_map {e : E V} {i : Nat} {q : EP V} (h : e.code i = some q) : (e.ths.map (·.2))[i]? = some q := by
  rw [List.getElem?_map]; exact h

theorem move_same {e : E V} {i : Nat} (h : i < e.ths.length) (l : Lab V) (q : EP V) :
    (e.ths.set i ((e.act i).after i l, q))[i]? = some ((e.act i).after i l, q) := List.getElem?_set_self h

theorem hasAwait_cons (l : Nat × Lab V) (t : Trace V) : HasAwait (l :: t) ↔ l.2.isAw = true ∨ HasAwait t := by
  simp [HasAwait]

/-- Two evaluations whose threads and traces are the same (sec-async-dependency-tracking). -/
theorem act_congr {e e' : E V} {i : Nat} (h : e'.ths[i]? = e.ths[i]?) : e'.act i = e.act i ∧ e'.code i = e.code i := by
  simp [E.act, E.code, h]

/-- **One step of a thread** (sec-async-dependency-tracking) other than a call of an async function: it
  preserves the relation between the records and the trace. -/
theorem Core.step {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) {i : Nat} {l : Lab V} {q : EP V} (hi : i < e.ths.length)
    (hl : ∀ j, l ≠ .spawn j) (hw : Walk p ((i, l) :: e.tr) ((e.ths.map (·.2)).set i q)) {sync : Bool} {deps : List (Key × V)}
    {warns : Nat} {free : Bool} {effs : Nat} (h1 : sync = false ↔ HasAwait ((i, l) :: e.tr))
    (h2 : ∀ s v, (s, v) ∈ deps ↔ IsDep s v e.tr (i, l) ∨ (s, v) ∈ e.deps) (h3 : warns ≤ 1) (h4 : dev = false → warns = 0)
    (h5 : dev = true → (warns = 1 ↔ IsLoss e.tr (i, l) ∨ e.warns = 1)) (h6 : SigOk e.tr (i, l)) (h7 : UseOk e.tr (i, l))
    (h8 : effs = e.effs + if l.isEffect then 1 else 0) :
    Core dev p { e.move i l q with sync := sync, deps := deps, warns := warns, free := free, effs := effs } where
  walk := by simpa [E.move, List.map_set] using hw
  acts i' hi' := by
    simp only [E.move, List.length_set] at hi'
    show ((((e.ths.set i ((e.act i).after i l, q))[i']?).map (·.1)).getD {}) = level ((i, l) :: e.tr) i'
    rw [level_other hl]
    by_cases h : i' = i
    · subst h
      rw [move_same hi]
      simp [c.acts i' hi]
    · rw [List.getElem?_set_ne (Ne.symm h), ite_eq_right h, ← c.acts i' hi']; rfl
  num := numbered_cons.2 ⟨fun j hj => absurd hj (hl j), c.num⟩
  bound i' l' h := by
    simp only [E.move, List.length_set]
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hi, fun j hj => absurd hj (hl j)⟩
    · exact c.bound i' l' h
  sync := h1
  deps s v := by
    show _ ↔ At _ ((i, l) :: e.tr)
    rw [at_cons, ← c.deps]; exact h2 s v
  once := h3
  prod := h4
  warn hd := by
    show _ ↔ At _ ((i, l) :: e.tr)
    rw [at_cons, ← c.warn hd]; exact h5 hd
  sigs := (all_cons _ _ _).2 ⟨h6, c.sigs⟩
  uses := (all_cons _ _ _).2 ⟨h7, c.uses⟩
  effs := by
    show _ = List.countP _ ((i, l) :: e.tr)
    rw [h8, List.countP_cons, c.effs]

/-- A step that is neither a read, nor a call that needs the context, changes no record
  (sec-async-dependency-tracking). -/
theorem Core.plain {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) {i : Nat} {l : Lab V} {q : EP V} (hi : i < e.ths.length)
    (hl : ∀ j, l ≠ .spawn j) (hw : Walk p ((i, l) :: e.tr) ((e.ths.map (·.2)).set i q)) (h1 : ∀ s h v, l ≠ .rd s h v)
    (h2 : ∀ r, l ≠ .sig r) (h3 : ∀ u r, l ≠ .use u r) :
    Core dev p { e.move i l q with sync := e.sync && !l.isAw } := by
  have he : l.isEffect = false := by
    cases l with
    | use u r => exact absurd rfl (h3 u r)
    | _ => rfl
  refine c.step hi hl hw ?_ (fun s v => ?_) c.once c.prod (fun _ => ?_) ?_ ?_ (by simp [he, E.move])
  · rw [hasAwait_cons, ← c.sync]
    cases l.isAw <;> cases e.sync <;> simp
  · simp [IsDep, h1, E.move]
  · simp [IsLoss, h1, E.move]
  · exact fun r hr => absurd hr (h2 r)
  · exact fun u r hr => absurd hr (h3 u r)

/-- The new thread of a call has a number that is not in use (sec-async-dependency-tracking). -/
theorem Core.fresh {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) : Fresh e.tr e.ths.length := by
  intro i l h
  obtain ⟨h1, h2⟩ := c.bound i l h
  exact ⟨Nat.ne_of_lt h1, fun hl => Nat.lt_irrefl _ (h2 _ hl)⟩

/-- **A call of an async function** (sec-async-dependency-tracking). -/
theorem Core.fork {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) {i : Nat} {f : EP V} {k : Nat → EP V}
    (hc : e.code i = some (.spawn f k)) : Core dev p (e.fork i f (k e.ths.length)) := by
  have hi := code_lt hc
  have hlen : (e.fork i f (k e.ths.length)).ths.length = e.ths.length + 1 := by simp [E.fork]
  refine
    { walk := ?_, acts := fun i' hi' => ?_, num := ?_, bound := fun i' l' h => ?_, sync := ?_, deps := fun s v => ?_, once := c.once
      prod := c.prod, warn := fun hd => ?_, sigs := (all_cons _ _ _).2 ⟨fun r h => by simp at h, c.sigs⟩
      uses := (all_cons _ _ _).2 ⟨fun u r h => by simp at h, c.uses⟩, effs := by simp [E.fork, Lab.isEffect, c.effs] }
  · have := Walk.spawn c.walk (code_map hc)
    simpa [E.fork, List.map_set] using this
  · rw [hlen] at hi'
    show ((((e.ths.set i (e.act i, k e.ths.length) ++ [((e.act i).callee, f)])[i']?).map (·.1)).getD {}) = level ((i, .spawn e.ths.length) :: e.tr) i'
    simp only [level]
    by_cases h : i' = e.ths.length
    · subst h
      rw [List.getElem?_append_right (by simp)]
      simp [c.acts i hi]
    · have h' : i' < e.ths.length := by omega
      rw [List.getElem?_append_left (by simpa using h'), ite_eq_right h]
      by_cases hii : i' = i
      · subst hii
        rw [List.getElem?_set_self hi, ← c.acts _ hi]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hii), ← c.acts _ h']; rfl
  · refine numbered_cons.2 ⟨fun j hj => ?_, c.num⟩
    simp only [Lab.spawn.injEq] at hj
    subst hj
    exact ⟨by omega, by omega, c.fresh⟩
  · rw [hlen]
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨by omega, fun j hj => by simp only [Lab.spawn.injEq] at hj; omega⟩
    · obtain ⟨h1, h2⟩ := c.bound i' l' h
      exact ⟨by omega, fun j hj => by have := h2 j hj; omega⟩
  · show _ ↔ HasAwait ((i, .spawn e.ths.length) :: e.tr)
    rw [hasAwait_cons]; simpa [Lab.isAw, E.fork] using c.sync
  · show _ ↔ At _ ((i, .spawn e.ths.length) :: e.tr)
    rw [at_cons, ← c.deps]; simp [IsDep, E.fork]
  · show _ ↔ At _ ((i, .spawn e.ths.length) :: e.tr)
    rw [at_cons, ← c.warn hd]; simp [IsLoss, E.fork]

theorem Core.lost {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) {i : Nat} (hi : i < e.ths.length) :
    (e.act i).lost = true ↔ ¬ Tracked e.tr i := by
  rw [c.acts i hi, level_lost c.num, Tracked, Classical.not_not]

/-- **A read** (async.expr.context-restored, async.warn.reactivity-loss). -/
theorem Core.read {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) (W : World V) (hW : W.dev = dev) {i : Nat} {s : Key} {h : How}
    {k : V → EP V} (hc : e.code i = some (.read s h k)) (v : V) : Core dev p (noteRead W i s h v (k v) e) := by
  have hi := code_lt hc
  have hlo := c.lost hi
  have key : dev = true → ((W.dev && lossAt e i s h && !((e.act i).past || ((e.act i).body || (e.act i).outer))) = true ↔ IsLoss e.tr (i, .rd s h v)) := by
    intro hd
    have hd' : (e.deps.any (fun d => decide (d.1 = s)) = false) ↔ ∀ v', ¬ At (IsDep s v') e.tr := by
      rw [List.any_eq_false]
      constructor
      · intro hx v' hv
        exact absurd (hx _ ((c.deps s v').2 hv)) (by simp)
      · rintro hx ⟨s', v'⟩ hm
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hx v' ((c.deps _ v').1 hm)
    have hw : InFunctionAfter Lab.isWatched e.tr i → InFunctionAfter Lab.isAw e.tr i :=
      After.mono (fun l => by cases l <;> simp [Lab.isWatched, Lab.isAw])
    simp only [lossAt, hW, hd, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hd']
    rw [c.acts i hi, level_lost c.num, level_wat c.num, ← Bool.not_eq_true, level_ign c.num, ← Bool.not_eq_true, Bool.or_eq_true,
      level_past c.num, level_loop c.num, not_or]
    constructor
    · rintro ⟨⟨⟨⟨⟨rfl, _⟩, h2⟩, _⟩, h4⟩, h3, h5⟩
      exact ⟨s, v, rfl, h2, h3, h5, h4⟩
    · rintro ⟨s', v', he, h2, h3, h5, h4⟩
      simp only [Lab.rd.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨⟨⟨⟨⟨rfl, hw h2⟩, h2⟩, fun hx => h3 hx.past⟩, h4⟩, h3, h5⟩
  refine c.step hi (by simp) (.rd v c.walk (code_map hc)) ?_ (fun s' v' => ?_) ?_ (fun hd => ?_) (fun hd => ?_)
    (fun r hr => by simp at hr) (fun u r hr => by simp at hr) (by simp [Lab.isEffect, E.move])
  · rw [hasAwait_cons]; simpa [Lab.isAw, E.move] using c.sync
  · simp only [IsDep, Lab.rd.injEq]
    by_cases hh : h = .plain
    · cases ho : (e.act i).lost with
      | true => simp [hlo.1 ho]
      | false =>
        have : Tracked e.tr i := Classical.not_not.1 (fun x => by simpa [ho] using hlo.2 x)
        simp only [hh, and_self, ↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq, this, and_true, true_and]
        constructor
        · rintro (x | ⟨rfl, rfl⟩)
          · exact .inr x
          · exact .inl ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | x)
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl x
    · simp [hh]
  · have := c.once; split <;> omega
  · simp only [hW, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact c.prod hd
  · rw [← key hd]
    split
    · next hx => exact iff_of_true rfl (.inl hx)
    · next hx => exact ⟨.inr, fun h => h.resolve_left hx⟩

/-! ## A synchronous segment -/

/-- What a segment leaves as it is (sec-async-dependency-tracking): the threads that it does not run. -/
theorem exec_frame (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V), i < e.ths.length →
    e.ths.length ≤ (exec W q i e).ths.length ∧ ∀ i' < e.ths.length, i' ≠ i → (exec W q i e).ths[i']? = e.ths[i']?
  | .read s h k, i, e, hi => by
    simp only [exec]
    have := exec_frame W (k (if (e.act i).lost then W.glob s else W.view s)) i
      (noteRead W i s h (if (e.act i).lost then W.glob s else W.view s) (k (if (e.act i).lost then W.glob s else W.view s)) e)
      (by simpa [noteRead, E.move] using hi)
    simp only [noteRead, E.move, List.length_set] at this
    exact ⟨this.1, fun i' h1 h2 => (this.2 i' h1 h2).trans (List.getElem?_set_ne (Ne.symm h2))⟩
  | .getSig k, i, e, hi => by
    simp only [exec]
    generalize getAbortSignal _ _ = r
    have := exec_frame W (k r) i (e.move i (.sig r) (k r)) (by simpa [E.move] using hi)
    simp only [E.move, List.length_set] at this
    exact ⟨this.1, fun i' h1 h2 => (this.2 i' h1 h2).trans (List.getElem?_set_ne (Ne.symm h2))⟩
  | .use u k, i, e, hi => by
    simp only [exec]
    split
    · have := exec_frame W (k (.error u.code)) i (e.move i (.use u (.error u.code)) (k (.error u.code))) (by simpa [E.move] using hi)
      simp only [E.move, List.length_set] at this
      exact ⟨this.1, fun i' h1 h2 => (this.2 i' h1 h2).trans (List.getElem?_set_ne (Ne.symm h2))⟩
    · have := exec_frame W (k (.ok ())) i
        { e.move i (.use u (.ok ())) (k (.ok ())) with effs := if u = .effect then e.effs + 1 else e.effs } (by simpa [E.move] using hi)
      simp only [E.move, List.length_set] at this
      exact ⟨this.1, fun i' h1 h2 => (this.2 i' h1 h2).trans (List.getElem?_set_ne (Ne.symm h2))⟩
  | .mark b k, i, e, hi => by
    simp only [exec]
    have := exec_frame W k i (e.move i (.mark b) k) (by simpa [E.move] using hi)
    simp only [E.move, List.length_set] at this
    exact ⟨this.1, fun i' h1 h2 => (this.2 i' h1 h2).trans (List.getElem?_set_ne (Ne.symm h2))⟩
  | .spawn f k, i, e, hi => by
    simp only [exec]
    have hl : (e.fork i f (k e.ths.length)).ths.length = e.ths.length + 1 := by simp [E.fork]
    have h1 := exec_frame W f e.ths.length (e.fork i f (k e.ths.length)) (by omega)
    have h2 := exec_frame W (k e.ths.length) i (exec W f e.ths.length (e.fork i f (k e.ths.length))) (by omega)
    refine ⟨by omega, fun i' h3 h4 => ?_⟩
    rw [h2.2 i' (by omega) h4, h1.2 i' (by omega) (by omega)]
    simp only [E.fork]
    rw [List.getElem?_append_left (by simpa using h3), List.getElem?_set_ne (Ne.symm h4)]
  | .ret _, _, _, _ => ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | .throw _, _, _, _ => ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | .await _ _ _, _, _, _ => ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | .join _ _ _, _, _, _ => ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

/-- The code of the caller after a call and the first segment of the called function
  (sec-async-dependency-tracking). -/
theorem fork_code (W : World V) {i : Nat} {e : E V} (hi : i < e.ths.length) (f q : EP V) :
    (exec W f e.ths.length (e.fork i f q)).ths[i]? = some (e.act i, q) := by
  have hl : (e.fork i f q).ths.length = e.ths.length + 1 := by simp [E.fork]
  rw [(exec_frame W f e.ths.length (e.fork i f q) (by omega)).2 i (by omega) (by omega)]
  simp only [E.fork]
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_self hi]

theorem fork_new {i : Nat} {e : E V} (f q : EP V) : (e.fork i f q).ths[e.ths.length]? = some ((e.act i).callee, f) := by
  simp only [E.fork]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem code_of {e : E V} {i : Nat} {a : Act} {q : EP V} (h : e.ths[i]? = some (a, q)) : e.code i = some q ∧ e.act i = a := by
  simp [E.code, E.act, h]

/-- A segment passes no await (sec-async-dependency-tracking). -/
theorem exec_trace (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V),
    (∃ r, (exec W q i e).tr = r ++ e.tr ∧ ∀ l ∈ r, l.2.isAw = false) ∧ (exec W q i e).sync = e.sync
  | .read s h k, i, e => by
    simp only [exec]
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W (k (if (e.act i).lost then W.glob s else W.view s)) i
      (noteRead W i s h (if (e.act i).lost then W.glob s else W.view s) (k (if (e.act i).lost then W.glob s else W.view s)) e)
    exact ⟨⟨r ++ [_], by rw [h1]; simp only [noteRead, E.move, List.append_assoc]; rfl, fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · exact h2 l hl
      · rw [List.mem_singleton.1 hl]; rfl⟩, h3⟩
  | .getSig k, i, e => by
    simp only [exec]
    generalize getAbortSignal _ _ = x
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W (k x) i (e.move i (.sig x) (k x))
    exact ⟨⟨r ++ [_], by rw [h1]; simp only [E.move, List.append_assoc]; rfl, fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · exact h2 l hl
      · rw [List.mem_singleton.1 hl]; rfl⟩, h3⟩
  | .use u k, i, e => by
    simp only [exec]
    split
    · obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W (k (.error u.code)) i (e.move i (.use u (.error u.code)) (k (.error u.code)))
      exact ⟨⟨r ++ [_], by rw [h1]; simp only [E.move, List.append_assoc]; rfl, fun l hl => by
        rcases List.mem_append.1 hl with hl | hl
        · exact h2 l hl
        · rw [List.mem_singleton.1 hl]; rfl⟩, h3⟩
    · obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W (k (.ok ())) i
        { e.move i (.use u (.ok ())) (k (.ok ())) with effs := if u = .effect then e.effs + 1 else e.effs }
      exact ⟨⟨r ++ [_], by rw [h1]; simp only [E.move, List.append_assoc]; rfl, fun l hl => by
        rcases List.mem_append.1 hl with hl | hl
        · exact h2 l hl
        · rw [List.mem_singleton.1 hl]; rfl⟩, h3⟩
  | .mark b k, i, e => by
    simp only [exec]
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W k i (e.move i (.mark b) k)
    exact ⟨⟨r ++ [_], by rw [h1]; simp only [E.move, List.append_assoc]; rfl, fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · exact h2 l hl
      · rw [List.mem_singleton.1 hl]; rfl⟩, h3⟩
  | .spawn f k, i, e => by
    simp only [exec]
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := exec_trace W f e.ths.length (e.fork i f (k e.ths.length))
    obtain ⟨⟨r', h1', h2'⟩, h3'⟩ := exec_trace W (k e.ths.length) i (exec W f e.ths.length (e.fork i f (k e.ths.length)))
    exact ⟨⟨r' ++ (r ++ [_]), by rw [h1', h1]; simp only [E.fork, List.append_assoc]; rfl, fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · exact h2' l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact h2 l hl
      · rw [List.mem_singleton.1 hl]; rfl⟩, h3'.trans h3⟩
  | .ret _, _, _ => ⟨⟨[], rfl, by simp⟩, rfl⟩
  | .throw _, _, _ => ⟨⟨[], rfl, by simp⟩, rfl⟩
  | .await _ _ _, _, _ => ⟨⟨[], rfl, by simp⟩, rfl⟩
  | .join _ _ _, _, _ => ⟨⟨[], rfl, by simp⟩, rfl⟩

theorem ownAwait_append {t : Trace V} (h : OwnAwait t) (r : Trace V) : OwnAwait (r ++ t) :=
  let ⟨m, x, h⟩ := h; ⟨m, x, List.mem_append_right _ h⟩

/-- The segment that runs with the context follows an await of the expression, if anything has been
  awaited (async.abort.after-await). -/
def Resumed (t : Trace V) (i : Nat) : Prop := HasAwait t → Tracked t i → OwnAwait t

theorem Resumed.append {t : Trace V} {i : Nat} (h : Resumed t i) {r : Trace V} (hr : ∀ l ∈ r, l.2.isAw = false) :
    Resumed (r ++ t) i := by
  rintro ⟨l, hl, hx⟩ ht
  refine ownAwait_append (h ⟨l, ?_, hx⟩ (fun ha => ht (ha.append r))) r
  rcases List.mem_append.1 hl with hl | hl
  · rw [hr l hl] at hx; simp at hx
  · exact hl

/-- **A synchronous segment** (sec-async-dependency-tracking) preserves the relation between the records
  and the trace. -/
theorem exec_core {dev : Bool} {p : EP V} (W : World V) (hW : W.dev = dev) : ∀ (q : EP V) (i : Nat) (e : E V), Core dev p e →
    e.code i = some q → Resumed e.tr i → Core dev p (exec W q i e)
  | .read s h k, i, e, c, hc, hr => by
    simp only [exec]
    have hi := code_lt hc
    exact exec_core W hW _ i _ (c.read W hW hc _) (code_of (move_same hi _ _)).1 (hr.append (r := [_]) (by simp [Lab.isAw]))
  | .getSig k, i, e, c, hc, hr => by
    simp only [exec]
    have hi := code_lt hc
    have hlo := c.lost hi
    refine exec_core W hW _ i _ ?_ (code_of (move_same hi _ _)).1 (hr.append (r := [_]) (by simp [Lab.isAw]))
    refine c.step (sync := e.sync) (deps := e.deps) (warns := e.warns) (free := e.free) (effs := e.effs) hi (by simp)
      (.sig _ c.walk (code_map hc)) ?_ (fun s v => by simp [IsDep]) c.once c.prod (fun _ => by simp [IsLoss]) ?_
      (fun u r hr => by simp at hr) (by simp [Lab.isEffect])
    · rw [hasAwait_cons]; simpa [Lab.isAw] using c.sync
    · rintro r he
      simp only [Lab.sig.injEq] at he
      subst he
      cases ho : (e.act i).lost with
      | true => exact .inl ⟨hlo.1 ho, rfl⟩
      | false =>
        have ht : Tracked e.tr i := Classical.not_not.1 (fun x => by simpa [ho] using hlo.2 x)
        cases hs : e.sync with
        | false => exact .inr (.inl ⟨ht, hr (c.sync.1 hs) ht, rfl⟩)
        | true => exact .inr (.inr ⟨ht, fun x => by simpa [hs] using c.sync.2 x, W.id, rfl⟩)
  | .use u k, i, e, c, hc, hr => by
    simp only [exec]
    have hi := code_lt hc
    have hlo := c.lost hi
    split
    · next ho =>
      refine exec_core W hW _ i _ ?_ (code_of (move_same hi _ _)).1 (hr.append (r := [_]) (by simp [Lab.isAw]))
      refine c.step (sync := e.sync) (deps := e.deps) (warns := e.warns) (free := e.free) (effs := e.effs) hi (by simp)
        (.use _ c.walk (code_map hc)) ?_ (fun s v => by simp [IsDep]) c.once c.prod (fun _ => by simp [IsLoss])
        (fun r hr => by simp at hr) ?_ (by cases u <;> simp [Lab.isEffect])
      · rw [hasAwait_cons]; simpa [Lab.isAw] using c.sync
      · intro u' r he
        simp only [Lab.use.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inl ⟨hlo.1 ho, rfl⟩
    · next ho =>
      have ht : Tracked e.tr i := Classical.not_not.1 (fun x => ho (hlo.2 x))
      refine exec_core W hW _ i _ ?_ (code_of (move_same hi _ _)).1 (hr.append (r := [_]) (by simp [Lab.isAw]))
      refine c.step (sync := e.sync) (deps := e.deps) (warns := e.warns) (free := e.free) hi (by simp)
        (.use _ c.walk (code_map hc)) ?_ (fun s v => by simp [IsDep]) c.once c.prod (fun _ => by simp [IsLoss])
        (fun r hr => by simp at hr) ?_ (by cases u <;> simp [Lab.isEffect])
      · rw [hasAwait_cons]; simpa [Lab.isAw] using c.sync
      · intro u' r he
        simp only [Lab.use.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inr ⟨ht, rfl⟩
  | .mark b k, i, e, c, hc, hr => by
    simp only [exec]
    have hi := code_lt hc
    refine exec_core W hW _ i _ ?_ (code_of (move_same hi _ _)).1 (hr.append (r := [_]) (by simp [Lab.isAw]))
    have := c.plain hi (by simp) (.mark c.walk (code_map hc)) (by simp) (by simp) (by simp)
    simpa [Lab.isAw, E.move] using this
  | .spawn f k, i, e, c, hc, hr => by
    simp only [exec]
    have hi := code_lt hc
    have h1 : Resumed (e.fork i f (k e.ths.length)).tr e.ths.length := by
      intro h ht
      refine ownAwait_append (hr ?_ (fun ha => ht (.called (t2 := []) rfl ha))) [_]
      simpa [E.fork, hasAwait_cons, Lab.isAw] using h
    have c1 := exec_core W hW f e.ths.length _ (c.fork hc) (code_of (fork_new _ _)).1 h1
    refine exec_core W hW (k e.ths.length) i _ c1 (code_of (fork_code W hi _ _)).1 ?_
    obtain ⟨⟨r, h2, h3⟩, _⟩ := exec_trace W f e.ths.length (e.fork i f (k e.ths.length))
    rw [h2]
    exact (hr.append (r := [_]) (by simp [Lab.isAw])).append h3
  | .ret _, _, _, c, _, _ => c
  | .throw _, _, _, c, _, _ => c
  | .await _ _ _, _, _, c, _, _ => c
  | .join _ _ _, _, _, c, _, _ => c

/-- A segment runs until the thread, and every function that was called, waits or has ended
  (sec-async-dependency-tracking). -/
theorem exec_stops (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V), e.code i = some q → ∀ i' q', i' = i ∨ e.ths.length ≤ i' →
    (exec W q i e).code i' = some q' → q'.stopped = true := by
  have base : ∀ {q : EP V} {i : Nat} {e : E V}, q.stopped = true → e.code i = some q → ∀ i' q', i' = i ∨ e.ths.length ≤ i' →
      e.code i' = some q' → q'.stopped = true := by
    rintro q i e hs hc i' q' (rfl | h) hq
    · rw [hc] at hq; cases hq; exact hs
    · exact absurd (code_lt hq) (by omega)
  intro q
  induction q with
  | ret v => exact fun i e hc => base rfl hc
  | throw v => exact fun i e hc => base rfl hc
  | await m x k => exact fun i e hc => base rfl hc
  | join j m k => exact fun i e hc => base rfl hc
  | read s h k ih =>
    intro i e hc i' q' hi' hq
    simp only [exec] at hq
    exact ih _ i _ (code_of (move_same (code_lt hc) _ _)).1 i' q' (by simpa [noteRead, E.move] using hi') hq
  | getSig k ih =>
    intro i e hc i' q' hi' hq
    simp only [exec] at hq
    exact ih _ i _ (code_of (move_same (code_lt hc) _ _)).1 i' q' (by simpa [E.move] using hi') hq
  | use u k ih =>
    intro i e hc i' q' hi' hq
    simp only [exec] at hq
    split at hq
    · exact ih _ i _ (code_of (move_same (code_lt hc) _ _)).1 i' q' (by simpa [E.move] using hi') hq
    · exact ih _ i _ (code_of (move_same (code_lt hc) _ _)).1 i' q' (by simpa [E.move] using hi') hq
  | mark b k ih =>
    intro i e hc i' q' hi' hq
    simp only [exec] at hq
    exact ih i _ (code_of (move_same (code_lt hc) _ _)).1 i' q' (by simpa [E.move] using hi') hq
  | spawn f k ihf ih =>
    intro i e hc i' q' hi' hq
    simp only [exec] at hq
    have hi := code_lt hc
    have hl : (e.fork i f (k e.ths.length)).ths.length = e.ths.length + 1 := by simp [E.fork]
    by_cases h : i' = i ∨ (exec W f e.ths.length (e.fork i f (k e.ths.length))).ths.length ≤ i'
    · exact ih _ i _ (code_of (fork_code W hi _ _)).1 i' q' h hq
    · have h1 := (exec_frame W f e.ths.length (e.fork i f (k e.ths.length)) (by omega)).1
      rw [(act_congr ((exec_frame W (k e.ths.length) i _ (by omega)).2 i' (by omega) (by omega))).2] at hq
      exact ihf _ _ (code_of (fork_new _ _)).1 i' q' (by omega) hq

/-! ## Every state of an evaluation -/

theorem Core.wake {dev : Bool} {p : EP V} {e : E V} (c : Core dev p e) (W : World V) (hW : W.dev = dev) {i : Nat} (m : AwK)
    (r : Except String V) (q : EP V) (hi : i < e.ths.length)
    (hw : Walk p ((i, .aw m r) :: e.tr) ((e.ths.map (·.2)).set i q)) : Core dev p (e.wake W i m r q) := by
  refine exec_core W hW q i _ ?_ (code_of (move_same hi _ _)).1 (fun _ ht => ?_)
  · have := c.plain hi (by simp) hw (by simp) (by simp) (by simp)
    simpa [Lab.isAw, E.move] using this
  · refine Classical.byContradiction fun hn => ht (.own (t2 := []) rfl rfl (.inr ?_))
    rintro rfl
    exact hn ⟨m, r, List.mem_cons_self⟩

/-- **Every state of an evaluation** (sec-async-dependency-tracking): the records are those that the
  positions of its trace determine. -/
theorem runs_core {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) : Core dev p e := by
  induction h with
  | start W hW =>
    refine exec_core W hW p 0 _ ?_ rfl (fun h => by simp [HasAwait] at h)
    exact ⟨.start, fun i hi => by simp at hi; subst hi; rfl, all_nil _, by simp, by simp [HasAwait], fun s v => by simp [at_nil],
      by simp, fun _ => rfl, fun _ => by simp [at_nil], all_nil _, all_nil _, rfl⟩
  | @resume e W i inp hW _ c =>
    simp only [resume]
    split
    · next m x k hc => exact c.wake W hW m inp (k inp) (code_lt hc) (.aw _ c.walk (code_map hc))
    · next j m k hc =>
      split
      · next r hr =>
        obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
        exact c.wake W hW m r (k r) (code_lt hc) (.join c.walk (code_map hc) (code_map hq) hr)
      · exact c
    · exact c

/-- **Between two inputs every thread waits or has ended** (sec-async-dependency-tracking), so that every
  call of `getAbortSignal()`, every creation of an effect and every read that the code has reached is
  in the trace, with its result. -/
theorem runs_stopped {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {i : Nat} {q : EP V} (hq : e.code i = some q) :
    q.stopped = true := by
  induction h generalizing i q with
  | start W hW =>
    refine exec_stops W p 0 { ths := [({}, p)] } rfl i q ?_ hq
    simp only [List.length_cons, List.length_nil]; omega
  | @resume e W i0 inp hW _ ih =>
    have key : ∀ (m : AwK) (r : Except String V) (q0 : EP V), i0 < e.ths.length → (e.wake W i0 m r q0).code i = some q →
        q.stopped = true := by
      intro m r q0 hi hq
      by_cases h : i = i0 ∨ e.ths.length ≤ i
      · exact exec_stops W q0 i0 { e.move i0 (.aw m r) q0 with sync := false } (code_of (move_same hi _ _)).1 i q
          (by simpa [E.move] using h) hq
      · refine ih (i := i) ?_
        rw [← hq]
        refine (act_congr ?_).2.symm
        rw [E.wake, (exec_frame W q0 i0 { e.move i0 (.aw m r) q0 with sync := false } (by simpa [E.move] using hi)).2 i
          (by simp only [E.move, List.length_set]; omega) (by omega)]
        simp only [E.move]
        rw [List.getElem?_set_ne (by omega)]
    simp only [resume] at hq
    split at hq
    · next hc => exact key _ _ _ (code_lt hc) hq
    · next hc =>
      split at hq
      · exact key _ _ _ (code_lt hc) hq
      · exact ih hq
    · exact ih hq

/-- The trace of an evaluation is a trace of its code (sec-async-dependency-tracking): `Walk` does not
  mention the context, so the theorems speak about what the program does. -/
theorem runs_walk {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) : Walk p e.tr (e.ths.map (·.2)) :=
  (runs_core h).walk

/-- An evaluation that has finished without an error has the value that its code returns
  (async.derived.rerun, async.expr.value). -/
theorem runs_value {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {v : V} (ho : e.out = some (.ok v)) :
    ∃ cs, Walk p e.tr cs ∧ cs[0]? = some (.ret v) := by
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 ho
  refine ⟨_, runs_walk h, ?_⟩
  rw [code_map hq]
  cases q <;> simp_all [EP.res]

/-! ## Dependencies -/

/-- In the code of the expression itself the context is active (sec-async-dependency-tracking). -/
theorem tracked_own {t : Trace V} (h : Numbered t) : Tracked t 0 := by
  intro ha
  cases ha with
  | own _ _ hz => simp at hz
  | called e => exact (h _ _ _ e 0 rfl).1 rfl

theorem numbered_split {t t2 t1 : Trace V} {l : Nat × Lab V} (h : Numbered t) (e : t = t2 ++ l :: t1) : Numbered t1 := by
  subst e
  induction t2 with
  | nil => exact ((all_cons _ _ _).1 h).2
  | cons x t2 ih => exact ih ((all_cons _ _ _).1 h).2

/-- **The dependencies of an evaluation** (async.expr.context-restored, async.expr.function-not-restored):
  exactly the reads outside `untrack` that are not made in an async function after one of its awaits. -/
theorem deps_exact {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) (s : Key) (v : V) :
    (s, v) ∈ e.deps ↔ ∃ t2 i t1, e.tr = t2 ++ (i, .rd s .plain v) :: t1 ∧ Tracked t1 i := by
  rw [(runs_core h).deps]
  constructor
  · rintro ⟨t2, ⟨i, l⟩, t1, h1, rfl, h2⟩
    exact ⟨t2, i, t1, h1, h2⟩
  · rintro ⟨t2, i, t1, h1, h2⟩
    exact ⟨t2, _, t1, h1, rfl, h2⟩

/-- **State read by the code of the expression is a dependency** (async.expr.context-restored), whatever
  comes before the read: any number of suspending awaits of the expression, and calls of async
  functions that suspend, also while such functions are still running. -/
theorem context_restored {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {s : Key} {v : V} {t2 t1 : Trace V}
    (ht : e.tr = t2 ++ (0, .rd s .plain v) :: t1) : (s, v) ∈ e.deps :=
  (deps_exact h s v).2 ⟨t2, 0, t1, ht, tracked_own (numbered_split (runs_core h).num ht)⟩

/-- **State read by an async function after one of its awaits is not a dependency**
  (async.expr.function-not-restored), whether its caller awaits the function at once, later, together
  with others, or never: if every read of `s` is untracked or made in an async function after an await
  of that function (or in what this function calls then), `s` is no dependency. -/
theorem function_not_restored {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {s : Key}
    (hs : ∀ t2 i t1 v, e.tr = t2 ++ (i, .rd s .plain v) :: t1 → InFunctionAfter Lab.isAw t1 i) : ∀ v, (s, v) ∉ e.deps := by
  intro v hv
  obtain ⟨t2, i, t1, h1, h2⟩ := (deps_exact h s v).1 hv
  exact h2 (hs t2 i t1 v h1)

/-- A function that has passed an await has lost the context, for good (async.expr.function-not-restored). -/
theorem lost_aw {t : Trace V} {i : Nat} (hi : i ≠ 0) {m : AwK} {r : Except String V} (h : (i, .aw m r) ∈ t) :
    InFunctionAfter Lab.isAw t i := by
  obtain ⟨t2, t1, e⟩ := List.append_of_mem h
  exact .own e rfl (.inr hi)

/-- **A called function has the context of its caller until its first await**
  (async.expr.function-not-restored, async.script.function-context-lost): it is without the context
  only if it has passed an await itself, or its caller was without it at the call. -/
theorem tracked_call {t t2 t1 : Trace V} {p j : Nat} (hn : Numbered t) (e : t = t2 ++ (p, .spawn j) :: t1) (hp : Tracked t1 p)
    (ha : ∀ m r, (j, .aw m r) ∉ t) : Tracked t j := by
  intro h
  have hno : ∀ l, l.isAw = true → (j, l) ∉ t := by
    intro l hl
    cases l with
    | aw m r => exact ha m r
    | _ => simp [Lab.isAw] at hl
  cases h with
  | own e' hg _ => exact hno _ hg (mem_mid e')
  | called e' h' =>
    rename_i t2' p' t1'
    have hf := (hn _ _ _ e j rfl).2.2
    have hf' := (hn _ _ _ e' j rfl).2.2
    rw [e] at e'
    rcases List.append_eq_append_iff.1 e' with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        exact hp (h2.2 ▸ h2.1.1 ▸ h')
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact (hf p' (.spawn j) (by rw [h2.2]; simp)).2 rfl
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        exact hp (h2.2 ▸ h2.1.1 ▸ h')
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact (hf' p (.spawn j) (by rw [h2.2]; simp)).2 rfl

/-! ## getAbortSignal() -/

/-- **`getAbortSignal()` after an await throws** (async.abort.after-await): every call that the code of the
  expression makes after one of its own awaits, of any promise, also of one that rejected, or of the
  result of a function that it called, gives the error `get_abort_signal_after_await`; and so does
  every call in a function that the expression has called after its await, before the first await of
  this function. -/
theorem abort_after_await {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {t2 t1 : Trace V} {i : Nat} {r : Except String Rid}
    (ht : e.tr = t2 ++ (i, .sig r) :: t1) (ha : OwnAwait t1) (hi : i = 0 ∨ Tracked t1 i) :
    r = .error "get_abort_signal_after_await" := by
  have c := runs_core h
  have htr : Tracked t1 i := hi.elim (fun h => h ▸ tracked_own (numbered_split c.num ht)) id
  rcases c.sigs _ _ _ ht r rfl with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2, _⟩
  · exact absurd htr h1
  · exact h2
  · obtain ⟨m, x, ha⟩ := ha
    exact absurd ⟨_, ha, rfl⟩ h2

/-- **No other call has this error** (async.abort.after-await): a call gives it only after an await of the
  expression; a call with the context before any await returns a signal; and a call without the context
  has another error. -/
theorem abort_signal_calls {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {t2 t1 : Trace V} {i : Nat} {r : Except String Rid}
    (ht : e.tr = t2 ++ (i, .sig r) :: t1) :
    (r = .error "get_abort_signal_after_await" ↔ Tracked t1 i ∧ OwnAwait t1) ∧ ((∃ x, r = .ok x) ↔ Tracked t1 i ∧ ¬ HasAwait t1) := by
  have key : OwnAwait t1 → HasAwait t1 := fun ⟨m, x, h⟩ => ⟨_, h, rfl⟩
  rcases (runs_core h).sigs _ _ _ ht r rfl with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, x, rfl⟩
  · simp only [h1, false_and, iff_false, reduceCtorEq, exists_false, and_true]
    simp
  · simp [h1, h2, key h2]
  · simpa [h1, h2] using fun h => h2 (key h)

/-- The code reaches a call of `getAbortSignal()` in its synchronous segment, when its reads give `σ`,
  after any reads, creations of effects and calls of functions, and does not catch the error
  (async.abort.after-await). -/
def CallsSignal (σ : Key → V) : EP V → Prop
  | .getSig k => ∀ c, k (.error c) = .throw c
  | .read s _ k => CallsSignal σ (k (σ s))
  | .use _ k => CallsSignal σ (k (.ok ()))
  | .mark _ k => CallsSignal σ k
  | .spawn _ k => ∀ j, CallsSignal σ (k j)
  | _ => False

theorem exec_calls_signal (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V), i < e.ths.length → (e.act i).lost = false → e.sync = false →
    CallsSignal W.view q → (exec W q i e).code i = some (.throw "get_abort_signal_after_await")
  | .getSig k, i, e, hi, hl, hs, hc => by
    simp only [exec, hl, hs, getAbortSignal, Bool.false_eq_true, ↓reduceIte]
    rw [hc]
    exact (code_of (move_same hi _ _)).1
  | .read s h k, i, e, hi, hl, hs, hc => by
    simp only [exec, hl, Bool.false_eq_true, ↓reduceIte]
    exact exec_calls_signal W _ i _ (by simpa [noteRead, E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl, Lab.isAw])) hs hc
  | .use u k, i, e, hi, hl, hs, hc => by
    simp only [exec, hl, Bool.false_eq_true, ↓reduceIte]
    exact exec_calls_signal W _ i _ (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl, Lab.isAw])) hs hc
  | .mark b k, i, e, hi, hl, hs, hc => by
    simp only [exec]
    exact exec_calls_signal W _ i _ (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl, Lab.isAw])) hs hc
  | .spawn f k, i, e, hi, hl, hs, hc => by
    simp only [exec]
    have hf := fork_code W hi f (k e.ths.length)
    exact exec_calls_signal W _ i _ (List.getElem?_eq_some_iff.1 hf).1 ((congrArg Act.lost (code_of hf).2).trans hl)
      ((exec_trace W f _ _).2.trans hs) (hc _)
  | .ret _, _, _, _, _, _, hc => absurd hc id
  | .throw _, _, _, _, _, _, hc => absurd hc id
  | .await _ _ _, _, _, _, _, _, hc => absurd hc id
  | .join _ _ _, _, _, _, _, _, hc => absurd hc id

/-- **The error is the error of the expression** (async.abort.after-await: it is handled like any other
  error of the expression): when the expression is resumed after one of its awaits, and its code then
  calls `getAbortSignal()` before it suspends again and does not catch the error, the evaluation fails
  with `get_abort_signal_after_await`. -/
theorem abort_after_await_fails {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) (W : World V) (inp : Except String V) :
    (∀ m x k, e.code 0 = some (.await m x k) → CallsSignal W.view (k inp) →
      (resume W 0 inp e).out = some (.error "get_abort_signal_after_await")) ∧
    (∀ j m k r, e.code 0 = some (.join j m k) → (e.code j).bind EP.res = some r → CallsSignal W.view (k r) →
      (resume W 0 inp e).out = some (.error "get_abort_signal_after_await")) := by
  have c := runs_core h
  have key : ∀ m r q, 0 < e.ths.length → CallsSignal W.view q →
      (e.wake W 0 m r q).out = some (.error "get_abort_signal_after_await") := by
    intro m r q hi hs
    have hl : (e.act 0).lost = false := by
      cases ho : (e.act 0).lost with
      | false => rfl
      | true => exact absurd (tracked_own c.num) ((c.lost hi).1 ho)
    have := exec_calls_signal W q 0 { e.move 0 (.aw m r) q with sync := false } (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl])) rfl hs
    simp [E.out, E.wake, this, EP.res]
  constructor
  · intro m x k hc hs
    simp only [resume, hc]
    exact key _ _ _ (code_lt hc) hs
  · intro j m k r hc hr hs
    simp only [resume, hc, hr]
    exact key _ _ _ (code_lt hc) hs

/-- **An error of a called function is an error of its caller** (async.abort.after-await,
  async.script.function-context-lost): when the expression awaits a function that has thrown `c`, and
  does not catch the error, the evaluation fails with `c`. -/
theorem call_rejects (W : World V) (inp : Except String V) {e : E V} {j : Nat} {m : AwK} {k : V → EP V} {c : String}
    (h : e.code 0 = some (.join j m (uncaught k))) (hj : e.code j = some (.throw c)) :
    (resume W 0 inp e).out = some (.error c) := by
  simp only [resume, h, hj, Option.bind_some, EP.res, uncaught, E.wake, exec, E.out]
  rw [show ({ e.move 0 (.aw m (.error c)) (.throw c) with sync := false } : E V).code 0 = some (.throw c) from
    (code_of (move_same (code_lt h) _ _)).1]
  rfl

/-! ## Effects and the component context -/

/-- **Effects after an await of a called function** (async.script.function-context-lost): every creation of
  an effect (`u = .effect`), and every use of the component context, that an async function makes after
  one of its own awaits gives the error `effect_orphan` (`lifecycle_outside_component`), however the
  function was called; the error can be caught there like any other. -/
theorem function_context_lost {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {t2 t1 : Trace V} {i : Nat} {u : Use}
    {r : Except String Unit} (ht : e.tr = t2 ++ (i, .use u r) :: t1) (hi : i ≠ 0) {m : AwK} {x : Except String V}
    (ha : (i, .aw m x) ∈ t1) : r = .error u.code := by
  rcases (runs_core h).uses _ _ _ ht u r rfl with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd (lost_aw hi ha) h

/-- **Effects before the first await** (async.script.function-context-lost): every creation of an effect
  that the script makes itself, or a function that has not passed an await and was called with the
  context, succeeds; and the number of the effects of the script is the number of the creations that
  succeeded. -/
theorem effect_created {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) :
    (∀ t2 i u r t1, e.tr = t2 ++ (i, .use u r) :: t1 → (r = .ok () ↔ Tracked t1 i)) ∧
    (∀ t2 u r t1, e.tr = t2 ++ (0, .use u r) :: t1 → r = .ok ()) ∧ e.effs = e.tr.countP (·.2.isEffect) := by
  have c := runs_core h
  have key : ∀ t2 i u r t1, e.tr = t2 ++ (i, .use u r) :: t1 → (r = .ok () ↔ Tracked t1 i) := by
    intro t2 i u r t1 ht
    rcases c.uses _ _ _ ht u r rfl with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · simp only [reduceCtorEq, false_iff]; exact h1
    · simp only [true_iff]; exact h1
  exact ⟨key, fun t2 u r t1 ht => (key _ _ _ _ _ ht).2 (tracked_own (numbered_split c.num ht)), c.effs⟩

/-- A thread without the context records no dependency and creates no effect, nor do the functions that
  it calls (async.expr.function-not-restored, async.script.function-context-lost). -/
theorem exec_lost (W : World V) : ∀ (q : EP V) (i : Nat) (e : E V), i < e.ths.length → (e.act i).lost = true →
    (exec W q i e).deps = e.deps ∧ (exec W q i e).effs = e.effs
  | .read s h k, i, e, hi, hl => by
    simp only [exec]
    have := exec_lost W (k (if (e.act i).lost then W.glob s else W.view s)) i
      (noteRead W i s h (if (e.act i).lost then W.glob s else W.view s) (k (if (e.act i).lost then W.glob s else W.view s)) e)
      (by simpa [noteRead, E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl]))
    exact ⟨this.1.trans (by simp [noteRead, hl]), this.2⟩
  | .getSig k, i, e, hi, hl => by
    simp only [exec]
    exact exec_lost W _ i _ (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl]))
  | .use u k, i, e, hi, hl => by
    simp only [exec, hl, ↓reduceIte]
    exact exec_lost W _ i _ (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl]))
  | .mark b k, i, e, hi, hl => by
    simp only [exec]
    exact exec_lost W _ i _ (by simpa [E.move] using hi)
      ((congrArg Act.lost (code_of (move_same hi _ _)).2).trans (by simp [Act.after, hl]))
  | .spawn f k, i, e, hi, hl => by
    simp only [exec]
    have hn := fork_new (i := i) (e := e) f (k e.ths.length)
    have h1 := exec_lost W f e.ths.length (e.fork i f (k e.ths.length)) (List.getElem?_eq_some_iff.1 hn).1
      ((congrArg Act.lost (code_of hn).2).trans hl)
    have hf := fork_code W hi f (k e.ths.length)
    have h2 := exec_lost W (k e.ths.length) i _ (List.getElem?_eq_some_iff.1 hf).1 ((congrArg Act.lost (code_of hf).2).trans hl)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | .ret _, _, _, _, _ => ⟨rfl, rfl⟩
  | .throw _, _, _, _, _ => ⟨rfl, rfl⟩
  | .await _ _ _, _, _, _, _ => ⟨rfl, rfl⟩
  | .join _ _ _, _, _, _, _ => ⟨rfl, rfl⟩

/-- **A function that is resumed after an await records no dependency and creates no effect**
  (async.expr.function-not-restored, async.script.function-context-lost), nor do the functions that it
  calls then. -/
theorem resume_function (W : World V) (inp : Except String V) (e : E V) {i : Nat} (hi : i ≠ 0) :
    (resume W i inp e).deps = e.deps ∧ (resume W i inp e).effs = e.effs := by
  have key : ∀ m r q, i < e.ths.length → (e.wake W i m r q).deps = e.deps ∧ (e.wake W i m r q).effs = e.effs := by
    intro m r q hl
    exact exec_lost W q i { e.move i (.aw m r) q with sync := false } (by simpa [E.move] using hl)
      ((congrArg Act.lost (code_of (move_same hl _ _)).2).trans (by simp [Act.after, Lab.isAw, hi]))
  simp only [resume]
  split
  · next hc => exact key _ _ _ (code_lt hc)
  · next hc =>
    split
    · exact key _ _ _ (code_lt hc)
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## The warning await_reactivity_loss -/

/-- **`await_reactivity_loss`** (async.warn.reactivity-loss): in development mode an evaluation has caused
  exactly one warning if its trace has a read that must warn (`IsLoss`: a plain read inside an async
  function after a marked await of the function, of state that is not already a dependency), and none
  otherwise; outside development mode it has caused none. This includes functions that run
  concurrently, and those that go on after the evaluation has finished. -/
theorem reactivity_loss {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) :
    e.warns ≤ 1 ∧ (e.warns = 1 ↔ dev = true ∧ At IsLoss e.tr) := by
  have c := runs_core h
  refine ⟨c.once, ?_⟩
  cases dev with
  | false => simp [c.prod rfl]
  | true => simpa using c.warn rfl

/-- **No warning** (async.warn.reactivity-loss, async.warn.reactivity-loss-ignore) if every plain read is
  made with the context (as an argument, by the expression itself, or in a function before its first
  await), or is made after an await that a `svelte-ignore` comment covers, or reads a dependency. Reads
  in `untrack` are not plain. -/
theorem no_reactivity_loss {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e)
    (hr : ∀ t2 i s v t1, e.tr = t2 ++ (i, .rd s .plain v) :: t1 →
      Tracked t1 i ∨ InCodeAfter Lab.isIgnored t1 i ∨ ∃ v', At (IsDep s v') t1) : e.warns = 0 := by
  have hw := (reactivity_loss h)
  rcases Nat.eq_zero_or_pos e.warns with h0 | h0
  · exact h0
  · obtain ⟨_, t2, ⟨i, l⟩, t1, ht, s, v, hl, h1, h2, _, h4⟩ := hw.2.1 (by omega)
    simp only at hl h1 h2
    subst hl
    rcases hr t2 i s v t1 ht with x | x | ⟨v', x⟩
    · exact absurd (h1.mono (fun l => by cases l <;> simp [Lab.isWatched, Lab.isAw])) x
    · exact absurd x h2
    · exact absurd x (h4 v')

/-- **A read after an ignored await does not warn** (async.warn.reactivity-loss-ignore): once a thread has
  passed an await that a comment covers, none of its reads up to its next compiled await warns, and
  neither does a read of a function that it calls then, up to the next compiled await of that function. -/
theorem ignored_covers (t : Trace V) (i : Nat) (a : Except String V) {r : Trace V} (hr : ∀ l', (i, l') ∈ r → l'.cover = none) :
    (∀ l : Lab V, ¬ IsLoss (r ++ (i, .aw .ignored a) :: t) (i, l)) ∧
    ∀ (r' : Trace V) (j : Nat) (l : Lab V), (∀ l', (j, l') ∈ r' → l'.cover = none) →
      ¬ IsLoss (r' ++ (i, .spawn j) :: (r ++ (i, .aw .ignored a) :: t)) (j, l) := by
  have key : Covered (r ++ (i, .aw .ignored a) :: t) i := .own rfl rfl hr
  constructor
  · rintro l ⟨_, _, _, _, h, _⟩
    exact h key.past
  · rintro r' j l hj ⟨_, _, _, _, h, _⟩
    exact h (Covered.called rfl hj key).past

/-! ## for await -/

/-- What a `for await` statement does with the result of call `c` of `next`
  (async.warn.reactivity-loss-for-await): it ends, or runs the body and goes back to the iterator. -/
def nextDone {L : Type} (m : AwK) (next : Nat → L → EP V) (stop : V → Bool) (body : V → L → (L → EP V) → EP V)
    (k : L → EP V) (n c : Nat) (s : L) : Except String V → EP V :=
  uncaught fun v => .mark .body
    (if stop v then k s else body v s (fun s' => .mark (.iter m) (forAwait m next stop body k n (c + 1) s')))

/-- **The first call of `next`** of a `for await` statement (async.warn.reactivity-loss-for-await): the
  thread `i` of the statement makes it before it has awaited anything, and then awaits its result with
  an await of the kind `m` of the statement. A comment that covers the statement says nothing of this
  call: it follows what the code before the statement follows
  (async.warn.reactivity-loss-for-await-ignore). -/
theorem forAwait_first {L : Type} (m : AwK) (next : Nat → L → EP V) (stop : V → Bool) (body : V → L → (L → EP V) → EP V)
    (k : L → EP V) (n : Nat) (s : L) {p : EP V} {cs : List (EP V)} {t : Trace V} {i : Nat} (h : Walk p t cs)
    (hc : cs[i]? = some (forAwait m next stop body k (n + 1) 0 s)) :
    ∃ cs', Walk p ((i, .spawn cs.length) :: t) cs' ∧
      cs'[cs.length]? = some (next 0 s) ∧ cs'[i]? = some (.join cs.length m (nextDone m next stop body k n 0 s)) := by
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  have key : ∀ (cs : List (EP V)) (x : EP V), i < cs.length → (cs.set i x ++ [next 0 s])[cs.length]? = some (next 0 s) ∧
      (cs.set i x ++ [next 0 s])[i]? = some x := by
    intro cs x hi
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi), List.getElem?_set_self hi]
    simp
  simp only [forAwait, EP.call] at hc
  exact ⟨_, .spawn h hc, key cs _ hi⟩

/-- **The later calls of `next`** (async.warn.reactivity-loss-for-await): when call `c` has given a value
  that does not end the statement, the thread `i` of the statement, which has passed the await of its
  result (`Walk.join`: the label `aw m`), runs the body, and then goes back to the iterator; there it
  makes call `c + 1` and awaits its result. -/
theorem forAwait_later {L : Type} (m : AwK) (next : Nat → L → EP V) (stop : V → Bool) (body : V → L → (L → EP V) → EP V)
    (k : L → EP V) (n c : Nat) :
    (∀ s v, stop v = false → nextDone m next stop body k (n + 1) c s (.ok v) =
      .mark .body (body v s (fun s' => .mark (.iter m) (forAwait m next stop body k (n + 1) (c + 1) s')))) ∧
    ∀ {p : EP V} {cs : List (EP V)} {t : Trace V} {i : Nat} (s : L), Walk p t cs →
      cs[i]? = some (.mark (.iter m) (forAwait m next stop body k (n + 1) (c + 1) s)) →
      ∃ cs', Walk p ((i, .spawn cs.length) :: (i, .mark (.iter m)) :: t) cs' ∧ cs'[cs.length]? = some (next (c + 1) s) ∧
        cs'[i]? = some (.join cs.length m (nextDone m next stop body k n (c + 1) s)) := by
  refine ⟨fun s v hv => by simp [nextDone, uncaught, hv], fun {p cs t i} s h hc => ?_⟩
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  have h1 := Walk.mark h hc
  have hq : forAwait m next stop body k (n + 1) (c + 1) s =
      .spawn (next (c + 1) s) (fun j => .join j m (nextDone m next stop body k n (c + 1) s)) := by
    rw [forAwait]; simp [EP.call, nextDone]
  rw [hq] at h1
  have h2 := Walk.spawn h1 (List.getElem?_set_self hi)
  rw [List.length_set] at h2
  refine ⟨_, h2, ?_, ?_⟩
  · rw [List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_self (by simpa using hi)]

/-- Labels after the call of `j` do not make `j` a function that was called from a loop body
  (sec-annex-e-async). -/
theorem calledInBody_split {t2 t1 : Trace V} {i j : Nat} (hn : Numbered (t2 ++ (i, .spawn j) :: t1))
    (h : CalledInBody (t2 ++ (i, .spawn j) :: t1) j) : InLoopBody t1 i := by
  induction t2 with
  | nil =>
    rcases calledInBody_cons.1 h with ⟨_, h⟩ | h
    · exact h
    · exact absurd h (calledInBody_fresh ((numbered_cons.1 hn).1 j rfl).2.2)
  | cons x t2 ih =>
    obtain ⟨h1, h2⟩ := numbered_cons.1 hn
    rcases calledInBody_cons.1 h with ⟨hx, _⟩ | h
    · exact absurd rfl (((h1 j hx).2.2) i (.spawn j) (by simp)).2
    · exact ih h2 h

/-- **State read by the iterator in the second or a later call of `next` warns**
  (async.warn.reactivity-loss-for-await), under the conditions of async.warn.reactivity-loss. Let `i` be
  the thread of an async function that has passed the await of the result of a previous call of `next`
  of a statement that no comment covers (`aw .watched`), has run the body (`b`) and gone back to the
  iterator, and has called `next` again as thread `j` (`forAwait_later`). In development mode, a plain
  read by `j`, at any point of the call (`r`), of state that is not a dependency causes the warning,
  if no comment covers an earlier await and no body of another loop is involved (for these cases see
  `for_await_covered_body` and `free` of `noteRead`). The read is no dependency. -/
theorem for_await_warns {p : EP V} {e : E V} (h : Runs true p e) {w r b t : Trace V} {i j : Nat} {a : Except String V} {x : V} {s : Key}
    (ht : e.tr = w ++ (j, .rd s .plain x) :: (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t))) (hi : i ≠ 0)
    (hc : ¬ InCodeAfter Lab.isIgnored (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t)) j)
    (hj : ¬ OwnBody (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t)) j)
    (hb : ¬ CalledInBody (b ++ (i, .aw .watched a) :: t) i)
    (hd : ∀ v', ¬ At (IsDep s v') (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t))) :
    e.warns = 1 ∧ ¬ Tracked (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t)) j := by
  have hw : InFunctionAfter Lab.isWatched (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: (b ++ (i, .aw .watched a) :: t)) j :=
    .called rfl (.own (t2 := (i, .mark (.iter .watched)) :: b) rfl rfl (.inr hi))
  refine ⟨(reactivity_loss h).2.2 ⟨rfl, w, _, _, ht, s, x, rfl, hw, hc, fun hx => ?_, hd⟩,
    fun hx => hx (hw.mono (fun l => by cases l <;> simp [Lab.isWatched, Lab.isAw]))⟩
  rcases inLoopBody_iff.1 hx with hx | hx
  · exact hj hx
  · have hx := calledInBody_split (numbered_split (runs_core h).num ht) hx
    rcases inLoopBody_iff.1 hx with hx | hx
    · rcases ownBody_cons.1 hx with ⟨_, hx⟩ | ⟨_, hx⟩
      · simp [Lab.isBody] at hx
      · exact hx ⟨rfl, rfl⟩
    · rcases calledInBody_cons.1 hx with ⟨hx, _⟩ | hx
      · simp at hx
      · exact hb hx

/-- **The first call of `next`** (async.warn.reactivity-loss-for-await): when no await of the function `i` (or
  of a caller, before it called) precedes the statement (`Tracked t i`), every read by the iterator
  (`j`) before its own first await is a dependency, and it is not a read that warns. -/
theorem for_await_first {dev : Bool} {p : EP V} {e : E V} (h : Runs dev p e) {w r t : Trace V} {i j : Nat} {x : V} {s : Key}
    (ht : e.tr = w ++ (j, .rd s .plain x) :: (r ++ (i, .spawn j) :: t)) (hr : ∀ m a, (j, .aw m a) ∉ r ++ (i, .spawn j) :: t)
    (hc : Tracked t i) : (s, x) ∈ e.deps ∧ ¬ IsLoss (r ++ (i, .spawn j) :: t) (j, .rd s .plain x) := by
  have key := tracked_call (numbered_split (runs_core h).num ht) rfl hc hr
  refine ⟨(deps_exact h s x).2 ⟨w, j, _, ht, key⟩, ?_⟩
  rintro ⟨_, _, _, hx, _⟩
  exact key (hx.mono (fun l => by cases l <;> simp [Lab.isWatched, Lab.isAw]))

/-- **A covered await in the body of a `for await` statement does not cover the next call of `next`**
  (async.warn.reactivity-loss-ignore, async.warn.reactivity-loss-for-await): a call `j` of `next` that the
  thread `i` of a statement without a comment makes when it goes back to the iterator is not one that
  a comment covers, whatever awaits the body (or any other code before) had, unless `j` passes a
  covered await itself. -/
theorem for_await_covered_body {r t : Trace V} {i j : Nat} (hn : Numbered (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: t))
    (hr : ∀ l', (j, l') ∈ r → l'.cover ≠ some true) : ¬ Covered (r ++ (i, .spawn j) :: (i, .mark (.iter .watched)) :: t) j := by
  induction r with
  | nil =>
    have hf := ((numbered_cons.1 hn).1 j rfl).2.2
    rw [List.nil_append, covered_cons]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · simp [Lab.cover] at h
    · rw [covered_cons] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · simp [Lab.cover] at h
      · simp at h
      · exact h ⟨rfl, by simp [Lab.cover]⟩
    · exact covered_fresh hf h
  | cons x r ih =>
    obtain ⟨h1, h2⟩ := numbered_cons.1 hn
    rw [List.cons_append, covered_cons]
    rintro (⟨rfl, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hr _ List.mem_cons_self h
    · exact absurd rfl ((h1 j h).2.2 i (.spawn j) (by simp)).2
    · exact ih h2 (fun l' hl => hr l' (List.mem_cons_of_mem _ hl)) h

/-- **The reads of the iterator of a covered statement that follow only awaits of the statement do not
  warn** (async.warn.reactivity-loss-for-await-ignore): when the thread `i` of a statement that a
  `svelte-ignore` comment covers has gone back to the iterator (`forAwait_later`) and has called `next`
  as thread `j`, no read of `j` before its own first compiled await is one that warns. -/
theorem for_await_ignored (t r : Trace V) (i j : Nat) (l : Lab V) (hr : ∀ l', (j, l') ∈ r → l'.cover = none) :
    ¬ IsLoss (r ++ (i, .spawn j) :: (i, .mark (.iter .ignored)) :: t) (j, l) := by
  rintro ⟨_, _, _, _, h, _⟩
  exact h (Covered.called rfl hr (.own (t2 := []) rfl rfl (by simp))).past

end SvelteAsync.Full.Pkg08Async04
