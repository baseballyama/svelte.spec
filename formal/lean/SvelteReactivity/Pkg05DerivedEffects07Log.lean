/-
  Annex D.1, package 05-derived-effects-07: what the view of a log means in terms of the log. `Closed l`: every
  execution that starts in `l` ends in `l`, and `l` ends no other. So in `l1 ++ enter f c :: l2 ++ ev :: l3` with
  `Closed l2`, the event `ev` happens directly in the execution that `enter f c` starts: in its code, or in a function
  that it calls, and not in an execution inside it.
-/
import SvelteReactivity.Pkg05DerivedEffects07Inv

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- An event that neither starts nor ends an execution. -/
def Ev.flat : Ev → Bool
  | .enter _ _ | .leave _ => false
  | _ => true

inductive Closed : List Ev → Prop
  | nil : Closed []
  | ev {l : List Ev} {e : Ev} : Closed l → e.flat = true → Closed (l ++ [e])
  | exec {l l' : List Ev} {f : Fr} {c : Call} {x : Ended} : Closed l → Closed l' →
      Closed (l ++ (.enter f c :: l' ++ [.leave x]))

/-- The view after more events. -/
def View.after (v : View) (l : List Ev) : View := l.foldl vstep v

theorem after_append (v : View) (a b : List Ev) : v.after (a ++ b) = (v.after a).after b := by
  simp [View.after, List.foldl_append]
theorem after_one (v : View) (e : Ev) : v.after [e] = vstep v e := rfl
theorem view_append (a b : List Ev) : view (a ++ b) = (view a).after b := by
  simp [view, View.after, List.foldl_append]

theorem vstep_enter_stack (v : View) (f : Fr) (c : Call) : (vstep v (.enter f c)).stack = v.frame f :: v.stack := by
  cases f <;> rfl

theorem frame_fr (v : View) (f : Fr) : (v.frame f).fr = f := by cases f <;> rfl

theorem vstep_leave_stack {v : View} {f : Fm} {fs : List Fm} (h : v.stack = f :: fs) (x : Ended) :
    (vstep v (.leave x)).stack = fs := by
  simp only [vstep, h]; cases f.fr <;> rfl

theorem vstep_flat_stack (v : View) (e : Ev) (h : e.flat = true) :
    (vstep v e).stack = v.stack ∨ ∃ s, e = .read s ∧ v.tracking = true ∧ v.maker s ≠ v.cur.ar ∧
      (vstep v e).stack = addR [v.rd s] v.stack := by
  cases e with
  | enter _ _ => cases h
  | leave _ => cases h
  | made s => cases s <;> exact .inl rfl
  | read s =>
    by_cases hh : (v.tracking && decide (v.maker s ≠ v.cur.ar)) = true
    · refine .inr ⟨s, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1, hh.2, by simp [vstep, hh.1, hh.2]⟩
    · exact .inl (by simp only [vstep]; rw [ite_eq_right hh])
  | work w => refine .inl ?_; simp only [vstep]; split <;> rfl
  | _ => exact .inl rfl

/-- Reads directly in the innermost execution. -/
def Direct (v : View) (l : List Ev) (x : Rd) : Prop :=
  ∃ a s b, l = a ++ .read s :: b ∧ Closed a ∧ (v.after a).tracking = true ∧ (v.after a).maker s ≠ (v.after a).cur.ar ∧
    x = (v.after a).rd s

theorem closed_prefix_ev {a b l : List Ev} {s : Sig} {e : Ev} (h : l ++ [e] = a ++ .read s :: b) :
    (b = [] ∧ a = l ∧ e = .read s) ∨ ∃ b', b = b' ++ [e] ∧ l = a ++ .read s :: b' := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b', x, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1.symm, by simpa using this.2⟩
  · have h' : l ++ [e] = (a ++ .read s :: b') ++ [x] := by simpa using h
    have := List.append_inj' h' rfl
    have hx : e = x := by simpa using this.2
    exact .inr ⟨b', by rw [hx]; simp, this.1⟩

/-- The number of executions in progress after `l`, starting from `n`; `none` if `l` ends more than that. -/
def depth : List Ev → Nat → Option Nat
  | [], n => some n
  | .enter _ _ :: l, n => depth l (n + 1)
  | .leave _ :: l, n => match n with
    | 0 => none
    | n + 1 => depth l n
  | _ :: l, n => depth l n

theorem depth_append : ∀ (a b : List Ev) (n : Nat), depth (a ++ b) n = (depth a n).bind (depth b)
  | [], _, _ => rfl
  | e :: a, b, n => by
    cases e with
    | leave x => cases n with
      | zero => rfl
      | succ n => exact depth_append a b n
    | enter f c => exact depth_append a b (n + 1)
    | _ => exact depth_append a b n

theorem depth_flat {e : Ev} (h : e.flat = true) (n : Nat) : depth [e] n = some n := by
  cases e <;> first | rfl | cases h

theorem closed_depth {l : List Ev} (h : Closed l) : ∀ n, depth l n = some n := by
  induction h with
  | nil => exact fun _ => rfl
  | ev _ he ih => intro n; rw [depth_append, ih, Option.bind_some, depth_flat he]
  | exec _ _ ih ih' =>
    intro n
    rw [depth_append, ih, Option.bind_some]
    show depth (_ ++ [_]) (n + 1) = _
    rw [depth_append, ih']; rfl

/-- `a` closed, and `a ++ rest` closed: the events of an execution inside are not directly in it. -/
theorem no_direct {l l' a b : List Ev} {f : Fr} {c : Call} {s : Sig} (hl : Closed l) (ha : Closed a)
    (h : l ++ .enter f c :: l' = a ++ .read s :: b) (hd : ∀ p q, l' = p ++ .read s :: q → ∃ m, depth p 1 = some (m + 1)) :
    ∃ b', l = a ++ .read s :: b' := by
  rcases List.append_eq_append_iff.mp h with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
  · -- `a` reaches into the inner execution
    cases p with
    | nil => cases h2
    | cons e p =>
      have h3 : e = .enter f c ∧ l' = p ++ .read s :: b := by
        have := h2; simp only [List.cons_append, List.cons.injEq] at this
        exact ⟨this.1.symm, this.2⟩
      obtain ⟨m, hm⟩ := hd p _ h3.2
      have h4 := closed_depth ha 0
      rw [h1, depth_append, closed_depth hl, h3.1] at h4
      simp only [Option.bind_some, depth] at h4
      rw [hm] at h4; cases h4
  · cases p with
    | nil => cases h2
    | cons e p =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact ⟨p, by rw [h1, h2.1]⟩

theorem depth_shift : ∀ (l : List Ev) (n m k : Nat), depth l n = some m → depth l (n + k) = some (m + k)
  | [], _, _, _, h => by cases h; rfl
  | e :: l, n, m, k, h => by
    cases e with
    | leave x => cases n with
      | zero => cases h
      | succ n =>
        have := depth_shift l n m k h
        rw [Nat.add_right_comm]; exact this
    | enter f c =>
      have := depth_shift l (n + 1) m k h
      rw [Nat.add_right_comm] at this; exact this
    | _ => exact depth_shift l n m k h

theorem closed_prefix {l p q : List Ev} (h : Closed l) (e : l = p ++ q) : ∃ m, depth p 1 = some (m + 1) := by
  have h1 := closed_depth h 0
  rw [e, depth_append] at h1
  cases hp : depth p 0 with
  | none => rw [hp] at h1; cases h1
  | some m => exact ⟨m, depth_shift p 0 m 1 hp⟩

/-- What closed events do to the executions in progress: the innermost one gets the reads made directly in it. -/
theorem closed_after {l : List Ev} (h : Closed l) : ∀ (v : View) {f : Fm} {fs : List Fm}, v.stack = f :: fs →
    ∃ ds, (v.after l).stack = { f with reads := f.reads ++ ds } :: fs ∧ ∀ x, x ∈ ds ↔ Direct v l x := by
  induction h with
  | nil =>
    intro v f fs hs
    refine ⟨[], by simpa [View.after] using hs, fun x => ⟨nofun, ?_⟩⟩
    rintro ⟨a, s, b, h, -⟩
    simp at h
  | @ev l e hl he ih =>
    intro v f fs hs
    obtain ⟨ds, h1, h2⟩ := ih v hs
    have hv : v.after (l ++ [e]) = vstep (v.after l) e := by rw [after_append]; rfl
    have old : ∀ x, Direct v l x → Direct v (l ++ [e]) x := by
      rintro x ⟨a, s, b, h, h'⟩
      exact ⟨a, s, b ++ [e], by rw [h]; simp, h'⟩
    rcases vstep_flat_stack (v.after l) e he with h3 | ⟨s, rfl, h4, h5, h3⟩
    · refine ⟨ds, by rw [hv, h3]; exact h1, fun x => ⟨fun hx => old x ((h2 x).mp hx), ?_⟩⟩
      rintro ⟨a, s, b, h, ha, ht, hm, hx⟩
      rcases closed_prefix_ev h with ⟨rfl, rfl, rfl⟩ | ⟨b', -, hl'⟩
      · exfalso
        simp only [vstep] at h3
        rw [ht] at h3
        simp only [Bool.true_and, decide_eq_true_eq] at h3
        rw [ite_eq_left hm, h1] at h3
        simp [addR] at h3
      · exact (h2 x).mpr ⟨a, s, b', hl', ha, ht, hm, hx⟩
    · refine ⟨ds ++ [(v.after l).rd s], by rw [hv, h3, h1]; simp [addR], fun x => ⟨fun hx => ?_, ?_⟩⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact old x ((h2 x).mp hx)
        · exact ⟨l, s, [], rfl, hl, h4, h5, List.mem_singleton.mp hx⟩
      · rintro ⟨a, s', b, h, ha, ht, hm, hx⟩
        rcases closed_prefix_ev h with ⟨rfl, rfl, h6⟩ | ⟨b', -, hl'⟩
        · cases h6; exact List.mem_append_right _ (by rw [hx]; exact .head _)
        · exact List.mem_append_left _ ((h2 x).mpr ⟨a, s', b', hl', ha, ht, hm, hx⟩)
  | @exec l l' g c x hl hl' ih ih' =>
    intro v f fs hs
    obtain ⟨ds, h1, h2⟩ := ih v hs
    have he : (vstep (v.after l) (.enter g c)).stack = (v.after l).frame g :: { f with reads := f.reads ++ ds } :: fs := by
      rw [vstep_enter_stack, h1]
    obtain ⟨ds', h3, -⟩ := ih' _ he
    have hv : v.after (l ++ (.enter g c :: l' ++ [.leave x])) =
        vstep ((vstep (v.after l) (.enter g c)).after l') (.leave x) := by
      rw [after_append]
      show ((vstep (v.after l) (.enter g c)).after (l' ++ [.leave x])) = _
      rw [after_append]; rfl
    refine ⟨ds, by rw [hv]; exact vstep_leave_stack h3 x, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨a, s, b, h, h'⟩ := (h2 y).mp hy
      exact ⟨a, s, b ++ _, by rw [h]; simp; rfl, h'⟩
    · rintro ⟨a, s, b, h, ha, h'⟩
      obtain ⟨b', hb⟩ := no_direct hl ha h (fun p q hp => by
        rcases closed_prefix_ev hp with ⟨_, _, h4⟩ | ⟨q', _, h4⟩
        · cases h4
        · exact closed_prefix hl' h4)
      exact (h2 y).mpr ⟨a, s, b', hb, ha, h'⟩

/-! ### The executions in progress, and the last run of an effect -/

/-- The executions in progress, innermost first, with the events that started them. -/
inductive Open : List Ev → List Fm → Prop
  | nil (l : List Ev) : Open l []
  | cons {l1 l2 : List Ev} {f : Fm} {fs : List Fm} {c : Call} : Open l1 fs → (view l1).stack = fs → Closed l2 →
      Open (l1 ++ .enter f.fr c :: l2) (f :: fs)

theorem open_view (l : List Ev) : Open l (view l).stack := by
  induction h : l.length generalizing l with
  | zero => rw [List.eq_nil_of_length_eq_zero h]; exact .nil _
  | succ n ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l, e, rfl⟩
    · cases h
    have hn : l.length = n := by simpa using h
    have o := ih l hn
    rw [List.concat_eq_append, view_snoc]
    by_cases hf : e.flat = true
    · have key : ∀ fs, Open l fs → ∀ ds, Open (l ++ [e]) (addR ds fs) := by
        intro fs o ds
        cases o with
        | nil => exact .nil _
        | @cons l1 l2 f fs c o1 h1 h2 =>
          have := Open.cons (f := { f with reads := f.reads ++ ds }) (c := c) o1 h1 (h2.ev hf)
          simpa [addR] using this
      rcases vstep_flat_stack (view l) e hf with h3 | ⟨s, -, -, -, h3⟩
      · rw [h3]; have := key _ o []; rwa [addR_nil] at this
      · rw [h3]; exact key _ o _
    · cases e with
      | enter f c =>
        rw [vstep_enter_stack]
        have := Open.cons (f := (view l).frame f) (c := c) o rfl .nil
        rwa [frame_fr] at this
      | leave x =>
        cases hs : (view l).stack with
        | nil =>
          have : (vstep (view l) (.leave x)).stack = [] := by simp only [vstep, hs]
          rw [this]; exact .nil _
        | cons f fs =>
          rw [vstep_leave_stack hs, ]
          rw [hs] at o
          cases o with
          | @cons l1 l2 _ _ c o1 h1 h2 =>
            cases o1 with
            | nil => exact .nil _
            | @cons k1 k2 f' fs' c' o2 h3 h4 =>
              have := Open.cons (f := f') (c := c') o2 h3 (h4.exec (f := f.fr) (c := c) (x := x) h2)
              simpa using this
      | _ => exact absurd rfl hf

/-- If something is executing, the log says where it started, and everything that started after it has ended. -/
theorem open_top {l : List Ev} {f : Fm} {fs : List Fm} (h : (view l).stack = f :: fs) :
    ∃ l1 c l2, l = l1 ++ .enter f.fr c :: l2 ∧ Closed l2 ∧ (view l1).stack = fs := by
  have o := open_view l
  generalize hl : l = m at o
  rw [← hl, h] at o
  cases o with
  | @cons l1 l2 _ _ c o1 h1 h2 => exact ⟨l1, c, l2, hl.symm, h2, h1⟩

/-- No run of effect `e` ends in `l`, after a log `p`, and `e` is not created in it. -/
def NoEnd (e : Nat) (p l : List Ev) : Prop :=
  ∀ a ev b, l = a ++ ev :: b → (∀ k, ev ≠ .madeE e k) ∧ ∀ x r, ev = .leave x → (view (p ++ a)).cur.fr ≠ .effect e r

theorem NoEnd.snoc {e : Nat} {p l : List Ev} {ev : Ev} (h : NoEnd e p l) (h1 : ∀ k, ev ≠ .madeE e k)
    (h2 : ∀ x r, ev = .leave x → (view (p ++ l)).cur.fr ≠ .effect e r) : NoEnd e p (l ++ [ev]) := by
  intro a ev' b hh
  rcases List.eq_nil_or_concat b with rfl | ⟨b', z, rfl⟩
  · have := List.append_inj' hh rfl
    obtain ⟨rfl, h3⟩ := this
    cases h3; exact ⟨h1, h2⟩
  · have h3 : l ++ [ev] = (a ++ ev' :: b') ++ [z] := by simpa using hh
    exact h a ev' b' (List.append_inj' h3 rfl).1

/-- `LastRun l e x ds`: the most recent run of effect `e` that has ended, ended with `x`, and made the reads `ds`. -/
def LastRun (l : List Ev) (e : Nat) (x : Ended) (ds : Rd → Prop) : Prop :=
  ∃ l1 r c l2 l3, l = l1 ++ .enter (.effect e r) c :: l2 ++ .leave x :: l3 ∧ Closed l2 ∧
    NoEnd e (l1 ++ .enter (.effect e r) c :: l2 ++ [.leave x]) l3 ∧
    ∀ y, ds y ↔ Direct (view (l1 ++ [.enter (.effect e r) c])) l2 y

/-- No run of effect `e` has ended since it was created. -/
def NoRun (l : List Ev) (e : Nat) : Prop :=
  ∃ p l3, l = p ++ l3 ∧ NoEnd e p l3 ∧ (p = [] ∨ ∃ q k, p = q ++ [.madeE e k])

theorem vstep_last_flat (v : View) (e : Nat) (ev : Ev) (h : ∀ k, ev ≠ .madeE e k) (h' : ∀ x, ev ≠ .leave x) :
    (vstep v ev).last e = v.last e ∧ ((vstep v ev).tdOk e = true → v.tdOk e = true) := by
  cases ev with
  | leave x => exact absurd rfl (h' x)
  | madeE e' k =>
    have : e ≠ e' := fun hh => h k (by rw [hh])
    simp [vstep, upd, this]
  | enter f c =>
    cases f with
    | teardown e' a =>
      refine ⟨rfl, ?_⟩
      show upd v.tdOk e' false e = true → _
      simp only [upd]; split
      · nofun
      · exact id
    | _ => exact ⟨rfl, id⟩
  | made s => cases s <;> exact ⟨rfl, id⟩
  | work w => simp only [vstep]; split <;> exact ⟨rfl, id⟩
  | _ => exact ⟨rfl, id⟩

/-- `last` and `tdOk` are about the most recent run that has ended. -/
theorem last_run (l : List Ev) (e : Nat) :
    ((view l).last e = [] ∧ (view l).tdOk e = false ∧ NoRun l e) ∨
    ∃ x, LastRun l e x (· ∈ (view l).last e) ∧ ((view l).tdOk e = true → x = .value true) := by
  induction h : l.length generalizing l with
  | zero => rw [List.eq_nil_of_length_eq_zero h]; exact .inl ⟨rfl, rfl, [], [], rfl, fun a ev b hh => by simp at hh, .inl rfl⟩
  | succ n ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l, ev, rfl⟩
    · cases h
    have hn : l.length = n := by simpa using h
    rw [List.concat_eq_append, view_snoc]
    -- `ev` does not end a run of `e`
    have other : (∀ k, ev ≠ .madeE e k) → (∀ x r, ev = .leave x → (view l).cur.fr ≠ .effect e r) →
        (vstep (view l) ev).last e = (view l).last e →
        ((vstep (view l) ev).tdOk e = true → (view l).tdOk e = true) →
        ((vstep (view l) ev).last e = [] ∧ (vstep (view l) ev).tdOk e = false ∧ NoRun (l ++ [ev]) e) ∨
        ∃ x, LastRun (l ++ [ev]) e x (· ∈ (vstep (view l) ev).last e) ∧
          ((vstep (view l) ev).tdOk e = true → x = .value true) := by
      intro h1 h2 h3 h4
      rcases ih l hn with ⟨h5, h6, p, l3, h7, h8, h9⟩ | ⟨x, ⟨l1, r, c, l2, l3, h7, h8, h9, h10⟩, h11⟩
      · refine .inl ⟨h3.trans h5, ?_, p, l3 ++ [ev], by rw [h7]; simp, h8.snoc h1 (by rw [← h7]; exact h2), h9⟩
        cases hh : (vstep (view l) ev).tdOk e with
        | false => rfl
        | true => rw [h4 hh] at h6; cases h6
      · refine .inr ⟨x, ⟨l1, r, c, l2, l3 ++ [ev], by rw [h7]; simp, h8, h9.snoc h1 ?_, ?_⟩, fun hh => h11 (h4 hh)⟩
        · intro y r' hy
          have : l1 ++ .enter (.effect e r) c :: l2 ++ [.leave x] ++ l3 = l := by rw [h7]; simp
          rw [this]; exact h2 y r' hy
        · rw [h3]; exact h10
    by_cases h1 : ∃ k, ev = .madeE e k
    · obtain ⟨k, rfl⟩ := h1
      exact .inl ⟨upd_same _ _ _, upd_same _ _ _, l ++ [.madeE e k], [], by simp, fun a ev b hh => by simp at hh,
        .inr ⟨l, k, rfl⟩⟩
    · have h1 : ∀ k, ev ≠ .madeE e k := fun k hk => h1 ⟨k, hk⟩
      by_cases h2 : ∃ x, ev = .leave x
      · obtain ⟨x, rfl⟩ := h2
        cases hs : (view l).stack with
        | nil =>
          have hv : vstep (view l) (.leave x) = view l := by simp only [vstep, hs]
          exact other h1 (fun _ _ _ => by simp [View.cur, hs]) (by rw [hv]) (by rw [hv]; exact id)
        | cons f fs =>
          by_cases h3 : ∃ r, f.fr = .effect e r
          · obtain ⟨r, hr⟩ := h3
            refine .inr ⟨x, ?_, ?_⟩
            · obtain ⟨l1, c, l2, h4, h5, h6⟩ := open_top hs
              rw [hr] at h4
              refine ⟨l1, r, c, l2, [], by rw [h4], h5, fun a ev b hh => by simp at hh, fun y => ?_⟩
              have h7 : (vstep (view l) (.leave x)).last e = f.reads := by
                simp only [vstep, hs, hr]; exact upd_same _ _ _
              have h8 : (view (l1 ++ [.enter (.effect e r) c])).stack = (view l1).frame (.effect e r) :: (view l1).stack := by
                rw [view_snoc, vstep_enter_stack]
              obtain ⟨ds, h9, h10⟩ := closed_after h5 _ h8
              have h11 : (view (l1 ++ [.enter (.effect e r) c])).after l2 = view l := by
                rw [← view_append, h4]; simp
              rw [h11, hs] at h9
              have h12 : f.reads = ds := by
                have := congrArg Fm.reads (List.cons.inj h9).1
                simpa [View.frame] using this
              rw [h7, h12]; exact h10 y
            · intro hh
              have : (vstep (view l) (.leave x)).tdOk e = decide (x = .value true) := by
                simp only [vstep, hs, hr]; exact upd_same _ _ _
              rw [this] at hh; exact of_decide_eq_true hh
          · have hc : (view l).cur = f := cur_cons hs
            refine other h1 (fun y r _ => ?_) ?_ ?_
            · rw [hc]; exact fun hh => h3 ⟨r, hh⟩
            all_goals
              simp only [vstep, hs]
              split
              · next e' r hr =>
                have : e ≠ e' := fun hh => h3 ⟨r, by rw [hr, hh]⟩
                simp [upd, this]
              · simp
      · have h2 : ∀ x, ev ≠ .leave x := fun x hx => h2 ⟨x, hx⟩
        have := vstep_last_flat (view l) e ev h1 h2
        exact other h1 (fun x _ hx => absurd hx (h2 x)) this.1 this.2

/-- In the code of an execution: the current effect and what reads belong to are those of its start. -/
theorem closed_cur {l1 l2 : List Ev} (f : Fr) (c : Call) (h : Closed l2) :
    ∃ ds, (view (l1 ++ .enter f c :: l2)).cur = { (view l1).frame f with reads := ds } := by
  have h8 : (view (l1 ++ [.enter f c])).stack = (view l1).frame f :: (view l1).stack := by
    rw [view_snoc, vstep_enter_stack]
  obtain ⟨ds, h9, -⟩ := closed_after h _ h8
  rw [← view_append] at h9
  have : l1 ++ .enter f c :: l2 = l1 ++ [.enter f c] ++ l2 := by simp
  exact ⟨_, by rw [this, cur_cons h9]⟩

end SvelteReactivity.Pkg05DerivedEffects07
