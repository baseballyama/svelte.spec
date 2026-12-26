/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the converse directions of the requirements of
  `Pkg13Transitions09Reqs.lean`. A unit that was selected again is not destroyed later, a teardown
  function reads nothing but what its teardown view gives, and the `inert` value that is restored is the
  one that the element was created with.
-/
import SvelteRender.Pkg13Transitions09Reqs

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val truthy)

/-! ## Units that are shown -/

/-- transition.outro.resume, the cancelled removal: a unit that is shown, and so also one that was selected
    again during its outros, stays with every animation frame, however long its outros would have taken, and
    with every flush in which its construct selects it, unless a unit around it is destroyed. -/
theorem shown_stays {P : T} {W : World} (h : Reach P W) (o : Op) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) (hon : x.st = .on)
    (hk : ∀ ws, o = .flush ws → x.key ∈ selected W ws s) :
    (∃ c ∈ enc, .drop c ∈ (step W o).evs) ∨ (.drop x.id ∉ (step W o).evs ∧
      ∃ us', InS (step W o).tree enc s us' ∧ ∃ y ∈ units us', y.id = x.id ∧ y.key = x.key ∧ y.st = .on) := by
  have key : (∃ us', InS (step W o).tree enc s us' ∧
      ∃ y ∈ units us', y.id = x.id ∧ y.key = x.key ∧ y.st = .on) → (.drop x.id ∉ (step W o).evs ∧
      ∃ us', InS (step W o).tree enc s us' ∧
        ∃ y ∈ units us', y.id = x.id ∧ y.key = x.key ∧ y.st = .on) := by
    intro H
    refine ⟨fun hd => ?_, H⟩
    obtain ⟨us', h₁, y, hy, hid, _⟩ := H
    refine step_gone h.ids o (List.mem_filterMap.2 ⟨_, hd, rfl⟩) ?_
    have a₁ := units_ids hy x.id
    have a₂ := inS_ids h₁ x.id
    rw [ite_eq_left hid] at a₁
    exact List.count_pos_iff.1 (by omega)
  cases o with
  | flush ws =>
    rcases flush_slot (flushCx W ws) hs none top W.n with h₁ | ⟨us', h₁, h₂⟩ | ⟨rs, n, h₁, _⟩
    · exact .inl h₁
    · refine .inr (key ⟨us', h₁, ?_⟩)
      cases h₂ with
      | same => exact ⟨x, hx, rfl, rfl, hon⟩
      | paused d rs =>
        rw [units_pause, units_resume, List.map_map]
        exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl, rfl, hon⟩
    · obtain ⟨n', hu, _⟩ := (upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx).1 (hk ws rfl)
      exact .inr (key ⟨_, h₁, _, (fill_unit (flushCx W ws) s us hu).1 (ready_on rfl), rfl, rfl, rfl⟩)
  | frame dt =>
    rcases frame_slot W.env (W.now + dt) hs with h₁ | ⟨h₁, _⟩
    · exact .inl h₁
    · exact .inr (key ⟨_, h₁, _, mem_settleSlot.2 ⟨x, hx, rfl, ready_on hon⟩, rfl, rfl, hon⟩)

/-! ## What teardown functions read -/

theorem goneEvs_teardown {lk : Nat → Val} {t : N} {e : Nat} {v : Val} (h : .teardown e v ∈ goneEvs lk t) :
    ∃ rd, (e, rd) ∈ tds t ∧ v = rd.eval lk := by
  induction t with
  | nil => simp [goneEvs] at h
  | el e' r i ms a b iha ihb =>
    simp only [goneEvs, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
    simp only [tds, List.mem_append]
    rcases h with h | h | h
    · cases hr : r.td with
      | none => simp [hr] at h
      | some rd =>
        simp only [hr, List.mem_singleton, Ev.teardown.injEq] at h
        exact ⟨rd, .inl (by simp [h.1]), h.2⟩
    · obtain ⟨rd, h, hv⟩ := iha h; exact ⟨rd, .inr (.inl h), hv⟩
    · obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr (.inr h), hv⟩
  | slot _ _ _ iha ihb | unit _ _ _ _ _ iha ihb =>
    simp only [goneEvs, List.mem_append] at h
    simp only [tds, List.mem_append]
    rcases h with h | h
    · obtain ⟨rd, h, hv⟩ := iha h; exact ⟨rd, .inl h, hv⟩
    · obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr h, hv⟩

theorem sweep_teardown {p : U → Bool} {lk : Env → Nat → Val} {t : N} {e : Nat} {v : Val}
    (h : .teardown e v ∈ (sweep p lk t).2) :
    ∃ x ∈ units t, p x = true ∧ ∃ rd, (e, rd) ∈ tds x.kids ∧ v = rd.eval (lk x.st.view) := by
  induction t with
  | nil | el | slot => simp [sweep] at h
  | unit u key st a n _ ih =>
    simp only [sweep] at h
    split at h
    · rename_i hp
      simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
      rcases h with h | h
      · exact ⟨_, .head _, hp, goneEvs_teardown h⟩
      · obtain ⟨x, hx, h⟩ := ih h; exact ⟨x, .tail _ hx, h⟩
    · obtain ⟨x, hx, h⟩ := ih h; exact ⟨x, .tail _ hx, h⟩

theorem settle_teardown {env : Env} {now : Nat} {t : N} {e : Nat} {v : Val}
    (h : .teardown e v ∈ (settle env now t).2) :
    ∃ enc s us x, InS t enc s us ∧ x ∈ units us ∧
      ready now (settle env now us).1 (x.settle env now) = true ∧
      ∃ rd, (e, rd) ∈ tds (settle env now x.kids).1 ∧ v = rd.eval (look env x.st.view) := by
  induction t with
  | nil => simp [settle] at h
  | el e' r i ms a b iha ihb =>
    simp only [settle, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := iha h; exact ⟨enc, s, us, x, .kids h₁, h₂⟩
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := ihb h; exact ⟨enc, s, us, x, .elNext h₁, h₂⟩
  | slot s us n iha ihb =>
    simp only [settle, List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := iha h; exact ⟨enc, s, us, x, .inside h₁, h₂⟩
    · obtain ⟨y, hy, hr, h⟩ := sweep_teardown h
      rw [units_settle] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨[], s, us, x, .here, hx, hr, h⟩
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := ihb h; exact ⟨enc, s, us, x, .slotNext h₁, h₂⟩
  | unit u key st a n iha ihb =>
    simp only [settle, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := iha h; exact ⟨_, s, us, x, .unit h₁, h₂⟩
    · obtain ⟨enc, s, us, x, h₁, h₂⟩ := ihb h; exact ⟨enc, s, us, x, .unitNext h₁, h₂⟩

/-- transition.outro.teardown-view, the converse of `teardown_view`: whatever a teardown function reads in
    an animation frame, it is the teardown function of an element in a unit whose outros have finished, and
    each source has the value from before the flush of the writes `ws` that removed the unit if this flush
    wrote it, and its current value otherwise. No teardown function reads another value. -/
theorem teardown_view_only {P : T} {W : World} (h : Reach P W) (dt : Nat) {e : Nat} {v : Val}
    (hv : .teardown e v ∈ (frame W dt).evs) :
    ∃ enc s us x, InS W.tree enc s us ∧ x ∈ units us ∧
      ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) = true ∧
      ∃ W₀ ws ops, Reach P W₀ ∧ W = run (flush W₀ ws) ops ∧ x.id ∈ ons W₀.tree ∧
        (∀ ops₁ ops₂, ops = ops₁ ++ ops₂ →
          (x.id, x.st.view) ∈ (leavs (run (flush W₀ ws) ops₁).tree).map (fun l => (l.1, l.2.2))) ∧
        ∃ rd, (e, rd) ∈ tds (settle W.env (W.now + dt) x.kids).1 ∧
          v = rd.eval (fun a => if a ∈ ws.map (·.1) then valOf W₀.env a else valOf W.env a) := by
  obtain ⟨enc, s, us, x, hs, hx, hr, rd, hrd, rfl⟩ := settle_teardown hv
  refine ⟨enc, s, us, x, hs, hx, hr, ?_⟩
  obtain ⟨g, vw, hst⟩ : ∃ g vw, x.st = .leaving g vw := by
    cases hst : x.st with
    | on => rw [ready_on (show (x.settle _ _).st = .on from hst)] at hr; cases hr
    | leaving g vw => exact ⟨g, vw, rfl⟩
  obtain ⟨W₀, ws, ops, h₁, h₂, h₃, _, _, h₅, h₄⟩ := origin h _ (hs.leavs (mem_leavs hx hst))
  simp only at h₅
  refine ⟨W₀, ws, ops, h₁, h₂, h₃, fun ops₁ ops₂ he =>
    List.mem_map.2 ⟨_, h₄ ops₁ ops₂ he, by simp [hst, USt.view]⟩, rd, hrd, ?_⟩
  rw [hst]
  simp only [USt.view, h₅]
  exact Rd.eval_congr (look_olds W.env W₀.env ws) rd

theorem tds_pause (now : Nat) (d : Bool) (t : N) : tds (pause now d t) = tds t := by
  induction t generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [pause, tds, iha, ihb]
  | slot _ _ _ iha ihb => simp only [pause, tds, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [pause, tds, iha, ihn]

theorem tds_resume (now : Nat) (rs : Option Bool) (t : N) : tds (resume now rs t) = tds t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, tds, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, tds, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, tds, iha, ihn]

theorem unit_tds {us : N} {x : U} (hx : x ∈ units us) {p : Nat × Rd} (h : p ∈ tds x.kids) : p ∈ tds us := by
  induction us with
  | nil | el | slot => simp [units] at hx
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [tds, List.mem_append]
    rcases hx with rfl | hx
    · exact .inl h
    · exact .inr (ih hx)

theorem keys_no_teardown {g : Val → Nat → Out} {e : Nat} {v : Val}
    (h : ∀ key n, .teardown e v ∉ (g key n).evs) (ks : List Val) (n : Nat) :
    .teardown e v ∉ (instKeys g ks n).evs := by
  induction ks generalizing n with
  | nil => simp [instKeys]
  | cons key ks ih => simp [instKeys, h, ih]

theorem inst_no_teardown {cx : Cx} {ie : Bool} {e : Nat} {v : Val} (P : T) (d : Bool) (path : List Nat)
    (n : Nat) : .teardown e v ∉ (inst cx ie P d path n).evs := by
  induction P generalizing d path n with
  | nil => simp [inst]
  | el id dirs i0 td kids next iha ihb => simp [inst, newEvs, iha, ihb]
  | slot k v body next iha ihb =>
    simp only [inst, List.mem_append, not_or]
    exact ⟨keys_no_teardown (fun _ _ => iha _ _ _ _) _ _, ihb _ _ _⟩

theorem inEv_no_teardown {now : Nat} {l : List (Nat × Nat × Mgr)} {e : Nat} {v : Val} :
    .teardown e v ∉ l.map (inEv now) := by
  simp only [List.mem_map, not_exists, not_and]
  intro x _ h
  unfold inEv at h
  split at h <;> cases h

theorem outEv_no_teardown {now : Nat} {l : List (Nat × Nat × Mgr)} {e : Nat} {v : Val} :
    .teardown e v ∉ l.flatMap (outEv now) := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro x _ h
  unfold outEv at h
  split at h <;> simp at h

theorem upd_teardown {cx : Cx} {rs : Option Bool} {q : Kind × Val} {n : Nat} {t : N} {e : Nat} {v : Val}
    (h : .teardown e v ∈ (upd cx rs q n t).evs) :
    ∃ rd, (e, rd) ∈ tds t ∧ v = rd.eval (look cx.env cx.view) := by
  induction t generalizing rs q n with
  | nil => simp [upd] at h
  | el e' r i ms a b iha ihb =>
    simp only [upd, List.mem_append, inEv_no_teardown, false_or] at h
    simp only [tds, List.mem_append]
    rcases h with h | h
    · obtain ⟨rd, h, hv⟩ := iha h; exact ⟨rd, .inr (.inl h), hv⟩
    · obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr (.inr h), hv⟩
  | slot s us nx iha ihb =>
    simp only [upd, fill, List.mem_append,
      keys_no_teardown (fun _ _ => inst_no_teardown _ _ _ _), or_false] at h
    simp only [tds, List.mem_append]
    rcases h with (h | h) | h
    · obtain ⟨rd, h, hv⟩ := iha h; exact ⟨rd, .inl h, hv⟩
    · obtain ⟨y, hy, hr, rd, hrd, hv⟩ := sweep_teardown h
      refine ⟨rd, .inl ?_, hv⟩
      obtain ⟨x, hx, ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩⟩ := upd_unit_inv _ _ _ _ hy
      · rw [ready_on rfl] at hr; cases hr
      · exact unit_tds hx hrd
      · simp only [paused, tds_pause, tds_resume] at hrd
        exact unit_tds hx hrd
    · obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr h, hv⟩
  | unit u key st a nx iha ihb =>
    simp only [upd] at h
    simp only [tds, List.mem_append]
    have next : .teardown e v ∈ (upd cx rs q n nx).evs →
        ∃ rd, ((e, rd) ∈ tds a ∨ (e, rd) ∈ tds nx) ∧ v = rd.eval (look cx.env cx.view) := fun h => by
      obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr h, hv⟩
    split at h
    · simp only [List.mem_append] at h
      rcases h with h | h
      · obtain ⟨rd, h, hv⟩ := iha h; exact ⟨rd, .inl h, hv⟩
      · obtain ⟨rd, h, hv⟩ := ihb h; exact ⟨rd, .inr h, hv⟩
    · split at h
      · exact next h
      · split at h
        · simp only [List.mem_append, List.mem_cons, inEv_no_teardown, reduceCtorEq, false_or] at h
          rcases h with h | h
          · obtain ⟨rd, h, hv⟩ := goneEvs_teardown h; exact ⟨rd, .inl h, hv⟩
          · exact next h
        · simp only [List.mem_append, inEv_no_teardown, outEv_no_teardown, false_or] at h
          exact next h

/-- What teardown functions read during a flush (reactivity.effect.teardown-previous-values), whatever
    destroys the element: a source that the flush writes has its value from before the flush, every other
    source its current value. This covers the units whose outros finish during the flush that removes them,
    and the items of an outro group that leave during the flush that selects another item of the group
    (transition.outro.each-group-resume), whose removal an earlier flush started. -/
theorem teardown_flush_only {W : World} {ws : Env} {e : Nat} {v : Val}
    (hv : .teardown e v ∈ (flush W ws).evs) : ∃ rd, (e, rd) ∈ tds W.tree ∧
      v = rd.eval (fun a => if a ∈ ws.map (·.1) then valOf W.env a else valOf (ws ++ W.env) a) := by
  obtain ⟨rd, h, hv⟩ := upd_teardown hv
  exact ⟨rd, h, hv.trans (Rd.eval_congr (look_olds (ws ++ W.env) W.env ws) rd)⟩

/-- A unit that is being removed and that a flush destroys because no outro of its group runs any more: the
    teardown function of each element in it runs in this flush, with the values that `teardown_flush_only`
    gives. The other cases are that a unit around it is destroyed and that it is still there. -/
theorem teardown_flush_group {W : World} (ws : Env) {enc : List Nat} {s : Sd}
    {us : N} (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) (hl : x.st ≠ .on) :
    (∃ c ∈ enc, .drop c ∈ (flush W ws).evs) ∨ x.id ∈ ids (flush W ws).tree ∨
      ∀ e rd, (e, rd) ∈ tds x.kids →
        .teardown e (rd.eval (fun a => if a ∈ ws.map (·.1) then valOf W.env a else valOf (ws ++ W.env) a)) ∈
          (flush W ws).evs := by
  have there : ∀ {us' : N} {y : U}, InS (flush W ws).tree enc s us' → y ∈ units us' → y.id = x.id →
      x.id ∈ ids (flush W ws).tree := by
    intro us' y h₁ hy hid
    have a₁ := units_ids hy x.id
    have a₂ := inS_ids h₁ x.id
    rw [ite_eq_left hid] at a₁
    exact List.count_pos_iff.1 (by omega)
  by_cases hd : ∃ c ∈ enc, .drop c ∈ (flush W ws).evs
  · exact .inl hd
  rcases flush_slot (flushCx W ws) hs none top W.n with h₁ | ⟨us', h₁, h₂⟩ | ⟨rs, n, h₁, h₂⟩
  · exact absurd h₁ hd
  · refine .inr (.inl ?_)
    cases h₂ with
    | same => exact there h₁ hx rfl
    | paused d rs =>
      refine there (y := x) h₁ ?_ rfl
      rw [units_pause, units_resume, List.map_map]
      exact List.mem_map.2 ⟨x, hx, by simp [hl]⟩
  · obtain ⟨u₁, u₂, _, _⟩ := upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx
    by_cases hk : x.key ∈ selected W ws s
    · obtain ⟨n', hu, _⟩ := u₁ hk
      exact .inr (.inl (there h₁ ((fill_unit (flushCx W ws) s us hu).1 (ready_on rfl)) rfl))
    · obtain ⟨g, vw, hst⟩ : ∃ g vw, x.st = .leaving g vw := by
        cases hst : x.st with
        | on => exact absurd hst hl
        | leaving g vw => exact ⟨g, vw, rfl⟩
      obtain ⟨f₁, f₂⟩ := fill_unit (flushCx W ws) s us (u₂ hk g vw hst)
      cases hr : ready W.now (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t x with
      | false => exact .inr (.inl (there h₁ (f₁ hr) rfl))
      | true =>
        refine .inr (.inr fun e rd he => ?_)
        have := h₂ _ (f₂ hr _ (List.mem_cons_of_mem _ (goneEvs_td _ he)))
        rwa [show look (flushCx W ws).env (flushCx W ws).view = look (ws ++ W.env) (olds W.env ws) from rfl,
          Rd.eval_congr (look_olds (ws ++ W.env) W.env ws)] at this

/-! ## The initial `inert` value -/

/-- The elements of content with their records. -/
def recsOf : N → List (Nat × Rec)
  | .nil => []
  | .el e r _ _ a b => (e, r) :: (recsOf a ++ recsOf b)
  | .slot _ us n => recsOf us ++ recsOf n
  | .unit _ _ _ a n => recsOf a ++ recsOf n

theorem elems_recsOf {lv : Bool} {t : N} {p : Nat × Rec} :
    p ∈ recsOf t ↔ ∃ z ∈ elems lv t, z.e = p.1 ∧ z.r = p.2 := by
  induction t generalizing lv with
  | nil => simp [recsOf, elems]
  | el e r i ms a b iha ihb =>
    simp only [recsOf, elems, List.mem_cons, List.mem_append, iha (lv := lv), ihb (lv := lv)]
    constructor
    · rintro (rfl | ⟨z, h, h'⟩ | ⟨z, h, h'⟩)
      · exact ⟨_, .inl rfl, rfl, rfl⟩
      · exact ⟨z, .inr (.inl h), h'⟩
      · exact ⟨z, .inr (.inr h), h'⟩
    · rintro ⟨z, rfl | h | h, h'⟩
      · exact .inl (Prod.ext h'.1.symm h'.2.symm)
      · exact .inr (.inl ⟨z, h, h'⟩)
      · exact .inr (.inr ⟨z, h, h'⟩)
  | slot s us n iha ihb =>
    simp only [recsOf, elems, List.mem_append, iha (lv := lv), ihb (lv := lv)]
    constructor
    · rintro (⟨z, h, h'⟩ | ⟨z, h, h'⟩)
      · exact ⟨z, .inl h, h'⟩
      · exact ⟨z, .inr h, h'⟩
    · rintro ⟨z, h | h, h'⟩
      · exact .inl ⟨z, h, h'⟩
      · exact .inr ⟨z, h, h'⟩
  | unit u key st a n iha ihb =>
    simp only [recsOf, elems, List.mem_append, iha (lv := lv || st != .on), ihb (lv := lv)]
    constructor
    · rintro (⟨z, h, h'⟩ | ⟨z, h, h'⟩)
      · exact ⟨z, .inl h, h'⟩
      · exact ⟨z, .inr h, h'⟩
    · rintro ⟨z, h | h, h'⟩
      · exact .inl ⟨z, h, h'⟩
      · exact .inr ⟨z, h, h'⟩

/-- An element is an old one with the same record, or a new one whose `inert` property has the value of its
    record. -/
def OldOrNew (n : Nat) (old : List (Nat × Rec)) (z : El) : Prop :=
  (z.e, z.r) ∈ old ∨ (n ≤ z.e ∧ z.inert = z.r.inert0)

theorem OldOrNew.mono {n n' : Nat} {old old' : List (Nat × Rec)} {z : El} (h : OldOrNew n old z)
    (hn : n' ≤ n) (ho : ∀ p ∈ old, p ∈ old') : OldOrNew n' old' z :=
  h.imp (ho _) (fun h => ⟨Nat.le_trans hn h.1, h.2⟩)

theorem elems_append (lv : Bool) (a b : N) : elems lv (append a b) = elems lv a ++ elems lv b := by
  induction a with
  | nil => rfl
  | el _ _ _ _ _ _ _ ih | slot _ _ _ _ ih | unit _ _ _ _ _ _ ih => simp [append, elems, ih]

theorem elems_sweep {p : U → Bool} {lk : Env → Nat → Val} {lv : Bool} {t : N} {z : El}
    (h : z ∈ elems lv (sweep p lk t).1) : z ∈ elems lv t := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a n _ ih =>
    simp only [sweep] at h
    simp only [elems, List.mem_append]
    split at h
    · exact .inr (ih h)
    · simp only [elems, List.mem_append] at h
      exact h.imp id ih

theorem recsOf_pause (now : Nat) (d : Bool) (t : N) : recsOf (pause now d t) = recsOf t := by
  induction t generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [pause, recsOf, iha, ihb]
  | slot _ _ _ iha ihb => simp only [pause, recsOf, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [pause, recsOf, iha, ihn]

theorem recsOf_resume (now : Nat) (rs : Option Bool) (t : N) : recsOf (resume now rs t) = recsOf t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, recsOf, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, recsOf, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, recsOf, iha, ihn]

theorem new_keys {g : Val → Nat → Out} {ks : List Val} {n : Nat} {lv : Bool} {z : El}
    (hf : ∀ key n, n ≤ (g key n).n)
    (h : ∀ key n lv, z ∈ elems lv (g key n).t → n ≤ z.e ∧ z.inert = z.r.inert0)
    (hz : z ∈ elems lv (instKeys g ks n).t) : n ≤ z.e ∧ z.inert = z.r.inert0 := by
  induction ks generalizing n with
  | nil => simp [instKeys, elems] at hz
  | cons key ks ih =>
    simp only [instKeys, elems, List.mem_append] at hz
    have := hf key (n + 1)
    rcases hz with hz | hz
    · have := h _ _ _ hz; exact ⟨by omega, this.2⟩
    · have := ih hz; exact ⟨by omega, this.2⟩

theorem new_inst {cx : Cx} {ie : Bool} (P : T) {d : Bool} {path : List Nat} {n : Nat} {lv : Bool} {z : El}
    (hz : z ∈ elems lv (inst cx ie P d path n).t) : n ≤ z.e ∧ z.inert = z.r.inert0 := by
  induction P generalizing d path n lv with
  | nil => simp [inst, elems] at hz
  | el id dirs i0 td kids next iha ihb =>
    simp only [inst, elems, List.mem_cons, List.mem_append] at hz
    have := (fresh_inst cx ie kids d path (n + 1)).1
    rcases hz with rfl | hz | hz
    · exact ⟨Nat.le_refl _, rfl⟩
    · have := iha hz; exact ⟨by omega, this.2⟩
    · have := ihb hz; exact ⟨by omega, this.2⟩
  | slot k v body next iha ihb =>
    simp only [inst, elems, List.mem_append] at hz
    have := (fresh_keys (g := fun key => inst cx ie (body key) (d && !k.scoping) (ext k path key))
      (fun key n => fresh_inst _ _ _ _ _ n) (k.wants (valOf cx.env v)) (n + 1)).1
    rcases hz with hz | hz
    · have := new_keys (fun key n => (fresh_inst _ _ _ _ _ n).1) (fun key n lv hz => iha _ hz) hz
      exact ⟨by omega, this.2⟩
    · have := ihb hz; exact ⟨by omega, this.2⟩

theorem old_or_new {cx : Cx} {rs : Option Bool} {q : Kind × Val} {n : Nat} {t : N} {lv : Bool} {z : El}
    (hz : z ∈ elems lv (upd cx rs q n t).t) : OldOrNew n (recsOf t) z := by
  induction t generalizing rs q n lv with
  | nil => simp [upd, elems] at hz
  | el e r i ms a b iha ihb =>
    simp only [upd, elems, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact .inl (.head _)
    · exact (iha hz).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])
    · exact (ihb hz).mono (from_upd cx rs q n a).1 (fun p h => by simp [recsOf, h])
  | slot s us nx iha ihb =>
    simp only [upd, elems, List.mem_append] at hz
    have h₁ := (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)
    rcases hz with hz | hz
    · simp only [fill, elems_append, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (iha (elems_sweep hz)).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])
      · have := new_keys (fun key n => (fresh_inst _ _ _ _ _ n).1) (fun key n lv hz => new_inst _ hz) hz
        exact .inr ⟨Nat.le_trans h₁.1 this.1, this.2⟩
    · exact (ihb hz).mono (from_fill cx s us h₁).1 (fun p h => by simp [recsOf, h])
  | unit u key st a nx iha ihb =>
    simp only [upd] at hz
    split at hz
    · simp only [elems, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (iha hz).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])
      · exact (ihb hz).mono (from_upd cx _ q n a).1 (fun p h => by simp [recsOf, h])
    · split at hz
      · simp only [elems, List.mem_append] at hz
        rcases hz with hz | hz
        · exact .inl (List.mem_append_left _ (elems_recsOf.2 ⟨z, hz, rfl, rfl⟩))
        · exact (ihb hz).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])
      · split at hz
        · exact (ihb hz).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])
        · simp only [elems, List.mem_append] at hz
          rcases hz with hz | hz
          · have := (elems_recsOf (p := (z.e, z.r))).2 ⟨z, hz, rfl, rfl⟩
            rw [recsOf_pause, recsOf_resume] at this
            exact .inl (List.mem_append_left _ this)
          · exact (ihb hz).mono (Nat.le_refl _) (fun p h => by simp [recsOf, h])

theorem recsOf_settle {env : Env} {now : Nat} {t : N} {p : Nat × Rec} (h : p ∈ recsOf (settle env now t).1) :
    p ∈ recsOf t := by
  induction t with
  | nil => exact h
  | el e r i ms a b iha ihb =>
    simp only [settle, recsOf, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp id (Or.imp iha ihb)
  | slot s us n iha ihb =>
    simp only [settle, recsOf, List.mem_append] at h ⊢
    refine h.imp (fun h => iha ?_) ihb
    obtain ⟨z, hz, h⟩ := (elems_recsOf (lv := false)).1 h
    exact elems_recsOf.2 ⟨z, elems_sweep hz, h⟩
  | unit u key st a n iha ihb =>
    simp only [settle, recsOf, List.mem_append] at h ⊢
    exact h.imp iha ihb

/-- transition.outro.inert: `inert0`, the value that `outro_inert` and `resume_inert` restore, is the value
    of the `inert` property when the element was created. After any operation, an element is either one from
    before the operation, with the same `inert0`, or a new one, whose `inert` property has the value
    `inert0`. -/
theorem inert0_created {P : T} {W : World} (h : Reach P W) (o : Op) : ∀ z ∈ elems false (step W o).tree,
    (∃ y ∈ elems false W.tree, y.e = z.e ∧ y.r = z.r) ∨ (z.e ∉ ids W.tree ∧ z.inert = z.r.inert0) := by
  intro z hz
  cases o with
  | flush ws =>
    rcases old_or_new (t := W.tree) hz with h₁ | ⟨h₁, h₂⟩
    · exact .inl (elems_recsOf.1 h₁)
    · exact .inr ⟨fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.ids.lt hc) h₁), h₂⟩
  | frame dt => exact .inl (elems_recsOf.1 (recsOf_settle ((elems_recsOf (p := (z.e, z.r))).2 ⟨z, hz, rfl, rfl⟩)))

/-- The same for the elements of the first render. -/
theorem inert0_start (P : T) (env : Env) (ie : Bool) :
    ∀ z ∈ elems false (start P env ie).tree, z.inert = z.r.inert0 := fun _ hz => (new_inst P hz).2

end SvelteRender.Pkg13Transitions09
