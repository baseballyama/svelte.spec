/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the content of a unit that is selected again, the
  elements that no transition starts for, the `inert` property of the elements, and the teardown
  functions.
-/
import SvelteRender.Pkg13Transitions09Units

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val)

/-! ## Content that is selected again -/

/-- The elements of content that the values `env` select: every unit around them in the content has a
    selected key. `q` is the construct whose units the content has. -/
def kept (env : Env) : Kind × Val → N → List Nat
  | _, .nil => []
  | q, .el e _ _ _ a b => e :: (kept env q a ++ kept env q b)
  | q, .slot s us n => kept env (s.k, valOf env s.v) us ++ kept env q n
  | q, .unit _ key _ a n => (if key ∈ q.1.wants q.2 then kept env q a else []) ++ kept env q n

theorem kept_append {env : Env} {q : Kind × Val} {a b : N} {e : Nat} (h : e ∈ kept env q a) :
    e ∈ kept env q (append a b) := by
  induction a with
  | nil => simp [kept] at h
  | el _ _ _ _ _ _ _ ih | slot _ _ _ _ ih =>
    simp only [append, kept, List.mem_cons, List.mem_append] at h ⊢
    first
      | exact h.imp id (Or.imp id ih)
      | exact h.imp id ih
  | unit _ _ _ _ _ _ ih => simp only [append, kept, List.mem_append] at h ⊢; exact h.imp id ih

/-- The elements that an update keeps are in the content after it, with those of units that no outro
    keeps left out. -/
theorem kept_sweep {env : Env} {q : Kind × Val} {p : U → Bool} {lk : Env → Nat → Val} {t : N} {e : Nat}
    (hp : ∀ x ∈ units t, x.key ∈ q.1.wants q.2 → p x = false) (h : e ∈ kept env q t) :
    e ∈ kept env q (sweep p lk t).1 := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a nx _ ih =>
    simp only [kept, List.mem_append] at h
    have ih := fun h => ih (fun x hx => hp x (by simp [units, hx])) h
    simp only [sweep]
    split
    · rename_i hr
      rcases h with h | h
      · split at h
        · rename_i hk
          rw [hp ⟨u, key, st, a⟩ (by simp [units]) hk] at hr; cases hr
        · simp at h
      · exact ih h
    · simp only [kept, List.mem_append]; exact h.imp id ih

theorem kept_upd (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) {t : N} {e : Nat}
    (h : e ∈ kept cx.env q t) : e ∈ kept cx.env q (upd cx rs q n t).t := by
  induction t generalizing rs q n with
  | nil => exact h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [upd, kept, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp id (Or.imp (iha _ _ _) (ihb _ _ _))
  | slot s us nx iha ihb =>
    simp only [upd, kept, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) (ihb _ _ _)
    refine kept_append (kept_sweep (fun x hx hk => ?_) (iha (inner s.k rs) (s.k, valOf cx.env s.v) n h))
    obtain ⟨z, _, ⟨_, _, rfl⟩ | ⟨hn, rfl, _⟩ | ⟨hn, _, _, rfl⟩⟩ := upd_unit_inv _ _ _ _ hx
    · exact ready_on rfl
    · exact absurd hk hn
    · exact absurd hk hn
  | unit u key st a nx iha ihb =>
    simp only [kept, List.mem_append] at h
    simp only [upd]
    split
    · rename_i hk
      simp only [kept, List.mem_append]
      rw [ite_eq_left hk] at h ⊢
      exact h.imp (iha _ _ _) (ihb _ _ _)
    · rename_i hk
      rw [ite_eq_right hk] at h
      have h := ihb rs q n (h.resolve_left (by simp))
      split
      · simp only [kept, List.mem_append]; exact .inr h
      · split
        · exact h
        · simp only [kept, List.mem_append]; exact .inr h

theorem kept_sub_els {env : Env} {q : Kind × Val} {t : N} {e : Nat} (h : e ∈ kept env q t) :
    e ∈ els t := by
  induction t generalizing q with
  | nil => simp [kept] at h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [kept, els, List.mem_cons, List.mem_append] at h ⊢; exact h.imp id (Or.imp iha ihb)
  | slot _ _ _ iha ihb => simp only [kept, els, List.mem_append] at h ⊢; exact h.imp iha ihb
  | unit _ _ st _ _ iha ihb =>
    simp only [kept, els, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) ihb
    split at h
    · exact iha h
    · simp at h

/-- When a unit is selected again, TransitionIn is performed for each manager of TransitionsOf it. -/
theorem resume_evs (cx : Cx) (d : Bool) (q : Kind × Val) (n : Nat) {t : N} {x : Nat × Nat × Mgr}
    (hx : x ∈ tOf d t) : inEv cx.now x ∈ (upd cx (some d) q n t).evs := by
  induction t generalizing d q n with
  | nil => simp [tOf] at hx
  | el e r i ms a b iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [upd, List.mem_append]
    rcases hx with hx | hx | hx
    · exact .inl (List.mem_map_of_mem hx)
    · exact .inr (.inl (iha _ _ _ hx))
    · exact .inr (.inr (ihb _ _ _ hx))
  | slot s us nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [upd, fill, List.mem_append]
    exact hx.imp (fun hx => .inl (iha _ _ _ hx)) (ihb _ _ _)
  | unit u key st a nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [upd]
    cases st with
    | leaving g vw =>
      have := fun n => ihb d q n (hx.resolve_left (by simp))
      split
      · exact List.mem_append_right _ (this _)
      · exact this _
    | on =>
      simp only [ite_true] at hx
      split
      · simp only [List.mem_append]; exact hx.imp (iha _ _ _) (ihb _ _ _)
      · simp only
        split <;> simp only [List.mem_append, List.mem_cons]
        · rcases hx with hx | hx
          · exact .inl (List.mem_map_of_mem hx)
          · exact .inr (.inr (.inr (ihb _ _ _ hx)))
        · rcases hx with hx | hx
          · exact .inl (List.mem_map_of_mem hx)
          · exact .inr (.inr (ihb _ _ _ hx))

/-- TransitionsOf (sec-transitionsof), without the managers of units in the content that the values `env`
    do not select. -/
def tOfK (env : Env) : Kind × Val → Bool → N → List (Nat × Nat × Mgr)
  | _, _, .nil => []
  | q, d, .el e _ _ ms a b => mOf d e ms ++ (tOfK env q d a ++ tOfK env q d b)
  | q, d, .slot s us n => tOfK env (s.k, valOf env s.v) (d && !s.k.scoping) us ++ tOfK env q d n
  | q, d, .unit _ key st a n =>
    (if st = .on ∧ key ∈ q.1.wants q.2 then tOfK env q d a else []) ++ tOfK env q d n

theorem tOf_append (d : Bool) (a b : N) : tOf d (append a b) = tOf d a ++ tOf d b := by
  induction a generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ _ ih | slot _ _ _ _ ih | unit _ _ _ _ _ _ ih =>
    simp only [append, tOf, ih, List.append_assoc]

/-- When a unit is selected again, the managers of TransitionsOf it are afterwards those from before with
    TransitionIn performed. -/
theorem resume_mgrs (cx : Cx) (d : Bool) (q : Kind × Val) (n : Nat) {t : N} {x : Nat × Nat × Mgr}
    (hx : x ∈ tOfK cx.env q d t) :
    (x.1, x.2.1, x.2.2.tin cx.now) ∈ tOf d (upd cx (some d) q n t).t := by
  induction t generalizing d q n with
  | nil => simp [tOfK] at hx
  | el e r i ms a b iha ihb =>
    simp only [tOfK, List.mem_append] at hx
    simp only [upd, tOf, List.mem_append]
    rcases hx with hx | hx | hx
    · refine .inl ?_
      simp only [msIn]
      rw [mOf_map (by intro m; split <;> simp)]
      exact List.mem_map.2 ⟨x, hx, by simp [mOf_sel hx]⟩
    · exact .inr (.inl (iha _ _ _ hx))
    · exact .inr (.inr (ihb _ _ _ hx))
  | slot s us nx iha ihb =>
    simp only [tOfK, List.mem_append] at hx
    simp only [upd, fill, tOf, tOf_append, tOf_sweep (fun _ => ready_on), List.mem_append]
    exact hx.imp (fun hx => .inl (iha _ _ _ hx)) (ihb _ _ _)
  | unit u key st a nx iha ihb =>
    simp only [tOfK, List.mem_append] at hx
    simp only [upd]
    split
    · simp only [tOf, List.mem_append, ite_true]
      refine hx.imp (fun hx => ?_) (ihb _ _ _)
      split at hx
      · rename_i h; rw [h.1]; exact iha _ _ _ hx
      · simp at hx
    · rename_i hk
      have h := fun n => ihb d q n (hx.resolve_left (by simp [hk]))
      split
      · simp only [tOf, List.mem_append]; exact .inr (h _)
      · split
        · exact h _
        · simp only [tOf, List.mem_append]; exact .inr (h _)

/-! ## Elements that no transition starts for -/

/-- The elements for which a flush may start a transition: `act` leaves out those in units that are being
    removed and are not selected. -/
def act (env : Env) : Kind × Val → N → List Nat
  | _, .nil => []
  | q, .el e _ _ _ a b => e :: (act env q a ++ act env q b)
  | q, .slot s us n => act env (s.k, valOf env s.v) us ++ act env q n
  | q, .unit _ key st a n =>
    (if key ∈ q.1.wants q.2 then act env q a else if st = .on then own a else []) ++ act env q n

theorem count_own (t : N) (c : Nat) : (own t).count c ≤ (ids t).count c := by
  induction t with
  | nil => simp [own]
  | el => simp only [own, ids, List.count_cons, List.count_append]; omega
  | slot => simp only [own, ids, List.count_cons, List.count_append]; omega
  | unit u key st a n iha ihb =>
    simp only [ids, List.count_cons, List.count_append]
    cases st <;> simp [own, List.count_append] <;> omega

theorem count_act (env : Env) (q : Kind × Val) (t : N) (c : Nat) :
    (act env q t).count c ≤ (ids t).count c := by
  induction t generalizing q with
  | nil => simp [act]
  | el _ _ _ _ _ _ iha ihb =>
    have := iha q; have := ihb q
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | slot s _ _ iha ihb =>
    have := iha (s.k, valOf env s.v); have := ihb q
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | unit u key st a n iha ihb =>
    have := iha q; have := ihb q; have := count_own a c
    simp only [act, ids, List.count_cons, List.count_append]
    split
    · omega
    · split
      · omega
      · (try simp only [List.count_nil]); omega

theorem own_units {us : N} {y : U} (hy : y ∈ units us) (hs : y.st ≠ .on) (c : Nat) :
    (own us).count c + (ids y.kids).count c ≤ (ids us).count c := by
  induction us with
  | nil | el | slot => simp [units] at hy
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hy
    simp only [own, ids, List.count_cons, List.count_append]
    rcases hy with rfl | hy
    · have := count_own n c
      rw [ite_eq_right hs]; (try simp only [List.count_nil]); omega
    · have := ih hy
      have := count_own a c
      split <;> (try simp only [List.count_nil]) <;> omega

theorem own_slot {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us) {y : U}
    (hy : y ∈ units us) (hs : y.st ≠ .on) (c : Nat) :
    (own t).count c + (ids y.kids).count c ≤ (ids t).count c := by
  induction h with
  | @here s us n =>
    have := own_units hy hs c; have := count_own n c
    simp only [own, ids, List.count_cons, List.count_append]; omega
  | @inside s us n _ _ _ _ ih =>
    have := ih hy; have := count_own n c
    simp only [own, ids, List.count_cons, List.count_append]; omega
  | @slotNext s us n _ _ _ _ ih =>
    have := ih hy; have := count_own us c
    simp only [own, ids, List.count_cons, List.count_append]; omega
  | @kids e r i ms a b _ _ _ _ ih =>
    have := ih hy; have := count_own b c
    simp only [own, ids, List.count_cons, List.count_append]; omega
  | @elNext e r i ms a b _ _ _ _ ih =>
    have := ih hy; have := count_own a c
    simp only [own, ids, List.count_cons, List.count_append]; omega
  | @unit u key st a n _ _ _ _ ih =>
    have := ih hy; have := count_own n c
    simp only [own, ids, List.count_cons, List.count_append]
    split <;> (try simp only [List.count_nil]) <;> omega
  | @unitNext u key st a n _ _ _ _ ih =>
    have := ih hy; have := count_own a c
    simp only [own, ids, List.count_cons, List.count_append]
    split <;> (try simp only [List.count_nil]) <;> omega

theorem act_units {env : Env} {q : Kind × Val} {us : N} {y : U} (hy : y ∈ units us) (hs : y.st ≠ .on)
    (hk : y.key ∉ q.1.wants q.2) (c : Nat) :
    (act env q us).count c + (ids y.kids).count c ≤ (ids us).count c := by
  induction us with
  | nil | el | slot => simp [units] at hy
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hy
    simp only [act, ids, List.count_cons, List.count_append]
    rcases hy with rfl | hy
    · have := count_act env q n c
      rw [ite_eq_right hk, ite_eq_right hs]; (try simp only [List.count_nil]); omega
    · have := ih hy
      have := count_act env q a c
      have := count_own a c
      split
      · omega
      · split <;> (try simp only [List.count_nil]) <;> omega

/-- The elements of a unit that is being removed and that its own construct does not select are not among
    those that may start a transition, wherever the construct is. -/
theorem act_slot {env : Env} {q : Kind × Val} {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : InS t enc s us) {y : U} (hy : y ∈ units us) (hs : y.st ≠ .on)
    (hk : y.key ∉ s.k.wants (valOf env s.v)) (c : Nat) :
    (act env q t).count c + (ids y.kids).count c ≤ (ids t).count c := by
  induction h generalizing q with
  | @here s us n =>
    have := act_units (env := env) (q := (s.k, valOf env s.v)) hy hs hk c; have := count_act env q n c
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | @inside s us n _ _ _ _ ih =>
    have := ih (q := (s.k, valOf env s.v)) hy hk; have := count_act env q n c
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | @slotNext s us n _ _ _ _ ih =>
    have := ih (q := q) hy hk; have := count_act env (s.k, valOf env s.v) us c
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | @kids e r i ms a b _ _ _ _ ih =>
    have := ih (q := q) hy hk; have := count_act env q b c
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | @elNext e r i ms a b _ _ _ _ ih =>
    have := ih (q := q) hy hk; have := count_act env q a c
    simp only [act, ids, List.count_cons, List.count_append]; omega
  | @unit u key st a n _ _ _ h ih =>
    have := ih (q := q) hy hk; have := count_act env q n c; have := own_slot h hy hs c
    simp only [act, ids, List.count_cons, List.count_append]
    split
    · omega
    · split <;> (try simp only [List.count_nil]) <;> omega
  | @unitNext u key st a n _ _ _ _ ih =>
    have := ih (q := q) hy hk; have := count_act env q a c; have := count_own a c
    simp only [act, ids, List.count_cons, List.count_append]
    split
    · omega
    · split <;> (try simp only [List.count_nil]) <;> omega

theorem InOn.mem_own {t : N} {d : Bool} {e j : Nat} {m : Mgr} (h : InOn t d e j m) : e ∈ own t := by
  induction h <;> simp_all [own]

theorem tOf_own {d : Bool} {t : N} {x : Nat × Nat × Mgr} (h : x ∈ tOf d t) : x.1 ∈ own t := by
  obtain ⟨_, h, _⟩ := mem_tOf.1 (show (x.1, x.2.1, x.2.2) ∈ tOf d t from h)
  exact h.mem_own

theorem tOfO_own {rs : Option Bool} {t : N} {x : Nat × Nat × Mgr} (h : x ∈ tOfO rs t) : x.1 ∈ own t := by
  cases rs with
  | none => simp [tOfO] at h
  | some d => exact tOf_own h

theorem play_act (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) (t : N) :
    ∀ ev ∈ (upd cx rs q n t).evs, ev.play = true → ev.id ∈ act cx.env q t ∨ n ≤ ev.id := by
  induction t generalizing rs q n with
  | nil => simp [upd]
  | el e r i ms a b iha ihb =>
    intro ev h hp
    have hn := (from_upd cx rs q n a).1
    simp only [upd, List.mem_append, List.mem_map] at h
    simp only [act, List.mem_cons, List.mem_append]
    rcases h with ⟨x, hx, rfl⟩ | h | h
    · rw [inEv_id, mOfO_fst hx]; simp
    · rcases iha _ _ _ _ h hp with h | h <;> simp [h]
    · rcases ihb _ _ _ _ h hp with h | h
      · simp [h]
      · exact .inr (by omega)
  | slot s us nx iha ihb =>
    intro ev h hp
    have hn := (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us).1
    have hn' := (from_fill cx s us (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)).1
    simp only [upd, List.mem_append] at h
    simp only [act, List.mem_append]
    rcases h with h | h
    · rcases fill_ev h with h | ⟨_, h⟩ | ⟨h, _⟩
      · rcases iha _ _ _ _ h hp with h | h <;> simp [h]
      · simp [h] at hp
      · exact .inr (by omega)
    · rcases ihb _ _ _ _ h hp with h | h
      · simp [h]
      · exact .inr (by omega)
  | unit u key st a nx iha ihb =>
    intro ev h hp
    simp only [act, List.mem_append]
    simp only [upd] at h
    split at h
    · rename_i hk
      rw [ite_eq_left hk]
      have hn := (from_upd cx (modeOf rs st) q n a).1
      simp only [List.mem_append] at h
      rcases h with h | h
      · rcases iha _ _ _ _ h hp with h | h <;> simp [h]
      · rcases ihb _ _ _ _ h hp with h | h
        · simp [h]
        · exact .inr (by omega)
    · rename_i hk
      rw [ite_eq_right hk]
      split at h
      · rcases ihb _ _ _ _ h hp with h | h <;> simp [h]
      · split at h <;> simp only [List.mem_append, List.mem_cons, List.mem_map] at h
        · rcases h with ⟨x, hx, rfl⟩ | rfl | h | h
          · rw [inEv_id]; simp [tOfO_own hx]
          · simp [Ev.play] at hp
          · simp [(goneEvs_id h).2] at hp
          · rcases ihb _ _ _ _ h hp with h | h <;> simp [h]
        · rcases h with ⟨x, hx, rfl⟩ | h | h
          · rw [inEv_id]; simp [tOfO_own hx]
          · obtain ⟨x, hx, _, rfl⟩ := outEvs_id h
            have := tOf_own hx
            rw [own_resume] at this
            simp [Ev.id, this]
          · rcases ihb _ _ _ _ h hp with h | h <;> simp [h]

/-! ## Which outros a unit that is removed starts -/

/-- An outro that starts for an element of a unit that the update removes is one of TransitionsOf the
    unit. -/
theorem outro_unit (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) {us : N} {x : U}
    (hx : x ∈ units us) (hk : x.key ∉ q.1.wants q.2) (hs : x.st = .on) (hd : (ids us).Nodup)
    (hn : ∀ c ∈ ids us, c < n) {e i p : Nat} (he : e ∈ ids x.kids)
    (h : .outro e i p ∈ (upd cx rs q n us).evs) :
    ∃ m, (e, i, m) ∈ tOf true (resume cx.now rs x.kids) ∧ m.d.isOut = true := by
  induction us generalizing n with
  | nil | el | slot => simp [units] at hx
  | unit u key st a nx _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    have hin : ∀ {l : List (Nat × Nat × Mgr)}, ¬ (.outro e i p ∈ l.map (inEv cx.now)) := by
      intro l h
      obtain ⟨y, _, h⟩ := List.mem_map.1 h
      have := inEv_outro cx.now y
      rw [h] at this; simp [Ev.isOutro] at this
    simp only [upd] at h
    rcases hx with rfl | hx
    · simp only at hs hk he
      subst hs
      have hr : ∀ {n'}, n ≤ n' → ¬ (.outro e i p ∈ (upd cx rs q n' nx).evs) := by
        intro n' hn' h
        rcases upd_ev _ _ _ _ _ _ h with h | h
        · exact hd.2.2.2 _ he _ h rfl
        · have := hn e (.inr (.inl he)); simp only [Ev.id] at h; omega
      rw [ite_eq_right hk] at h
      simp only at h
      split at h
      · simp only [List.mem_append, List.mem_cons] at h
        rcases h with h | h | h | h
        · exact (hin h).elim
        · cases h
        · have := (goneEvs_id h).2; simp [Ev.play] at this
        · exact (hr (Nat.le_refl _) h).elim
      · simp only [List.mem_append] at h
        rcases h with h | h | h
        · exact (hin h).elim
        · obtain ⟨y, hy, ho, h⟩ := outEvs_id h
          simp only [Ev.outro.injEq] at h
          obtain ⟨rfl, rfl, _⟩ := h
          exact ⟨y.2.2, hy, ho⟩
        · exact (hr (Nat.le_refl _) h).elim
    · have hm : e ∈ ids nx := List.count_pos_iff.1
        (Nat.lt_of_lt_of_le (List.count_pos_iff.2 he) (by have := units_ids hx e; omega))
      have hna : e ∉ ids a := fun h => hd.2.2.2 _ h _ hm rfl
      have hlt := hn e (.inr (.inr hm))
      split at h
      · have hn' := (from_upd cx (modeOf rs st) q n a).1
        rcases List.mem_append.1 h with h | h
        · rcases upd_ev _ _ _ _ _ _ h with h | h
          · exact (hna h).elim
          · simp only [Ev.id] at h; omega
        · exact ih _ hx hd.2.2.1 (fun c hc => Nat.lt_of_lt_of_le (hn _ (.inr (.inr hc))) hn') h
      · have ih := ih n hx hd.2.2.1 (fun c hc => hn _ (.inr (.inr hc)))
        split at h
        · exact ih h
        · split at h <;> simp only [List.mem_append, List.mem_cons] at h
          · rcases h with h | h | h | h
            · exact (hin h).elim
            · cases h
            · have := (goneEvs_id h).2; simp [Ev.play] at this
            · exact ih h
          · rcases h with h | h | h
            · exact (hin h).elim
            · obtain ⟨y, hy, _, h⟩ := outEvs_id h
              have := tOf_els hy
              rw [els_resume] at this
              simp only [Ev.outro.injEq] at h
              rw [← h.1] at this
              exact (hna (els_sub_ids this)).elim
            · exact ih h

/-! ## The `inert` property -/

/-- An element in the document: whether it is in a unit that is being removed, its number, its record, the
    value of its `inert` property, and its managers. -/
structure El where
  leaving : Bool
  e : Nat
  r : Rec
  inert : Bool
  ms : List Mgr

/-- The elements in the document. -/
def elems (lv : Bool) : N → List El
  | .nil => []
  | .el e r i ms a b => ⟨lv, e, r, i, ms⟩ :: (elems lv a ++ elems lv b)
  | .slot _ us n => elems lv us ++ elems lv n
  | .unit _ _ st a n => elems (lv || st != .on) a ++ elems lv n

theorem ok_elems {c : Option Bool} {lv : Bool} {t : N} (h : Ok c t) (hc : lv = false → c = none) :
    ∀ x ∈ elems lv t, x.inert = (x.r.inert0 || x.ms.any Mgr.outing) ∧
      (x.leaving = false → ∀ m ∈ x.ms, m.outing = false) := by
  induction t generalizing c lv with
  | nil => simp [elems]
  | el e r i ms a b iha ihb =>
    intro x hx
    simp only [elems, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · refine ⟨h.2.1, fun hl m hm => ?_⟩
      have := h.1 m hm
      rwa [hc hl] at this
    · exact iha h.2.2.1 hc x hx
    · exact ihb h.2.2.2 hc x hx
  | slot s us nx iha ihb =>
    intro x hx
    simp only [elems, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha h.2.1 (fun hl => by rw [hc hl]; rfl) x hx
    · exact ihb h.2.2 hc x hx
  | unit u key st a nx iha ihb =>
    intro x hx
    simp only [elems, List.mem_append] at hx
    rcases hx with hx | hx
    · refine iha h.1 (fun hl => ?_) x hx
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hl
      rw [hl.2, hc hl.1]; rfl
    · exact ihb h.2 hc x hx

theorem mem_mOf {d : Bool} {e : Nat} {ms : List Mgr} {x : Nat × Nat × Mgr} (h : x ∈ mOf d e ms) :
    x.2.2 ∈ ms := by
  unfold mOf at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  have := List.mem_zipIdx' (List.mem_filter.1 hy).1
  exact this.2 ▸ List.getElem_mem _

/-- The outros of TransitionsOf a unit that is being removed are not aborted. -/
theorem ok_outing {d : Bool} {t : N} (h : Ok (some d) t) {x : Nat × Nat × Mgr} (hx : x ∈ tOf d t)
    (ho : x.2.2.d.isOut = true) : x.2.2.outing = true := by
  induction t generalizing d with
  | nil => simp [tOf] at hx
  | el e r i ms a b iha ihb =>
    simp only [tOf, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · rw [h.1 _ (mem_mOf hx)]; simp [expect, mOf_sel hx, ho]
    · exact iha h.2.2.1 hx
    · exact ihb h.2.2.2 hx
  | slot s us nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha h.2.1 hx
    · exact ihb h.2.2 hx
  | unit u key st a nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · rename_i hs; subst hs; exact iha h.1 hx
      · simp at hx
    · exact ihb h.2 hx

/-- An element with a manager in TransitionsOf is in the document. -/
theorem tOf_elems {d lv : Bool} {t : N} {x : Nat × Nat × Mgr} (hx : x ∈ tOf d t) :
    ∃ y ∈ elems lv t, y.e = x.1 ∧ x.2.2 ∈ y.ms := by
  induction t generalizing d lv with
  | nil => simp [tOf] at hx
  | el e r i ms a b iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [elems, List.mem_cons, List.mem_append]
    rcases hx with hx | hx | hx
    · exact ⟨_, .inl rfl, (mOf_fst hx).symm, mem_mOf hx⟩
    · obtain ⟨y, hy, h⟩ := iha (lv := lv) hx; exact ⟨y, .inr (.inl hy), h⟩
    · obtain ⟨y, hy, h⟩ := ihb (lv := lv) hx; exact ⟨y, .inr (.inr hy), h⟩
  | slot s us nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [elems, List.mem_append]
    rcases hx with hx | hx
    · obtain ⟨y, hy, h⟩ := iha (lv := lv) hx; exact ⟨y, .inl hy, h⟩
    · obtain ⟨y, hy, h⟩ := ihb (lv := lv) hx; exact ⟨y, .inr hy, h⟩
  | unit u key st a nx iha ihb =>
    simp only [tOf, List.mem_append] at hx
    simp only [elems, List.mem_append]
    rcases hx with hx | hx
    · split at hx
      · obtain ⟨y, hy, h⟩ := iha (lv := lv || st != .on) hx; exact ⟨y, .inl hy, h⟩
      · simp at hx
    · obtain ⟨y, hy, h⟩ := ihb (lv := lv) hx; exact ⟨y, .inr hy, h⟩

theorem OnS.elems {t : N} {enc : List Nat} {s : Sd} {us : N} (h : OnS t enc s us) {lv : Bool} {x : El}
    (hx : x ∈ elems lv us) : x ∈ elems lv t := by
  induction h with
  | here => simp only [Pkg13Transitions09.elems, List.mem_append]; exact .inl hx
  | inside _ ih => simp only [Pkg13Transitions09.elems, List.mem_append]; exact .inl (ih hx)
  | slotNext _ ih => simp only [Pkg13Transitions09.elems, List.mem_append]; exact .inr (ih hx)
  | kids _ ih => simp only [Pkg13Transitions09.elems, List.mem_cons, List.mem_append]; exact .inr (.inl (ih hx))
  | elNext _ ih => simp only [Pkg13Transitions09.elems, List.mem_cons, List.mem_append]; exact .inr (.inr (ih hx))
  | unit _ ih => simp only [Pkg13Transitions09.elems, List.mem_append]; exact .inl (by simpa using ih hx)
  | unitNext _ ih => simp only [Pkg13Transitions09.elems, List.mem_append]; exact .inr (ih hx)

theorem unit_elems {us : N} {x : U} (hx : x ∈ units us) (hs : x.st = .on) {lv : Bool} {y : El}
    (hy : y ∈ elems lv x.kids) : y ∈ elems lv us := by
  induction us with
  | nil | el | slot => simp [units] at hx
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [Pkg13Transitions09.elems, List.mem_append]
    rcases hx with rfl | hx
    · simp only at hs; subst hs; exact .inl (by simpa using hy)
    · exact .inr (ih hx)

/-! ## Teardown functions -/

/-- The teardown functions of the elements of content: the element and what the function reads. -/
def tds : N → List (Nat × Rd)
  | .nil => []
  | .el e r _ _ a b => (match r.td with | some rd => [(e, rd)] | none => []) ++ (tds a ++ tds b)
  | .slot _ us n => tds us ++ tds n
  | .unit _ _ _ a n => tds a ++ tds n

theorem goneEvs_td (lk : Nat → Val) {t : N} {x : Nat × Rd} (h : x ∈ tds t) :
    .teardown x.1 (x.2.eval lk) ∈ goneEvs lk t := by
  induction t with
  | nil => simp [tds] at h
  | el e r i ms a b iha ihb =>
    simp only [tds, goneEvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · refine .inr (.inl ?_)
      cases hr : r.td with
      | none => simp [hr] at h
      | some rd => simp only [hr, List.mem_singleton] at h; subst h; simp
    · exact .inr (.inr (.inl (iha h)))
    · exact .inr (.inr (.inr (ihb h)))
  | slot _ _ _ iha ihb | unit _ _ _ _ _ iha ihb =>
    simp only [tds, goneEvs, List.mem_append] at h ⊢; exact h.imp iha ihb

theorem look_olds (env env₀ ws : Env) (v : Nat) :
    look env (olds env₀ ws) v = if v ∈ ws.map (·.1) then valOf env₀ v else valOf env v := by
  unfold look olds
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases h : v = w.1
    · subst h; simp
    · have : (v == w.1) = false := by simpa using h
      simp only [this, h, false_or]
      simpa using ih

theorem Rd.eval_congr {f g : Nat → Val} (h : ∀ v, f v = g v) (rd : Rd) : rd.eval f = rd.eval g := by
  rw [show f = g from funext h]

end SvelteRender.Pkg13Transitions09
