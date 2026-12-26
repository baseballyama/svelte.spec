/-
  Annex D.6 (SvelteRender), package 13-transitions-09: what an operation does to a construct at any
  place of the content, and to each of its units.
-/
import SvelteRender.Pkg13Transitions09Inv

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val)

/-! ## Places -/

/-- The construct `s` with the units `us` is in the content; `enc` are the units around it, from the
    outside. -/
inductive InS : N → List Nat → Sd → N → Prop where
  | here {s us n} : InS (.slot s us n) [] s us
  | inside {s us n enc s' us'} : InS us enc s' us' → InS (.slot s us n) enc s' us'
  | slotNext {s us n enc s' us'} : InS n enc s' us' → InS (.slot s us n) enc s' us'
  | kids {e r i ms a b enc s' us'} : InS a enc s' us' → InS (.el e r i ms a b) enc s' us'
  | elNext {e r i ms a b enc s' us'} : InS b enc s' us' → InS (.el e r i ms a b) enc s' us'
  | unit {u key st a n enc s' us'} : InS a enc s' us' → InS (.unit u key st a n) (u :: enc) s' us'
  | unitNext {u key st a n enc s' us'} : InS n enc s' us' → InS (.unit u key st a n) enc s' us'

/-- The same, where the values `env` select every unit around it. `q` is the kind and the value of the
    construct whose units the content has. -/
inductive SelS (env : Env) : Kind × Val → N → List Nat → Sd → N → Prop where
  | here {q s us n} : SelS env q (.slot s us n) [] s us
  | inside {q s us n enc s' us'} : SelS env (s.k, valOf env s.v) us enc s' us' →
      SelS env q (.slot s us n) enc s' us'
  | slotNext {q s us n enc s' us'} : SelS env q n enc s' us' → SelS env q (.slot s us n) enc s' us'
  | kids {q e r i ms a b enc s' us'} : SelS env q a enc s' us' → SelS env q (.el e r i ms a b) enc s' us'
  | elNext {q e r i ms a b enc s' us'} : SelS env q b enc s' us' → SelS env q (.el e r i ms a b) enc s' us'
  | unit {q u key st a n enc s' us'} : key ∈ q.1.wants q.2 → SelS env q a enc s' us' →
      SelS env q (.unit u key st a n) (u :: enc) s' us'
  | unitNext {q u key st a n enc s' us'} : SelS env q n enc s' us' →
      SelS env q (.unit u key st a n) enc s' us'

/-- The same, where every unit around it is shown. -/
inductive OnS : N → List Nat → Sd → N → Prop where
  | here {s us n} : OnS (.slot s us n) [] s us
  | inside {s us n enc s' us'} : OnS us enc s' us' → OnS (.slot s us n) enc s' us'
  | slotNext {s us n enc s' us'} : OnS n enc s' us' → OnS (.slot s us n) enc s' us'
  | kids {e r i ms a b enc s' us'} : OnS a enc s' us' → OnS (.el e r i ms a b) enc s' us'
  | elNext {e r i ms a b enc s' us'} : OnS b enc s' us' → OnS (.el e r i ms a b) enc s' us'
  | unit {u key a n enc s' us'} : OnS a enc s' us' → OnS (.unit u key .on a n) (u :: enc) s' us'
  | unitNext {u key st a n enc s' us'} : OnS n enc s' us' → OnS (.unit u key st a n) enc s' us'

theorem SelS.inS {env : Env} {q : Kind × Val} {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : SelS env q t enc s us) : InS t enc s us := by
  induction h with
  | here => exact .here
  | inside _ ih => exact .inside ih
  | slotNext _ ih => exact .slotNext ih
  | kids _ ih => exact .kids ih
  | elNext _ ih => exact .elNext ih
  | unit _ _ ih => exact .unit ih
  | unitNext _ ih => exact .unitNext ih

theorem OnS.inS {t : N} {enc : List Nat} {s : Sd} {us : N} (h : OnS t enc s us) : InS t enc s us := by
  induction h with
  | here => exact .here
  | inside _ ih => exact .inside ih
  | slotNext _ ih => exact .slotNext ih
  | kids _ ih => exact .kids ih
  | elNext _ ih => exact .elNext ih
  | unit _ ih => exact .unit ih
  | unitNext _ ih => exact .unitNext ih

theorem mem_units_els {us : N} {x : U} (h : x ∈ units us) {e : Nat} (he : e ∈ els x.kids) :
    e ∈ els us := by
  induction us with
  | nil | el | slot => simp [units] at h
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at h
    simp only [els, List.mem_append]
    rcases h with rfl | h
    · exact .inl he
    · exact .inr (ih h)

/-- The elements of a construct in the content are in the document. -/
theorem InS.els {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us) {e : Nat}
    (he : e ∈ els us) : e ∈ els t := by
  induction h <;> simp_all [Pkg13Transitions09.els]

theorem inS_ids {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us) (c : Nat) :
    (ids us).count c ≤ (ids t).count c := by
  induction h <;> simp only [ids, List.count_cons, List.count_append] <;> omega

theorem units_ids {us : N} {x : U} (h : x ∈ units us) (c : Nat) :
    (ids x.kids).count c + (if x.id = c then 1 else 0) ≤ (ids us).count c := by
  induction us with
  | nil | el | slot => simp [units] at h
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at h
    simp only [ids, List.count_cons, List.count_append, beq_iff_eq]
    rcases h with rfl | h
    · simp only; omega
    · have := ih h; omega

/-! ## The units of a construct after each step -/

theorem units_append {a b : N} {x : U} (h : x ∈ units a) : x ∈ units (append a b) := by
  induction a with
  | nil | el | slot => simp [units] at h
  | unit u key st a n _ ih =>
    simp only [units, append, List.mem_cons] at h ⊢
    exact h.imp id ih

theorem units_append_chain {a b : N} (h : chain a = true) : units (append a b) = units a ++ units b := by
  induction a with
  | nil => rfl
  | el | slot => simp [chain] at h
  | unit u key st a n _ ih => simp only [units, append, List.cons_append, ih h]

theorem units_sweep (p : U → Bool) (lk : Env → Nat → Val) (t : N) :
    units (sweep p lk t).1 = (units t).filter (fun x => !p x) := by
  induction t with
  | nil | el | slot => rfl
  | unit u key st a n _ ih =>
    simp only [sweep, units, List.filter_cons]
    split <;> simp_all [units]

theorem sweep_evs {p : U → Bool} {lk : Env → Nat → Val} {t : N} {x : U} (h : x ∈ units t)
    (hp : p x = true) : .drop x.id ∈ (sweep p lk t).2 ∧
      ∀ ev ∈ goneEvs (lk x.st.view) x.kids, ev ∈ (sweep p lk t).2 := by
  induction t with
  | nil | el | slot => simp [units] at h
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at h
    simp only [sweep]
    rcases h with rfl | h
    · rw [ite_eq_left hp]
      exact ⟨by simp, fun ev hev => by simp [hev]⟩
    · have := ih h
      split
      · exact ⟨by simp [this.1], fun ev hev => by simp [this.2 ev hev]⟩
      · exact this

theorem inS_append {a b : N} {enc : List Nat} {s : Sd} {us : N} (h : InS a enc s us) :
    InS (append a b) enc s us := by
  induction h with
  | here => exact .here
  | inside h _ => exact .inside h
  | slotNext _ ih => exact .slotNext ih
  | kids h _ => exact .kids h
  | elNext _ ih => exact .elNext ih
  | unit h _ => exact .unit h
  | unitNext _ ih => exact .unitNext ih

theorem onS_append {a b : N} {enc : List Nat} {s : Sd} {us : N} (h : OnS a enc s us) :
    OnS (append a b) enc s us := by
  induction h with
  | here => exact .here
  | inside h _ => exact .inside h
  | slotNext _ ih => exact .slotNext ih
  | kids h _ => exact .kids h
  | elNext _ ih => exact .elNext ih
  | unit h _ => exact .unit h
  | unitNext _ ih => exact .unitNext ih

theorem inS_sweep {p : U → Bool} {lk : Env → Nat → Val} {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : InS t enc s us) :
    InS (sweep p lk t).1 enc s us ∨ ∃ c ∈ enc, .drop c ∈ (sweep p lk t).2 := by
  induction h with
  | here => exact .inl .here
  | inside h _ => exact .inl (.inside h)
  | slotNext h _ => exact .inl (.slotNext h)
  | kids h _ => exact .inl (.kids h)
  | elNext h _ => exact .inl (.elNext h)
  | @unit u _ _ _ _ _ _ _ h _ =>
    simp only [sweep]
    split
    · exact .inr ⟨u, by simp, by simp⟩
    · exact .inl (.unit h)
  | unitNext _ ih =>
    simp only [sweep]
    split
    · rcases ih with ih | ⟨c, hc, h⟩
      · exact .inl ih
      · exact .inr ⟨c, hc, by simp [h]⟩
    · rcases ih with ih | ⟨c, hc, h⟩
      · exact .inl (.unitNext ih)
      · exact .inr ⟨c, hc, by simp [h]⟩

theorem onS_sweep {p : U → Bool} {lk : Env → Nat → Val} (hp : ∀ x, x.st = .on → p x = false) {t : N}
    {enc : List Nat} {s : Sd} {us : N} (h : OnS t enc s us) : OnS (sweep p lk t).1 enc s us := by
  induction h with
  | here => exact .here
  | inside h _ => exact .inside h
  | slotNext h _ => exact .slotNext h
  | kids h _ => exact .kids h
  | elNext h _ => exact .elNext h
  | unit h _ => simp only [sweep]; rw [ite_eq_right (by simp [hp])]; exact .unit h
  | unitNext _ ih =>
    simp only [sweep]
    split
    · exact ih
    · exact .unitNext ih

/-! ## A flush -/

/-- The units of a construct that a flush does not update, because a unit around it is not selected:
    unchanged, or paused with that unit. -/
inductive Frozen (now : Nat) (us : N) : N → Prop where
  | same : Frozen now us us
  | paused (d : Bool) (rs : Option Bool) : Frozen now us (pause now d (resume now rs us))

theorem inS_paused {now : Nat} {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us)
    (d : Bool) (rs : Option Bool) :
    ∃ us', InS (pause now d (resume now rs t)) enc s us' ∧ Frozen now us us' := by
  induction h generalizing d rs with
  | here => exact ⟨_, .here, .paused _ _⟩
  | inside _ ih => obtain ⟨us', h₁, h₂⟩ := ih _ _; exact ⟨us', .inside h₁, h₂⟩
  | slotNext _ ih => obtain ⟨us', h₁, h₂⟩ := ih d rs; exact ⟨us', .slotNext h₁, h₂⟩
  | kids _ ih => obtain ⟨us', h₁, h₂⟩ := ih d rs; exact ⟨us', .kids h₁, h₂⟩
  | elNext _ ih => obtain ⟨us', h₁, h₂⟩ := ih d rs; exact ⟨us', .elNext h₁, h₂⟩
  | @unit u key st a n enc s' us' h ih =>
    cases st with
    | on =>
      obtain ⟨us', h₁, h₂⟩ := ih d rs
      exact ⟨us', .unit (by simpa [resume, pause] using h₁), h₂⟩
    | leaving g vw => exact ⟨us', .unit (by simpa [resume, pause] using h), .same⟩
  | unitNext _ ih => obtain ⟨us', h₁, h₂⟩ := ih d rs; exact ⟨us', .unitNext h₁, h₂⟩

/-- The update of a construct with the units `us` (sec-updatebranchslot, sec-createeachblock). -/
def updSlot (cx : Cx) (rs : Option Bool) (n : Nat) (s : Sd) (us : N) : Out :=
  fill cx s us (upd cx rs (s.k, valOf cx.env s.v) n us)

/-- What a flush does to a construct anywhere in the content: a unit around it is destroyed, or the
    construct is not updated, or it is. -/
theorem flush_slot (cx : Cx) {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us)
    (rs : Option Bool) (q : Kind × Val) (n : Nat) :
    (∃ c ∈ enc, .drop c ∈ (upd cx rs q n t).evs) ∨
    (∃ us', InS (upd cx rs q n t).t enc s us' ∧ Frozen cx.now us us') ∨
    (∃ rs' n', InS (upd cx rs q n t).t enc s (updSlot cx rs' n' s us).t ∧
      ∀ ev ∈ (updSlot cx rs' n' s us).evs, ev ∈ (upd cx rs q n t).evs) := by
  induction h generalizing rs q n with
  | here => exact .inr (.inr ⟨_, n, .here, fun ev h => by simp only [upd]; exact List.mem_append_left _ h⟩)
  | @inside s us nx enc s' us' h ih =>
    have hs : ∀ {X : Out} {us''}, InS X.t enc s' us'' →
        InS (fill cx s us X).t enc s' us'' ∨ ∃ c ∈ enc, .drop c ∈ (fill cx s us X).evs := fun hX => by
      rcases inS_sweep (p := ready _ _) (lk := fun _ => look cx.env cx.view) hX with h | ⟨c, hc, h⟩
      · exact .inl (inS_append h)
      · exact .inr ⟨c, hc, by simp only [fill, List.mem_append]; exact .inr (.inl h)⟩
    have he : ∀ {X : Out} ev, ev ∈ X.evs → ev ∈ (fill cx s us X).evs := fun ev h => by
      simp only [fill, List.mem_append]; exact .inl h
    simp only [upd]
    rcases ih (inner s.k rs) (s.k, valOf cx.env s.v) n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
    · exact .inl ⟨c, hc, List.mem_append_left _ (he _ h)⟩
    · rcases hs h₁ with h | ⟨c, hc, h⟩
      · exact .inr (.inl ⟨us'', .inside h, h₂⟩)
      · exact .inl ⟨c, hc, List.mem_append_left _ h⟩
    · rcases hs h₁ with h | ⟨c, hc, h⟩
      · exact .inr (.inr ⟨rs', n', .inside h, fun ev hev => List.mem_append_left _ (he _ (h₂ ev hev))⟩)
      · exact .inl ⟨c, hc, List.mem_append_left _ h⟩
  | slotNext h ih =>
    simp only [upd]
    rcases ih rs q _ with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
    · exact .inl ⟨c, hc, List.mem_append_right _ h⟩
    · exact .inr (.inl ⟨us'', .slotNext h₁, h₂⟩)
    · exact .inr (.inr ⟨rs', n', .slotNext h₁, fun ev hev => List.mem_append_right _ (h₂ ev hev)⟩)
  | kids h ih =>
    simp only [upd]
    rcases ih rs q n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr (.inl ⟨us'', .kids h₁, h₂⟩)
    · exact .inr (.inr ⟨rs', n', .kids h₁, fun ev hev => by simp [h₂ ev hev]⟩)
  | @elNext e r i ms a b enc s' us' h ih =>
    simp only [upd]
    rcases ih rs q (upd cx rs q n a).n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr (.inl ⟨us'', .elNext h₁, h₂⟩)
    · exact .inr (.inr ⟨rs', n', .elNext h₁, fun ev hev => by simp [h₂ ev hev]⟩)
  | @unit u key st a nx enc s' us' h ih =>
    simp only [upd]
    split
    · rcases ih (modeOf rs st) q n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
      · exact .inl ⟨c, by simp [hc], by simp [h]⟩
      · exact .inr (.inl ⟨us'', .unit h₁, h₂⟩)
      · exact .inr (.inr ⟨rs', n', .unit h₁, fun ev hev => by simp [h₂ ev hev]⟩)
    · split
      · exact .inr (.inl ⟨us', .unit h, .same⟩)
      · split
        · exact .inl ⟨u, by simp, by simp⟩
        · obtain ⟨us'', h₁, h₂⟩ := inS_paused (now := cx.now) h true rs
          exact .inr (.inl ⟨us'', .unit h₁, h₂⟩)
  | @unitNext u key st a nx enc s' us' h ih =>
    simp only [upd]
    split
    · rcases ih rs q _ with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
      · exact .inl ⟨c, hc, List.mem_append_right _ h⟩
      · exact .inr (.inl ⟨us'', .unitNext h₁, h₂⟩)
      · exact .inr (.inr ⟨rs', n', .unitNext h₁, fun ev hev => List.mem_append_right _ (h₂ ev hev)⟩)
    · split
      · rcases ih rs q n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
        · exact .inl ⟨c, hc, h⟩
        · exact .inr (.inl ⟨us'', .unitNext h₁, h₂⟩)
        · exact .inr (.inr ⟨rs', n', .unitNext h₁, h₂⟩)
      · split
        · rcases ih rs q n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
          · exact .inl ⟨c, hc, by simp [h]⟩
          · exact .inr (.inl ⟨us'', h₁, h₂⟩)
          · exact .inr (.inr ⟨rs', n', h₁, fun ev hev => by simp [h₂ ev hev]⟩)
        · rcases ih rs q n with ⟨c, hc, h⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs', n', h₁, h₂⟩
          · exact .inl ⟨c, hc, by simp [h]⟩
          · exact .inr (.inl ⟨us'', .unitNext h₁, h₂⟩)
          · exact .inr (.inr ⟨rs', n', .unitNext h₁, fun ev hev => by simp [h₂ ev hev]⟩)

/-- The number of the instance that an event is about. -/
def Ev.id : Ev → Nat
  | .create e | .intro e _ _ | .abort e _ | .outro e _ _ | .drop e | .gone e | .teardown e _ => e

/-- The start of a transition or its end by TransitionIn. -/
def Ev.play : Ev → Bool
  | .intro _ _ _ | .abort _ _ | .outro _ _ _ => true
  | _ => false

/-- An outro starts. -/
def Ev.isOutro : Ev → Bool
  | .outro _ _ _ => true
  | _ => false

theorem inEv_id (now : Nat) (x : Nat × Nat × Mgr) : (inEv now x).id = x.1 := by
  unfold inEv; split <;> rfl

theorem inEv_outro (now : Nat) (x : Nat × Nat × Mgr) : (inEv now x).isOutro = false := by
  unfold inEv; split <;> rfl

theorem mOf_fst {d : Bool} {e : Nat} {ms : List Mgr} {x : Nat × Nat × Mgr} (h : x ∈ mOf d e ms) :
    x.1 = e := by
  unfold mOf at h; obtain ⟨y, _, rfl⟩ := List.mem_map.1 h; rfl

theorem tOf_els {d : Bool} {t : N} {x : Nat × Nat × Mgr} (h : x ∈ tOf d t) : x.1 ∈ els t := by
  obtain ⟨_, h, _⟩ := mem_tOf.1 (show (x.1, x.2.1, x.2.2) ∈ tOf d t from h)
  exact h.mem_els

theorem els_resume (now : Nat) (rs : Option Bool) (t : N) : els (resume now rs t) = els t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, els, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, els, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, els, iha, ihn]

theorem goneEvs_id {lk : Nat → Val} {t : N} {ev : Ev} (h : ev ∈ goneEvs lk t) :
    ev.id ∈ els t ∧ ev.play = false := by
  induction t with
  | nil => simp [goneEvs] at h
  | el e r i ms a b iha ihb =>
    simp only [goneEvs, List.mem_cons, List.mem_append] at h
    simp only [els, List.mem_cons, List.mem_append]
    rcases h with rfl | h | h | h
    · exact ⟨.inl rfl, rfl⟩
    · cases hr : r.td with
      | none => simp [hr] at h
      | some rd => simp only [hr, List.mem_singleton] at h; subst h; exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inr (.inl (iha h).1), (iha h).2⟩
    · exact ⟨.inr (.inr (ihb h).1), (ihb h).2⟩
  | slot _ _ _ iha ihb | unit _ _ _ _ _ iha ihb =>
    simp only [goneEvs, List.mem_append] at h
    simp only [els, List.mem_append]
    rcases h with h | h
    · exact ⟨.inl (iha h).1, (iha h).2⟩
    · exact ⟨.inr (ihb h).1, (ihb h).2⟩

theorem outEvs_id {now : Nat} {l : List (Nat × Nat × Mgr)} {ev : Ev} (h : ev ∈ l.flatMap (outEv now)) :
    ∃ x ∈ l, x.2.2.d.isOut = true ∧ ev = .outro x.1 x.2.1 (x.2.2.outAt now) := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  unfold outEv at h
  split at h
  · exact ⟨x, hx, by assumption, by simpa using h⟩
  · simp at h

theorem sweep_ev {p : U → Bool} {lk : Env → Nat → Val} {t : N} {ev : Ev} (h : ev ∈ (sweep p lk t).2) :
    ev.id ∈ ids t ∧ ev.play = false := by
  induction t with
  | nil | el | slot => simp [sweep] at h
  | unit u key st a n _ ih =>
    simp only [sweep] at h
    simp only [ids, List.mem_cons, List.mem_append]
    split at h
    · simp only [List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr (.inl (els_sub_ids (goneEvs_id h).1)), (goneEvs_id h).2⟩
      · exact ⟨.inr (.inr (ih h).1), (ih h).2⟩
    · exact ⟨.inr (.inr (ih h).1), (ih h).2⟩

theorem keys_ev {g : Val → Nat → Out} (hf : ∀ key n, n ≤ (g key n).n)
    (hg : ∀ key n, ∀ ev ∈ (g key n).evs, n ≤ ev.id ∧ ev.isOutro = false) (ks : List Val) (n : Nat) :
    ∀ ev ∈ (instKeys g ks n).evs, n ≤ ev.id ∧ ev.isOutro = false := by
  induction ks generalizing n with
  | nil => simp [instKeys]
  | cons key ks ih =>
    intro ev h
    simp only [instKeys, List.mem_append] at h
    have := hf key (n + 1)
    rcases h with h | h
    · have := hg _ _ _ h; exact ⟨by omega, this.2⟩
    · have := ih _ _ h; exact ⟨by omega, this.2⟩

theorem inst_ev (cx : Cx) (ie : Bool) (P : T) (d : Bool) (path : List Nat) (n : Nat) :
    ∀ ev ∈ (inst cx ie P d path n).evs, n ≤ ev.id ∧ ev.isOutro = false := by
  induction P generalizing d path n with
  | nil => simp [inst]
  | el id dirs i0 td kids next iha ihb =>
    intro ev h
    simp only [inst, List.mem_cons, List.mem_append] at h
    have := (fresh_inst cx ie kids d path (n + 1)).1
    rcases h with rfl | h | h | h
    · exact ⟨Nat.le_refl _, rfl⟩
    · simp only [newEvs, List.mem_map] at h
      obtain ⟨x, _, rfl⟩ := h
      exact ⟨Nat.le_refl _, rfl⟩
    · have := iha _ _ _ _ h; exact ⟨by omega, this.2⟩
    · have := ihb _ _ _ _ h; exact ⟨by omega, this.2⟩
  | slot k v body next iha ihb =>
    intro ev h
    simp only [inst, List.mem_append] at h
    have := (fresh_keys (fun key n => fresh_inst cx ie (body key) (d && !k.scoping) (ext k path key) n)
      (k.wants (valOf cx.env v)) (n + 1)).1
    rcases h with h | h
    · have := keys_ev (fun key n => (fresh_inst cx ie (body key) _ _ n).1)
        (fun key n => iha key _ _ n) _ _ _ h
      exact ⟨by omega, this.2⟩
    · have := ihb _ _ _ _ h; exact ⟨by omega, this.2⟩

theorem fill_ev {cx : Cx} {s : Sd} {us : N} {X : Out} {ev : Ev} (h : ev ∈ (fill cx s us X).evs) :
    ev ∈ X.evs ∨ (ev.id ∈ ids X.t ∧ ev.play = false) ∨ (X.n ≤ ev.id ∧ ev.isOutro = false) := by
  simp only [fill, List.mem_append] at h
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (sweep_ev h))
  · exact .inr (.inr (keys_ev (fun key n => (fresh_inst cx _ _ _ _ n).1)
      (fun key n => inst_ev cx _ _ _ _ n) _ _ _ h))

theorem mem_ids_upd {cx : Cx} {rs : Option Bool} {q : Kind × Val} {n : Nat} {t : N} {c : Nat}
    (h : c ∈ ids (upd cx rs q n t).t) : c ∈ ids t ∨ n ≤ c := by
  have h₁ := (from_upd cx rs q n t).2 c
  have h₂ := List.count_pos_iff.2 h
  by_cases hc : n ≤ c
  · exact .inr hc
  · refine .inl (List.count_pos_iff.1 ?_)
    have : ind n (upd cx rs q n t).n c = 0 := by unfold ind; split <;> omega
    omega

theorem tOfO_ids {rs : Option Bool} {t : N} {x : Nat × Nat × Mgr} (h : x ∈ tOfO rs t) : x.1 ∈ ids t := by
  cases rs with
  | none => simp [tOfO] at h
  | some d => exact els_sub_ids (tOf_els h)

theorem mOfO_fst {rs : Option Bool} {e : Nat} {ms : List Mgr} {x : Nat × Nat × Mgr}
    (h : x ∈ mOfO rs e ms) : x.1 = e := by
  cases rs with
  | none => simp [mOfO] at h
  | some d => exact mOf_fst h

/-- What happens in the update of content is about its instances or new ones. -/
theorem upd_ev (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) (t : N) :
    ∀ ev ∈ (upd cx rs q n t).evs, ev.id ∈ ids t ∨ n ≤ ev.id := by
  induction t generalizing rs q n with
  | nil => simp [upd]
  | el e r i ms a b iha ihb =>
    intro ev h
    have hn := (from_upd cx rs q n a).1
    simp only [upd, List.mem_append, List.mem_map] at h
    simp only [ids, List.mem_cons, List.mem_append]
    rcases h with ⟨x, hx, rfl⟩ | h | h
    · rw [inEv_id, mOfO_fst hx]; simp
    · rcases iha _ _ _ _ h with h | h <;> simp [h]
    · rcases ihb _ _ _ _ h with h | h
      · simp [h]
      · exact .inr (by omega)
  | slot s us nx iha ihb =>
    intro ev h
    have hn := (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us).1
    have hn' := (from_fill cx s us (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)).1
    simp only [upd, List.mem_append] at h
    simp only [ids, List.mem_cons, List.mem_append]
    rcases h with h | h
    · rcases fill_ev h with h | ⟨h, _⟩ | ⟨h, _⟩
      · rcases iha _ _ _ _ h with h | h <;> simp [h]
      · rcases mem_ids_upd h with h | h <;> simp [h]
      · exact .inr (by omega)
    · rcases ihb _ _ _ _ h with h | h
      · simp [h]
      · exact .inr (by omega)
  | unit u key st a nx iha ihb =>
    intro ev h
    simp only [ids, List.mem_cons, List.mem_append]
    simp only [upd] at h
    split at h
    · have hn := (from_upd cx (modeOf rs st) q n a).1
      simp only [List.mem_append] at h
      rcases h with h | h
      · rcases iha _ _ _ _ h with h | h <;> simp [h]
      · rcases ihb _ _ _ _ h with h | h
        · simp [h]
        · exact .inr (by omega)
    · split at h
      · rcases ihb _ _ _ _ h with h | h <;> simp [h]
      · split at h <;> simp only [List.mem_append, List.mem_cons, List.mem_map] at h
        · rcases h with ⟨x, hx, rfl⟩ | rfl | h | h
          · rw [inEv_id]; simp [tOfO_ids hx]
          · simp [Ev.id]
          · simp [els_sub_ids (goneEvs_id h).1]
          · rcases ihb _ _ _ _ h with h | h <;> simp [h]
        · rcases h with ⟨x, hx, rfl⟩ | h | h
          · rw [inEv_id]; simp [tOfO_ids hx]
          · obtain ⟨x, hx, _, rfl⟩ := outEvs_id h
            have := tOf_els hx
            rw [els_resume] at this
            simp [Ev.id, els_sub_ids this]
          · rcases ihb _ _ _ _ h with h | h <;> simp [h]

/-- A construct around which the new values select every unit is updated, and every unit around it is
    shown afterwards. All that happens to its content happens in its update. -/
theorem flush_sel (cx : Cx) {q : Kind × Val} {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : SelS cx.env q t enc s us) (rs : Option Bool) (n : Nat) (hd : (ids t).Nodup)
    (hn : ∀ c ∈ ids t, c < n) :
    ∃ rs' n', n ≤ n' ∧ OnS (upd cx rs q n t).t enc s (updSlot cx rs' n' s us).t ∧
      (∀ ev ∈ (updSlot cx rs' n' s us).evs, ev ∈ (upd cx rs q n t).evs) ∧
      ∀ ev ∈ (upd cx rs q n t).evs, ev.id ∈ ids us → ev.play = true → ev ∈ (updSlot cx rs' n' s us).evs := by
  induction h generalizing rs n with
  | @here q s us nx =>
    refine ⟨inner s.k rs, n, Nat.le_refl _, .here,
      fun ev h => by simp only [upd]; exact List.mem_append_left _ h, fun ev h hi _ => ?_⟩
    simp only [upd, List.mem_append] at h
    refine h.resolve_right (fun h => ?_)
    have hn' := (from_fill cx s us (from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)).1
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    rcases upd_ev _ _ _ _ _ _ h with h | h
    · exact hd.2.2.2 _ hi _ h rfl
    · have := hn _ (.inr (.inl hi)); omega
  | @inside q s us nx enc s' us' h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih (inner s.k rs) n hd.2.1 (fun c hc => hn _ (.inr (.inl hc)))
    have hn' := from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us
    have hn'' := (from_fill cx s us hn').1
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids us := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    refine ⟨rs', n', h₀, .inside (onS_append (onS_sweep (fun _ => ready_on) h₁)), fun ev hev => ?_,
      fun ev hev hi hp => ?_⟩
    · simp only [upd, fill, List.mem_append]; exact .inl (.inl (h₂ ev hev))
    · simp only [upd, List.mem_append] at hev
      rcases hev with hev | hev
      · rcases fill_ev hev with hev | hev | hev
        · exact h₃ ev hev hi hp
        · simp [hev.2] at hp
        · have := hn _ (.inr (.inl (hs hi))); have := hn'.1; omega
      · exfalso
        rcases upd_ev _ _ _ _ _ _ hev with h | h
        · exact hd.2.2.2 _ (hs hi) _ h rfl
        · have := hn _ (.inr (.inl (hs hi))); omega
  | @slotNext q s us nx enc s' us' h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    have hn' := from_upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us
    have hn'' := (from_fill cx s us hn').1
    obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih rs (fill cx s us (upd cx (inner s.k rs) (s.k, valOf cx.env s.v) n us)).n
      hd.2.2.1 (fun c hc => Nat.lt_of_lt_of_le (hn _ (.inr (.inr hc))) hn'')
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids nx := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    refine ⟨rs', n', by omega, .slotNext h₁, fun ev hev => ?_, fun ev hev hi hp => ?_⟩
    · simp only [upd, List.mem_append]; exact .inr (h₂ ev hev)
    · simp only [upd, List.mem_append] at hev
      refine h₃ ev (hev.resolve_left (fun hev => ?_)) hi hp
      have hlt := hn _ (.inr (.inr (hs hi)))
      rcases fill_ev hev with hev | hev | hev
      · rcases upd_ev _ _ _ _ _ _ hev with h | h
        · exact hd.2.2.2 _ h _ (hs hi) rfl
        · omega
      · simp [hev.2] at hp
      · have := hn'.1; omega
  | @kids q e r i ms a b enc s' us' h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih rs n hd.2.1 (fun c hc => hn _ (.inr (.inl hc)))
    have hn' := (from_upd cx rs q n a).1
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids a := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    refine ⟨rs', n', h₀, .kids h₁, fun ev hev => ?_, fun ev hev hi hp => ?_⟩
    · simp only [upd, List.mem_append]; exact .inr (.inl (h₂ ev hev))
    · simp only [upd, List.mem_append, List.mem_map] at hev
      rcases hev with ⟨x, hx, rfl⟩ | hev | hev
      · rw [inEv_id, mOfO_fst hx] at hi; exact absurd (.inl (hs hi)) hd.1
      · exact h₃ ev hev hi hp
      · exfalso
        rcases upd_ev _ _ _ _ _ _ hev with h | h
        · exact hd.2.2.2 _ (hs hi) _ h rfl
        · have := hn _ (.inr (.inl (hs hi))); omega
  | @elNext q e r i ms a b enc s' us' h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    have hn' := (from_upd cx rs q n a).1
    obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih rs (upd cx rs q n a).n hd.2.2.1
      (fun c hc => Nat.lt_of_lt_of_le (hn _ (.inr (.inr hc))) hn')
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids b := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    refine ⟨rs', n', by omega, .elNext h₁, fun ev hev => ?_, fun ev hev hi hp => ?_⟩
    · simp only [upd, List.mem_append]; exact .inr (.inr (h₂ ev hev))
    · simp only [upd, List.mem_append, List.mem_map] at hev
      rcases hev with ⟨x, hx, rfl⟩ | hev | hev
      · rw [inEv_id, mOfO_fst hx] at hi; exact absurd (.inr (hs hi)) hd.1
      · exfalso
        rcases upd_ev _ _ _ _ _ _ hev with h | h
        · exact hd.2.2.2 _ h _ (hs hi) rfl
        · have := hn _ (.inr (.inr (hs hi))); omega
      · exact h₃ ev hev hi hp
  | @unit q u key st a nx enc s' us' hk h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih (modeOf rs st) n hd.2.1 (fun c hc => hn _ (.inr (.inl hc)))
    have hn' := (from_upd cx (modeOf rs st) q n a).1
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids a := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    simp only [upd, ite_eq_left hk]
    refine ⟨rs', n', h₀, .unit h₁, fun ev hev => List.mem_append_left _ (h₂ ev hev),
      fun ev hev hi hp => ?_⟩
    rcases List.mem_append.1 hev with hev | hev
    · exact h₃ ev hev hi hp
    · exfalso
      rcases upd_ev _ _ _ _ _ _ hev with h | h
      · exact hd.2.2.2 _ (hs hi) _ h rfl
      · have := hn _ (.inr (.inl (hs hi))); omega
  | @unitNext q u key st a nx enc s' us' h ih =>
    simp only [ids, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at hd hn
    have hs : ∀ {c}, c ∈ ids us' → c ∈ ids nx := fun hc =>
      List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids h.inS _))
    have hx : ∀ {c}, c ∈ ids us' → c ∈ ids a → False := fun h₁ h₂ => hd.2.2.2 _ h₂ _ (hs h₁) rfl
    simp only [upd]
    split
    · have hn' := (from_upd cx (modeOf rs st) q n a).1
      obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih rs (upd cx (modeOf rs st) q n a).n hd.2.2.1
        (fun c hc => Nat.lt_of_lt_of_le (hn _ (.inr (.inr hc))) hn')
      refine ⟨rs', n', by omega, .unitNext h₁, fun ev hev => List.mem_append_right _ (h₂ ev hev),
        fun ev hev hi hp => ?_⟩
      rcases List.mem_append.1 hev with hev | hev
      · exfalso
        rcases upd_ev _ _ _ _ _ _ hev with h | h
        · exact hx hi h
        · have := hn _ (.inr (.inr (hs hi))); omega
      · exact h₃ ev hev hi hp
    · obtain ⟨rs', n', h₀, h₁, h₂, h₃⟩ := ih rs n hd.2.2.1 (fun c hc => hn _ (.inr (.inr hc)))
      split
      · exact ⟨rs', n', h₀, .unitNext h₁, h₂, h₃⟩
      · split
        · refine ⟨rs', n', h₀, h₁, fun ev hev => by simp [h₂ ev hev], fun ev hev hi hp => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.mem_map] at hev
          rcases hev with ⟨x, hx', rfl⟩ | rfl | hev | hev
          · rw [inEv_id] at hi; exact (hx hi (tOfO_ids hx')).elim
          · simp [Ev.play] at hp
          · simp [(goneEvs_id hev).2] at hp
          · exact h₃ ev hev hi hp
        · refine ⟨rs', n', h₀, .unitNext h₁, fun ev hev => by simp [h₂ ev hev], fun ev hev hi hp => ?_⟩
          simp only [List.mem_append, List.mem_map] at hev
          rcases hev with ⟨x, hx', rfl⟩ | hev | hev
          · rw [inEv_id] at hi; exact (hx hi (tOfO_ids hx')).elim
          · obtain ⟨x, hx', _, rfl⟩ := outEvs_id hev
            have := tOf_els hx'
            rw [els_resume] at this
            exact (hx hi (els_sub_ids this)).elim
          · exact h₃ ev hev hi hp

/-! ## An animation frame -/

/-- The end of the outros of a construct. -/
def settleSlot (env : Env) (now : Nat) (us : N) : N × List Ev :=
  sweep (ready now (settle env now us).1) (fun vw => look env vw) (settle env now us).1

/-- What an animation frame does to a construct anywhere in the content: a unit around it is destroyed,
    or its own units whose outros have finished are. -/
theorem frame_slot (env : Env) (now : Nat) {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : InS t enc s us) :
    (∃ c ∈ enc, .drop c ∈ (settle env now t).2) ∨
    (InS (settle env now t).1 enc s (settleSlot env now us).1 ∧
      ∀ ev ∈ (settleSlot env now us).2, ev ∈ (settle env now t).2) := by
  induction h with
  | here => exact .inr ⟨.here, fun ev h => by simp only [settle, List.mem_append]; exact .inr (.inl h)⟩
  | @inside s us nx enc s' us' h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · rcases inS_sweep (p := ready now (settle env now us).1) (lk := fun vw => look env vw) h₁ with h | ⟨c, hc, h⟩
      · exact .inr ⟨.inside h, fun ev hev => by simp [h₂ ev hev]⟩
      · exact .inl ⟨c, hc, by simp [h]⟩
  | slotNext h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr ⟨.slotNext h₁, fun ev hev => by simp [h₂ ev hev]⟩
  | kids h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr ⟨.kids h₁, fun ev hev => by simp [h₂ ev hev]⟩
  | elNext h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr ⟨.elNext h₁, fun ev hev => by simp [h₂ ev hev]⟩
  | unit h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, by simp [hc], by simp [h]⟩
    · exact .inr ⟨.unit h₁, fun ev hev => by simp [h₂ ev hev]⟩
  | unitNext h ih =>
    simp only [settle]
    rcases ih with ⟨c, hc, h⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨c, hc, by simp [h]⟩
    · exact .inr ⟨.unitNext h₁, fun ev hev => by simp [h₂ ev hev]⟩

/-- The end of the outros inside a unit. -/
def U.settle (env : Env) (now : Nat) (x : U) : U := { x with kids := (Pkg13Transitions09.settle env now x.kids).1 }

theorem units_settle (env : Env) (now : Nat) (us : N) :
    units (settle env now us).1 = (units us).map (U.settle env now) := by
  induction us with
  | nil | el | slot => rfl
  | unit u key st a n _ ih => simp only [settle, units, List.map_cons, ih, U.settle]

end SvelteRender.Pkg13Transitions09
