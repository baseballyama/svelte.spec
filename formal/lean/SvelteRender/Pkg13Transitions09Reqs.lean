/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the requirements on outros, on content that is
  selected again and on `<svelte:element>` (sec-outros-requirements, sec-transition-svelte-element), as
  theorems about every reachable state of the machine that the subcommand `transition-outros` runs.
-/
import SvelteRender.Pkg13Transitions09Content

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val truthy)

/-! ## Vocabulary -/

/-- The flush of the writes `ws` updates the construct `s` with the units `us`: the new values select every
    unit around it, and `enc` are these units. -/
def Updates (W : World) (ws : Env) (enc : List Nat) (s : Sd) (us : N) : Prop :=
  SelS (ws ++ W.env) top W.tree enc s us

/-- The keys that the construct `s` selects in the flush of the writes `ws`. -/
def selected (W : World) (ws : Env) (s : Sd) : List Val := s.k.wants (valOf (ws ++ W.env) s.v)

/-- The flush of the writes `ws` removes the unit `x` of the construct `s`: it was shown, and the
    construct does not select it. A `<svelte:element>` that gets another tag name is left out: it replaces
    its element at once (transition.svelte-element.replace). -/
structure Removes (W : World) (ws : Env) (enc : List Nat) (s : Sd) (us : N) (x : U) : Prop where
  upd : Updates W ws enc s us
  mem : x ∈ units us
  on : x.st = .on
  key : x.key ∉ selected W ws s
  slow : atOnce s.k (valOf (ws ++ W.env) s.v) = false

/-- The flush of the writes `ws` selects the unit `x` of the construct `s` again while it is being
    removed. -/
structure Selects (W : World) (ws : Env) (enc : List Nat) (s : Sd) (us : N) (x : U) : Prop where
  upd : Updates W ws enc s us
  mem : x ∈ units us
  leaving : x.st ≠ .on
  key : x.key ∈ selected W ws s

/-- The operation `o` updates the construct so that it selects the key (it may still be that it does not
    get to it, because a unit around it is not selected). -/
def Wanted (W : World) (o : Op) (s : Sd) (key : Val) : Prop :=
  match o with
  | .flush ws => key ∈ selected W ws s
  | .frame _ => False

/-- The unit `y` is the unit `x` later in its removal: the same unit, still being removed in the same
    group, with the same elements outside the units in it that are being removed on their own, and with
    the same runs of the managers of TransitionsOf it, so that no outro is started again or aborted. -/
structure Stays (x y : U) : Prop where
  id : y.id = x.id
  key : y.key = x.key
  st : y.st = x.st
  own : own y.kids = own x.kids
  mgrs : tOf true y.kids = tOf true x.kids

/-- The unit `x` is destroyed: all its elements leave the document. -/
def Gone (evs : List Ev) (x : U) : Prop := .drop x.id ∈ evs ∧ ∀ e ∈ els x.kids, .gone e ∈ evs

theorem updates_step {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    (hs : Updates W ws enc s us) : ∃ rs n, (∀ c ∈ ids us, c < n) ∧ W.n ≤ n ∧
      OnS (flush W ws).tree enc s (updSlot (flushCx W ws) rs n s us).t ∧
      (∀ ev ∈ (updSlot (flushCx W ws) rs n s us).evs, ev ∈ (flush W ws).evs) ∧
      ∀ ev ∈ (flush W ws).evs, ev.id ∈ ids us → ev.play = true →
        ev ∈ (updSlot (flushCx W ws) rs n s us).evs := by
  obtain ⟨rs, n, h₀, h₁, h₂, h₃⟩ := flush_sel (flushCx W ws) hs none W.n h.ids.nodup (fun _ => h.ids.lt)
  refine ⟨rs, n, fun c hc => Nat.lt_of_lt_of_le (h.ids.lt ?_) h₀, h₀, h₁, h₂, h₃⟩
  exact List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hc) (inS_ids hs.inS _))

theorem slot_nodup {P : T} {W : World} (h : Reach P W) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) : (ids us).Nodup := by
  rw [List.nodup_iff_count]
  intro c
  have h₁ := inS_ids hs c
  have h₂ := (List.nodup_iff_count.1 h.ids.nodup) c
  omega

theorem kids_nodup {us : N} (h : (ids us).Nodup) {x : U} (hx : x ∈ units us) : (ids x.kids).Nodup := by
  rw [List.nodup_iff_count] at h ⊢
  intro c
  have h₁ := units_ids hx c
  have h₂ := h c
  omega

/-- After a flush that removes a unit: it is still there with all its elements, in its group and with the
    values from before the flush as its teardown view, and its outros have started; or all of them have
    finished, and it is destroyed. -/
theorem removed_fate {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N} :
    Updates W ws enc s us → ∃ us' X, OnS (flush W ws).tree enc s us' ∧ (∀ x, Removes W ws enc s us x → ∃ y ∈ units X,
      y.id = x.id ∧ y.key = x.key ∧ y.st = .leaving (grp W.f s.k x.key) (olds W.env ws) ∧
      own y.kids = own x.kids ∧ els y.kids = els x.kids ∧ tds y.kids = tds x.kids ∧
      dirsOf true y.kids = dirsOf true x.kids ∧
      (∀ z ∈ tOf true y.kids, z.2.2.d.isOut = true → ∃ p, z.2.2.run = some ⟨false, p, W.now⟩ ∧
        .outro z.1 z.2.1 p ∈ (flush W ws).evs) ∧
      (ready W.now X y = false → y ∈ units us') ∧
      (ready W.now X y = true → Gone (flush W ws).evs x ∧
        ∀ ev ∈ goneEvs (look (ws ++ W.env) (olds W.env ws)) y.kids, ev ∈ (flush W ws).evs)) ∧
      ∀ y ∈ units X, y.st.inGroup W.f = true → ∃ x, Removes W ws enc s us x ∧ y.id = x.id ∧
        dirsOf true y.kids = dirsOf true x.kids := by
  intro hs
  obtain ⟨rs, n, _, _, h₁, h₂, _⟩ := updates_step h hs
  refine ⟨_, (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t, h₁, fun x hx => ?_,
    fun y hy hf => ?_⟩
  · obtain ⟨_, _, _, h₃⟩ := upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx.mem
    obtain ⟨h₃, h₄⟩ := h₃ hx.key hx.on hx.slow
    obtain ⟨h₅, h₆⟩ := fill_unit (flushCx W ws) s us h₃
    have hels : els (pause W.now true (resume W.now rs x.kids)) = els x.kids := by
      have : ∀ t d, els (pause W.now d t) = els t := by
        intro t
        induction t with
        | nil => intro d; rfl
        | el _ _ _ _ _ _ iha ihb => intro d; simp only [pause, els, iha, ihb]
        | slot _ _ _ iha ihb => intro d; simp only [pause, els, iha, ihb]
        | unit u key st a n iha ihn => intro d; cases st <;> simp [pause, els, iha, ihn]
      rw [this, els_resume]
    have htds : tds (pause W.now true (resume W.now rs x.kids)) = tds x.kids := by
      have h₁ : ∀ t d, tds (pause W.now d t) = tds t := by
        intro t
        induction t with
        | nil => intro d; rfl
        | el _ _ _ _ _ _ iha ihb => intro d; simp only [pause, tds, iha, ihb]
        | slot _ _ _ iha ihb => intro d; simp only [pause, tds, iha, ihb]
        | unit u key st a n iha ihn => intro d; cases st <;> simp [pause, tds, iha, ihn]
      have h₂ : ∀ t rs, tds (resume W.now rs t) = tds t := by
        intro t
        induction t with
        | nil => intro d; rfl
        | el _ _ _ _ _ _ iha ihb => intro d; simp only [resume, tds, iha, ihb]
        | slot _ _ _ iha ihb => intro d; simp only [resume, tds, iha, ihb]
        | unit u key st a n iha ihn => intro d; cases st <;> simp [resume, tds, iha, ihn]
      rw [h₁, h₂]
    refine ⟨_, h₃, rfl, rfl, rfl, ?_, hels, htds, ?_, fun z hz ho => ?_, h₅, fun hr => ?_⟩
    · show own (pause W.now true (resume W.now rs x.kids)) = _
      rw [own_pause, own_resume]
    · show dirsOf true (pause W.now true (resume W.now rs x.kids)) = _
      rw [dirsOf_pause, dirsOf_resume]
    · rw [show (paused (flushCx W ws) rs s.k x).kids = pause W.now true (resume W.now rs x.kids) from rfl,
        tOf_pause] at hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      simp only [tout_d] at ho
      refine ⟨z'.2.2.outAt W.now, by simp [Mgr.tout, ho], h₂ _ ?_⟩
      simp only [updSlot, fill, List.mem_append]
      refine .inl (h₄ _ (List.mem_flatMap.2 ⟨z', hz', ?_⟩))
      simp [outEv, ho]; rfl
    · have := h₆ hr
      refine ⟨⟨h₂ _ (this _ (by simp [paused])), fun e he => ?_⟩, fun ev hev => ?_⟩
      · refine h₂ _ (this _ (List.mem_cons_of_mem _ (goneEvs_gone _ ?_)))
        show e ∈ els (pause W.now true (resume W.now rs x.kids))
        rw [hels]; exact he
      · exact h₂ _ (this _ (List.mem_cons_of_mem _ hev))
  · obtain ⟨x, hx, ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨hk, hon, ho, rfl⟩⟩ := upd_unit_inv _ _ _ _ hy
    · simp [shown, USt.inGroup] at hf
    · exact absurd (group_lt h hs.inS hx hf) (Nat.lt_irrefl _)
    · exact ⟨x, ⟨hs, hx, hon, hk, ho⟩, rfl, by simp only [paused, dirsOf_pause, dirsOf_resume]⟩

theorem mem_dirsOf {d : Bool} {t : N} {x : Nat × Nat × Dir} :
    x ∈ dirsOf d t ↔ ∃ m, (x.1, x.2.1, m) ∈ tOf d t ∧ m.d = x.2.2 := by
  unfold dirsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨e, i, m⟩, h, rfl⟩; exact ⟨m, h, rfl⟩
  · rintro ⟨m, h, he⟩; exact ⟨_, h, by simp [he]⟩

theorem done_no_out {now : Nat} {t : N} (h : ∀ x ∈ dirsOf true t, x.2.2.isOut = false) :
    done now t = true := by
  unfold done
  rw [List.all_eq_true]
  intro x hx
  have := h (x.1, x.2.1, x.2.2.d) (mem_dirsOf.2 ⟨x.2.2, hx, rfl⟩)
  simp only at this
  simp [this]

/-! ## Units without outros -/

/-- transition.outro.in-only: an `in:` directive does not delay the removal of its element. A flush that
    removes a unit in which TransitionsOf has only managers without [[Outro]] destroys it, and its elements
    are not in the document after the flush. For an item of an each block this holds if it holds for all
    items that the flush removes from the block: they leave together (transition.outro.each-group). -/
theorem outro_in_only {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Removes W ws enc s us x)
    (ho : ∀ e i m, (e, i, m) ∈ tOf true x.kids → m.d.isOut = false)
    (hg : ∀ els, s.k = .each els → ∀ y, Removes W ws enc s us y →
      ∀ e i m, (e, i, m) ∈ tOf true y.kids → m.d.isOut = false) :
    Gone (flush W ws).evs x ∧ x.id ∉ ids (flush W ws).tree ∧ ∀ e ∈ els x.kids, e ∉ els (flush W ws).tree := by
  obtain ⟨us', X, h₁, h₂, h₃⟩ := removed_fate h hx.upd
  obtain ⟨y, hy, _, _, hst, _, _, _, hd, _, _, hr⟩ := h₂ x hx
  have hr := (hr ?_).1
  · have hw : ∀ c ∈ gones (flush W ws).evs, c ∉ ids (flush W ws).tree := fun c hc =>
      step_gone h.ids (.flush ws) hc
    refine ⟨hr, hw _ (List.mem_filterMap.2 ⟨_, hr.1, rfl⟩), fun e he h => ?_⟩
    exact hw _ (List.mem_filterMap.2 ⟨_, hr.2 e he, rfl⟩) (els_sub_ids h)
  · have key : ∀ (y z : U), dirsOf true y.kids = dirsOf true z.kids →
        (∀ e i m, (e, i, m) ∈ tOf true z.kids → m.d.isOut = false) → done W.now y.kids = true := by
      intro y z hd hz
      refine done_no_out (fun w hw => ?_)
      rw [hd] at hw
      obtain ⟨m, hm, he⟩ := mem_dirsOf.1 hw
      rw [← he]; exact hz _ _ _ hm
    unfold ready
    rw [hst]
    unfold grp
    split
    · rename_i hs
      split at hs
      · split at hs <;> simp at hs
      · simp at hs
    · exact key y x hd ho
    · rename_i f vw hs
      split at hs
      · rename_i b hk
        split at hs
        · simp at hs
        · simp only [USt.leaving.injEq, Grp.items.injEq] at hs
          rw [List.all_eq_true]
          intro z hz
          cases hf : z.st.inGroup f with
          | false => simp
          | true =>
            rw [← hs.1] at hf
            obtain ⟨w, hw, _, hd⟩ := h₃ z hz hf
            simp [key z w hd (hg b hk w hw)]
      · simp at hs

/-- transition.outro.immediate: a flush that removes a unit whose TransitionsOf is empty destroys it, and
    its elements are not in the document after the flush. -/
theorem outro_immediate {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Removes W ws enc s us x) (ho : tOf true x.kids = [])
    (hg : ∀ els, s.k = .each els → ∀ y, Removes W ws enc s us y → tOf true y.kids = []) :
    Gone (flush W ws).evs x ∧ x.id ∉ ids (flush W ws).tree ∧ ∀ e ∈ els x.kids, e ∉ els (flush W ws).tree :=
  outro_in_only h hx (fun e i m hm => by rw [ho] at hm; simp at hm)
    (fun els hk y hy e i m hm => by rw [hg els hk y hy] at hm; simp at hm)

/-! ## Which outros play -/

/-- The outros that a flush starts in a unit that it removes. The element `e` is in the unit, in content
    that is not already being removed; `d` says that it is directly in the unit. The outro of a directive
    of it plays if and only if the directive has one and is global or the element is directly in the unit. -/
theorem outro_plays {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Removes W ws enc s us x) {d : Bool} {e i : Nat} {m : Mgr} (hm : InOn x.kids d e i m) :
    (∃ p, .outro e i p ∈ (flush W ws).evs) ↔
      m.d.isOut = true ∧ (m.d.global = true ∨ d = true) := by
  have hn := slot_nodup h hx.upd.inS
  have hk := kids_nodup hn hx.mem
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨rs, n, hlt, _, _, _, h₃⟩ := updates_step h hx.upd
    have hid : e ∈ ids us := by
      have := units_ids hx.mem e
      have := List.count_pos_iff.2 hm.mem_ids
      exact List.count_pos_iff.1 (by omega)
    have hp := h₃ _ hp hid rfl
    rcases fill_ev hp with hp | ⟨_, hp⟩ | ⟨_, hp⟩
    · obtain ⟨m', hm', ho⟩ := outro_unit (flushCx W ws) rs
        (s.k, valOf (ws ++ W.env) s.v) n hx.mem hx.key hx.on hn hlt hm.mem_ids hp
      have := (mem_dirsOf (x := (e, i, m'.d))).2 ⟨m', hm', rfl⟩
      rw [dirsOf_resume] at this
      obtain ⟨m₂, hm₂, he⟩ := mem_dirsOf.1 this
      obtain ⟨d', h₁, h₂⟩ := mem_tOf_true.1 hm₂
      obtain ⟨rfl, rfl⟩ := hm.unique hk h₁
      simp only at he
      exact ⟨by rw [he]; exact ho, h₂⟩
    · simp [Ev.play] at hp
    · simp [Ev.isOutro] at hp
  · rintro ⟨ho, hg⟩
    obtain ⟨us', X, _, h₂, _⟩ := removed_fate h hx.upd
    obtain ⟨y, _, _, _, _, _, _, _, hd, hout, _⟩ := h₂ x hx
    have := (mem_dirsOf (x := (e, i, m.d))).2 ⟨m, mem_tOf_true.2 ⟨d, hm, hg⟩, rfl⟩
    rw [← hd] at this
    obtain ⟨m', hm', he⟩ := mem_dirsOf.1 this
    obtain ⟨p, _, h⟩ := hout _ hm' (by simp only at he ⊢; rw [he]; exact ho)
    exact ⟨p, h⟩

/-- transition.outro.local: when a unit is removed, a local outro of an element in it plays if the element
    is directly in it, and does not play if a scoping block in the unit encloses the element. -/
theorem outro_local {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Removes W ws enc s us x) {d : Bool} {e i : Nat} {m : Mgr} (hm : InOn x.kids d e i m)
    (ho : m.d.isOut = true) (hl : m.d.global = false) :
    (∃ p, .outro e i p ∈ (flush W ws).evs) ↔ d = true := by
  rw [outro_plays h hx hm]; simp [ho, hl]

/-- transition.outro.global: when a unit is removed, the global outros of all elements in it play, whatever
    encloses them in the unit. -/
theorem outro_global {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Removes W ws enc s us x) {d : Bool} {e i : Nat} {m : Mgr} (hm : InOn x.kids d e i m)
    (ho : m.d.isOut = true) (hg : m.d.global = true) : ∃ p, .outro e i p ∈ (flush W ws).evs :=
  (outro_plays h hx hm).2 ⟨ho, .inl hg⟩

/-! ## Content that waits for its outros -/

theorem inGroup_leaving {f : Nat} {st : USt} (h : st.inGroup f = true) : ∃ g vw, st = .leaving g vw := by
  cases st with
  | on => simp [USt.inGroup] at h
  | leaving g vw => exact ⟨g, vw, rfl⟩

theorem frame_gone {W : World} {dt : Nat} {enc : List Nat} {s : Sd} {us : N} (hs : InS W.tree enc s us)
    {x : U} (hx : x ∈ units us)
    (hr : ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) = true) :
    Gone (frame W dt).evs x := by
  have hX : x.settle W.env (W.now + dt) ∈ units (settle W.env (W.now + dt) us).1 := by
    rw [units_settle]; exact List.mem_map_of_mem hx
  have h := sweep_evs (lk := fun vw => look W.env vw) hX hr
  refine ⟨settle_slot_evs hs _ (List.mem_append_right _ h.1), fun e he => ?_⟩
  rcases els_settle W.env (W.now + dt) he with he | he
  · exact settle_slot_evs hs _ (List.mem_append_right _ (h.2 _ (goneEvs_gone _ he)))
  · exact settle_slot_evs hs _ (List.mem_append_left _ (settle_unit_evs hx _ he))

/-- transition.outro.wait: the elements of a unit that stays are in the document. -/
theorem stays_doc {t : N} {enc : List Nat} {s : Sd} {us : N} (hs : InS t enc s us) {x y : U}
    (hy : y ∈ units us) (h : Stays x y) : ∀ e ∈ own x.kids, e ∈ els t := fun e he =>
  hs.els (mem_units_els hy (own_sub_els (by rw [h.own]; exact he)))

/-- transition.outro.wait: the elements of a unit that an operation destroys are not in the document after
    the operation. -/
theorem gone_doc {P : T} {W : World} (h : Reach P W) {o : Op} {x : U} (hx : Gone (step W o).evs x) :
    ∀ e ∈ els x.kids, e ∉ els (step W o).tree := fun e he hc =>
  step_gone h.ids o (List.mem_filterMap.2 ⟨_, hx.2 e he, rfl⟩) (els_sub_ids hc)

/-- transition.outro.wait, the start: when a flush removes a unit, each outro of TransitionsOf the unit
    starts, and the unit stays with all its elements, those without transitions too, except when all outros
    that it or its group waits for have finished at once. -/
theorem outro_wait_start {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd}
    {us : N} {x : U} (hx : Removes W ws enc s us x) :
    ∃ us', OnS (flush W ws).tree enc s us' ∧ ∃ y, y.id = x.id ∧
      y.st = .leaving (grp W.f s.k x.key) (olds W.env ws) ∧ own y.kids = own x.kids ∧
      dirsOf true y.kids = dirsOf true x.kids ∧
      (∀ e i m, (e, i, m) ∈ tOf true y.kids → m.d.isOut = true →
        ∃ p, m.run = some ⟨false, p, W.now⟩ ∧ .outro e i p ∈ (flush W ws).evs) ∧
      (y ∈ units us' ∨ (Gone (flush W ws).evs x ∧ done W.now y.kids = true)) := by
  obtain ⟨us', X, h₁, h₂, _⟩ := removed_fate h hx.upd
  obtain ⟨y, hy, hid, _, hst, hown, _, _, hd, hout, hf, ht⟩ := h₂ x hx
  refine ⟨us', h₁, y, hid, hst, hown, hd, fun e i m hm => hout _ hm, ?_⟩
  cases hr : ready W.now X y with
  | false => exact .inl (hf hr)
  | true => exact .inr ⟨(ht hr).1, (ready_done hy hr).1⟩

/-- transition.outro.wait: a unit that is being removed, anywhere in the content of a reachable state, and
    any operation. The unit stays with the same elements; or its construct selects it again; or a unit
    around it is destroyed; or all outros that it waits for have finished, and it is destroyed with all its
    elements. In the last case the outros of its whole outro group have finished, without the items that the
    operation selects again. -/
theorem outro_wait {W : World} (o : Op) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) (hl : x.st ≠ .on) :
    (∃ c ∈ enc, .drop c ∈ (step W o).evs) ∨ ∃ us', InS (step W o).tree enc s us' ∧
      ((∃ y ∈ units us', Stays x y) ∨
       (Wanted W o s x.key ∧ ∃ y ∈ units us', y.id = x.id ∧ y.key = x.key ∧ y.st = .on) ∨
       (¬ Wanted W o s x.key ∧ Gone (step W o).evs x ∧ done (step W o).now x.kids = true ∧
        ∀ f, x.st.inGroup f = true → ∀ z ∈ units us, z.st.inGroup f = true → ¬ Wanted W o s z.key →
          done (step W o).now z.kids = true)) := by
  cases o with
  | flush ws =>
    rcases flush_slot (flushCx W ws) hs none top W.n with h₁ | ⟨us', h₁, h₂⟩ | ⟨rs, n, h₁, h₂⟩
    · exact .inl h₁
    · refine .inr ⟨us', h₁, .inl ⟨x, ?_, rfl, rfl, rfl, rfl, rfl⟩⟩
      cases h₂ with
      | same => exact hx
      | paused d rs =>
        rw [units_pause, units_resume, List.map_map]
        exact List.mem_map.2 ⟨x, hx, by simp [hl]⟩
    · refine .inr ⟨_, h₁, ?_⟩
      obtain ⟨u₁, u₂, _, _⟩ := upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx
      by_cases hk : x.key ∈ selected W ws s
      · obtain ⟨n', hu, _⟩ := u₁ hk
        exact .inr (.inl ⟨hk, _, (fill_unit (flushCx W ws) s us hu).1 (ready_on rfl), rfl, rfl, rfl⟩)
      · obtain ⟨g, vw, hst⟩ : ∃ g vw, x.st = .leaving g vw := by
          cases hst : x.st with
          | on => exact absurd hst hl
          | leaving g vw => exact ⟨g, vw, rfl⟩
        have hX := u₂ hk g vw hst
        obtain ⟨f₁, f₂⟩ := fill_unit (flushCx W ws) s us hX
        cases hr : ready W.now (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t x with
        | false => exact .inl ⟨x, f₁ hr, rfl, rfl, rfl, rfl, rfl⟩
        | true =>
          have hd := ready_done hX hr
          refine .inr (.inr ⟨hk, ⟨h₂ _ (f₂ hr _ (by simp)), fun e he =>
            h₂ _ (f₂ hr _ (List.mem_cons_of_mem _ (goneEvs_gone _ he)))⟩, hd.1, fun f hf z hz hzf hzk => ?_⟩)
          obtain ⟨g, vw, hst⟩ := inGroup_leaving hzf
          exact hd.2 f hf z ((upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hz).2.1 hzk g vw hst) hzf
  | frame dt =>
    rcases frame_slot W.env (W.now + dt) hs with h₁ | ⟨h₁, _⟩
    · exact .inl h₁
    · refine .inr ⟨_, h₁, ?_⟩
      have hX : x.settle W.env (W.now + dt) ∈ units (settle W.env (W.now + dt) us).1 := by
        rw [units_settle]; exact List.mem_map_of_mem hx
      cases hr : ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) with
      | false => exact .inl ⟨_, mem_settleSlot.2 ⟨x, hx, rfl, hr⟩, rfl, rfl, rfl, own_settle _ _ _, tOf_settle _ _ _ _⟩
      | true =>
        have hd := ready_done hX hr
        refine .inr (.inr ⟨id, frame_gone hs hx hr, ?_, fun f hf z hz hzf _ => ?_⟩)
        · have := hd.1
          simp only [U.settle, done_settle] at this
          exact this
        · have := hd.2 f hf (z.settle W.env (W.now + dt))
            (by rw [units_settle]; exact List.mem_map_of_mem hz) hzf
          simp only [U.settle, done_settle] at this
          exact this

/-- transition.outro.wait, the end: no unit waits without a reason. In every reachable state, and so after
    each operation, a unit that is being removed waits for an outro in TransitionsOf the unit, or of
    another item of its outro group, that has started and has not finished. -/
theorem outro_wait_end {P : T} {W : World} (h : Reach P W) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) (hl : x.st ≠ .on) :
    ∃ z ∈ units us, (z = x ∨ ∃ f, x.st.inGroup f = true ∧ z.st.inGroup f = true) ∧
      ∃ e i m, (e, i, m) ∈ tOf true z.kids ∧ m.d.isOut = true ∧ m.outing = true ∧ m.over W.now = false := by
  have key : ∀ z ∈ units us, z.st ≠ .on → done W.now z.kids = false →
      ∃ e i m, (e, i, m) ∈ tOf true z.kids ∧ m.d.isOut = true ∧ m.outing = true ∧ m.over W.now = false := by
    intro z hz hzl hd
    unfold done at hd
    rw [List.all_eq_false] at hd
    obtain ⟨⟨e, i, m⟩, hm, hd⟩ := hd
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hd
    obtain ⟨_, c, hc⟩ := h.ok.slot hs
    have hok := hc.unit hz
    rw [show modeOf c z.st = some true by cases hst : z.st <;> simp_all [modeOf]] at hok
    exact ⟨e, i, m, hm, hd.1, ok_outing hok hm hd.1, hd.2⟩
  have hr := (h.stl.slot hs x hx).1
  unfold ready at hr
  split at hr
  · rename_i hst; exact absurd hst hl
  · exact ⟨x, hx, .inl rfl, key x hx hl hr⟩
  · rename_i f vw hst
    rw [List.all_eq_false] at hr
    obtain ⟨z, hz, hd⟩ := hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hd
    obtain ⟨g, vw', hzl⟩ := inGroup_leaving hd.1
    exact ⟨z, hz, .inr ⟨f, by simp [hst, USt.inGroup], hd.1⟩, key z hz (by simp [hzl]) hd.2⟩

/-- An outro has finished when it has played for as long as its position needs to get to 0, which is its
    duration for an outro that starts from the end of an intro (sec-transition-run). -/
theorem over_iff (now : Nat) (m : Mgr) : m.over now = true ↔
    ∃ x t, m.run = some ⟨false, x, t⟩ ∧ x ≤ now - t ∧ m.pos now = 0 := by
  unfold Mgr.over Mgr.pos
  cases h : m.run with
  | none => simp
  | some r =>
    obtain ⟨up, x, t⟩ := r
    cases up with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true, ite_false]
      constructor
      · intro h; exact ⟨x, t, rfl, h, by omega⟩
      · rintro ⟨x', t', h, h', _⟩
        simp only [Option.some.injEq, Run.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h; exact h'

/-! ## Outro groups -/

/-- transition.outro.each-group, the start: the items that one update removes from an each block are an
    outro group, and they stay or leave together. They leave during the flush only if the outros of all of
    them have finished, and with all of them. -/
theorem outro_group_start {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd}
    {us : N} {b : Bool} (hk : s.k = .each b) (hu : Updates W ws enc s us) :
    ∃ us', OnS (flush W ws).tree enc s us' ∧
      ((∀ x, Removes W ws enc s us x → x.key ≠ [] → ∃ y ∈ units us', y.id = x.id ∧
          y.st = .leaving (.items W.f) (olds W.env ws) ∧ own y.kids = own x.kids ∧
          dirsOf true y.kids = dirsOf true x.kids) ∨
        (∀ x, Removes W ws enc s us x → x.key ≠ [] → Gone (flush W ws).evs x ∧
          ∀ e i m, (e, i, m) ∈ tOf true x.kids → m.d.isOut = true → .outro e i 0 ∈ (flush W ws).evs)) := by
  obtain ⟨us', X, h₁, h₂, _⟩ := removed_fate h hu
  refine ⟨us', h₁, ?_⟩
  have hg : ∀ key, key ≠ [] → grp W.f s.k key = .items W.f := by
    intro key hn; simp [grp, hk, hn]
  by_cases hall : ∃ x, Removes W ws enc s us x ∧ x.key ≠ [] ∧ ∃ y ∈ units X, y.id = x.id ∧
      y.st = .leaving (.items W.f) (olds W.env ws) ∧ ready W.now X y = true
  · right
    obtain ⟨x₀, _, _, y₀, hy₀, _, hst₀, hr₀⟩ := hall
    intro x hx hn
    obtain ⟨y, hy, hid, _, hst, _, _, _, hd, hout, _, ht⟩ := h₂ x hx
    rw [hg _ hn] at hst
    have hr : ready W.now X y = true := by
      rw [ready_group (x := y) (y := y₀) (f := W.f) (by simp [hst, USt.inGroup])
        (by simp [hst₀, USt.inGroup])]
      exact hr₀
    refine ⟨(ht hr).1, fun e i m hm ho => ?_⟩
    have := (mem_dirsOf (x := (e, i, m.d))).2 ⟨m, hm, rfl⟩
    rw [← hd] at this
    obtain ⟨m', hm', he⟩ := mem_dirsOf.1 this
    simp only at he hm'
    have ho' : m'.d.isOut = true := by rw [he]; exact ho
    obtain ⟨p, hp, hev⟩ := hout _ hm' ho'
    have hdone := (List.all_eq_true.1 (ready_done hy hr).1) _ hm'
    simp only [ho', Bool.not_true, Bool.false_or, Mgr.over] at hdone
    simp only at hp
    rw [hp] at hdone
    have : p = 0 := by simpa using hdone
    subst this; exact hev
  · left
    intro x hx hn
    obtain ⟨y, hy, hid, _, hst, hown, _, _, hd, _, hf, _⟩ := h₂ x hx
    rw [hg _ hn] at hst
    refine ⟨y, hf ?_, hid, hst, hown, hd⟩
    cases hr : ready W.now X y with
    | false => rfl
    | true => exact absurd ⟨x, hx, hn, y, hy, hid, hst, hr⟩ hall

/-- transition.outro.each-group: the items of an outro group, anywhere in the content of a reachable state,
    and any operation. The items that the operation does not select again all stay in the document with
    their elements, or they all leave it together; they leave only when the outros of all of them have
    finished. The other case is that a unit around the block is destroyed. -/
theorem outro_group {W : World} (o : Op) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) (f : Nat) :
    (∃ c ∈ enc, .drop c ∈ (step W o).evs) ∨ ∃ us', InS (step W o).tree enc s us' ∧
      ((∀ x ∈ units us, x.st.inGroup f = true → ¬ Wanted W o s x.key → ∃ y ∈ units us', Stays x y) ∨
       (∀ x ∈ units us, x.st.inGroup f = true → ¬ Wanted W o s x.key →
         Gone (step W o).evs x ∧ done (step W o).now x.kids = true)) := by
  cases o with
  | flush ws =>
    rcases flush_slot (flushCx W ws) hs none top W.n with h₁ | ⟨us', h₁, h₂⟩ | ⟨rs, n, h₁, h₂⟩
    · exact .inl h₁
    · refine .inr ⟨us', h₁, .inl (fun x hx hf _ => ⟨x, ?_, rfl, rfl, rfl, rfl, rfl⟩)⟩
      obtain ⟨g, vw, hst⟩ := inGroup_leaving hf
      cases h₂ with
      | same => exact hx
      | paused d rs =>
        rw [units_pause, units_resume, List.map_map]
        exact List.mem_map.2 ⟨x, hx, by simp [show x.st ≠ .on by simp [hst]]⟩
    · refine .inr ⟨_, h₁, ?_⟩
      have hX : ∀ x ∈ units us, x.st.inGroup f = true → x.key ∉ selected W ws s →
          x ∈ units (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t := by
        intro x hx hf hk
        obtain ⟨g, vw, hst⟩ := inGroup_leaving hf
        exact (upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx).2.1 hk g vw hst
      by_cases hr : ∃ x ∈ units us, x.st.inGroup f = true ∧ x.key ∉ selected W ws s ∧
          ready W.now (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t x = true
      · obtain ⟨x₀, _, hf₀, _, hr₀⟩ := hr
        refine .inr (fun x hx hf hk => ?_)
        have hr := (ready_group hf hf₀).trans hr₀
        obtain ⟨_, f₂⟩ := fill_unit (flushCx W ws) s us (hX x hx hf hk)
        exact ⟨⟨h₂ _ (f₂ hr _ (by simp)), fun e he =>
          h₂ _ (f₂ hr _ (List.mem_cons_of_mem _ (goneEvs_gone _ he)))⟩, (ready_done (hX x hx hf hk) hr).1⟩
      · refine .inl (fun x hx hf hk => ⟨x, ?_, rfl, rfl, rfl, rfl, rfl⟩)
        refine (fill_unit (flushCx W ws) s us (hX x hx hf hk)).1 ?_
        cases hr' : ready W.now (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).t x with
        | false => exact hr'
        | true => exact absurd ⟨x, hx, hf, hk, hr'⟩ hr
  | frame dt =>
    rcases frame_slot W.env (W.now + dt) hs with h₁ | ⟨h₁, _⟩
    · exact .inl h₁
    · refine .inr ⟨_, h₁, ?_⟩
      have hX : ∀ x ∈ units us, x.settle W.env (W.now + dt) ∈ units (settle W.env (W.now + dt) us).1 := by
        intro x hx; rw [units_settle]; exact List.mem_map_of_mem hx
      by_cases hr : ∃ x ∈ units us, x.st.inGroup f = true ∧
          ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) = true
      · obtain ⟨x₀, _, hf₀, hr₀⟩ := hr
        refine .inr (fun x hx hf _ => ?_)
        have hr := (ready_group (x := x.settle W.env (W.now + dt)) (y := x₀.settle W.env (W.now + dt))
          (now := W.now + dt) (us := (settle W.env (W.now + dt) us).1) hf hf₀).trans hr₀
        refine ⟨frame_gone hs hx hr, ?_⟩
        have := (ready_done (hX x hx) hr).1
        simp only [U.settle, done_settle] at this
        exact this
      · refine .inl (fun x hx hf _ => ?_)
        cases hr' : ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) with
        | false => exact ⟨_, mem_settleSlot.2 ⟨x, hx, rfl, hr'⟩, rfl, rfl, rfl, own_settle _ _ _, tOf_settle _ _ _ _⟩
        | true => exact absurd ⟨x, hx, hf, hr'⟩ hr

/-! ## Content that is selected again -/

/-- transition.outro.resume: when a flush selects a unit again that is being removed, the unit is shown
    again and not destroyed. Its elements are kept, except those of units nested in it that their own
    construct does not select. TransitionIn is performed for each manager of TransitionsOf the unit
    (`inEv` gives what it does, see `resume_both`, `resume_out` and `resume_in`), and the managers of the
    kept elements have the run that TransitionIn gives them. -/
theorem outro_resume {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Selects W ws enc s us x) :
    ∃ us', OnS (flush W ws).tree enc s us' ∧ ∃ y ∈ units us', y.id = x.id ∧ y.key = x.key ∧ y.st = .on ∧
      .drop x.id ∉ (flush W ws).evs ∧
      (∀ e ∈ kept (ws ++ W.env) (s.k, valOf (ws ++ W.env) s.v) x.kids,
        e ∈ els y.kids ∧ e ∈ els (flush W ws).tree ∧ .gone e ∉ (flush W ws).evs) ∧
      (∀ z ∈ tOf true x.kids, inEv W.now z ∈ (flush W ws).evs) ∧
      (∀ z ∈ tOfK (ws ++ W.env) (s.k, valOf (ws ++ W.env) s.v) true x.kids,
        (z.1, z.2.1, z.2.2.tin W.now) ∈ tOf true y.kids) := by
  obtain ⟨rs, n, _, _, h₁, h₂, _⟩ := updates_step h hx.upd
  obtain ⟨n', hu, hev⟩ := (upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx.mem).1 hx.key
  have hy := (fill_unit (flushCx W ws) s us hu).1 (ready_on rfl)
  have hm : modeOf rs x.st = some true := by
    cases hst : x.st with
    | on => exact absurd hst hx.leaving
    | leaving => rfl
  have ngone : ∀ {ev c}, goneOf ev = some c → c ∈ ids (flush W ws).tree → ev ∉ (flush W ws).evs :=
    fun hg hc hev => step_gone h.ids (.flush ws) (List.mem_filterMap.2 ⟨_, hev, hg⟩) hc
  refine ⟨_, h₁, _, hy, rfl, rfl, rfl, ngone rfl ?_, fun e he => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have a₁ := units_ids (us := (updSlot (flushCx W ws) rs n s us).t) hy x.id
    have a₂ := inS_ids h₁.inS x.id
    simp only [shown, ite_true] at a₁
    have : 0 < (ids (flush W ws).tree).count x.id := by omega
    exact List.count_pos_iff.1 this
  · have h₃ := kept_sub_els (kept_upd (flushCx W ws) (modeOf rs x.st) (s.k, valOf (ws ++ W.env) s.v) n' he)
    have h₄ := h₁.inS.els (mem_units_els hy h₃)
    exact ⟨h₃, h₄, ngone rfl (els_sub_ids h₄)⟩
  · refine h₂ _ ?_
    simp only [updSlot, fill, List.mem_append]
    refine .inl (hev _ ?_)
    rw [hm]; exact resume_evs (flushCx W ws) true _ _ hz
  · simp only [shown, hm]
    exact resume_mgrs (flushCx W ws) true _ _ hz

/-- transition.outro.resume for a bidirectional transition: it turns back at the position of its outro, and
    grows from there. -/
theorem resume_both (now : Nat) {z : Nat × Nat × Mgr} (hi : z.2.2.d.isIn = true)
    (ho : z.2.2.d.isOut = true) :
    inEv now z = .intro z.1 z.2.1 (z.2.2.pos now) ∧ (z.2.2.tin now).outing = false ∧
      ∀ dt, (z.2.2.tin now).pos (now + dt) = min z.2.2.d.dur (z.2.2.pos now + dt) := by
  refine ⟨by simp [inEv, hi, Mgr.inAt, ho], tin_outing _ _, fun dt => ?_⟩
  simp [Mgr.tin, hi, Mgr.pos, Mgr.inAt, ho]

/-- transition.outro.resume for an `out:` directive: its outro is aborted, so that the element is at the end
    of an intro. -/
theorem resume_out (now : Nat) {z : Nat × Nat × Mgr} (hi : z.2.2.d.isIn = false) :
    inEv now z = .abort z.1 z.2.1 ∧ (z.2.2.tin now).run = none ∧
      ∀ t, (z.2.2.tin now).pos t = z.2.2.d.dur := by
  refine ⟨by simp [inEv, hi], by simp [Mgr.tin, hi], fun t => by simp [Mgr.tin, hi, Mgr.pos]⟩

/-- transition.outro.resume for an `in:` directive: its intro plays from the start. -/
theorem resume_in (now : Nat) {z : Nat × Nat × Mgr} (hi : z.2.2.d.isIn = true)
    (ho : z.2.2.d.isOut = false) :
    inEv now z = .intro z.1 z.2.1 0 ∧ ∀ dt, (z.2.2.tin now).pos (now + dt) = min z.2.2.d.dur dt := by
  refine ⟨by simp [inEv, hi, Mgr.inAt, ho], fun dt => by simp [Mgr.tin, hi, Mgr.pos, Mgr.inAt, ho]⟩

/-- transition.outro.nested-global-resume: when a unit is selected again, the intro of every global
    directive of an element in it plays, whatever scoping blocks in the unit enclose the element (`d`), if
    the element is not in content that was being removed on its own. -/
theorem nested_global_resume {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd}
    {us : N} {x : U} (hx : Selects W ws enc s us x) {d : Bool} {e i : Nat} {m : Mgr}
    (hm : InOn x.kids d e i m) (hi : m.d.isIn = true) (hg : m.d.global = true) :
    .intro e i (m.inAt W.now) ∈ (flush W ws).evs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hev, _⟩ := outro_resume h hx
  have := hev (e, i, m) (mem_tOf_true.2 ⟨d, hm, .inl hg⟩)
  simpa [inEv, hi] using this

theorem inS_trans {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us) {x : U}
    (hx : x ∈ units us) {enc' : List Nat} {s' : Sd} {us' : N} (h' : InS x.kids enc' s' us') :
    InS t (enc ++ x.id :: enc') s' us' := by
  have key : InS us (x.id :: enc') s' us' := by
    clear h
    induction us with
    | nil | el | slot => simp [units] at hx
    | unit u key st a n _ ih =>
      simp only [units, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .unit h'
      · exact .unitNext (ih hx)
  induction h with
  | here => exact .inside key
  | inside _ ih => exact .inside (ih hx key)
  | slotNext _ ih => exact .slotNext (ih hx key)
  | kids _ ih => exact .kids (ih hx key)
  | elNext _ ih => exact .elNext (ih hx key)
  | unit _ ih => exact .unit (ih hx key)
  | unitNext _ ih => exact .unitNext (ih hx key)

theorem onS_enc {t : N} {enc : List Nat} {s : Sd} {us : N} (h : OnS t enc s us) {c : Nat} (hc : c ∈ enc) :
    c ∈ ids t := by
  induction h with
  | here => simp at hc
  | unit _ ih =>
    simp only [List.mem_cons] at hc
    simp only [ids, List.mem_cons, List.mem_append]
    exact hc.imp id (fun hc => .inl (ih hc))
  | inside _ ih | slotNext _ ih | kids _ ih | elNext _ ih | unitNext _ ih =>
    simp [ids, ih hc]

/-- transition.outro.resume-removed: the unit `x` is selected again, and the unit `y`, nested in it, was
    being removed on its own. If the construct of `y` does not select it, `y` is not selected again: it is
    unchanged, with its outros where they are, no transition of an element in it starts or is aborted, and
    it is not destroyed by the flush, except with a unit in `x` around it that leaves, or with the items of
    its outro group when none of them has an outro that has not finished. Afterwards `outro_wait` and
    `outro_wait_end` apply to it: it leaves when its outros have finished. -/
theorem resume_removed {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Selects W ws enc s us x) {enc' : List Nat} {s' : Sd} {us' : N}
    (hs : InS x.kids enc' s' us') {y : U} (hy : y ∈ units us') (hl : y.st ≠ .on)
    (hk : y.key ∉ selected W ws s') :
    ((∃ c ∈ enc', .drop c ∈ (flush W ws).evs) ∨ ∃ us'', InS (flush W ws).tree (enc ++ x.id :: enc') s' us'' ∧
      (y ∈ units us'' ∨ (Gone (flush W ws).evs y ∧ done W.now y.kids = true))) ∧
    ∀ ev ∈ (flush W ws).evs, ev.id ∈ els y.kids → ev.play = false := by
  have ht := inS_trans hx.upd.inS hx.mem hs
  obtain ⟨g, vw, hst⟩ : ∃ g vw, y.st = .leaving g vw := by
    cases hst : y.st with
    | on => exact absurd hst hl
    | leaving g vw => exact ⟨g, vw, rfl⟩
  constructor
  · rcases flush_slot (flushCx W ws) ht none top W.n with ⟨c, hc, hd⟩ | ⟨us'', h₁, h₂⟩ | ⟨rs, n, h₁, h₂⟩
    · obtain ⟨_, ho, _, hy', hid, _, _, _, _⟩ := outro_resume h hx
      have hn : ∀ c, .drop c ∈ (flush W ws).evs → c ∉ ids (flush W ws).tree := fun c hd =>
        step_gone h.ids (.flush ws) (List.mem_filterMap.2 ⟨_, hd, rfl⟩)
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact absurd (onS_enc ho hc) (hn _ hd)
      · refine absurd ?_ (hn _ hd)
        have a₁ := units_ids hy' x.id
        have a₂ := inS_ids ho.inS x.id
        rw [ite_eq_left hid] at a₁
        exact List.count_pos_iff.1 (by omega)
      · exact .inl ⟨c, hc, hd⟩
    · refine .inr ⟨us'', h₁, .inl ?_⟩
      cases h₂ with
      | same => exact hy
      | paused d rs =>
        rw [units_pause, units_resume, List.map_map]
        exact List.mem_map.2 ⟨y, hy, by simp [hl]⟩
    · refine .inr ⟨_, h₁, ?_⟩
      have hX := (upd_unit (flushCx W ws) rs (s'.k, valOf (ws ++ W.env) s'.v) n hy).2.1 hk g vw hst
      obtain ⟨f₁, f₂⟩ := fill_unit (flushCx W ws) s' us' hX
      cases hr : ready W.now (upd (flushCx W ws) rs (s'.k, valOf (ws ++ W.env) s'.v) n us').t y with
      | false => exact .inl (f₁ hr)
      | true => exact .inr ⟨⟨h₂ _ (f₂ hr _ (by simp)), fun e he =>
          h₂ _ (f₂ hr _ (List.mem_cons_of_mem _ (goneEvs_gone _ he)))⟩, (ready_done hX hr).1⟩
  · intro ev hev he
    cases hp : ev.play with
    | false => rfl
    | true =>
      exfalso
      have a₁ := act_slot (env := ws ++ W.env) (q := top) ht hy hl hk ev.id
      have a₂ := (List.nodup_iff_count.1 h.ids.nodup) ev.id
      have a₃ := List.count_pos_iff.2 (els_sub_ids he)
      rcases play_act (flushCx W ws) none top W.n W.tree ev hev hp with h₁ | h₁
      · have : 0 < (act (ws ++ W.env) top W.tree).count ev.id := List.count_pos_iff.2 h₁
        omega
      · have := h.ids.lt (List.count_pos_iff.1 (show 0 < (ids W.tree).count ev.id by omega))
        omega

/-! ## `inert` -/

/-- transition.outro.inert: in every reachable state, the `inert` property of an element in the document is
    true while one of its outros runs or has finished, and has its value from the creation of the element
    otherwise; an element that is not in content that is being removed has no such outro. -/
theorem outro_inert {P : T} {W : World} (h : Reach P W) : ∀ x ∈ elems false W.tree,
    ((∃ m ∈ x.ms, m.outing = true) → x.inert = true) ∧
    ((∀ m ∈ x.ms, m.outing = false) → x.inert = x.r.inert0) ∧
    (x.leaving = false → x.inert = x.r.inert0) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := ok_elems h.ok (fun _ => rfl) x hx
  have hn : (∀ m ∈ x.ms, m.outing = false) → x.inert = x.r.inert0 := fun hm => by
    rw [h₁, any_outing_none hm, Bool.or_false]
  refine ⟨fun ⟨m, hm, ho⟩ => ?_, hn, fun hl => hn (h₂ hl)⟩
  rw [h₁, List.any_eq_true.2 ⟨m, hm, ho⟩, Bool.or_true]

/-- transition.outro.inert: from the flush that removes a unit until it is destroyed or selected again, the
    outros of TransitionsOf the unit are not aborted, and their elements are inert. -/
theorem leaving_inert {P : T} {W : World} (h : Reach P W) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) (hl : x.st ≠ .on) {e i : Nat} {m : Mgr}
    (hm : (e, i, m) ∈ tOf true x.kids) (ho : m.d.isOut = true) :
    m.outing = true ∧ ∃ y ∈ elems true x.kids, y.e = e ∧ m ∈ y.ms ∧ y.inert = true := by
  obtain ⟨_, c, hc⟩ := h.ok.slot hs
  have hok := hc.unit hx
  rw [show modeOf c x.st = some true by cases hst : x.st <;> simp_all [modeOf]] at hok
  have h₁ := ok_outing hok hm ho
  obtain ⟨y, hy, he, hm'⟩ := tOf_elems (lv := true) hm
  refine ⟨h₁, y, hy, he, hm', ?_⟩
  rw [(ok_elems hok (by simp) y hy).1, List.any_eq_true.2 ⟨m, hm', h₁⟩, Bool.or_true]

/-- transition.outro.inert: after a flush that selects a unit again, the `inert` property of each element in
    it that is not in content being removed on its own has the value from the creation of the element. -/
theorem resume_inert {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd} {us : N}
    {x : U} (hx : Selects W ws enc s us x) :
    ∃ us', OnS (flush W ws).tree enc s us' ∧ ∃ y ∈ units us', y.id = x.id ∧
      ∀ z ∈ elems false y.kids, z ∈ elems false (flush W ws).tree ∧
        (z.leaving = false → z.inert = z.r.inert0) := by
  obtain ⟨us', ho, y, hy, hid, _, hon, _⟩ := outro_resume h hx
  refine ⟨us', ho, y, hy, hid, fun z hz => ?_⟩
  have := ho.elems (unit_elems hy hon hz)
  exact ⟨this, (outro_inert (h.step (.flush ws)) z this).2.2⟩

/-! ## The teardown view -/

/-- transition.outro.teardown-view: the unit `x`, anywhere in the content, is being removed, and an
    animation frame destroys it because its outros have finished. It was a flush of some writes `ws` in an
    earlier state `W₀` that removed it, and it has been leaving with the view of this flush in every state
    since then (this is the last flush that removed it). The teardown function of each element that it still has reads
    each source written by `ws` with its value in `W₀`, from before this flush, and every other source with
    its current value; a derived is computed from these values. -/
theorem teardown_view {P : T} {W : World} (h : Reach P W) (dt : Nat) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us)
    (hr : ready (W.now + dt) (settle W.env (W.now + dt) us).1 (x.settle W.env (W.now + dt)) = true) :
    ∃ W₀ ws ops, Reach P W₀ ∧ W = run (flush W₀ ws) ops ∧ x.id ∈ ons W₀.tree ∧
      (∀ ops₁ ops₂, ops = ops₁ ++ ops₂ →
        (x.id, x.st.view) ∈ (leavs (run (flush W₀ ws) ops₁).tree).map (fun l => (l.1, l.2.2))) ∧
      ∀ e rd, (e, rd) ∈ tds (settle W.env (W.now + dt) x.kids).1 →
        .teardown e (rd.eval (fun v => if v ∈ ws.map (·.1) then valOf W₀.env v else valOf W.env v)) ∈
          (frame W dt).evs := by
  obtain ⟨g, vw, hst⟩ : ∃ g vw, x.st = .leaving g vw := by
    cases hst : x.st with
    | on => rw [ready_on (show (x.settle _ _).st = .on from hst)] at hr; cases hr
    | leaving g vw => exact ⟨g, vw, rfl⟩
  obtain ⟨W₀, ws, ops, h₁, h₂, h₃, _, _, h₅, h₄⟩ := origin h _ (hs.leavs (mem_leavs hx hst))
  simp only at h₅
  refine ⟨W₀, ws, ops, h₁, h₂, h₃, fun ops₁ ops₂ he =>
    List.mem_map.2 ⟨_, h₄ ops₁ ops₂ he, by simp [hst, USt.view]⟩, fun e rd he => ?_⟩
  have hX : x.settle W.env (W.now + dt) ∈ units (settle W.env (W.now + dt) us).1 := by
    rw [units_settle]; exact List.mem_map_of_mem hx
  have := (sweep_evs (lk := fun vw => look W.env vw) hX hr).2 _ (goneEvs_td _ (x := (e, rd)) he)
  rw [show (x.settle W.env (W.now + dt)).st = x.st from rfl, hst] at this
  simp only [USt.view, h₅] at this
  rw [Rd.eval_congr (look_olds W.env W₀.env ws)] at this
  exact settle_slot_evs hs _ (List.mem_append_right _ this)

/-- transition.outro.teardown-view for content whose outros finish during the flush that removes it: the
    sources that the flush writes have the values from before it. -/
theorem teardown_view_flush {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd}
    {us : N} {x : U} (hx : Removes W ws enc s us x) (hg : .drop x.id ∈ (flush W ws).evs) :
    ∀ e rd, (e, rd) ∈ tds x.kids →
      .teardown e (rd.eval (fun v => if v ∈ ws.map (·.1) then valOf W.env v else valOf (ws ++ W.env) v)) ∈
        (flush W ws).evs := by
  obtain ⟨us', X, h₁, h₂, _⟩ := removed_fate h hx.upd
  obtain ⟨y, hy, hid, _, _, _, _, ht, _, _, hf, hd⟩ := h₂ x hx
  intro e rd he
  cases hr : ready W.now X y with
  | true =>
    have := (hd hr).2 _ (goneEvs_td _ (x := (e, rd)) (by rw [ht]; exact he))
    rwa [Rd.eval_congr (look_olds (ws ++ W.env) W.env ws)] at this
  | false =>
    refine absurd ?_ (step_gone h.ids (.flush ws) (List.mem_filterMap.2 ⟨_, hg, rfl⟩))
    have a₁ := units_ids (hf hr) x.id
    have a₂ := inS_ids h₁.inS x.id
    rw [ite_eq_left hid] at a₁
    exact List.count_pos_iff.1 (by simp only [step]; omega)

/-! ## Elements of `<svelte:element>` -/

/-- transition.svelte-element.reselect: a flush gives a `<svelte:element>` the tag name `t`. An element with
    the tag name `t` that is being removed is selected again (`outro_resume` says what this does to it) and
    no other element is created for `t`; an element with another tag name that is being removed is
    unchanged, so that its outros go on; if there is no element with the tag name `t`, a new one is
    created. -/
theorem svelte_element_reselect {P : T} {W : World} (h : Reach P W) {ws : Env} {enc : List Nat} {s : Sd}
    {us : N} (hu : Updates W ws enc s us) (hd : s.k = .dyn) {t : Val}
    (ht : valOf (ws ++ W.env) s.v = t) (hn : truthy t = true) :
    ∃ us', OnS (flush W ws).tree enc s us' ∧
      (∀ x ∈ units us, x.key = t → x.st ≠ .on → Selects W ws enc s us x ∧
        (∃ y ∈ units us', y.id = x.id ∧ y.key = t ∧ y.st = .on) ∧
        ∀ y ∈ units us', y.key = t → ∃ z ∈ units us, z.id = y.id) ∧
      (∀ x ∈ units us, x.key ≠ t → x.st ≠ .on → x ∈ units us') ∧
      ((∀ x ∈ units us, x.key ≠ t) → ∃ y ∈ units us', y.key = t ∧ y.st = .on ∧ W.n ≤ y.id) := by
  obtain ⟨rs, n, _, hle, h₁, h₂, _⟩ := updates_step h hu
  have hw : ∀ key, key ∈ s.k.wants (valOf (ws ++ W.env) s.v) ↔ key = t := by
    intro key; rw [hd, ht]; simp [Kind.wants, hn]
  have hle' := (from_upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).1
  refine ⟨_, h₁, fun x hx hk hl => ⟨⟨hu, hx, hl, (hw _).2 hk⟩, ?_, fun y hy hyk => ?_⟩, fun x hx hk hl => ?_,
    fun hno => ?_⟩
  · obtain ⟨n', hm, _⟩ := (upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx).1 ((hw _).2 hk)
    exact ⟨_, (fill_unit (flushCx W ws) s us hm).1 (ready_on rfl), rfl, hk, rfl⟩
  · rcases fill_unit_inv hy with ⟨hy, _⟩ | ⟨_, hm, _⟩
    · obtain ⟨z, hz, ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩⟩ := upd_unit_inv _ _ _ _ hy <;>
        exact ⟨_, hz, rfl⟩
    · exfalso
      have := (List.mem_filter.1 hm).2
      simp at this
      exact this x hx (hk.trans hyk.symm)
  · obtain ⟨g, vw, hst⟩ : ∃ g vw, x.st = .leaving g vw := by
      cases hst : x.st with
      | on => exact absurd hst hl
      | leaving g vw => exact ⟨g, vw, rfl⟩
    have hm := (upd_unit (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n hx).2.1
      (fun hk' => hk ((hw _).1 hk')) g vw hst
    refine (fill_unit (flushCx W ws) s us hm).1 ?_
    obtain ⟨hr, ho⟩ := h.stl.slot hu.inS x hx
    have := ho (by simp [hd]) g vw hst
    subst this
    simp only [ready, hst] at hr ⊢
    exact hr
  · have hm : t ∈ missing s.k (valOf (ws ++ W.env) s.v) us := by
      refine List.mem_filter.2 ⟨(hw _).2 rfl, ?_⟩
      simpa using hno
    obtain ⟨y, hy, hk⟩ := keys_units_mem (g := fun key => inst (flushCx W ws)
      (!replaces s.k (valOf (ws ++ W.env) s.v) us) (s.body key) true (ext s.k s.path key))
      (upd (flushCx W ws) rs (s.k, valOf (ws ++ W.env) s.v) n us).n hm
    have hy' := keys_units hy (fun key n => (fresh_inst _ _ _ _ _ n).1)
    refine ⟨y, ?_, hk, hy'.1, by omega⟩
    simp only [updSlot, fill]
    rw [units_append_chain (chain_sweep (chain_upd (h.ok.slot hu.inS).1))]
    exact List.mem_append_right _ hy

end SvelteRender.Pkg13Transitions09
