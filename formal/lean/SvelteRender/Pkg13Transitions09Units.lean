/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the units of a construct after its update, the
  invariants of the units that are being removed, and the elements that they keep.
-/
import SvelteRender.Pkg13Transitions09Place

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val)

/-! ## The units of a construct after its update -/

/-- The unit that a flush removes, while its outros play: PauseTransitions has been performed for it. -/
def paused (cx : Cx) (rs : Option Bool) (k : Kind) (x : U) : U :=
  ⟨x.id, x.key, .leaving (grp cx.f k x.key) cx.view, pause cx.now true (resume cx.now rs x.kids)⟩

/-- The unit that a flush selects: its content is updated, and TransitionIn is performed for it if it was
    being removed. -/
def shown (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) (x : U) : U :=
  ⟨x.id, x.key, .on, (upd cx (modeOf rs x.st) q n x.kids).t⟩

theorem upd_unit (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) {us : N} {x : U}
    (hx : x ∈ units us) :
    (x.key ∈ q.1.wants q.2 → ∃ n', shown cx rs q n' x ∈ units (upd cx rs q n us).t ∧
      ∀ ev ∈ (upd cx (modeOf rs x.st) q n' x.kids).evs, ev ∈ (upd cx rs q n us).evs) ∧
    (x.key ∉ q.1.wants q.2 → ∀ g vw, x.st = .leaving g vw → x ∈ units (upd cx rs q n us).t) ∧
    (x.key ∉ q.1.wants q.2 → x.st = .on → atOnce q.1 q.2 = true →
      ∀ ev ∈ Ev.drop x.id :: goneEvs (look cx.env cx.view) x.kids, ev ∈ (upd cx rs q n us).evs) ∧
    (x.key ∉ q.1.wants q.2 → x.st = .on → atOnce q.1 q.2 = false →
      paused cx rs q.1 x ∈ units (upd cx rs q n us).t ∧
      ∀ ev ∈ (tOf true (resume cx.now rs x.kids)).flatMap (outEv cx.now), ev ∈ (upd cx rs q n us).evs) := by
  induction us generalizing n with
  | nil | el | slot => simp [units] at hx
  | unit u key st a nx _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [upd]
    rcases hx with rfl | hx
    · refine ⟨fun hk => ?_, fun hk g vw hs => ?_, fun hk hs ho ev hev => ?_, fun hk hs ho => ?_⟩
      · rw [ite_eq_left hk]
        exact ⟨n, by simp [units, shown], fun ev hev => List.mem_append_left _ hev⟩
      · simp only at hs; subst hs
        rw [ite_eq_right hk]; simp [units]
      · simp only at hs; subst hs
        simp only at hev
        rw [ite_eq_right hk]; simp only [ho, ite_true]
        simp only [List.mem_cons] at hev
        rcases hev with rfl | hev <;> simp_all
      · simp only at hs; subst hs
        rw [ite_eq_right hk]
        simp only [ho, Bool.false_eq_true, ite_false]
        exact ⟨by simp [units, paused], fun ev hev => by simp only [List.mem_append]; exact .inr (.inl hev)⟩
    · split
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (upd cx (modeOf rs st) q n a).n hx
        refine ⟨fun hk => ?_, fun hk g vw hs => ?_, fun hk hs ho ev hev => ?_, fun hk hs ho => ?_⟩
        · obtain ⟨n', a₁, a₂⟩ := h₁ hk
          exact ⟨n', by simp [units, a₁], fun ev hev => List.mem_append_right _ (a₂ ev hev)⟩
        · simp [units, h₂ hk g vw hs]
        · exact List.mem_append_right _ (h₃ hk hs ho ev hev)
        · obtain ⟨a₁, a₂⟩ := h₄ hk hs ho
          exact ⟨by simp [units, a₁], fun ev hev => List.mem_append_right _ (a₂ ev hev)⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih n hx
        split
        · refine ⟨fun hk => ?_, fun hk g vw hs => ?_, h₃, fun hk hs ho => ?_⟩
          · obtain ⟨n', a₁, a₂⟩ := h₁ hk; exact ⟨n', by simp [units, a₁], a₂⟩
          · simp [units, h₂ hk g vw hs]
          · obtain ⟨a₁, a₂⟩ := h₄ hk hs ho; exact ⟨by simp [units, a₁], a₂⟩
        · split
          · refine ⟨fun hk => ?_, h₂, fun hk hs ho ev hev => ?_, fun hk hs ho => ?_⟩
            · obtain ⟨n', a₁, a₂⟩ := h₁ hk
              exact ⟨n', a₁, fun ev hev => by simp [a₂ ev hev]⟩
            · simp [h₃ hk hs ho ev hev]
            · simp_all
          · refine ⟨fun hk => ?_, fun hk g vw hs => ?_, fun hk hs ho ev hev => ?_, fun hk hs ho => ?_⟩
            · obtain ⟨n', a₁, a₂⟩ := h₁ hk
              exact ⟨n', by simp [units, a₁], fun ev hev => by simp [a₂ ev hev]⟩
            · simp [units, h₂ hk g vw hs]
            · simp [h₃ hk hs ho ev hev]
            · obtain ⟨a₁, a₂⟩ := h₄ hk hs ho
              exact ⟨by simp [units, a₁], fun ev hev => by
                simp only [List.mem_append]; exact .inr (.inr (a₂ ev hev))⟩

/-- Every unit after the update, before the finished ones are destroyed, is one of the units from before. -/
theorem upd_unit_inv (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) {us : N} {y : U}
    (hy : y ∈ units (upd cx rs q n us).t) :
    ∃ x ∈ units us, (x.key ∈ q.1.wants q.2 ∧ ∃ n', y = shown cx rs q n' x) ∨
      (x.key ∉ q.1.wants q.2 ∧ y = x ∧ ∃ g vw, x.st = .leaving g vw) ∨
      (x.key ∉ q.1.wants q.2 ∧ x.st = .on ∧ atOnce q.1 q.2 = false ∧ y = paused cx rs q.1 x) := by
  induction us generalizing n with
  | nil | el | slot => simp [upd, units] at hy
  | unit u key st a nx _ ih =>
    simp only [upd] at hy
    split at hy
    · rename_i hk
      simp only [units, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨⟨u, key, st, a⟩, by simp [units], .inl ⟨hk, n, rfl⟩⟩
      · obtain ⟨x, hx, h⟩ := ih _ hy
        exact ⟨x, by simp [units, hx], h⟩
    · rename_i hk
      split at hy
      · simp only [units, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨⟨u, key, .leaving _ _, a⟩, by simp [units], .inr (.inl ⟨hk, rfl, _, _, rfl⟩)⟩
        · obtain ⟨x, hx, h⟩ := ih _ hy
          exact ⟨x, by simp [units, hx], h⟩
      · split at hy
        · obtain ⟨x, hx, h⟩ := ih _ hy
          exact ⟨x, by simp [units, hx], h⟩
        · rename_i ho
          simp only [units, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨⟨u, key, .on, a⟩, by simp [units], .inr (.inr ⟨hk, rfl, by simpa using ho, rfl⟩)⟩
          · obtain ⟨x, hx, h⟩ := ih _ hy
            exact ⟨x, by simp [units, hx], h⟩

/-- A unit after the update stays unless its outros, and those of its group, have finished. -/
theorem fill_unit (cx : Cx) (s : Sd) (us : N) {X : Out} {y : U} (hy : y ∈ units X.t) :
    (ready cx.now X.t y = false → y ∈ units (fill cx s us X).t) ∧
    (ready cx.now X.t y = true →
      ∀ ev ∈ Ev.drop y.id :: goneEvs (look cx.env cx.view) y.kids, ev ∈ (fill cx s us X).evs) := by
  refine ⟨fun h => units_append ?_, fun h ev hev => ?_⟩
  · rw [units_sweep]; exact List.mem_filter.2 ⟨hy, by simp [h]⟩
  · have := sweep_evs (lk := fun _ => look cx.env cx.view) hy h
    simp only [fill, List.mem_append]
    refine .inr (.inl ?_)
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · exact this.1
    · exact this.2 _ hev

theorem keys_units {g : Val → Nat → Out} {ks : List Val} {n : Nat} {y : U}
    (hy : y ∈ units (instKeys g ks n).t) (hf : ∀ key n, n ≤ (g key n).n) :
    y.st = .on ∧ y.key ∈ ks ∧ n ≤ y.id ∧ ∃ n', y.kids = (g y.key n').t := by
  induction ks generalizing n with
  | nil => simp [instKeys, units] at hy
  | cons key ks ih =>
    simp only [instKeys, units, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨rfl, by simp, Nat.le_refl _, _, rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hy
      have := hf key (n + 1)
      exact ⟨h₁, by simp [h₂], by omega, h₄⟩

theorem keys_units_mem {g : Val → Nat → Out} {ks : List Val} (n : Nat) {key : Val} (h : key ∈ ks) :
    ∃ y ∈ units (instKeys g ks n).t, y.key = key := by
  induction ks generalizing n with
  | nil => simp at h
  | cons k ks ih =>
    simp only [instKeys, units, List.mem_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .inl rfl, rfl⟩
    · obtain ⟨y, hy, h⟩ := ih (g k (n + 1)).n h
      exact ⟨y, .inr hy, h⟩

theorem mem_units_append {a b : N} {y : U} (h : y ∈ units (append a b)) : y ∈ units a ∨ y ∈ units b := by
  induction a with
  | nil => exact .inr h
  | el | slot => simp [append, units] at h
  | unit u key st a n _ ih =>
    simp only [units, append, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · rcases ih h with h | h
      · exact .inl (.inr h)
      · exact .inr h

/-- Every unit after the update is one from before, or a new one for a selected key without a unit. -/
theorem fill_unit_inv {cx : Cx} {s : Sd} {us : N} {X : Out} {y : U} (hy : y ∈ units (fill cx s us X).t) :
    (y ∈ units X.t ∧ ready cx.now X.t y = false) ∨
    (y.st = .on ∧ y.key ∈ missing s.k (valOf cx.env s.v) us ∧ X.n ≤ y.id) := by
  rcases mem_units_append hy with h | h
  · rw [units_sweep] at h
    have := List.mem_filter.1 h
    exact .inl ⟨this.1, by simpa using this.2⟩
  · have := keys_units h (fun key n => (fresh_inst cx _ _ _ _ n).1)
    exact .inr ⟨this.1, this.2.1, this.2.2.1⟩

/-! ## What is ready -/

/-- The unit is in no outro group, or its outros and those of its group have finished. -/
theorem ready_done {now : Nat} {us : N} {x : U} (hx : x ∈ units us) (h : ready now us x = true) :
    done now x.kids = true ∧ ∀ f, x.st.inGroup f = true →
      ∀ y ∈ units us, y.st.inGroup f = true → done now y.kids = true := by
  unfold ready at h
  split at h
  · simp at h
  · rename_i hs
    exact ⟨h, fun f hf => by simp [hs, USt.inGroup] at hf⟩
  · rename_i f vw hs
    have key : ∀ y ∈ units us, y.st.inGroup f = true → done now y.kids = true := fun y hy hf => by
      have := (List.all_eq_true.1 h) y hy
      simpa [hf] using this
    refine ⟨key x hx (by simp [hs, USt.inGroup]), fun f' hf => ?_⟩
    have : f = f' := by simpa [hs, USt.inGroup] using hf
    subst this; exact key

/-- The items of an outro group are ready together. -/
theorem ready_group {now : Nat} {us : N} {x y : U} {f : Nat} (hx : x.st.inGroup f = true)
    (hy : y.st.inGroup f = true) : ready now us x = ready now us y := by
  have : ∀ {z : U}, z.st.inGroup f = true →
      ready now us z = (units us).all (fun y => !y.st.inGroup f || done now y.kids) := by
    intro z hz
    unfold USt.inGroup at hz
    split at hz
    · rename_i f' vw hs
      have : f' = f := by simpa using hz
      subst this
      simp [ready, hs]
    · simp at hz
  rw [this hx, this hy]

theorem ready_filter {now : Nat} {us us' : N} {x : U}
    (h : ∀ y ∈ units us, ready now us y = false → y ∈ units us') (hr : ready now us x = false) :
    ready now us' x = false := by
  unfold ready at hr ⊢
  split at hr
  · rfl
  · exact hr
  · rename_i f vw hs
    rw [List.all_eq_false] at hr ⊢
    obtain ⟨y, hy, hd⟩ := hr
    have hf : y.st.inGroup f = true := by
      cases h : y.st.inGroup f <;> simp_all
    refine ⟨y, h y hy ?_, hd⟩
    cases hr : ready now us y with
    | false => rfl
    | true =>
      have := (ready_done hy hr).1
      simp_all

/-! ## The invariant of the units that are being removed -/

/-- No unit in the content is ready to be destroyed, and only the items of each blocks are in outro
    groups. -/
def Stl (now : Nat) : N → Prop
  | .nil => True
  | .el _ _ _ _ a b => Stl now a ∧ Stl now b
  | .slot s us n => (∀ x ∈ units us, ready now us x = false ∧
      ((∀ els, s.k ≠ .each els) → ∀ g vw, x.st = .leaving g vw → g = .own)) ∧ Stl now us ∧ Stl now n
  | .unit _ _ _ a n => Stl now a ∧ Stl now n

theorem stl_append {now : Nat} {a b : N} (ha : Stl now a) (hb : Stl now b) : Stl now (append a b) := by
  induction a with
  | nil => exact hb
  | el e r i ms x y _ ih => exact ⟨ha.1, ih ha.2⟩
  | slot s us nx _ ih => exact ⟨ha.1, ha.2.1, ih ha.2.2⟩
  | unit u key st x nx _ ih => exact ⟨ha.1, ih ha.2⟩

theorem stl_sweep {now : Nat} {p : U → Bool} {lk : Env → Nat → Val} {t : N} (h : Stl now t) :
    Stl now (sweep p lk t).1 := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a nx _ ih =>
    simp only [sweep]
    split
    · exact ih h.2
    · exact ⟨h.1, ih h.2⟩

theorem stl_keys {now : Nat} {g : Val → Nat → Out} (h : ∀ key n, Stl now (g key n).t) (ks : List Val)
    (n : Nat) : Stl now (instKeys g ks n).t := by
  induction ks generalizing n with
  | nil => trivial
  | cons key ks ih => exact ⟨h _ _, ih _⟩

theorem stl_inst (cx : Cx) (ie : Bool) (now : Nat) (P : T) (d : Bool) (path : List Nat) (n : Nat) :
    Stl now (inst cx ie P d path n).t := by
  induction P generalizing d path n with
  | nil => trivial
  | el id dirs i0 td kids next iha ihb => exact ⟨iha _ _ _, ihb _ _ _⟩
  | slot k v body next iha ihb =>
    refine ⟨fun x hx => ?_, stl_keys (fun key n => iha key _ _ n) _ _, ihb _ _ _⟩
    have := keys_units hx (fun key n => (fresh_inst cx ie (body key) _ _ n).1)
    exact ⟨ready_on this.1, fun _ g vw h => by simp [this.1] at h⟩

theorem units_resume (now : Nat) (rs : Option Bool) (us : N) :
    units (resume now rs us) =
      (units us).map (fun x => { x with kids := if x.st = .on then resume now rs x.kids else x.kids }) := by
  induction us with
  | nil | el | slot => rfl
  | unit u key st a n _ ih => simp only [resume, units, List.map_cons, ih]

theorem units_pause (now : Nat) (d : Bool) (us : N) :
    units (pause now d us) =
      (units us).map (fun x => { x with kids := if x.st = .on then pause now d x.kids else x.kids }) := by
  induction us with
  | nil | el | slot => rfl
  | unit u key st a n _ ih => simp only [pause, units, List.map_cons, ih]

theorem ready_map {now : Nat} {us us' : N} {g : U → U} (hg : ∀ x, (g x).st = x.st)
    (hk : ∀ x, x.st ≠ .on → (g x).kids = x.kids) (hu : units us' = (units us).map g) (x : U) :
    ready now us' (g x) = ready now us x := by
  have h₁ : ∀ f, (units us').all (fun y => !y.st.inGroup f || done now y.kids) =
      (units us).all (fun y => !y.st.inGroup f || done now y.kids) := by
    intro f
    rw [hu, List.all_map]
    congr 1
    funext y
    simp only [Function.comp, hg]
    cases hf : y.st.inGroup f with
    | false => simp
    | true => rw [hk y (by intro h; simp [h, USt.inGroup] at hf)]
  unfold ready
  rw [hg]
  split
  · rfl
  · rename_i hs; rw [hk x (by simp [hs])]
  · exact h₁ _

theorem stl_map {now : Nat} {us us' : N} {g : U → U} (hg : ∀ x, (g x).st = x.st)
    (hk : ∀ x, x.st ≠ .on → (g x).kids = x.kids) (hu : units us' = (units us).map g) {s : Sd}
    (h : ∀ x ∈ units us, ready now us x = false ∧
      ((∀ els, s.k ≠ .each els) → ∀ g vw, x.st = .leaving g vw → g = .own)) :
    ∀ x ∈ units us', ready now us' x = false ∧
      ((∀ els, s.k ≠ .each els) → ∀ g vw, x.st = .leaving g vw → g = .own) := by
  intro x hx
  rw [hu] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [ready_map hg hk hu, hg]
  exact h y hy

theorem stl_resume {now : Nat} (rs : Option Bool) {t : N} (h : Stl now t) :
    Stl now (resume now rs t) := by
  induction t generalizing rs with
  | nil => trivial
  | el e r i ms a b iha ihb => exact ⟨iha _ h.1, ihb _ h.2⟩
  | slot s us nx iha ihb =>
    refine ⟨stl_map ?_ ?_ (units_resume now (inner s.k rs) us) h.1, iha _ h.2.1, ihb _ h.2.2⟩
    · intro x; rfl
    · intro x hx; simp [hx]
  | unit u key st a nx iha ihb =>
    refine ⟨?_, ihb _ h.2⟩
    split
    · exact iha _ h.1
    · exact h.1

theorem stl_pause {now : Nat} (d : Bool) {t : N} (h : Stl now t) : Stl now (pause now d t) := by
  induction t generalizing d with
  | nil => trivial
  | el e r i ms a b iha ihb => exact ⟨iha _ h.1, ihb _ h.2⟩
  | slot s us nx iha ihb =>
    refine ⟨stl_map ?_ ?_ (units_pause now (d && !s.k.scoping) us) h.1, iha _ h.2.1, ihb _ h.2.2⟩
    · intro x; rfl
    · intro x hx; simp [hx]
  | unit u key st a nx iha ihb =>
    refine ⟨?_, ihb _ h.2⟩
    split
    · exact iha _ h.1
    · exact h.1

theorem grp_own {f : Nat} {k : Kind} (h : ∀ els, k ≠ .each els) (key : Val) : grp f k key = .own := by
  unfold grp
  split
  · exact absurd rfl (h _)
  · rfl

theorem stl_upd (cx : Cx) (rs : Option Bool) (q : Kind × Val) (n : Nat) {t : N} (h : Stl cx.now t) :
    Stl cx.now (upd cx rs q n t).t := by
  induction t generalizing rs q n with
  | nil => trivial
  | el e r i ms a b iha ihb => exact ⟨iha _ _ _ h.1, ihb _ _ _ h.2⟩
  | slot s us nx iha ihb =>
    have hX := iha (inner s.k rs) (s.k, valOf cx.env s.v) n h.2.1
    refine ⟨fun x hx => ?_, stl_append (stl_sweep hX) (stl_keys (fun key n => stl_inst _ _ _ _ _ _ n) _ _),
      ihb _ _ _ h.2.2⟩
    rcases fill_unit_inv hx with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · refine ⟨ready_filter (fun y hy hr => (fill_unit cx s us hy).1 hr) h₂, fun hk g vw hg => ?_⟩
      obtain ⟨z, hz, ⟨_, n', rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩⟩ := upd_unit_inv _ _ _ _ h₁
      · simp [shown] at hg
      · exact (h.1 _ hz).2 hk g vw hg
      · simp only [paused, USt.leaving.injEq] at hg
        rw [← hg.1]; exact grp_own hk _
    · exact ⟨ready_on h₁, fun _ g vw hg => by simp [h₁] at hg⟩
  | unit u key st a nx iha ihb =>
    simp only [upd]
    split
    · exact ⟨iha _ _ _ h.1, ihb _ _ _ h.2⟩
    · split
      · exact ⟨h.1, ihb _ _ _ h.2⟩
      · split
        · exact ihb _ _ _ h.2
        · exact ⟨stl_pause _ (stl_resume _ h.1), ihb _ _ _ h.2⟩

theorem mem_settleSlot {env : Env} {now : Nat} {us : N} {y : U} :
    y ∈ units (settleSlot env now us).1 ↔
      ∃ x ∈ units us, y = x.settle env now ∧ ready now (settle env now us).1 y = false := by
  unfold settleSlot
  rw [units_sweep, List.mem_filter, units_settle, List.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, rfl, by simpa using h⟩
  · rintro ⟨x, hx, rfl, h⟩; exact ⟨⟨x, hx, rfl⟩, by simpa using h⟩

theorem stl_settle (env : Env) {now now' : Nat} {t : N} (h : Stl now' t) :
    Stl now (settle env now t).1 := by
  induction t with
  | nil => trivial
  | el e r i ms a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | slot s us nx iha ihb =>
    refine ⟨fun y hy => ?_, stl_sweep (iha h.2.1), ihb h.2.2⟩
    obtain ⟨x, hx, rfl, hr⟩ := mem_settleSlot.1 hy
    refine ⟨ready_filter (fun z hz hr => ?_) hr, (h.1 x hx).2⟩
    · simp only [units_sweep, List.mem_filter, hr]; exact ⟨hz, rfl⟩
  | unit u key st a nx iha ihb => exact ⟨iha h.1, ihb h.2⟩

theorem Reach.stl {P : T} {W : World} (h : Reach P W) : Stl W.now W.tree :=
  h.ind (motive := fun W => Stl W.now W.tree) (fun _ _ => stl_inst _ _ _ _ _ _ _) (fun W o _ ih => by
    cases o with
    | flush ws => exact stl_upd (flushCx W ws) _ _ _ ih
    | frame dt => exact stl_settle _ ih)

theorem Stl.slot {now : Nat} {t : N} {enc : List Nat} {s : Sd} {us : N} (h : Stl now t)
    (hs : InS t enc s us) : ∀ x ∈ units us, ready now us x = false ∧
      ((∀ els, s.k ≠ .each els) → ∀ g vw, x.st = .leaving g vw → g = .own) := by
  induction hs with
  | here => exact h.1
  | inside _ ih => exact ih h.2.1
  | slotNext _ ih => exact ih h.2.2
  | kids _ ih => exact ih h.1
  | elNext _ ih => exact ih h.2
  | unit _ ih => exact ih h.1
  | unitNext _ ih => exact ih h.2

theorem Ok.slot {c : Option Bool} {t : N} {enc : List Nat} {s : Sd} {us : N} (h : Ok c t)
    (hs : InS t enc s us) : chain us = true ∧ ∃ c', Ok c' us := by
  induction hs generalizing c with
  | here => exact ⟨h.1, _, h.2.1⟩
  | inside _ ih => exact ih h.2.1
  | slotNext _ ih => exact ih h.2.2
  | kids _ ih => exact ih h.2.2.1
  | elNext _ ih => exact ih h.2.2.2
  | unit _ ih => exact ih h.1
  | unitNext _ ih => exact ih h.2

theorem Ok.unit {c : Option Bool} {us : N} (h : Ok c us) {x : U} (hx : x ∈ units us) :
    Ok (modeOf c x.st) x.kids := by
  induction us with
  | nil | el | slot => simp [units] at hx
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-! ## Where the units that are being removed come from -/

/-- The units that are being removed: number, group and teardown view. -/
def leavs : N → List (Nat × Grp × Env)
  | .nil => []
  | .el _ _ _ _ a b => leavs a ++ leavs b
  | .slot _ us n => leavs us ++ leavs n
  | .unit u _ st a n => (match st with | .on => [] | .leaving g vw => [(u, g, vw)]) ++ (leavs a ++ leavs n)

/-- The numbers of the units that are shown, not counting the units around them. -/
def ons : N → List Nat
  | .nil => []
  | .el _ _ _ _ a b => ons a ++ ons b
  | .slot _ us n => ons us ++ ons n
  | .unit u _ st a n => (if st = .on then [u] else []) ++ (ons a ++ ons n)

theorem mem_leavs {us : N} {x : U} {g : Grp} {vw : Env} (hx : x ∈ units us) (hs : x.st = .leaving g vw) :
    (x.id, g, vw) ∈ leavs us := by
  induction us with
  | nil | el | slot => simp [units] at hx
  | unit u key st a n _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [leavs, List.mem_append]
    rcases hx with rfl | hx
    · simp only at hs; subst hs; simp
    · exact .inr (.inr (ih hx))

theorem InS.leavs {t : N} {enc : List Nat} {s : Sd} {us : N} (h : InS t enc s us) {l : Nat × Grp × Env}
    (hl : l ∈ leavs us) : l ∈ leavs t := by
  induction h <;> simp only [Pkg13Transitions09.leavs, List.mem_append] <;> simp_all

theorem leavs_append (a b : N) : leavs (append a b) = leavs a ++ leavs b := by
  induction a <;> simp_all [append, leavs]

theorem leavs_sweep {p : U → Bool} {lk : Env → Nat → Val} {t : N} {l : Nat × Grp × Env}
    (h : l ∈ leavs (sweep p lk t).1) : l ∈ leavs t := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a n _ ih =>
    simp only [sweep] at h
    simp only [leavs, List.mem_append]
    split at h
    · exact .inr (.inr (ih h))
    · simp only [leavs, List.mem_append] at h
      exact h.imp id (Or.imp id ih)

theorem leavs_keys {g : Val → Nat → Out} (h : ∀ key n, leavs (g key n).t = []) (ks : List Val) (n : Nat) :
    leavs (instKeys g ks n).t = [] := by
  induction ks generalizing n with
  | nil => rfl
  | cons key ks ih => simp [instKeys, leavs, h, ih]

theorem leavs_inst (cx : Cx) (ie : Bool) (P : T) (d : Bool) (path : List Nat) (n : Nat) :
    leavs (inst cx ie P d path n).t = [] := by
  induction P generalizing d path n with
  | nil => rfl
  | el id dirs i0 td kids next iha ihb => simp [inst, leavs, iha, ihb]
  | slot k v body next iha ihb =>
    simp only [inst, leavs, ihb, List.append_nil]
    exact leavs_keys (fun key n => iha key _ _ n) _ _

theorem leavs_resume (now : Nat) (rs : Option Bool) (t : N) : leavs (resume now rs t) = leavs t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, leavs, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, leavs, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, leavs, iha, ihn]

theorem leavs_pause (now : Nat) (d : Bool) (t : N) : leavs (pause now d t) = leavs t := by
  induction t generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [pause, leavs, iha, ihb]
  | slot _ _ _ iha ihb => simp only [pause, leavs, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [pause, leavs, iha, ihn]

theorem leavs_settle {env : Env} {now : Nat} {t : N} {l : Nat × Grp × Env}
    (h : l ∈ leavs (settle env now t).1) : l ∈ leavs t := by
  induction t with
  | nil => exact h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [settle, leavs, List.mem_append] at h ⊢; exact h.imp iha ihb
  | slot _ _ _ iha ihb =>
    simp only [settle, leavs, List.mem_append] at h ⊢; exact h.imp (fun h => iha (leavs_sweep h)) ihb
  | unit _ _ _ _ _ iha ihb =>
    simp only [settle, leavs, List.mem_append] at h ⊢; exact h.imp id (Or.imp iha ihb)

theorem leavs_upd {cx : Cx} {rs : Option Bool} {q : Kind × Val} {n : Nat} {t : N} {l : Nat × Grp × Env}
    (h : l ∈ leavs (upd cx rs q n t).t) :
    l ∈ leavs t ∨ (l.1 ∈ ons t ∧ (l.2.1 = .own ∨ l.2.1 = .items cx.f) ∧ l.2.2 = cx.view) := by
  induction t generalizing rs q n with
  | nil => exact .inl h
  | el e r i ms a b iha ihb =>
    simp only [upd, leavs, ons, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with h | h
      · exact .inl (.inl h)
      · exact .inr ⟨.inl h.1, h.2⟩
    · rcases ihb h with h | h
      · exact .inl (.inr h)
      · exact .inr ⟨.inr h.1, h.2⟩
  | slot s us nx iha ihb =>
    simp only [upd, fill, leavs, leavs_append, ons, List.mem_append,
      leavs_keys (fun key n => leavs_inst cx _ _ _ _ n), List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h
    · rcases iha (leavs_sweep h) with h | h
      · exact .inl (.inl h)
      · exact .inr ⟨.inl h.1, h.2⟩
    · rcases ihb h with h | h
      · exact .inl (.inr h)
      · exact .inr ⟨.inr h.1, h.2⟩
  | unit u key st a nx iha ihb =>
    simp only [upd] at h
    simp only [leavs, ons, List.mem_append]
    split at h
    · simp only [leavs, List.mem_append, List.nil_append] at h
      rcases h with h | h
      · rcases iha h with h | h
        · exact .inl (.inr (.inl h))
        · exact .inr ⟨.inr (.inl h.1), h.2⟩
      · rcases ihb h with h | h
        · exact .inl (.inr (.inr h))
        · exact .inr ⟨.inr (.inr h.1), h.2⟩
    · split at h
      · simp only [leavs, List.mem_append] at h
        rcases h with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · rcases ihb h with h | h
          · exact .inl (.inr (.inr h))
          · exact .inr ⟨.inr (.inr h.1), h.2⟩
      · split at h
        · rcases ihb h with h | h
          · exact .inl (.inr (.inr h))
          · exact .inr ⟨.inr (.inr h.1), h.2⟩
        · simp only [leavs, leavs_pause, leavs_resume, List.mem_append, List.mem_singleton] at h
          rcases h with rfl | h | h
          · refine .inr ⟨by simp, ?_, rfl⟩
            simp only [grp]; split
            · split <;> simp
            · simp
          · exact .inl (.inr (.inl h))
          · rcases ihb h with h | h
            · exact .inl (.inr (.inr h))
            · exact .inr ⟨.inr (.inr h.1), h.2⟩

/-- The unit `u` that is being removed in the group `g` with the teardown view `vw` in the state `W` was
    shown in the state `W₀`, from which the flush of the writes `ws` removed it: the flush gave it its group
    and the values from before the flush as its view. The operations `ops` led from there to `W`, and
    after each of them the unit was still being removed, so no flush has selected it since. -/
def Origin (P : T) (W : World) (l : Nat × Grp × Env) : Prop :=
  ∃ W₀ ws ops, Reach P W₀ ∧ W = run (flush W₀ ws) ops ∧ l.1 ∈ ons W₀.tree ∧
    l ∈ leavs (flush W₀ ws).tree ∧ (l.2.1 = .own ∨ l.2.1 = .items W₀.f) ∧ l.2.2 = olds W₀.env ws ∧
    ∀ ops₁ ops₂, ops = ops₁ ++ ops₂ → l ∈ leavs (run (flush W₀ ws) ops₁).tree

theorem origin {P : T} {W : World} (h : Reach P W) : ∀ l ∈ leavs W.tree, Origin P W l := by
  refine h.ind (motive := fun W => ∀ l ∈ leavs W.tree, Origin P W l) (fun env ie l hl => ?_)
    (fun W o hW ih l hl => ?_)
  · rw [show (start P env ie).tree = (inst ⟨env, [], 0, 0⟩ ie P true [] 0).t from rfl, leavs_inst] at hl
    simp at hl
  · have old : l ∈ leavs W.tree → Origin P (step W o) l := fun hl' => by
      obtain ⟨W₀, ws, ops, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih l hl'
      refine ⟨W₀, ws, ops ++ [o], h₁, by rw [run_snoc, ← h₂], h₃, h₄, h₅, h₆, fun ops₁ ops₂ he => ?_⟩
      rcases List.eq_nil_or_concat ops₂ with rfl | ⟨ops₃, o', rfl⟩
      · rw [List.append_nil] at he
        rw [← he, run_snoc, ← h₂]; exact hl
      · rw [List.concat_eq_append, ← List.append_assoc] at he
        exact h₇ ops₁ ops₃ (List.append_inj_left' he rfl)
    cases o with
    | frame dt => exact old (leavs_settle hl)
    | flush ws =>
      rcases leavs_upd (cx := flushCx W ws) (id hl) with hl | hl
      · exact old hl
      · refine ⟨W, ws, [], hW, rfl, hl.1, ‹_›, hl.2.1, hl.2.2, fun ops₁ ops₂ he => ?_⟩
        obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 he.symm
        assumption

theorem run_f (W : World) (ops : List Op) : W.f ≤ (run W ops).f :=
  run_ind (motive := fun W' => W.f ≤ W'.f) (Nat.le_refl _)
    (fun _ o ih => by cases o <;> simp only [step, flush, frame] <;> omega) ops

/-- The outro groups of a state are older than its next flush. -/
theorem group_lt {P : T} {W : World} (h : Reach P W) {enc : List Nat} {s : Sd} {us : N}
    (hs : InS W.tree enc s us) {x : U} (hx : x ∈ units us) {f : Nat} (hf : x.st.inGroup f = true) :
    f < W.f := by
  unfold USt.inGroup at hf
  split at hf
  · rename_i f' vw hst
    have : f' = f := by simpa using hf
    subst this
    obtain ⟨W₀, ws, ops, _, rfl, _, _, hg, _⟩ := origin h _ (hs.leavs (mem_leavs hx hst))
    have := run_f (flush W₀ ws) ops
    simp at hg
    simp only [flush] at this; simp only [flush]; omega
  · simp at hf

/-! ## The elements that a unit keeps -/

/-- The elements of content without those of units in it that are being removed on their own. -/
def own : N → List Nat
  | .nil => []
  | .el e _ _ _ a b => e :: (own a ++ own b)
  | .slot _ us n => own us ++ own n
  | .unit _ _ st a n => (if st = .on then own a else []) ++ own n

theorem own_sub_els {t : N} {e : Nat} (h : e ∈ own t) : e ∈ els t := by
  induction t with
  | nil => exact h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [own, els, List.mem_cons, List.mem_append] at h ⊢; exact h.imp id (Or.imp iha ihb)
  | slot _ _ _ iha ihb => simp only [own, els, List.mem_append] at h ⊢; exact h.imp iha ihb
  | unit _ _ st _ _ iha ihb =>
    simp only [own, els, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) ihb
    split at h
    · exact iha h
    · simp at h

theorem own_resume (now : Nat) (rs : Option Bool) (t : N) : own (resume now rs t) = own t := by
  induction t generalizing rs with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [resume, own, iha, ihb]
  | slot _ _ _ iha ihb => simp only [resume, own, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [resume, own, iha, ihn]

theorem own_pause (now : Nat) (d : Bool) (t : N) : own (pause now d t) = own t := by
  induction t generalizing d with
  | nil => rfl
  | el _ _ _ _ _ _ iha ihb => simp only [pause, own, iha, ihb]
  | slot _ _ _ iha ihb => simp only [pause, own, iha, ihb]
  | unit u key st a n iha ihn => cases st <;> simp [pause, own, iha, ihn]

theorem own_sweep {p : U → Bool} {lk : Env → Nat → Val} (hp : ∀ x, x.st = .on → p x = false) (t : N) :
    own (sweep p lk t).1 = own t := by
  induction t with
  | nil | el | slot => rfl
  | unit u key st a nx _ ih =>
    simp only [sweep]
    split
    · rename_i h
      cases st with
      | on => rw [hp _ rfl] at h; cases h
      | leaving => simp [own, ih]
    · simp only [own, ih]

theorem own_settle (env : Env) (now : Nat) (t : N) : own (settle env now t).1 = own t := by
  induction t with
  | nil => rfl
  | el e r i ms a b iha ihb => simp only [settle, own, iha, ihb]
  | slot s us nx iha ihb => simp only [settle, own, own_sweep (fun _ => ready_on), iha, ihb]
  | unit u key st a nx iha ihb => simp only [settle, own, iha, ihb]

theorem goneEvs_gone (lk : Nat → Val) {t : N} {e : Nat} (h : e ∈ els t) : .gone e ∈ goneEvs lk t := by
  induction t with
  | nil => simp [els] at h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [els, goneEvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact .inl rfl
    · exact .inr (.inr (.inl (iha h)))
    · exact .inr (.inr (.inr (ihb h)))
  | slot _ _ _ iha ihb | unit _ _ _ _ _ iha ihb =>
    simp only [els, goneEvs, List.mem_append] at h ⊢; exact h.imp iha ihb

theorem els_sweep (p : U → Bool) (lk : Env → Nat → Val) {t : N} {e : Nat} (h : e ∈ els t) :
    e ∈ els (sweep p lk t).1 ∨ .gone e ∈ (sweep p lk t).2 := by
  induction t with
  | nil | el | slot => exact .inl h
  | unit u key st a nx _ ih =>
    simp only [sweep]
    simp only [els, List.mem_append] at h
    split
    · rcases h with h | h
      · exact .inr (by simp [goneEvs_gone _ h])
      · rcases ih h with h | h
        · exact .inl h
        · exact .inr (by simp [h])
    · simp only [els, List.mem_append]
      rcases h with h | h
      · exact .inl (.inl h)
      · rcases ih h with h | h
        · exact .inl (.inr h)
        · exact .inr h

/-- An element that an animation frame removes is destroyed. -/
theorem els_settle (env : Env) (now : Nat) {t : N} {e : Nat} (h : e ∈ els t) :
    e ∈ els (settle env now t).1 ∨ .gone e ∈ (settle env now t).2 := by
  induction t with
  | nil => exact .inl h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [settle, els, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact .inl (.inl rfl)
    · rcases iha h with h | h <;> simp [h]
    · rcases ihb h with h | h <;> simp [h]
  | slot s us nx iha ihb =>
    simp only [settle, els, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with h | h
      · rcases els_sweep (ready now (settle env now us).1) (fun vw => look env vw) h with h | h <;> simp [h]
      · simp [h]
    · rcases ihb h with h | h <;> simp [h]
  | unit _ _ _ _ _ iha ihb =>
    simp only [settle, els, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with h | h <;> simp [h]
    · rcases ihb h with h | h <;> simp [h]

theorem settle_unit_evs {env : Env} {now : Nat} {us : N} {x : U} (hx : x ∈ units us) :
    ∀ ev ∈ (settle env now x.kids).2, ev ∈ (settle env now us).2 := by
  intro ev hev
  induction us with
  | nil | el | slot => simp [units] at hx
  | unit u key st a nx _ ih =>
    simp only [units, List.mem_cons] at hx
    simp only [settle, List.mem_append]
    rcases hx with rfl | hx
    · exact .inl hev
    · exact .inr (ih hx)

/-- What happens to a construct in an animation frame, also in a unit that is destroyed. -/
theorem settle_slot_evs {env : Env} {now : Nat} {t : N} {enc : List Nat} {s : Sd} {us : N}
    (h : InS t enc s us) :
    ∀ ev ∈ (settle env now us).2 ++ (settleSlot env now us).2, ev ∈ (settle env now t).2 := by
  intro ev hev
  induction h with
  | here =>
    simp only [settle, List.mem_append]
    rcases List.mem_append.1 hev with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | inside _ ih => simp only [settle, List.mem_append]; exact .inl (ih hev)
  | slotNext _ ih => simp only [settle, List.mem_append]; exact .inr (.inr (ih hev))
  | kids _ ih | unit _ ih => simp only [settle, List.mem_append]; exact .inl (ih hev)
  | elNext _ ih | unitNext _ ih => simp only [settle, List.mem_append]; exact .inr (ih hev)

end SvelteRender.Pkg13Transitions09
