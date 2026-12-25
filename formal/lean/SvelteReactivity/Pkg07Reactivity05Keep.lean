/-
  Annex D.1, package 07-reactivity-05: what happens to the record of one effect while other code runs, until the effect
  itself runs.

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05History

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {fl : Bool}

/-- What may happen to an effect that does not run: it loses its dependencies only when it is suspended or destroyed, its
  teardown function only when that is called, and its signal only when that is aborted. -/
structure ELess (a b : ER V) : Prop where
  kind : b.kind = a.kind
  inert : b.inert = a.inert
  dead : a.dead = true → b.dead = true
  deps : b.deps = a.deps ∨ (b.deps = [] ∧ (b.susp = true ∨ b.dying = true ∨ b.dead = true))
  td : b.td = a.td ∨ b.td = none
  ctl : b.ctl = a.ctl ∨ b.ctl = none
  susp : a.susp = true → b.susp = true
  dying : a.dying = true → b.dying = true

theorem ELess.refl (a : ER V) : ELess a a := ⟨rfl, rfl, id, .inl rfl, .inl rfl, .inl rfl, id, id⟩

theorem ELess.trans {a b c : ER V} (h : ELess a b) (g : ELess b c) : ELess a c := by
  refine ⟨g.kind.trans h.kind, g.inert.trans h.inert, fun x => g.dead (h.dead x), ?_, ?_, ?_, fun x => g.susp (h.susp x), fun x => g.dying (h.dying x)⟩
  · rcases g.deps with x | x
    · rcases h.deps with y | ⟨y, z⟩
      · exact .inl (x.trans y)
      · exact .inr ⟨x.trans y, z.imp g.susp (Or.imp g.dying g.dead)⟩
    · exact .inr x
  · rcases g.td with x | x
    · exact h.td.imp x.trans x.trans
    · exact .inr x
  · rcases g.ctl with x | x
    · exact h.ctl.imp x.trans x.trans
    · exact .inr x

theorem EKeep.less {a b : ER V} (h : EKeep a b) : ELess a b :=
  ⟨h.kind, h.inert, fun x => h.dead.trans x, .inl h.deps, .inl h.td, .inl h.ctl, fun x => h.susp.trans x, h.dying⟩

/-- Whether a run of effect `e` is in progress. -/
def Running (st : St V) (e : Nat) : Prop := ∃ k, k ∈ st.runs.map Run.key ∧ k.rx = .eff e

/-- What a primitive change does to the record of effect `e`: nothing but `ELess`, its creation, the start of a run, or a
  change by its run in progress. -/
inductive EStep (a b : St V) (e : Nat) : Prop where
  | less (h : ELess (a.effs e) (b.effs e))
  | new (h : e = a.ne) (hd : (b.effs e).deps = []) (ht : (b.effs e).td = none) (hc : (b.effs e).ctl = none)
  | start (r : Nat) (w : Why) (h : New a b (.start e r w))
  | frame (h : Running a e)

theorem mic_eff {a b : St V} (m : Mic cf fl a b) (e : Nat) : EStep a b e := by
  have F : ∀ {k : Nat} {r : ER V} {x : St V}, x.effs = fset a.effs k r → (k = e → ELess (a.effs e) r) → ELess (a.effs e) (x.effs e) := by
    intro k r x hx hr; rw [hx]; by_cases hk : e = k
    · subst hk; simpa using hr rfl
    · rw [fset_ne _ _ hk]; exact .refl _
  have K : ∀ {x : St V}, x.effs = a.effs → ELess (a.effs e) (x.effs e) := fun hx => by rw [hx]; exact .refl _
  cases m with
  | ben g => exact .less (g.eff e).less
  | flow _ g => exact .less (g.eff e).less
  | newEff kind fn h ae =>
    by_cases he : e = a.ne
    · exact .new he (by simp only [newEff]; rw [he]; simp) (by simp only [newEff]; rw [he]; simp) (by simp only [newEff]; rw [he]; simp)
    · exact .less (F (k := a.ne) rfl (fun h => absurd h.symm he))
  | callD d g => obtain ⟨F, rest, hr, _⟩ := g; exact .less (K (by unfold callD; rw [hr]; rfl))
  | getSig F rest => exact .less (K (by unfold getSig; split <;> rfl))
  | finish g => obtain ⟨F, rest, hr, _⟩ := g; exact .less (K (by unfold finish; rw [hr]; rfl))
  | popD d g => obtain ⟨F, rest, hr, _⟩ := g; exact .less (K (by unfold popD; rw [hr]; rfl))
  | popE k td r g =>
    obtain ⟨F', rest, hr, hx, _⟩ := g
    by_cases hk : k = e
    · subst hk; exact .frame ⟨F'.key, by simp [hr], hx⟩
    · exact .less (F (k := k) (by unfold popE; rw [hr]; rfl) (fun h => absurd h hk))
  | commitE k F' g =>
    obtain ⟨F', rest, hr, hx⟩ := g
    by_cases hk : k = e
    · subst hk; exact .frame ⟨F'.key, by simp [hr], hx⟩
    · exact .less (F (k := k) rfl (fun h => absurd h hk))
  | pushE k w =>
    by_cases hk : k = e
    · subst hk; exact .start _ w (.one rfl)
    · exact .less (F (k := k) rfl (fun h => absurd h hk))
  | abortCtl x s w =>
    cases x with
    | der d => exact .less (.refl _)
    | eff k => exact .less (F (k := k) rfl (fun hk => by subst hk; exact ⟨rfl, rfl, id, .inl rfl, .inl rfl, .inr rfl, id, id⟩))
  | storeD => exact .less (K (by unfold storeD setVal; dsimp only; split <;> rfl))
  | setStale k => exact .less (K rfl)
  | untd k => exact .less (F (k := k) rfl (fun hk => by subst hk; exact ⟨rfl, rfl, id, .inl rfl, .inr rfl, .inl rfl, id, id⟩))
  | susp k => exact .less (F (k := k) rfl (fun hk => by subst hk; exact ⟨rfl, rfl, id, .inr ⟨rfl, .inl rfl⟩, .inr rfl, .inl rfl, fun _ => rfl, id⟩))
  | clearDeps k h => exact .less (F (k := k) rfl (fun hk => by subst hk; exact ⟨rfl, rfl, id, .inr ⟨rfl, .inr (.inl h)⟩, .inl rfl, .inl rfl, id, id⟩))
  | kill k => exact .less (F (k := k) rfl (fun hk => by subst hk; exact ⟨rfl, rfl, fun _ => rfl, .inr ⟨rfl, .inr (.inr rfl)⟩, .inl rfl, .inl rfl, id, id⟩))
  | _ => exact .less (.refl _)

/-- A run of `e` in progress was so before, or starts. -/
theorem mic_running {a b : St V} (m : Mic cf fl a b) {e : Nat} (h : Running b e) : Running a e ∨ ∃ r w, New a b (.start e r w) := by
  obtain ⟨k, hk, hx⟩ := h
  have T : ∀ {F F' : Run} {rest : List Run}, a.runs = F :: rest → F'.rx = F.rx → k ∈ (F' :: rest).map Run.key → Running a e := by
    intro F F' rest hr hf hm; rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨F.key, by simp [hr], hf.symm.trans hx⟩
    · exact ⟨k, by rw [hr]; exact List.mem_cons_of_mem _ hm, hx⟩
  have P : ∀ {F : Run} {rest : List Run}, a.runs = F :: rest → k ∈ rest.map Run.key → Running a e :=
    fun hr hm => ⟨k, by rw [hr]; exact List.mem_cons_of_mem _ hm, hx⟩
  cases m with
  | ben g => rw [g.ks] at hk; exact .inl ⟨k, hk, hx⟩
  | flow _ g => rw [g.ks] at hk; exact .inl ⟨k, hk, hx⟩
  | pushD d =>
    rcases List.mem_cons.mp hk with rfl | hk
    · cases hx
    · exact .inl ⟨k, hk, hx⟩
  | pushE e' w =>
    rcases List.mem_cons.mp hk with rfl | hk
    · cases hx; exact .inr ⟨_, w, .one rfl⟩
    · exact .inl ⟨k, hk, hx⟩
  | callD d g => obtain ⟨F, rest, hr, _⟩ := g; rw [callD_runs hr] at hk; exact .inl (T (F' := { F with called := true }) hr rfl hk)
  | getSig F rest hr => unfold getSig at hk; split at hk
                        · exact .inl ⟨k, hk, hx⟩
                        · exact .inl (T (F := F) (F' := { F with ctl := some a.nc }) hr rfl hk)
  | finish g => obtain ⟨F, rest, hr, _⟩ := g; rw [finish_runs hr] at hk; exact .inl (T (F' := { F with done := true }) hr rfl hk)
  | popRun g => obtain ⟨F, rest, hr, _⟩ := g; rw [popRun_runs, hr] at hk; exact .inl (P hr hk)
  | popD d g => obtain ⟨F, rest, hr, _⟩ := g; rw [popD_runs hr] at hk; exact .inl (P hr hk)
  | popE k td r g => obtain ⟨F', rest, hr, _⟩ := g; rw [popE_runs hr] at hk; exact .inl (P hr hk)
  | abortCtl => rw [abortCtl_runs] at hk; exact .inl ⟨k, hk, hx⟩
  | abortTop s w g =>
    obtain ⟨F, rest, hr, _⟩ := g; rw [abortTop_runs, hr] at hk
    exact .inl (T (F := F) (F' := { F with ctl := none }) hr rfl hk)
  | storeD => rw [storeD_runs] at hk; exact .inl ⟨k, hk, hx⟩
  | _ => exact .inl ⟨k, hk, hx⟩

theorem mic_ne {a b : St V} (m : Mic cf fl a b) : a.ne ≤ b.ne := by
  cases m with
  | ben g => rw [g.ne]; exact Nat.le_refl _
  | flow _ g => rw [g.ne]; exact Nat.le_refl _
  | newEff => exact Nat.le_succ _
  | callD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold callD; rw [hr]; exact Nat.le_refl _
  | getSig F rest => unfold getSig; split <;> exact Nat.le_refl _
  | finish h => obtain ⟨F, rest, hr, _⟩ := h; unfold finish; rw [hr]; exact Nat.le_refl _
  | popD d h => obtain ⟨F, rest, hr, _⟩ := h; unfold popD; rw [hr]; exact Nat.le_refl _
  | popE e td r h => obtain ⟨F, rest, hr, _⟩ := h; unfold popE; rw [hr]; exact Nat.le_refl _
  | abortCtl x s w => cases x <;> exact Nat.le_refl _
  | storeD => unfold storeD setVal; dsimp only; split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem Steps.ne {a b : St V} (h : Steps cf fl a b) : a.ne ≤ b.ne :=
  h.keep (P := fun x => a.ne ≤ x.ne) (fun _ _ m h => Nat.le_trans h (mic_ne m)) (Nat.le_refl _)

/-- Effect `e` was called between `a` and `b`. -/
def Started (a b : St V) (e : Nat) : Prop := ∃ r w, New a b (.start e r w)

theorem Started.right {a b c : St V} {e : Nat} (h : Started a b e) (x : Ext b c) : Started a c e :=
  h.imp fun _ h => h.imp fun _ h => h.right x
theorem Started.left {a b c : St V} {e : Nat} (h : Started b c e) (x : Ext a b) : Started a c e :=
  h.imp fun _ h => h.imp fun _ h => h.left x

/-- Whatever happens, an effect whose function is not running and is not called only loses something (`ELess`). -/
theorem steps_less {a b : St V} (h : Steps cf fl a b) {e : Nat} (he : e < a.ne) (hr : ¬ Running a e) :
    Started a b e ∨ (¬ Running b e ∧ ELess (a.effs e) (b.effs e)) := by
  induction h with
  | refl => exact .inr ⟨hr, .refl _⟩
  | snoc hh m ih =>
    rename_i x0 y0
    have x := (Mic.one m).ext
    rcases ih with h | ⟨h1, h2⟩
    · exact .inl (h.right x)
    · by_cases hrb : Running y0 e
      · rcases mic_running m hrb with g | g
        · exact absurd g h1
        · exact .inl (Started.left g hh.ext)
      · cases mic_eff m e with
        | less g => exact .inr ⟨hrb, h2.trans g⟩
        | new g => have := hh.ne; omega
        | start r w g => exact .inl (Started.left ⟨r, w, g⟩ hh.ext)
        | frame g => exact absurd g h1

/-- An effect that did not exist has no dependencies until it runs. -/
theorem steps_new {a b : St V} (h : Steps cf fl a b) {e : Nat} (hd : (a.effs e).deps = []) (hr : ¬ Running a e) :
    Started a b e ∨ (¬ Running b e ∧ (b.effs e).deps = []) := by
  induction h with
  | refl => exact .inr ⟨hr, hd⟩
  | snoc hh m ih =>
    rename_i x0 y0
    have x := (Mic.one m).ext
    rcases ih with h | ⟨h1, h2⟩
    · exact .inl (h.right x)
    · by_cases hrb : Running y0 e
      · rcases mic_running m hrb with g | g
        · exact absurd g h1
        · exact .inl (Started.left g hh.ext)
      · cases mic_eff m e with
        | less g => exact .inr ⟨hrb, g.deps.elim (fun g => g.trans h2) (fun g => g.1)⟩
        | new g h => exact .inr ⟨hrb, h⟩
        | start r w g => exact .inl (Started.left ⟨r, w, g⟩ hh.ext)
        | frame g => exact absurd g h1

theorem Inv.alive_lt {st : St V} (h : Inv st) {e : Nat} (hd : (st.effs e).dead = false) : e < st.ne :=
  Nat.lt_of_not_le (fun h' => by rw [(h.e.fresh e h').2.1] at hd; cases hd)

theorem steps_fresh {a b : St V} (h : Steps cf fl a b) (hi : Inv a) {e : Nat} (he : a.ne ≤ e) :
    Started a b e ∨ ((b.effs e).td = none ∧ (b.effs e).ctl = none) := by
  obtain ⟨h1, _, h2, _⟩ := hi.e.fresh e he
  have hr : ¬ Running a e := by
    rintro ⟨k, hk, hx⟩; have := (hi.e.run k hk e hx).2.1; omega
  suffices H : Started a b e ∨ (¬ Running b e ∧ (b.effs e).td = none ∧ (b.effs e).ctl = none) from H.imp id (·.2)
  induction h with
  | refl => exact .inr ⟨hr, h2, h1⟩
  | snoc hh m ih =>
    rename_i x0 y0
    have x := (Mic.one m).ext
    rcases ih with h | ⟨h3, h4, h5⟩
    · exact .inl (h.right x)
    · by_cases hrb : Running y0 e
      · rcases mic_running m hrb with g | g
        · exact absurd g h3
        · exact .inl (Started.left g hh.ext)
      · cases mic_eff m e with
        | less g => exact .inr ⟨hrb, g.td.elim (·.trans h4) id, g.ctl.elim (·.trans h5) id⟩
        | new g _ g1 g2 => exact .inr ⟨hrb, g1, g2⟩
        | start r w g => exact .inl (Started.left ⟨r, w, g⟩ hh.ext)
        | frame g => exact absurd g h3

/-- An effect with a teardown function, a signal, or which is suspended or has not run, is not running. -/
theorem Inv.not_running {st : St V} (h : Inv st) {e : Nat} (hh : (st.effs e).td ≠ none ∨ (st.effs e).ctl ≠ none ∨
    (st.effs e).susp = true ∨ (st.effs e).pending = true) : ¬ Running st e := by
  rintro ⟨k, hk, hx⟩
  obtain ⟨h1, _, h2, h3, h4⟩ := h.e.run k hk e hx
  have h5 := h.s.idle k hk h1
  rw [hx, show (view st).ctl (.eff e) = (st.effs e).ctl from rfl] at h5
  rcases hh with g | g | g | g
  · exact g h2
  · exact g h5
  · rw [h3] at g; cases g
  · rw [h4] at g; cases g

theorem Inv.susp_lt {st : St V} (h : Inv st) {e : Nat} (hd : (st.effs e).susp = true) : e < st.ne :=
  Nat.lt_of_not_le (fun h' => by rw [(h.e.fresh e h').2.2.2.2.2] at hd; cases hd)

theorem dead_mono {a b : St V} (h : Steps cf fl a b) {e : Nat} (he : e < a.ne) (hd : (a.effs e).dead = true) : (b.effs e).dead = true := by
  have M : ∀ {a b : St V}, Mic cf fl a b → (a.effs e).dead = true ∧ e < a.ne → (b.effs e).dead = true ∧ e < b.ne := by
    intro a b m ⟨hd, he⟩
    refine ⟨?_, Nat.lt_of_lt_of_le he (mic_ne m)⟩
    have F : ∀ {k : Nat} {r : ER V} {x : St V}, x.effs = fset a.effs k r → (k = e → r.dead = true) → (x.effs e).dead = true := by
      intro k r x hx hr; rw [hx]; by_cases hk : e = k
      · subst hk; simpa using hr rfl
      · rw [fset_ne _ _ hk]; exact hd
    cases m with
    | popE k td r g => obtain ⟨F', rest, hr, _⟩ := g; exact F (k := k) (by unfold popE; rw [hr]; rfl) (fun hk => by subst hk; exact hd)
    | commitE k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | pushE k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | newEff => exact F (k := a.ne) rfl (fun hk => by omega)
    | ben g => exact (g.eff e).dead.trans hd
    | flow _ g => exact (g.eff e).dead.trans hd
    | callD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold callD; rw [hr]; exact hd
    | getSig F rest => unfold getSig; split <;> exact hd
    | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact hd
    | popD d g => obtain ⟨F, rest, hr, _⟩ := g; unfold popD; rw [hr]; exact hd
    | abortCtl x s w =>
      cases x with
      | der d => exact hd
      | eff k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | storeD => unfold storeD setVal; dsimp only; split <;> exact hd
    | untd k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | susp k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | clearDeps k => exact F (k := k) rfl (fun hk => by subst hk; exact hd)
    | kill k => exact F (k := k) rfl (fun _ => rfl)
    | _ => exact hd
  exact (h.keep (P := fun x => (x.effs e).dead = true ∧ e < x.ne) (fun _ _ m h => M m h) ⟨hd, he⟩).1

/-- An effect that a derived owns stays owned, or is destroyed. -/
theorem owned_mono {a b : St V} (h : Steps cf fl a b) {d e : Nat} (hd : d < a.nd) (he : e < a.ne) (ho : e ∈ (a.ders d).owned) :
    e ∈ (b.ders d).owned ∨ (b.effs e).dead = true := by
  induction h with
  | refl => exact .inl ho
  | snoc hh m ih =>
    rcases ih with h | h
    · have hd' := Nat.lt_of_lt_of_le hd hh.nd
      rename_i x y
      have F : ∀ {k : Nat} {r : DR V} {z : St V}, z.ders = fset x.ders k r → r.owned = (x.ders k).owned → e ∈ (z.ders d).owned := by
        intro k r z hz hr; rw [hz]; by_cases hk : d = k
        · subst hk; simpa [hr] using h
        · rw [fset_ne _ _ hk]; exact h
      cases m with
      | ben g => exact g.owned d e hd' h
      | flow _ g => exact g.owned d e hd' h
      | callD k g => obtain ⟨F', rest, hr, _⟩ := g; exact .inl (F (k := k) (r := { x.ders k with redo := false }) (by unfold callD; rw [hr]; rfl) rfl)
      | getSig F rest => unfold getSig; split <;> exact .inl h
      | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact .inl h
      | popD k g => obtain ⟨F', rest, hr, _⟩ := g; exact .inl (F (k := k) (r := { x.ders k with ctl := F'.ctl }) (by unfold popD; rw [hr]; rfl) rfl)
      | popE k td r g => obtain ⟨F, rest, hr, _⟩ := g; unfold popE; rw [hr]; exact .inl h
      | abortCtl y s w =>
        cases y with
        | eff e => exact .inl h
        | der k => exact .inl (F (k := k) rfl rfl)
      | storeD k r => unfold storeD setVal; dsimp only; split <;> exact .inl (F (k := k) rfl rfl)
      | setStale k => exact .inl (F (k := k) rfl rfl)
      | inertD k => exact .inl (F (k := k) rfl rfl)
      | setClean k => exact .inl (F (k := k) rfl rfl)
      | disc k => exact .inl (F (k := k) rfl rfl)
      | _ => exact .inl h
    · exact .inr (dead_mono (.snoc .refl m) (Nat.lt_of_lt_of_le he hh.ne) h)

/-! ### reactivity.derived.disconnect-owned-effects -/

theorem go_steps (n : Nat) (t : Task V) {st : St V} (hi : Inv st) (hp : Pre t st) : Steps cf (isFlow t) st (go cf n t st).1 :=
  ((go_did cf n).did t st hi hp).steps

theorem abort_new {a b : St V} (x : Ext a b) {s : Nat} (h : Ab b.log s) (hn : ¬ Ab a.log s) : ∃ w, New a b (.abort s w) := by
  obtain ⟨w, h⟩ := h; obtain ⟨l, hl⟩ := x
  rw [hl] at h; rcases List.mem_append.mp h with h | h
  · exact absurd ⟨w, h⟩ hn
  · exact ⟨w, l, hl, h⟩

/-- **The suspension of one owned effect** (reactivity.derived.disconnect-owned-effects, reactivity.abort.derived-owned). An
  owned effect that has a teardown function or a signal, and is not destroyed, is suspended when its derived is
  disconnected, provided that no teardown function throws. In this order: it is marked as suspended; its teardown
  function `p` is called, once (`td e`), and sees the current values (`ctxS`, see `suspended_teardown_reads`); then its
  signal is aborted. Afterwards it depends on nothing, has no teardown function and no signal, unless it is
  destroyed, or code that ran meanwhile connected the derived again, so that it runs again. -/
theorem suspend_turn (n : Nat) (c : Ctx) (d e : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hd : (st.effs e).dead = false)
    (hg : (st.effs e).td ≠ none ∨ (st.effs e).ctl ≠ none) (hok : suspB (go cf n) c d e st = (s, .ok o)) :
    (∃ l, s.log = st.log ++ .susp e :: (if (st.effs e).td.isSome then [.td e] else []) ++ l ∧
      ∀ t, (st.effs e).ctl = some t → ∃ w, Ev.abort t w ∈ l) ∧
    ((s.effs e).dead = true ∨ Started st s e ∨
      ((s.effs e).susp = true ∧ (s.effs e).deps = [] ∧ (s.effs e).td = none ∧ (s.effs e).ctl = none)) := by
  have H := go_did cf n
  have hlt := hi.alive_lt hd
  have hnr : ¬ Running st e := hi.not_running (hg.imp id .inl)
  have hg' : (st.effs e).td.isSome = true ∨ (st.effs e).ctl.isSome = true := by
    cases h1 : (st.effs e).td <;> cases h2 : (st.effs e).ctl <;> simp_all
  unfold suspB at hok; dsimp only at hok
  rw [ite_eq_right (by rcases hg' with h | h <;> simp [hd, Option.isNone_eq_false_iff.mpr h])] at hok
  obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
  obtain ⟨s3, o3, h3, hok⟩ := andThen_ok hok
  -- the state in which the teardown function is called
  have k0 : Did cf false nex st (suspE e st) := (did_suspE e st hg').did
  let s0 := if (st.effs e).td.isSome then (suspE e st).emit (.td e) else suspE e st
  have g0 : Did cf false nex st s0 := by
    show Did cf false nex st (if _ then _ else _); split
    · exact k0.trans (.emit _ _ rfl)
    · exact k0
  have l0 : s0.log = st.log ++ .susp e :: (if (st.effs e).td.isSome then [.td e] else []) := by
    show (if _ then _ else _ : St V).log = _; split <;> simp [suspE, St.setE]
  have e0 : s0.effs = (suspE e st).effs := by show (if _ then _ else _ : St V).effs = _; split <;> rfl
  have r0 : s0.runs = st.runs := by show (if _ then _ else _ : St V).runs = _; split <;> rfl
  have i0 := g0.steps.inv hi
  have g1 : Did cf false nex s0 s1 ∧ s1.runs = st.runs := by
    unfold suspTd at h1
    cases htd : (st.effs e).td with
    | none =>
      rw [htd] at h1; dsimp only at h1; cases h1
      have : s0 = suspE e st := by show (if _ then _ else _) = _; rw [htd]; rfl
      rw [this]; exact ⟨.refl _, rfl⟩
    | some p =>
      rw [htd] at h1; dsimp only at h1
      have hs : s0 = (suspE e st).emit (.td e) := by show (if _ then _ else _) = _; rw [htd]; rfl
      rw [← hs] at h1
      have x := H.d (cf := cf) (fl := false) (ex := nex) (.exec (ctxS c) p) i0 (.none rfl _)
      have y := go_silent (cf := cf) (n := n) (t := .exec (ctxS c) p) rfl s0
      rw [h1] at x y; exact ⟨x, y.trans r0⟩
  obtain ⟨g1, r1⟩ := g1
  have i1 := g1.steps.inv i0
  -- the abort of the signal
  let s2 := if (s1.effs e).ctl = (st.effs e).ctl then abortIf (.eff e) (.susp d e) s1 else s1
  have g2 : Steps cf false s1 s2 := by
    show Steps cf false s1 (if _ then _ else _); split
    · exact (did_abortIf (.eff e) (.susp d e) rfl i1).steps
    · exact .refl
  have ab2 : ∀ t, (st.effs e).ctl = some t → Ab s2.log t := by
    intro t ht
    show Ab (if _ then _ else _ : St V).log t; split
    · rename_i hc
      unfold abortIf; rw [show s1.ctlOf (.eff e) = some t from hc.trans ht]; dsimp only
      rw [abortCtl_log]; exact ⟨.susp d e, List.mem_append_right _ (by simp)⟩
    · rename_i hc
      obtain ⟨r, q1, _, _⟩ := hi.s.rctl (.eff e) t ht
      have q1 := g1.steps.ext.mem (g0.steps.ext.mem q1)
      rcases i1.s.cov r _ t q1 with h | ⟨k, h, _, h'⟩ | h
      · exact h
      · rw [show (view s1).ks = (view st).ks by simp [view, r1]] at h
        exfalso; apply hnr
        refine ⟨k, h, ?_⟩
        obtain ⟨q2, _⟩ := hi.s.fctl k h t h'
        have := hi.s.uniq _ _ _ _ _ _ q2 (hi.s.rctl (.eff e) t ht).choose_spec.1
        exact this.2 (this.1.mpr rfl)
      · exact absurd (h.trans ht.symm) hc
  have i2 := g2.inv i1
  have g3 := H.d (cf := cf) (fl := false) (ex := nex) (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else [])) i2 trivial
  have i3 := g3.steps.inv i2
  have g4 := H.d (cf := cf) (fl := false) (ex := nex) (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) i3 trivial
  rw [show go cf n (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) (go cf n (.fire c.td (if (s1.effs e).ctl = (st.effs e).ctl then s1.lsOf (st.effs e).ctl else [])) s2).1 = _ from h3] at g4
  have i4 := g4.steps.inv i3
  have g5 := go_steps (cf := cf) n (.destroyL c e (st.effs e).kids) i4 trivial
  rw [hok] at g5
  have tl : Steps cf false s2 s := (g3.steps.trans g4.steps).trans g5
  have t0 : Steps cf false s0 s := (g1.steps.trans g2).trans tl
  have is := t0.inv i0
  have part : ∃ l, s.log = st.log ++ .susp e :: (if (st.effs e).td.isSome then [.td e] else []) ++ l ∧
      ∀ t, (st.effs e).ctl = some t → ∃ w, Ev.abort t w ∈ l := by
    obtain ⟨l, hl⟩ := t0.ext
    refine ⟨l, by rw [hl, l0], fun t ht => ?_⟩
    have hna : ¬ Ab s0.log t := by
      rw [l0]; rintro ⟨w, hw⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact (hi.s.rctl (.eff e) t ht).choose_spec.2.2 ⟨w, hw⟩
      · split at hw <;> simp at hw
    obtain ⟨w, l', hl', hw⟩ := abort_new t0.ext ((ab2 t ht).elim fun w h => ⟨w, tl.ext.mem h⟩) hna
    have : l' = l := List.append_cancel_left (hl'.symm.trans hl)
    subst this; exact ⟨w, hw⟩
  refine ⟨part, ?_⟩
  have q0 : ((suspE e st).effs e).susp = true ∧ ((suspE e st).effs e).ctl = (st.effs e).ctl := by simp [suspE, St.setE, St.emit]
  rw [← e0] at q0
  have hr0 : ¬ Running s0 e := i0.not_running (.inr (.inr (.inl q0.1)))
  rcases steps_less t0 (Nat.lt_of_lt_of_le hlt g0.steps.ne) hr0 with h | ⟨_, h2⟩
  · exact .inr (.inl (h.left g0.steps.ext))
  · refine .inr (.inr ⟨h2.susp q0.1, (is.e.susp e (h2.susp q0.1)).2, (is.e.susp e (h2.susp q0.1)).1, ?_⟩)
    rcases h2.ctl with h | h
    · rw [q0.2] at h
      cases ht : (st.effs e).ctl with
      | none => exact h.trans ht
      | some t =>
        obtain ⟨l, hl, hw⟩ := part
        obtain ⟨w, hw⟩ := hw t ht
        exact absurd ⟨w, by show _ ∈ s.log; rw [hl]; exact List.mem_append_right _ hw⟩ (is.s.rctl (.eff e) t (h.trans ht)).choose_spec.2.2
    · exact h

/-- The teardown function of a suspended effect sees the current values, not those from before the flush, unless the
  disconnection is itself caused by a teardown function (`c.vw`). It is called without an active reaction. -/
theorem suspended_teardown_reads (n : Nat) (c : Ctx) (hc : c.vw = false) (u : Bool) (i : Nat) (k : Except (Err V) V → Prog V) (st : St V) :
    go cf (n + 2) (.exec (ctxS c) (.read u (.src i) k)) st = go cf (n + 1) (.exec (ctxS c) (k (.ok (st.sval i)))) st := by
  show execB cf (go cf (n + 1)) (ctxS c) (.read u (.src i) k) st = _
  unfold execB
  have : go cf (n + 1) (.get (ctxS c) u (.src i)) st = (st, .ok (.val (st.sval i))) := by
    show getB cf (go cf n) (ctxS c) u (.src i) st = _
    simp [getB, tracks, ctxS, hc]
  dsimp only; rw [this]; rfl

/-- **An owned effect with no teardown function and no signal is not suspended**
  (reactivity.derived.disconnect-owned-effects): its turn changes nothing. -/
theorem suspend_skip (rec : Task V → St V → Res V) (c : Ctx) (d e : Nat) {st : St V} (h1 : (st.effs e).td = none) (h2 : (st.effs e).ctl = none) :
    suspB rec c d e st = (st, .ok .unit) := by simp [suspB, h1, h2]

/-- After SuspendOwnedEffects for the effects `es`, no effect of `es` that did not run meanwhile, and is not running, has a
  teardown function or a signal: every one that had was suspended in its turn. -/
theorem suspend_all : ∀ (n : Nat) (c : Ctx) (d : Nat) (es : List Nat) {st s : St V} {o : Out V}, Inv st →
    go cf n (.suspend c d es) st = (s, .ok o) → ∀ e, e ∈ es → ¬ Running st e →
    (s.effs e).dead = true ∨ Started st s e ∨ ((s.effs e).td = none ∧ (s.effs e).ctl = none)
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, c, d, [], _, _, _, _, _ => fun _ h => by cases h
  | n + 1, c, d, e0 :: es, st, s, o, hi, hok => by
    have hok : andThen (suspB (go cf n) c d e0 st) (fun _ st => go cf n (.suspend c d es) st) = (s, .ok o) := hok
    obtain ⟨s1, o1, h1, h2⟩ := andThen_ok hok
    have g1 := (did_suspB (go_did cf n) c d e0 hi).steps
    rw [h1] at g1
    have i1 := g1.inv hi
    have g2 := go_steps (cf := cf) n (.suspend c d es) i1 trivial
    rw [h2] at g2
    intro e he hr
    by_cases hlt : e < st.ne
    rotate_left
    · by_cases hs : Started st s e
      · exact .inr (.inl hs)
      · rcases steps_fresh (g1.trans g2) hi (Nat.le_of_not_lt hlt) with h | h
        · exact absurd h hs
        · exact .inr (.inr h)
    rcases steps_less g1 hlt hr with h | ⟨hr1, hl⟩
    · exact .inr (.inl (h.right g2.ext))
    have finish : ((s1.effs e).dead = true ∨ ((s1.effs e).td = none ∧ (s1.effs e).ctl = none)) →
        (s.effs e).dead = true ∨ Started st s e ∨ ((s.effs e).td = none ∧ (s.effs e).ctl = none) := by
      intro h
      rcases steps_less g2 (Nat.lt_of_lt_of_le hlt g1.ne) hr1 with h' | ⟨_, h'⟩
      · exact .inr (.inl (h'.left g1.ext))
      · rcases h with h | ⟨h3, h4⟩
        · exact .inl (h'.dead h)
        · exact .inr (.inr ⟨h'.td.elim (·.trans h3) id, h'.ctl.elim (·.trans h4) id⟩)
    rcases List.mem_cons.mp he with rfl | he
    · by_cases hg : (st.effs e).td ≠ none ∨ (st.effs e).ctl ≠ none
      · cases hdd : (st.effs e).dead with
        | true => exact finish (.inl (hl.dead hdd))
        | false =>
          rcases (suspend_turn n c d e hi hdd hg h1).2 with h | h | h
          · exact finish (.inl h)
          · exact .inr (.inl (h.right g2.ext))
          · exact finish (.inr h.2.2)
      · have h3 : (st.effs e).td = none := Decidable.byContradiction (fun h => hg (.inl h))
        have h4 : (st.effs e).ctl = none := Decidable.byContradiction (fun h => hg (.inr h))
        exact finish (.inr ⟨hl.td.elim (·.trans h3) id, hl.ctl.elim (·.trans h4) id⟩)
    · rcases suspend_all n c d es i1 h2 e he hr1 with h | h | h
      · exact .inl h
      · exact .inr (.inl (h.left g1.ext))
      · exact .inr (.inr h)

/-- What RemoveReaction does when the last reaction of derived `k` is removed and no run in progress has read it: the
  derived is disconnected, its owned effects are suspended, and then it is removed from the reactions of what it reads. -/
theorem disconnect_suspends (n : Nat) (c : Ctx) (rx : Rx) (k : Nat) (st : St V)
    (h : (((delReact rx k st).ders k).reacts.isEmpty && !(delReact rx k st).reading (.der k)) = true) :
    ∃ ls, let q := go cf n (.fire c.td ls) (disconnect k (cutRun k (abortIf (.der k) (.disc k) (staleIf k (delReact rx k st)))))
    dropB (go cf n) c rx k st = andThen (go cf n (.suspend c k (q.1.ders k).owned) q.1)
      (fun _ st => go cf n (.drop c (.der k) ((st.ders k).deps.map (·.sig))) st) := by
  refine ⟨(delReact rx k st).lsOf ((delReact rx k st).ctlOf (.der k)), ?_⟩
  unfold dropB; dsimp only; rw [ite_eq_left h]

/-- RunEffect of a suspended effect calls its function, unless the effect is destroyed. -/
theorem resume_one (n : Nat) (c : Ctx) (d e : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hs : (st.effs e).susp = true)
    (hok : go cf n (.runE c e (.resume d)) st = (s, .ok o)) : (s.effs e).dead = true ∨ Started st s e := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : runB (go cf n) c e (.resume d) st = (s, .ok o) := hok
  have H := go_did cf n
  have hlt := hi.susp_lt hs
  unfold runB at hok; dsimp only at hok; split at hok
  · cases hok; exact .inl ‹_›
  obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
  obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
  rw [ite_eq_right (by simp)] at h2; cases h2
  have g0 : Steps cf false st (clearKids e (st.emit (.rerun e (.resume d)))) :=
    ((Did.emit (ex := nex) st (.rerun e (.resume d)) rfl).trans (.ben (.setE (st.emit (.rerun e (.resume d))) e { st.effs e with kids := [] } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩))).steps
  have g1 := go_steps (cf := cf) n (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) (g0.inv hi) trivial
  rw [h1] at g1
  have g1 := g0.trans g1
  have i1 := g1.inv hi
  have x := did_runGo H c e (.resume d) i1 (fun h => by cases h)
  rw [hok] at x
  rcases steps_less g1 hlt (hi.not_running (.inr (.inr (.inl hs)))) with h | ⟨_, h⟩
  · exact .inr (h.right x.1.steps.ext)
  · have hs1 := h.susp hs
    cases hd : (s1.effs e).dead with
    | true => exact .inl (dead_mono x.1.steps (Nat.lt_of_lt_of_le hlt g1.ne) hd)
    | false =>
      obtain ⟨r, hr⟩ := x.2 (by unfold ready; rw [hd, (i1.e.susp e hs1).1]; simpa using hs1)
      exact .inr ⟨r, _, hr.left g1.ext⟩

/-- **When the derived is connected again, the suspended effects run again**
  (reactivity.derived.disconnect-owned-effects): ResumeOwnedEffects calls the function of every suspended effect, unless
  the effect is destroyed. -/
theorem resume_all : ∀ (n : Nat) (c : Ctx) (d : Nat) (es : List Nat) {st s : St V} {o : Out V}, Inv st →
    go cf n (.resume c d es) st = (s, .ok o) → ∀ e, e ∈ es → (st.effs e).susp = true → (s.effs e).dead = true ∨ Started st s e
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, c, d, [], _, _, _, _, _ => fun _ h => by cases h
  | n + 1, c, d, e0 :: es, st, s, o, hi, hok => by
    intro e he hs
    have hok : (if (st.effs e0).susp then andThen (go cf n (.runE c e0 (.resume d)) st) (fun _ st => go cf n (.resume c d es) st)
      else go cf n (.resume c d es) st) = (s, .ok o) := hok
    split at hok
    · obtain ⟨s1, o1, h1, h2⟩ := andThen_ok hok
      have g1 := go_steps (cf := cf) n (.runE c e0 (.resume d)) hi (fun h => by cases h)
      rw [h1] at g1
      have i1 := g1.inv hi
      have g2 := go_steps (cf := cf) n (.resume c d es) i1 trivial
      rw [h2] at g2
      have hlt := hi.susp_lt hs
      rcases List.mem_cons.mp he with rfl | he
      · rcases resume_one n c d e hi hs h1 with h | h
        · exact .inl (dead_mono g2 (Nat.lt_of_lt_of_le hlt g1.ne) h)
        · exact .inr (h.right g2.ext)
      · rcases steps_less g1 hlt (hi.not_running (.inr (.inr (.inl hs)))) with h | ⟨_, h⟩
        · exact .inr (h.right g2.ext)
        · exact (resume_all n c d es i1 h2 e he (h.susp hs)).imp id (·.left g1.ext)
    · rename_i hn
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hs hn
      · exact resume_all n c d es hi hok e he hs

/-- Reconnect runs the suspended effects of the derived. -/
theorem reconnect_resumes (n : Nat) (c : Ctx) (d : Nat) {st s : St V} {o : Out V} (hi : Inv st)
    (hok : go cf n (.reconn c d) st = (s, .ok o)) {e : Nat} (he : e ∈ (st.ders d).owned) (hs : (st.effs e).susp = true) :
    (s.effs e).dead = true ∨ Started st s e := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : andThen (go cf n (.resume c d (st.ders d).owned) (st.emit (.connect d))) (fun _ st =>
    go cf n (.relink c d (st.ders d).deps) (connect d st)) = (s, .ok o) := hok
  obtain ⟨s1, o1, h1, h2⟩ := andThen_ok hok
  have g0 : Steps cf false st (st.emit (.connect d)) := (Did.emit (ex := nex) st (.connect d) rfl).steps
  have i0 := g0.inv hi
  have g1 := go_steps (cf := cf) n (.resume c d (st.ders d).owned) i0 trivial
  rw [h1] at g1
  have g2 := (did_connect (cf := cf) (fl := false) (ex := nex) d s1).steps
  have g3 := go_steps (cf := cf) n (.relink c d (s1.ders d).deps) (g2.inv (g1.inv i0)) trivial
  rw [h2] at g3
  have hlt := hi.susp_lt hs
  rcases resume_all n c d _ i0 h1 e he hs with h | h
  · exact .inl (dead_mono (g2.trans g3) (Nat.lt_of_lt_of_le hlt g1.ne) h)
  · exact .inr ((h.left g0.ext).right (g2.trans g3).ext)

/-- **A read by a connected reaction connects the derived and runs its suspended effects again**
  (reactivity.derived.disconnect-owned-effects), if the read completes normally: whether or not the derived is evaluated,
  every suspended effect that it owns is called, or destroyed (an evaluation destroys them, and creates new ones). -/
theorem read_resumes (n : Nat) (c : Ctx) (d : Nat) {st s : St V} {o : Out V} (hi : Inv st) (hd : d < st.nd)
    (hc : (st.ders d).conn = false) (hrd : st.connected c.ar = true) (hv : (st.ders d).val.isSome = true)
    (hok : go cf n (.get c false (.der d)) st = (s, .ok o)) {e : Nat} (he : e ∈ (st.ders d).owned) (hs : (st.effs e).susp = true) :
    (s.effs e).dead = true ∨ Started st s e := by
  cases n with
  | zero => cases hok
  | succ n =>
  have hok : getB cf (go cf n) c false (.der d) st = (s, .ok o) := hok
  unfold getB at hok; dsimp only at hok; rw [ite_eq_left hd] at hok
  simp only [hc, hrd, hv, Bool.not_false, Bool.and_self, ite_true] at hok
  obtain ⟨s1, o1, h1, hok⟩ := andThen_ok hok
  obtain ⟨s2, o2, h2, hok⟩ := andThen_ok hok
  have g0 : Steps cf false st (connect d (if tracks c false (.der d) st = true then track (.der d) (st.emit (.get d)) else st.emit (.get d))) := by
    refine (Did.trans (ex := nex) (.emit st (.get d) rfl) (Did.trans ?_ (did_connect d _))).steps
    split
    · exact .ben (.track _ _)
    · exact .refl _
  have g1 := go_steps (cf := cf) n (.update c d) (g0.inv hi) trivial
  rw [h1] at g1
  have g1 := g0.trans g1
  have i1 := g1.inv hi
  have g2 := go_steps (cf := cf) n (.reconn c d) i1 trivial
  rw [h2] at g2
  have g3 : Steps cf false s2 s := by
    rw [← (Prod.mk.inj hok).1]
    split
    · exact (Mic.ben (.stamp _ _)).one
    · exact .refl
  have hlt := hi.susp_lt hs
  have fin : (s2.effs e).dead = true ∨ Started st s2 e → (s.effs e).dead = true ∨ Started st s e := fun h =>
    h.imp (dead_mono g3 (Nat.lt_of_lt_of_le hlt (g1.trans g2).ne)) (·.right g3.ext)
  apply fin
  rcases steps_less g1 hlt (hi.not_running (.inr (.inr (.inl hs)))) with h | ⟨_, h⟩
  · exact .inr (h.right g2.ext)
  · rcases owned_mono g1 hd hlt he with h' | h'
    · exact (reconnect_resumes n c d i1 h2 h' (h.susp hs)).imp id (·.left g1.ext)
    · exact .inl (dead_mono g2 (Nat.lt_of_lt_of_le hlt g1.ne) h')

end SvelteReactivity.Pkg07Reactivity05
