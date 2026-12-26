/-
  Annex D.6 (SvelteRender), package 13-transitions-08: what a flush does at a place of the content: the
  units that a construct adds, with the intros of their elements, the units that it removes, with
  their outros, and the units that stay.
-/
import SvelteRender.Pkg13Transitions08Place

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## The end of outros and the template -/

/-- What the end of outros does to the units of a construct. -/
theorem units_endL (xs : List (Nat × Nat)) {us : N} (h : Chain us) :
    Chain (endL xs us).2 ∧
    (∀ w ∈ units (endL xs us).2, ∃ u ∈ units us, w.1 = u.1 ∧ w.2.2 = (endL xs u.2.2).2 ∧
      (w.2.1 = u.2.1 ∨ ∃ ts ts', u.2.1 = .leaving ts ∧ w.2.1 = .leaving ts')) ∧
    (∀ u ∈ units us, (∀ ts, u.2.1 ≠ .leaving ts) → (u.1, u.2.1, (endL xs u.2.2).2) ∈ units (endL xs us).2) ∧
    ∀ key ts a, (key, .leaving ts, a) ∈ units us → ts.filter (fun x => !xs.contains x) ≠ [] →
      (key, .leaving (ts.filter (fun x => !xs.contains x)), (endL xs a).2) ∈ units (endL xs us).2 := by
  induction us with
  | nil => simp [endL, units, Chain]
  | unit key st a n _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    by_cases hd : ∃ ts, st = .leaving ts ∧ ts.filter (fun x => !xs.contains x) = []
    · obtain ⟨ts, rfl, ht⟩ := hd
      simp only [endL, ite_eq_left ht]
      refine ⟨h1, fun w hw => ?_, fun u hu hl => ?_, fun key' ts' a' hu ht' => ?_⟩
      · obtain ⟨u, hu, h⟩ := h2 w hw
        exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd rfl (hl ts)
        · exact h3 u hu hl
      · rcases List.mem_cons.1 hu with hu | hu
        · simp only [Prod.mk.injEq, USt.leaving.injEq] at hu
          exact absurd (hu.2.1 ▸ ht) ht'
        · exact h4 key' ts' a' hu ht'
    · have : ∃ st', (endL xs (.unit key st a n)).2 = .unit key st' (endL xs a).2 (endL xs n).2 ∧
          (st' = st ∧ (∀ ts, st ≠ .leaving ts) ∨ ∃ ts, st = .leaving ts ∧
            st' = .leaving (ts.filter (fun x => !xs.contains x))) := by
        cases st with
        | leaving ts =>
          have ht : ts.filter (fun x => !xs.contains x) ≠ [] := fun h => hd ⟨ts, rfl, h⟩
          exact ⟨_, by simp only [endL, ite_eq_right ht], .inr ⟨ts, rfl, rfl⟩⟩
        | on => exact ⟨.on, rfl, .inl ⟨rfl, by simp⟩⟩
        | held => exact ⟨.held, rfl, .inl ⟨rfl, by simp⟩⟩
      obtain ⟨st', he, hst⟩ := this
      rw [he]
      refine ⟨h1, fun w hw => ?_, fun u hu hl => ?_, fun key' ts' a' hu ht' => ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
          rcases hst with ⟨h, _⟩ | ⟨ts, h, h'⟩
          · exact .inl h
          · exact .inr ⟨ts, _, h, h'⟩
        · obtain ⟨u, hu, h⟩ := h2 w hw
          exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · rcases hst with ⟨h, _⟩ | ⟨ts, h, _⟩
          · subst h; exact List.mem_cons_self
          · exact absurd h (hl ts)
        · exact List.mem_cons_of_mem _ (h3 u hu hl)
      · rcases List.mem_cons.1 hu with hu | hu
        · simp only [Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl, rfl⟩ := hu
          rcases hst with ⟨_, h⟩ | ⟨ts, h, h'⟩
          · exact absurd rfl (h ts')
          · obtain rfl : ts' = ts := by simpa using h
            subst h'; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h4 key' ts' a' hu ht')
  | _ => exact absurd h (by simp [Chain])

theorem Fits.endL (xs : List (Nat × Nat)) {P : T} : ∀ {n : N}, Fits P n → Fits P (endL xs n).2 := by
  induction P with
  | nil => intro n h; obtain rfl := h; rfl
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e r w a b => exact ⟨h.1, h.2.1, ihk h.2.2.1, ihn h.2.2.2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n =>
      obtain ⟨u1, u2, _⟩ := units_endL xs h.2.1
      refine ⟨h.1, u1, fun w hw => ?_, ihn h.2.2.2⟩
      obtain ⟨u, hu, h1, h2, _⟩ := u2 w hw
      rw [h1, h2]
      exact ihb _ (h.2.2.1 u hu)
    | _ => exact h.elim

theorem Full.endL (xs : List (Nat × Nat)) {env : List (Nat × Val)} {P : T} : ∀ {n : N}, Fits P n →
    Full env P n → Full env P (endL xs n).2 := by
  induction P with
  | nil => intro n h _; obtain rfl := h; exact trivial
  | el id dirs kt nt ihk ihn =>
    intro n h h'
    cases n with
    | el e r w a b => exact ⟨ihk h.2.2.1 h'.1, ihn h.2.2.2 h'.2⟩
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h h'
    cases n with
    | slot k' b us n =>
      obtain ⟨u1, u2, u3, _⟩ := units_endL xs h.2.1
      refine ⟨fun key hk => ?_, fun w hw hl => ?_, ihn h.2.2.2 h'.2.2⟩
      · obtain ⟨u, hu, h1, h2⟩ := h'.1 key hk
        exact ⟨_, u3 u hu h2, h1, h2⟩
      · obtain ⟨u, hu, h1, h2, h3⟩ := u2 w hw
        rcases h3 with h3 | ⟨ts, ts', _, h3⟩
        · obtain ⟨g1, g2, g3⟩ := h'.2.1 u hu (h3 ▸ hl)
          rw [h1, h2, h3]
          exact ⟨g1, g2, ihb u.1 (h.2.2.1 u hu) g3⟩
        · exact absurd h3 (hl ts')
    | _ => exact h.elim

/-- In every reachable state the content is that of the template for the values of the variables: every
    construct shows the units that `Kind.wants` selects, with their content. -/
theorem Reach.full {P : T} {W : World} (h : Reach P W) : Fits P W.tree ∧ Full W.S.env P W.tree := by
  obtain ⟨env, intro, h⟩ := h
  have : WInv W ∧ Fits P W.tree ∧ Full W.S.env P W.tree := by
    induction h with
    | refl =>
      obtain ⟨h1, h2⟩ := inst_full P (init env intro) [] none (init_inv env intro)
      refine ⟨start_inv P env intro, h1.shown, ?_⟩
      have he : (start P env intro).S.env = env := (start_inst P env intro).ext.env
      rw [he]
      exact h2.shown
    | @flush W ws _ ih =>
      obtain ⟨h1, h2, _⟩ := ih
      have := upd_full P _ [] none true W.tree (h1.op (ws ++ W.S.env)) h2
      have he : (Pkg13Transitions08.flush P W ws).S.env = ws ++ W.S.env := (flush_post P h1 ws).ext.env
      exact ⟨h1.flush P ws, this.1, he ▸ this.2⟩
    | ends xs _ ih => exact ⟨ih.1.ends xs, ih.2.1.endL xs, ih.2.2.endL xs ih.2.1⟩
  exact this.2

/-! ## Places -/

/-- `At env o t n o1 t1 x`: the content `n` of the template `t`, whose innermost scoping block is `o`, has at
    some place the content `x` of `t1`, with the innermost scoping block `o1`, and every unit around it
    is in the document and selected by the values `env`. -/
inductive At (env : List (Nat × Val)) : Option Nat → T → N → Option Nat → T → N → Prop where
  | here {o t n} : At env o t n o t n
  | kids {o id dirs kt nt e r w a b o1 t1 x} : At env o kt a o1 t1 x →
      At env o (.el id dirs kt nt) (.el e r w a b) o1 t1 x
  | next {o id dirs kt nt e r w a b o1 t1 x} : At env o nt b o1 t1 x →
      At env o (.el id dirs kt nt) (.el e r w a b) o1 t1 x
  | after {o k k' v body nt b us n o1 t1 x} : At env o nt n o1 t1 x →
      At env o (.slot k v body nt) (.slot k' b us n) o1 t1 x
  | unit {o k v body nt b us n key a o1 t1 x} : (key, .on, a) ∈ units us → key ∈ k.wants (valOf env v) →
      At env (inner k b o) (body key) a o1 t1 x → At env o (.slot k v body nt) (.slot k b us n) o1 t1 x

/-- `Place env o t n n' o1 t1 x x'`: `x` and `x'` are at the same place in `n` and `n'`, the content before
    and after an operation. -/
inductive Place (env : List (Nat × Val)) : Option Nat → T → N → N → Option Nat → T → N → N → Prop where
  | here {o t n n'} : Place env o t n n' o t n n'
  | kids {o id dirs kt nt e r w a b w' a' b' o1 t1 x x'} : Place env o kt a a' o1 t1 x x' →
      Place env o (.el id dirs kt nt) (.el e r w a b) (.el e r w' a' b') o1 t1 x x'
  | next {o id dirs kt nt e r w a b w' a' b' o1 t1 x x'} : Place env o nt b b' o1 t1 x x' →
      Place env o (.el id dirs kt nt) (.el e r w a b) (.el e r w' a' b') o1 t1 x x'
  | after {o k k' v body nt b us n us' n' o1 t1 x x'} : Place env o nt n n' o1 t1 x x' →
      Place env o (.slot k v body nt) (.slot k' b us n) (.slot k' b us' n') o1 t1 x x'
  | unit {o k v body nt b us n us' n' key a a' o1 t1 x x'} : (key, .on, a) ∈ units us →
      (key, .on, a') ∈ units us' → key ∈ k.wants (valOf env v) →
      Place env (inner k b o) (body key) a a' o1 t1 x x' →
      Place env o (.slot k v body nt) (.slot k b us n) (.slot k b us' n') o1 t1 x x'

theorem Place.at {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n n' x x' : N}
    (h : Place env o t n n' o1 t1 x x') : At env o t n o1 t1 x := by
  induction h with
  | here => exact .here
  | kids _ ih => exact .kids ih
  | next _ ih => exact .next ih
  | after _ ih => exact .after ih
  | unit h1 _ h3 _ ih => exact .unit h1 h3 ih

theorem Place.sub {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n n' x x' : N}
    (h : Place env o t n n' o1 t1 x x') : ∀ e ∈ els x', e ∈ els n' := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun e h => List.mem_cons_of_mem _ (List.mem_append_left _ (ih e h))
  | next _ ih => exact fun e h => List.mem_cons_of_mem _ (List.mem_append_right _ (ih e h))
  | after _ ih => exact fun e h => List.mem_append_right _ (ih e h)
  | unit _ h2 _ _ ih => exact fun e h => List.mem_append_left _ (els_unit_sub h2 e (ih e h))

theorem At.sub {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) : ∀ e ∈ els x, e ∈ els n := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun e h => List.mem_cons_of_mem _ (List.mem_append_left _ (ih e h))
  | next _ ih => exact fun e h => List.mem_cons_of_mem _ (List.mem_append_right _ (ih e h))
  | after _ ih => exact fun e h => List.mem_append_right _ (ih e h)
  | unit h1 _ _ ih => exact fun e h => List.mem_append_left _ (els_unit_sub h1 e (ih e h))

/-- The scoping block around a place has completed its first run. -/
theorem At.ran {S : St} {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) (hb : BOK S n) (ho : ∀ b, o = some b → b ∈ S.ran) :
    ∀ b, o1 = some b → b ∈ S.ran := by
  induction h with
  | here => exact ho
  | kids _ ih => exact ih hb.1 ho
  | next _ ih => exact ih hb.2 ho
  | after _ ih => exact ih hb.2.2 ho
  | @unit _ k _ _ _ _ us _ key a _ _ _ h1 _ _ ih =>
    refine ih ?_ (fun c hc => ?_)
    · have := hb.2.1
      clear hb ih
      induction us with
      | unit key st a n _ ih =>
        rcases List.mem_cons.1 h1 with h1 | h1
        · simp only [Prod.mk.injEq] at h1
          rw [h1.2.2]; exact this.1
        · exact ih h1 this.2
      | _ => simp [units] at h1
    · unfold inner at hc
      split at hc
      · next hk =>
        have := hb.1
        rw [ite_eq_left hk] at this
        obtain ⟨b', h1, h2⟩ := this
        rw [h1] at hc
        simp only [Option.some.injEq] at hc
        exact hc ▸ h2
      · exact ho c hc

/-- The end of outros keeps the places. -/
theorem At.ends {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N} (xs : List (Nat × Nat))
    (h : At env o t n o1 t1 x) (hf : Fits t n) :
    Place env o t n (endL xs n).2 o1 t1 x (endL xs x).2 ∧ Fits t1 x := by
  induction h with
  | here => exact ⟨.here, hf⟩
  | kids _ ih => exact ⟨.kids (ih hf.2.2.1).1, (ih hf.2.2.1).2⟩
  | next _ ih => exact ⟨.next (ih hf.2.2.2).1, (ih hf.2.2.2).2⟩
  | after _ ih => exact ⟨.after (ih hf.2.2.2).1, (ih hf.2.2.2).2⟩
  | unit h1 h2 _ ih =>
    obtain ⟨_, _, u3, _⟩ := units_endL xs hf.2.1
    obtain ⟨i1, i2⟩ := ih (hf.2.2.1 _ h1)
    exact ⟨.unit h1 (u3 _ h1 (by simp)) h2 i1, i2⟩

/-- The update of the content at a place in the update of all the content: the rest is about elements that
    are not at the place. -/
theorem At.upd {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) : ∀ (S : St) (path : List Nat), Pre o true S n → Fits t n → S.env = env →
    ∃ S1 path1, Place env o t n (upd S path o true t n).2 o1 t1 x (upd S1 path1 o1 true t1 x).2 ∧
      Pre o1 true S1 x ∧ Fits t1 x ∧ Ext (out n x) S S1 ∧
      Ext (out n x) (upd S1 path1 o1 true t1 x).1 (upd S path o true t n).1 := by
  induction h with
  | here => exact fun S path hP hf _ => ⟨S, path, .here, hP, hf, Ext.refl _ _, Ext.refl _ _⟩
  | @kids o id dirs kt nt e r w a b o1 t1 x ha ih =>
    intro S path hP hf he
    have hn2 := List.nodup_append.1 (List.nodup_cons.1 hP.nodup).2
    have hPa : Pre o true S a := ⟨hP.inv, hn2.1, fun x hx => hP.lt x (by simp [els, hx]),
      fun x hx => hP.ok x (by simp [items, hx]), hP.blk.1⟩
    have hPb : Pre o true S b := ⟨hP.inv, hn2.2.1, fun x hx => hP.lt x (by simp [els, hx]),
      fun x hx => hP.ok x (by simp [items, hx]), hP.blk.2⟩
    have hA := upd_ok kt S path o true a hPa
    have hB := upd_ok nt _ path o true b
      (hPb.step hA.ext hA.inv (fun x hx hx' => hn2.2.2 x hx' x hx rfl))
    obtain ⟨S1, p1, h1, h2, h3, h4, h5⟩ := ih S path hPa hf.2.2.1 he
    have hsub : ∀ y ∈ out a x, y ∈ out (.el e r w a b) x := fun y hy =>
      mem_out.2 ⟨by simp [els, (mem_out.1 hy).1], (mem_out.1 hy).2⟩
    have hsub' : ∀ y ∈ els b, y ∈ out (.el e r w a b) x := fun y hy =>
      mem_out.2 ⟨by simp [els, hy], fun hx => hn2.2.2 y (ha.sub y hx) y hy rfl⟩
    exact ⟨S1, p1, .kids h1, h2, h3, h4.weaken (fun y hy => .inl (hsub y hy)),
      h5.trans hB.ext (fun y hy => .inl (hsub y hy)) (fun y hy => .inl (hsub' y hy))⟩
  | @next o id dirs kt nt e r w a b o1 t1 x hb ih =>
    intro S path hP hf he
    have hn2 := List.nodup_append.1 (List.nodup_cons.1 hP.nodup).2
    have hPa : Pre o true S a := ⟨hP.inv, hn2.1, fun x hx => hP.lt x (by simp [els, hx]),
      fun x hx => hP.ok x (by simp [items, hx]), hP.blk.1⟩
    have hPb : Pre o true S b := ⟨hP.inv, hn2.2.1, fun x hx => hP.lt x (by simp [els, hx]),
      fun x hx => hP.ok x (by simp [items, hx]), hP.blk.2⟩
    have hA := upd_ok kt S path o true a hPa
    obtain ⟨S1, p1, h1, h2, h3, h4, h5⟩ := ih _ path
      (hPb.step hA.ext hA.inv (fun x hx hx' => hn2.2.2 x hx' x hx rfl)) hf.2.2.2 (hA.ext.env.trans he)
    have hsub : ∀ y ∈ out b x, y ∈ out (.el e r w a b) x := fun y hy =>
      mem_out.2 ⟨by simp [els, (mem_out.1 hy).1], (mem_out.1 hy).2⟩
    have hsub' : ∀ y ∈ els a, y ∈ out (.el e r w a b) x := fun y hy =>
      mem_out.2 ⟨by simp [els, hy], fun hx => hn2.2.2 y hy y (hb.sub y hx) rfl⟩
    exact ⟨S1, p1, .next h1, h2, h3,
      hA.ext.trans h4 (fun y hy => .inl (hsub' y hy)) (fun y hy => .inl (hsub y hy)),
      h5.weaken (fun y hy => .inl (hsub y hy))⟩
  | @after o k k' v body nt b us n o1 t1 x hn ih =>
    intro S path hP hf he
    have hn2 := List.nodup_append.1 hP.nodup
    have hV := units_ok path true k b (valOf S.env v) (body := body)
      (fun key S path o vis n => upd_ok (body key) S path o vis n) hP.slot_units
    obtain ⟨S1, p1, h1, h2, h3, h4, h5⟩ := ih _ path
      (hP.slot_next.step hV.ext hV.inv (fun x hx hx' => hn2.2.2 x hx' x hx rfl)) hf.2.2.2 (hV.ext.env.trans he)
    have hsub : ∀ y ∈ out n x, y ∈ out (.slot k' b us n) x := fun y hy =>
      mem_out.2 ⟨by simp [els, (mem_out.1 hy).1], (mem_out.1 hy).2⟩
    have hsub' : ∀ y ∈ els us, y ∈ out (.slot k' b us n) x := fun y hy =>
      mem_out.2 ⟨by simp [els, hy], fun hx => hn2.2.2 y hy y (hn.sub y hx) rfl⟩
    exact ⟨S1, p1, .after h1, h2, h3,
      hV.ext.trans h4 (fun y hy => .inl (hsub' y hy)) (fun y hy => .inl (hsub y hy)),
      h5.weaken (fun y hy => .inl (hsub y hy))⟩
  | @unit o k v body nt b us n key a o1 t1 x hu hw ha ih =>
    intro S path hP hf he
    have hn2 := List.nodup_append.1 hP.nodup
    have hfo : ∀ S' key vis' a, Pre (inner k b o) vis' S' a → Post (inner k b o) vis' (els a) S'
        (Pkg13Transitions08.upd S' (ext k path key) (inner k b o) vis' (body key) a) :=
      fun S' key vis' a h => upd_ok (body key) S' _ _ vis' a h
    obtain ⟨S1, g1, g2, g3, g4⟩ := updUnits_at k (valOf S.env v) true (atOnce k (valOf S.env v)) hfo us S
      hP.slot_units _ hu
    have hpa : Pre (inner k b o) true S1 a := g2.unit.1
    have hw' : key ∈ k.wants (valOf S.env v) := he.symm ▸ hw
    dsimp only at g3 g4
    rw [updUnits_keep _ k _ true _ hw' (by simp)] at g3 g4
    obtain ⟨S2, p2, i1, i2, i3, i4, i5⟩ := ih S1 (ext k path key) hpa (hf.2.2.1 _ hu) (g1.env.trans he)
    have hU := updUnits_ok k (valOf S.env v) true (atOnce k (valOf S.env v)) hfo us S hP.slot_units
    have hC := newUnits_ok hU.inv path (inner k b o) true k b (valOf S.env v) body us
    have hV := units_ok path true k b (valOf S.env v) (body := body)
      (fun key S path o vis n => upd_ok (body key) S path o vis n) hP.slot_units
    have hB := upd_ok nt _ path o true n
      (hP.slot_next.step hV.ext hV.inv (fun x hx hx' => hn2.2.2 x hx' x hx rfl))
    have hau := els_unit_sub hu
    have s1 : ∀ y ∈ out us a, y ∈ out (.slot k b us n) x := fun y hy =>
      mem_out.2 ⟨by simp [els, (mem_out.1 hy).1], fun hx => (mem_out.1 hy).2 (ha.sub y hx)⟩
    have s2 : ∀ y ∈ out a x, y ∈ out (.slot k b us n) x := fun y hy =>
      mem_out.2 ⟨by simp [els, hau y (mem_out.1 hy).1], (mem_out.1 hy).2⟩
    have s3 : ∀ y ∈ els n, y ∈ out (.slot k b us n) x := fun y hy =>
      mem_out.2 ⟨by simp [els, hy], fun hx => hn2.2.2 y (hau y (ha.sub y hx)) y hy rfl⟩
    refine ⟨S2, p2, ?_, i2, i3, g1.trans i4 (fun y hy => .inl (s1 y hy)) (fun y hy => .inl (s2 y hy)), ?_⟩
    · rw [upd_slot]
      refine .unit hu ((mem_units_append (chain_updUnits _ _ _ _ _ _ _)).2 (.inl (g4 _ List.mem_cons_self))) hw i1
    · rw [upd_slot]
      have j1 := i5.trans g3 (C := out (.slot k b us n) x) (fun y hy => .inl (s2 y hy)) (fun y hy => .inl (s1 y hy))
      have j2 := j1.trans hC.ext (C := out (.slot k b us n) x) (fun y hy => .inl hy) (by simp)
      exact j2.trans hB.ext (fun y hy => .inl hy) (fun y hy => .inl (s3 y hy))

end SvelteRender.Pkg13Transitions08
