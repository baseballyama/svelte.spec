/-
  Annex D.1, package 05-derived-effects-04: the invariant of the machine. Every primitive change (`Mic`) keeps it, so
  it holds in every state that a history of operations reaches.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Micro

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- The records of effects, their owners and the log. -/
structure InvE (st : St V) : Prop where
  fresh : ∀ e, st.ne ≤ e → (st.effs e).dead = true
  deadTd : ∀ e, (st.effs e).dead = true → (st.effs e).td = none
  owes : ∀ e, owes st.log e = (st.effs e).td.isSome
  pend : ∀ e, (st.effs e).pending = true → (st.effs e).td = none ∧ (st.effs e).susp = false
  susp : ∀ e, (st.effs e).susp = true → (st.effs e).td = none
  runs : ∀ e, e ∈ running st → e < st.ne ∧ (st.effs e).pending = false ∧ (st.effs e).susp = false ∧ (st.effs e).td = none
  nodup : (running st).Nodup
  ownR : ∀ d e, e ∈ (st.ders d).owned → (st.effs e).kind ≠ .root ∧ (st.effs e).maker = some d ∧ e < st.ne
  maker : ∀ e d, e < st.ne → (st.effs e).maker = some d →
    d < st.nd ∧ ((st.effs e).kind ≠ .root → (st.effs e).dead = false → e ∈ (st.ders d).owned)
  made : ∀ e k m p, Ev.made e k m p ∈ st.log → e < st.ne ∧ (st.effs e).kind = k ∧ (st.effs e).maker = m
  dead : ∀ e, e < st.ne → (st.effs e).dead = true → Ev.dead e ∈ st.log
  root : ∀ e, e < st.ne → (st.effs e).dead = true → (st.effs e).kind = .root →
    Ev.stop e ∈ st.log ∨ Ev.failed e ∈ st.log
  gone : OwnedGone st.log

theorem plain_owes {e : Ev V} (h : plain e = true) (log : List (Ev V)) (x : Nat) :
    Pkg05DerivedEffects04.owes (log ++ [e]) x = Pkg05DerivedEffects04.owes log x := by
  rw [owes_snoc]
  cases e <;> simp_all [plain]

theorem InvE.of {st st' : St V} (h : InvE st) (he : st'.effs = st.effs) (hn : st'.ne = st.ne) (hd : st.nd ≤ st'.nd)
    (ho : ∀ d, d < st.nd → (st'.ders d).owned = (st.ders d).owned)
    (ho' : ∀ d e, e ∈ (st'.ders d).owned → e ∈ (st.ders d).owned)
    (hr : running st' = running st)
    (hl : st'.log = st.log ∨ ∃ e, st'.log = st.log ++ [e] ∧ (∀ x, Pkg05DerivedEffects04.owes (st.log ++ [e]) x = Pkg05DerivedEffects04.owes st.log x) ∧
      (∀ a k m p, e ≠ .made a k m p) ∧ (∀ d r, e ≠ .eval d r)) : InvE st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
  have hmem : ∀ x, x ∈ st.log → x ∈ st'.log := by
    intro x hx; rcases hl with hl | ⟨e, hl, _⟩ <;> rw [hl]
    · exact hx
    · exact List.mem_append_left _ hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [he]
  · rw [hn]; exact h1
  · exact h2
  · intro x; rcases hl with hl | ⟨e, hl, h, _⟩ <;> rw [hl]
    · exact h3 x
    · rw [h]; exact h3 x
  · exact h4
  · exact h5
  · rw [hr, hn]; exact h6
  · rw [hr]; exact hnd
  · intro d e hm; rw [hn]; exact h7 d e (ho' d e hm)
  · intro e d hlt hm; rw [hn] at hlt
    obtain ⟨a, b⟩ := h8 e d hlt hm
    exact ⟨by omega, fun x y => by rw [ho d a]; exact b x y⟩
  · rw [hn]; intro e k m p hm
    rcases hl with hl | ⟨x, hl, _, h, _⟩ <;> rw [hl] at hm
    · exact h9 e k m p hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact h9 e k m p hm
      · exact absurd (List.mem_singleton.mp hm).symm (h e k m p)
  · rw [hn]; exact fun e a b => hmem _ (h10 e a b)
  · rw [hn]; exact fun e a b c => (h11 e a b c).imp (hmem _) (hmem _)
  · rcases hl with hl | ⟨x, hl, _, _, h⟩ <;> rw [hl]
    · exact h12
    · exact h12.snoc (fun d r hx => absurd hx (h d r))

theorem running_cons (F : Run) (rest : List Run) (st : St V) (h : st.runs = F :: rest) :
    running st = (match F.rx.eff? with | some e => [e] | none => []) ++ rest.filterMap (fun F => F.rx.eff?) := by
  unfold running; rw [h]; cases hx : F.rx.eff? <;> simp [hx]

theorem onTop_running (f : Run → Run) (hf : ∀ F, (f F).rx = F.rx) (l : List Run) :
    (onTop f l).filterMap (fun F => F.rx.eff?) = l.filterMap (fun F => F.rx.eff?) := by
  cases l <;> simp [onTop, List.filterMap_cons, hf]

theorem invE_ownS {st : St V} (h : InvE st) (tr : Bool) (s : Sig) : InvE (ownS tr s st) := by
  unfold ownS
  split
  · rename_i F rest hr
    refine h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) ?_ (.inr ⟨_, rfl, ?_, ?_, ?_⟩)
    · simp [running, hr, St.emit, List.filterMap_cons]
    · intro x; rw [owes_snoc]
    · simp
    · simp
  · exact h

/-- A change of the record of one effect, which keeps its kind, its maker and whether it is destroyed. -/
theorem InvE.setE {st st' : St V} (h : InvE st) (e : Nat) (r : ER V) (he : st'.effs = fset st.effs e r)
    (hk : r.kind = (st.effs e).kind) (hm : r.maker = (st.effs e).maker) (hdd : r.dead = (st.effs e).dead)
    (hn : st'.ne = st.ne) (hd : st'.nd = st.nd) (ho : st'.ders = st.ders)
    (hr : ∀ x, x ∈ running st' → if x = e then e < st.ne ∧ r.pending = false ∧ r.susp = false ∧ r.td = none else x ∈ running st)
    (hru : (running st').Nodup)
    (ht : r.dead = true → r.td = none) (hp : r.pending = true → r.td = none ∧ r.susp = false)
    (hs : r.susp = true → r.td = none)
    (hl : (st'.log = st.log ∧ r.td.isSome = (st.effs e).td.isSome) ∨ ∃ a, st'.log = st.log ++ [a] ∧
      (∀ x, Pkg05DerivedEffects04.owes (st.log ++ [a]) x = if x = e then r.td.isSome else Pkg05DerivedEffects04.owes st.log x) ∧
      (∀ x k m p, a ≠ .made x k m p) ∧ (∀ d r, a ≠ .eval d r)) : InvE st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
  have hmem : ∀ x, x ∈ st.log → x ∈ st'.log := by
    intro x hx; rcases hl with ⟨hl, _⟩ | ⟨a, hl, _⟩ <;> rw [hl]
    · exact hx
    · exact List.mem_append_left _ hx
  have ek : ∀ x, (st'.effs x).kind = (st.effs x).kind := by
    intro x; rw [he]; by_cases hx : x = e
    · subst hx; simpa using hk
    · rw [fset_ne _ _ hx]
  have em : ∀ x, (st'.effs x).maker = (st.effs x).maker := by
    intro x; rw [he]; by_cases hx : x = e
    · subst hx; simpa using hm
    · rw [fset_ne _ _ hx]
  have ed : ∀ x, (st'.effs x).dead = (st.effs x).dead := by
    intro x; rw [he]; by_cases hx : x = e
    · subst hx; simpa using hdd
    · rw [fset_ne _ _ hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hn, ed]; exact h1 x
  · intro x hx; rw [he] at hx ⊢; by_cases hxe : x = e
    · subst hxe; simp at hx ⊢; exact ht hx
    · rw [fset_ne _ _ hxe] at hx ⊢; exact h2 x hx
  · intro x; rw [he]; rcases hl with ⟨hl, h⟩ | ⟨a, hl, h, _⟩ <;> rw [hl]
    · rw [h3 x]; by_cases hxe : x = e
      · subst hxe; simp [h]
      · rw [fset_ne _ _ hxe]
    · rw [h]; by_cases hxe : x = e
      · subst hxe; simp
      · rw [fset_ne _ _ hxe, ite_eq_right hxe, h3 x]
  · intro x hx; rw [he] at hx ⊢; by_cases hxe : x = e
    · subst hxe; simp at hx ⊢; exact hp hx
    · rw [fset_ne _ _ hxe] at hx ⊢; exact h4 x hx
  · intro x hx; rw [he] at hx ⊢; by_cases hxe : x = e
    · subst hxe; simp at hx ⊢; exact hs hx
    · rw [fset_ne _ _ hxe] at hx ⊢; exact h5 x hx
  · intro x hx; have := hr x hx; rw [he, hn]; by_cases hxe : x = e
    · subst hxe; simpa using this
    · rw [ite_eq_right hxe] at this; rw [fset_ne _ _ hxe]; exact h6 x this
  · exact hru
  · intro d x; rw [ho, ek, em, hn]; exact h7 d x
  · intro x d; rw [ho, ek, em, ed, hn, hd]; exact h8 x d
  · intro x k m p hm'; rw [ek, em, hn]
    rcases hl with ⟨hl, _⟩ | ⟨a, hl, _, h, _⟩ <;> rw [hl] at hm'
    · exact h9 x k m p hm'
    · rcases List.mem_append.mp hm' with hm' | hm'
      · exact h9 x k m p hm'
      · exact absurd (List.mem_singleton.mp hm').symm (h x k m p)
  · intro x; rw [hn, ed]; exact fun a b => hmem _ (h10 x a b)
  · intro x; rw [hn, ed, ek]; exact fun a b c => (h11 x a b c).imp (hmem _) (hmem _)
  · rcases hl with ⟨hl, _⟩ | ⟨a, hl, _, _, h⟩ <;> rw [hl]
    · exact h12
    · exact h12.snoc (fun d r hx => absurd hx (h d r))

theorem InvE.setD {st st' : St V} (h : InvE st) (d : Nat) (r : DR V) (hd : st'.ders = fset st.ders d r)
    (hr : r.owned = (st.ders d).owned) (he : st'.effs = st.effs) (hn : st'.ne = st.ne) (hnd : st'.nd = st.nd)
    (hru : running st' = running st)
    (hl : st'.log = st.log ∨ ∃ e, st'.log = st.log ++ [e] ∧ (∀ x, Pkg05DerivedEffects04.owes (st.log ++ [e]) x = Pkg05DerivedEffects04.owes st.log x) ∧
      (∀ a k m p, e ≠ .made a k m p) ∧ (∀ d r, e ≠ .eval d r)) : InvE st' := by
  have ho : ∀ x, (st'.ders x).owned = (st.ders x).owned := by
    intro x; rw [hd]; by_cases hx : x = d
    · subst hx; simpa using hr
    · rw [fset_ne _ _ hx]
  exact h.of he hn (by omega) (fun x _ => ho x) (fun x e hm => by rwa [ho] at hm) hru hl

theorem mic_invE {st st' : St V} (m : Mic cf lv st st') (h : InvE st) : InvE st' := by
  cases m with
  | note e hp =>
    refine h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inr ⟨e, rfl, plain_owes hp _, ?_, ?_⟩) <;>
      (intros; rintro rfl; simp [plain] at hp)
  | setSrc i v =>
    refine h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inr ⟨_, rfl, ?_, ?_, ?_⟩)
    · intro x; rw [owes_snoc]
    · simp
    · simp
  | newSrc tr v =>
    exact invE_ownS (InvE.of (st' := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }) h rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inl rfl)) _ _
  | newDer tr fn ae =>
    refine invE_ownS (InvE.of (st' := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }) h rfl rfl (Nat.le_succ _) (fun d hd => ?_) (fun d e hm => ?_) rfl (.inl rfl)) _ _
    · show (fset st.ders st.nd _ d).owned = _
      rw [fset_ne _ _ (by omega)]
    · change e ∈ (fset st.ders st.nd _ d).owned at hm
      by_cases hd : d = st.nd
      · subst hd; simp at hm
      · rwa [fset_ne _ _ hd] at hm
  | newEff kind fn c _ =>
    obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
    have hmk : ∀ d, makerOf c st = some d → d < st.nd := by
      intro d; unfold makerOf; split
      · split
        · rename_i h; intro h'; cases h'; exact h
        · simp
      · simp
    have hown : ∀ d, (((newEff kind fn c st).ders d).owned) =
        if makerOf c st = some d ∧ kind ≠ .root then (st.ders d).owned ++ [st.ne] else (st.ders d).owned := by
      intro d; unfold newEff; simp only [St.emit]
      cases hm : makerOf c st with
      | none => simp
      | some d' =>
        by_cases hk : kind = .root
        · simp [hk]
        · by_cases hd : d = d'
          · subst hd; simp [hk]
          · simp [hk, fset_ne _ _ hd, Ne.symm hd]
    have hne : ∀ x, x ≠ st.ne → (newEff kind fn c st).effs x = st.effs x := fun x hx => fset_ne _ _ hx
    have hsame : (newEff kind fn c st).effs st.ne = { kind := kind, fn := fn, parent := c.ae, maker := makerOf c st, pending := true } := by
      simp [newEff, St.emit]
    have hN : (newEff kind fn c st).ne = st.ne + 1 := rfl
    have hL : (newEff kind fn c st).log = st.log ++ [.made st.ne kind (makerOf c st) c.ae] := rfl
    have hND : (newEff kind fn c st).nd = st.nd := rfl
    have hR : running (newEff kind fn c st) = running st := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hN] at hx; rw [hne x (by omega)]; exact h1 x (by omega)
    · intro x; by_cases hx : x = st.ne
      · subst hx; rw [hsame]; simp
      · rw [hne x hx]; exact h2 x
    · intro x; rw [hL, owes_snoc]; by_cases hx : x = st.ne
      · subst hx; rw [hsame, h3, h2 _ (h1 _ (Nat.le_refl _))]
      · rw [hne x hx]; exact h3 x
    · intro x; by_cases hx : x = st.ne
      · subst hx; rw [hsame]; simp
      · rw [hne x hx]; exact h4 x
    · intro x; by_cases hx : x = st.ne
      · subst hx; rw [hsame]; simp
      · rw [hne x hx]; exact h5 x
    · intro x hx; rw [hR] at hx; have := h6 x hx; rw [hne x (by omega), hN]; exact ⟨by omega, this.2⟩
    · exact hnd
    · intro d x hx; rw [hown] at hx; rw [hN]
      by_cases hc : makerOf c st = some d ∧ kind ≠ .root
      · rw [ite_eq_left hc] at hx
        rcases List.mem_append.mp hx with hx | hx
        · have := h7 d x hx; rw [hne x (by omega)]; exact ⟨this.1, this.2.1, by omega⟩
        · rw [List.mem_singleton] at hx; subst hx; rw [hsame]; exact ⟨hc.2, hc.1, by omega⟩
      · rw [ite_eq_right hc] at hx
        have := h7 d x hx; rw [hne x (by omega)]; exact ⟨this.1, this.2.1, by omega⟩
    · intro x d hx hm; rw [hN] at hx; rw [hND, hown]
      by_cases hxe : x = st.ne
      · subst hxe; rw [hsame] at hm ⊢; simp only at hm ⊢
        exact ⟨hmk d hm, fun hk _ => by rw [ite_eq_left ⟨hm, hk⟩]; simp⟩
      · rw [hne x hxe] at hm ⊢
        obtain ⟨a, b⟩ := h8 x d (by omega) hm
        refine ⟨a, fun hk hd => ?_⟩
        split
        · exact List.mem_append_left _ (b hk hd)
        · exact b hk hd
    · intro x k m p hm; rw [hL] at hm; rw [hN]
      rcases List.mem_append.mp hm with hm | hm
      · have := h9 x k m p hm; rw [hne x (by omega)]; exact ⟨by omega, this.2⟩
      · rw [List.mem_singleton] at hm; cases hm; rw [hsame]; exact ⟨by omega, rfl, rfl⟩
    · intro x hx hd; rw [hN] at hx; rw [hL]
      by_cases hxe : x = st.ne
      · subst hxe; rw [hsame] at hd; simp at hd
      · rw [hne x hxe] at hd; exact List.mem_append_left _ (h10 x (by omega) hd)
    · intro x hx hd hk; rw [hN] at hx; rw [hL]
      by_cases hxe : x = st.ne
      · subst hxe; rw [hsame] at hd; simp at hd
      · rw [hne x hxe] at hd hk
        exact (h11 x (by omega) hd hk).imp (List.mem_append_left _) (List.mem_append_left _)
    · rw [hL]; exact h12.snoc (fun d r hx => by cases hx)
  | attach p e _ =>
    unfold attach
    split
    · rename_i p
      refine h.setE p _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (h.deadTd p) (h.pend p) (h.susp p) (.inl ⟨rfl, rfl⟩)
      split
      · rename_i hx'; subst hx'; exact h.runs x hx
      · exact hx
    · exact h
  | track s =>
    unfold track
    split
    · exact h
    · rename_i F rest hr
      refine h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) ?_ (.inr ⟨_, rfl, ?_, ?_, ?_⟩)
      · simp [running, hr, St.emit, List.filterMap_cons]
      · intro x; rw [owes_snoc]
      · simp
      · simp
  | stamp s =>
    exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) (onTop_running (fun F => { F with acc := stamp F.acc s (some (st.curVer s)) }) (fun _ => rfl) st.runs) (.inl rfl)
  | beginD d ho =>
    obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
    have hmem : ∀ x, x ∈ st.log → x ∈ (beginD d st).log := fun x hx => List.mem_append_left _ hx
    refine ⟨h1, h2, ?_, h4, h5, h6, hnd, h7, h8, ?_, fun e a b => hmem _ (h10 e a b),
      fun e a b c => (h11 e a b c).imp (hmem _) (hmem _), ?_⟩
    · intro x; show owes (st.log ++ [_]) x = _; rw [owes_snoc]; exact h3 x
    · intro x k m p hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h9 x k m p hm
      · rw [List.mem_singleton] at hm; cases hm
    · refine OwnedGone.snoc h12 (fun d' r hx e k p hm hk => ?_)
      cases hx
      obtain ⟨a, b, c⟩ := h9 e k _ p hm
      have hd : (st.effs e).dead = true := by
        cases hd : (st.effs e).dead with
        | true => rfl
        | false => have := (h8 e d a c).2 (by rw [b]; exact hk) hd; rw [ho] at this; cases this
      exact ⟨h10 e a hd, by rw [h3, h2 e hd]; rfl⟩
  | beginE e hm hd ht =>
    have hlt : e < st.ne := by
      apply Nat.lt_of_not_le; intro hle; rw [h.fresh e hle] at hd; cases hd
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) ?_ (fun _ => ht) (fun hp => by cases hp) (fun hp => by cases hp)
      (.inr ⟨_, rfl, ?_, ?_, ?_⟩)
    · rw [running_cons { id := st.nr, rx := .eff e } st.runs _ rfl] at hx
      split
      · exact ⟨hlt, rfl, rfl, ht⟩
      · rename_i hne; rcases List.mem_append.mp hx with hx | hx
        · exact absurd (by simpa [Rx.eff?] using hx) hne
        · exact hx
    · rw [running_cons { id := st.nr, rx := .eff e } st.runs _ rfl]
      refine List.nodup_cons.mpr ⟨fun hr => ?_, h.nodup⟩
      have hr' : e ∈ running st := hr
      rcases hm with hm | ⟨hm, _⟩ | ⟨_, _, hm, _⟩
      · rw [(h.runs e hr').2.1] at hm; cases hm
      · rw [(h.runs e hr').2.2.1] at hm; cases hm
      · unfold running at hr'; rw [hm] at hr'; cases hr'
    · intro x; rw [owes_snoc]; show owes st.log x = _; split
      · rename_i hx; subst hx; exact h.owes x
      · rfl
    · simp
    · simp
  | commitE e F rest hr hx _ =>
    unfold commitE
    split
    · exact h
    have hrun : ∀ r, running ({ st with runs := onTop (fun F => { F with done := true }) st.runs }.setE e r) = running st :=
      fun _ => onTop_running (fun F => { F with done := true }) (fun _ => rfl) _
    · refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) (by rw [hrun]; exact h.nodup) (h.deadTd e) (h.pend e) (h.susp e) (.inl ⟨rfl, rfl⟩)
      have hm : x ∈ running st := by rw [← hrun]; exact hx
      split
      · rename_i hx'; subst hx'; exact h.runs x hm
      · exact hm
  | commitD d F rest hr hx => exact h.setD d _ rfl rfl rfl rfl rfl rfl (.inl rfl)
  | popRun =>
    have hsub : (running (popRun st)).Sublist (running st) := (List.tail_sublist _).filterMap _
    obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
    exact ⟨h1, h2, h3, h4, h5, fun e he => h6 e (hsub.subset he), hnd.sublist hsub, h7, h8, h9, h10, h11, h12⟩
  | setVal d r _ =>
    unfold setVal; split
    · exact h
    · exact h.setD d _ rfl rfl rfl rfl rfl rfl (.inl rfl)
  | addReact rx s =>
    unfold addReact; split
    · exact h
    · split
      · exact h
      · exact h.setD _ _ rfl rfl rfl rfl rfl rfl (.inl rfl)
  | delReact rx k => exact h.setD _ _ rfl rfl rfl rfl rfl rfl (.inl rfl)
  | disconnect k =>
    exact h.setD _ _ rfl rfl rfl rfl rfl rfl (.inr ⟨_, rfl, fun x => by rw [owes_snoc], by simp, by simp⟩)
  | connect k =>
    exact h.setD _ _ rfl rfl rfl rfl rfl rfl (.inr ⟨_, rfl, fun x => by rw [owes_snoc], by simp, by simp⟩)
  | beginRec d =>
    exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl
      (.inr ⟨_, rfl, fun x => by rw [owes_snoc], by simp, by simp⟩)
  | endRec => exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inl rfl)
  | takeTd e _ ht =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (fun _ => rfl) (fun hp => ⟨rfl, (h.pend e hp).2⟩) (fun _ => rfl)
      (.inr ⟨_, rfl, ?_, by simp, by simp⟩)
    · split
      · rename_i hx'; subst hx'; have := h.runs x hx; exact ⟨this.1, this.2.1, this.2.2.1, rfl⟩
      · exact hx
    · intro x; rw [owes_snoc]; by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
  | takeTdDead e ht _ =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (fun _ => rfl) (fun hp => ⟨rfl, (h.pend e hp).2⟩) (fun _ => rfl)
      (.inr ⟨_, rfl, ?_, by simp, by simp⟩)
    · split
      · rename_i hx'; subst hx'; have := h.runs x hx; exact ⟨this.1, this.2.1, this.2.2.1, rfl⟩
      · exact hx
    · intro x; rw [owes_snoc]; by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
  | setTd e F rest p hr hx hd =>
    have hc : running st = e :: running (popRun st) := by
      rw [running_cons F rest st hr, hx]; simp [Rx.eff?, running, popRun, hr]
    have he := h.runs e (by rw [hc]; exact List.mem_cons_self)
    have hn := h.nodup
    rw [hc] at hn
    have hn := List.nodup_cons.mp hn
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) hn.2 (fun hd' => ?_) (fun hp' => ?_) (fun hs' => ?_)
      (.inr ⟨_, rfl, ?_, by simp, by simp⟩)
    · split
      · rename_i hx'; subst hx'; exact absurd hx hn.1
      · rw [hc]; exact List.mem_cons_of_mem _ hx
    · rw [show (st.effs e).dead = true from hd'] at hd; cases hd
    · rw [show (st.effs e).pending = true from hp'] at he; cases he.2.1
    · rw [show (st.effs e).susp = true from hs'] at he; cases he.2.2.1
    · intro x; rw [owes_snoc]; by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
  | endDead e F rest hr hx hd =>
    have hsub : (running (popRun st)).Sublist (running st) := (List.tail_sublist _).filterMap _
    obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
    have hmem : ∀ x, x ∈ st.log → x ∈ (endDead e F.id st).log := fun x hx => by simp [endDead, popRun, St.emit, hx]
    refine ⟨h1, h2, ?_, h4, h5, fun x hx => h6 x (hsub.subset hx), hnd.sublist hsub, h7, h8, ?_, fun e a b => hmem _ (h10 e a b),
      fun e a b c => (h11 e a b c).imp (hmem _) (hmem _), ?_⟩
    · intro x; show owes ((st.log ++ [_]) ++ [_]) x = (st.effs x).td.isSome; rw [owes_snoc, owes_snoc]
      by_cases hx : x = e
      · subst hx; simp [h2 x hd]
      · simp [Ne.symm hx, h3]
    · intro x k m p hm; simp [endDead, popRun, St.emit] at hm; exact h9 x k m p hm
    · exact (h12.snoc (fun d r hx => by cases hx)).snoc (fun d r hx => by cases hx)
  | suspE e ht =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (fun _ => rfl) (fun hp => by cases hp) (fun _ => rfl)
      (.inr ⟨_, rfl, ?_, by simp, by simp⟩)
    · split
      · rename_i hx'; subst hx'; have := h.runs x hx; rw [this.2.2.2] at ht; cases ht
      · exact hx
    · intro x; rw [owes_snoc]; by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Ne.symm hx]
  | clearKids e =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (h.deadTd e) (h.pend e) (h.susp e) (.inl ⟨rfl, rfl⟩)
    split
    · rename_i hx'; subst hx'; exact h.runs x hx
    · exact hx
  | detach e =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (h.deadTd e) (h.pend e) (h.susp e) (.inl ⟨rfl, rfl⟩)
    split
    · rename_i hx'; subst hx'; exact h.runs x hx
    · exact hx
  | clearDeps e _ =>
    refine h.setE e _ rfl rfl rfl rfl rfl rfl rfl (fun x hx => ?_) h.nodup (h.deadTd e) (h.pend e) (h.susp e) (.inl ⟨rfl, rfl⟩)
    split
    · rename_i hx'; subst hx'; exact h.runs x hx
    · exact hx
  | markDead e ht _ hr =>
    unfold markDead
    split
    · exact h
    · rename_i hdf
      simp only [Bool.not_eq_true] at hdf
      have hlt : e < st.ne := by
        apply Nat.lt_of_not_le; intro hle; rw [h.fresh e hle] at hdf; cases hdf
      obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
      have hmem : ∀ x, x ∈ st.log → x ∈ st.log ++ [Ev.dead e] := fun x hx => List.mem_append_left _ hx
      have hne : ∀ x, x ≠ e → ∀ r, fset st.effs e r x = st.effs x := fun x hx r => fset_ne _ _ hx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [St.emit, St.setE]
      · intro x hx; rw [hne x (by omega)]; exact h1 x hx
      · intro x; by_cases hx : x = e
        · subst hx; simp
        · rw [hne x hx]; exact h2 x
      · intro x; rw [owes_snoc]; by_cases hx : x = e
        · subst hx; simp [h3, ht]
        · rw [hne x hx]; exact h3 x
      · intro x; by_cases hx : x = e
        · subst hx; rw [fset_same]; exact fun hp => ⟨rfl, (h4 x hp).2⟩
        · rw [hne x hx]; exact h4 x
      · intro x; by_cases hx : x = e
        · subst hx; simp
        · rw [hne x hx]; exact h5 x
      · intro x hr'; have := h6 x hr'; by_cases hx : x = e
        · subst hx; rw [fset_same]; exact ⟨this.1, this.2.1, this.2.2.1, rfl⟩
        · rw [hne x hx]; exact this
      · exact hnd
      · intro d x hm; have := h7 d x hm; by_cases hx : x = e
        · subst hx; simpa using this
        · rw [hne x hx]; exact this
      · intro x d hlt' hm; by_cases hx : x = e
        · subst hx; simp only [fset_same] at hm ⊢; exact ⟨(h8 x d hlt' hm).1, fun _ hd => by simp at hd⟩
        · rw [hne x hx] at hm ⊢; exact h8 x d hlt' hm
      · intro x k m p hm
        rcases List.mem_append.mp hm with hm | hm
        · have := h9 x k m p hm; by_cases hx : x = e
          · subst hx; simpa using this
          · rw [hne x hx]; exact this
        · rw [List.mem_singleton] at hm; cases hm
      · intro x hlt' hd; by_cases hx : x = e
        · subst hx; simp
        · rw [hne x hx] at hd; exact hmem _ (h10 x hlt' hd)
      · intro x hlt' hd hk; by_cases hx : x = e
        · subst hx; simp only [fset_same] at hk; exact (hr hk hdf).imp (hmem _) (hmem _)
        · rw [hne x hx] at hd hk; exact (h11 x hlt' hd hk).imp (hmem _) (hmem _)
      · exact h12.snoc (fun d r hx => by cases hx)
  | popOwned d e hd =>
    obtain ⟨h1, h2, h3, h4, h5, h6, hnd, h7, h8, h9, h10, h11, h12⟩ := h
    have ho : ∀ x, ((popOwned d e st).ders x).owned = if x = d then (st.ders d).owned.filter (fun y => decide (y ≠ e)) else (st.ders x).owned := by
      intro x; unfold popOwned St.setD; by_cases hx : x = d
      · subst hx; simp
      · simp [hx, fset_ne]
    refine ⟨h1, h2, h3, h4, h5, h6, hnd, ?_, ?_, h9, h10, h11, h12⟩
    · intro x y; rw [ho]; split
      · rename_i hx; subst hx; intro hm; exact h7 x y (List.mem_filter.mp hm).1
      · exact h7 x y
    · intro y x hlt hm
      refine ⟨(h8 y x hlt hm).1, fun hk hd' => ?_⟩
      have := (h8 y x hlt hm).2 hk hd'
      rw [ho]; split
      · rename_i hx; subst hx
        refine List.mem_filter.mpr ⟨this, ?_⟩
        simp only [decide_eq_true_eq]; rintro rfl
        rw [show (st.effs y).dead = false from hd'] at hd; cases hd
      · exact this
  | beginRound _ => exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inl rfl)
  | endTrav _ => exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inl rfl)
  | reach e _ => exact h.of rfl rfl (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ h => h) rfl (.inl rfl)

end SvelteReactivity.Pkg05DerivedEffects04
