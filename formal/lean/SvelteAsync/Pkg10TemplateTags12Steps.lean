/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: every event keeps the invariant (`step_inv`), so it holds in every
  state that any events in any order reach (`reach_inv`).
-/
import SvelteAsync.Pkg10TemplateTags12Inv

namespace SvelteAsync.Pkg10TemplateTags12

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {V : Type} [DecidableEq V]

theorem acts_nil (w : W V) (o : Who) : w.acts o [] = w := by simp [W.acts]

theorem ctxs_eq {w : W V} {i : Nat} {I : Inst V} (h : w.insts i = some I) (ha : w.amb = some i) : w.ctxs = some I.map := by
  simp [W.ctxs, ha, h]

/-- A synchronous part of the evaluation of a derived in its context: the derived is right afterwards. -/
theorem derOk_after {w : W V} {D : Der V} {as : List (Act V)} {c : Ini V} {I : Inst V} (ho : D.own = D.inst)
    (hI : w.insts D.inst = some I) (hp : Path D.code as (.at c)) (hc : CtxOk I.map as)
    (hn : ∀ a ∈ as, Current w D.inst a) (hx : D.idx ≤ I.binds.length)
    (hb : ∀ y, w.bindVal D.inst y = none → I.binds.length ≤ y) :
    DerOk w (D.after as (exec w.src (w.bindVal D.inst) (some I.map) c)) := by
  have h := exec_spec w.src (w.bindVal D.inst) (some I.map) D.code c as hp
  have hcur : ∀ a ∈ as ++ (exec w.src (w.bindVal D.inst) (some I.map) c).1, Current w D.inst a := by
    intro a ha
    rcases List.mem_append.1 ha with q | q
    · exact hn a q
    · have := h.1 a q
      cases a <;> first | exact this | trivial
  have hctx := hc.append (CtxOk.holds h.1)
  generalize hr : exec w.src (w.bindVal D.inst) (some I.map) c = r at *
  obtain ⟨bs, e⟩ := r
  cases e with
  | ret v => exact ⟨ho, ⟨I, hI, hctx, hx⟩, ⟨h.2, rfl⟩, hcur⟩
  | wait q k => exact ⟨ho, ⟨I, hI, hctx, hx⟩, h.2, hcur⟩
  | fail e => exact ⟨ho, ⟨I, hI, hctx, hx⟩, h.2.elim
    (fun ⟨q, y, k, m1, m2⟩ => ⟨q, y, k, m1, Nat.le_trans hx (hb y m2)⟩) (fun q => by cases q.2), hcur⟩

theorem der_after_eq (D : Der V) (as : List (Act V)) (r : List (Act V) × End V) :
    (D.after as r).own = D.own ∧ (D.after as r).inst = D.inst ∧ ((D.after as r).code = D.code ∧ (D.after as r).idx = D.idx) := by
  obtain ⟨bs, e⟩ := r; cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem getElem?_drop_cons {A : Type} {l : List A} {x : Nat} {a : A} {t : List A} (h : a :: t = l.drop x) :
    l[x]? = some a ∧ t = l.drop (x + 1) := by
  constructor
  · have := congrArg (·[0]?) h
    simpa using this.symm
  · have := congrArg List.tail h
    simpa using this

/-- The evaluation of the declarators of an instance in its context keeps the invariant. -/
theorem go_inv {i : Nat} : ∀ (ds : List (Decl V)) (x : Nat) (w : W V) (I : Inst V), Inv (some i) w → w.insts i = some I →
    x = I.binds.length → ds = I.decls.drop x → w.amb = some i → Inv none (go i x ds w)
  | [], x, w, I, h, hI, hx, hd, ha => by
    unfold go
    have ok := h.insts i I hI
    rw [← acts_nil w (.der 0)]
    refine inv_stop h (fun i' hne => by simp [Ne.symm hne]) hI (fun i' x e => by cases e) ⟨?_, ?_⟩
    · have h1 : I.decls.length ≤ x := List.drop_eq_nil_iff.1 hd.symm
      have h2 : I.binds.length ≤ I.decls.length := by
        rcases Nat.lt_or_ge I.decls.length I.binds.length with q | q
        · obtain ⟨d, e, _⟩ := ok.binds _ _ (List.getElem?_eq_getElem q)
          rw [List.getElem?_eq_none (Nat.le_refl _)] at e; cases e
        · exact q
      omega
    · rw [acts_nil]; exact ok.idle (by simp)
  | .plain c :: ds, x, w, I, h, hI, hx, hd, ha => by
    have ok := h.insts i I hI
    have idle := ok.idle (by simp)
    obtain ⟨hd1, hd2⟩ := getElem?_drop_cons hd
    have hs := exec_spec w.src (w.bindVal i) (some I.map) c c [] .nil
    have hp : ∀ bs, proj (.ini i I.binds.length) (w.acts (.ini i x) (.begin :: bs)).log = .begin :: bs := fun bs => by
      rw [proj_acts, idle, hx]; simp
    have hown : ∀ i' x', Who.ini i x = .ini i' x' → i' = i ∧ x' = I.binds.length := fun i' x' e => by
      cases e; exact ⟨rfl, hx⟩
    unfold go
    simp only [W.exec, ctxs_eq hI ha]
    generalize exec w.src (w.bindVal i) (some I.map) c = r at *
    obtain ⟨bs, e⟩ := r
    have hctx : CtxOk I.map bs := CtxOk.holds hs.1
    cases e with
    | ret v =>
      refine go_inv ds (x + 1) _ { I with binds := I.binds ++ [.val v], dom := I.dom ++ [v] }
        (inv_bindNext h (fun _ _ => rfl) hI hown ⟨.plain c, by rw [← hx]; exact hd1, ?_, bs, hp bs, hs.2, hctx⟩) ?_ ?_ hd2 ha
      · simp [← ok.dom]
      · simp [W.bindNext, upd_get, W.acts, hI]
      · simp [hx]
    | wait q k =>
      exact inv_stop h (fun i' hne => by simp [Ne.symm hne]) hI hown
        ⟨ha, c, bs, by rw [← hx]; exact hd1, hp bs, hs.2, hctx⟩
    | fail e =>
      refine inv_stop h (fun i' hne => by simp [Ne.symm hne]) hI hown ⟨hs.2.elim (·.1) (fun q => by cases q.2),
        hs.2.elim (fun ⟨_, y, k, m1, m2⟩ => ⟨.plain c, bs, by rw [← hx]; exact hd1, y, k, m1, bindVal_none h hI m2⟩)
          (fun q => by cases q.2), .inr ⟨bs, hp bs, ?_, hctx⟩⟩
      exact fun hm => hs.1 _ hm
  | .derived c :: ds, x, w, I, h, hI, hx, hd, ha => by
    have ok := h.insts i I hI
    have idle := ok.idle (by simp)
    obtain ⟨hd1, hd2⟩ := getElem?_drop_cons hd
    have hD := derOk_after (w := w) (D := ⟨i, i, x, c, [], .ready, none⟩) (as := []) (c := c) rfl hI .nil
      (fun _ _ h => by cases h) (fun _ h => by cases h) (Nat.le_of_eq hx) (fun y hy => bindVal_none h hI hy)
    unfold go
    simp only [ha, W.exec, ctxs_eq hI ha]
    simp only at hD
    generalize exec w.src (w.bindVal i) (some I.map) c = r at *
    have h1 : Inv (some i) ((w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r)) :=
      inv_putD h rfl rfl rfl rfl rfl (fun a => rfl) ⟨Nat.le_succ _, Nat.lt_succ_self _⟩
        (fun D0 h0 => by rw [h.nd _ (Nat.le_refl _)] at h0; cases h0) hD
    have hself : ((w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r)).ders w.nd =
        some (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r) := by simp [W.newD, W.acts]
    have hI1 : ((w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r)).insts i = some I := hI
    have hidle : proj (.ini i I.binds.length)
        ((w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r)).log = [] := by
      show proj _ (w.acts _ _).log = _
      rw [proj_acts, idle]; simp
    have ha1 : ((w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r)).amb = some i := ha
    generalize (w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] r) = w1 at *
    obtain ⟨bs, e⟩ := r
    cases e with
    | ret v =>
      have h2 := inv_bindNext (b := .der w.nd) (v := v) (o := .der 0) (as := []) h1 (fun _ _ => rfl) hI1
        (fun _ _ e => by cases e) ⟨.derived c, by rw [← hx]; exact hd1, by rw [acts_nil]; exact hidle, _, v, hself, rfl, rfl, ⟨rfl, hx⟩, rfl, by simp [← ok.dom]⟩
      rw [acts_nil] at h2
      refine go_inv ds (x + 1) _ { I with binds := I.binds ++ [.der w.nd], dom := I.dom ++ [v] } h2 ?_ ?_ hd2 ha1
      · simp [W.bindNext, upd_get, hI1]
      · simp [hx]
    | wait q k =>
      simp only
      rw [← acts_nil w1 (.der 0)]
      refine inv_stop h1 (fun i' hne => by simp [Ne.symm hne]) hI1 (fun _ _ e => by cases e) ⟨?_, ?_⟩
      · rfl
      · rw [acts_nil]; exact ⟨hidle, c, _, by rw [← hx]; exact hd1, hself, rfl, rfl, rfl, hx⟩
    | fail e =>
      simp only
      rw [← acts_nil w1 (.der 0)]
      refine inv_stop h1 (fun i' hne => by simp [Ne.symm hne]) hI1 (fun _ _ e => by cases e) ⟨?_, ?_, .inl ?_⟩
      · exact hD.stage.1
      · exact ⟨.derived c, _, by rw [← hx]; exact hd1, by rw [← hx]; exact hD.stage.2⟩
      · rw [acts_nil]; exact hidle

/-- The derived has to be evaluated again. -/
def Der.reset (D : Der V) : Der V := { D with acts := [], stage := .ready }

theorem invalidate_get {w : W V} {p : Der V → Act V → Bool} {j : Nat} {D' : Der V}
    (h : (w.invalidate p).ders j = some D') : ∃ D, w.ders j = some D ∧
      ((D' = D ∧ ∀ a ∈ D.acts, p D a = false) ∨ (D' = D.reset ∧ ∃ a ∈ D.acts, p D a = true)) := by
  simp only [W.invalidate, Option.map_eq_some_iff] at h
  obtain ⟨D, h1, h2⟩ := h
  refine ⟨D, h1, ?_⟩
  split at h2
  · next q => exact .inr ⟨h2.symm, by simpa [Der.reads, List.any_eq_true] using q⟩
  · next q => exact .inl ⟨h2.symm, by simpa [Der.reads] using q⟩

theorem invalidate_same {w : W V} {p : Der V → Act V → Bool} {j : Nat} {D : Der V} (h : w.ders j = some D) :
    ∃ D', (w.invalidate p).ders j = some D' ∧ D'.own = D.own ∧ D'.inst = D.inst ∧ (D'.code = D.code ∧ D'.idx = D.idx) ∧
      D'.val = D.val := by
  simp only [W.invalidate, h, Option.map_some]
  split <;> exact ⟨_, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

theorem DerOk.reset {w w' : W V} {D : Der V} (h : DerOk w D)
    (hi : ∀ I, w.insts D.inst = some I → ∃ I', w'.insts D.inst = some I' ∧ I'.map = I.map ∧
      I.binds.length ≤ I'.binds.length) : DerOk w' D.reset :=
  ⟨h.own, by
    obtain ⟨I, h1, _, h3⟩ := h.inst
    obtain ⟨I', k1, _, k3⟩ := hi I h1
    exact ⟨I', k1, fun _ _ q => (by cases q), Nat.le_trans h3 k3⟩, rfl, fun _ q => by cases q⟩

/-- A state variable changes. -/
theorem inv_write {b : Option Nat} {w : W V} (h : Inv b w) (s : Nat) (v : V) : Inv b
    (W.invalidate { w with src := fun a => if a = s then v else w.src a } fun _ a => match a with
        | .sig i _ => i = s
        | _ => false) := by
  refine ⟨fun i I hI => (h.insts i I hI).mono (fun _ => rfl) (fun j D hj => invalidate_same hj), fun j D' hj => ?_, h.ni,
    fun j hj => by simp [W.invalidate, h.nd j hj], h.none⟩
  obtain ⟨D, h1, ⟨rfl, h2⟩ | ⟨rfl, _⟩⟩ := invalidate_get hj
  · refine (h.ders j _ h1).mono (fun I hI => ⟨I, hI, rfl, Nat.le_refl _⟩) (fun a ha hc => ?_)
    cases a with
    | sig i u =>
      have := h2 _ ha
      simp only [decide_eq_false_iff_not] at this
      show (if i = s then v else w.src i) = u
      rw [ite_eq_right this]; exact hc
    | var x u =>
      refine bindVal_mono hc (fun I b m1 m2 => ⟨I, m1, m2⟩) (fun j D m1 m2 => ?_)
      obtain ⟨D', k1, _, _, _, k5⟩ := invalidate_same (w := { w with src := fun a => if a = s then v else w.src a })
        (p := fun _ a => match a with | .sig i _ => i = s | _ => false) m1
      exact ⟨D', k1, k5.trans m2⟩
    | _ => exact hc
  · exact (h.ders j D h1).reset (fun I hI => ⟨I, hI, rfl, Nat.le_refl _⟩)

/-- A derived has a new value: the texts that show it change with it. -/
theorem inv_deliver {b : Option Nat} {w : W V} {j : Nat} {D0 D : Der V} {as : List (Act V)} {v : V} (h : Inv b w)
    (h0 : w.ders j = some D0) (hs : D.own = D0.own ∧ D.inst = D0.inst ∧ (D.code = D0.code ∧ D.idx = D0.idx)) (hv : D.val = some v)
    (hD : DerOk w D) : Inv b (((w.acts (.der j) as).putD j D).deliver j v) := by
  have hp : ∀ i x, proj (.ini i x) (w.acts (.der j) as).log = proj (.ini i x) w.log := fun i x => by
    rw [proj_acts, ite_eq_right (by simp)]; simp
  have hsame : ∀ a D1, w.ders a = some D1 → ∃ D', (((w.acts (.der j) as).putD j D).deliver j v).ders a = some D' ∧
      D'.own = D1.own ∧ D'.inst = D1.inst ∧ (D'.code = D1.code ∧ D'.idx = D1.idx) ∧ D'.val = if a = j then some v else D1.val := by
    intro a D1 h1
    by_cases e : a = j
    · subst e
      rw [h0] at h1; cases h1
      obtain ⟨D', k1, k2, k3, k4, k5⟩ := invalidate_same (j := a) (D := D) (p := ((w.acts (.der a) as).putD a D).readsDer a)
        (w := ((w.acts (.der a) as).putD a D).texts a v) (by simp [W.putD, W.texts])
      exact ⟨D', k1, k2.trans hs.1, k3.trans hs.2.1, tr2 k4 hs.2.2, by rw [ite_eq_left rfl]; exact k5.trans hv⟩
    · obtain ⟨D', k1, k2, k3, k4, k5⟩ := invalidate_same (j := a) (D := D1) (p := ((w.acts (.der j) as).putD j D).readsDer j)
        (w := ((w.acts (.der j) as).putD j D).texts j v) (by simpa [W.putD, W.texts, W.acts, e] using h1)
      exact ⟨D', k1, k2, k3, k4, by rw [ite_eq_right e]; exact k5⟩
  have hinst : ∀ i I, w.insts i = some I → ∃ I', (((w.acts (.der j) as).putD j D).deliver j v).insts i = some I' ∧
      I'.map = I.map ∧ I'.binds = I.binds := fun i I hI => by
    exact ⟨_, congrArg (Option.map _) hI, rfl, rfl⟩
  refine ⟨fun i I' hI' => ?_, fun a D' hj => ?_, fun i hi => ?_, fun a ha => ?_, fun i hi x => ?_⟩
  · obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.1 (show (w.insts i).map _ = some I' from hI')
    have ok := h.insts i I hI
    refine ⟨by simp [ok.dom], fun x b' hb => ?_, fun hb => ?_, fun hb => (hp i _).trans (ok.idle hb),
      fun x hx => (hp i x).trans (ok.later x hx)⟩
    · obtain ⟨d, h1, h2⟩ := ok.binds x b' hb
      refine ⟨d, h1, ?_⟩
      have hb : I.binds[x]? = some b' := hb
      rcases d with _ | c <;> rcases b' with _ | j'
      · obtain ⟨m0, bs, m1, m2⟩ := h2
        exact ⟨by simp [List.getElem?_zipWith, hb, m0], bs, (hp i x).trans m1, m2⟩
      · exact h2
      · exact h2
      · obtain ⟨m0, D1, u, m1, m2, m3, m4, m5, m6⟩ := h2
        obtain ⟨D', k1, k2, k3, k4, k5⟩ := hsame _ _ m1
        refine ⟨(hp i x).trans m0, D', if j' = j then v else u, k1, k2.trans m2, k3.trans m3, tr2 k4 m4, ?_, ?_⟩
        · rw [k5]; split
          · rfl
          · exact m5
        · simp [List.getElem?_zipWith, hb, m6]
    · have hc := ok.cur hb
      cases hcur : I.cur with
      | wait q k s =>
        rw [hcur] at hc
        obtain ⟨m1, c, bs, m2, m3, m4⟩ := hc
        exact ⟨m1, c, bs, m2, (hp i _).trans m3, m4⟩
      | waitD a s =>
        rw [hcur] at hc
        obtain ⟨m1, m2, c, D1, m3, m4, m5, m6, m7⟩ := hc
        obtain ⟨D', k1, k2, k3, k4, k5⟩ := hsame _ _ m4
        exact ⟨m1, (hp i _).trans m2, c, D', m3, k1, k2.trans m5, k3.trans m6, tr2 k4 m7⟩
      | fin => rw [hcur] at hc; exact ⟨hc.1, (hp i _).trans hc.2⟩
      | stop => rw [hcur] at hc; exact ⟨hc.1, (hp i _).trans hc.2⟩
      | fail e =>
        rw [hcur] at hc
        refine ⟨hc.1, hc.2.1, hc.2.2.elim (fun m => .inl ((hp i _).trans m)) (fun ⟨bs, m, n⟩ => .inr ⟨bs, (hp i _).trans m, n⟩)⟩
  · have hi : ∀ i I, w.insts i = some I → ∃ I', (((w.acts (.der j) as).putD j D).deliver j v).insts i = some I' ∧
      I'.map = I.map ∧ I.binds.length ≤ I'.binds.length := fun i I hI =>
        let ⟨I', a, b, c⟩ := hinst i I hI; ⟨I', a, b, by rw [c]; exact Nat.le_refl _⟩
    obtain ⟨D1, h1, h2⟩ := invalidate_get hj
    have ok : DerOk w D1 := by
      have h1 : (if a = j then some D else w.ders a) = some D1 := h1
      split at h1
      · cases h1; exact hD
      · exact h.ders a D1 h1
    obtain ⟨rfl, h2⟩ | ⟨rfl, _⟩ := h2
    · refine ok.mono (hi _) (fun a ha hc => ?_)
      cases a with
      | var x u =>
        obtain ⟨I, b', n1, n2, n3⟩ := bindVal_iff.1 hc
        obtain ⟨I', k1, _, k3⟩ := hinst _ _ n1
        refine bindVal_iff.2 ⟨I', b', k1, by rw [k3]; exact n2, ?_⟩
        cases b' with
        | val _ => exact n3
        | der a' =>
          obtain ⟨D2, l1, l2⟩ := n3
          obtain ⟨D3, k1, _, _, _, k5⟩ := hsame _ _ l1
          have := h2 _ ha
          have hne : a' ≠ j := by
            simpa [W.readsDer, W.putD, W.acts, n1, n2] using this
          exact ⟨D3, k1, by rw [k5, ite_eq_right hne]; exact l2⟩
      | _ => exact hc
    · exact ok.reset (hi _)
  · show (w.insts i).map _ = _
    rw [h.ni i hi]; rfl
  · have : a ≠ j := fun e => by rw [e, ] at ha; rw [h.nd j ha] at h0; cases h0
    show ((if a = j then some D else w.ders a)).map _ = _
    rw [ite_eq_right this, h.nd a ha]; rfl
  · have hi : (w.insts i).map _ = none := hi
    exact (hp i x).trans (h.none i (Option.map_eq_none_iff.1 hi) x)

/-- A synchronous part of the evaluation of a derived. -/
theorem runD_inv {b : Option Nat} {w : W V} {j : Nat} {D : Der V} {as : List (Act V)} {a : Act V} {c : Ini V} (h : Inv b w)
    (hj : w.ders j = some D) (hp : Path D.code as (.at c)) (hc : ∀ I, w.insts D.inst = some I → CtxOk I.map as)
    (hn : ∀ a ∈ as, Current w D.inst a) : Inv b (runD j D as a c w) := by
  have ok := h.ders j D hj
  obtain ⟨I, hI, _, hx⟩ := ok.inst
  have hD := derOk_after ok.own hI hp (hc I hI) hn hx (fun y hy => bindVal_none h hI hy)
  have hG : (w.enter (some D.own)).ctxs = some I.map := ctxs_eq (i := D.own) (by rw [ok.own]; exact hI) rfl
  have hr : (w.enter (some D.own)).exec D.inst c = exec w.src (w.bindVal D.inst) (some I.map) c := by
    unfold W.exec; rw [hG]; rfl
  unfold runD
  simp only [hr]
  generalize exec w.src (w.bindVal D.inst) (some I.map) c = r at *
  have hs := der_after_eq D as r
  have hjn : j < w.nd := Nat.lt_of_not_le fun q => by rw [h.nd j q] at hj; cases hj
  have put : (D.after as r).val = D.val → Inv b ((w.acts (.der j) (a :: r.1)).putD j (D.after as r)) := fun hv =>
    inv_putD h rfl rfl rfl rfl rfl (fun _ => rfl) ⟨Nat.le_refl _, hjn⟩
      (fun D0 h0 => by rw [hj] at h0; cases h0; exact ⟨hs.1, hs.2.1, hs.2.2, hv⟩) hD
  obtain ⟨bs, e⟩ := r
  cases e with
  | ret v =>
    simp only
    split
    · next q => exact put q.symm
    · exact inv_deliver h hj hs rfl hD
  | wait q k => exact put rfl
  | fail e => exact put rfl

theorem resumeD_inv {w : W V} (h : Inv none w) (j : Nat) : Inv none (resumeD j w) := by
  unfold resumeD
  split
  · exact h
  · next D hj =>
    have ok := h.ders j D hj
    split
    · split
      · exact inv_enter (runD_inv h hj .nil (fun _ _ _ _ q => by cases q) (fun _ q => by cases q)) _
      · next q k hst =>
        split
        · next v hv =>
          have hs := ok.stage
          rw [hst] at hs
          obtain ⟨I, hI, hctx, _⟩ := ok.inst
          refine inv_enter (runD_inv h hj (Path.got v hs) (fun I' hI' => ?_) (fun a ha => ?_)) _
          · rw [hI] at hI'; cases hI'
            exact hctx.append (fun _ _ q => by simp at q)
          · rcases List.mem_append.1 ha with q | q
            · exact ok.now a q
            · simp only [List.mem_singleton] at q; subst q; exact hv
        · exact h
      · exact h
    · exact h

/-- The following declarators of an instance, or the end of an instance that is destroyed. -/
theorem cont_inv {i : Nat} {w : W V} {I I' : Inst V} (h : Inv (some i) w) (hI : w.insts i = some I') (hx : I.binds.length + 1 = I'.binds.length)
    (hd : I.rest = I'.decls.drop (I.binds.length + 1)) (hl : I'.alive = I.alive) (ha : w.amb = some i) : Inv none (cont i I w) := by
  unfold cont
  split
  · exact go_inv _ _ _ I' h hI hx hd ha
  · next q =>
    rw [← acts_nil w (.der 0)]
    refine inv_stop h (fun i' hne => by simp [Ne.symm hne]) hI (fun i' x e => by cases e) ⟨by rw [hl]; simpa using q, ?_⟩
    rw [acts_nil]; exact (h.insts i I' hI).idle (by simp)

theorem resume_inv {w : W V} (h : Inv none w) (i : Nat) : Inv none (resume i w) := by
  unfold resume
  split
  · exact h
  · next I hI =>
    have ok := h.insts i I hI
    have hc := ok.cur (by simp)
    split
    · next q k saved hcur =>
      rw [hcur] at hc
      obtain ⟨rfl, c, as, h1, h2, h3, h4⟩ := hc
      split
      · exact h
      · next v hv =>
        have h' := inv_enter h (some i)
        have hI' : (w.enter (some i)).insts i = some I := hI
        have hs := exec_spec w.src (w.bindVal i) (some I.map) c (k v) _ (h3.got v)
        have hG : (w.enter (some i)).ctxs = some I.map := ctxs_eq hI' rfl
        have hr : (w.enter (some i)).exec i (k v) = exec w.src (w.bindVal i) (some I.map) (k v) := by
          unfold W.exec; rw [hG]; rfl
        have hp : ∀ bs, proj (.ini i I.binds.length) ((w.enter (some i)).acts (.ini i I.binds.length) (.got q v :: bs)).log =
            .begin :: ((as ++ [.got q v]) ++ bs) := fun bs => by
          rw [proj_acts, show (w.enter (some i)).log = w.log from rfl, h2]; simp
        have hown : ∀ i' x', Who.ini i I.binds.length = .ini i' x' → i' = i ∧ x' = I.binds.length := fun i' x' e => by
          cases e; exact ⟨rfl, rfl⟩
        simp only [hr]
        have hctx : CtxOk I.map ((as ++ [.got q v]) ++ (exec w.src (w.bindVal i) (some I.map) (k v)).1) :=
          (h4.append (fun _ _ q => by simp at q)).append (CtxOk.holds hs.1)
        generalize exec w.src (w.bindVal i) (some I.map) (k v) = r at *
        obtain ⟨bs, e⟩ := r
        refine inv_enter ?_ _
        cases e with
        | ret u =>
          refine cont_inv (I := I) (I' := { I with binds := I.binds ++ [.val u], dom := I.dom ++ [u] })
            (inv_bindNext h' (fun i' hne => by simp [Ne.symm hne]) hI' hown
              ⟨.plain c, h1, by simp [← ok.dom], _, hp bs, hs.2, hctx⟩) ?_ ?_ rfl rfl rfl
          · simp [W.bindNext, upd_get, W.acts, hI']
          · simp
        | wait q' k' =>
          exact inv_stop h' (fun _ _ => by simp) hI' hown ⟨rfl, c, _, h1, hp bs, hs.2, hctx⟩
        | fail e =>
          refine inv_stop h' (fun _ _ => by simp) hI' hown ⟨hs.2.elim (·.1) (fun q => by cases q.2),
            hs.2.elim (fun ⟨_, y, k, m1, m2⟩ => ⟨.plain c, _, h1, y, k, m1, bindVal_none h hI m2⟩) (fun q => by cases q.2), .inr ⟨_, hp bs, ?_, hctx⟩⟩
          exact fun hm => (List.mem_append.1 hm).elim (h3.got v).no_begin (fun hm => hs.1 _ hm)
    · next j saved hcur =>
      rw [hcur] at hc
      obtain ⟨rfl, h1, c, D, h2, h3, h4, h5, h6⟩ := hc
      split
      · exact h
      · next v hv =>
        rw [h3] at hv
        have hI' : (w.enter (some i)).insts i = some I := hI
        have k := inv_bindNext (b := .der j) (v := v) (o := .der 0) (as := []) (inv_enter h (some i))
          (fun i' hne => by simp [Ne.symm hne]) hI' (fun _ _ e => by cases e)
          ⟨.derived c, h2, by rw [acts_nil]; exact h1, D, v, h3, h4, h5, h6, hv, by simp [← ok.dom]⟩
        rw [acts_nil] at k
        refine inv_enter (cont_inv (I := I) (I' := { I with binds := I.binds ++ [.der j], dom := I.dom ++ [v] }) k ?_ ?_ rfl rfl rfl) _
        · simp [W.bindNext, upd_get, hI']
        · simp
    · exact h

theorem inv_settle {b : Option Nat} {w : W V} (h : Inv b w) {q : V} (hq : w.tbl q = none) (v : V) :
    Inv b { w with tbl := fun p => if p = q then some v else w.tbl p } :=
  ⟨fun i I hI => (h.insts i I hI).mono (fun _ => rfl) (.refl w), fun j D hj =>
    (h.ders j D hj).mono (fun I hI => ⟨I, hI, rfl, Nat.le_refl _⟩) (fun a _ hc => by
      cases a with
      | got p u =>
        show (if p = q then some v else w.tbl p) = some u
        split
        · next e => subst e; rw [show w.tbl p = some u from hc] at hq; cases hq
        · exact hc
      | _ => exact hc), h.ni, h.nd, h.none⟩

theorem inv_destroy {b : Option Nat} {w : W V} (h : Inv b w) (i : Nat) : Inv b (w.upd i ({ · with alive := false })) := by
  refine ⟨fun i' I' hI' => ?_, fun j D hj => ?_, fun i' hi => ?_, h.nd, fun i' hi x => ?_⟩
  · rw [upd_get] at hI'
    split at hI'
    · next e =>
      obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.1 hI'
      have ok := (h.insts i' I hI).mono (w' := w.upd i ({ · with alive := false })) (fun _ => rfl) (.refl w)
      refine ⟨ok.dom, fun x b hb => ?_, fun hb => ?_, ok.idle, ok.later⟩
      · obtain ⟨d, h1, h2⟩ := ok.binds x b hb
        exact ⟨d, h1, by cases d <;> cases b <;> exact h2⟩
      · have := ok.cur hb
        cases hc : I.cur <;> (rw [hc] at this; first | exact this | exact ⟨rfl, this.2⟩)
    · exact (h.insts i' I' hI').mono (fun _ => rfl) (.refl w)
  · refine (h.ders j D hj).mono (fun I hI => ?_) (fun a _ hc => ?_)
    · rw [upd_get]
      split
      · exact ⟨{ I with alive := false }, by rw [hI]; rfl, rfl, Nat.le_refl _⟩
      · exact ⟨I, hI, rfl, Nat.le_refl _⟩
    · cases a with
      | var x u =>
        refine bindVal_mono hc (fun I b m1 m2 => ?_) (fun j D m1 m2 => ⟨D, m1, m2⟩)
        rw [upd_get]
        split
        · exact ⟨{ I with alive := false }, by rw [m1]; rfl, m2⟩
        · exact ⟨I, m1, m2⟩
      | _ => exact hc
  · rw [upd_get, h.ni i' hi]; simp
  · rw [upd_get] at hi
    split at hi
    · exact h.none i' (Option.map_eq_none_iff.1 hi) x
    · exact h.none i' hi x

theorem inv_newI {w : W V} (h : Inv none w) (ds : List (Decl V)) (m : Nat → Option V) :
    Inv (some w.ni) (w.newI ⟨ds, m, true, [], [], .fin⟩) := by
  have hn := h.ni w.ni (Nat.le_refl _)
  have old : ∀ i I, w.insts i = some I → (w.newI ⟨ds, m, true, [], [], .fin⟩).insts i = some I := fun i I hI => by
    simp only [W.newI]
    rw [ite_eq_right (fun e => by rw [e, hn] at hI; cases hI)]; exact hI
  refine ⟨fun i I hI => ?_, fun j D hj => ?_, fun i hi => ?_, h.nd, fun i hi x => ?_⟩
  · simp only [W.newI] at hI
    split at hI
    · next e =>
      subst e; cases hI
      exact ⟨rfl, fun x b hb => by simp at hb, fun hb => by simp at hb, fun _ => h.none _ hn _, fun x _ => h.none _ hn _⟩
    · next e =>
      rw [show decide (some w.ni = some i) = decide ((none : Option Nat) = some i) by simp [Ne.symm e]]
      exact (h.insts i I hI).mono (fun _ => rfl) (.refl w)
  · refine (h.ders j D hj).mono (fun I hI => ⟨I, old _ _ hI, rfl, Nat.le_refl _⟩) (fun a _ hc => ?_)
    cases a with
    | var x u => exact bindVal_mono hc (fun I b m1 m2 => ⟨I, old _ _ m1, m2⟩) (fun j D m1 m2 => ⟨D, m1, m2⟩)
    | _ => exact hc
  · simp only [W.newI] at hi ⊢
    rw [ite_eq_right (by omega)]; exact h.ni i (by omega)
  · simp only [W.newI] at hi
    split at hi
    · cases hi
    · exact h.none i hi x

/-- Every event keeps the invariant. -/
theorem step_inv {w : W V} (h : Inv none w) (e : Ev V) : Inv none (step w e) := by
  cases e with
  | create ds m =>
    refine inv_enter (go_inv ds 0 _ ⟨ds, m, true, [], [], .fin⟩ (inv_enter (inv_newI h ds m) _) ?_ rfl rfl rfl) _
    simp [W.enter, W.newI]
  | settle q v =>
    simp only [step]
    split
    · exact h
    · next hq => exact inv_settle h (by simpa using hq) v
  | resume i => exact resume_inv h i
  | resumeD j => exact resumeD_inv h j
  | write s v =>
    simp only [step]
    split
    · exact h
    · exact inv_write h s v
  | destroy i => exact inv_destroy h i
  | other a => exact inv_enter h a

/-- The invariant holds in every state, after any events in any order. -/
theorem reach_inv {src : Nat → V} {w : W V} (h : Reach src w) : Inv none w := by
  induction h with
  | init => exact ⟨fun _ _ h => by simp [init] at h, fun _ _ h => by simp [init] at h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | step e _ ih => exact step_inv ih e

end

end SvelteAsync.Pkg10TemplateTags12
