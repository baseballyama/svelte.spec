/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the `defaultValue` attribute of a bound `select`
  (bind.select.default-value).

  * `default_marks`: after every run exactly the options that match the default value have the `selected` attribute.
  * `default_precedence`: a bound value that is not undefined keeps its value at the mount, and the selection follows it.
  * `default_initial`: an undefined bound value takes the value of the selected option, which matches the default value.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Reset

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-! ## The options of a created select -/

theorem askReset_dirty (m s : Bool) (os : List (Opt V)) : (askReset m s os).map (·.dirty) = os.map (·.dirty) := by
  have hk : ∀ os : List (Opt V), (keepLast os).map (·.dirty) = os.map (·.dirty) := by
    intro os; induction os with
    | nil => rfl
    | cons o os ih => simp only [keepLast, List.map_cons, ih]; split <;> rfl
  have hf : ∀ os : List (Opt V), (selectFirst os).map (·.dirty) = os.map (·.dirty) := by
    intro os; induction os with
    | nil => rfl
    | cons o os ih => unfold selectFirst; split
                      · rfl
                      · simp only [List.map_cons, ih]
  unfold askReset; split
  · rfl
  · split
    · exact hk os
    · split
      · exact hf os
      · rfl

/-- **The default value of a `select` with `multiple` selects exactly the options that it includes**
    (bind.select.default-value), if none is dirty and the template gives none the `selected` attribute. -/
theorem default_selects_multiple (S : SelOps V) (s : Bool) (d : V) (os : List (Opt V))
    (hn : ∀ o ∈ os, o.dflt = false ∧ o.dirty = false ∧ o.sel = false) (hv : dfltValid S true d = true) :
    ∀ o ∈ applyDefault S true s false d os, o.sel = dfltMatch S true d o := by
  have hset : ∀ (k : Nat) (on : Bool) (l : List (Opt V)), (∀ o ∈ l, o.dirty = false ∧ o.sel = o.dflt) →
      ∀ o ∈ setSelAttr true s k on l, o.dirty = false ∧ o.sel = o.dflt := by
    intro k on l hl
    unfold setSelAttr
    split
    · exact hl
    · rename_i o ho
      have hd := (hl o (List.mem_of_getElem? ho)).1
      split
      · exact hl
      · rw [ite_eq_right (by simp [hd])]
        unfold askReset; rw [ite_eq_left rfl]
        intro o' ho'
        rcases List.mem_or_eq_of_mem_set ho' with h | h
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h; exact hl o' h
        · subst h; exact ⟨hd, rfl⟩
  have hloop : ∀ n, ∀ o ∈ markLoop S true s d os n, o.dirty = false ∧ o.sel = o.dflt := by
    intro n; induction n with
    | zero => intro o ho; obtain ⟨a, b, c⟩ := hn o ho; exact ⟨b, by rw [c, a]⟩
    | succ n ih =>
      unfold markLoop; dsimp only; split
      · exact hset _ _ _ ih
      · exact ih
  intro o ho
  have h1 := applyDefault_dflt S true s false d os hv o ho
  rw [← h1]
  unfold applyDefault at ho; rw [ite_eq_right (by simp [hv])] at ho
  exact (hloop _ o ho).2

section
variable [DecidableEq V] {E : FEnv V} {i : Nat} {c : SelCtl V}

/-- An update to the same template keeps what the template gives each option element. -/
theorem render_exact (J : JsOps V) {ts : List (V × OptT V)} {os : List (Opt V)} (hk : (ts.map (·.1)).Nodup)
    (h : os.map Opt.given = (ts.map (fun kt => mkOpt J kt.1 kt.2)).map Opt.given) :
    moved os ts = false ∧ (renderOpts J os ts).map Opt.given = os.map Opt.given := by
  have hm : moved os ts = false := by
    have h1 := congrArg (List.map (·.1)) h
    unfold moved
    rw [List.map_map, List.map_map, List.map_map] at h1
    have h2 : os.map (·.key) = ts.map (·.1) := h1
    rw [h2]; simp
  refine ⟨hm, ?_⟩
  rw [h]
  unfold renderOpts
  rw [List.map_map, List.map_map]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  cases hj : ts[j]? with
  | none => rfl
  | some kt =>
    obtain ⟨o, h1, h2, h3⟩ := find_pos hm hk hj
    have h4 : o.given = (mkOpt J kt.1 kt.2).given := by
      have := congrArg (fun l => l[j]?) h
      simpa [h1, hj] using this
    simp only [Option.map_some, Function.comp_apply, h3]
    have hmem : o.mem = kt.2.mem := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.2.2.1) h4
    have hattr : o.attr = kt.2.attr J := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.2.2.2) h4
    unfold updOpt Opt.given mkOpt; dsimp only
    rw [hmem, hattr, h2]; simp

/-! ## The marks -/

/-- **bind.select.default-value**, the marks: after a mount, any steps and a tick, exactly the options whose option value is
    the same as the value `d` of the `defaultValue` attribute (included in it, for `multiple`) have the `selected` attribute.
    For `multiple` this holds if `d` is an array, undefined or null (`dfltValid`). `d` is the current value of the attribute,
    or one that is strictly equal to it. -/
theorem default_marks (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) (hS : Steady E.base.J c) {f : Store V → V}
    (hf : c.dflt = some f) {σ : Store V} {els : Nat → El V} {l : List (Step V)} (he : (after E σ els l).base.error = none) :
    ∃ d, Is E.base.J d (f (after E σ els l).base.vars) ∧ (dfltValid E.S c.mult d = true →
      ∀ o ∈ ((after E σ els l).sels i).opts, o.dflt =
        (if c.mult then !E.base.J.nullish d && E.base.J.includes d (o.ov E.base.J) else E.base.J.same (o.ov E.base.J) d)) := by
  have hs := settled_after L he
  obtain ⟨d, _, h2, h3⟩ := (after_sel L hi hc he).marked hS f hf
  refine ⟨d, h2 hs.stale, fun hv => ?_⟩
  rcases h3 hv with h | h
  · rw [hs.pend] at h; cases h
  · exact h

/-! ## The mount -/

/-- No other control is bound to the variable of `i`. -/
def Alone (E : FEnv V) (i : Nat) : Prop := ∀ j, j < E.base.n → j ≠ i → (E.base.ctl j).var ≠ (E.base.ctl i).var

omit [DecidableEq V] in
/-- The setups change neither the selects nor a variable that no input is bound to. -/
theorem setups_frame (E : FEnv V) (σ : Store V) (els : Nat → El V) :
    (setups E (start E σ els) E.base.n).sels = (start E σ els).sels ∧
    ∀ b, (∀ j, j < E.base.n → E.sel j = none → (E.base.ctl j).var ≠ b) → (setups E (start E σ els) E.base.n).base.vars b = σ b := by
  refine setups_inv E (fun _ q => q.sels = (start E σ els).sels ∧ ∀ b, (∀ j, j < E.base.n → E.sel j = none → (E.base.ctl j).var ≠ b) →
    q.base.vars b = σ b) (fun j q hj he hs h => ⟨h.1, fun b hb => ?_⟩) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h) _
    ⟨rfl, fun _ _ => rfl⟩ _ (Nat.le_refl _)
  show (Pkg11Bindings05.setup E.base false j q.base).vars b = _
  rw [Pkg11Bindings05.setup_eq E.base false j q.base he, ← h.2 b hb]
  by_cases hc : ∃ x, (E.base.ctl j).kind = .content x
  · obtain ⟨x, hx⟩ := hc
    have hbj := hb j hj hs
    unfold Pkg11Bindings05.runEffect Pkg11Bindings05.effectBody; dsimp only; rw [hx]; dsimp only
    have hp := Pkg11Bindings05.setupPre_vars_other E.base false j q.base b hbj
    split
    · exact hp
    · rw [Pkg11Bindings05.setVar_other _ _ _ _ _ (Ne.symm hbj)]; exact hp
    · exact hp
  · obtain ⟨h1, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j
      { Pkg11Bindings05.setupPre E.base false j q.base with dirty := upd (Pkg11Bindings05.setupPre E.base false j q.base).dirty j false }
      (fun x hx => hc ⟨x, hx⟩)
    exact (congrFun h1 b).trans (Pkg11Bindings05.setupPre_vars_other E.base false j q.base b (hb j hj hs))

omit [DecidableEq V] in
/-- The effect of a `select` assigns only its own variable. -/
theorem selEffect_vars (E : FEnv V) (j : Nat) (cj : SelCtl V) (q : FPage V) (b : Nat) (hb : (E.base.ctl j).var ≠ b) :
    (selEffect E j cj q).base.vars b = q.base.vars b := by
  unfold selEffect; dsimp only; split
  · show (setVar _ _ _ _).vars b = _; rw [Pkg11Bindings05.setVar_other _ _ _ _ _ (Ne.symm hb)]
  · rfl

/-- What the mount and a tick keep of the page at the end of the mount. -/
theorem mount_tick (L : Laws E) (σ : Store V) (els : Nat → El V) (he : (after E σ els []).base.error = none) :
    (after E σ els []).base.vars = (mount E σ els).base.vars ∧ (mount E σ els).base.error = none := by
  obtain ⟨h1, h2⟩ := step_tick E (mount E σ els) he
  have h3 : after E σ els [] = tick E (mount E σ els) := h1
  rw [h3] at he ⊢
  obtain ⟨g1, g2⟩ := mount_setups E σ els h2
  have hm : Mounted E (mount E σ els) := by
    intro j cj hj hcj
    have h := (reach_inv (qt := False) L (fun h => h.elim) (fun h => h.elim) hj hcj (fun h => h.elim) (σ := σ) (els := els) []
      (fun h => h.elim) (fun h => h.elim) h2).sel.cur
    rcases h with h | ⟨w, h, _⟩
    · have : (mount E σ els).base.dirty j = true := h
      rw [g1] at this h2
      rw [(flush_done E _ h2).2 j hj] at this; cases this
    · exact ⟨w, h⟩
  have ho : ObsOnly (mount E σ els) := by
    rw [g1]
    refine flush_obs E ?_
    have : (setups E (start E σ els) E.base.n).pend = [] :=
      setups_inv E (fun _ q => q.pend = []) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h) _ rfl _ (Nat.le_refl _)
    intro k; rw [this]; exact List.not_mem_nil
  exact ⟨(tick_quiet L hm ho he).1, h2⟩

/-- **bind.select.default-value**, precedence: let the variable of a `select` have a value `v` that is not undefined before
    the mount, and no other control be bound to it. After the mount and a tick it still has the value `v`, whatever the
    default value is, and the selection follows `v` (`wanted`; for `multiple` if `v` is an array): the options that match the
    default value are not selected for it. -/
theorem default_precedence (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (F : Fair E i c σ els []) (ha : Alone E i) (hu : E.isUndef (σ (E.base.ctl i).var) = false)
    (he : (after E σ els []).base.error = none) :
    (after E σ els []).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
    ∃ w, Is E.base.J w (σ (E.base.ctl i).var) ∧ (Settable E.S c.mult w →
      ((after E σ els []).sels i).opts.map (·.sel) = wanted E.S c.mult w ((after E σ els []).sels i).opts) := by
  obtain ⟨h1, h2⟩ := mount_tick L σ els he
  have hsel : ∀ j, j < E.base.n → E.sel j = none → (E.base.ctl j).var ≠ (E.base.ctl i).var := fun j hj hs =>
    ha j hj (fun h => by subst h; rw [hc] at hs; cases hs)
  have hv : (mount E σ els).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var := by
    rw [(mount_setups E σ els h2).1]
    refine flushLoop_inv E (fun q => q.base.vars (E.base.ctl i).var = σ (E.base.ctl i).var) (fun _ _ _ h => h)
      (fun j q _ _ _ _ h => ?_) (fun j cj q _ _ hj hcj _ h => ?_) (fun _ _ h => h) _ _ ((setups_frame E σ els).2 _ hsel)
    · obtain ⟨g1, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { q.base with dirty := upd q.base.dirty j false } (L.noContent j)
      exact (congrFun g1 _).trans h
    · by_cases hij : j = i
      · subst hij
        unfold selEffect; dsimp only
        rw [ite_eq_right (by rw [h, hu]; simp)]; exact h
      · rw [selEffect_vars E j cj q _ (ha j hj hij)]; exact h
  have hv' : (after E σ els []).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var := by rw [h1]; exact hv
  refine ⟨hv', ?_⟩
  obtain ⟨w, g1, g2⟩ := settled_match (settled_after L he) hi (after_fair L hi hc F he)
  exact ⟨w, by rw [hv'] at g1; exact g1, g2⟩

/-- The options and the default value of a `select` depend only on variables that no control is bound to. -/
def Stays (E : FEnv V) (c : SelCtl V) (σ : Store V) : Prop :=
  ∀ σ', (∀ b, (∀ j, j < E.base.n → (E.base.ctl j).var ≠ b) → σ' b = σ b) → c.opts σ' = c.opts σ

omit [DecidableEq V] in
theorem given_ov (J : JsOps V) {o o' : Opt V} (h : o.given = o'.given) : o.ov J = o'.ov J := by
  have h1 : o.text = o'.text := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.1) h
  have h2 : o.mem = o'.mem := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.2.2.1) h
  have h3 : o.attr = o'.attr := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.2.2.2) h
  unfold Opt.ov Opt.valueProp; rw [h1, h2, h3]

/-- The value of the variable of a `select` whose bound value is undefined, after the mount: what ReadSelection gives for the
    selection that the options and the default value of the created `select` have made (bind.select.initial-undefined). -/
theorem initial_undefined (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (ha : Alone E i) (hst : Stays E c σ) (hu : E.isUndef (σ (E.base.ctl i).var) = true)
    (hno : ∀ o ∈ (createSel E.S σ c).opts, E.base.J.same (o.ov E.base.J) (σ (E.base.ctl i).var) = false)
    (hsel : (createSel E.S σ c).opts.any (·.sel) = true) (he : (after E σ els []).base.error = none) :
    ∃ k, (after E σ els []).base.vars (E.base.ctl i).var = readSel E.base.J (E.newArr k) c.mult (·.sel) (createSel E.S σ c).opts := by
  obtain ⟨h1, h2⟩ := mount_tick L σ els he
  obtain ⟨m1, m2⟩ := mount_setups E σ els h2
  rw [h1]
  have hs0 := (inv_setups (qt := False) L (fun h => h.elim) hi hc (σ := σ) (els := els) (fun h => h.elim) m2).2
  obtain ⟨f1, f2⟩ := setups_frame E σ els
  -- the page while the effect is scheduled, and after it
  have key : (∀ b, (∀ j, j < E.base.n → (E.base.ctl j).var ≠ b) → (mount E σ els).base.vars b = σ b) ∧
      ((((mount E σ els).sels i).current = none ∧ (mount E σ els).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
        ((mount E σ els).sels i).opts.map Opt.given = (createSel E.S σ c).opts.map Opt.given ∧
        ((mount E σ els).sels i).opts.map (·.sel) = (createSel E.S σ c).opts.map (·.sel) ∧ (mount E σ els).base.dirty i = true) ∨
      (∃ w, ((mount E σ els).sels i).current = some w) ∧ ∃ k, (mount E σ els).base.vars (E.base.ctl i).var =
        readSel E.base.J (E.newArr k) c.mult (·.sel) (createSel E.S σ c).opts) := by
    rw [m1]
    refine flushLoop_inv E (fun q => (∀ b, (∀ j, j < E.base.n → (E.base.ctl j).var ≠ b) → q.base.vars b = σ b) ∧
      (((q.sels i).current = none ∧ q.base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
        (q.sels i).opts.map Opt.given = (createSel E.S σ c).opts.map Opt.given ∧
        (q.sels i).opts.map (·.sel) = (createSel E.S σ c).opts.map (·.sel) ∧ q.base.dirty i = true) ∨
      (∃ w, (q.sels i).current = some w) ∧ ∃ k, q.base.vars (E.base.ctl i).var =
        readSel E.base.J (E.newArr k) c.mult (·.sel) (createSel E.S σ c).opts))
      (fun q _ _ ⟨g1, g2⟩ => ⟨g1, ?_⟩) (fun j q _ _ hj hcj ⟨g1, g2⟩ => ?_) (fun j cj q _ _ hj hcj _ ⟨g1, g2⟩ => ⟨fun b hb => ?_, ?_⟩)
      (fun _ _ g => g) _ _ ⟨fun b hb => f2 b (fun j hj _ => hb j hj), .inl ⟨?_, ?_, ?_, ?_, hs0⟩⟩
    · rw [updateAll_sel hi hc, (updateSel_cases E.S _ c _).1]
      refine g2.imp (fun ⟨a1, a2, a3, a4, a5⟩ => ?_) id
      have ho := hst q.base.vars g1
      have hk : ((c.opts q.base.vars).map (·.1)).Nodup := L.keyed i c hc _
      obtain ⟨r1, r2⟩ := render_exact E.base.J (ts := c.opts q.base.vars) (os := (q.sels i).opts) hk (by
        rw [a3, createSel_given, ho]; rfl)
      refine ⟨a1, a2, ?_, ?_, a5⟩
      · rw [updateSel_given]; exact r2.trans a3
      · rw [updateSel_sel E.S _ c _ (L.keyed i c hc) r1]; exact a4
    · have hij : i ≠ j := fun h => by subst h; rw [hc] at hcj; cases hcj
      obtain ⟨e1, e2, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { q.base with dirty := upd q.base.dirty j false } (L.noContent j)
      have e3 : ∀ b, (Pkg11Bindings05.runEffect E.base false j q.base).vars b = q.base.vars b := congrFun e1
      refine ⟨fun b hb => (e3 b).trans (g1 b hb), g2.imp (fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, (e3 _).trans a2, a3, a4, ?_⟩)
        (fun ⟨a1, k, a2⟩ => ⟨a1, k, (e3 _).trans a2⟩)⟩
      show (Pkg11Bindings05.effectBody _ _ _ _).dirty i = _; rw [e2]; simp [hij, a5]
    · rw [selEffect_vars E j cj q b (hb j hj)]; exact g1 b hb
    · by_cases hij : j = i
      · subst hij; rw [hc] at hcj; cases hcj
        right
        rcases g2 with ⟨a1, a2, a3, a4, _⟩ | ⟨⟨w, a1⟩, a2⟩
        · have hopt : ∀ o ∈ (q.sels j).opts, E.base.J.same (o.ov E.base.J) (σ (E.base.ctl j).var) = false := by
            intro o ho
            have : o.given ∈ (createSel E.S σ c).opts.map Opt.given := by rw [← a3]; exact List.mem_map_of_mem ho
            obtain ⟨o', h3, h4⟩ := List.mem_map.mp this
            rw [← given_ov E.base.J h4]; exact hno o' h3
          have hso : selectOptions E.S c.mult (q.base.vars (E.base.ctl j).var) (q.sels j).current.isNone (q.sels j).opts =
              ((q.sels j).opts, false) := by
            rw [a1, a2]; unfold selectOptions
            split
            · exact ite_eq_left (show E.S.J.nullish _ = true from L.undef_nullish _ hu)
            · rw [ite_eq_right]
              have h5 : (q.sels j).opts.any (fun o => E.S.J.same (o.ov E.S.J) (σ (E.base.ctl j).var)) = false :=
                List.any_eq_false.mpr (fun o ho => by have := hopt o ho; show ¬ E.base.J.same (o.ov E.base.J) _ = true; rw [this]; simp)
              rw [h5]; simp [show E.S.isUndef (σ (E.base.ctl j).var) = true from hu]
          have hany : (q.sels j).opts.any (·.sel) = true := by
            have := congrArg (fun l => l.any id) a4
            rw [← hsel]; simpa [List.any_map, Function.comp_def] using this
          have hw : readSel E.base.J (E.newArr q.fresh) c.mult (·.sel) (q.sels j).opts =
              readSel E.base.J (E.newArr q.fresh) c.mult (·.sel) (createSel E.S σ c).opts := by
            refine readSel_congr _ _ _ _ ?_
            apply List.ext_getElem?
            intro n
            have b1 := congrArg (fun l => l[n]?) a3
            have b2 := congrArg (fun l => l[n]?) a4
            simp only [List.getElem?_map] at b1 b2 ⊢
            cases x1 : (q.sels j).opts[n]? with
            | none => rw [x1] at b1; cases x2 : (createSel E.S σ c).opts[n]? with
              | none => rfl
              | some _ => rw [x2] at b1; cases b1
            | some o =>
              rw [x1] at b1 b2; cases x2 : (createSel E.S σ c).opts[n]? with
              | none => rw [x2] at b1; cases b1
              | some o' =>
                rw [x2] at b1 b2
                simp only [Option.map_some, Option.some.injEq] at b1 b2 ⊢
                have b3 : o.disabled = o'.disabled := congrArg (fun x : V × String × Bool × Option V × Option String => x.2.2.1) b1
                rw [b2, given_ov E.base.J b1, b3]
          unfold selEffect; dsimp only
          rw [hso, ite_eq_left (by rw [a1, a2, hu]; simpa using hany)]
          refine ⟨⟨readSel E.base.J (E.newArr q.fresh) c.mult (·.sel) (q.sels j).opts, by simp [setv]⟩, q.fresh, ?_⟩
          show (setVar E.base _ _ _).vars _ = _
          rw [← hw]
          rcases Pkg11Bindings05.setVar_vars' E.base (E.base.ctl j).var
            (readSel E.base.J (E.newArr q.fresh) c.mult (·.sel) (q.sels j).opts) { q.base with dirty := upd q.base.dirty j false } with h | ⟨h, h'⟩
          · exact h
          · rw [h']
            have h : E.base.J.strictEq _ (q.base.vars (E.base.ctl j).var) = true := h
            show q.base.vars _ = _
            rw [a2] at h ⊢
            exact (L.undef_only _ _ hu h).symm
        · rw [selEffect_again E j c q a1]
          exact ⟨⟨q.base.vars (E.base.ctl j).var, by simp⟩, a2⟩
      · have hk := Keep.selEffect E hi (fun h => hij h.symm) cj q
        have hvb := selEffect_vars E j cj q _ (ha j hj hij)
        refine g2.imp (fun ⟨a1, a2, a3, a4, a5⟩ => ⟨by rw [hk.sels]; exact a1, hvb.trans a2, by rw [hk.sels]; exact a3,
          by rw [hk.sels]; exact a4, ?_⟩) (fun ⟨a1, k, a2⟩ => ⟨by rw [hk.sels]; exact a1, k, hvb.trans a2⟩)
        cases hd : (selEffect E j cj q).base.dirty i with
        | true => rfl
        | false => rw [(hk.base.dirty hd).1] at a5; cases a5
    · rw [f1, start_sel hc]; exact (createSel_cases E.S σ c).1
    · exact f2 _ (fun j hj hs => ha j hj (fun h => by subst h; rw [hc] at hs; cases hs))
    · rw [f1, start_sel hc]
    · rw [f1, start_sel hc]
  rcases key.2 with ⟨_, _, _, _, h⟩ | ⟨_, h⟩
  · rw [m1] at h h2; rw [(flush_done E _ h2).2 i hi] at h; cases h
  · exact h

/-- **bind.select.multiple-invalid** at the mount, the selection: let the bound value of a `select` with `multiple` be neither
    undefined, null nor an array before the mount, no other control be bound to the variable, and the options depend on no
    bound variable. After the mount the variable still has that value, and exactly the options are selected that the options
    and the default value of the created `select` have selected. (The warning: `multiple_invalid_mount`.) -/
theorem multiple_invalid_mount_sel (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (ha : Alone E i) (hst : Stays E c σ) (hv : Invalid E.S c.mult (σ (E.base.ctl i).var))
    (he : (mount E σ els).base.error = none) :
    (mount E σ els).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
    ((mount E σ els).sels i).opts.map (·.sel) = (createSel E.S σ c).opts.map (·.sel) := by
  obtain ⟨m1, m2⟩ := mount_setups E σ els he
  obtain ⟨f1, f2⟩ := setups_frame E σ els
  have key : (∀ b, (∀ j, j < E.base.n → (E.base.ctl j).var ≠ b) → (mount E σ els).base.vars b = σ b) ∧
      (mount E σ els).base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
      ((mount E σ els).sels i).opts.map Opt.given = (createSel E.S σ c).opts.map Opt.given ∧
      ((mount E σ els).sels i).opts.map (·.sel) = (createSel E.S σ c).opts.map (·.sel) := by
    rw [m1]
    refine flushLoop_inv E (fun q => (∀ b, (∀ j, j < E.base.n → (E.base.ctl j).var ≠ b) → q.base.vars b = σ b) ∧
      q.base.vars (E.base.ctl i).var = σ (E.base.ctl i).var ∧
      (q.sels i).opts.map Opt.given = (createSel E.S σ c).opts.map Opt.given ∧
      (q.sels i).opts.map (·.sel) = (createSel E.S σ c).opts.map (·.sel))
      (fun q _ _ ⟨g1, a2, a3, a4⟩ => ⟨g1, a2, ?_⟩) (fun j q _ _ hj hcj ⟨g1, a2, a3, a4⟩ => ?_)
      (fun j cj q _ _ hj hcj _ ⟨g1, a2, a3, a4⟩ => ⟨fun b hb => ?_, ?_⟩)
      (fun _ _ g => g) _ _ ⟨fun b hb => f2 b (fun j hj _ => hb j hj), ?_, ?_, ?_⟩
    · rw [updateAll_sel hi hc]
      have ho := hst q.base.vars g1
      have hk : ((c.opts q.base.vars).map (·.1)).Nodup := L.keyed i c hc _
      obtain ⟨r1, r2⟩ := render_exact E.base.J (ts := c.opts q.base.vars) (os := (q.sels i).opts) hk (by
        rw [a3, createSel_given, ho]; rfl)
      exact ⟨by rw [updateSel_given]; exact r2.trans a3, by rw [updateSel_sel E.S _ c _ (L.keyed i c hc) r1]; exact a4⟩
    · obtain ⟨e1, _, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { q.base with dirty := upd q.base.dirty j false } (L.noContent j)
      have e3 : ∀ b, (Pkg11Bindings05.runEffect E.base false j q.base).vars b = q.base.vars b := congrFun e1
      exact ⟨fun b hb => (e3 b).trans (g1 b hb), (e3 _).trans a2, a3, a4⟩
    · rw [selEffect_vars E j cj q b (hb j hj)]; exact g1 b hb
    · by_cases hij : j = i
      · subst hij; rw [hc] at hcj; cases hcj
        have hu : E.isUndef (q.base.vars (E.base.ctl j).var) = false := by
          rw [a2]
          cases h : E.isUndef (σ (E.base.ctl j).var) with
          | false => rfl
          | true => exact absurd (L.undef_nullish _ h) (by rw [show E.base.J.nullish _ = false from hv.2.1]; simp)
        have hso := (selectOptions_warns E.S c.mult (q.base.vars (E.base.ctl j).var) (q.sels j).current.isNone (q.sels j).opts).2
          (by rw [a2]; exact hv)
        unfold selEffect; dsimp only
        rw [ite_eq_right (by rw [hu]; simp)]
        dsimp only
        rw [Pkg11Bindings05.upd_same, hso]
        exact ⟨a2, a3, a4⟩
      · have hk := Keep.selEffect E hi (fun h => hij h.symm) cj q
        rw [hk.sels]
        exact ⟨(selEffect_vars E j cj q _ (ha j hj hij)).trans a2, a3, a4⟩
    · exact f2 _ (fun j hj hs => ha j hj (fun h => by subst h; rw [hc] at hs; cases hs))
    · rw [f1, start_sel hc]
    · rw [f1, start_sel hc]
  exact ⟨key.2.1, key.2.2.2⟩

omit [DecidableEq V] in
/-- The options of the created `select`: what a default value marks and selects in it. -/
theorem created_default {f : Store V → V} (hf : c.dflt = some f) (S : SelOps V) (σ : Store V)
    (hn : ∀ kt ∈ c.opts σ, kt.2.selAttr = false) (hv : dfltValid S c.mult (f σ) = true)
    (hm : ∃ kt ∈ c.opts σ, dfltMatch S c.mult (f σ) (mkOpt S.J kt.1 kt.2) = true) :
    (∃ o ∈ (createSel S σ c).opts, o.sel = true) ∧
    (∀ o ∈ (createSel S σ c).opts, o.sel = true → dfltMatch S c.mult (f σ) o = true) ∧
    (c.mult = true → ∀ o ∈ (createSel S σ c).opts, o.sel = dfltMatch S c.mult (f σ) o) := by
  generalize hos : askReset c.mult c.size1 ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)) = os
  have hcs : (createSel S σ c).opts = applyDefault S c.mult c.size1 false (f σ) os := by
    rcases (createSel_cases S σ c).2 with ⟨h, _⟩ | ⟨g, h1, h2, _⟩
    · rw [hf] at h; cases h
    · rw [hf] at h1; cases h1; rw [h2, hos]
  have hco : os.map Opt.core = ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).map Opt.core := by rw [← hos]; exact askReset_core _ _ _
  have hdi : os.map (·.dirty) = ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).map (·.dirty) := by rw [← hos]; exact askReset_dirty _ _ _
  have h1 : ∀ o ∈ os, o.dflt = false ∧ o.dirty = false := by
    intro o ho
    constructor
    · have : o.core ∈ ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).map Opt.core := by rw [← hco]; exact List.mem_map_of_mem ho
      obtain ⟨o', h2, h3⟩ := List.mem_map.mp this
      obtain ⟨kt, h4, rfl⟩ := List.mem_map.mp h2
      rw [← dflt_of_core h3]; exact hn kt h4
    · have : o.dirty ∈ ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).map (·.dirty) := by rw [← hdi]; exact List.mem_map_of_mem ho
      obtain ⟨o', h2, h3⟩ := List.mem_map.mp this
      obtain ⟨kt, _, rfl⟩ := List.mem_map.mp h2
      exact h3.symm
  have hmc : ∀ {o o' : Opt V}, o.core = o'.core → dfltMatch S c.mult (f σ) o = dfltMatch S c.mult (f σ) o' := by
    intro o o' h; unfold dfltMatch; rw [ov_of_core S.J h]
  have h2 : ∃ o ∈ os, dfltMatch S c.mult (f σ) o = true := by
    obtain ⟨kt, hk, h⟩ := hm
    have : (mkOpt S.J kt.1 kt.2).core ∈ os.map Opt.core := by rw [hco]; exact List.mem_map_of_mem (List.mem_map_of_mem hk)
    obtain ⟨o, h3, h4⟩ := List.mem_map.mp this
    exact ⟨o, h3, (hmc h4).trans h⟩
  rw [hcs]
  cases hmu : c.mult with
  | false =>
    rw [hmu] at h2
    obtain ⟨h3, h4⟩ := default_selects S c.size1 (f σ) os h1 h2
    exact ⟨h3, h4, fun h => by cases h⟩
  | true =>
    have hsl : ∀ o ∈ os, o.sel = false := by
      intro o ho
      rw [← hos, hmu] at ho
      obtain ⟨kt, h4, rfl⟩ := List.mem_map.mp ho
      exact hn kt h4
    rw [hmu] at hv h2
    have h3 := default_selects_multiple S c.size1 (f σ) os (fun o ho => ⟨(h1 o ho).1, (h1 o ho).2, hsl o ho⟩) hv
    refine ⟨?_, fun o ho hs => by rw [← h3 o ho]; exact hs, fun _ => h3⟩
    obtain ⟨o, ho, h4⟩ := h2
    have hmv := applyDefault_ov S true c.size1 false (f σ) os
    have : o.ov S.J ∈ (applyDefault S true c.size1 false (f σ) os).map (·.ov S.J) := by rw [hmv]; exact List.mem_map_of_mem ho
    obtain ⟨o', h5, h6⟩ := List.mem_map.mp this
    refine ⟨o', h5, ?_⟩
    rw [h3 o' h5]; unfold dfltMatch at h4 ⊢; rw [show o'.ov S.J = o.ov S.J from h6]; exact h4

/-- **bind.select.default-value**, an undefined bound value: let a `select` have a `defaultValue` whose value `d` an option of
    the template matches, no option with a `selected` attribute of its own, and an undefined bound value, which no option
    value is the same as; let no other control be bound to the variable, and the options depend on no bound variable. After
    the mount and a tick the variable has the value that the default value selects: for a single `select` the option value of
    an option that is the same as `d`; for `multiple` a new array of the option values that `d` includes, in tree order. -/
theorem default_initial (L : Laws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (ha : Alone E i) (hst : Stays E c σ) (hu : E.isUndef (σ (E.base.ctl i).var) = true)
    (hno : ∀ kt ∈ c.opts σ, E.base.J.same ((mkOpt E.base.J kt.1 kt.2).ov E.base.J) (σ (E.base.ctl i).var) = false)
    {f : Store V → V} (hf : c.dflt = some f) (hn : ∀ kt ∈ c.opts σ, kt.2.selAttr = false)
    (hv : dfltValid E.S c.mult (f σ) = true) (hm : ∃ kt ∈ c.opts σ, dfltMatch E.S c.mult (f σ) (mkOpt E.base.J kt.1 kt.2) = true)
    (he : (after E σ els []).base.error = none) :
    (c.mult = false → ∃ kt ∈ c.opts σ, E.base.J.same ((mkOpt E.base.J kt.1 kt.2).ov E.base.J) (f σ) = true ∧
      (after E σ els []).base.vars (E.base.ctl i).var = (mkOpt E.base.J kt.1 kt.2).ov E.base.J) ∧
    (c.mult = true → ∃ k, (after E σ els []).base.vars (E.base.ctl i).var =
      E.newArr k (((c.opts σ).map (fun kt => (mkOpt E.base.J kt.1 kt.2).ov E.base.J)).filter (fun x => E.base.J.includes (f σ) x))) := by
  obtain ⟨h1, h2, h3⟩ := created_default hf E.S σ hn hv hm
  have hgi := createSel_given E.S σ c
  have hback : ∀ o ∈ (createSel E.S σ c).opts, ∃ kt ∈ c.opts σ, o.ov E.base.J = (mkOpt E.base.J kt.1 kt.2).ov E.base.J := by
    intro o ho
    have : o.given ∈ ((c.opts σ).map (fun kt => mkOpt E.S.J kt.1 kt.2)).map Opt.given := by rw [← hgi]; exact List.mem_map_of_mem ho
    obtain ⟨o', h4, h5⟩ := List.mem_map.mp this
    obtain ⟨kt, h6, rfl⟩ := List.mem_map.mp h4
    exact ⟨kt, h6, (given_ov E.base.J h5).symm⟩
  obtain ⟨k, hk⟩ := initial_undefined L hi hc ha hst hu (fun o ho => by
    obtain ⟨kt, h4, h5⟩ := hback o ho; rw [h5]; exact hno kt h4) (by
    obtain ⟨o, h4, h5⟩ := h1; exact List.any_eq_true.mpr ⟨o, h4, h5⟩) he
  constructor
  · intro hmu
    rw [hmu] at hk h2
    obtain ⟨o0, h4, h5⟩ := h1
    unfold readSel at hk
    rw [ite_eq_right (by simp)] at hk
    cases hfd : (createSel E.S σ c).opts.find? (·.sel) with
    | none => exact absurd h5 (by simpa using List.find?_eq_none.mp hfd o0 h4)
    | some o =>
      rw [hfd] at hk
      have h6 := List.mem_of_find?_eq_some hfd
      obtain ⟨kt, h7, h8⟩ := hback o h6
      refine ⟨kt, h7, ?_, by rw [hk]; exact h8⟩
      rw [← h8]
      have h9 := h2 o h6 (List.find?_some hfd)
      unfold dfltMatch at h9; exact h9
  · intro hmu
    refine ⟨k, ?_⟩
    rw [hk]; unfold readSel; rw [ite_eq_left hmu]
    congr 1
    have hnn : E.base.J.nullish (f σ) = false := by
      obtain ⟨kt, _, h⟩ := hm
      unfold dfltMatch at h; rw [ite_eq_left hmu] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
    have hov : (createSel E.S σ c).opts.map (·.ov E.base.J) = (c.opts σ).map (fun kt => (mkOpt E.base.J kt.1 kt.2).ov E.base.J) := by
      apply List.ext_getElem?
      intro n
      have b := congrArg (fun l => l[n]?) hgi
      simp only [List.getElem?_map] at b ⊢
      cases x1 : (createSel E.S σ c).opts[n]? with
      | none => rw [x1] at b; cases x2 : (c.opts σ)[n]? with
        | none => rfl
        | some _ => rw [x2] at b; cases b
      | some o => rw [x1] at b; cases x2 : (c.opts σ)[n]? with
        | none => rw [x2] at b; cases b
        | some kt =>
          rw [x2] at b
          simp only [Option.map_some, Option.some.injEq] at b ⊢
          exact given_ov E.base.J b
    rw [← hov, List.filter_map]
    congr 1
    refine List.filter_congr (fun o ho => ?_)
    rw [h3 hmu o ho]; unfold dfltMatch; rw [ite_eq_left hmu]
    show (!E.base.J.nullish (f σ) && _) = _; rw [hnn]; rfl

end

end SvelteRender.Pkg11Bindings06
