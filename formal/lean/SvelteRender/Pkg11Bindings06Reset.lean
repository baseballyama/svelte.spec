/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: form reset (sec-bind-form-reset).

  * `ResetVal`: what the binding of a control has to assign on a reset of its form, as a function of the page before the reset.
  * `reset_handlers`: the reset handlers of a form assign that value, once for each member of the form.
  * `value_form_reset`, `checked_form_reset`, `group_form_reset`, `files_form_reset`, `select_form_reset`: the requirements
    bind.value.form-reset, bind.checked.form-reset, bind.group.form-reset, bind.files.form-reset and bind.select.form-reset.
  * `form_reset_canceled` (bind.form-reset.canceled).
  * `reach_born`: the objects that the bindings create are new in every page.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Select

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-! ## The value of a reset -/

/-- What the binding of the control `i` assigns on a reset of its form, for the page `p` before the reset: a `select` the
    value read as for a `change` event, with the options that have the `selected` attribute; `bind:value` the default value,
    converted as for an `input` event; `bind:checked` the default checkedness; a checkbox group a new empty array and a radio
    group null; `bind:files` a new empty FileList, or the emptied files if the host has no `DataTransfer`. A new object is one
    that no binding has created before (`p.fresh ≤ k`). -/
def ResetVal (E : FEnv V) (p : FPage V) (i : Nat) (w : V) : Prop :=
  match E.sel i with
  | some c => ∃ k, p.fresh ≤ k ∧ w = readSel E.base.J (E.newArr k) c.mult (·.dflt) (p.sels i).opts
  | none => match (E.base.ctl i).kind with
    | .value => w = (p.base.els i).conv E.base.J (p.base.els i).dflt
    | .checked => w = E.base.J.bool (p.base.els i).dfltChecked
    | .group _ box _ => (box = true ∧ ∃ k, p.fresh ≤ k ∧ w = E.newArr k []) ∨ (box = false ∧ w = E.base.J.null)
    | .files => (∃ mk k, E.newFiles = some mk ∧ p.fresh ≤ k ∧ w = mk k) ∨
        (E.newFiles = none ∧ w = ((p.base.els i).files.map E.emptied).getD E.base.J.null)
    | .content _ | .plain => False

/-- Whether the reset handler of the control `i` assigns: the control has a binding, and it is not a `bind:value` on a checkbox in
    development mode, which throws (bind.value.checkbox). -/
def Resets (E : FEnv V) (p : FPage V) (i : Nat) : Prop :=
  E.sel i = none → (E.base.ctl i).kind ≠ .plain ∧
    ((E.base.ctl i).kind = .value → E.base.dev = false ∨ (p.base.els i).type ≠ "checkbox")

/-- What the reset handler of `i` assigns in the page in which it runs. -/
def handled (E : FEnv V) (q : FPage V) (i : Nat) : Option V :=
  let e := q.base.els i
  match E.sel i with
  | some c => some (readSel E.base.J (E.newArr q.fresh) c.mult (·.dflt) (q.sels i).opts)
  | none => match (E.base.ctl i).kind with
    | .value => if E.base.dev && e.type == "checkbox" then none else some (e.conv E.base.J e.dflt)
    | .checked => some (E.base.J.bool e.dfltChecked)
    | .group _ box _ => some (if box then E.newArr q.fresh [] else E.base.J.null)
    | .files => some ((match E.newFiles with | some mk => some (mk q.fresh) | none => e.files).getD E.base.J.null)
    | .content _ | .plain => none

theorem setVar_setEl (E : Env V) (b i : Nat) (v : V) (e : El V) (p : Page V) :
    (setVar E b v (setEl i e p)).vars = (setVar E b v p).vars := by
  by_cases h : E.J.strictEq v (p.vars b) = true <;> simp [setVar, setEl, h]

/-- A handler calls [[Set]] of its variable once, with `handled`. -/
theorem handler_set (E : FEnv V) (q : FPage V) (i : Nat) :
    (handler E q i).base.vars = (match handled E q i with
      | some w => (setVar E.base (E.base.ctl i).var w q.base).vars | none => q.base.vars) ∧
    (handler E q i).base.sets = q.base.sets ++ (handled E q i).toList.map (fun w => ((E.base.ctl i).var, w)) ∧
    q.fresh ≤ (handler E q i).fresh := by
  unfold handler handled; dsimp only
  cases E.sel i with
  | some c => exact ⟨rfl, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_succ _⟩
  | none =>
    dsimp only
    cases (E.base.ctl i).kind with
    | value =>
      dsimp only
      cases hd : E.base.dev && (q.base.els i).type == "checkbox" with
      | true => exact ⟨rfl, (List.append_nil _).symm, Nat.le_refl _⟩
      | false => exact ⟨rfl, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_refl _⟩
    | checked => exact ⟨rfl, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_refl _⟩
    | group g box v => exact ⟨rfl, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_succ _⟩
    | files =>
      dsimp only
      cases E.newFiles with
      | some mk =>
        exact ⟨setVar_setEl _ _ _ _ _ _, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_succ _⟩
      | none =>
        exact ⟨setVar_setEl _ _ _ _ _ _, Pkg11Bindings05.setVar_sets _ _ _ _, Nat.le_succ _⟩
    | content c => exact ⟨rfl, (List.append_nil _).symm, Nat.le_refl _⟩
    | plain => exact ⟨rfl, (List.append_nil _).symm, Nat.le_refl _⟩

/-- A handler changes no other control, and gives a file input the FileList that it assigns (sec-bindfiles step 2). -/
theorem handler_other (E : FEnv V) (q : FPage V) (i : Nat) :
    (∀ j, j ≠ i → (handler E q i).base.els j = q.base.els j ∧ (handler E q i).sels j = q.sels j) ∧
    (E.sel i = none → (E.base.ctl i).kind = .files → ∀ mk, E.newFiles = some mk →
      ((handler E q i).base.els i).files = handled E q i) := by
  constructor
  · intro j hj
    unfold handler; dsimp only
    cases E.sel i with
    | some c =>
      refine ⟨?_, ?_⟩
      · show (setVar _ _ _ _).els j = _; rw [Pkg11Bindings05.setVar_els]
      · show upd _ _ _ j = _; simp [hj]; rfl
    | none =>
      dsimp only
      cases (E.base.ctl i).kind with
      | value =>
        dsimp only; split
        · exact ⟨rfl, rfl⟩
        · refine ⟨?_, rfl⟩; show (setVar _ _ _ _).els j = _; rw [Pkg11Bindings05.setVar_els]
      | checked => refine ⟨?_, rfl⟩; show (setVar _ _ _ _).els j = _; rw [Pkg11Bindings05.setVar_els]
      | group g box v => refine ⟨?_, rfl⟩; show (setVar _ _ _ _).els j = _; rw [Pkg11Bindings05.setVar_els]
      | files =>
        refine ⟨?_, rfl⟩; show (setVar _ _ _ _).els j = _; rw [Pkg11Bindings05.setVar_els]
        show upd _ _ _ j = _; simp [hj]
      | content c => exact ⟨rfl, rfl⟩
      | plain => exact ⟨rfl, rfl⟩
  · intro hs hk mk hm
    unfold handler handled; dsimp only
    rw [hs, hk]; dsimp only
    show ((setVar _ _ _ _).els i).files = _
    rw [Pkg11Bindings05.setVar_els, hm]
    simp [setEl]

/-! ## The host -/

/-- What the reset algorithm of the host leaves: the type, the attributes and the children (HTML). -/
structure Same (e e' : El V) : Prop where
  type : e'.type = e.type
  attrs : e'.attrs = e.attrs
  content : e'.content = e.content

theorem Same.refl (e : El V) : Same e e := ⟨rfl, rfl, rfl⟩
theorem Same.trans {a b c : El V} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨g.type.trans h.type, g.attrs.trans h.attrs, g.content.trans h.content⟩

theorem resetEl_same (E : FEnv V) (i : Nat) (p : Page V) (j : Nat) : Same (p.els j) ((resetEl E i p).els j) := by
  unfold resetEl; dsimp only
  have h1 : Same (p.els j) ((setEl i { p.els i with value := none, entry := "", files := (p.els i).files.map E.emptied } p).els j) := by
    show Same _ (upd _ _ _ j)
    by_cases hj : j = i
    · subst hj; simp only [Pkg11Bindings05.upd_same]; exact ⟨rfl, rfl, rfl⟩
    · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]; exact .refl _
  refine h1.trans ?_
  rcases Pkg11Bindings05.setChecked_form i (p.els i).dfltChecked
    (setEl i { p.els i with value := none, entry := "", files := (p.els i).files.map E.emptied } p) j with h | ⟨d, h⟩ <;> rw [h]
  · exact .refl _
  · exact ⟨rfl, rfl, rfl⟩

theorem hostReset_els (E : FEnv V) (k : Nat) (p : FPage V) (i : Nat) :
    Same (p.base.els i) ((hostReset E k p).base.els i) ∧
    (i ∈ E.members k → E.sel i = none → ((hostReset E k p).base.els i).files = (p.base.els i).files.map E.emptied) := by
  unfold hostReset; dsimp only
  have key : ∀ (js : List Nat) (q : Page V), js.Nodup →
      Same (q.els i) ((js.foldl (fun q i => if (E.sel i).isSome then q else resetEl E i q) q).els i) ∧
      (E.sel i = none → ((js.foldl (fun q i => if (E.sel i).isSome then q else resetEl E i q) q).els i).files =
        if i ∈ js then (q.els i).files.map E.emptied else (q.els i).files) := by
    intro js
    induction js with
    | nil => intro q _; exact ⟨.refl _, fun _ => rfl⟩
    | cons j js ih =>
      intro q hn
      obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨h1, h2⟩ := ih (if (E.sel j).isSome then q else resetEl E j q) hn
      rw [List.foldl_cons]
      constructor
      · refine Same.trans ?_ h1
        split
        · exact .refl _
        · exact resetEl_same E j q i
      · intro hs
        rw [h2 hs]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_right hj, ite_eq_left List.mem_cons_self, ite_eq_right (by simp [hs]), resetEl_files, ite_eq_left rfl]
        · have h3 : ((if (E.sel j).isSome then q else resetEl E j q).els i).files = (q.els i).files := by
            split
            · rfl
            · rw [resetEl_files, ite_eq_right hij]
          rw [h3]; simp [hij]
  have hn : (E.members k).Nodup := List.Pairwise.filter _ List.nodup_range
  obtain ⟨h1, h2⟩ := key (E.members k) p.base hn
  exact ⟨h1, fun hi hs => by rw [h2 hs, ite_eq_left hi]⟩

theorem members_nodup (E : FEnv V) (k : Nat) : (E.members k).Nodup := List.Pairwise.filter _ List.nodup_range

/-- The control `j` in a page `q` during a reset is as the host has reset it in the page `p`. -/
structure Ready (E : FEnv V) (p q : FPage V) (j : Nat) : Prop where
  same : Same (p.base.els j) (q.base.els j)
  files : E.sel j = none → (q.base.els j).files = (p.base.els j).files.map E.emptied
  opts : (q.sels j).opts.map Opt.core = (p.sels j).opts.map Opt.core
  fresh : p.fresh ≤ q.fresh

/-- **A handler assigns `ResetVal`.** -/
theorem handled_val {E : FEnv V} {p q : FPage V} {j : Nat} (h : Ready E p q j) :
    (∀ w, handled E q j = some w → ResetVal E p j w) ∧
      (Resets E p j → (∀ x, (E.base.ctl j).kind ≠ .content x) → ∃ w, handled E q j = some w) := by
  have hd : (q.base.els j).dflt = (p.base.els j).dflt := by unfold El.dflt El.attr; rw [h.same.type, h.same.attrs, h.same.content]
  have hc : (q.base.els j).dfltChecked = (p.base.els j).dfltChecked := by unfold El.dfltChecked El.attr; rw [h.same.attrs]
  have hv : ∀ s, (q.base.els j).conv E.base.J s = (p.base.els j).conv E.base.J s := fun s => by
    unfold El.conv El.numLike; rw [h.same.type]
  unfold handled ResetVal Resets; dsimp only
  cases hs : E.sel j with
  | some c =>
    refine ⟨fun w hw => ⟨q.fresh, h.fresh, ?_⟩, fun _ _ => ⟨_, rfl⟩⟩
    cases hw
    exact readSel_congr _ _ _ _ (map_of_core (fun o => (o.dflt, o.ov E.base.J, o.disabled)) (fun _ => rfl) h.opts)
  | none =>
    dsimp only
    cases hk : (E.base.ctl j).kind with
    | value =>
      dsimp only
      constructor
      · intro w hw; split at hw
        · cases hw
        · cases hw; rw [hd, hv]
      · intro hr _
        have := (hr rfl).2 rfl
        rw [ite_eq_right]
        · exact ⟨_, rfl⟩
        · rw [h.same.type]; rcases this with h | h <;> simp [h]
    | checked => exact ⟨fun w hw => by cases hw; rw [hc], fun _ _ => ⟨_, rfl⟩⟩
    | group g box v =>
      refine ⟨fun w hw => ?_, fun _ _ => ⟨_, rfl⟩⟩
      cases hw
      cases box with
      | true => exact .inl ⟨rfl, q.fresh, h.fresh, rfl⟩
      | false => exact .inr ⟨rfl, rfl⟩
    | files =>
      refine ⟨fun w hw => ?_, fun _ _ => ⟨_, rfl⟩⟩
      cases hw
      cases hm : E.newFiles with
      | some mk => exact .inl ⟨mk, q.fresh, rfl, h.fresh, rfl⟩
      | none => exact .inr ⟨rfl, by rw [h.files hs]⟩
    | content x => exact ⟨fun w hw => by simp at hw, fun _ hn => absurd rfl (hn x)⟩
    | plain => exact ⟨fun w hw => by simp at hw, fun hr _ => absurd rfl (hr rfl).1⟩

theorem Ready.handler {E : FEnv V} {p q : FPage V} {j : Nat} (h : Ready E p q j) {i : Nat} (hj : j ≠ i) : Ready E p (handler E q i) j := by
  obtain ⟨h1, h2⟩ := (handler_other E q i).1 j hj
  exact ⟨by rw [h1]; exact h.same, by rw [h1]; exact h.files, by rw [h2]; exact h.opts, Nat.le_trans h.fresh (handler_set E q i).2.2⟩

/-- The handlers of other controls. -/
theorem handlers_frame (E : FEnv V) (js : List Nat) (q : FPage V) :
    (∀ i, i ∉ js → (js.foldl (handler E) q).base.els i = q.base.els i ∧ (js.foldl (handler E) q).sels i = q.sels i) ∧
    q.fresh ≤ (js.foldl (handler E) q).fresh ∧
    (∃ l, (js.foldl (handler E) q).base.sets = q.base.sets ++ l ∧ ∀ x ∈ l, ∃ j ∈ js, x.1 = (E.base.ctl j).var) ∧
    (∀ b, (∀ j ∈ js, (E.base.ctl j).var ≠ b) → (js.foldl (handler E) q).base.vars b = q.base.vars b) := by
  induction js generalizing q with
  | nil => exact ⟨fun _ _ => ⟨rfl, rfl⟩, Nat.le_refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨h1, h2, ⟨l, h3, h4⟩, h5⟩ := ih (handler E q j)
    obtain ⟨g1, g2, g3⟩ := handler_set E q j
    refine ⟨fun i hi => ?_, Nat.le_trans g3 h2, ⟨(handled E q j).toList.map (fun w => ((E.base.ctl j).var, w)) ++ l, ?_, ?_⟩, fun b hb => ?_⟩
    · have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
      obtain ⟨a1, a2⟩ := h1 i (fun h => hi (List.mem_cons_of_mem _ h))
      obtain ⟨b1, b2⟩ := (handler_other E q j).1 i hij
      exact ⟨a1.trans b1, a2.trans b2⟩
    · rw [List.foldl_cons, h3, g2, List.append_assoc]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact ⟨j, List.mem_cons_self, rfl⟩
      · obtain ⟨j', h, e⟩ := h4 x hx; exact ⟨j', List.mem_cons_of_mem _ h, e⟩
    · rw [List.foldl_cons, h5 b (fun j hj => hb j (List.mem_cons_of_mem _ hj)), g1]
      split
      · exact Pkg11Bindings05.setVar_other _ _ _ _ _ (Ne.symm (hb j List.mem_cons_self))
      · rfl

/-- The value of a variable after the handlers: if every member that is bound to it assigns a value with the property `T`, and
    one of them assigns, the variable has such a value. -/
theorem handlers_val {E : FEnv V} (hnc : ∀ i x, (E.base.ctl i).kind ≠ .content x) {p : FPage V} (T : V → Prop) (b : Nat) (js : List Nat)
    (hn : js.Nodup) (hT : ∀ j ∈ js, (E.base.ctl j).var = b → ∀ w, ResetVal E p j w → T w) :
    ∀ q : FPage V, (∀ j ∈ js, Ready E p q j) →
      ((∃ w, T w ∧ Is E.base.J w (q.base.vars b)) ∨ ∃ j ∈ js, (E.base.ctl j).var = b ∧ Resets E p j) →
      ∃ w, T w ∧ Is E.base.J w ((js.foldl (handler E) q).base.vars b) := by
  induction js with
  | nil => intro q _ h; rcases h with h | ⟨_, h, _⟩
           · exact h
           · cases h
  | cons j js ih =>
    intro q hr h
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    refine ih hn (fun j' hj' => hT j' (List.mem_cons_of_mem _ hj')) (handler E q j)
      (fun j' hj' => (hr j' (List.mem_cons_of_mem _ hj')).handler (fun he => hj (he ▸ hj'))) ?_
    obtain ⟨g1, _, _⟩ := handler_set E q j
    obtain ⟨v1, v2⟩ := handled_val (hr j List.mem_cons_self)
    by_cases hb : (E.base.ctl j).var = b
    · cases hh : handled E q j with
      | some w =>
        left; rw [g1, hh]
        refine ⟨w, hT j List.mem_cons_self hb w (v1 w hh), ?_⟩
        rw [← hb]; exact Pkg11Bindings05.setVar_vars _ _ _ _
      | none =>
        rw [g1, hh]
        rcases h with h | ⟨j', h1, h2, h3⟩
        · exact .inl h
        · rcases List.mem_cons.mp h1 with rfl | h1
          · obtain ⟨w, hw⟩ := v2 h3 (hnc _); rw [hh] at hw; cases hw
          · exact .inr ⟨j', h1, h2, h3⟩
    · have hv : (handler E q j).base.vars b = q.base.vars b := by
        rw [g1]; split
        · exact Pkg11Bindings05.setVar_other _ _ _ _ _ (Ne.symm hb)
        · rfl
      rw [hv]
      rcases h with h | ⟨j', h1, h2, h3⟩
      · exact .inl h
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact absurd h2 hb
        · exact .inr ⟨j', h1, h2, h3⟩

section
variable [DecidableEq V] {E : FEnv V}

/-! ## A reset in a page -/

/-- The page in which the handlers of the form `k` run. -/
def beforeHandlers (E : FEnv V) (k : Nat) (ls : List (Lst V)) (p : FPage V) : FPage V :=
  { hostReset E k (callAll E ls p) with pend := [] }

/-- A reset that is not canceled, then the microtasks: the handlers of the members run in document order. -/
theorem reset_step {p : FPage V} (hp : Idle E p) (k : Nat) (ls : List (Lst V)) (hl : ls.any (·.prevent) = false) :
    drain E (step E p (.reset k ls)) = (E.members k).foldl (handler E) (beforeHandlers E k ls p) := by
  have h1 : step E p (.reset k ls) = { beforeHandlers E k ls p with pend := [.handlers k] } := by
    unfold step; rw [ite_eq_right (by simp [hp.error]), memo_eq]; dsimp only
    unfold resetForm; dsimp only; rw [ite_eq_right (by simp [hl])]
    have : (hostReset E k (callAll E ls p)).pend = [] := by
      show (callAll E ls p).pend = []; rw [(Assigned.callAll E ls p).pend]; exact hp.pend
    rw [this]; rfl
  rw [h1]
  unfold drain
  have h2 : (beforeHandlers E k ls p).base.error = none := by
    show (hostReset E k (callAll E ls p)).base.error = none
    have h3 : (callAll E ls p).base.error = none := (Assigned.callAll E ls p).error.trans hp.error
    unfold hostReset; dsimp only
    generalize E.members k = js
    generalize (callAll E ls p).base = q at h3
    induction js generalizing q with
    | nil => exact h3
    | cons j js ih => exact ih _ (by dsimp only; split <;> exact h3)
  rw [ite_eq_right (by show ¬ (beforeHandlers E k ls p).base.error.isSome = true; simp [h2])]
  show memo E.base.n (runPend E { beforeHandlers E k ls p with pend := [] } (.handlers k)) = _
  rw [memo_eq, runPend_handlers]; rfl

omit [DecidableEq V] in
theorem before_ready (E : FEnv V) (k : Nat) (ls : List (Lst V)) (p : FPage V) : ∀ j ∈ E.members k, Ready E p (beforeHandlers E k ls p) j := by
  intro j hj
  have hA := Assigned.callAll E ls p
  obtain ⟨h1, h2⟩ := hostReset_els E k (callAll E ls p) j
  rw [hA.els] at h1 h2
  refine ⟨h1, h2 hj, ?_, by show _ ≤ (callAll E ls p).fresh; rw [hA.fresh]; exact Nat.le_refl _⟩
  show ((hostReset E k (callAll E ls p)).sels j).opts.map _ = _
  unfold hostReset; dsimp only; rw [hA.sels]
  split
  · rw [ite_eq_left hj]; exact resetOpts_core _ _ _
  · rfl

omit [DecidableEq V] in
theorem before_sets (E : FEnv V) (k : Nat) (ls : List (Lst V)) (p : FPage V) : (beforeHandlers E k ls p).base.sets = p.base.sets := by
  show (hostReset E k (callAll E ls p)).base.sets = _
  rw [(hostReset_base E k _).sets, (Assigned.callAll E ls p).sets]

omit [DecidableEq V] in
theorem handler_current {E : FEnv V} {q : FPage V} (h : Mounted E q) (j : Nat) : Mounted E (handler E q j) := by
  intro i c hi hc
  by_cases hij : i = j
  · subst hij
    rw [handler_sel hc]
    refine ⟨readSel E.base.J (E.newArr q.fresh) c.mult (·.dflt) (q.sels i).opts, ?_⟩
    unfold changeSel; simp
  · rw [((handler_other E q j).1 i hij).2]; exact h i c hi hc

/-- The page after the reset handlers has run every effect of a `select` before. -/
theorem reset_mounted {p : FPage V} (hp : Idle E p) (k : Nat) (ls : List (Lst V)) (hl : ls.any (·.prevent) = false) :
    Mounted E (drain E (step E p (.reset k ls))) := by
  rw [reset_step hp k ls hl]
  have h0 : Mounted E (beforeHandlers E k ls p) := by
    intro i c hi hc
    obtain ⟨w, hw⟩ := hp.mounted i c hi hc
    refine ⟨w, ?_⟩
    show ((hostReset E k (callAll E ls p)).sels i).current = _
    unfold hostReset; dsimp only; rw [(Assigned.callAll E ls p).sels, hc]; dsimp only; split <;> exact hw
  generalize beforeHandlers E k ls p = q at h0
  generalize E.members k = js
  induction js generalizing q with
  | nil => exact h0
  | cons j js ih => exact ih _ (handler_current h0 j)

/-- The bound values after the tick are those after the handlers, and nothing else is assigned. -/
theorem reset_tick (L : Laws E) {p : FPage V} (hp : Idle E p) (k : Nat) (ls : List (Lst V)) (hl : ls.any (·.prevent) = false)
    (hr : (run E p [.reset k ls, .tick]).base.error = none) :
    run E p [.reset k ls, .tick] = tick E (drain E (step E p (.reset k ls))) ∧
    (run E p [.reset k ls, .tick]).base.vars = (drain E (step E p (.reset k ls))).base.vars ∧
    (run E p [.reset k ls, .tick]).base.sets = (drain E (step E p (.reset k ls))).base.sets := by
  have h1 : (step E (step E p (.reset k ls)) .tick).base.error = none := hr
  obtain ⟨h2, h3⟩ := step_tick E _ h1
  have h4 : tick E (step E p (.reset k ls)) = tick E (drain E (step E p (.reset k ls))) := by
    unfold tick; rw [drain_nil E (drain E (step E p (.reset k ls))) (drain_pend E _ h3)]
  have h5 : run E p [.reset k ls, .tick] = tick E (drain E (step E p (.reset k ls))) := h2.trans h4
  rw [h5] at hr ⊢
  obtain ⟨a, b, _, _⟩ := tick_quiet L (reset_mounted hp k ls hl) (drain_obsOnly E _ h3) hr
  exact ⟨rfl, a, b⟩

/-- **The reset handlers** (sec-bind-form-reset): let a page be idle (`Idle.run`), and reset the form `k` with listeners that do not
    prevent the default action. By the next tick the binding of each member `i` of the form has assigned one value `w`, which
    is `ResetVal`; the other assignments of the bindings are those of the other members. If no other member is bound to the
    variable, it has the value `w` then. -/
theorem reset_handlers (L : Laws E) {p : FPage V} (hp : Idle E p) {i k : Nat} (hi : i < E.base.n) (hf : E.form i = some k)
    (hs : Resets E p i) (ls : List (Lst V)) (hl : ls.any (·.prevent) = false)
    (hr : (run E p [.reset k ls, .tick]).base.error = none) :
    ∃ w s1 s2, ResetVal E p i w ∧ (run E p [.reset k ls, .tick]).base.sets = p.base.sets ++ s1 ++ ((E.base.ctl i).var, w) :: s2 ∧
      (∀ x ∈ s1 ++ s2, ∃ j ∈ E.members k, j ≠ i ∧ x.1 = (E.base.ctl j).var) ∧
      ((∀ j ∈ E.members k, j ≠ i → (E.base.ctl j).var ≠ (E.base.ctl i).var) →
        Is E.base.J w ((run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var)) ∧
      (E.sel i = none → (E.base.ctl i).kind = .files → ∀ mk, E.newFiles = some mk →
        ((drain E (step E p (.reset k ls))).base.els i).files = some w) := by
  obtain ⟨_, t1, t2⟩ := reset_tick L hp k ls hl hr
  rw [t1, t2, reset_step hp k ls hl]
  have him : i ∈ E.members k := (mem_members E k i).mpr ⟨hi, hf⟩
  have hrd := before_ready E k ls p i him
  have hn := members_nodup E k
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem him
  rw [hsp] at hn ⊢
  have hpre : i ∉ pre := fun h => (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
  have hpost : i ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨f1, f2, ⟨l1, f3, f4⟩, _⟩ := handlers_frame E pre (beforeHandlers E k ls p)
  generalize pre.foldl (handler E) (beforeHandlers E k ls p) = q at f1 f2 f3
  obtain ⟨g1, g2⟩ := f1 i hpre
  have hrq : Ready E p q i := ⟨by rw [g1]; exact hrd.same, by rw [g1]; exact hrd.files, by rw [g2]; exact hrd.opts, Nat.le_trans hrd.fresh f2⟩
  obtain ⟨v1, v2⟩ := handled_val hrq
  obtain ⟨w, hw⟩ := v2 hs (L.noContent i)
  obtain ⟨s1, s2, _⟩ := handler_set E q i
  obtain ⟨e1, _, ⟨l2, e3, e4⟩, e5⟩ := handlers_frame E post (handler E q i)
  refine ⟨w, l1, l2, v1 w hw, ?_, fun x hx => ?_, fun ho => ?_, fun h1 h2 mk h3 => ?_⟩
  · rw [e3, s2, f3, before_sets, hw]; simp
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, hj, e⟩ := f4 x hx
      exact ⟨j, List.mem_append_left _ hj, fun he => hpre (he ▸ hj), e⟩
    · obtain ⟨j, hj, e⟩ := e4 x hx
      exact ⟨j, List.mem_append_right _ (List.mem_cons_of_mem _ hj), fun he => hpost (he ▸ hj), e⟩
  · rw [e5 _ (fun j hj => ho j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) (fun he => hpost (he ▸ hj))), s1, hw]
    exact Pkg11Bindings05.setVar_vars _ _ _ _
  · rw [(e1 i hpost).1, (handler_other E q i).2 h1 h2 mk h3, hw]

/-- The bound value after a reset if several members of the form are bound to the variable: one that such a member assigns. -/
theorem reset_shared (L : Laws E) {p : FPage V} (hp : Idle E p) {i k : Nat} (hi : i < E.base.n) (hf : E.form i = some k)
    (hs : Resets E p i) (ls : List (Lst V)) (hl : ls.any (·.prevent) = false)
    (hr : (run E p [.reset k ls, .tick]).base.error = none) (T : V → Prop)
    (hT : ∀ j ∈ E.members k, (E.base.ctl j).var = (E.base.ctl i).var → ∀ w, ResetVal E p j w → T w) :
    ∃ w, T w ∧ Is E.base.J w ((run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var) := by
  obtain ⟨_, t1, _⟩ := reset_tick L hp k ls hl hr
  rw [t1, reset_step hp k ls hl]
  exact handlers_val L.noContent T _ _ (members_nodup E k) hT _ (before_ready E k ls p)
    (.inr ⟨i, (mem_members E k i).mpr ⟨hi, hf⟩, rfl, hs⟩)

/-! ## The requirements -/

/-- The page after a mount, any steps `l`, a tick, and then any steps `l'` that queue no microtask (`NoMicro`: assignments, edits
    and choices with or without their events, and ticks) is idle. -/
theorem idle_after (L : Laws E) {σ : Store V} {els : Nat → El V} {l l' : List (Step V)} (hl : ∀ s ∈ l', NoMicro s)
    (he : (run E (after E σ els l) l').base.error = none) : Idle E (run E (after E σ els l) l') :=
  Idle.run L l' hl (settled_after L (run_error E l' _ he)).idle he

/-- What a theorem on a reset supposes: an idle page (`idle_after`), and a reset of the form of the control `i` whose
    listeners do not prevent the default action, while no flush is due (`current`; true in every settled page, `ResetOf.of_settled`).
    A flush that is due comes before the reset handlers (bind.form-reset.pending-flush): `due_reset`. -/
structure ResetOf (E : FEnv V) (p : FPage V) (i k : Nat) (ls : List (Lst V)) : Prop where
  idle : Idle E p
  lt : i < E.base.n
  form : E.form i = some k
  current : due E p = false
  allowed : ls.any (·.prevent) = false
  error : (run E p [.reset k ls, .tick]).base.error = none

/-- A page after a tick (`settled_after`) satisfies the hypotheses on the page. -/
theorem ResetOf.of_settled {p : FPage V} (h : Settled E p) {i k : Nat} {ls : List (Lst V)} (hi : i < E.base.n) (hf : E.form i = some k)
    (hl : ls.any (·.prevent) = false) (he : (run E p [.reset k ls, .tick]).base.error = none) : ResetOf E p i k ls :=
  ⟨h.idle, hi, hf, by
    have hn : ∀ b, firstOf E b p = none := fun b => List.find?_eq_none.mpr fun j hj => by simp [h.dirty j (List.mem_range.mp hj)]
    simp [due, h.stale, hn], hl, he⟩

/-- By the next tick after the reset, the binding of `i` has assigned `w` once, and its variable has the value `w` if no other
    member of the form is bound to it. -/
def AssignedOnce (E : FEnv V) (p : FPage V) (i k : Nat) (ls : List (Lst V)) (w : V) : Prop :=
  (∃ s1 s2, (run E p [.reset k ls, .tick]).base.sets = p.base.sets ++ s1 ++ ((E.base.ctl i).var, w) :: s2 ∧
    ∀ x ∈ s1 ++ s2, ∃ j ∈ E.members k, j ≠ i ∧ x.1 = (E.base.ctl j).var) ∧
  ((∀ j ∈ E.members k, j ≠ i → (E.base.ctl j).var ≠ (E.base.ctl i).var) →
    Is E.base.J w ((run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var))

theorem reset_once (L : Laws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls) (hs : Resets E p i) :
    ∃ w, ResetVal E p i w ∧ AssignedOnce E p i k ls w := by
  obtain ⟨w, s1, s2, h1, h2, h3, h4, _⟩ := reset_handlers L h.idle h.lt h.form hs ls h.allowed h.error
  exact ⟨w, h1, ⟨s1, s2, h2, h3⟩, h4⟩

/-- **bind.value.form-reset**: on a reset of its form, `bind:value` of an input or a `textarea` assigns the defaultValue
    property, converted as for an `input` event: for a number-like input a Number, or null for the empty String, otherwise the
    String. (`bind:value` on a checkbox throws in development mode, bind.value.checkbox.) -/
theorem value_form_reset (L : Laws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls) (hc : E.sel i = none)
    (hk : (E.base.ctl i).kind = .value) (hd : E.base.dev = false ∨ (p.base.els i).type ≠ "checkbox") :
    AssignedOnce E p i k ls
      (if (p.base.els i).type = "number" ∨ (p.base.els i).type = "range" then
        (if (p.base.els i).dflt = "" then E.base.J.null else E.base.J.toNumber (p.base.els i).dflt)
      else E.base.J.str (p.base.els i).dflt) := by
  obtain ⟨w, h1, h2⟩ := reset_once L h (fun _ => ⟨by rw [hk]; simp, fun _ => hd⟩)
  unfold ResetVal at h1; rw [hc, hk] at h1; dsimp only at h1
  have : w = (if (p.base.els i).type = "number" ∨ (p.base.els i).type = "range" then
        (if (p.base.els i).dflt = "" then E.base.J.null else E.base.J.toNumber (p.base.els i).dflt)
      else E.base.J.str (p.base.els i).dflt) := by
    rw [h1]; unfold El.conv El.numLike toBound; simp
  rw [← this]; exact h2

/-- **bind.checked.form-reset**: `bind:checked` assigns the defaultChecked property. -/
theorem checked_form_reset (L : Laws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls) (hc : E.sel i = none)
    (hk : (E.base.ctl i).kind = .checked) : AssignedOnce E p i k ls (E.base.J.bool (p.base.els i).dfltChecked) := by
  obtain ⟨w, h1, h2⟩ := reset_once L h (fun _ => ⟨by rw [hk]; simp, fun h => by rw [hk] at h; cases h⟩)
  unfold ResetVal at h1; rw [hc, hk] at h1; dsimp only at h1
  rw [← h1]; exact h2

/-- **bind.group.form-reset**: let every member of the form that is bound to the variable of `i` be a member of a group of the
    same kind (checkboxes or radio buttons). After a reset the bound value of a radio group is null, and that of a checkbox
    group is a new empty array that no binding has created before; the default checkedness of the members does not occur in
    the statement. -/
theorem group_form_reset (L : Laws E) (N : NewLaws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls)
    {g : Nat} {box : Bool} {v : V} (hk : (E.base.ctl i).kind = .group g box v)
    (hg : ∀ j ∈ E.members k, (E.base.ctl j).var = (E.base.ctl i).var → E.sel j = none ∧ ∃ g' v', (E.base.ctl j).kind = .group g' box v') :
    (box = false → Is E.base.J E.base.J.null ((run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var)) ∧
    (box = true → ∃ m, p.fresh ≤ m ∧ (run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var = E.newArr m []) := by
  have hT := reset_shared L h.idle h.lt h.form (fun _ => ⟨by rw [hk]; simp, fun h => by rw [hk] at h; cases h⟩) ls h.allowed h.error
    (fun w => (box = true ∧ ∃ m, p.fresh ≤ m ∧ w = E.newArr m []) ∨ (box = false ∧ w = E.base.J.null))
    (fun j hj hb w hw => by
      obtain ⟨h1, g', v', h2⟩ := hg j hj hb
      unfold ResetVal at hw; rw [h1, h2] at hw; exact hw)
  obtain ⟨w, h1, h2⟩ := hT
  constructor
  · intro hb; rcases h1 with ⟨h1, _⟩ | ⟨_, rfl⟩
    · rw [hb] at h1; cases h1
    · exact h2
  · intro hb; rcases h1 with ⟨_, m, h3, rfl⟩ | ⟨h1, _⟩
    · refine ⟨m, h3, ?_⟩
      rcases h2 with h2 | h2
      · exact h2
      · exact N.only _ _ _ h2
    · rw [hb] at h1; cases h1

/-- Every member of a group assigns that value itself (bind.group.form-reset). -/
theorem group_member_reset (L : Laws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls)
    {g : Nat} {box : Bool} {v : V} (hc : E.sel i = none) (hk : (E.base.ctl i).kind = .group g box v) :
    ∃ w, AssignedOnce E p i k ls w ∧ ((box = true ∧ ∃ m, p.fresh ≤ m ∧ w = E.newArr m []) ∨ (box = false ∧ w = E.base.J.null)) := by
  obtain ⟨w, h1, h2⟩ := reset_once L h (fun _ => ⟨by rw [hk]; simp, fun h => by rw [hk] at h; cases h⟩)
  unfold ResetVal at h1; rw [hc, hk] at h1
  exact ⟨w, h2, h1⟩

/-- **bind.select.form-reset**: `bind:value` of a `select` assigns the value read as for a `change` event with the options
    that have the `selected` attribute instead of the selected options: for a single `select` the option value of the first
    such option, or else of the first option that is not disabled, or null; for `multiple` a new array of the option values of
    all such options in tree order. -/
theorem select_form_reset (L : Laws E) {p : FPage V} {i k : Nat} {ls : List (Lst V)} (h : ResetOf E p i k ls) {c : SelCtl V}
    (hc : E.sel i = some c) :
    ∃ w, AssignedOnce E p i k ls w ∧
      (c.mult = true → ∃ m, p.fresh ≤ m ∧ w = E.newArr m (((p.sels i).opts.filter (·.dflt)).map (·.ov E.base.J))) ∧
      (c.mult = false →
        (∃ pre o post, (p.sels i).opts = pre ++ o :: post ∧ o.dflt = true ∧ (∀ x ∈ pre, x.dflt = false) ∧ w = o.ov E.base.J) ∨
        ((∀ x ∈ (p.sels i).opts, x.dflt = false) ∧ ∃ pre o post, (p.sels i).opts = pre ++ o :: post ∧ o.disabled = false ∧
          (∀ x ∈ pre, x.disabled = true) ∧ w = o.ov E.base.J) ∨
        ((∀ x ∈ (p.sels i).opts, x.dflt = false) ∧ (∀ x ∈ (p.sels i).opts, x.disabled = true) ∧ w = E.base.J.null)) := by
  obtain ⟨w, h1, h2⟩ := reset_once L h (fun h => by rw [hc] at h; cases h)
  unfold ResetVal at h1; rw [hc] at h1
  obtain ⟨m, h3, h4⟩ := h1
  refine ⟨w, h2, fun hm => ⟨m, h3, ?_⟩, fun hm => ?_⟩
  · rw [h4]; unfold readSel; rw [ite_eq_left hm]
  · rw [h4, hm]; exact readSel_single E.base.J (E.newArr m) (·.dflt) (p.sels i).opts

/-- **bind.files.form-reset**: `bind:files` gives the input a new empty FileList, if the host has `DataTransfer`, and assigns
    it: after the tick the input has that FileList, and so has the variable if no other member of the form is bound to it. The
    FileList is empty (emptying it changes nothing) and none of the values of the page before the reset. Without
    `DataTransfer` the binding assigns the files that the host left. -/
theorem files_form_reset (L : Laws E) (N : NewLaws E) {p : FPage V} (hb : BornP E p) {i k : Nat} {ls : List (Lst V)}
    (h : ResetOf E p i k ls) (hc : E.sel i = none) (hk : (E.base.ctl i).kind = .files) :
    (∀ mk, E.newFiles = some mk → ∃ m, AssignedOnce E p i k ls (mk m) ∧ E.emptied (mk m) = mk m ∧
      (∀ b, p.base.vars b ≠ mk m) ∧ (∀ j, (p.base.els j).files ≠ some (mk m)) ∧
      ((∀ j ∈ E.members k, j ≠ i → (E.base.ctl j).var ≠ (E.base.ctl i).var) →
        ((run E p [.reset k ls, .tick]).base.els i).files = some (mk m) ∧
        (run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var = mk m)) ∧
    (E.newFiles = none → AssignedOnce E p i k ls (((p.base.els i).files.map E.emptied).getD E.base.J.null)) := by
  have hrs : Resets E p i := fun _ => ⟨by rw [hk]; simp, fun h => by rw [hk] at h; cases h⟩
  obtain ⟨w, s1, s2, h1, h2, h3, h4, h5⟩ := reset_handlers L h.idle h.lt h.form hrs ls h.allowed h.error
  unfold ResetVal at h1; rw [hc, hk] at h1; dsimp only at h1
  constructor
  · intro mk hm
    rcases h1 with ⟨mk', m, h6, h7, rfl⟩ | ⟨h6, _⟩
    · rw [hm] at h6; cases h6
      refine ⟨m, ⟨⟨s1, s2, h2, h3⟩, h4⟩, N.files_empty mk hm m, fun b hb' => (hb.vars b m h7).2 mk hm (by rw [hb', N.files_empty mk hm]),
        fun j hj => (hb.files j _ hj m h7).2 mk hm (N.files_empty mk hm m), fun ho => ?_⟩
      have hv : (run E p [.reset k ls, .tick]).base.vars (E.base.ctl i).var = mk m := by
        rcases h4 ho with h8 | h8
        · exact h8
        · exact N.files_only mk hm _ _ h8
      refine ⟨?_, hv⟩
      obtain ⟨t0, t1, _⟩ := reset_tick L h.idle k ls h.allowed h.error
      have h5 := h5 hc hk mk hm
      have hmt := reset_mounted h.idle k ls h.allowed
      have he := h.error
      rw [t1] at hv
      rw [t0] at he ⊢
      have hpd : (drain E (step E p (.reset k ls))).pend = [] :=
        drain_pend E _ (run_error E [.tick] (step E p (.reset k ls)) h.error)
      generalize drain E (step E p (.reset k ls)) = q at h5 hmt he hv hpd
      obtain ⟨_, t2, t3⟩ := tick_parts E q he
      rw [drain_nil E q hpd] at t2 t3
      have hfl : Mounted E (flush E q) ∧ (flush E q).base.vars = q.base.vars ∧ ((flush E q).base.els i).files = some (mk m) := by
        refine flushLoop_inv E (fun r => Mounted E r ∧ r.base.vars = q.base.vars ∧ (r.base.els i).files = some (mk m))
          (fun r _ _ g => ⟨mounted_update E g.1, g.2.1, ?_⟩) (fun j r _ _ _ _ g => ?_) (fun j cj r _ _ hj hcj _ g => ?_) (fun _ _ g => g)
          _ q ⟨hmt, rfl, h5⟩
        · show ((Pkg11Bindings05.updateContents E.base r.base).els i).files = _
          unfold Pkg11Bindings05.updateContents; dsimp only; split <;> exact g.2.2
        · obtain ⟨e1, _⟩ := Pkg11Bindings05.effect_vars_kind E.base false j { r.base with dirty := upd r.base.dirty j false } (L.noContent j)
          refine ⟨g.1, e1.trans g.2.1, ?_⟩
          rcases effect_files L.noContent false j { r.base with dirty := upd r.base.dirty j false } i with e | ⟨e, _, _, e2⟩
          · exact e.trans g.2.2
          · subst e; refine e2.trans ?_
            show some (r.base.vars _) = _; rw [g.2.1, hv]
        · obtain ⟨w', hw'⟩ := g.1 j cj hj hcj
          have := mounted_effect E g.1 j cj
          rw [selEffect_again E j cj r hw'] at this ⊢
          exact ⟨this, g.2.1, g.2.2⟩
      rw [t3, resyncAll_files, (drain_obs E _ (flush_obs E (by intro x hx; rw [hpd] at hx; cases hx))).1]
      exact hfl.2.2
    · rw [hm] at h6; cases h6
  · intro hm
    rcases h1 with ⟨_, _, h6, _⟩ | ⟨_, rfl⟩
    · rw [hm] at h6; cases h6
    · exact ⟨⟨s1, s2, h2, h3⟩, h4⟩

/-- **bind.form-reset.canceled**: if a listener of the `reset` event prevents its default action, whichever of the listeners
    it is, only the assignments of the listeners themselves happen: by the next tick no binding has assigned anything, and the
    variables have the values that the listeners gave them. The controls are as before the reset when it returns. -/
theorem form_reset_canceled (L : Laws E) {p : FPage V} (hp : Idle E p) (k : Nat) (ls : List (Lst V)) (hl : ls.any (·.prevent) = true)
    (hr : (run E p [.reset k ls, .tick]).base.error = none) :
    (step E p (.reset k ls)).base.els = p.base.els ∧ (step E p (.reset k ls)).sels = p.sels ∧
    (run E p [.reset k ls, .tick]).base.sets = p.base.sets ∧
    (run E p [.reset k ls, .tick]).base.vars = (callAll E ls p).base.vars := by
  have h1 : step E p (.reset k ls) = callAll E ls p := by
    unfold step; rw [ite_eq_right (by simp [hp.error]), memo_eq]; dsimp only
    unfold resetForm; dsimp only; rw [ite_eq_left hl]
  have hA := Assigned.callAll E ls p
  have h2 : (step E (callAll E ls p) .tick).base.error = none := by rw [← h1]; exact hr
  have h3 : run E p [.reset k ls, .tick] = tick E (callAll E ls p) := by
    show step E (step E p _) .tick = _; rw [h1]; exact (step_tick E _ h2).1
  rw [h3] at hr ⊢
  obtain ⟨a, b, _, _⟩ := tick_quiet L (hA.mounted hp.mounted) (hA.obs hp.pend) hr
  exact ⟨by rw [h1]; exact hA.els, by rw [h1]; exact hA.sels, b.trans hA.sets, a⟩

/-! ## New objects -/

omit [DecidableEq V] in
theorem BornP.drain (N : NewLaws E) {p : FPage V} (h : BornP E p) : BornP E (drain E p) :=
  drain_inv E (BornP E) (fun q m rest hq => by
    have h1 := (show BornP E (withPend (m :: rest) q) from hq).runPend N m
    rw [← runPend_pend] at h1; exact ⟨h1.vars, h1.files, h1.mems⟩) p h

theorem BornP.flush (L : Laws E) (N : NewLaws E) {p : FPage V} (h : BornP E p) : BornP E (flush E p) :=
  flushLoop_inv E (BornP E) (fun _ _ _ hq => hq.updateAll N) (fun j _ _ _ _ _ hq => hq.runEffect L false j)
    (fun j cj _ _ _ _ _ _ hq => hq.selEffect N j cj) (fun _ _ hq => hq.ofBase rfl (fun _ => rfl) (fun _ h => h) rfl) _ p h

theorem BornP.step (L : Laws E) (N : NewLaws E) {p : FPage V} (h : BornP E p) (s : Step V) (hs : OldStep E s) : BornP E (step E p s) := by
  have hpk : ∀ (q : FPage V) (j : Nat) (cj : SelCtl V) (ks : List Nat), BornP E q →
      BornP E (setSel j { q.sels j with opts := pick cj.mult ks (q.sels j).opts } q) :=
    fun q j cj ks hq => ⟨hq.vars, hq.files, oldMems_upd hq.mems ((hq.mems j).core (pick_core _ _ _))⟩
  unfold Pkg11Bindings06.step
  split
  · exact h
  rw [memo_eq]
  cases s with
  | assign b v => exact h.assign b v hs
  | user j x =>
    dsimp only; split
    · exact (h.edit j x hs).listener L N j
    · exact h
  | silent j x =>
    dsimp only; split
    · exact h.edit j x hs
    · exact h
  | pick j ks ev =>
    dsimp only; split
    · rename_i cj hj; split
      · unfold userPick; dsimp only; split
        · exact (hpk p j cj ks h).changeSel N j cj _
        · exact hpk p j cj ks h
      · exact h
    · exact h
  | reset k ls =>
    dsimp only; unfold resetForm; dsimp only
    have h1 := h.callAll ls hs
    split
    · exact h1
    · have h2 := h1.hostReset N k; exact ⟨h2.vars, h2.files, h2.mems⟩
  | flush => exact h.flush L N
  | tick =>
    have h1 := ((h.drain N).flush L N).drain N
    dsimp only; unfold tick; dsimp only; split
    · exact h1
    · exact h1.resync

/-- **In every page of a run the objects that the bindings create later are new**: no variable, no input and no option has one of
    them. -/
theorem reach_born (L : Laws E) (N : NewLaws E) {σ : Store V} {els : Nat → El V} (hσ : ∀ b, Older E 0 (σ b))
    (hf : ∀ j f, (els j).files = some f → Older E 0 f) (l : List (Step V)) (hl : ∀ s ∈ l, OldStep E s) :
    BornP E (run E (mount E σ els) l) := by
  have h0 : BornP E (start E σ els) := by
    refine ⟨hσ, hf, fun j => ?_⟩
    show OldMems E 0 ((start E σ els).sels j).opts
    cases hj : E.sel j with
    | none => unfold start; dsimp only; rw [hj]; intro o ho; cases ho
    | some cj =>
      rw [start_sel hj]
      refine OldMems.given ?_ (createSel_given E.S σ cj)
      intro o ho v hv
      obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp ho
      exact N.opts j cj σ 0 hj hσ kt hkt v hv
  have h1 : BornP E (setups E (start E σ els) E.base.n) :=
    setups_inv E (fun _ => BornP E) (fun j p _ he _ hp => hp.setup L N j he)
      (fun _ _ _ _ _ _ hp => hp.ofBase rfl (fun _ => rfl) (fun _ h => h) rfl) (fun _ _ _ _ hp => hp) _ h0 _ (Nat.le_refl _)
  have h2 : BornP E (mount E σ els) := by unfold mount; rw [memo_eq]; exact h1.flush L N
  generalize mount E σ els = p at h2
  induction l generalizing p with
  | nil => exact h2
  | cons s l ih => exact ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) _ (h2.step L N s (hl s List.mem_cons_self))

end

end SvelteRender.Pkg11Bindings06
