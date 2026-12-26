/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: what holds for a bound `select` in every page that a mount and a run give.

  * `SelInv`: the current value that the runtime remembers is the bound value, the option elements are those of the template, and
    the options that match the default value have the `selected` attribute, as far as no effect or microtask is still to come.
  * `Matched`: the options that match the current value are selected, likewise.
  * `BornP`: no variable, file input or option holds an object that the bindings have not created yet.
  * `reach_inv`: they hold after a mount and any run (`Matched` for the runs in which nothing changes the selection of a single
    `select`, and a `select` with `multiple` is changed only with a `change` event or a form reset).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Frame

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-! ## Updates of a select -/

theorem given_of_core {l l' : List (Opt V)} (h : l.map Opt.core = l'.map Opt.core) : l.map Opt.given = l'.map Opt.given :=
  map_of_core _ (fun _ => rfl) h

theorem all_seen {J : JsOps V} {l l' : List (Opt V)} (h : l'.map (Opt.seen J) = l.map (Opt.seen J)) (P : V → Bool → Prop)
    (hl : ∀ o ∈ l, P (o.ov J) o.dflt) : ∀ o ∈ l', P (o.ov J) o.dflt := by
  intro o ho
  have h1 : o.seen J ∈ l.map (Opt.seen J) := by rw [← h]; exact List.mem_map_of_mem ho
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h1
  have h2 : x.ov J = o.ov J := congrArg (·.2.2.1) he
  have h3 : x.dflt = o.dflt := congrArg (·.2.2.2) he
  rw [← h2, ← h3]; exact hl x hx

theorem ov_of_seen {J : JsOps V} {l l' : List (Opt V)} (h : l'.map (Opt.seen J) = l.map (Opt.seen J)) :
    l'.map (·.ov J) = l.map (·.ov J) := by
  have : ∀ l : List (Opt V), l.map (·.ov J) = (l.map (Opt.seen J)).map (·.2.2.1) := by intro l; rw [List.map_map]; rfl
  rw [this l', this l, h]

section
variable [DecidableEq V]

/-- The options of an updated `select` before its default value is applied. -/
def updatedOpts (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) : List (Opt V) :=
  if moved s.opts (c.opts σ) then askReset c.mult c.size1 (renderOpts S.J s.opts (c.opts σ)) else renderOpts S.J s.opts (c.opts σ)

theorem updatedOpts_core (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) :
    (updatedOpts S σ c s).map Opt.core = (renderOpts S.J s.opts (c.opts σ)).map Opt.core := by
  unfold updatedOpts; split
  · exact askReset_core _ _ _
  · rfl

/-- What an update does to a `select`: its options are the updated ones, with a default value that has changed applied. -/
theorem updateSel_cases (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) :
    (updateSel S σ c s).current = s.current ∧
    ((updateSel S σ c s).opts = updatedOpts S σ c s ∧ (updateSel S σ c s).dfltV = s.dfltV ∧
        (∀ f, c.dflt = some f → ∃ d, s.dfltV = some d ∧ S.J.strictEq d (f σ) = true) ∨
      ∃ f, c.dflt = some f ∧ (updateSel S σ c s).dfltV = some (f σ) ∧
        (updateSel S σ c s).opts = applyDefault S c.mult c.size1 true (f σ) (updatedOpts S σ c s)) := by
  unfold updateSel updatedOpts
  dsimp only
  cases hd : c.dflt with
  | none => exact ⟨rfl, .inl ⟨rfl, rfl, fun f h => by cases h⟩⟩
  | some f =>
    dsimp only
    cases hv : s.dfltV with
    | none => exact ⟨rfl, .inr ⟨f, rfl, rfl, rfl⟩⟩
    | some d =>
      dsimp only
      by_cases he : S.J.strictEq d (f σ) = true
      · exact ⟨by simp [he], .inl ⟨by simp [he], by simp [he], fun g hg => by cases hg; exact ⟨d, rfl, he⟩⟩⟩
      · exact ⟨by simp [he], .inr ⟨f, rfl, by simp [he], by simp [he]⟩⟩

theorem updateSel_given (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) :
    (updateSel S σ c s).opts.map Opt.given = (renderOpts S.J s.opts (c.opts σ)).map Opt.given := by
  rw [← given_of_core (updatedOpts_core S σ c s)]
  rcases (updateSel_cases S σ c s).2 with ⟨h, _⟩ | ⟨f, _, _, h⟩ <;> rw [h]
  exact applyDefault_map _ (fun _ => rfl) (fun _ _ => rfl) S _ _ _ _ _

theorem updateSel_fits (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) {ts} (h : FitsAll S.J ts s.opts) :
    FitsAll S.J (c.opts σ) (updateSel S σ c s).opts :=
  fitsAll_given (fits_render S.J s.opts (c.opts σ) (fitsAll_noAttr h)) (updateSel_given S σ c s)

/-- **An update that moves no option keeps the selection.** -/
theorem updateSel_sel (S : SelOps V) (σ : Store V) (c : SelCtl V) (s : Sel V) (hk : Keyed c)
    (hm : moved s.opts (c.opts σ) = false) : (updateSel S σ c s).opts.map (·.sel) = s.opts.map (·.sel) := by
  have h1 : updatedOpts S σ c s = renderOpts S.J s.opts (c.opts σ) := by unfold updatedOpts; rw [hm]; rfl
  rw [← render_sel S.J hm (hk σ), ← h1]
  rcases (updateSel_cases S σ c s).2 with ⟨h, _⟩ | ⟨f, _, _, h⟩ <;> rw [h]
  exact applyDefault_sel S _ _ _ _

theorem touched_moved {J : JsOps V} {os : List (Opt V)} {ts : List (V × OptT V)} (h : touched J os ts = false) :
    moved os ts = false := by
  unfold touched at h; rw [Bool.or_eq_false_iff] at h; exact h.1

/-- An update that the runtime does not observe keeps the option values. -/
theorem updateSel_ov (S : SelOps V) {σ σ' : Store V} {c : SelCtl V} {s : Sel V} (hs : Steady S.J c) (hk : Keyed c)
    (hf : FitsAll S.J (c.opts σ) s.opts) (ht : touched S.J s.opts (c.opts σ') = false) :
    (updateSel S σ' c s).opts.map (·.ov S.J) = s.opts.map (·.ov S.J) := by
  have h1 : updatedOpts S σ' c s = renderOpts S.J s.opts (c.opts σ') := by unfold updatedOpts; rw [touched_moved ht]; rfl
  rw [← ov_of_seen (quiet hs hk hf ht), ← h1]
  rcases (updateSel_cases S σ' c s).2 with ⟨h, _⟩ | ⟨f, _, _, h⟩ <;> rw [h]
  exact applyDefault_ov S _ _ _ _ _

end

/-! ## The invariants -/

/-- What holds for the `select` `i` with the template `c` (see the header). -/
structure SelInv (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : Prop where
  cur : p.base.dirty i = true ∨ ∃ w, (p.sels i).current = some w ∧ Is E.base.J w (p.base.vars (E.base.ctl i).var)
  fit : ∃ σ, (p.base.stale = false → p.base.vars = σ) ∧ FitsAll E.base.J (c.opts σ) (p.sels i).opts
  marked : Steady E.base.J c → ∀ f, c.dflt = some f → ∃ d, (p.sels i).dfltV = some d ∧
    (p.base.stale = false → Is E.base.J d (f p.base.vars)) ∧
    (dfltValid E.S c.mult d = true → .observe i ∈ p.pend ∨ ∀ o ∈ (p.sels i).opts, o.dflt = dfltMatch E.S c.mult d o)

/-- The options that match the current value are selected (sec-selectoptions), unless the effect is scheduled, or the runtime
    has still to look at changed options, or to run the reset handlers of the form. -/
def Matched (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : Prop :=
  p.base.dirty i = true ∨ .observe i ∈ p.pend ∨ (∃ k, E.form i = some k ∧ .handlers k ∈ p.pend) ∨
    ∃ w, (p.sels i).current = some w ∧ (Settable E.S c.mult w → (p.sels i).opts.map (·.sel) = wanted E.S c.mult w (p.sels i).opts)

/-- `Matched`, and no reset of the form of a single `select` is pending. -/
structure MInv (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : Prop where
  matched : Matched E i c p
  single : c.mult = false → ∀ k, E.form i = some k → .handlers k ∉ p.pend

theorem SelInv.keep {E : FEnv V} {i : Nat} {c : SelCtl V} {p q : FPage V} (h : SelInv E i c p) (k : Keep E i p q) : SelInv E i c q := by
  refine ⟨?_, ?_, fun hs f hf => ?_⟩
  · cases hd : q.base.dirty i with
    | true => exact .inl rfl
    | false =>
      obtain ⟨h1, h2⟩ := k.base.dirty hd
      rcases h.cur with h3 | ⟨w, h3, h4⟩
      · rw [h1] at h3; cases h3
      · exact .inr ⟨w, by rw [k.sels]; exact h3, by rw [h2]; exact h4⟩
  · obtain ⟨σ, h1, h2⟩ := h.fit
    refine ⟨σ, fun hst => ?_, by rw [k.sels]; exact h2⟩
    obtain ⟨h3, h4⟩ := k.base.stale hst
    rw [h4]; exact h1 h3
  · obtain ⟨d, h1, h2, h3⟩ := h.marked hs f hf
    refine ⟨d, by rw [k.sels]; exact h1, fun hst => ?_, fun hv => ?_⟩
    · obtain ⟨h4, h5⟩ := k.base.stale hst; rw [h5]; exact h2 h4
    · rcases h3 hv with h4 | h4
      · exact .inl (k.obs h4)
      · right; rw [k.sels]; exact h4

theorem MInv.keep {E : FEnv V} {i : Nat} {c : SelCtl V} {p q : FPage V} (h : MInv E i c p) (k : Keep E i p q) : MInv E i c q := by
  refine ⟨?_, fun hm j hj hin => h.single hm j hj ((k.hand j hj).mpr hin)⟩
  cases hd : q.base.dirty i with
  | true => exact .inl hd
  | false =>
    obtain ⟨h1, _⟩ := k.base.dirty hd
    rcases h.matched with h2 | h2 | ⟨j, h2, h3⟩ | h2
    · rw [h1] at h2; cases h2
    · exact .inr (.inl (k.obs h2))
    · exact .inr (.inr (.inl ⟨j, h2, (k.hand j h2).mp h3⟩))
    · right; right; right; rw [k.sels]; exact h2

/-- The marks and the fit depend only on the cores of the options. -/
theorem marks_core {S : SelOps V} {m : Bool} {d : V} {l l' : List (Opt V)} (h : l'.map Opt.core = l.map Opt.core)
    (hl : ∀ o ∈ l, o.dflt = dfltMatch S m d o) : ∀ o ∈ l', o.dflt = dfltMatch S m d o := by
  intro o ho
  have h1 : o.core ∈ l.map Opt.core := by rw [← h]; exact List.mem_map_of_mem ho
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h1
  rw [← dfltMatch_core S m d o, ← he, dfltMatch_core, ← hl x hx]; exact (dflt_of_core he).symm

/-- A change of the `select` `i` that keeps the cores of its options and its default value, while the page of the inputs only sets
    variables. -/
theorem SelInv.change {E : FEnv V} {i : Nat} {c : SelCtl V} {p q : FPage V} (h : SelInv E i c p)
    (hcur : q.base.dirty i = true ∨ ∃ w, (q.sels i).current = some w ∧ Is E.base.J w (q.base.vars (E.base.ctl i).var))
    (hst : q.base.stale = false → p.base.stale = false ∧ q.base.vars = p.base.vars)
    (hcore : (q.sels i).opts.map Opt.core = (p.sels i).opts.map Opt.core) (hdv : (q.sels i).dfltV = (p.sels i).dfltV)
    (hp : .observe i ∈ p.pend → .observe i ∈ q.pend) : SelInv E i c q := by
  refine ⟨hcur, ?_, fun hs f hf => ?_⟩
  · obtain ⟨σ, h1, h2⟩ := h.fit
    exact ⟨σ, fun h3 => by rw [(hst h3).2]; exact h1 (hst h3).1, fitsAll_given h2 (given_of_core hcore)⟩
  · obtain ⟨d, h1, h2, h3⟩ := h.marked hs f hf
    refine ⟨d, by rw [hdv]; exact h1, fun h4 => by rw [(hst h4).2]; exact h2 (hst h4).1, fun hv => ?_⟩
    rcases h3 hv with h4 | h4
    · exact .inl (hp h4)
    · exact .inr (marks_core hcore h4)

/-! ## Objects that do not exist yet -/

/-- The remembered values of options are older than the counter. -/
def OldMems (E : FEnv V) (k : Nat) (os : List (Opt V)) : Prop := ∀ o ∈ os, ∀ v, o.mem = some v → Older E k v

theorem OldMems.core {E : FEnv V} {k : Nat} {l l' : List (Opt V)} (h : OldMems E k l) (hc : l'.map Opt.core = l.map Opt.core) :
    OldMems E k l' := by
  intro o ho v hv
  have h1 : o.core ∈ l.map Opt.core := by rw [← hc]; exact List.mem_map_of_mem ho
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h1
  exact h x hx v (by rw [mem_of_core he]; exact hv)

theorem OldMems.given {E : FEnv V} {k : Nat} {l l' : List (Opt V)} (h : OldMems E k l) (hc : l'.map Opt.given = l.map Opt.given) :
    OldMems E k l' := by
  intro o ho v hv
  have h1 : o.given ∈ l.map Opt.given := by rw [← hc]; exact List.mem_map_of_mem ho
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h1
  exact h x hx v ((congrArg (·.2.2.2.1) he).trans hv)

/-- **No object is used before a binding creates it**: the variables, the files of the inputs and the values of the options
    are none of the arrays and FileLists that the bindings have still to create. -/
structure BornP (E : FEnv V) (p : FPage V) : Prop where
  vars : ∀ b, Older E p.fresh (p.base.vars b)
  files : ∀ i f, (p.base.els i).files = some f → Older E p.fresh f
  mems : ∀ i, OldMems E p.fresh (p.sels i).opts

theorem BornP.setv {E : FEnv V} {p : FPage V} (h : BornP E p) (b : Nat) (v : V) (hv : Older E p.fresh v) : BornP E (setv E b v p) := by
  refine ⟨fun b' => ?_, fun i f hf => h.files i f ?_, h.mems⟩
  · show Older E p.fresh ((setVar E.base b v p.base).vars b')
    by_cases hb : b' = b
    · subst hb
      rcases Pkg11Bindings05.setVar_vars' E.base b' v p.base with h1 | ⟨_, h1⟩ <;> rw [h1]
      · exact hv
      · exact h.vars b'
    · rw [Pkg11Bindings05.setVar_other _ _ _ _ _ hb]; exact h.vars b'
  · have : (setVar E.base b v p.base).els = p.base.els := Pkg11Bindings05.setVar_els _ _ _ _
    show (p.base.els i).files = some f
    rw [← this]; exact hf

/-- Raises the counter. -/
theorem BornP.bump {E : FEnv V} {p : FPage V} (h : BornP E p) (k : Nat) (hk : p.fresh ≤ k) : BornP E { p with fresh := k } :=
  ⟨fun b => (h.vars b).mono hk, fun i f hf => (h.files i f hf).mono hk, fun i o ho v hv => (h.mems i o ho v hv).mono hk⟩

theorem BornP.ofBase {E : FEnv V} {p q : FPage V} (h : BornP E p) (hv : q.base.vars = p.base.vars)
    (hf : ∀ i, (q.base.els i).files = (p.base.els i).files) (hs : ∀ i, OldMems E p.fresh (p.sels i).opts → OldMems E p.fresh (q.sels i).opts)
    (hn : q.fresh = p.fresh) : BornP E q :=
  ⟨fun b => by rw [hn, hv]; exact h.vars b, fun i f h1 => by rw [hn]; exact h.files i f (by rw [← hf]; exact h1),
    fun i => by rw [hn]; exact hs i (h.mems i)⟩

theorem ov_older {E : FEnv V} (N : NewLaws E) {k : Nat} {os : List (Opt V)} (h : OldMems E k os) {o : Opt V} (ho : o ∈ os) :
    Older E k (o.ov E.base.J) := by
  unfold Opt.ov
  cases hm : o.mem with
  | some v => exact h o ho v hm
  | none => exact (N.str _).mono (Nat.zero_le _)

theorem readSel_older {E : FEnv V} (N : NewLaws E) {k : Nat} (m : Bool) (q : Opt V → Bool) {os : List (Opt V)} (h : OldMems E k os) :
    Older E (k + 1) (readSel E.base.J (E.newArr k) m q os) := by
  unfold readSel
  split
  · exact newArr_older N k _
  · split
    · rename_i o ho; exact (ov_older N h (List.mem_of_find?_eq_some ho)).mono (Nat.le_succ k)
    · split
      · rename_i o ho; exact (ov_older N h (List.mem_of_find?_eq_some ho)).mono (Nat.le_succ k)
      · exact N.null.mono (Nat.zero_le _)

theorem oldMems_upd {E : FEnv V} {k : Nat} {f : Nat → Sel V} {i : Nat} {s : Sel V} (h : ∀ i, OldMems E k (f i).opts)
    (hs : OldMems E k s.opts) (j : Nat) : OldMems E k (upd f i s j).opts := by
  by_cases hj : j = i
  · subst hj; rw [Pkg11Bindings05.upd_same]; exact hs
  · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]; exact h j

theorem BornP.changeSel {E : FEnv V} (N : NewLaws E) {p : FPage V} (h : BornP E p) (i : Nat) (c : SelCtl V) (q : Opt V → Bool) :
    BornP E (changeSel E i c q p) := by
  have h1 := (h.bump (p.fresh + 1) (Nat.le_succ _)).setv (E.base.ctl i).var _ (readSel_older N c.mult q (h.mems i))
  exact ⟨h1.vars, h1.files, oldMems_upd (f := p.sels) (i := i) (s := { p.sels i with current := some (readSel E.base.J (E.newArr p.fresh) c.mult q
    (p.sels i).opts) }) h1.mems (h1.mems i)⟩

theorem BornP.selEffect {E : FEnv V} (N : NewLaws E) {p : FPage V} (h : BornP E p) (i : Nat) (c : SelCtl V) :
    BornP E (selEffect E i c p) := by
  unfold Pkg11Bindings06.selEffect; dsimp only
  have ho : OldMems E p.fresh (selectOptions E.S c.mult (p.base.vars (E.base.ctl i).var) (p.sels i).current.isNone (p.sels i).opts).1 :=
    (h.mems i).core (selectOptions_core _ _ _ _ _)
  have h1 : ∀ w, ∀ j, OldMems E p.fresh (upd p.sels i { p.sels i with
      opts := (selectOptions E.S c.mult (p.base.vars (E.base.ctl i).var) (p.sels i).current.isNone (p.sels i).opts).1, current := w } j).opts :=
    fun w => oldMems_upd h.mems ho
  split
  · refine BornP.setv ?_ _ _ ?_
    · refine ⟨fun b => (h.vars b).mono (Nat.le_succ _), fun j f hf => (h.files j f hf).mono (Nat.le_succ _), fun j o ho' v hv => ?_⟩
      have h2 := oldMems_upd (i := i) (s := { (upd p.sels i { p.sels i with
        opts := (selectOptions E.S c.mult (p.base.vars (E.base.ctl i).var) (p.sels i).current.isNone (p.sels i).opts).1,
        current := some (p.base.vars (E.base.ctl i).var) } i) with current := some (readSel E.base.J (E.newArr p.fresh) c.mult (·.sel)
        (selectOptions E.S c.mult (p.base.vars (E.base.ctl i).var) (p.sels i).current.isNone (p.sels i).opts).1) }) (h1 (some (p.base.vars (E.base.ctl i).var)))
        (h1 (some (p.base.vars (E.base.ctl i).var)) i) j
      exact (h2 o ho' v hv).mono (Nat.le_succ _)
    · exact readSel_older N c.mult _ ho
  · exact ⟨h.vars, h.files, h1 _⟩

theorem BornP.observe {E : FEnv V} {p : FPage V} (h : BornP E p) (i : Nat) (c : SelCtl V) : BornP E (observe E i c p) := by
  have hd : ∀ d, OldMems E p.fresh (applyDefault E.S c.mult c.size1 false d (p.sels i).opts) := fun d =>
    (h.mems i).given (applyDefault_map _ (fun _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _)
  have key : ∀ os, OldMems E p.fresh os → BornP E (match (p.sels i).current with
      | some v => { p with sels := upd p.sels i { p.sels i with opts := (selectOptions E.S c.mult v false os).1 }, warns := if (selectOptions E.S c.mult v false os).2 then p.warns ++ [i] else p.warns }
      | none => { p with sels := upd p.sels i { p.sels i with opts := os } }) := by
    intro os hos
    split
    · exact ⟨h.vars, h.files, oldMems_upd h.mems (hos.core (selectOptions_core _ _ _ _ _))⟩
    · exact ⟨h.vars, h.files, oldMems_upd h.mems hos⟩
  unfold Pkg11Bindings06.observe; dsimp only
  refine key (withDefault E c (p.sels i)) ?_
  unfold withDefault; split
  · exact hd _
  · exact h.mems i

theorem conv_older {E : FEnv V} (N : NewLaws E) (e : El V) (s : String) (k : Nat) : Older E k (e.conv E.base.J s) := by
  unfold El.conv toBound
  split
  · split
    · exact N.null.mono (Nat.zero_le _)
    · exact (N.num _).mono (Nat.zero_le _)
  · exact (N.str _).mono (Nat.zero_le _)

theorem BornP.handler {E : FEnv V} (N : NewLaws E) {p : FPage V} (h : BornP E p) (i : Nat) : BornP E (handler E p i) := by
  unfold Pkg11Bindings06.handler; dsimp only
  split
  · exact h.changeSel N i _ _
  · split
    · split
      · exact h.ofBase rfl (fun _ => rfl) (fun _ h => h) rfl
      · exact (h.setv _ _ (conv_older N _ _ _)).ofBase rfl (fun _ => rfl) (fun _ h => h) rfl
    · exact h.setv _ _ ((N.bool _).mono (Nat.zero_le _))
    · refine (h.bump (p.fresh + 1) (Nat.le_succ _)).setv _ _ ?_
      split
      · exact newArr_older N _ _
      · exact N.null.mono (Nat.zero_le _)
    · cases hm : E.newFiles with
      | none =>
        dsimp only
        have h1 : BornP E { p with base := setEl i (p.base.els i) p.base, fresh := p.fresh + 1 } := by
          refine (h.bump (p.fresh + 1) (Nat.le_succ _)).ofBase rfl (fun j => ?_) (fun _ h => h) rfl
          show (upd p.base.els i (p.base.els i) j).files = _
          by_cases hj : j = i
          · subst hj; rw [Pkg11Bindings05.upd_same]
          · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]
        refine h1.setv _ _ ?_
        cases hf : (p.base.els i).files with
        | none => exact N.null.mono (Nat.zero_le _)
        | some f => exact (h.files i f hf).mono (Nat.le_succ _)
      | some mk =>
        dsimp only
        have hk := newFiles_older N hm p.fresh
        have h1 : BornP E { p with base := setEl i { p.base.els i with files := some (mk p.fresh) } p.base, fresh := p.fresh + 1 } := by
          refine ⟨fun b => (h.vars b).mono (Nat.le_succ _), fun j f hf => ?_, fun j o ho v hv => (h.mems j o ho v hv).mono (Nat.le_succ _)⟩
          have hf : (upd p.base.els i { p.base.els i with files := some (mk p.fresh) } j).files = some f := hf
          by_cases hj : j = i
          · subst hj; rw [Pkg11Bindings05.upd_same] at hf; cases hf; exact hk
          · rw [Pkg11Bindings05.upd_other _ _ _ _ hj] at hf; exact (h.files j f hf).mono (Nat.le_succ _)
        exact h1.setv _ _ hk
    · exact h
    · exact h

theorem BornP.foldl {E : FEnv V} {α : Type} {f : FPage V → α → FPage V} (l : List α) (hf : ∀ p, ∀ a ∈ l, BornP E p → BornP E (f p a))
    {p : FPage V} (h : BornP E p) : BornP E (l.foldl f p) := by
  induction l generalizing p with
  | nil => exact h
  | cons a l ih => exact ih (fun p b hb => hf p b (List.mem_cons_of_mem _ hb)) (hf p a List.mem_cons_self h)

theorem BornP.runPend {E : FEnv V} (N : NewLaws E) {p : FPage V} (h : BornP E p) (m : Pend) : BornP E (runPend E p m) := by
  cases m with
  | observe i => unfold Pkg11Bindings06.runPend; dsimp only; split
                 · exact h.observe i _
                 · exact h
  | handlers k => rw [runPend_handlers]; exact .foldl _ (fun p i _ h => h.handler N i) h

/-- A binding effect of an input leaves the files, or gives the input the bound value (sec-bindfiles step 4). -/
theorem effect_files {E : Env V} (hc : ∀ i q, (E.ctl i).kind ≠ .content q) (h : Bool) (i : Nat) (p : Page V) (j : Nat) :
    ((Pkg11Bindings05.effectBody E h i p).els j).files = (p.els j).files ∨
      (j = i ∧ (E.ctl i).kind = .files ∧ E.H.isFileList (p.vars (E.ctl i).var) = true ∧
        ((Pkg11Bindings05.effectBody E h i p).els j).files = some (p.vars (E.ctl i).var)) := by
  have hck : ∀ c, ((setChecked i c p).els j).files = (p.els j).files := by
    intro c; rcases Pkg11Bindings05.setChecked_form i c p j with h | ⟨d, h⟩ <;> rw [h]
  unfold Pkg11Bindings05.effectBody; dsimp only
  split
  · split
    · rename_i e' he
      left
      show (upd p.els i e' j).files = _
      by_cases hj : j = i
      · subst hj; rw [Pkg11Bindings05.upd_same]
        rcases Pkg11Bindings05.valueEffect_ok he with ⟨h1, _⟩ | ⟨s, _, h1⟩ <;> rw [h1]
        unfold El.setVal; split <;> rfl
      · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]
    · exact .inl rfl
  · exact .inl (hck _)
  · split
    · exact .inl rfl
    · exact .inl (hck _)
  · rename_i hk
    by_cases hj : j = i
    · subst hj
      cases hf : E.H.isFileList (p.vars (E.ctl j).var) with
      | true => right; refine ⟨rfl, hk, rfl, ?_⟩; simp [setEl, Pkg11Bindings05.filesEffect, hf]
      | false => left; simp [setEl, Pkg11Bindings05.filesEffect, hf]
    · left; simp [setEl, hj]
  · rename_i q hq; exact absurd hq (hc i q)
  · exact .inl rfl

theorem BornP.runEffect {E : FEnv V} (L : Laws E) {p : FPage V} (h : BornP E p) (hy : Bool) (i : Nat) :
    BornP E { p with base := Pkg11Bindings05.runEffect E.base hy i p.base } := by
  unfold Pkg11Bindings05.runEffect
  obtain ⟨h1, _⟩ := Pkg11Bindings05.effect_vars_kind E.base hy i { p.base with dirty := upd p.base.dirty i false } (L.noContent i)
  refine ⟨fun b => ?_, fun j f hf => ?_, h.mems⟩
  · show Older E p.fresh ((Pkg11Bindings05.effectBody E.base hy i _).vars b)
    rw [h1]; exact h.vars b
  · rcases effect_files L.noContent hy i { p.base with dirty := upd p.base.dirty i false } j with h2 | ⟨_, _, _, h2⟩
    · exact h.files j f (h2.symm.trans hf)
    · have h3 : some (p.base.vars (E.base.ctl i).var) = some f := h2.symm.trans hf
      cases h3; exact h.vars _

theorem BornP.setup {E : FEnv V} (L : Laws E) (N : NewLaws E) {p : FPage V} (h : BornP E p) (i : Nat) (he : p.base.error = none) :
    BornP E { p with base := Pkg11Bindings05.setup E.base false i p.base } := by
  rw [Pkg11Bindings05.setup_eq E.base false i p.base he]
  have h1 : BornP E { p with base := Pkg11Bindings05.setupPre E.base false i p.base } := by
    rcases setupPre_client E.base i p.base with h1 | ⟨w, hw, h1⟩ <;> rw [h1]
    · exact h
    · refine h.setv _ w ?_
      unfold Pkg11Bindings05.setupValue at hw; dsimp only at hw
      split at hw
      · unfold Pkg11Bindings05.valueSetup at hw
        split at hw
        · cases hw; exact conv_older N _ _ _
        · cases hw
      · unfold Pkg11Bindings05.checkedSetup at hw
        split at hw
        · cases hw; exact (N.bool _).mono (Nat.zero_le _)
        · cases hw
      · simp at hw
      · cases hw
  exact h1.runEffect L false i

section
variable [DecidableEq V]

omit [DecidableEq V] in
theorem updOpt_mem (J : JsOps V) (t : OptT V) (o : Opt V) : (updOpt J t o).mem = o.mem ∨ (updOpt J t o).mem = t.mem := by
  have : ∀ (k : Bool) (a b : Option V), (if k then a else b) = a ∨ (if k then a else b) = b := by
    intro k a b; cases k <;> simp
  exact this _ _ _

theorem updateSel_oldMems {E : FEnv V} {k : Nat} {i : Nat} {c : SelCtl V} (N : NewLaws E) (hc : E.sel i = some c) {σ : Store V}
    (hσ : ∀ b, Older E k (σ b)) {s : Sel V} (h : OldMems E k s.opts) : OldMems E k (updateSel E.S σ c s).opts := by
  refine OldMems.given ?_ (updateSel_given E.S σ c s)
  intro o ho v hv
  unfold renderOpts at ho
  obtain ⟨kt, hkt, he⟩ := List.mem_map.mp ho
  have ht := N.opts i c σ k hc hσ kt hkt
  split at he
  · rename_i x hx
    rw [← he] at hv
    rcases updOpt_mem E.S.J kt.2 x with h1 | h1 <;> rw [h1] at hv
    · exact h x (List.mem_of_find?_eq_some hx) v hv
    · exact ht v hv
  · rw [← he] at hv; exact ht v hv

theorem BornP.updateAll {E : FEnv V} (N : NewLaws E) {p : FPage V} (h : BornP E p) : BornP E (updateAll E p) := by
  refine ⟨h.vars, fun j f hf => ?_, fun j => ?_⟩
  · refine h.files j f (Eq.trans ?_ hf)
    show _ = ((Pkg11Bindings05.updateContents E.base p.base).els j).files
    unfold Pkg11Bindings05.updateContents; dsimp only; split <;> rfl
  · unfold Pkg11Bindings06.updateAll; dsimp only
    split
    · rename_i c hc
      split
      · exact updateSel_oldMems N hc h.vars (h.mems j)
      · exact h.mems j
    · exact h.mems j

/-! ## The invariants through the parts of the machine -/

/-- The page and a `select` of it: `SelInv`, and, where `qt` holds, `BornP` and `MInv`. -/
structure Inv (E : FEnv V) (i : Nat) (c : SelCtl V) (qt : Prop) (p : FPage V) : Prop where
  sel : SelInv E i c p
  born : qt → BornP E p
  quiet : qt → MInv E i c p

variable {E : FEnv V} {i : Nat} {c : SelCtl V} {qt : Prop}

omit [DecidableEq V] in
theorem Inv.keep {p q : FPage V} (h : Inv E i c qt p) (k : Keep E i p q) (hb : qt → BornP E q) : Inv E i c qt q :=
  ⟨h.sel.keep k, hb, fun hq => (h.quiet hq).keep k⟩

omit [DecidableEq V] in
/-- The listener of the `select` `i` keeps `SelInv`. -/
theorem SelInv.changeSel {p : FPage V} (h : SelInv E i c p) (q : Opt V → Bool) : SelInv E i c (changeSel E i c q p) := by
  refine h.change (.inr ?_) (setVar_stale E.base _ _ p.base) ?_ ?_ id
  · refine ⟨readSel E.base.J (E.newArr p.fresh) c.mult q (p.sels i).opts, ?_, Pkg11Bindings05.setVar_vars _ _ _ _⟩
    simp [Pkg11Bindings06.changeSel]
  · simp [Pkg11Bindings06.changeSel, Pkg11Bindings06.setv]
  · simp [Pkg11Bindings06.changeSel, Pkg11Bindings06.setv]

omit [DecidableEq V] in
/-- After the listener of a `select` with `multiple`, its effect is scheduled: the array is new (bind.select.multiple). -/
theorem changeSel_dirty (N : NewLaws E) (hi : i < E.base.n) (hm : c.mult = true) {p : FPage V} (hb : BornP E p) (q : Opt V → Bool) :
    (changeSel E i c q p).base.dirty i = true := by
  show (setVar E.base _ (readSel _ _ _ _ _) p.base).dirty i = true
  unfold readSel; rw [ite_eq_left hm]
  unfold setVar; rw [ite_eq_right (by rw [new_ne N (hb.vars _)]; simp)]
  simp [hi]

omit [DecidableEq V] in
theorem changeSel_pend (E : FEnv V) (i : Nat) (c : SelCtl V) (q : Opt V → Bool) (p : FPage V) : (changeSel E i c q p).pend = p.pend := rfl

omit [DecidableEq V] in
theorem readSel_first {J : JsOps V} {arr : List V → V} {m : Bool} (hm : m = false) {os : List (Opt V)} (ha : os.any (·.sel) = true)
    {w : V} (hw : w = readSel J arr m (·.sel) os) : ∃ o ∈ os, w = o.ov J := by
  unfold readSel at hw; rw [ite_eq_right (by simp [hm])] at hw
  cases hf : os.find? (·.sel) with
  | some o => rw [hf] at hw; exact ⟨o, List.mem_of_find?_eq_some hf, hw⟩
  | none =>
    obtain ⟨o, ho, hs⟩ := List.any_eq_true.mp ha
    have := List.find?_eq_none.mp hf o ho; rw [hs] at this; simp at this

omit [DecidableEq V] in
theorem choose_any (q : Opt V → Bool) (os : List (Opt V)) : (choose q os).any (·.sel) = os.any q := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    unfold choose; split
    · rename_i h; simp [h]
    · rename_i h; rw [List.any_cons, ih, List.any_cons]; simp [Opt.off, h]

omit [DecidableEq V] in
theorem firstOnly_none (q : Opt V → Bool) (os : List (Opt V)) (h : ∀ o ∈ os, q o = false) : firstOnly q os = os.map (fun _ => false) := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    unfold firstOnly; rw [ite_eq_right (by simp [h a List.mem_cons_self]), ih (fun o ho => h o (List.mem_cons_of_mem _ ho))]; rfl

omit [DecidableEq V] in
theorem Inv.selEffect (L : Laws E) (hN : qt → NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) {j : Nat} {cj : SelCtl V}
    (hj : E.sel j = some cj) {p : FPage V} (h : Inv E i c qt p) : Inv E i c qt (selEffect E j cj p) := by
  have hb : qt → BornP E (Pkg11Bindings06.selEffect E j cj p) := fun hq => (h.born hq).selEffect (hN hq) j cj
  by_cases hij : i = j
  · subst hij
    rw [hc] at hj; cases hj
    let v := p.base.vars (E.base.ctl i).var
    let r := selectOptions E.S c.mult v (p.sels i).current.isNone (p.sels i).opts
    have hcore : r.1.map Opt.core = (p.sels i).opts.map Opt.core := selectOptions_core _ _ _ _ _
    have hcase : (∃ w, Pkg11Bindings06.selEffect E i c p = setv E (E.base.ctl i).var w { p with
          base := { p.base with dirty := upd p.base.dirty i false }
          sels := upd (upd p.sels i { p.sels i with opts := r.1, current := some v }) i
            { (upd p.sels i { p.sels i with opts := r.1, current := some v } i) with current := some w }
          warns := if r.2 then p.warns ++ [i] else p.warns, fresh := p.fresh + 1 } ∧ E.isUndef v = true ∧
          w = readSel E.base.J (E.newArr p.fresh) c.mult (·.sel) r.1 ∧ r.1.any (·.sel) = true) ∨
        (Pkg11Bindings06.selEffect E i c p = { p with
          base := { p.base with dirty := upd p.base.dirty i false }
          sels := upd p.sels i { p.sels i with opts := r.1, current := some v }
          warns := if r.2 then p.warns ++ [i] else p.warns } ∧
          ¬((p.sels i).current.isNone = true ∧ E.isUndef v = true ∧ r.1.any (·.sel) = true)) := by
      unfold Pkg11Bindings06.selEffect; dsimp only
      split
      · rename_i hu; simp only [Bool.and_eq_true] at hu
        exact .inl ⟨_, rfl, hu.1.2, rfl, hu.2⟩
      · rename_i hu; simp only [Bool.and_eq_true, and_assoc] at hu; exact .inr ⟨rfl, hu⟩
    rcases hcase with ⟨w, he, hu, hw, ha⟩ | ⟨he, hu⟩
    · rw [he] at hb ⊢
      refine ⟨h.sel.change (.inr ⟨w, by simp [setv], Pkg11Bindings05.setVar_vars _ _ _ _⟩) (setVar_stale E.base _ _ _)
        (by simpa [setv] using hcore) (by simp [setv]) id, hb, fun hq => ?_⟩
      refine ⟨?_, (h.quiet hq).single⟩
      -- the assignment schedules the effect again, or the value is strictly equal to undefined
      show Matched E i c _
      cases hm : c.mult with
      | true =>
        left
        show (setVar E.base _ w _).dirty i = true
        have hbo := (h.born hq).vars (E.base.ctl i).var
        rw [hw]; unfold readSel; rw [ite_eq_left hm]
        unfold setVar; rw [ite_eq_right (by dsimp only; rw [new_ne (hN hq) hbo]; simp)]
        simp [hi]
      | false =>
        cases hs : E.base.J.strictEq w v with
        | false =>
          left
          show (setVar E.base _ w _).dirty i = true
          unfold setVar; rw [ite_eq_right (by dsimp only; show ¬ E.base.J.strictEq w v = true; rw [hs]; simp)]
          simp [hi]
        | true =>
          have hwv : w = v := L.undef_only v w hu hs
          have hsel : r.1.map (·.sel) = wanted E.S c.mult v r.1 := by
            rw [wanted_ov E.S c.mult v (map_of_core _ (fun _ => rfl) hcore)]
            -- the first selected option has the value undefined, so SelectOptions has selected it
            have hany : (p.sels i).opts.any (fun o => E.base.J.same (o.ov E.base.J) v) = true := by
              obtain ⟨o, ho, hov⟩ := readSel_first hm ha hw
              have h1 : o.core ∈ (p.sels i).opts.map Opt.core := by rw [← hcore]; exact List.mem_map_of_mem ho
              obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h1
              rw [List.any_eq_true]
              exact ⟨x, hx, by rw [ov_of_core E.base.J hxe, ← hov, hwv]; exact L.same_refl v⟩
            show (selectOptions E.S c.mult v _ _).1.map _ = _
            unfold selectOptions wanted
            simp only [hm, Bool.false_eq_true, ite_false]
            have hany : (p.sels i).opts.any (fun o => E.S.J.same (o.ov E.S.J) v) = true := hany
            simp only [hany, Bool.true_or, ite_true]
            exact choose_sel _ _
          refine .inr (.inr (.inr ⟨w, by simp [setv], fun _ => ?_⟩))
          simp only [setv, Pkg11Bindings05.upd_same]
          rw [hwv]; exact hsel
    · rw [he] at hb ⊢
      refine ⟨h.sel.change (.inr ⟨v, by simp, .inl rfl⟩) (fun h => ⟨h, rfl⟩) (by simpa using hcore) (by simp) id, hb, fun hq => ?_⟩
      refine ⟨.inr (.inr (.inr ⟨v, by simp, fun hset => ?_⟩)), (h.quiet hq).single⟩
      simp only [Pkg11Bindings05.upd_same]
      rw [wanted_ov E.S c.mult v (map_of_core _ (fun _ => rfl) hcore)]
      by_cases hcs : c.mult = false ∧ (p.sels i).current.isNone = true ∧ E.isUndef v = true
      · obtain ⟨hm, h1, h2⟩ := hcs
        have h3 : r.1.any (·.sel) = false := by
          cases h4 : r.1.any (·.sel) with
          | false => rfl
          | true => exact absurd ⟨h1, h2, h4⟩ hu
        have h5 : ∀ o ∈ (p.sels i).opts, E.S.J.same (o.ov E.S.J) v = false := by
          intro o ho
          cases h6 : E.S.J.same (o.ov E.S.J) v with
          | false => rfl
          | true =>
            have h7 : (p.sels i).opts.any (fun o => E.S.J.same (o.ov E.S.J) v) = true := List.any_eq_true.mpr ⟨o, ho, h6⟩
            have h8 : r.1 = choose (fun o => E.S.J.same (o.ov E.S.J) v) (p.sels i).opts := by
              show (selectOptions E.S c.mult v _ _).1 = _
              unfold selectOptions; simp only [hm, Bool.false_eq_true, ite_false, h7, Bool.true_or, ite_true]
            rw [h8, choose_any, h7] at h3; cases h3
        have h9 : r.1.map (·.sel) = r.1.map (fun _ => false) :=
          List.map_congr_left (fun o ho => by simpa using List.any_eq_false.mp h3 o ho)
        have h10 : r.1.length = (p.sels i).opts.length := by simpa using congrArg List.length hcore
        rw [h9]; unfold wanted; simp only [hm, Bool.false_eq_true, ite_false]
        rw [firstOnly_none _ _ h5, List.map_const', List.map_const', h10]
      · refine selectOptions_sel E.S c.mult v _ _ hset (fun hm => ?_)
        cases h1 : (p.sels i).current.isNone with
        | false => exact .inl rfl
        | true =>
          right
          cases h2 : E.S.isUndef v with
          | false => rfl
          | true => exact absurd ⟨hm, h1, h2⟩ hcs
  · exact h.keep (.selEffect E hi hij cj p) hb

theorem updateAll_sel (hi : i < E.base.n) (hc : E.sel i = some c) (p : FPage V) :
    (updateAll E p).sels i = updateSel E.S p.base.vars c (p.sels i) := by
  unfold updateAll; dsimp only; rw [hc]; dsimp only; rw [ite_eq_left hi]

theorem updateAll_pend (E : FEnv V) (p : FPage V) (m : Pend) : m ∈ (updateAll E p).pend ↔ m ∈ p.pend ∨
    ∃ j cj, j < E.base.n ∧ E.sel j = some cj ∧ touched E.base.J (p.sels j).opts (cj.opts p.base.vars) = true ∧ m = .observe j := by
  unfold updateAll; dsimp only
  rw [List.mem_append, List.mem_filterMap]
  apply or_congr .rfl
  constructor
  · rintro ⟨j, hj, h⟩
    split at h
    · rename_i cj hcj
      split at h
      · rename_i ht; cases h; exact ⟨j, cj, List.mem_range.mp hj, hcj, ht, rfl⟩
      · cases h
    · cases h
  · rintro ⟨j, cj, hj, hcj, ht, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, by simp [hcj, ht]⟩

theorem Inv.updateAll (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    {p : FPage V} (h : Inv E i c qt p) (_hst : p.base.stale = true) : Inv E i c qt (updateAll E p) := by
  have hu := updateAll_sel hi hc p
  have hk := L.keyed i c hc
  have hobs : touched E.base.J (p.sels i).opts (c.opts p.base.vars) = true → Pend.observe i ∈ (Pkg11Bindings06.updateAll E p).pend :=
    fun ht => (updateAll_pend E p _).mpr (.inr ⟨i, c, hi, hc, ht, rfl⟩)
  have hold : ∀ m, m ∈ p.pend → m ∈ (Pkg11Bindings06.updateAll E p).pend := fun m hm => (updateAll_pend E p m).mpr (.inl hm)
  -- the template of the last update; the variables may have changed since
  obtain ⟨σ, _, hfit⟩ := h.sel.fit
  have hcs := updateSel_cases E.S p.base.vars c (p.sels i)
  refine ⟨⟨?_, ⟨p.base.vars, fun _ => rfl, by rw [hu]; exact updateSel_fits E.S _ c _ hfit⟩, fun hs f hf => ?_⟩,
    fun hq => (h.born hq).updateAll (hN hq), fun hq => ⟨?_, fun hm k hk' hin => ?_⟩⟩
  · rw [hu, hcs.1]; exact h.sel.cur
  · obtain ⟨d, h1, _, h3⟩ := h.sel.marked hs f hf
    rw [hu]
    rcases hcs.2 with ⟨g1, g2, g3⟩ | ⟨f', g0, g1, g2⟩
    · obtain ⟨d', g4, g5⟩ := g3 f hf
      rw [h1] at g4; cases g4
      refine ⟨d, by rw [g2, h1], fun _ => .inr g5, fun hv => ?_⟩
      cases ht : touched E.base.J (p.sels i).opts (c.opts p.base.vars) with
      | true => exact .inl (hobs ht)
      | false =>
        rcases h3 hv with h4 | h4
        · exact .inl (hold _ h4)
        · right
          rw [g1]; unfold updatedOpts; rw [ite_eq_right (by rw [touched_moved ht]; simp)]
          have hd : ∀ o : Opt V, dfltMatch E.S c.mult d o =
              (if c.mult then !E.S.J.nullish d && E.S.J.includes d (o.ov E.S.J) else E.S.J.same (o.ov E.S.J) d) := fun _ => rfl
          simp only [hd] at h4 ⊢
          exact all_seen (Pkg11Bindings06.quiet hs hk hfit ht) (fun v b => b = if c.mult then !E.S.J.nullish d && E.S.J.includes d v else E.S.J.same v d) h4
    · rw [hf] at g0; cases g0
      exact ⟨f p.base.vars, g1, fun _ => .inl rfl, fun hv => .inr (by rw [g2]; exact applyDefault_dflt E.S _ _ _ _ _ hv)⟩
  · rcases (h.quiet hq).matched with h2 | h2 | ⟨k, h2, h3⟩ | ⟨w, h2, h3⟩
    · exact .inl h2
    · exact .inr (.inl (hold _ h2))
    · exact .inr (.inr (.inl ⟨k, h2, hold _ h3⟩))
    · cases ht : touched E.base.J (p.sels i).opts (c.opts p.base.vars) with
      | true => exact .inr (.inl (hobs ht))
      | false =>
        right; right; right
        rw [hu]
        refine ⟨w, by rw [hcs.1]; exact h2, fun hv => ?_⟩
        rw [updateSel_sel E.S _ c _ hk (touched_moved ht), h3 hv]
        exact wanted_ov E.S c.mult w (updateSel_ov E.S (hS hq) hk hfit ht).symm
  · rcases (updateAll_pend E p _).mp hin with h1 | ⟨_, _, _, _, _, h1⟩
    · exact (h.quiet hq).single hm k hk' h1
    · cases h1

omit [DecidableEq V] in
/-- What the runtime does after the options of the `select` changed: the options that match the current value are selected again. -/
theorem observe_self (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) :
    ((observe E i c p).sels i).current = (p.sels i).current ∧ ((observe E i c p).sels i).dfltV = (p.sels i).dfltV ∧
    ((observe E i c p).sels i).opts.map Opt.given = (p.sels i).opts.map Opt.given ∧
    (∀ d, (p.sels i).dfltV = some d → dfltValid E.S c.mult d = true →
      ∀ o ∈ ((observe E i c p).sels i).opts, o.dflt = dfltMatch E.S c.mult d o) ∧
    (∀ w, (p.sels i).current = some w → Settable E.S c.mult w →
      ((observe E i c p).sels i).opts.map (·.sel) = wanted E.S c.mult w ((observe E i c p).sels i).opts) := by
  have hdg : ∀ d, (applyDefault E.S c.mult c.size1 false d (p.sels i).opts).map Opt.given = (p.sels i).opts.map Opt.given :=
    fun d => applyDefault_map _ (fun _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
  have key : ∀ os : List (Opt V), os.map Opt.given = (p.sels i).opts.map Opt.given →
      (∀ d, (p.sels i).dfltV = some d → dfltValid E.S c.mult d = true → ∀ o ∈ os, o.dflt = dfltMatch E.S c.mult d o) →
      let q : FPage V := (match (p.sels i).current with
        | some v => { p with sels := upd p.sels i { p.sels i with opts := (selectOptions E.S c.mult v false os).1 }, warns := if (selectOptions E.S c.mult v false os).2 then p.warns ++ [i] else p.warns }
        | none => { p with sels := upd p.sels i { p.sels i with opts := os } })
      (q.sels i).current = (p.sels i).current ∧ (q.sels i).dfltV = (p.sels i).dfltV ∧
      (q.sels i).opts.map Opt.given = (p.sels i).opts.map Opt.given ∧
      (∀ d, (p.sels i).dfltV = some d → dfltValid E.S c.mult d = true → ∀ o ∈ (q.sels i).opts, o.dflt = dfltMatch E.S c.mult d o) ∧
      (∀ w, (p.sels i).current = some w → Settable E.S c.mult w → (q.sels i).opts.map (·.sel) = wanted E.S c.mult w (q.sels i).opts) := by
    intro os hg hd q
    cases hcur : (p.sels i).current with
    | none =>
      have hq : q = { p with sels := upd p.sels i { p.sels i with opts := os } } := by
        show (match (p.sels i).current with | some v => _ | none => _) = _; rw [hcur]
      rw [hq]; simp only [Pkg11Bindings05.upd_same]
      exact ⟨hcur, trivial, hg, hd, fun w h => by cases h⟩
    | some v =>
      have hq : q = { p with sels := upd p.sels i { p.sels i with opts := (selectOptions E.S c.mult v false os).1 }, warns := if (selectOptions E.S c.mult v false os).2 then p.warns ++ [i] else p.warns } := by
        show (match (p.sels i).current with | some v => _ | none => _) = _; rw [hcur]
      rw [hq]; simp only [Pkg11Bindings05.upd_same]
      have hco := selectOptions_core E.S c.mult v false os
      refine ⟨hcur, trivial, (given_of_core hco).trans hg, fun d h1 h2 => marks_core hco (hd d h1 h2), fun w hw hs => ?_⟩
      cases hw
      rw [selectOptions_sel E.S c.mult v false os hs (fun _ => .inl rfl)]
      exact wanted_ov E.S c.mult v (map_of_core _ (fun _ => rfl) hco).symm
  unfold observe; dsimp only
  refine key (withDefault E c (p.sels i)) ?_ (fun d h1 h2 => ?_)
  · unfold withDefault; split
    · exact hdg _
    · rfl
  · unfold withDefault; rw [h1]; exact applyDefault_dflt E.S _ _ _ _ _ h2

omit [DecidableEq V] in
theorem handler_sel (hc : E.sel i = some c) (p : FPage V) : handler E p i = changeSel E i c (·.dflt) p := by
  unfold handler; dsimp only; rw [hc]

omit [DecidableEq V] in
theorem SelInv.handler (hi : i < E.base.n) (hc : E.sel i = some c) {p : FPage V} (h : SelInv E i c p) (j : Nat) :
    SelInv E i c (handler E p j) := by
  by_cases hj : i = j
  · subst hj; rw [handler_sel hc]; exact h.changeSel _
  · exact h.keep (.handler E hi (.inl hj) p)

omit [DecidableEq V] in
theorem handlers_dirty (N : NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) (hm : c.mult = true) (js : List Nat) :
    ∀ p : FPage V, BornP E p → (p.base.dirty i = true ∨ i ∈ js) → (js.foldl (handler E) p).base.dirty i = true := by
  induction js with
  | nil => intro p _ h; rcases h with h | h
           · exact h
           · cases h
  | cons j js ih =>
    intro p hb h
    refine ih _ (hb.handler N j) ?_
    by_cases hj : i = j
    · subst hj; left; rw [handler_sel hc]; exact changeSel_dirty N hi hm hb _
    · rcases h with h | h
      · left
        cases hd : (handler E p j).base.dirty i with
        | true => rfl
        | false => rw [((Keep.handler E hi (.inl hj) p).base.dirty hd).1] at h; cases h
      · exact .inr ((List.mem_cons.mp h).resolve_left hj)

omit [DecidableEq V] in
/-- A microtask keeps the invariants of the page with the microtasks that are left. -/
theorem Inv.runPend (hN : qt → NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) (p : FPage V) (m : Pend)
    (rest : List Pend) (h : Inv E i c qt (withPend (m :: rest) p)) : Inv E i c qt (withPend rest (runPend E p m)) := by
  have hb : qt → BornP E (withPend rest (Pkg11Bindings06.runPend E p m)) := fun hq =>
    ((h.born hq).runPend (hN hq) m |> fun (h2 : BornP E (Pkg11Bindings06.runPend E (withPend (m :: rest) p) m)) => by
      rw [← runPend_pend] at h2; exact ⟨h2.vars, h2.files, h2.mems⟩)
  cases m with
  | observe j =>
    by_cases hj : i = j
    · subst hj
      have he : Pkg11Bindings06.runPend E p (.observe i) = observe E i c p := by unfold Pkg11Bindings06.runPend; dsimp only; rw [hc]
      rw [he] at hb ⊢
      obtain ⟨g1, g2, g3, g4, g5⟩ := observe_self E i c p
      obtain ⟨b1, _, _⟩ := observe_base E i c p
      have hcur : (observe E i c p).base.dirty i = true ∨ ∃ w, ((observe E i c p).sels i).current = some w ∧
          Is E.base.J w ((observe E i c p).base.vars (E.base.ctl i).var) := by rw [b1, g1]; exact h.sel.cur
      refine ⟨⟨hcur, ?_, fun hs f hf => ?_⟩, hb, fun hq => ⟨?_, fun hm k hk hin => (h.quiet hq).single hm k hk (List.mem_cons_of_mem _ hin)⟩⟩
      · obtain ⟨σ, h1, h2⟩ := h.sel.fit
        exact ⟨σ, by show (observe E i c p).base.stale = false → (observe E i c p).base.vars = σ; rw [b1]; exact h1, fitsAll_given h2 g3⟩
      · obtain ⟨d, h1, h2, _⟩ := h.sel.marked hs f hf
        exact ⟨d, g2.trans h1, by
          show (observe E i c p).base.stale = false → Is E.base.J d (f (observe E i c p).base.vars); rw [b1]; exact h2,
          fun hv => .inr (g4 d h1 hv)⟩
      · rcases hcur with h1 | ⟨w, h1, _⟩
        · exact .inl h1
        · exact .inr (.inr (.inr ⟨w, h1, g5 w (g1.symm.trans h1)⟩))
    · refine h.keep ?_ hb
      have hk : Keep E i p (Pkg11Bindings06.runPend E p (.observe j)) := by
        unfold Pkg11Bindings06.runPend; dsimp only; split
        · exact .observe E hj _ p
        · exact .refl E i p
      refine ⟨hk.sels, hk.base, fun h1 => ?_, fun k _ => ?_⟩
      · rcases List.mem_cons.mp h1 with h1 | h1
        · cases h1; exact absurd rfl hj
        · exact h1
      · constructor
        · intro h1; rcases List.mem_cons.mp h1 with h1 | h1
          · cases h1
          · exact h1
        · exact List.mem_cons_of_mem _
  | handlers k =>
    rw [runPend_handlers] at hb ⊢
    by_cases hk : E.form i = some k
    · have him : i ∈ E.members k := (mem_members E k i).mpr ⟨hi, hk⟩
      rw [handlers_pend] at hb ⊢
      have h0 : SelInv E i c (withPend rest p) := h.sel.change h.sel.cur (fun h => ⟨h, rfl⟩) rfl rfl (fun h1 => by
        rcases List.mem_cons.mp h1 with h1 | h1
        · cases h1
        · exact h1)
      refine ⟨?_, hb, fun hq => ?_⟩
      · generalize E.members k = js
        generalize withPend rest p = q at h0
        induction js generalizing q with
        | nil => exact h0
        | cons j js ih => exact ih _ (h0.handler hi hc j)
      · have hmu : c.mult = true := by
          cases hm : c.mult with
          | true => rfl
          | false => exact absurd List.mem_cons_self ((h.quiet hq).single hm k hk)
        have hb0 : BornP E (withPend rest p) := ⟨(h.born hq).vars, (h.born hq).files, (h.born hq).mems⟩
        exact ⟨.inl (handlers_dirty (hN hq) hi hc hmu _ _ hb0 (.inr him)), fun hm => by rw [hm] at hmu; cases hmu⟩
    · refine h.keep ?_ hb
      have hkp : Keep E i p ((E.members k).foldl (handler E) p) := .foldl _ _ (fun q j hj => by
        refine .handler E hi (.inl fun he => ?_) q
        subst he; exact hk ((mem_members E k i).mp hj).2) p
      refine ⟨hkp.sels, hkp.base, fun h1 => ?_, fun k' hk' => ?_⟩
      · rcases List.mem_cons.mp h1 with h1 | h1
        · cases h1
        · exact h1
      · constructor
        · intro h1; rcases List.mem_cons.mp h1 with h1 | h1
          · cases h1; exact absurd hk' hk
          · exact h1
        · exact List.mem_cons_of_mem _

omit [DecidableEq V] in
theorem Inv.drain (hN : qt → NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) {p : FPage V}
    (h : Inv E i c qt p) : Inv E i c qt (drain E p) :=
  drain_inv E (Inv E i c qt) (fun q m rest hq => hq.runPend hN hi hc q m rest) p h

omit [DecidableEq V] in
theorem Inv.error {p : FPage V} (h : Inv E i c qt p) (x : Pkg11Bindings05.Err) : Inv E i c qt { p with base := { p.base with error := some x } } :=
  h.keep (.ofBase (.same rfl rfl rfl) rfl rfl) (fun hq => (h.born hq).ofBase rfl (fun _ => rfl) (fun _ h => h) rfl)

theorem Inv.flush (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    {p : FPage V} (h : Inv E i c qt p) : Inv E i c qt (flush E p) :=
  flushLoop_inv E (Inv E i c qt) (fun _ _ hst hq => hq.updateAll L hN hS hi hc hst)
    (fun j q _ _ _ hj hq => hq.keep (.ofBase (.effect L.noContent i j (fun he => by subst he; rw [hc] at hj; cases hj) false _) rfl rfl)
      (fun ht => (hq.born ht).runEffect L false j))
    (fun _ _ _ _ _ _ hj _ hq => hq.selEffect L hN hi hc hj) (fun _ x hq => hq.error x) _ p h

omit [DecidableEq V] in
theorem resync_files (E : Env V) (r : Nat × V) (p : Page V) (j : Nat) :
    ((Pkg11Bindings05.runResync E r p).els j).files = (p.els j).files := by
  unfold Pkg11Bindings05.runResync; dsimp only
  split
  · rfl
  · split
    · show (upd p.els r.1 _ j).files = _
      by_cases hj : j = r.1
      · subst hj; rw [Pkg11Bindings05.upd_same]; unfold El.setVal; split <;> rfl
      · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]
    · rfl

omit [DecidableEq V] in
theorem foldl_files {α : Type} (f : Page V → α → Page V) (hf : ∀ p a j, ((f p a).els j).files = (p.els j).files) (l : List α)
    (p : Page V) (j : Nat) : ((l.foldl f p).els j).files = (p.els j).files := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

omit [DecidableEq V] in
theorem resyncAll_same (E : FEnv V) (p : FPage V) : SameVars p.base (resyncAll E p).base := by
  unfold resyncAll; dsimp only; simp only [Pkg11Bindings05.memo_eq]
  exact SameVars.trans (q := { p.base with resync := [] }) ⟨rfl, rfl, rfl, rfl⟩ (sameVars_foldl _ (fun q r => sameVars_resync _ r q) _ _)

omit [DecidableEq V] in
theorem resyncAll_files (E : FEnv V) (p : FPage V) (j : Nat) : ((resyncAll E p).base.els j).files = (p.base.els j).files := by
  unfold resyncAll; dsimp only; simp only [Pkg11Bindings05.memo_eq]
  exact foldl_files _ (fun q r j => resync_files _ r q j) _ _ j

omit [DecidableEq V] in
theorem Keep.resync (E : FEnv V) (i : Nat) (p : FPage V) : Keep E i p (resyncAll E p) :=
  .ofBase ((resyncAll_same E p).keep _ i) rfl rfl

omit [DecidableEq V] in
theorem BornP.resync {p : FPage V} (h : BornP E p) : BornP E (resyncAll E p) :=
  h.ofBase (resyncAll_same E p).vars (resyncAll_files E p) (fun _ h => h) rfl

theorem Inv.tick (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    {p : FPage V} (h : Inv E i c qt p) : Inv E i c qt (tick E p) := by
  have h1 : Inv E i c qt (Pkg11Bindings06.drain E (Pkg11Bindings06.flush E (Pkg11Bindings06.drain E p))) :=
    ((h.drain hN hi hc).flush L hN hS hi hc).drain hN hi hc
  unfold Pkg11Bindings06.tick; dsimp only
  split
  · exact h1
  · exact h1.keep (.resync E i _) (fun hq => (h1.born hq).resync)

/-! ## Mount -/

/-- The page with the effect of `i` scheduled. -/
def force (i : Nat) (p : FPage V) : FPage V := { p with base := { p.base with dirty := upd p.base.dirty i true } }

omit [DecidableEq V] in
theorem Keep.force {p q : FPage V} (h : BKeep E.base i p.base q.base) (hs : q.sels i = p.sels i) (hp : q.pend = p.pend) :
    Keep E i (force i p) (force i q) :=
  ⟨hs, ⟨h.stale, fun h => by simp [Pkg11Bindings06.force] at h⟩, by show _ ∈ p.pend → _ ∈ q.pend; rw [hp]; exact id,
    fun k _ => by show _ ∈ p.pend ↔ _ ∈ q.pend; rw [hp]⟩

omit [DecidableEq V] in
theorem mkOpts_fits (J : JsOps V) (ts : List (V × OptT V)) : FitsAll J ts (ts.map (fun kt => mkOpt J kt.1 kt.2)) := by
  refine ⟨by simp, fun j kt o h1 h2 => ?_⟩
  rw [List.getElem?_map, h1] at h2; cases h2; exact fits_mk J kt.1 kt.2

omit [DecidableEq V] in
/-- The options of a created `select`, before a default value is applied. -/
theorem createSel_cases (S : SelOps V) (σ : Store V) (c : SelCtl V) :
    let os := askReset c.mult c.size1 ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2))
    (createSel S σ c).current = none ∧
    ((c.dflt = none ∧ (createSel S σ c).opts = os ∧ (createSel S σ c).dfltV = none) ∨
      ∃ f, c.dflt = some f ∧ (createSel S σ c).opts = applyDefault S c.mult c.size1 false (f σ) os ∧
        (createSel S σ c).dfltV = some (f σ)) := by
  unfold createSel; dsimp only
  cases hd : c.dflt with
  | none => exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | some f => exact ⟨rfl, .inr ⟨f, rfl, rfl, rfl⟩⟩

omit [DecidableEq V] in
theorem createSel_given (S : SelOps V) (σ : Store V) (c : SelCtl V) :
    (createSel S σ c).opts.map Opt.given = ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)).map Opt.given := by
  rw [← given_of_core (askReset_core c.mult c.size1 ((c.opts σ).map (fun kt => mkOpt S.J kt.1 kt.2)))]
  rcases (createSel_cases S σ c).2 with ⟨_, h, _⟩ | ⟨f, _, h, _⟩ <;> rw [h]
  exact applyDefault_map _ (fun _ => rfl) (fun _ _ => rfl) S _ _ _ _ _

omit [DecidableEq V] in
theorem start_sel (hc : E.sel i = some c) (σ : Store V) (els : Nat → El V) : (start E σ els).sels i = createSel E.S σ c := by
  unfold start; dsimp only; rw [hc]

omit [DecidableEq V] in
/-- The invariants before the setups, with the effect scheduled. -/
theorem inv_start (hN : qt → NewLaws E) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (hσ : qt → (∀ b, Older E 0 (σ b)) ∧ ∀ i f, (els i).files = some f → Older E 0 f) : Inv E i c qt (force i (start E σ els)) := by
  refine ⟨⟨.inl (by simp [force]), ⟨σ, fun _ => rfl, ?_⟩, fun _ f hf => ?_⟩, fun hq => ?_, fun hq => ⟨.inl (by simp [force]), fun _ k _ h => by cases h⟩⟩
  · show FitsAll _ _ ((Pkg11Bindings06.start E σ els).sels i).opts
    rw [start_sel hc]; exact fitsAll_given (mkOpts_fits _ _) (createSel_given E.S σ c)
  · show ∃ d, ((Pkg11Bindings06.start E σ els).sels i).dfltV = some d ∧ _ ∧ (_ → _ ∨ ∀ o ∈ ((Pkg11Bindings06.start E σ els).sels i).opts, _)
    rw [start_sel hc]
    rcases (createSel_cases E.S σ c).2 with ⟨h, _⟩ | ⟨g, h1, h2, h3⟩
    · rw [hf] at h; cases h
    · rw [hf] at h1; cases h1
      exact ⟨f σ, h3, fun _ => .inl rfl, fun hv => .inr (by rw [h2]; exact applyDefault_dflt E.S _ _ _ _ _ hv)⟩
  · refine ⟨(hσ hq).1, (hσ hq).2, fun j => ?_⟩
    show OldMems E 0 ((Pkg11Bindings06.start E σ els).sels j).opts
    cases hj : E.sel j with
    | none => unfold Pkg11Bindings06.start; dsimp only; rw [hj]; intro o ho; cases ho
    | some cj =>
      rw [start_sel hj]
      refine OldMems.given ?_ (createSel_given E.S σ cj)
      intro o ho v hv
      obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp ho
      exact (hN hq).opts j cj σ 0 hj (hσ hq).1 kt hkt v hv

omit [DecidableEq V] in
/-- After the setups the effect of every `select` is scheduled, and the invariants hold. -/
theorem inv_setups (L : Laws E) (hN : qt → NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) {σ : Store V} {els : Nat → El V}
    (hσ : qt → (∀ b, Older E 0 (σ b)) ∧ ∀ i f, (els i).files = some f → Older E 0 f)
    (he : (setups E (start E σ els) E.base.n).base.error = none) :
    Inv E i c qt (setups E (start E σ els) E.base.n) ∧ (setups E (start E σ els) E.base.n).base.dirty i = true := by
  have h := setups_inv E (fun k p => Inv E i c qt (force i p) ∧ (p.base.error = none → i < k → p.base.dirty i = true))
    (fun j p _ he hj ⟨h1, h2⟩ => by
      have hij : i ≠ j := fun he => by subst he; rw [hc] at hj; cases hj
      have hk := BKeep.setup L.noContent hi j hij p.base he
      refine ⟨h1.keep (.force hk rfl rfl) (fun hq => ?_), fun _ hlt => ?_⟩
      · have h4 : BornP E p := ⟨(h1.born hq).vars, (h1.born hq).files, (h1.born hq).mems⟩
        have h5 := h4.setup L (hN hq) j he
        exact ⟨h5.vars, h5.files, h5.mems⟩
      · have h4 := h2 he (by omega)
        cases hd : (Pkg11Bindings05.setup E.base false j p.base).dirty i with
        | true => rfl
        | false => rw [(hk.dirty hd).1] at h4; cases h4)
    (fun j cj p _ he hj ⟨h1, h2⟩ => by
      refine ⟨h1.keep ⟨rfl, ⟨fun h => ⟨h, rfl⟩, fun hd => by simp [force] at hd⟩, id, fun _ _ => .rfl⟩
        (fun hq => ⟨(h1.born hq).vars, (h1.born hq).files, (h1.born hq).mems⟩), fun _ hlt => ?_⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Pkg11Bindings05.upd_other _ _ _ _ hij]; exact h2 he (by omega))
    (fun j p _ he ⟨h1, _⟩ => ⟨h1, fun h => by rw [h] at he; cases he⟩)
    (start E σ els) ⟨inv_start hN hc hσ, fun _ h => absurd h (Nat.not_lt_zero _)⟩ E.base.n (Nat.le_refl _)
  obtain ⟨h1, h2⟩ := h
  have h3 := h2 he hi
  refine ⟨h1.keep ⟨rfl, ⟨fun h => ⟨h, rfl⟩, fun hd => by rw [h3] at hd; cases hd⟩, id, fun _ _ => .rfl⟩
    (fun hq => ⟨(h1.born hq).vars, (h1.born hq).files, (h1.born hq).mems⟩), h3⟩

/-! ## Steps and runs -/

/-- The values of a step are none of the objects that the bindings create. -/
def OldStep (E : FEnv V) : Step V → Prop
  | .assign _ v => Older E 0 v
  | .user _ x | .silent _ x => ∀ f, x = .files f → Older E 0 f
  | .reset _ ls => ∀ l ∈ ls, ∀ a ∈ l.assigns, Older E 0 a.2
  | _ => True

/-- The steps after which the selection of the `select` `i` follows its current value: every step for `multiple`, except a choice
    without a `change` event; for a single `select`, those that do not choose in it or reset its form. -/
def QuietStep (E : FEnv V) (i : Nat) (c : SelCtl V) : Step V → Prop
  | .pick j _ ev => j = i → c.mult = true ∧ ev = true
  | .reset k _ => E.form i = some k → c.mult = true
  | _ => True

omit [DecidableEq V] in
theorem Keep.callAll (E : FEnv V) (hi : i < E.base.n) (ls : List (Lst V)) (p : FPage V) : Keep E i p (callAll E ls p) :=
  .foldl _ _ (fun _ _ _ => .foldl _ _ (fun p a _ => .assign E hi a.1 a.2 p) _) p

omit [DecidableEq V] in
theorem BornP.assign {p : FPage V} (h : BornP E p) (b : Nat) (v : V) (hv : Older E 0 v) : BornP E (assign E b v p) :=
  (h.setv b v (hv.mono (Nat.zero_le _))).ofBase rfl (fun _ => rfl) (fun _ h => h) rfl

omit [DecidableEq V] in
theorem BornP.edit {p : FPage V} (h : BornP E p) (j : Nat) (x : Edit V) (hx : ∀ f, x = .files f → Older E 0 f) :
    BornP E { p with base := Pkg11Bindings05.edit E.base.H j p.base x } := by
  refine ⟨fun b => ?_, fun k f hf => ?_, h.mems⟩
  · show Older E p.fresh ((Pkg11Bindings05.edit E.base.H j p.base x).vars b)
    rw [(sameVars_edit E.base.H j p.base x).vars]; exact h.vars b
  · by_cases hxf : ∃ g, x = .files g
    · obtain ⟨g, rfl⟩ := hxf
      have hf : (upd p.base.els j { p.base.els j with files := some g } k).files = some f := hf
      by_cases hk : k = j
      · subst hk; rw [Pkg11Bindings05.upd_same] at hf; cases hf; exact (hx _ rfl).mono (Nat.zero_le _)
      · rw [Pkg11Bindings05.upd_other _ _ _ _ hk] at hf; exact h.files k f hf
    · refine h.files k f (Eq.trans ?_ hf)
      cases x with
      | files g => exact absurd ⟨g, rfl⟩ hxf
      | checked c =>
        show _ = ((setChecked j c p.base).els k).files
        rcases Pkg11Bindings05.setChecked_form j c p.base k with h1 | ⟨d, h1⟩ <;> rw [h1]
      | value s =>
        show _ = (upd p.base.els j _ k).files
        by_cases hk : k = j
        · subst hk; rw [Pkg11Bindings05.upd_same]; split <;> rfl
        · rw [Pkg11Bindings05.upd_other _ _ _ _ hk]
      | type t =>
        show _ = (upd p.base.els j _ k).files
        by_cases hk : k = j
        · subst hk; rw [Pkg11Bindings05.upd_same]; unfold Pkg11Bindings05.El.setType; repeat' split
          all_goals rfl
        · rw [Pkg11Bindings05.upd_other _ _ _ _ hk]
      | partialDate s =>
        show _ = (upd p.base.els j _ k).files
        by_cases hk : k = j
        · subst hk; rw [Pkg11Bindings05.upd_same]
        · rw [Pkg11Bindings05.upd_other _ _ _ _ hk]
      | content s =>
        show _ = (upd p.base.els j _ k).files
        by_cases hk : k = j
        · subst hk; rw [Pkg11Bindings05.upd_same]
        · rw [Pkg11Bindings05.upd_other _ _ _ _ hk]

omit [DecidableEq V] in
theorem BornP.listener (L : Laws E) (N : NewLaws E) {p : FPage V} (h : BornP E p) (j : Nat) :
    BornP E { p with base := Pkg11Bindings05.listener (E.at p.fresh) j p.base, fresh := p.fresh + 1 } := by
  have hb := h.bump (p.fresh + 1) (Nat.le_succ _)
  have key : ∀ v, Older E (p.fresh + 1) v → BornP E { p with
      base := setVar (E.at p.fresh) (E.base.ctl j).var v p.base, fresh := p.fresh + 1 } := fun v hv => hb.setv _ v hv
  unfold Pkg11Bindings05.listener; dsimp only
  split
  · split
    · exact hb.ofBase rfl (fun _ => rfl) (fun _ h => h) rfl
    · exact (key _ (conv_older N _ _ _)).ofBase rfl (fun _ => rfl) (fun _ h => h) rfl
  · exact key _ ((N.bool _).mono (Nat.zero_le _))
  · rename_i gid box g hk
    refine key _ ?_
    unfold Pkg11Bindings05.Env.changeValue
    cases box with
    | true => exact newArr_older N _ _
    | false => exact (N.group j gid false g hk).mono (Nat.zero_le _)
  · split
    · rename_i f hf; exact key _ ((h.files j f hf).mono (Nat.le_succ _))
    · exact key _ (N.null.mono (Nat.zero_le _))
  · rename_i q hq; exact absurd hq (L.noContent j q)
  · exact hb

omit [DecidableEq V] in
theorem hostReset_base (E : FEnv V) (k : Nat) (p : FPage V) : SameVars p.base (hostReset E k p).base := by
  unfold hostReset; dsimp only
  refine sameVars_foldl _ (fun q j => ?_) _ _
  split
  · exact .refl q
  · exact sameVars_resetEl E j q

omit [DecidableEq V] in
theorem resetEl_files (E : FEnv V) (i : Nat) (p : Page V) (j : Nat) :
    ((resetEl E i p).els j).files = if j = i then (p.els i).files.map E.emptied else (p.els j).files := by
  unfold resetEl; dsimp only
  rcases Pkg11Bindings05.setChecked_form i (p.els i).dfltChecked
    (setEl i { p.els i with value := none, entry := "", files := (p.els i).files.map E.emptied } p) j with h1 | ⟨d, h1⟩ <;> rw [h1] <;>
    · show (upd p.els i _ j).files = _
      by_cases hj : j = i
      · subst hj; rw [Pkg11Bindings05.upd_same]; simp
      · rw [Pkg11Bindings05.upd_other _ _ _ _ hj]; simp [hj]

omit [DecidableEq V] in
theorem BornP.hostReset (N : NewLaws E) {p : FPage V} (h : BornP E p) (k : Nat) : BornP E (hostReset E k p) := by
  refine ⟨fun b => by rw [(hostReset_base E k p).vars]; exact h.vars b, ?_, fun j => ?_⟩
  · unfold Pkg11Bindings06.hostReset; dsimp only
    generalize E.members k = js
    have key : ∀ (js : List Nat) (q : Page V), (∀ i f, (q.els i).files = some f → Older E p.fresh f) →
        ∀ i f, ((js.foldl (fun q i => if (E.sel i).isSome then q else resetEl E i q) q).els i).files = some f → Older E p.fresh f := by
      intro js
      induction js with
      | nil => intro q hq; exact hq
      | cons j js ih =>
        intro q hq
        refine ih _ (fun i f hf => ?_)
        dsimp only at hf
        split at hf
        · exact hq i f hf
        · rw [resetEl_files] at hf
          split at hf
          · cases h1 : (q.els j).files with
            | none => rw [h1] at hf; cases hf
            | some g => rw [h1] at hf; cases hf; exact N.emptied _ g (hq j g h1)
          · exact hq i f hf
    exact key js p.base h.files
  · unfold Pkg11Bindings06.hostReset; dsimp only
    split
    · split
      · exact (h.mems j).core (resetOpts_core _ _ _)
      · exact h.mems j
    · exact h.mems j

omit [DecidableEq V] in
theorem BornP.callAll {p : FPage V} (h : BornP E p) (ls : List (Lst V)) (hl : ∀ l ∈ ls, ∀ a ∈ l.assigns, Older E 0 a.2) :
    BornP E (callAll E ls p) :=
  .foldl _ (fun _ l hm h => .foldl _ (fun _ a ha h => h.assign a.1 a.2 (hl l hm a ha)) h) h

omit [DecidableEq V] in
theorem Inv.withPend {p : FPage V} (h : Inv E i c qt p) (l : List Pend) (ho : .observe i ∈ p.pend → .observe i ∈ l)
    (hk : ∀ k, E.form i = some k → (.handlers k ∈ p.pend ↔ .handlers k ∈ l)) : Inv E i c qt { p with pend := l } :=
  h.keep ⟨rfl, .refl _ _ _, ho, hk⟩ (fun hq => ⟨(h.born hq).vars, (h.born hq).files, (h.born hq).mems⟩)

omit [DecidableEq V] in
theorem Inv.resetForm (hN : qt → NewLaws E) (hi : i < E.base.n) (hc : E.sel i = some c) {p : FPage V}
    (h : Inv E i c qt p) (k : Nat) (ls : List (Lst V)) (ho : qt → OldStep E (.reset k ls)) (hs : qt → QuietStep E i c (.reset k ls)) :
    Inv E i c qt (resetForm E k ls p) := by
  have h1 : Inv E i c qt (Pkg11Bindings06.callAll E ls p) := h.keep (.callAll E hi ls p) (fun hq => (h.born hq).callAll ls (ho hq))
  unfold Pkg11Bindings06.resetForm; dsimp only
  split
  · exact h1
  · generalize Pkg11Bindings06.callAll E ls p = q at h1
    have hb : qt → BornP E { Pkg11Bindings06.hostReset E k q with pend := q.pend ++ [.handlers k] } := fun hq =>
      have h2 := (h1.born hq).hostReset (hN hq) k; ⟨h2.vars, h2.files, h2.mems⟩
    show Inv E i c qt { Pkg11Bindings06.hostReset E k q with pend := q.pend ++ [.handlers k] }
    have hsv := hostReset_base E k q
    by_cases hk : E.form i = some k
    · have him : i ∈ E.members k := (mem_members E k i).mpr ⟨hi, hk⟩
      have hse : (Pkg11Bindings06.hostReset E k q).sels i = { q.sels i with opts := resetOpts c.mult c.size1 (q.sels i).opts } := by
        unfold Pkg11Bindings06.hostReset; dsimp only; rw [hc]; dsimp only; rw [ite_eq_left him]
      refine ⟨h1.sel.change ?_ ?_ ?_ ?_ (fun h => List.mem_append_left _ h), hb, fun hq => ⟨?_, fun hm => ?_⟩⟩
      · show (Pkg11Bindings06.hostReset E k q).base.dirty i = true ∨ ∃ w, ((Pkg11Bindings06.hostReset E k q).sels i).current = some w ∧
          Is E.base.J w ((Pkg11Bindings06.hostReset E k q).base.vars _)
        rw [hsv.dirty, hsv.vars, hse]; exact h1.sel.cur
      · show (Pkg11Bindings06.hostReset E k q).base.stale = false → _ ∧ (Pkg11Bindings06.hostReset E k q).base.vars = _
        rw [hsv.stale, hsv.vars]; exact fun h => ⟨h, rfl⟩
      · show ((Pkg11Bindings06.hostReset E k q).sels i).opts.map _ = _; rw [hse]; exact resetOpts_core _ _ _
      · show ((Pkg11Bindings06.hostReset E k q).sels i).dfltV = _; rw [hse]
      · exact .inr (.inr (.inl ⟨k, hk, List.mem_append_right _ List.mem_cons_self⟩))
      · have := hs hq hk; rw [hm] at this; cases this
    · have him : i ∉ E.members k := fun h => hk ((mem_members E k i).mp h).2
      refine h1.keep ⟨?_, hsv.keep _ i, fun h => List.mem_append_left _ h, fun k' hk' => ?_⟩ hb
      · show (Pkg11Bindings06.hostReset E k q).sels i = _
        unfold Pkg11Bindings06.hostReset; dsimp only; rw [hc]; dsimp only; rw [ite_eq_right him]
      · constructor
        · exact List.mem_append_left _
        · intro h2; rcases List.mem_append.mp h2 with h2 | h2
          · exact h2
          · cases List.mem_singleton.mp h2; exact absurd hk' hk

/-- **A step keeps the invariants.** -/
theorem Inv.step (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    {p : FPage V} (h : Inv E i c qt p) (s : Step V) (ho : qt → OldStep E s) (hs : qt → QuietStep E i c s) :
    Inv E i c qt (step E p s) := by
  unfold Pkg11Bindings06.step
  split
  · exact h
  rw [memo_eq]
  cases s with
  | assign b v => exact h.keep (.assign E hi b v p) (fun hq => (h.born hq).assign b v (ho hq))
  | user j x =>
    dsimp only; split
    · refine h.keep (.ofBase ?_ rfl rfl) (fun hq => ?_)
      · have h1 := BKeep.listener (E := E.at p.fresh) hi j (Pkg11Bindings05.edit E.base.H j p.base x)
        exact ((sameVars_edit E.base.H j p.base x).keep E.base i).trans ⟨h1.stale, h1.dirty⟩
      · exact ((h.born hq).edit j x (ho hq)).listener L (hN hq) j
    · exact h
  | silent j x =>
    dsimp only; split
    · exact h.keep (.ofBase ((sameVars_edit E.base.H j p.base x).keep E.base i) rfl rfl) (fun hq => (h.born hq).edit j x (ho hq))
    · exact h
  | pick j ks ev =>
    dsimp only
    cases hj : E.sel j with
    | none => exact h
    | some cj =>
      dsimp only
      split
      · have hpb : ∀ {q : FPage V}, BornP E q → BornP E (setSel j { q.sels j with opts := pick cj.mult ks (q.sels j).opts } q) :=
          fun hb => ⟨hb.vars, hb.files, oldMems_upd hb.mems ((hb.mems j).core (pick_core _ _ _))⟩
        have hb : qt → BornP E (userPick E j cj ks ev p) := fun hq => by
          unfold userPick; dsimp only; split
          · exact (hpb (h.born hq)).changeSel (hN hq) j cj _
          · exact hpb (h.born hq)
        by_cases hij : i = j
        · subst hij; rw [hc] at hj; cases hj
          have h1 : SelInv E i c (setSel i { p.sels i with opts := pick c.mult ks (p.sels i).opts } p) :=
            h.sel.change (by simpa [setSel] using h.sel.cur) (fun h => ⟨h, rfl⟩) (by simp [setSel, pick_core]) (by simp [setSel]) id
          refine ⟨?_, hb, fun hq => ?_⟩
          · unfold userPick; dsimp only; split
            · exact h1.changeSel _
            · exact h1
          · obtain ⟨hm, hev⟩ := hs hq rfl
            subst hev
            exact ⟨.inl (changeSel_dirty (hN hq) hi hm (hpb (h.born hq)) _), fun hm' => by rw [hm] at hm'; cases hm'⟩
        · refine h.keep ?_ hb
          have hk1 : Keep E i p (setSel j { p.sels j with opts := pick cj.mult ks (p.sels j).opts } p) :=
            ⟨by simp [setSel, hij], .refl _ _ _, id, fun _ _ => .rfl⟩
          unfold userPick; dsimp only; split
          · exact hk1.trans (.changeSel E hi hij cj _ _)
          · exact hk1
      · exact h
  | reset k ls => exact h.resetForm hN hi hc k ls ho hs
  | flush => exact h.flush L hN hS hi hc
  | tick => exact h.tick L hN hS hi hc

theorem run_error (E : FEnv V) (l : List (Step V)) (p : FPage V) (h : (run E p l).base.error = none) : p.base.error = none := by
  induction l generalizing p with
  | nil => exact h
  | cons s l ih =>
    have h1 := ih _ h
    cases he : p.base.error with
    | none => rfl
    | some x =>
      have : Pkg11Bindings06.step E p s = p := by unfold Pkg11Bindings06.step; rw [ite_eq_left (by simp [he])]
      rw [this, he] at h1; cases h1

theorem Inv.run (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    (l : List (Step V)) (ho : qt → ∀ s ∈ l, OldStep E s) (hs : qt → ∀ s ∈ l, QuietStep E i c s) {p : FPage V} (h : Inv E i c qt p) :
    Inv E i c qt (run E p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons s l ih =>
    exact ih (fun hq s hm => ho hq s (List.mem_cons_of_mem _ hm)) (fun hq s hm => hs hq s (List.mem_cons_of_mem _ hm))
      (h.step L hN hS hi hc s (fun hq => ho hq s List.mem_cons_self) (fun hq => hs hq s List.mem_cons_self))

theorem mount_setups (E : FEnv V) (σ : Store V) (els : Nat → El V) (h : (mount E σ els).base.error = none) :
    mount E σ els = flush E (setups E (start E σ els) E.base.n) ∧ (setups E (start E σ els) E.base.n).base.error = none := by
  have h1 : mount E σ els = flush E (setups E (start E σ els) E.base.n) := by unfold mount; rw [memo_eq]
  refine ⟨h1, ?_⟩
  rw [h1] at h
  cases he : (setups E (start E σ els) E.base.n).base.error with
  | none => rfl
  | some x => rw [flush_error E _ (by simp [he]), he] at h; cases h

/-- **The invariants hold in every page that a mount and a run give.** -/
theorem reach_inv (L : Laws E) (hN : qt → NewLaws E) (hS : qt → Steady E.base.J c) (hi : i < E.base.n) (hc : E.sel i = some c)
    {σ : Store V} {els : Nat → El V} (hσ : qt → (∀ b, Older E 0 (σ b)) ∧ ∀ i f, (els i).files = some f → Older E 0 f)
    (l : List (Step V)) (ho : qt → ∀ s ∈ l, OldStep E s) (hs : qt → ∀ s ∈ l, QuietStep E i c s)
    (he : (run E (mount E σ els) l).base.error = none) : Inv E i c qt (run E (mount E σ els) l) := by
  obtain ⟨h1, h2⟩ := mount_setups E σ els (run_error E l _ he)
  refine Inv.run L hN hS hi hc l ho hs ?_
  rw [h1]; exact (inv_setups L hN hi hc hσ h2).1.flush L hN hS hi hc

end

end SvelteRender.Pkg11Bindings06
