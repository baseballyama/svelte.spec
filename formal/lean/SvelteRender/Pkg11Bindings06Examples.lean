/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: the environment of the executable satisfies the laws, and the hypotheses of the
  theorems can hold.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Command
import SvelteRender.Pkg11Bindings06Default
import SvelteRender.Pkg11Bindings06Due

namespace SvelteRender.Pkg11Bindings06.Examples

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit)
open Cmd (firstNew newArr newFiles isArr)

abbrev Val := Pkg11Bindings05.Cmd.Val

theorem eq_of_strict {a b : Val} (h : Pkg11Bindings05.Cmd.ops.strictEq a b = true) : a = b := by
  simpa [Pkg11Bindings05.Cmd.ops] using h

/-- **The environment of the executable satisfies `Laws`**, for every template without content bindings; the options that the
    executable builds have keys of their own (`Cmd.uniq_nodup`). -/
theorem cmd_laws (dev tr : Bool) (n : Nat) (ctl : Nat → Ctl Val) (sel : Nat → Option (SelCtl Val)) (form : Nat → Option Nat)
    (h1 : ∀ i c, sel i = some c → (ctl i).kind = .plain) (h2 : ∀ i q, (ctl i).kind ≠ .content q)
    (h3 : ∀ i c, sel i = some c → Keyed c) : Laws (Cmd.env dev tr n ctl sel form) where
  plain := h1
  noContent := h2
  keyed := h3
  undef_nullish v h := by have : v = .undef := by simpa [Cmd.env] using h
                          subst this; rfl
  undef_only v w _ h := eq_of_strict h
  same_refl v := by simp [Cmd.env, Pkg11Bindings05.Cmd.ops]
  arr_nullish v h := by cases v <;> simp_all [Cmd.env, isArr, Pkg11Bindings05.Cmd.ops]
  cong_nullish a b h := by rw [eq_of_strict h]
  cong_arr a b h := by rw [eq_of_strict h]
  cong_includes a b x h := by rw [eq_of_strict h]

/-- Whether a value is one of the test program: an array or a FileList of it has a small number. -/
def small : Val → Bool
  | .arr i _ | .files i _ => i < firstNew
  | _ => true

theorem older_small (dev tr : Bool) (n : Nat) (ctl : Nat → Ctl Val) (sel : Nat → Option (SelCtl Val)) (form : Nat → Option Nat)
    {v : Val} (h : small v = true) : Older (Cmd.env dev tr n ctl sel form) 0 v := by
  intro j _
  refine ⟨fun l he => ?_, fun mk hm he => ?_⟩
  · have he : v = .arr (firstNew + j) l := he
    subst he; have := of_decide_eq_true h; omega
  · have hm : (if tr then some newFiles else none) = some mk := hm
    split at hm
    · cases hm; have he : Cmd.emptied v = .files (firstNew + j) 0 := he
      cases v <;> simp [Cmd.emptied] at he
      subst he; have := of_decide_eq_true h; omega
    · cases hm

/-- **The environment of the executable satisfies `NewLaws`**, if the group values are of the test program, and each
    remembered option value is one of it or comes from a variable that is as old. -/
theorem cmd_new (dev tr : Bool) (n : Nat) (ctl : Nat → Ctl Val) (sel : Nat → Option (SelCtl Val)) (form : Nat → Option Nat)
    (h1 : ∀ i g box v, (ctl i).kind = .group g box v → small v = true)
    (h2 : ∀ i c σ k, sel i = some c → (∀ b, Older (Cmd.env dev tr n ctl sel form) k (σ b)) → ∀ kt ∈ c.opts σ, ∀ v,
      kt.2.mem = some v → Older (Cmd.env dev tr n ctl sel form) k v) : NewLaws (Cmd.env dev tr n ctl sel form) where
  only k l v h := (eq_of_strict h).symm
  isArr _ _ := rfl
  arr_inj j k l l' h := by
    have h : Pkg11Bindings05.Cmd.Val.arr (firstNew + j) l = .arr (firstNew + k) l' := h
    injection h; omega
  files_only mk hm k v h := (eq_of_strict h).symm
  files_empty mk hm k := by
    have hm : (if tr then some newFiles else none) = some mk := hm
    split at hm
    · cases hm; rfl
    · cases hm
  files_inj mk hm j k h := by
    have hm : (if tr then some newFiles else none) = some mk := hm
    split at hm
    · cases hm
      have h : Pkg11Bindings05.Cmd.Val.files (firstNew + j) 0 = .files (firstNew + k) 0 := h
      injection h; omega
    · cases hm
  arr_files mk hm j k l h := by
    have hm : (if tr then some newFiles else none) = some mk := hm
    split at hm
    · cases hm
      have h : Cmd.emptied (.arr (firstNew + j) l) = .files (firstNew + k) 0 := h
      cases h
    · cases hm
  str _ := older_small dev tr n ctl sel form rfl
  bool _ := older_small dev tr n ctl sel form rfl
  null := older_small dev tr n ctl sel form rfl
  num _ := older_small dev tr n ctl sel form rfl
  emptied k v h j hj := by
    refine ⟨fun l he => ?_, fun mk hm he => ?_⟩
    · have he : Cmd.emptied v = .arr (firstNew + j) l := he
      cases v <;> simp [Cmd.emptied] at he
      exact (h j hj).1 l (by show _ = Pkg11Bindings05.Cmd.Val.arr _ _; rw [he.1, he.2])
    · refine (h j hj).2 mk hm (Eq.trans ?_ he)
      show Cmd.emptied v = Cmd.emptied (Cmd.emptied v)
      cases v <;> rfl
  group i g box v h := older_small dev tr n ctl sel form (h1 i g box v h)
  opts := h2

/-! ## A page of a form -/

/-- A single `select`: an option with a `value` attribute, one whose value is its text, and one that exists while the variable
    8 is true; its default value is that text. -/
def single : SelCtl Val where
  mult := false
  size1 := true
  opts σ := [(.num 0, ⟨some (.str "a"), [], false, false, false⟩), (.num 1, ⟨none, [.text " x  y "], false, false, false⟩)] ++
    if σ 8 = .bool true then [(.num 2, ⟨some (.str "c"), [], false, false, false⟩)] else []
  dflt := some (fun _ => .str "x y")

/-- A `select` with `multiple` and two options. -/
def multi : SelCtl Val where
  mult := true
  size1 := false
  opts _ := [(.num 0, ⟨some (.str "a"), [], false, false, false⟩), (.num 1, ⟨some (.str "b"), [], false, false, false⟩)]
  dflt := some (fun _ => .arr 5 [.str "b"])

def ctls : List (Ctl Val) :=
  [⟨.value, 0, .absent, false⟩, ⟨.value, 1, .absent, false⟩, ⟨.checked, 2, .absent, false⟩, ⟨.group 0 true (.str "g"), 3, .absent, false⟩,
    ⟨.group 0 true (.str "h"), 3, .absent, false⟩, ⟨.group 1 false (.str "r"), 4, .absent, false⟩, ⟨.files, 5, .absent, false⟩,
    ⟨.plain, 6, .absent, false⟩, ⟨.plain, 7, .absent, false⟩]

def ctl (i : Nat) : Ctl Val := (ctls[i]?).getD ⟨.plain, 99, .absent, false⟩

def sel : Nat → Option (SelCtl Val)
  | 7 => some single
  | 8 => some multi
  | _ => none

/-- The page: all the controls are in the form 0. -/
def E (dev tr : Bool) : FEnv Val := Cmd.env dev tr 9 ctl sel (fun _ => some 0)

theorem sel_cases {i : Nat} {c : SelCtl Val} (h : sel i = some c) : (i = 7 ∧ c = single) ∨ (i = 8 ∧ c = multi) := by
  unfold sel at h; split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · cases h; exact .inr ⟨rfl, rfl⟩
  · cases h

theorem ctl_mem (P : Ctl Val → Prop) (h0 : P ⟨.plain, 99, .absent, false⟩) (h : ∀ x ∈ ctls, P x) (i : Nat) : P (ctl i) := by
  unfold ctl
  cases hi : ctls[i]? with
  | none => exact h0
  | some x => exact h x (List.mem_of_getElem? hi)

/-- `Laws` holds for the page. -/
theorem laws (dev tr : Bool) : Laws (E dev tr) := by
  refine cmd_laws dev tr 9 ctl sel _ (fun i c h => ?_) (fun i q => ?_) (fun i c h σ => ?_)
  · rcases sel_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · refine ctl_mem (fun x => x.kind ≠ .content q) (by simp) (fun x hx => ?_) i
    simp only [ctls, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases sel_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · by_cases h8 : σ 8 = .bool true <;> simp [single, h8]
    · simp [multi]

/-- `NewLaws` holds for the page. -/
theorem new (dev tr : Bool) : NewLaws (E dev tr) := by
  refine cmd_new dev tr 9 ctl sel _ (fun i g box v => ?_) (fun i c σ k h _ kt hkt v hv => ?_)
  · refine ctl_mem (fun x => x.kind = .group g box v → small v = true) (by simp) (fun x hx => ?_) i
    simp only [ctls, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h <;> rfl
  · have hs : small v = true := by
      rcases sel_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · by_cases h8 : σ 8 = .bool true <;> simp [single, h8] at hkt
        · rcases hkt with rfl | rfl | rfl <;> simp [OptT.mem] at hv <;> subst hv <;> rfl
        · rcases hkt with rfl | rfl <;> simp [OptT.mem] at hv <;> subst hv <;> rfl
      · simp [multi] at hkt
        rcases hkt with rfl | rfl <;> simp [OptT.mem] at hv <;> subst hv <;> rfl
    exact (older_small dev tr 9 ctl sel _ hs).mono (Nat.zero_le _)

theorem single_text {σ : Store Val} {k : Val} {t : OptT Val} (h : (k, t) ∈ single.opts σ) (hk : t.value = none ∨ k = .num 1) :
    k = .num 1 ∧ t = ⟨none, [.text " x  y "], false, false, false⟩ := by
  unfold single at h
  simp only [List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with h | h | h
  · cases h; rcases hk with hk | hk <;> cases hk
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases List.mem_singleton.mp h; rcases hk with hk | hk <;> cases hk
    · cases h

theorem steady_single (J : JsOps Val) : Steady J single := by
  intro σ σ' k t t' h h' hv
  obtain ⟨rfl, rfl⟩ := single_text h' (.inl hv)
  obtain ⟨_, rfl⟩ := single_text h (.inr rfl)
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem steady_multi (J : JsOps Val) : Steady J multi := by
  intro σ σ' k t t' _ h' hv
  simp [multi] at h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv

/-- The variables and the elements before the mount. -/
def vars (single multi : Val) (b : Nat) : Val :=
  ([.str "t", .str "n", .bool false, .arr 1 [.str "g"], .str "r", .files 1 2, single, multi, .bool false][b]?).getD .undef

def els (i : Nat) : El Val :=
  match i with
  | 0 => .fresh "text" [("value", "d")] (.dom []) none
  | 1 => .fresh "search" [("value", "7")] (.dom []) none
  | 2 => .fresh "checkbox" [("checked", "")] (.dom []) none
  | 3 | 4 => .fresh "checkbox" [] (.dom []) none
  | 5 => .fresh "radio" [] (.dom []) none
  | 6 => .fresh "file" [] (.dom []) none
  | _ => .fresh "" [] (.dom []) none

theorem vars_old (dev tr : Bool) {a b : Val} (ha : small a = true) (hb : small b = true) (x : Nat) :
    Older (E dev tr) 0 (vars a b x) := by
  refine older_small dev tr 9 ctl sel _ ?_
  unfold vars
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 8 => rfl
  | 6 => exact ha
  | 7 => exact hb
  | _ + 9 => rfl

theorem els_old (dev tr : Bool) (i : Nat) (f : Val) (h : (els i).files = some f) : Older (E dev tr) 0 f := by
  unfold els at h; split at h <;> cases h

/-- Steps that are quiet for both selects: a choice in the one with `multiple`, an input, changed options, a flush. -/
def steps : List (Step Val) := [.pick 8 [0, 1] true, .user 0 (.value "u"), .assign 8 (.bool true), .flush, .assign 8 (.bool false)]

theorem fair (dev tr : Bool) {a b : Val} (ha : small a = true) (hb : small b = true) :
    Fair (E dev tr) 7 single (vars a b) els steps ∧ Fair (E dev tr) 8 multi (vars a b) els steps ∧
    Fair (E dev tr) 7 single (vars a b) els [] ∧ Fair (E dev tr) 8 multi (vars a b) els [] := by
  have ho : ∀ s ∈ steps, OldStep (E dev tr) s := by
    intro s hs
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · trivial
    · intro f h; cases h
    · exact older_small dev tr 9 ctl sel _ rfl
    · trivial
    · exact older_small dev tr 9 ctl sel _ rfl
  refine ⟨⟨new dev tr, steady_single _, vars_old dev tr ha hb, els_old dev tr, ho, ?_⟩,
    ⟨new dev tr, steady_multi _, vars_old dev tr ha hb, els_old dev tr, ho, ?_⟩,
    ⟨new dev tr, steady_single _, vars_old dev tr ha hb, els_old dev tr, by simp, by simp⟩,
    ⟨new dev tr, steady_multi _, vars_old dev tr ha hb, els_old dev tr, by simp, by simp⟩⟩ <;>
  · intro s hs
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [QuietStep, multi]

/-- The page of the examples: the bound values `a` and `x y` in the single `select`, an array in the one with `multiple`. -/
def P (dev tr : Bool) : FPage Val := after (E dev tr) (vars (.str "a") (.arr 2 [.str "b"])) els steps

/-- `option_text_value`, `multiple_match`: the run has no error, the second option has no `value` attribute, and the bound
    value of the `select` with `multiple` is an array. -/
example : (P true true).base.error = none ∧ (single.opts (P true true).base.vars)[1]? = some (.num 1, ⟨none, [.text " x  y "], false, false, false⟩) ∧
    (E true true).isArr ((P true true).base.vars ((E true true).base.ctl 8).var) = true ∧
    ((P true true).sels 8).opts.map (·.sel) = [true, true] :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

/-- `change_event`, `multiple_change`: the page of a run has no error, and `BornP` holds. -/
example : BornP (E true true) (P true true) :=
  after_born (laws true true) (i := 7) (by decide) rfl (fair true true rfl rfl).1 (by decide +kernel)

/-- `options_change`: the variable 8 becomes true, so that the single `select` gets a third option. -/
example :
    let as : List (Nat × Val) := [(8, .bool true)]
    (run (E true true) (P true true) (assigns as)).base.vars ≠ (P true true).base.vars ∧
    touched (E true true).base.J ((P true true).sels 7).opts (single.opts (run (E true true) (P true true) (assigns as)).base.vars) = true ∧
    (run (E true true) (P true true) (assigns as ++ [.tick])).base.error = none :=
  ⟨fun h => absurd (congrFun h 8) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- `multiple_invalid`: the program assigns a Number, in development and in production mode. -/
example : ∀ dev,
    (E dev true).base.J.strictEq (.num 3) ((P dev true).base.vars ((E dev true).base.ctl 8).var) = false ∧
    (run (E dev true) (P dev true) [.assign ((E dev true).base.ctl 8).var (.num 3), .tick]).base.error = none ∧
    Invalid (E dev true).S multi.mult (.num 3) ∧
    touched (E dev true).base.J ((P dev true).sels 8).opts
      (multi.opts (Pkg11Bindings05.upd (P dev true).base.vars ((E dev true).base.ctl 8).var (.num 3))) = false := by
  intro dev
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩ <;> cases dev <;> decide +kernel

/-- `multiple_invalid_mount`: the bound value is a Number at the mount. -/
example : ∀ dev, (mount (E dev true) (vars (.str "a") (.num 3)) els).base.error = none ∧
    Invalid (E dev true).S multi.mult ((mount (E dev true) (vars (.str "a") (.num 3)) els).base.vars ((E dev true).base.ctl 8).var) := by
  intro dev
  refine ⟨?_, rfl, ?_, ?_⟩ <;> cases dev <;> decide +kernel

/-- `multiple_invalid_mount_sel`: the bound value is a Number at the mount; the default value has selected the second option. -/
example : Alone (E true true) 8 ∧ Stays (E true true) multi (vars (.str "a") (.num 3)) ∧
    Invalid (E true true).S multi.mult (vars (.str "a") (.num 3) ((E true true).base.ctl 8).var) ∧
    (createSel (E true true).S (vars (.str "a") (.num 3)) multi).opts.map (·.sel) = [false, true] := by
  refine ⟨?_, fun _ _ => rfl, ⟨by decide, by decide, by decide⟩, by decide +kernel⟩
  unfold Alone; decide

/-- `default_marks`, `default_precedence`: a bound value that is not undefined. -/
example : single.dflt = some (fun _ => .str "x y") ∧ Alone (E true true) 7 ∧
    (E true true).isUndef (vars (.str "a") .undef ((E true true).base.ctl 7).var) = false ∧
    (after (E true true) (vars (.str "a") .undef) els []).base.error = none :=
  ⟨rfl, by unfold Alone; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `default_initial`: the bound values of both selects are undefined. -/
example : Alone (E true true) 7 ∧ Alone (E true true) 8 ∧
    Stays (E true true) single (vars .undef .undef) ∧ Stays (E true true) multi (vars .undef .undef) ∧
    (∀ kt ∈ single.opts (vars .undef .undef), kt.2.selAttr = false) ∧
    (∀ kt ∈ single.opts (vars .undef .undef),
      (E true true).base.J.same ((mkOpt (E true true).base.J kt.1 kt.2).ov (E true true).base.J) .undef = false) ∧
    (∃ kt ∈ single.opts (vars .undef .undef), dfltMatch (E true true).S false (.str "x y") (mkOpt (E true true).base.J kt.1 kt.2) = true) ∧
    dfltValid (E true true).S true (.arr 5 [.str "b"]) = true ∧
    (∃ kt ∈ multi.opts (vars .undef .undef), dfltMatch (E true true).S true (.arr 5 [.str "b"]) (mkOpt (E true true).base.J kt.1 kt.2) = true) ∧
    (after (E true true) (vars .undef .undef) els []).base.error = none ∧
    (after (E true true) (vars .undef .undef) els []).base.vars 6 = .str "x y" ∧
    (after (E true true) (vars .undef .undef) els []).base.vars 7 = newArr 1 [.str "b"] := by
  refine ⟨by unfold Alone; decide +kernel, by unfold Alone; decide +kernel, fun σ' h => ?_, fun _ _ => rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h8 := h 8 (by decide +kernel)
  unfold single; dsimp only; rw [h8]

/-- The theorems on form reset: a reset of the form, in which every control is, without a listener that prevents it. -/
theorem resetOf (tr : Bool) (i : Nat) (hi : i < 9) : ResetOf (E true tr) (P true tr) i 0 [⟨false, [(0, .str "z")]⟩] :=
  .of_settled (settled_after (laws true tr) (by cases tr <;> decide +kernel)) hi rfl rfl (by cases tr <;> decide +kernel)

/-- `due_reset` with `idle_after`: a reset directly after an edit, a choice and an assignment, without a tick between them. -/
example :
    let l : List (Step Val) := [.user 0 (.value "w"), .pick 7 [0] true, .assign 2 (.bool false)]
    Idle (E true true) (run (E true true) (P true true) l) ∧ due (E true true) (run (E true true) (P true true) l) = true ∧
      (runMicro (E true true) (run (E true true) (P true true) l) [.reset 0 [], .tick]).base.error = none ∧
      (runMicro (E true true) (run (E true true) (P true true) l) [.reset 0 [], .tick]).base.vars 0 = .str "d" := by
  refine ⟨idle_after (laws true true) (fun s hs => ?_) (by decide +kernel), by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> trivial

/-- `group_form_reset`: the members that are bound to the variable of the checkbox group. -/
example : ∀ j ∈ (E true true).members 0, ((E true true).base.ctl j).var = ((E true true).base.ctl 3).var →
    (E true true).sel j = none ∧ ∃ g' v', ((E true true).base.ctl j).kind = .group g' true v' := by
  intro j hj h
  have hj : j < 9 := ((mem_members _ _ _).mp hj).1
  have h : (ctl j).var = 3 := h
  match j, hj with
  | 3, _ => exact ⟨rfl, 0, .str "g", rfl⟩
  | 4, _ => exact ⟨rfl, 0, .str "h", rfl⟩
  | 0, _ | 1, _ | 2, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [ctl, ctls] at h

/-- `files_form_reset`: a host with `DataTransfer` and one without; the values after the reset. -/
example : (E true true).newFiles = some newFiles ∧ (E true false).newFiles = none ∧
    (run (E true true) (P true true) [.reset 0 [], .tick]).base.vars 0 = .str "d" ∧
    (run (E true true) (P true true) [.reset 0 [], .tick]).base.vars 1 = .str "7" ∧
    (run (E true true) (P true true) [.reset 0 [], .tick]).base.vars 2 = .bool true ∧
    (run (E true true) (P true true) [.reset 0 [], .tick]).base.vars 4 = .null ∧
    (run (E true true) (P true true) [.reset 0 [], .tick]).base.vars 6 = .str "x y" := by
  refine ⟨rfl, rfl, ?_⟩; decide +kernel

/-- `form_reset_canceled`: the second listener prevents the reset, the first one assigns. -/
example :
    let ls : List (Lst Val) := [⟨false, [(0, .str "z")]⟩, ⟨true, []⟩]
    ls.any (·.prevent) = true ∧ (run (E true true) (P true true) [.reset 0 ls, .tick]).base.error = none ∧
      (run (E true true) (P true true) [.reset 0 ls, .tick]).base.vars 0 = .str "z" := by
  decide +kernel

end SvelteRender.Pkg11Bindings06.Examples
