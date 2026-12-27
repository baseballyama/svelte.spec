/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the scope of a fragment with const tags
  (`SvelteRender/Pkg10TemplateTags11.lean`, `declare`).

  * `write_inv`, `write_sig`: an assignment to a state variable;
  * `bindTag`, `scopeP`: the values of the names of a fragment, without a store: each const tag, in the order of
    EvaluateConstTags, binds the names of its pattern;
  * `eagerP`: the runs at the creation of the const tags, during which the later ones are not initialized;
  * `declare_spec`: `declare` gives a scope with these values.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Runs

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat out referenceError noSlot strictEq)

set_option autoImplicit false

section
variable {C : Cfg}

/-! ## Assignments -/

theorem write_cells (n : Nat) (v : Val) (s : Store) :
    (write C n v s).cells = s.cells ∧ (write C n v s).log = s.log := by
  unfold write; split <;> exact ⟨rfl, rfl⟩

/-- **[const.lazy]** The version of a state variable is the number of its changes: an assignment of an equal value
    is none. -/
theorem write_sig (n : Nat) (v : Val) (s : Store) (hn : n < s.sigs.length) (i : Nat) :
    (write C n v s).sig i = if i = n ∧ C.eqv (s.sig n).2 v = false then ((s.sig n).1 + 1, v) else s.sig i := by
  unfold write
  by_cases h : C.eqv (s.sig n).2 v = true
  · simp [h]
  · rw [ite_eq_right h]
    by_cases hi : i = n
    · subst hi; simp [Store.sig, hn] at h ⊢; simp [h]
    · simp [Store.sig, hi, List.getElem?_set_ne (Ne.symm hi)]

theorem eqv_eq {a b : Val} (h : C.eqv a b = true) : a = b := by
  simp only [Cfg.eqv, Bool.and_eq_true] at h; exact strictEq_eq h.1

/-- After an assignment the state variable has the value. -/
theorem write_vals (n : Nat) (v : Val) (s : Store) (hn : n < s.sigs.length) (i : Nat) :
    (write C n v s).vals i = if i = n then v else s.vals i := by
  simp only [Store.vals, write_sig n v s hn]
  by_cases hi : i = n
  · subst hi
    cases h : C.eqv (s.sig i).2 v with
    | true => simp [eqv_eq h]
    | false => simp
  · simp [hi]

theorem write_mono (n : Nat) (v : Val) (s : Store) : Mono C s (write C n v s) := by
  intro b m w h
  cases b with
  | sig i =>
    simp only [cur] at h ⊢
    cases h
    refine ⟨_, _, rfl, ?_⟩
    by_cases hn : n < s.sigs.length
    · rw [write_sig n v s hn]
      split
      · rename_i h; rw [h.1]; exact ⟨Nat.le_succ _, fun h => by simp only at h; omega⟩
      · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · have : (write C n v s).sig i = s.sig i := by
        unfold write; split
        · rfl
        · simp only [Store.sig, List.set_eq_of_length_le (Nat.le_of_not_lt hn)]
      rw [this]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | value _ => exact ⟨m, w, h, Nat.le_refl _, fun _ => rfl⟩
  | late _ _ => exact ⟨m, w, h, Nat.le_refl _, fun _ => rfl⟩
  | tag c d x env => exact ⟨m, w, by simpa only [cur, (write_cells n v s).1] using h, Nat.le_refl _, fun _ => rfl⟩

/-- An assignment keeps the invariant. It runs nothing. -/
theorem write_inv {s : Store} (hi : Inv C s) (n : Nat) (v : Val) : Inv C (write C n v s) := by
  obtain ⟨h1, h2⟩ := write_cells (C := C) n v s
  have h3 : ∀ c, (write C n v s).runs c = s.runs c := fun c => by simp only [Store.runs, h2]
  refine ⟨fun c d env m h => ?_, fun c d env m h => ?_, fun c h => ?_⟩
  · rw [h1] at h
    exact WfS.mono (fun c d env m h => ⟨m, by rw [h1]; exact h⟩) (Nat.le_refl _) (hi.wf _ _ _ _ h)
  · rw [h1] at h
    have h4 := hi.memo _ _ _ _ h
    cases m with
    | none => simpa only [MemoOk, h3] using h4
    | some m =>
      obtain ⟨h5, h6, h7, sn, h8, h9, h10⟩ := h4
      exact ⟨h5, fun dep hd => (write_mono n v s).depOk (h6 dep hd), by rw [h3]; exact h7, sn,
        fun x => Nat.le_trans (h8 x) ((write_mono n v s).verS_le _ _), h9, by rw [h3]; exact h10⟩
  · rw [h3]; exact hi.zero c (by simpa only [Live, h1] using h)

/-! ## New cells -/

mutual
theorem valid_congr {s s' : Store} (hs : s'.sigs = s.sigs) (hc : ∀ c, Live s c → s'.cells[c]? = s.cells[c]?) :
    ∀ (b : Bnd) (n : Nat), Valid s b n → Valid s' b n
  | .sig _, _, h => by simpa only [Valid, Store.sig, hs] using h
  | .value _, _, h => by simpa only [Valid] using h
  | .late c _, _, h => by
    simp only [Valid] at h ⊢
    refine ⟨h.1, ?_⟩
    obtain ⟨d, env, m, h1⟩ := h.2
    exact ⟨d, env, m, (hc c h.2).trans h1⟩
  | .tag c d x env, n, h => by
    simp only [Valid] at h ⊢
    obtain ⟨m, h1, h2, h3⟩ := h
    exact ⟨m, (hc c ⟨_, _, _, h1⟩).trans h1, h2, fun dep hd => validS_congr hs hc env _ _ (h3 dep hd)⟩
theorem validS_congr {s s' : Store} (hs : s'.sigs = s.sigs) (hc : ∀ c, Live s c → s'.cells[c]? = s.cells[c]?) :
    ∀ (env : List (String × Bnd)) (x : String) (n : Nat), ValidS s env x n → ValidS s' env x n
  | [], _, _, h => by simpa only [ValidS] using h
  | (y, b) :: env, x, n, h => by
    simp only [ValidS] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact valid_congr hs hc b n h
    · rw [ite_eq_right ‹_›]; exact validS_congr hs hc env x n h
end

/-- Cells that were not initialized have changed: they are still not, or have a derived that has not run. -/
structure Grown (s s' : Store) : Prop where
  sigs : s'.sigs = s.sigs
  log : s'.log = s.log
  old : ∀ c, Live s c → s'.cells[c]? = s.cells[c]?
  new : ∀ c d env m, ¬ Live s c → s'.cells[c]? = some (.live d env m) → m = none

theorem Grown.rel {s s' : Store} (h : Grown s s') : Rel C s s' := by
  refine ⟨h.sigs, fun c d env m hc => ⟨m, (h.old c ⟨_, _, _, hc⟩).trans hc⟩, fun b n w hb => ?_,
    fun k b n _ hv => valid_congr h.sigs h.old b n hv, ⟨[], by simp [h.log], by simp, fun _ he => (by cases he), fun _ he => by cases he⟩,
    fun ho c d env m hc => ?_⟩
  rotate_left
  · by_cases hl : Live s c
    · obtain ⟨h1, h2⟩ := ho c d env m ((h.old c hl).symm.trans hc)
      exact ⟨by simpa only [Store.runs, h.log] using h1, fun dep hd => validS_congr h.sigs h.old _ _ _ (h2 dep hd)⟩
    · cases h.new c d env _ hl hc
  refine ⟨n, w, ?_, Nat.le_refl _, fun _ => rfl⟩
  cases b with
  | sig i => simpa only [cur, Store.sig, h.sigs] using hb
  | value _ => exact hb
  | late _ _ => exact hb
  | tag c d x env =>
    simp only [cur] at hb ⊢
    split at hb
    · rename_i m h1
      rw [(h.old c ⟨_, _, _, h1⟩).trans h1]; exact hb
    · cases hb

theorem Grown.inv {s s' : Store} (h : Grown s s') (hi : Inv C s)
    (hw : ∀ c d env, ¬ Live s c → s'.cells[c]? = some (.live d env none) → WfS s c env) : Inv C s' := by
  have hr : ∀ c, s'.runs c = s.runs c := fun c => by simp only [Store.runs, h.log]
  refine ⟨fun c d env m hc => ?_, fun c d env m hc => ?_, fun c hc => ?_⟩
  · refine (h.rel (C := C)).wfS ?_
    by_cases hl : Live s c
    · exact hi.wf c d env m ((h.old c hl).symm.trans hc)
    · cases h.new c d env m hl hc
      exact hw c d env hl hc
  · by_cases hl : Live s c
    · have h1 := hi.memo c d env m ((h.old c hl).symm.trans hc)
      cases m with
      | none => simpa only [MemoOk, hr] using h1
      | some m =>
        obtain ⟨h5, h6, h7, sn, h8, h9, h10⟩ := h1
        exact ⟨h5, fun dep hd => (h.rel (C := C)).depOk (h6 dep hd), by rw [hr]; exact h7, sn,
          fun x => Nat.le_trans (h8 x) ((h.rel (C := C)).verS_le _ _), h9, by rw [hr]; exact h10⟩
    · cases h.new c d env m hl hc
      simp only [MemoOk, hr]; exact hi.zero c hl
  · rw [hr]
    exact hi.zero c fun ⟨d, env, m, h1⟩ => hc ⟨d, env, m, (h.old c ⟨d, env, m, h1⟩).trans h1⟩

/-! ## Values without a store -/

/-- The scope after the const tag `d`: the names of its pattern have the values that destructuring gives, the others
    are unchanged (const.value). -/
def bindTag (ρ : PEnv) (d : Tag) : PEnv := fun x => if x ∈ d.names then tagVal ρ d x else ρ x

/-- The scope before the const tags `ds`: reading one of their names yields `r`. -/
def latesP (r : PEnv) (ds : List Tag) (ρ : PEnv) : PEnv := fun x => if ∃ d ∈ ds, x ∈ d.names then r x else ρ x

/-- The scope of a fragment with the const tags `ds` (in the order of their evaluation) in the scope `ρ`
    (sec-evaluateconsttags): in the initializer of a const tag, a name of a later one is `unspec`. -/
def scopeP (C : Cfg) (ds : List Tag) (ρ : PEnv) : PEnv :=
  ds.foldl bindTag (latesP (fun x => .ok (C.unspec x)) ds ρ)

/-- Run the const tags `ds` in order, each in the scope of the tags before it, up to the first exception. -/
def runAll : PEnv → List Tag → Except Val Unit
  | _, [] => .ok ()
  | ρ, d :: ds => match out (answers ρ) d.prog with
    | .ok _ => runAll (bindTag ρ d) ds
    | .error e => .error e

/-- The runs when the const tags are created on the server and in development mode: a name of a const tag that is not
    initialized is a ReferenceError (const.forward-reference-runes). -/
def eagerP (ds : List Tag) (ρ : PEnv) : Except Val Unit :=
  runAll (latesP (fun _ => .error referenceError) ds ρ) ds

/-- EvaluateConstTags without a store (sec-evaluateconsttags). -/
def openP (C : Cfg) (eager : Bool) (tags : List Tag) (ρ : PEnv) : Except Val PEnv :=
  if eager then (eagerP (C.order tags) ρ).map fun _ => scopeP C (C.order tags) ρ
  else .ok (scopeP C (C.order tags) ρ)

/-- Reads of later const bindings when all are initialized. -/
def Cfg.late (C : Cfg) : Nat → String → Except Val Val := fun _ x => .ok (C.unspec x)

/-- `L'` yields the values that `L` yields. -/
def Refines (L L' : Nat → String → Except Val Val) : Prop := ∀ c x w, L c x = .ok w → L' c x = .ok w

theorem out_mono {α : Type} {ρ ρ' : PEnv} (h : ∀ x w, ρ x = .ok w → ρ' x = .ok w) :
    ∀ (p : P α) (a : α), out (answers ρ) p = .ok a → out (answers ρ') p = .ok a
  | .ret _, _, he => he
  | .throw _, _, he => by cases he
  | .note _ k, a, he => out_mono h k a he
  | .ask q k, a, he => by
    simp only [out] at he ⊢
    cases h1 : answers ρ q with
    | error e => rw [h1] at he; cases he
    | ok v =>
      rw [h1] at he
      have h2 : answers ρ' q = .ok v := by
        cases q <;> simp only [answers] at h1 ⊢ <;> first | exact h _ _ h1 | cases h1
      rw [h2]; exact out_mono h _ a he

mutual
theorem val_mono {L L' : Nat → String → Except Val Val} (h : Refines L L') (σ : Nat → Val) :
    ∀ (b : Bnd) (w : Val), val L σ b = .ok w → val L' σ b = .ok w
  | .sig _, _, he | .value _, _, he => by simpa only [val] using he
  | .late c x, w, he => by simp only [val] at he ⊢; exact h c x w he
  | .tag c d x env, w, he => by
    simp only [val, tagVal] at he ⊢
    cases h1 : out (answers (look L σ env)) d.prog with
    | error e => rw [h1] at he; cases he
    | ok V => rw [h1] at he; rw [out_mono (look_mono h σ env) _ _ h1]; exact he
theorem look_mono {L L' : Nat → String → Except Val Val} (h : Refines L L') (σ : Nat → Val) :
    ∀ (env : List (String × Bnd)) (x : String) (w : Val), look L σ env x = .ok w → look L' σ env x = .ok w
  | [], _, _, he => by simp only [look] at he; cases he
  | (y, b) :: env, x, w, he => by
    simp only [look] at he ⊢
    split at he
    · rw [ite_eq_left ‹_›]; exact val_mono h σ b w he
    · rw [ite_eq_right ‹_›]; exact look_mono h σ env x w he
end

mutual
/-- All const tags that the binding can read are initialized. -/
def Rest (s : Store) : Bnd → Prop
  | .late c _ => Live s c
  | .tag _ _ _ env => RestS s env
  | _ => True
/-- `Rest` for the bindings of a scope. -/
def RestS (s : Store) : List (String × Bnd) → Prop
  | [] => True
  | (_, b) :: env => Rest s b ∧ RestS s env
end

theorem Live.mono {s s' : Store} (h : Lives s s') {c : Nat} : Live s c → Live s' c := fun ⟨_, _, _, h1⟩ =>
  let ⟨_, h2⟩ := h _ _ _ _ h1
  ⟨_, _, _, h2⟩

mutual
theorem Rest.mono {s s' : Store} (h : Lives s s') : ∀ (b : Bnd), Rest s b → Rest s' b
  | .sig _, _ | .value _, _ => by simp only [Rest]
  | .late _ _, hr => by simp only [Rest] at hr ⊢; exact hr.mono h
  | .tag _ _ _ env, hr => by simp only [Rest] at hr ⊢; exact RestS.mono h env hr
theorem RestS.mono {s s' : Store} (h : Lives s s') : ∀ (env : List (String × Bnd)), RestS s env → RestS s' env
  | [], _ => by simp only [RestS]
  | (_, b) :: env, hr => by simp only [RestS] at hr ⊢; exact ⟨Rest.mono h b hr.1, RestS.mono h env hr.2⟩
end

mutual
theorem val_rest {s : Store} {L L' : Nat → String → Except Val Val} (h : ∀ c x, Live s c → L c x = L' c x)
    (σ : Nat → Val) : ∀ (b : Bnd), Rest s b → val L σ b = val L' σ b
  | .sig _, _ | .value _, _ => by simp only [val]
  | .late c x, hr => by simp only [Rest] at hr; simp only [val]; exact h c x hr
  | .tag _ _ _ env, hr => by simp only [Rest] at hr; simp only [val]; rw [look_rest h σ env hr]
theorem look_rest {s : Store} {L L' : Nat → String → Except Val Val} (h : ∀ c x, Live s c → L c x = L' c x)
    (σ : Nat → Val) : ∀ (env : List (String × Bnd)), RestS s env → look L σ env = look L' σ env
  | [], _ => by funext x; simp only [look]
  | (y, b) :: env, hr => by
    simp only [RestS] at hr
    funext x; simp only [look]; rw [val_rest h σ b hr.1, look_rest h σ env hr.2]
end

theorem lateV_live {s : Store} {c : Nat} (h : Live s c) (x : String) : C.lateV s c x = .ok (C.unspec x) := by
  obtain ⟨_, _, _, h⟩ := h; simp only [Cfg.lateV, h]

theorem lateV_ok {s : Store} {c : Nat} {x : String} {w : Val} (h : C.lateV s c x = .ok w) :
    Live s c ∧ w = C.unspec x := by
  simp only [Cfg.lateV] at h
  split at h
  · cases h; exact ⟨⟨_, _, _, ‹_›⟩, rfl⟩
  · cases h

/-- The scope of a fragment that is instantiated has the values `look C.late`. -/
theorem look_settled {s : Store} {env : Scope} (h : RestS s env) (σ : Nat → Val) :
    look (C.lateV s) σ env = look C.late σ env := look_rest (fun _ x h => lateV_live h x) σ env h

/-! ## Reads in the scope of an instance -/

/-- `rd` gives a version and a value (or an exception as the value) for every name. -/
def Total (C : Cfg) (k : Nat) (env : Scope) (rd : String → Store → Res (Nat × Except Val Val)) : Prop :=
  ∀ s, Inv C s → WfS s k env → RestS s env → ∀ x, ∃ nv, (rd x s).1 = .ok nv

theorem runP_total {α : Type} {k : Nat} {env : Scope} {rd : String → Store → Res (Nat × Except Val Val)}
    (hrd : ReadS C k env rd) (ht : Total C k env rd) : ∀ (p : P α) (s : Store), Inv C s → WfS s k env → RestS s env →
    ∃ r, (runP rd p s).1 = .ok r
  | .ret _, _, _, _, _ | .throw _, _, _, _, _ | .ask (.late _) _, _, _, _, _ | .ask .elem _, _, _, _, _
  | .ask (.slot _) _, _, _, _, _ | .ask (.get _ _) _, _, _, _, _ | .ask (.own _) _, _, _, _, _ => ⟨_, rfl⟩
  | .note _ p, s, hi, hw, hr => runP_total hrd ht p s hi hw hr
  | .ask (.glob x) p, s, hi, hw, hr => by
    have h := hrd s hi hw x
    obtain ⟨nv, h1⟩ := ht s hi hw hr x
    simp only [runP]
    revert h h1
    generalize rd x s = r
    obtain ⟨r, s1⟩ := r
    intro h h1
    simp only at h1
    subst h1
    simp only [Res.andThen]
    cases nv.2 with
    | error e => exact ⟨_, rfl⟩
    | ok v =>
      obtain ⟨r, h2⟩ := runP_total hrd ht (p v) s1 h.inv (h.quiet.toRel.wfS hw) (RestS.mono h.quiet.toRel.live _ hr)
      simp only
      generalize runP rd (p v) s1 = r2 at h2 ⊢
      obtain ⟨r2, s2⟩ := r2
      simp only at h2
      subst h2
      exact ⟨_, rfl⟩

theorem check_total {k : Nat} {env : Scope} {rd : String → Store → Res (Nat × Except Val Val)}
    (hrd : ReadS C k env rd) (ht : Total C k env rd) : ∀ (ds : List Dep) (s : Store), Inv C s → WfS s k env →
    RestS s env → ∃ b, (check rd ds s).1 = .ok b ∧ Inv C (check rd ds s).2 ∧ Quiet C k s (check rd ds s).2
  | [], s, hi, _, _ => ⟨true, rfl, hi, Quiet.refl _ _⟩
  | (x, n, _) :: ds, s, hi, hw, hr => by
    have h := hrd s hi hw x
    obtain ⟨nv, h1⟩ := ht s hi hw hr x
    simp only [check]
    revert h h1
    generalize rd x s = r
    obtain ⟨r, s1⟩ := r
    intro h h1
    simp only at h1
    subst h1
    simp only [Res.andThen]
    split
    · obtain ⟨b, h2, h3, h4⟩ := check_total hrd ht ds s1 h.inv (h.quiet.toRel.wfS hw)
        (RestS.mono h.quiet.toRel.live _ hr)
      exact ⟨b, h2, h3, h.quiet.trans h4⟩
    · exact ⟨false, rfl, h.inv, h.quiet⟩

theorem evalTag_total {c : Nat} {d : Tag} {env : Scope} {rd : String → Store → Res (Nat × Except Val Val)}
    (hrd : ReadS C c env rd) (ht : Total C c env rd) (old : Option Memo) {s : Store} (hi : Inv C s) (hw : WfS s c env)
    (hr : RestS s env) : ∃ m, (evalTag C rd c d env old s).1 = .ok m := by
  obtain ⟨r, h⟩ := runP_total hrd ht d.prog s hi hw hr
  unfold evalTag
  generalize runP rd d.prog s = q at h
  obtain ⟨q, s1⟩ := q
  simp only at h
  subst h
  exact ⟨_, rfl⟩

mutual
/-- A read of a binding all of whose const tags are initialized gives a version, also if its value is an exception. -/
theorem get_total : ∀ (b : Bnd) (k : Nat) (s : Store), Inv C s → WfB s k b → Rest s b → ∃ nv, (get C b s).1 = .ok nv
  | .sig _, _, _, _, _, _ | .value _, _, _, _, _, _ => by simp only [get]; exact ⟨_, rfl⟩
  | .late c x, _, s, _, _, hr => by
    simp only [Rest] at hr
    obtain ⟨_, _, _, h⟩ := hr
    simp only [get, h]; exact ⟨_, rfl⟩
  | .tag c d x env, k, s, hi, hw, hr => by
    simp only [WfB] at hw
    simp only [Rest] at hr
    obtain ⟨_, ⟨mo, hcell⟩, hw⟩ := hw
    have hrd := getS_spec (C := C) env c
    have ht : Total C c env (getS C env) := getS_total env c
    have h : ∃ m, (refresh C (getS C env) c d env s).1 = .ok m := by
      unfold refresh
      rw [hcell]
      cases mo with
      | none => exact evalTag_total hrd ht none hi hw hr
      | some m =>
        obtain ⟨b, h1, h2, h3⟩ := check_total hrd ht m.deps s hi hw hr
        simp only
        generalize check (getS C env) m.deps s = q at h1 h2 h3
        obtain ⟨q, s1⟩ := q
        simp only at h1 h2 h3
        subst h1
        cases b with
        | true => exact ⟨_, rfl⟩
        | false => exact evalTag_total hrd ht _ h2 (h3.toRel.wfS hw) (RestS.mono h3.toRel.live _ hr)
    obtain ⟨m, h⟩ := h
    simp only [get]
    generalize refresh C (getS C env) c d env s = q at h
    obtain ⟨q, s1⟩ := q
    simp only at h
    subst h
    exact ⟨_, rfl⟩
theorem getS_total : ∀ (env : List (String × Bnd)) (k : Nat), Total C k env (getS C env)
  | [], _ => fun _ _ _ _ _ => by simp only [getS]; exact ⟨_, rfl⟩
  | (y, b) :: env, k => fun s hi hw hr x => by
    simp only [WfS] at hw
    simp only [RestS] at hr
    simp only [getS]
    split
    · exact get_total b k s hi hw.1 hr.1
    · exact getS_total env k s hi hw.2 hr.2 x
end

/-! ## The scopes that `declare` makes -/

theorem look_append_map {L : Nat → String → Except Val Val} {σ : Nat → Val} {f : String → Bnd} {env : Scope} :
    ∀ (xs : List String) (x : String), look L σ (xs.map (fun x => (x, f x)) ++ env) x =
      if x ∈ xs then val L σ (f x) else look L σ env x
  | [], x => by simp
  | y :: xs, x => by
    simp only [List.map_cons, List.cons_append, look, look_append_map xs x, List.mem_cons]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]

theorem look_binds {L : Nat → String → Except Val Val} {σ : Nat → Val} (c : Nat) (d : Tag) (env env' : Scope) :
    look L σ (binds c d env ++ env') = fun x => if x ∈ d.names then tagVal (look L σ env) d x
      else look L σ env' x := by
  funext x
  rw [binds, look_append_map (f := fun x => .tag c d x env)]
  simp only [val]

theorem look_lates {L : Nat → String → Except Val Val} {r : PEnv} (h : ∀ c x, L c x = r x) (σ : Nat → Val)
    (env : Scope) : ∀ (ds : List Tag) (c : Nat), look L σ (lates c ds ++ env) = latesP r ds (look L σ env)
  | [], c => by funext x; simp [lates, latesP]
  | d :: ds, c => by
    funext x
    rw [lates, List.append_assoc, look_append_map (f := fun x => .late c x), look_lates h σ env ds (c + 1)]
    simp only [val, h, latesP, List.mem_cons, exists_eq_or_imp]
    by_cases h1 : x ∈ d.names <;> simp [h1]

theorem look_scopeAfter {L : Nat → String → Except Val Val} (σ : Nat → Val) : ∀ (ds : List Tag) (c : Nat)
    (env : Scope), look L σ (scopeAfter c ds env) = ds.foldl bindTag (look L σ env)
  | [], _, _ => rfl
  | d :: ds, c, env => by
    rw [scopeAfter, look_scopeAfter σ ds, look_binds]; rfl

/-- The scope that `declare` makes has the values of `scopeP`. -/
theorem look_opened (σ : Nat → Val) (ds : List Tag) (c : Nat) (env : Scope) :
    look C.late σ (scopeAfter c ds (lates c ds ++ env)) = scopeP C ds (look C.late σ env) := by
  rw [look_scopeAfter, look_lates (L := C.late) (r := fun x => .ok (C.unspec x)) (fun _ _ => rfl)]; rfl

theorem wfS_append {s : Store} {k : Nat} : ∀ {env env' : Scope}, WfS s k (env ++ env') ↔ WfS s k env ∧ WfS s k env'
  | [], _ => by simp [WfS]
  | (_, _) :: env, env' => by simp only [List.cons_append, WfS, wfS_append (env := env), and_assoc]

theorem restS_append {s : Store} : ∀ {env env' : Scope}, RestS s (env ++ env') ↔ RestS s env ∧ RestS s env'
  | [], _ => by simp [RestS]
  | (_, _) :: env, env' => by simp only [List.cons_append, RestS, restS_append (env := env), and_assoc]

theorem wfS_map {s : Store} {k : Nat} {f : String → Bnd} (h : ∀ x, WfB s k (f x)) : ∀ (xs : List String),
    WfS s k (xs.map (fun x => (x, f x)))
  | [] => by simp only [List.map_nil, WfS]
  | x :: xs => by simp only [List.map_cons, WfS]; exact ⟨h x, wfS_map h xs⟩

theorem restS_map {s : Store} {f : String → Bnd} (h : ∀ x, Rest s (f x)) : ∀ (xs : List String),
    RestS s (xs.map (fun x => (x, f x)))
  | [] => by simp only [List.map_nil, RestS]
  | x :: xs => by simp only [List.map_cons, RestS]; exact ⟨h x, restS_map h xs⟩

theorem wfS_lates {s : Store} {k : Nat} : ∀ (ds : List Tag) (c : Nat), WfS s k (lates c ds)
  | [], _ => by simp only [lates, WfS]
  | d :: ds, c => by
    simp only [lates, wfS_append]
    exact ⟨wfS_map (fun x => by simp only [WfB]) _, wfS_lates ds _⟩

theorem restS_lates {s : Store} : ∀ (ds : List Tag) (c : Nat), (∀ i, i < ds.length → Live s (c + i)) →
    RestS s (lates c ds)
  | [], _, _ => by simp only [lates, RestS]
  | d :: ds, c, h => by
    simp only [lates, restS_append]
    refine ⟨restS_map (fun x => by simp only [Rest]; exact h 0 (Nat.zero_lt_succ _)) _,
      restS_lates ds _ fun i hi => ?_⟩
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rwa [show c + (i + 1) = c + 1 + i by omega] at this

theorem restS_scopeAfter {s : Store} : ∀ (ds : List Tag) (c : Nat) (env : Scope), RestS s env →
    RestS s (scopeAfter c ds env)
  | [], _, _, h => h
  | d :: ds, c, env, h => restS_scopeAfter ds _ _
      (restS_append.mpr ⟨restS_map (fun x => by simp only [Rest]; exact h) _, h⟩)

/-! ## EvaluateConstTags -/

/-- What `declareL` does with the cells from `c` on. -/
structure Declared (C : Cfg) (c : Nat) (ds : List Tag) (env : Scope) (s : Store) (r : Res Scope) : Prop where
  inv : Inv C r.2
  rel : Rel C s r.2
  length : r.2.cells.length = s.cells.length
  live : ∀ c', Live r.2 c' → Live s c' ∨ c ≤ c'
  ok : ∀ env', r.1 = .ok env' → env' = scopeAfter c ds env ∧ WfS r.2 (c + ds.length) env' ∧
    ∀ i, i < ds.length → Live r.2 (c + i)

theorem wfS_binds {s : Store} {c : Nat} {d : Tag} {env : Scope} {m : Option Memo}
    (h : s.cells[c]? = some (.live d env m)) (hw : WfS s c env) : WfS s (c + 1) (binds c d env ++ env) := by
  refine wfS_append.mpr ⟨wfS_map (fun x => ?_) _, WfS.mono (fun _ _ _ m h => ⟨m, h⟩) (Nat.le_succ _) hw⟩
  simp only [WfB]
  exact ⟨Nat.lt_succ_self _, ⟨m, h⟩, hw⟩

theorem Declared.cons {c : Nat} {d : Tag} {ds : List Tag} {env : Scope} {s s1 : Store} {r : Res Scope}
    (h1 : Rel C s s1) (h2 : s1.cells.length = s.cells.length) (h3 : ∀ c', Live s1 c' → Live s c' ∨ c' = c)
    (hc : Live s1 c) (h : Declared C (c + 1) ds (binds c d env ++ env) s1 r) :
    Declared C c (d :: ds) env s r := by
  refine ⟨h.inv, h1.trans h.rel, h.length.trans h2, fun c' hl => ?_, fun env' he => ?_⟩
  · rcases h.live c' hl with hl | hl
    · rcases h3 c' hl with hl | hl
      · exact .inl hl
      · exact .inr (by omega)
    · exact .inr (by omega)
  · obtain ⟨h4, h5, h6⟩ := h.ok env' he
    refine ⟨h4, ?_, fun i hi => ?_⟩
    · rw [List.length_cons, show c + (ds.length + 1) = c + 1 + ds.length by omega]; exact h5
    · cases i with
      | zero => exact hc.mono h.rel.live
      | succ i =>
        rw [show c + (i + 1) = c + 1 + i by omega]
        exact h6 i (Nat.lt_of_succ_lt_succ hi)

/-- **[const.lazy], [const.forward-reference-runes.lazy]** On the client outside development mode, the creation of
    the const tags runs no initializer, and does not fail. -/
theorem declareL_lazy : ∀ (ds : List Tag) (c : Nat) (env : Scope) (s : Store), Inv C s → WfS s c env →
    (∀ i, i < ds.length → s.cells[c + i]? = some .uninit) →
    Declared C c ds env s (declareL C false c ds env s) ∧
    (declareL C false c ds env s).1 = .ok (scopeAfter c ds env) ∧
    (declareL C false c ds env s).2.log = s.log
  | [], c, env, s, hi, hw, _ => ⟨⟨hi, Rel.refl _, rfl, fun _ h => .inl h, fun env' h => by
      cases h; exact ⟨rfl, hw, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩, rfl, rfl⟩
  | d :: ds, c, env, s, hi, hw, hu => by
    have hc : s.cells[c]? = some .uninit := hu 0 (Nat.zero_lt_succ _)
    have hlen := (List.getElem?_eq_some_iff.mp hc).1
    have hnl : ¬ Live s c := fun ⟨_, _, _, h⟩ => by rw [hc] at h; cases h
    simp only [declareL, Bool.false_eq_true, ite_false]
    generalize hs : ({ s with cells := s.cells.set c (.live d env none) } : Store) = s1
    have h1 : s1.cells = s.cells.set c (.live d env none) := by rw [← hs]
    have hcell : s1.cells[c]? = some (.live d env none) := by rw [h1]; simp [hlen]
    have hne : ∀ c', c' ≠ c → s1.cells[c']? = s.cells[c']? := fun c' h => by
      rw [h1]; exact List.getElem?_set_ne (Ne.symm h)
    have hg : Grown s s1 := by
      refine ⟨by rw [← hs], by rw [← hs], fun c' hl => hne c' fun h => hnl (h ▸ hl), fun c' d' env' m hl h => ?_⟩
      by_cases h2 : c' = c
      · subst h2; rw [hcell] at h; cases h; rfl
      · rw [hne c' h2] at h; exact absurd ⟨_, _, _, h⟩ hl
    have hr := hg.rel (C := C)
    obtain ⟨h2, h3, h4⟩ := declareL_lazy ds (c + 1) (binds c d env ++ env) s1 (hg.inv hi fun c' d' env' hl h => by
        by_cases h2 : c' = c
        · subst h2; rw [hcell] at h; cases h; exact hw
        · rw [hne c' h2] at h; exact absurd ⟨_, _, _, h⟩ hl)
      (wfS_binds hcell (hr.wfS hw)) (fun i h => by
        rw [show c + 1 + i = c + (i + 1) by omega, hne _ (by omega)]
        exact hu (i + 1) (Nat.succ_lt_succ h))
    refine ⟨h2.cons hr (by rw [h1, List.length_set]) (fun c' hl => ?_) ⟨_, _, _, hcell⟩, h3, by rw [h4, ← hs]⟩
    by_cases h5 : c' = c
    · exact .inr h5
    · obtain ⟨d', env', m', h6⟩ := hl
      rw [hne c' h5] at h6; exact .inl ⟨_, _, _, h6⟩

/-- The scope `env` in which the const tag with the cell `c` runs has the values `ρ`: each name has the same value
    also when more const tags are initialized, or is one of the const tags `ds`, whose cells are `c` and the next
    ones. -/
def Agrees (L : Nat → String → Except Val Val) (σ : Nat → Val) (c : Nat) (ds : List Tag) (env : Scope) (ρ : PEnv) :
    Prop := ∀ y, (∀ L', Refines L L' → look L' σ env y = ρ y) ∨
  (∃ i d, ds[i]? = some d ∧ y ∈ d.names ∧ ρ y = .error referenceError ∧ ∀ L', look L' σ env y = L' (c + i) y)

/-- **[const.server], [const.forward-reference-runes]** On the server and in development mode, the creation of the
    const tags runs the initializers in order, each once, up to the first exception: the runs of the cells from `c0`
    on are those of the new const tags. -/
theorem declareL_eager (c0 : Nat) : ∀ (ds : List Tag) (c : Nat) (env : Scope) (s : Store) (ρ : PEnv), Inv C s →
    WfS s c env → (∀ i, i < ds.length → s.cells[c + i]? = some .uninit) → c0 ≤ c →
    Agrees (C.lateV s) s.vals c ds env ρ →
    (∀ c', c0 ≤ c' → c' < c → ∃ b n, WfB s c b ∧ Valid s b n ∧ ∃ d x e, b = .tag c' d x e) →
    Declared C c ds env s (declareL C true c ds env s) ∧
    (declareL C true c ds env s).1 = (runAll ρ ds).map (fun _ => scopeAfter c ds env) ∧
    ∃ l, (declareL C true c ds env s).2.log = s.log ++ l ∧
      ((declareL C true c ds env s).1.isOk = true →
        l.filter (fun e => c0 ≤ e.1) = (ds.zipIdx c).map (fun e => (e.2, e.1.label)) ∧
        ∀ c', c0 ≤ c' → c' < c + ds.length →
          ∃ b n, WfB (declareL C true c ds env s).2 (c + ds.length) b ∧ Valid (declareL C true c ds env s).2 b n ∧
            ∃ d x e, b = .tag c' d x e)
  | [], c, env, s, ρ, hi, hw, _, _, _, hv => ⟨⟨hi, Rel.refl _, rfl, fun _ h => .inl h, fun env' h => by
      cases h; exact ⟨rfl, hw, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩, rfl, [], by simp [declareL],
        fun _ => ⟨rfl, hv⟩⟩
  | d :: ds, c, env, s, ρ, hi, hw, hu, h0, ha, hv => by
    have hc : s.cells[c]? = some .uninit := hu 0 (Nat.zero_lt_succ _)
    have hlen := (List.getElem?_eq_some_iff.mp hc).1
    have hun : ∀ i, i < (d :: ds).length → ∀ x, C.lateV s (c + i) x = .error referenceError := fun i h x => by
      simp only [Cfg.lateV, hu i h]
    have hρ : look (C.lateV s) s.vals env = ρ := by
      funext y
      rcases ha y with h | ⟨i, d', h1, _, h2, h3⟩
      · exact h _ fun _ _ _ h => h
      · rw [h3, hun i (List.getElem?_eq_some_iff.mp h1).1, h2]
    have h := evalTag_spec (d := d) (getS_spec env c) hi hlen hw (.inl ⟨hc, rfl⟩) (fun _ h => by cases h)
    simp only [declareL, ite_true, runAll]
    revert h
    generalize evalTag C (getS C env) c d env none s = r
    obtain ⟨r, s1⟩ := r
    intro h
    have hval := h.value
    rw [hρ] at hval
    have hthrow : ∀ e, Declared C c (d :: ds) env s (.error e, s1) ∧ ∃ l, s1.log = s.log ++ l := fun e => by
      obtain ⟨l, h1, _⟩ := h.below
      exact ⟨⟨h.inv, h.rel, h.length, fun c' hl => (h.same c' hl).imp id (fun h => by omega),
        fun _ h => by cases h⟩, l, h1⟩
    cases r with
    | error e =>
      simp only [kept] at hval
      simp only [Res.andThen, ← hval]
      obtain ⟨h1, l, h2⟩ := hthrow e
      exact ⟨h1, rfl, l, h2, fun h => by cases h⟩
    | ok m =>
      simp only [kept] at hval
      simp only [Res.andThen, ← hval]
      cases hmv : m.value with
      | error e =>
      simp only
      obtain ⟨h1, l, h2⟩ := hthrow e
      exact ⟨h1, rfl, l, h2, fun h => by cases h⟩
      | ok V =>
      simp only
      rw [hmv] at hval
      obtain ⟨hcell, hreads, l1, hl1, hl1c⟩ := h.ok m rfl
      simp only at hcell hl1
      have hw1 := h.rel.wfS hw
      have hu1 : ∀ i, i < ds.length → s1.cells[c + 1 + i]? = some .uninit := fun i h1 => by
        rw [h.above _ (by omega), show c + 1 + i = c + (i + 1) by omega]
        exact hu (i + 1) (Nat.succ_lt_succ h1)
      have href : Refines (C.lateV s) (C.lateV s1) := fun c' x w h1 => by
        obtain ⟨h2, h3⟩ := lateV_ok h1
        rw [h3]; exact lateV_live (h2.mono h.rel.live) x
      have hvc : ∀ x, Valid s1 (.tag c d x env) m.ver := fun x => by
        simp only [Valid]; exact ⟨m, hcell, rfl, fun dep hd => (hreads dep hd).2⟩
      have hwc : ∀ x, WfB s1 (c + 1) (.tag c d x env) := fun x => by
        simp only [WfB]; exact ⟨Nat.lt_succ_self _, ⟨_, hcell⟩, hw1⟩
      have ha1 : Agrees (C.lateV s1) s1.vals (c + 1) ds (binds c d env ++ env) (bindTag ρ d) := fun y => by
        rw [h.rel.vals]
        by_cases hy : y ∈ d.names
        · refine .inl fun L' hL => ?_
          rw [look_binds]
          simp only [bindTag, ite_eq_left hy, tagVal]
          have h1 : out (answers (look L' s.vals env)) d.prog = .ok V := by
            refine out_mono (fun x w hx => ?_) _ _ hval.symm
            rw [← hρ] at hx
            exact look_mono (fun c x w hw => hL c x w (href c x w hw)) _ _ _ _ hx
          rw [h1, ← hval]
        · rcases ha y with h1 | ⟨i, d', h1, h2, h3, h4⟩
          · refine .inl fun L' hL => ?_
            rw [look_binds]
            simp only [bindTag, ite_eq_right hy]
            exact h1 L' fun c x w hw => hL c x w (href c x w hw)
          · cases i with
            | zero => cases h1; exact absurd h2 hy
            | succ i =>
              refine .inr ⟨i, d', h1, h2, by simp only [bindTag, ite_eq_right hy]; exact h3, fun L' => ?_⟩
              rw [look_binds]
              simp only [ite_eq_right hy]
              rw [h4, show c + (i + 1) = c + 1 + i by omega]
      obtain ⟨h1, h2, l2, h3, h4⟩ := declareL_eager c0 ds (c + 1) (binds c d env ++ env) s1 (bindTag ρ d) h.inv
        (wfS_binds hcell hw1) hu1 (Nat.le_succ_of_le h0) ha1 (fun c' h5 h6 => by
          by_cases h7 : c' = c
          · subst h7; exact ⟨_, _, hwc "", hvc "", _, _, _, rfl⟩
          · obtain ⟨b, n, h8, h9, h10⟩ := hv c' h5 (by omega)
            exact ⟨b, n, WfB.mono h.rel.live (Nat.le_succ _) h8, h.rel.keep _ b n h8 h9, h10⟩)
      refine ⟨h1.cons h.rel h.length h.same ⟨_, _, _, hcell⟩, h2, l1 ++ [(c, d.label)] ++ l2, ?_, fun hok => ?_⟩
      · rw [h3, hl1]; simp only [List.append_assoc]
      · obtain ⟨h5, h6⟩ := h4 hok
        refine ⟨?_, by rw [List.length_cons, show c + (ds.length + 1) = c + 1 + ds.length by omega]; exact h6⟩
        have h7 : l1.filter (fun e => decide (c0 ≤ e.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he h8
          have h8 : c0 ≤ e.1 := of_decide_eq_true h8
          obtain ⟨b, n, h9, h10, d', x', e', rfl⟩ := hv e.1 h8 (hl1c e he)
          obtain ⟨l, h11, _, _, h12⟩ := h.rel.log
          have h13 : l = l1 ++ [(c, d.label)] := by
            simp only at h11
            rw [hl1, List.append_assoc] at h11
            exact (List.append_cancel_left h11).symm
          exact h12 e (by rw [h13]; exact List.mem_append_left _ he) c d' x' e' n h9 h10
        rw [List.filter_append, List.filter_append, h7, h5]
        simp [List.zipIdx_cons, h0]

/-- The scope of a fragment with the const tags `tags` whose first cell is `c`, in the scope `env`. -/
def openEnv (C : Cfg) (c : Nat) (tags : List Tag) (env : Scope) : Scope :=
  scopeAfter c (C.order tags) (lates c (C.order tags) ++ env)

theorem look_openEnv (σ : Nat → Val) (c : Nat) (tags : List Tag) (env : Scope) :
    look C.late σ (openEnv C c tags env) = scopeP C (C.order tags) (look C.late σ env) := look_opened σ _ c env

/-- A scope of an instance: its const tags are initialized. -/
def Good (s : Store) (env : Scope) : Prop := WfS s s.cells.length env ∧ RestS s env

theorem Good.mono {s s' : Store} (h : Lives s s') (hl : s.cells.length ≤ s'.cells.length) {env : Scope}
    (hg : Good s env) : Good s' env := ⟨WfS.mono h hl hg.1, RestS.mono h env hg.2⟩

/-- The number of the cell and the label of each const tag of a fragment, in the order of their evaluation. -/
def Cfg.runsOf (C : Cfg) (c : Nat) (tags : List Tag) : List (Nat × Option String) :=
  ((C.order tags).zipIdx c).map fun e => (e.2, e.1.label)

theorem getElem_uninit {s : Store} (ds : List Tag) {i : Nat} (h : i < ds.length) :
    (s.cells ++ ds.map (fun _ => Cell.uninit))[s.cells.length + i]? = some .uninit := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp [h]

/-- **[const.value], [const.before-use]** EvaluateConstTags gives a scope in which each name has the value that
    `scopeP` gives, or it throws what the first failing run throws. -/
theorem declare_spec {eager : Bool} {tags : List Tag} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env) :
    Inv C (declare C eager tags env s).2 ∧ Rel C s (declare C eager tags env s).2 ∧
    s.cells.length ≤ (declare C eager tags env s).2.cells.length ∧
    (declare C eager tags env s).1.map (look C.late s.vals) = openP C eager tags (look C.late s.vals env) ∧
    (∀ env', (declare C eager tags env s).1 = .ok env' → Good (declare C eager tags env s).2 env' ∧
      ∃ c, env' = openEnv C c tags env) ∧
    ∃ l, (declare C eager tags env s).2.log = s.log ++ l ∧
      if eager then (declare C eager tags env s).1.isOk = true →
        l.filter (fun e => s.cells.length ≤ e.1) = C.runsOf s.cells.length tags
      else l = [] := by
  generalize hds : C.order tags = ds
  have hnew : ∀ c d e m, ¬ Live s c →
      (s.cells ++ ds.map (fun _ => Cell.uninit))[c]? = some (.live d e m) → False := fun c d e m h h1 => by
    rcases Nat.lt_or_ge c s.cells.length with h2 | h2
    · rw [List.getElem?_append_left h2] at h1; exact absurd ⟨_, _, _, h1⟩ h
    · rw [List.getElem?_append_right h2] at h1
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
      simp at h4
  have hgrow : Grown s { s with cells := s.cells ++ ds.map (fun _ => .uninit) } :=
    ⟨rfl, rfl, fun c ⟨d, e, m, h⟩ => List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,
      fun c d e m h h1 => (hnew c d e m h h1).elim⟩
  have hr := hgrow.rel (C := C)
  have hi1 := hgrow.inv hi fun c d e h h1 => (hnew c d e none h h1).elim
  have hw : WfS { s with cells := s.cells ++ ds.map (fun _ => .uninit) } s.cells.length
      (lates s.cells.length ds ++ env) := wfS_append.mpr ⟨wfS_lates _ _, hr.wfS hg.1⟩
  have hu := fun i (h : i < ds.length) => getElem_uninit (s := s) ds h
  have hgood : ∀ {r : Res Scope}, Declared C s.cells.length ds (lates s.cells.length ds ++ env)
      { s with cells := s.cells ++ ds.map (fun _ => .uninit) } r → ∀ env', r.1 = .ok env' →
      Good r.2 env' ∧ ∃ c, env' = openEnv C c tags env := fun h env' he => by
    obtain ⟨h1, h2, h3⟩ := h.ok env' he
    have h4 := h.length
    simp only [List.length_append, List.length_map] at h4
    refine ⟨⟨by rw [h4]; exact h2, ?_⟩, _, by rw [openEnv, hds]; exact h1⟩
    rw [h1]
    exact restS_scopeAfter _ _ _ (restS_append.mpr
      ⟨restS_lates _ _ h3, RestS.mono (hr.trans h.rel).live _ hg.2⟩)
  have hle : ∀ {r : Res Scope}, Declared C s.cells.length ds (lates s.cells.length ds ++ env)
      { s with cells := s.cells ++ ds.map (fun _ => .uninit) } r → s.cells.length ≤ r.2.cells.length := fun h => by
    have h4 := h.length
    simp only [List.length_append, List.length_map] at h4
    omega
  unfold declare openP Cfg.runsOf
  rw [hds]
  cases eager with
  | false =>
    obtain ⟨h1, h2, h3⟩ := declareL_lazy (C := C) ds _ _ _ hi1 hw hu
    refine ⟨h1.inv, hr.trans h1.rel, hle h1, ?_, hgood h1, [], by rw [h3]; simp, by simp⟩
    rw [h2]
    simp only [Except.map, Bool.false_eq_true, ite_false]
    rw [look_opened]
  | true =>
    have ha : Agrees (C.lateV { s with cells := s.cells ++ ds.map (fun _ => .uninit) }) s.vals s.cells.length ds
        (lates s.cells.length ds ++ env)
        (latesP (fun _ => .error referenceError) ds (look C.late s.vals env)) := by
      have hrest : ∀ L', Refines (C.lateV { s with cells := s.cells ++ ds.map (fun _ => .uninit) }) L' →
          look L' s.vals env = look C.late s.vals env := fun L' hL =>
        look_rest (fun c x h => hL c x _ (lateV_live (h.mono hr.live) x)) _ _ hg.2
      have : ∀ (es : List Tag) (c : Nat) (y : String),
          (∀ L', Refines (C.lateV { s with cells := s.cells ++ ds.map (fun _ => .uninit) }) L' →
            look L' s.vals (lates c es ++ env) y =
              latesP (fun _ => .error referenceError) es (look C.late s.vals env) y) ∨
          (∃ i d, es[i]? = some d ∧ y ∈ d.names ∧
            latesP (fun _ => .error referenceError) es (look C.late s.vals env) y = .error referenceError ∧
            ∀ L', look L' s.vals (lates c es ++ env) y = L' (c + i) y) := by
        intro es
        induction es with
        | nil => exact fun c y => .inl fun L' hL => by simp [lates, latesP, hrest L' hL]
        | cons d es ih =>
          intro c y
          have h1 : ∀ L', look L' s.vals (lates c (d :: es) ++ env) y =
              if y ∈ d.names then L' c y else look L' s.vals (lates (c + 1) es ++ env) y := fun L' => by
            rw [lates, List.append_assoc, look_append_map (f := fun x => .late c x)]
            simp only [val]
          by_cases hy : y ∈ d.names
          · refine .inr ⟨0, d, rfl, hy, ?_, fun L' => by rw [h1, ite_eq_left hy]; rfl⟩
            simp only [latesP, List.mem_cons, exists_eq_or_imp, hy, true_or, ite_true]
          · have h2 : latesP (fun _ => .error referenceError) (d :: es) (look C.late s.vals env) y =
                latesP (fun _ => .error referenceError) es (look C.late s.vals env) y := by
              simp only [latesP, List.mem_cons, exists_eq_or_imp, hy, false_or]
            rcases ih (c + 1) y with h3 | ⟨i, d', h3, h4, h5, h6⟩
            · exact .inl fun L' hL => by rw [h1, ite_eq_right hy, h2]; exact h3 L' hL
            · refine .inr ⟨i + 1, d', h3, h4, by rw [h2]; exact h5, fun L' => ?_⟩
              rw [h1, ite_eq_right hy, h6, show c + 1 + i = c + (i + 1) by omega]
      exact this ds _
    obtain ⟨h1, h2, l, h3, h4⟩ := declareL_eager (C := C) s.cells.length ds _ _ _ _ hi1 hw hu (Nat.le_refl _) ha
      (fun c' h h' => absurd h' (Nat.not_lt_of_le h))
    refine ⟨h1.inv, hr.trans h1.rel, hle h1, ?_, hgood h1, l, h3, ?_⟩
    · rw [h2]
      simp only [ite_true, eagerP]
      cases runAll (latesP (fun _ => .error referenceError) ds (look C.late s.vals env)) ds with
      | error e => rfl
      | ok u => simp only [Except.map]; rw [look_opened]
    · simp only [ite_true]; exact fun h => (h4 h).1

end

end SvelteRender.Pkg10TemplateTags11
