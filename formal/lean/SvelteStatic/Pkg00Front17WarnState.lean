/-
  Annex D.5 (SvelteStatic), work package 00-front-17: the operations on state that `Pkg00Front09.Case` leaves out
  (conformance.runtime.no-other-warnings).

  `Case` describes operations that complete, without `svelte-ignore` comments. Here:

  * `includesQ` and `assignQ`: the search methods and the assignment whose value is used, with checks that never leave the
    call or throw (state.dev.equality-array-methods, state.dev.assignment-value-stale); every run of them, whether it
    completes or throws, has its warning exactly when its condition occurs (`search_every`, `assign_every`);
  * `mutate_threw`: a mutation through a prop that throws has no warning (props.mutate.warning);
  * the comments: `snapshotAt`, `mutation_commented`, `binding_commented`, `site_commented` (markup.ignore.runtime);
  * `Wd`: every `derived_inert` that a read of a derived emits, in whatever state it starts, is one of a derived that has
    a value and whose owner is destroyed or paused then (derived.inert, derived.inert.paused).
-/
import SvelteStatic.Pkg00Front09Occ
import SvelteSSR.Pkg02Markup15Ignore

namespace SvelteStatic.Pkg00Front17WarnState

open SvelteStatic.Pkg00Front09

section ops
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap
open SvelteSSR.Pkg02Markup15 (flag flag_iff flag_true)
open SvelteStatic.Pkg02Markup05 (Ignoring)

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P]

/-! ## Checks that do not throw -/

/-- An operation whose exception is caught: `none` if it threw. -/
def attempt {α : Type} (m : M P α) : M P (Option α) := fun h => (m h).bind fun
  | .ok a h' => .ret (.ok (some a) h')
  | .err _ h' => .ret (.ok none h')

theorem attempt_ok {α : Type} {m : M P α} {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 : H P} {a : α}
    {A : List (Prg.Act (SV P))} (e : (m h).exec eq σ = (.ok a h1, A, σ1)) :
    (attempt m h).exec eq σ = (.ok (some a) h1, A, σ1) := by
  unfold attempt; rw [Prg.exec_bind, e]; simp [Prg.exec]

theorem attempt_err {α : Type} {m : M P α} {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 : H P} {x : Err}
    {A : List (Prg.Act (SV P))} (e : (m h).exec eq σ = (.err x h1, A, σ1)) :
    (attempt m h).exec eq σ = (.ok none h1, A, σ1) := by
  unfold attempt; rw [Prg.exec_bind, e]; simp [Prg.exec]

/-- A run of an operation that emits no warning, whatever its completion is. -/
theorem keep_exec {α : Type} {m : M P α} (hm : KeepW m) {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h : H P}
    {r : Res P α} {A : List (Prg.Act (SV P))} (e : (m h).exec eq σ = (r, A, σ1)) : r.mem.warns = h.warns := by
  have := Prg.All.exec eq σ _ (hm h); rwa [e] at this

section search
variable (E : StateExt.Env P)

/-- The check of a search method that found nothing: the elements at the scanned indices are read in order, up to the first that
    stands for the item; a read that throws ends the check, and the exception does not leave the call
    (state.dev.equality-array-methods). -/
def scan (o item : XJ P) : List Nat → M P Unit
  | [] => M.pure ()
  | j :: js => M.bind (attempt (vGet E o (.idx j))) fun
    | none => M.pure ()
    | some x => fun h => if xjEq E.O (unwrap E h x) item then warn "state_proxy_equality_mismatch" h else scan o item js h

/-- `includes`, `indexOf` or `lastIndexOf` of an array in the mode `E.dev`. -/
def includesQ (client mounted : Bool) (o item : XJ P) (m : Search) (fi : Option Int) : M P Int :=
  M.bind (searchA E o item m fi) (fun r => M.bind (if E.dev && client && mounted && !r.2.1 then
      scan E o item (scanned m r.2.2 fi) else M.pure ()) (fun _ => M.pure r.1))

/-- The condition of the clause for the scanned indices: one of the elements that the check reads unwraps to the item. -/
inductive Hit (eq : Nat → SV P → SV P → Bool) (o item : XJ P) : List Nat → H P → (Nat → SV P) → Prop
  | here {j : Nat} {js : List Nat} {h h1 : H P} {σ σ1 : Nat → SV P} {x : XJ P} {A : List (Prg.Act (SV P))} :
      (vGet E o (.idx j) h).exec eq σ = (.ok x h1, A, σ1) → xjEq E.O (unwrap E h1 x) item = true → Hit eq o item (j :: js) h σ
  | later {j : Nat} {js : List Nat} {h h1 : H P} {σ σ1 : Nat → SV P} {x : XJ P} {A : List (Prg.Act (SV P))} :
      (vGet E o (.idx j) h).exec eq σ = (.ok x h1, A, σ1) → Hit eq o item js h1 σ1 → Hit eq o item (j :: js) h σ

variable {E}

theorem scan_exec (hE : EnvKeepW E) (eq : Nat → SV P → SV P → Bool) (o item : XJ P) : ∀ (js : List Nat) (h : H P) (σ : Nat → SV P),
    ∃ h' A σ', (scan E o item js h).exec eq σ = (.ok () h', A, σ') ∧
      (Hit E eq o item js h σ → h'.warns = h.warns ++ ["state_proxy_equality_mismatch"]) ∧
      (¬ Hit E eq o item js h σ → h'.warns = h.warns)
  | [], h, σ => ⟨h, [], σ, rfl, (fun hh => nomatch hh), fun _ => rfl⟩
  | j :: js, h, σ => by
    rcases e : (vGet E o (.idx j) h).exec eq σ with ⟨r, A, σ1⟩
    have hk := keep_exec (KeepW.vGet hE o (.idx j)) e
    cases r with
    | err x h1 =>
      refine ⟨h1, A ++ [], σ1, by unfold scan; rw [bind_ok (attempt_err e)]; rfl, fun hh => ?_, fun _ => hk⟩
      cases hh with
      | here e' _ => rw [e] at e'; cases e'
      | later e' _ => rw [e] at e'; cases e'
    | ok x h1 =>
      cases hx : xjEq E.O (unwrap E h1 x) item with
      | true =>
        refine ⟨{ h1 with warns := h1.warns ++ ["state_proxy_equality_mismatch"] }, A ++ [], σ1,
          by unfold scan; rw [bind_ok (attempt_ok e)]; simp only [hx, ite_true]; rfl, fun _ => ?_, fun hn => absurd (.here e hx) hn⟩
        have hk : h1.warns = h.warns := hk
        show h1.warns ++ _ = _; rw [hk]
      | false =>
        obtain ⟨h', B, σ', e2, w1, w2⟩ := scan_exec hE eq o item js h1 σ1
        have hk : h1.warns = h.warns := hk
        have hi : Hit E eq o item (j :: js) h σ ↔ Hit E eq o item js h1 σ1 := by
          constructor
          · intro hh
            cases hh with
            | here e' hx' => rw [e] at e'; cases e'; rw [hx] at hx'; cases hx'
            | later e' hh => rw [e] at e'; cases e'; exact hh
          · exact .later e
        refine ⟨h', A ++ B, σ', ?_, fun hh => by rw [w1 (hi.mp hh), hk], fun hh => by rw [w2 (mt hi.mpr hh), hk]⟩
        unfold scan
        rw [bind_ok (attempt_ok e)]
        simp only [hx, Bool.false_eq_true, ite_false, e2]

variable (E)
/-- The condition of state.dev.equality-array-methods in a run of the method. -/
def SearchOcc (client mounted : Bool) (o item : XJ P) (m : Search) (fi : Option Int) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) : Prop :=
  client = true ∧ mounted = true ∧ ∃ r h1 A σ1, (searchA E o item m fi h).exec eq σ = (.ok r h1, A, σ1) ∧ r.2.1 = false ∧
    Hit E eq o item (scanned m r.2.2 fi) h1 σ1

variable {E}
/-- **Every call of a search method**, whether it completes or throws, and whatever the elements do when the check reads them: the
    warning is emitted exactly when its condition occurs, and the check changes no result (state.dev.equality-array-methods). -/
theorem search_every (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P) (m : Search) (fi : Option Int)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((E.dev = true ∧ SearchOcc E client mounted o item m fi eq σ h →
        newWarns (includesQ E client mounted o item m fi) eq σ h = ["state_proxy_equality_mismatch"]) ∧
      (¬ (E.dev = true ∧ SearchOcc E client mounted o item m fi eq σ h) →
        newWarns (includesQ E client mounted o item m fi) eq σ h = [])) ∧
    ∀ r h1, ((searchA E o item m fi h).exec eq σ).1 = .ok r h1 →
      ∃ h', ((includesQ E client mounted o item m fi h).exec eq σ).1 = .ok r.1 h' := by
  have ks : KeepW (searchA E o item m fi) := kw_searchA E hE o item m fi
  rcases e : (searchA E o item m fi h).exec eq σ with ⟨r, A, σ1⟩
  have hk := keep_exec ks e
  cases r with
  | err x h1 =>
    refine ⟨⟨?_, fun _ => ?_⟩, fun _ _ h => by cases h⟩
    · rintro ⟨_, _, _, _, _, _, _, e', _⟩; rw [e] at e'; cases e'
    · refine newWarns_of ?_
      unfold includesQ; rw [bind_err e, List.append_nil]; exact hk
  | ok r h1 =>
    have hk : h1.warns = h.warns := hk
    unfold includesQ newWarns
    rw [bind_ok e]
    dsimp only
    cases hc : E.dev && client && mounted && !r.2.1 with
    | false =>
      refine ⟨⟨?_, fun _ => by simp [M.bind, M.pure, Prg.exec, Res.mem, hk]⟩,
        fun r' _ h => by cases h; exact ⟨h1, by simp [M.bind, M.pure, Prg.exec]⟩⟩
      rintro ⟨h1, h2, h3, r', _, _, _, e', h4, _⟩
      rw [e] at e'; cases e'
      simp [h1, h2, h3, h4] at hc
    | true =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      obtain ⟨h', B, σ', e2, w1, w2⟩ := scan_exec hE eq o item (scanned m r.2.2 fi) h1 σ1
      simp only [ite_true]
      rw [bind_ok e2]
      refine ⟨⟨?_, fun hn => ?_⟩, fun r' _ h => by cases h; exact ⟨h', rfl⟩⟩
      · rintro ⟨_, _, _, r', _, _, _, e', _, hh⟩
        rw [e] at e'; cases e'
        show h'.warns.drop _ = _
        rw [w1 hh, hk, List.drop_left]
      · show h'.warns.drop _ = _
        rw [w2 fun hh => hn ⟨c1, c2, c3, r, h1, A, σ1, e, c4, hh⟩, hk, List.drop_length]
end search

/-! ## The assignment whose value is used -/

section assign
variable (E : StateExt.Env P)

/-- `o.k op rhs` whose value is `used`, with the check that MUST NOT throw (state.dev.assignment-value-stale): when the read of the
    property throws, there is no value to compare. -/
def assignQ (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) (rhs : M P (XJ P)) (op : AssignOp) : M P (XJ P) :=
  M.bind (assignMember E J o k rhs op) (fun a =>
    if E.dev && client && used then
      M.bind (attempt (untrack (getMember E o k))) (fun
        | some cur => M.bind (if isStateProxy E cur && !xjEq E.O a cur then warn "assignment_value_stale" else M.pure ()) (fun _ => M.pure a)
        | none => M.pure a)
    else M.pure a)

/-- The condition of state.dev.assignment-value-stale in a run of the assignment. -/
def AssignOcc (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) (rhs : M P (XJ P)) (op : AssignOp)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Prop :=
  client = true ∧ used = true ∧ ∃ a h1 A σ1 cur h2 B σ2, (assignMember E J o k rhs op h).exec eq σ = (.ok a h1, A, σ1) ∧
    (untrack (getMember E o k) h1).exec eq σ1 = (.ok cur h2, B, σ2) ∧ isStateProxy E cur = true ∧ xjEq E.O a cur = false

variable {E}
/-- **Every assignment to a member expression**, whether it completes or throws: the warning is emitted exactly when its condition
    occurs, and an assignment that completes has its value, whatever the property contains (state.dev.assignment-value-stale,
    state.dev.assignment-value-stale-statement: without `used` there is no warning). -/
theorem assign_every (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs)
    (op : AssignOp) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((E.dev = true ∧ AssignOcc E J client used o k rhs op eq σ h →
        newWarns (assignQ E J client used o k rhs op) eq σ h = ["assignment_value_stale"]) ∧
      (¬ (E.dev = true ∧ AssignOcc E J client used o k rhs op eq σ h) →
        newWarns (assignQ E J client used o k rhs op) eq σ h = [])) ∧
    ∀ a h1, ((assignMember E J o k rhs op h).exec eq σ).1 = .ok a h1 →
      ∃ h', ((assignQ E J client used o k rhs op h).exec eq σ).1 = .ok a h' := by
  rcases e : (assignMember E J o k rhs op h).exec eq σ with ⟨r, A, σ1⟩
  have hk := keep_exec (kw_assignMember E hE J o k hr op) e
  cases r with
  | err x h1 =>
    refine ⟨⟨?_, fun _ => ?_⟩, fun _ _ h => by cases h⟩
    · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, e', _⟩; rw [e] at e'; cases e'
    · refine newWarns_of ?_
      unfold assignQ; rw [bind_err e, List.append_nil]; exact hk
  | ok a h1 =>
    have hk : h1.warns = h.warns := hk
    unfold assignQ newWarns
    rw [bind_ok e]
    dsimp only
    cases hc : E.dev && client && used with
    | false =>
      refine ⟨⟨?_, fun _ => by simp [M.pure, Prg.exec, Res.mem, hk]⟩,
        fun _ _ h => by cases h; exact ⟨h1, by simp [M.pure, Prg.exec]⟩⟩
      rintro ⟨h1, h2, h3, _⟩; simp [h1, h2, h3] at hc
    | true =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      simp only [ite_true]
      rcases e2 : (untrack (getMember E o k) h1).exec eq σ1 with ⟨r2, B, σ2⟩
      have hk2 := keep_exec (kw_untrack (KeepW.getMember hE.fns o k)) e2
      cases r2 with
      | err x h2 =>
        have hk2 : h2.warns = h1.warns := hk2
        rw [bind_ok (attempt_err e2)]
        refine ⟨⟨?_, fun _ => by simp [M.pure, Prg.exec, Res.mem, hk, hk2]⟩, fun _ _ h => by cases h; exact ⟨h2, rfl⟩⟩
        rintro ⟨_, _, _, _, _, _, _, _, _, _, _, e', e3, _⟩
        rw [e] at e'; cases e'; rw [e2] at e3; cases e3
      | ok cur h2 =>
        have hk2 : h2.warns = h1.warns := hk2
        rw [bind_ok (attempt_ok e2)]
        dsimp only
        cases hw : isStateProxy E cur && !xjEq E.O a cur with
        | false =>
          refine ⟨⟨?_, fun _ => by simp [M.bind, M.pure, Prg.exec, Res.mem, hk, hk2]⟩,
            fun _ _ h => by cases h; exact ⟨h2, by simp [M.bind, M.pure, Prg.exec]⟩⟩
          rintro ⟨_, _, _, _, _, _, _, _, _, _, _, e', e3, h4, h5⟩
          rw [e] at e'; cases e'; rw [e2] at e3; cases e3
          simp [h4, h5] at hw
        | true =>
          refine ⟨⟨fun _ => by simp [warn, M.bind, M.pure, Prg.exec, Res.mem, hk, hk2], fun hn => ?_⟩,
            fun _ _ h => by cases h; exact ⟨_, by simp only [ite_true, warn, M.bind, M.pure]; rfl⟩⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
          exact absurd ⟨c1, c2, c3, a, h1, A, σ1, cur, h2, B, σ2, e, e2, hw.1, hw.2⟩ hn
end assign

/-! ## Mutations and bindings of props -/

section props
variable {E : StateExt.Env P}

/-- An operation that emits no warning when it throws. -/
def Late {α : Type} (m : M P α) : Prop := ∀ h, (m h).All fun
  | .ok _ _ => True
  | .err _ h' => h'.warns = h.warns

theorem Late.of_keep {α : Type} {m : M P α} (hm : KeepW m) : Late m := fun h =>
  Prg.All.imp (fun r hr => by cases r with | ok => trivial | err => exact hr) _ (hm h)

theorem Late.warn (c : String) : Late (P := P) (SvelteReactivity.StateExt.warn c) := fun _ => trivial

theorem Late.bind {α β : Type} {m : M P α} {f : α → M P β} (hm : KeepW m) (hf : ∀ a, Late (f a)) : Late (M.bind m f) := by
  intro h
  unfold M.bind
  apply Prg.All.bind (Q := fun r => r.mem.warns = h.warns) _ _ (hm h)
  intro r hr
  cases r with
  | ok a h' =>
    refine Prg.All.imp (fun r' hr' => ?_) _ (hf a h')
    cases r' with
    | ok => trivial
    | err => exact hr'.trans hr
  | err e h' => exact hr

theorem Late.run {α : Type} {m : M P α} (hm : Late m) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P}
    (hx : ∃ x h1, ((m h).exec eq σ).1 = .err x h1) : newWarns m eq σ h = [] := by
  obtain ⟨x, h1, hx⟩ := hx
  have := Prg.All.exec eq σ _ (hm h)
  rw [hx] at this
  exact newWarns_of (by rw [hx, List.append_nil]; exact this)

theorem keep_new {α : Type} {m : M P α} (hm : KeepW m) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns m eq σ h = [] := newWarns_of (by rw [List.append_nil]; exact Prg.All.exec eq σ _ (hm h))

/-- **A mutation through a prop that throws emits no warning** (props.mutate.warning: the warning is one of a mutation that took
    place): neither when the mutation throws nor when a getter that the check calls does. -/
theorem mutate_threw (hE : EnvSilent E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) : Late (Pkg06Props06.mutate E I m) := by
  rw [mutate_split]
  refine .bind (mutation_production_none (I := prod I) hE.fns hE.prims hA hu hs rfl) (fun _ => ?_)
  unfold Pkg06Props06.check
  split
  · exact .of_keep (.pure _)
  · split
    · refine .bind (hA _) (fun v => .bind (KeepW.follow hE.fns _ v) (fun b => ?_))
      split
      · exact .warn _
      · exact .of_keep (.pure _)
    · exact .of_keep (.pure _)

/-- **A mutation of a member of a rest object, and one with a comment, emits no warning**, whatever the props hold and whether it
    completes or throws (state.dev.ownership-rest, markup.ignore.runtime). -/
theorem mutate_quiet (hE : EnvSilent E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) (hq : (∀ d, m.root ≠ .prop d) ∨ m.ignored = true) :
    KeepW (Pkg06Props06.mutate E I m) := by
  rw [mutate_split]
  refine .bind (mutation_production_none (I := prod I) hE.fns hE.prims hA hu hs rfl) (fun _ => ?_)
  unfold Pkg06Props06.check
  split
  · exact .pure _
  · rename_i d hd
    rcases hq with hq | hq
    · exact absurd hd (hq d)
    · simp only [hq, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]; exact .pure _

/-- A prop that the parent component passes as `undefined`: no object of the parent is changed (props.mutate.warning). -/
theorem mutate_undefined (hE : EnvSilent E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) {d : Field P} (hroot : m.root = .prop d)
    {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 h3 : H P} {B : List (Prg.Act (SV P))}
    (hprod : (Pkg06Props06.mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1))
    (hv : ((propGet I.args d.key h1).exec eq σ1).1 = .ok .undef h3) : newWarns (Pkg06Props06.mutate E I m) eq σ h = [] := by
  rcases e : ((Pkg06Props06.mutate E I m h).exec eq σ).1 with ⟨_, h2⟩ | ⟨x, h2⟩
  · have hp : KeepW (Pkg06Props06.mutate E (prod I) m) := mutation_production_none (I := prod I) hE.fns hE.prims hA hu hs rfl
    have hk : h1.warns = h.warns := hp.run (by rw [hprod])
    exact newWarns_of (by rw [e, List.append_nil]; exact (mutation_undefined E hA hroot hprod e hv).trans hk)
  · exact (mutate_threw hE hA hu hs).run ⟨x, h2, e⟩

/-- **Every `bind:` of a prop on a component**, with the comments `cs` that apply to the component: the warning is emitted exactly
    in development mode when the conditions of the clause hold and no comment ignores the code; when the read of the prop
    throws, there is none (props.ownership.binding, markup.ignore.runtime). -/
theorem binding_commented {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d)) (runes : Bool) (cs : List String)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    let p := BindWarns E eq (asDev I) d false h σ ∧ ¬ ∃ d ∈ cs, Ignoring runes d "ownership_invalid_binding"
    (I.dev = true ∧ p → newWarns (bindChild E I d (flag runes cs "ownership_invalid_binding")) eq σ h = ["ownership_invalid_binding"]) ∧
      (¬ (I.dev = true ∧ p) → newWarns (bindChild E I d (flag runes cs "ownership_invalid_binding")) eq σ h = []) := by
  have hiff : BindWarns E eq (asDev I) d (flag runes cs "ownership_invalid_binding") h σ ↔
      BindWarns E eq (asDev I) d false h σ ∧ ¬ ∃ d ∈ cs, Ignoring runes d "ownership_invalid_binding" := by
    have hf := flag_iff (runes := runes) (cs := cs) (SvelteSSR.Pkg02Markup15.runtime_known "ownership_invalid_binding" (by decide))
    constructor
    · rintro ⟨a, b, c, d, e, f, g⟩; exact ⟨⟨a, b, rfl, d, e, f, g⟩, fun h => by rw [hf.mpr h] at c; cases c⟩
    · rintro ⟨⟨a, b, _, d, e, f, g⟩, hn⟩; exact ⟨a, b, Bool.eq_false_iff.mpr (mt hf.mp hn), d, e, f, g⟩
  dsimp only
  rw [← hiff]
  rcases e : ((readLocal I.args d h).exec eq σ).1 with ⟨v, h1⟩ | ⟨x, h1⟩
  · exact binding_new E hA _ ⟨v, h1, e⟩
  · refine ⟨fun hh => ?_, fun _ => ?_⟩
    · obtain ⟨v, h2, h3, _⟩ := hh.2.proxy
      have h3 : ((readLocal I.args d h).exec eq σ).1 = .ok v h2 := h3
      rw [e] at h3; cases h3
    · rcases e2 : ((bindChild E I d (flag runes cs "ownership_invalid_binding") h).exec eq σ).1 with ⟨a, h2⟩ | ⟨y, h2⟩
      · by_cases hc : (I.dev && I.client && !flag runes cs "ownership_invalid_binding" && I.hasParent && decide (d.key = d.name) &&
            !boundOrUnset I.args d.key) = true
        · exfalso
          unfold bindChild at e2
          rw [ite_eq_left hc] at e2
          have e3 : (readLocal I.args d h).exec eq σ = (.err x h1, ((readLocal I.args d h).exec eq σ).2) := by rw [← e]
          rw [bind_err (bind_err e3)] at e2; cases e2
        · unfold bindChild; rw [ite_eq_right hc]
          exact keep_new (.bind (.pure _) (fun _ => .pure _)) eq σ h
      · refine Late.run ?_ ⟨y, h2, e2⟩
        unfold bindChild
        intro h'
        split
        · rw [Pkg06Props06.bind_assoc]
          refine Late.bind hA (fun v => ?_) h'
          split
          · intro h; exact True.intro
          · exact .of_keep (.bind (.pure _) (fun _ => .pure _))
        · exact Late.of_keep (.bind (.pure _) (fun _ => .pure _)) h'

/-! ## `$state.snapshot` and `bind:` with comments -/

variable (E)

/-- `$state.snapshot(v)` in a component, with the comments `cs` that apply to the call or to a node around it: the third
    argument of the compiled call is true when one of them lists the code (sec-svelte-ignore). -/
def snapshotAt (runes : Bool) (cs : List String) (fuel : Nat) (v : XJ P) : M P (XJ P) :=
  snapshot E fuel (E.dev && !flag runes cs "state_snapshot_uncloneable") v

variable {E}
/-- **Every `$state.snapshot`**, whether the copy completes or throws (state.snapshot.warning, markup.ignore.runtime). -/
theorem snapshot_commented (hE : EnvKeepW E) (runes : Bool) (cs : List String) (fuel : Nat) (v : XJ P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns (snapshotAt E runes cs fuel v) eq σ h =
      when (E.dev && (!flag runes cs "state_snapshot_uncloneable" && uncloned E fuel v eq σ h != 0)) "state_snapshot_uncloneable" := by
  have hk := Prg.All.exec eq σ _ (kw_clone hE fuel v .undef ([], 0) h)
  have hs := snapshot_warn E fuel (E.dev && !flag runes cs "state_snapshot_uncloneable") v h eq σ
  unfold snapshotAt uncloned
  apply newWarns_of
  generalize ((clone E fuel v .undef ([], 0) h).exec eq σ).1 = r at hk hs
  cases r with
  | err e h1 => simp only at hs; rw [hs]; simpa [when, Res.mem] using hk
  | ok x h1 =>
    obtain ⟨c, l, unc⟩ := x
    simp only at hs; rw [hs]
    simp only [Res.mem] at hk ⊢
    rw [hk]
    cases E.dev <;> cases flag runes cs "state_snapshot_uncloneable" <;> by_cases hu : unc = 0 <;> simp [when, hu]

/-- **Every `bind:` directive with a member expression**, with the comments that apply to the element (bind.dev.non-reactive,
    markup.ignore.runtime). -/
theorem site_commented (E : StateExt.Env P) (s : BindSite) (runes : Bool) (cs : List String) (client : Bool)
    (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) :
    checkSite E { s with ignored := flag runes cs "binding_property_non_reactive" } client eq k rs =
      when (E.dev && (({ s with ignored := false } : BindSite).checked && client && (rs.any fun r => !r.viaStore && !hasDeps E eq k r) &&
        !flag runes cs "binding_property_non_reactive")) "binding_property_non_reactive" := by
  rw [site_check]
  unfold BindSite.checked
  congr 1
  cases flag runes cs "binding_property_non_reactive" <;> simp
end props
end ops

/-! ## `derived_inert` in every state -/

section derived
open SvelteReactivity SvelteReactivity.Pkg05DerivedEffects03

variable {V X : Type}

/-- From `a` to `b`, the owner of the derived `d` was not changed and not revived, the derived kept having a value, and if
    `derived_inert` was emitted for it, it has a value and its owner is destroyed or paused in `b`. -/
def Wd (d : Nat) (a b : St V X) : Prop :=
  d < a.nd → a.nd ≤ b.nd ∧ (b.ders d).owner = (a.ders d).owner ∧ EffLe a b ∧
    ((a.ders d).val.isSome = true → (b.ders d).val.isSome = true) ∧
    ∃ L, b.log = a.log ++ L ∧ (Ev.warn d ∈ L → Frozen b d)

theorem Wd.trans {d : Nat} {a b e : St V X} (h1 : Wd d a b) (h2 : Wd d b e) : Wd d a e := by
  intro hd
  obtain ⟨n1, o1, f1, v1, L1, e1, w1⟩ := h1 hd
  obtain ⟨n2, o2, f2, v2, L2, e2, w2⟩ := h2 (Nat.lt_of_lt_of_le hd n1)
  refine ⟨Nat.le_trans n1 n2, o2.trans o1, f1.trans f2, v2 ∘ v1, L1 ++ L2, by rw [e2, e1, List.append_assoc], fun h => ?_⟩
  rcases List.mem_append.mp h with h | h
  · exact ⟨by rw [o2]; exact f2.stopped (w1 h).1, v2 (w1 h).2⟩
  · exact w2 h

theorem Wd.same {d : Nat} {a b : St V X} (hn : b.nd = a.nd) (hd : b.ders = a.ders) (he : b.effs = a.effs) (L : List (Ev V X))
    (hl : b.log = a.log ++ L) (hw : Ev.warn d ∉ L) : Wd d a b := fun _ =>
  ⟨Nat.le_of_eq hn.symm, by rw [hd], fun e => by rw [he]; exact EffLe.refl a e, by rw [hd]; exact id, L, hl, fun h => absurd h hw⟩

theorem Wd.refl (d : Nat) (st : St V X) : Wd d st st := .same rfl rfl rfl [] (by simp) (by simp)

theorem Wd.emit (d : Nat) (st : St V X) {ev : Ev V X} (h : ev ≠ .warn d) : Wd d st (st.emit ev) :=
  .same rfl rfl rfl [ev] rfl (by simpa using Ne.symm h)

theorem wd_run (c : Cfg V X) (d : Nat) {rd : Reader V X} (hr : ∀ s st, Wd d st (rd s st).1) (trk : Bool)
    (ae : Option Nat) : ∀ (p : Prog V X) (acc : Acc) (own : List Nat) (st : St V X),
    Wd d st (runP c rd trk ae p acc own st).st := by
  intro p
  induction p with
  | ret v => intro _ _ st; exact .refl _ st
  | throw x => intro _ _ st; exact .refl _ st
  | read s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ (by simp))).trans (ih _ _ own _)
  | readU s k ih => intro acc own st; exact ((hr s st).trans (.emit _ _ (by simp))).trans (ih _ acc own _)
  | create fn k _ ih =>
    intro acc own st
    refine (show Wd d st (createD fn ae st) from fun hd => ?_).trans (ih _ acc _ _)
    have hne : d ≠ st.nd := Nat.ne_of_lt hd
    refine ⟨Nat.le_succ _, ?_, EffLe.refl st, ?_, [.create st.nd ae], rfl, by simp⟩ <;>
      simp [createD, fset, hne]
  | say v next ih => intro acc own st; exact (Wd.emit d st (by simp)).trans (ih acc own _)

theorem wd_handle (d : Nat) (ae : Option Nat) (x : X) (st : St V X) : Wd d st (handleErr ae x st).1 := by
  unfold handleErr
  cases ae with
  | none => exact .refl _ st
  | some e =>
    dsimp only
    split
    · exact .refl _ st
    · split
      · exact .refl _ st
      · split
        · refine fun _ => ⟨Nat.le_refl _, rfl, fun e => ?_, id, [_], rfl, by simp⟩
          simp only [failB]
          split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
          · split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
        · exact .refl _ st

theorem wd_get (c : Cfg V X) (d : Nat) {upd : Nat → St V X → St V X × Option X}
    (h : ∀ m st, Wd d st (upd m st).1) (s : Sig) (st : St V X) : Wd d st (getM c upd s st).1 := by
  cases s with
  | src i => exact .refl _ st
  | der m =>
    have := h m st
    simp only [getM]
    split
    · split <;> next e => rw [e] at this; exact this
    · exact .refl _ st

theorem wd_check (d : Nat) {upd : Nat → St V X → St V X × Option X} (h : ∀ m st, Wd d st (upd m st).1) :
    ∀ (deps : List Dp) (st : St V X), Wd d st (checkDeps upd deps st).1 := by
  intro deps
  induction deps with
  | nil => intro st; exact .refl _ st
  | cons p rest ih =>
    intro st
    unfold Pkg05DerivedEffects03.checkDeps
    split
    · split
      · exact ih st
      · exact .refl _ st
    · next e _ =>
      have := h e st
      split
      · next heq => rw [heq] at this; exact this
      · next heq =>
        rw [heq] at this
        split
        · exact this.trans (ih _)
        · exact this

theorem wd_commit (c : Cfg V X) (d m : Nat) (acc : Acc) (v : Except X V) (st : St V X) : Wd d st (commit c m acc v st) := by
  obtain ⟨_, _, h3, h4, h5, _, _⟩ := commit_rest c m acc v st
  refine fun _ => ⟨Nat.le_of_eq h3.symm, ?_, fun e => by rw [h4]; exact EffLe.refl st e, ?_, [], by rw [h5, List.append_nil], by simp⟩
  · by_cases hm : d = m
    · subst hm; exact (commit_self c d acc v st).2.1
    · unfold Pkg05DerivedEffects03.commit; dsimp only; split <;> simp [fset, hm]
  · by_cases hm : d = m
    · subst hm; exact fun _ => (commit_self c d acc v st).2.2.2
    · unfold Pkg05DerivedEffects03.commit; dsimp only; split <;> simp [fset, hm]

theorem wd_finish (c : Cfg V X) (d m : Nat) (o : Option Nat) (r : Res V X) : Wd d r.st (finishD c m o r).1 := by
  unfold finishD
  split
  · exact wd_commit _ _ _ _ _ _
  · next x _ =>
    have h := wd_handle d o x r.st
    split <;> next e => rw [e] at h; exact h.trans (wd_commit _ _ _ _ _ _)

/-- ExecuteDerived, whatever UpdateDerived of the deriveds that it reads does. -/
theorem wd_exec (c : Cfg V X) (d : Nat) {rec : Rec V X} (h : ∀ stk chk m st, Wd d st (rec stk chk m st).1)
    (stk chk : List Nat) (m : Nat) (st : St V X) : Wd d st (exec c rec stk chk m st).1 := by
  unfold exec
  dsimp only
  split
  · next hf =>
    simp only [Bool.and_eq_true] at hf
    have hm : ∀ ev : Ev V X, ev = .warn m → Ev.warn d ∈ [ev] → Frozen st d := by
      intro ev he h; rw [he] at h
      have : d = m := by simpa using h
      subst this; exact hf
    rcases warnS_cases c m st with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact .emit _ _ (by simp)
    · exact fun _ => ⟨Nat.le_refl _, rfl, EffLe.refl st, id, [.warn m], rfl, hm _ rfl⟩
  · split
    · exact .emit _ _ (by simp)
    · exact ((((Wd.emit d st (by simp)).trans (wd_run c d (wd_get c d (h (m :: stk) chk)) true _ _ [] [] _)).trans
        (wd_finish c d m _ _)).trans (.emit _ _ (by simp))).trans (.emit _ _ (by simp))

theorem wd_upd (c : Cfg V X) (d : Nat) : ∀ (n : Nat) (stk chk : List Nat) (m : Nat) (st : St V X),
    Wd d st (updD c n stk chk m st).1 := by
  intro n
  induction n with
  | zero => intro stk chk m st; exact .emit _ st (by simp)
  | succ n ih =>
    intro stk chk m st
    show Wd d st (updStep c (updD c n) stk chk m st).1
    unfold Pkg05DerivedEffects03.updStep
    split
    · exact .emit _ st (by simp)
    · have hq : Wd d st (isDirty (updD c n stk (m :: chk)) m st).1 := by
        unfold isDirty
        split
        · exact .refl _ st
        · exact wd_check d (ih stk (m :: chk)) _ st
      split
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp))
      · next e => rw [e] at hq; exact hq.trans (.emit _ _ (by simp))
      · next st' e => rw [e] at hq; exact hq.trans (wd_exec c d ih stk chk m st')

/-- The state after a read of the derived `d`, or a check of it by a flush (`Pkg00Front09.touch`). -/
def after (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (d : Nat) (st : St V X) : St V X :=
  let u := updA c n stk chk aborted
  if read then (getM c u (.der d) st).1 else (u d st).1

theorem touch_after (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (d : Nat) (st : St V X) :
    touch c n stk chk aborted read d st = (after c n stk chk aborted read d st).log.drop st.log.length := rfl

theorem wd_after (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (m d : Nat) (st : St V X) :
    Wd d st (after c n stk chk aborted read m st) := by
  have hu : ∀ m st, Wd d st (updA c n stk chk aborted m st).1 := by
    intro m st
    cases aborted
    · exact wd_upd c d (n + 1) stk chk m st
    · exact wd_exec c d (wd_upd c d n) stk chk m st
  unfold after
  cases read
  · exact hu m st
  · exact wd_get c d hu _ st

/-- **`derived_inert` is only emitted for a derived whose owner is destroyed or paused** (derived.inert, derived.inert.paused): in every
    read of a derived `m`, and every check of it by a flush, from every state, whatever the functions of the program do, a
    warning for a derived `d` is one of a derived that has a value and an owner that is destroyed or paused by then. -/
theorem inert_only (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (m : Nat) {d : Nat} {st : St V X}
    (hd : d < st.nd) (hw : Ev.warn d ∈ touch c n stk chk aborted read m st) :
    Frozen (after c n stk chk aborted read m st) d := by
  obtain ⟨_, _, _, _, L, e, h⟩ := wd_after c n stk chk aborted read m d st hd
  refine h ?_
  rw [touch_after, e, List.drop_left] at hw; exact hw

/-- So a derived whose owner is neither destroyed nor paused after the read has no warning. -/
theorem live_silent (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (m : Nat) {d : Nat} {st : St V X}
    (hd : d < st.nd) (hl : (after c n stk chk aborted read m st).stopped (st.ders d).owner = false) :
    (touch c n stk chk aborted read m st).filterMap (inertOf d) = [] := by
  refine inertOf_none fun hw => ?_
  have := (inert_only c n stk chk aborted read m hd hw).1
  rw [(wd_after c n stk chk aborted read m d st hd).2.1, hl] at this; cases this

/-- **A read that a dependency makes throw** emits no `derived_inert` for the derived, whatever its owner is: the exception is the result
    of the read, not a stale value (derived.inert: the read returns the last value). The same for a derived whose dependencies are being
    checked. -/
theorem threw_silent (c : Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat} {d : Nat} {st st' : St V X} {x : X} (hd : d < st.nd)
    (hc : d ∈ chk ∨ (st.ders d).val ≠ none ∧ Pkg05DerivedEffects03.checkDeps (updD c n stk (d :: chk)) (st.ders d).deps st = (st', .abrupt x)) :
    (touch c n stk chk false read d st).filterMap (inertOf d) = [] := by
  rw [touch_eq c n _ _ read hd, getM_state c _ hd]
  show ((Pkg05DerivedEffects03.updStep c (updD c n) stk chk d st).1.log.drop _).filterMap _ = []
  unfold Pkg05DerivedEffects03.updStep
  by_cases hk : d ∈ chk
  · rw [ite_eq_left hk]; simp [St.emit, inertOf]
  · obtain ⟨hv, hc⟩ := hc.resolve_left hk
    have hdirty : isDirty (updD c n stk (d :: chk)) d st = (st', .abrupt x) := by
      unfold isDirty
      cases h : (st.ders d).val with
      | none => exact absurd h hv
      | some v => simpa using hc
    obtain ⟨_, L, e, _, hw⟩ := quiet_check d (quiet_upd c d n stk (d :: chk) List.mem_cons_self) (st.ders d).deps st
    rw [hc] at e
    rw [ite_eq_right hk, hdirty]
    simp only [St.emit] at e ⊢
    rw [e, List.append_assoc, List.drop_left]
    refine inertOf_none ?_
    simp [hw]

/-- **The first evaluation** of a derived is not a read of a stale value: it emits no `derived_inert`, also when the owner is destroyed
    or paused (derived.inert). -/
theorem first_silent (c : Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat} {d : Nat} {st : St V X} (hi : Inv st)
    (ho : Opens stk chk st) (hk : d ∉ chk) (hd : d < st.nd) (hv : (st.ders d).val = none) :
    (touch c n stk chk false read d st).filterMap (inertOf d) = [] := by
  rw [touch_eq c n _ _ read hd, getM_state c _ hd]
  have hdirty : ∀ upd : Nat → St V X → St V X × Option X, isDirty upd d st = (st, .dirty) := by
    intro upd; unfold isDirty; simp [hv]
  have hu : updD c (n + 1) stk chk d st = exec c (updD c n) stk chk d st := by
    show updStep c (updD c n) stk chk d st = _
    unfold Pkg05DerivedEffects03.updStep; rw [ite_eq_right hk, hdirty]
  rw [hu]
  unfold exec
  dsimp only
  simp only [hv, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
  split
  · simp [St.emit, inertOf]
  · next hs =>
    have hi0 : Inv (st.emit (.eval d)) := ⟨hi.sv, hi.dv, hi.dep, hi.new⟩
    have hop : Open st d := .inl hv
    have q := run_ok c (readerOk c (upd_ok c n (d :: stk) chk)) true (st.ders d).owner (st.ders d).fn [] [] (st.emit (.eval d)) hi0
      (ho.push hd hop _) (by intro p hp; cases hp)
    generalize hr : runP c (getM c (updD c n (d :: stk) chk)) true (st.ders d).owner (st.ders d).fn [] []
      (st.emit (.eval d)) = r at q ⊢
    obtain ⟨v, st', e, e2, hf⟩ := finishD_spec c d (st.ders d).owner r q.fr.inv
    have hfr := q.fr.trans (hf _ _)
    obtain ⟨L, e1, _, _, hw⟩ := hfr.log
    have hkeep : st'.ders d = st.ders d := hfr.keep d (.inl List.mem_cons_self) hd
    have hL : Ev.warn d ∉ L := by
      intro h
      have := (hw d h).2.2.2
      rw [hkeep, hv] at this; cases this
    have r5 := (commit_rest c d r.acc v st').2.2.2.2.1
    have : ((((finishD c d (st.ders d).owner r).1.emit (.done d)).emit (.upd d (finishD c d (st.ders d).owner r).2))).log =
        st.log ++ (.eval d :: (L ++ [.done d, .upd d (finishD c d (st.ders d).owner r).2])) := by
      simp [St.emit, e, r5, e1]
    rw [this, List.drop_left]
    refine inertOf_none ?_
    simp [hL]
end derived

end SvelteStatic.Pkg00Front17WarnState
