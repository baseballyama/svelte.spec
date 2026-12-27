/-
  Annex D.1, package 04-state-13: which warnings the evaluation of a program emits.

  * `Emits S m`: every warning that the operation `m` adds has a code of `S`, on every path, also if it throws; no warning is removed.
  * `Allowed C S`: the codes that the checks of the context can emit are in `S`; `Quiet C`: the functions of the program and of the host emit no warning themselves.
  * `emits_eval`, `emits_exec`, `emits_bindAttribute`: every program emits only allowed codes.
  * `production_none`, `production_exec_none`, `production_bind_none`: in production mode or on the server, no program emits a warning (state.dev.production).
  * `ignored_none`: code after a `svelte-ignore ownership_invalid_mutation` comment emits no `ownership_invalid_mutation` (state.dev.ownership-ignore).

  Clause references: sec-state-dev-diagnostics, sec-svelteignorecodes.
-/
import SvelteReactivity.Pkg04State13

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg04State13

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 (Callee MemProp isConsoleCall consoleMethods Search scanned aLen)

variable {P : Type} [DecidableEq P]

/-! ### Operations that emit only some codes -/

/-- Every warning that the operation adds has a code of `S`; the warnings before it stay. -/
def Emits {α : Type} (S : String → Prop) (m : M P α) : Prop := ∀ h, (m h).All (fun r => ∃ l, r.mem.warns = h.warns ++ l ∧ ∀ c ∈ l, S c)

namespace Emits
variable {α β : Type} {S : String → Prop}

theorem of_keepW {m : M P α} (hm : KeepW m) : Emits S m := fun h => Prg.All.imp (fun r hr => ⟨[], by simp [hr], by simp⟩) _ (hm h)

theorem pure (a : α) : Emits S (M.pure a : M P α) := of_keepW (.pure a)

theorem after {m : M P α} {h h0 : H P} (hm : Emits S m) (hh : ∃ l, h.warns = h0.warns ++ l ∧ ∀ c ∈ l, S c) :
    (m h).All (fun r => ∃ l, r.mem.warns = h0.warns ++ l ∧ ∀ c ∈ l, S c) := by
  obtain ⟨l, h1, h2⟩ := hh
  refine Prg.All.imp (fun r hr => ?_) _ (hm h)
  obtain ⟨l', h3, h4⟩ := hr
  refine ⟨l ++ l', by rw [h3, h1, List.append_assoc], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact h2 c hc
  · exact h4 c hc

theorem bind {m : M P α} {f : α → M P β} (hm : Emits S m) (hf : ∀ a, Emits S (f a)) : Emits S (M.bind m f) := by
  intro h
  unfold M.bind
  apply Prg.All.bind _ _ (hm h)
  intro r hr
  cases r with
  | ok a h' => exact (hf a).after hr
  | err e h' => exact hr

theorem of_mem {F : H P → M P α} (hF : ∀ h, Emits S (F h)) : Emits S (fun h => F h h) := fun h => hF h h

theorem attempt {m : M P α} (hm : Emits S m) : Emits S (attempt m) := by
  intro h
  unfold Pkg04State13.attempt
  apply Prg.All.bind _ _ (hm h)
  intro r hr
  cases r <;> exact hr

theorem untrack {m : M P α} (hm : Emits S m) : Emits S (untrack m) := by
  intro h
  unfold StateExt.untrack
  apply Prg.All.bind _ _ (hm { h with untrack := true })
  intro r hr
  cases r <;> exact hr

theorem warnIf {b : Bool} {code : String} (hb : b = true → S code) : Emits S (warnIf b code : M P Unit) := by
  unfold Pkg04State13.warnIf
  split
  · rename_i h; exact fun _ => ⟨[code], rfl, by simpa using hb h⟩
  · exact pure _

theorem run {m : M P α} (hm : Emits S m) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∃ l, ((m h).exec eq σ).1.mem.warns = h.warns ++ l ∧ ∀ c ∈ l, S c := Prg.All.exec eq σ _ (hm h)

end Emits

/-! ### The hypotheses -/

/-- The functions of the program and of the host that the evaluation calls (getters, setters, conversions, operators, the methods of `console` and of arrays, the attributes of the instance) emit no warning themselves. -/
structure Quiet (C : Ctx P) : Prop where
  fns : EnvKeepW C.E
  prims : KeepW.Prims C.E
  bin : ∀ op x y, KeepW (C.J.bin op x y)
  console : ∀ m l, KeepW (C.J.console m l)
  search : ∀ m a x f, KeepW (C.J.search m a x f)
  step : ∀ dec x, KeepW (C.J.step dec x)
  args : ∀ k, KeepW (propGet C.args k)

/-- The codes that the checks of the context can emit are in `S`. -/
structure Allowed (C : Ctx P) (S : String → Prop) : Prop where
  eq : C.checks = true → S "state_proxy_equality_mismatch"
  search : (C.E.dev && C.client && C.mounted) = true → S "state_proxy_equality_mismatch"
  console : C.checks = true → S "console_log_state"
  stale : C.checks = true → S "assignment_value_stale"
  own : C.checks = true → C.ignores.contains "ownership_invalid_mutation" = false → S "ownership_invalid_mutation"

theorem Quiet.scope {C : Ctx P} (hq : Quiet C) (s : List (String × Loc P)) (i : List String) : Quiet { C with scope := s, ignores := i } :=
  ⟨hq.fns, hq.prims, hq.bin, hq.console, hq.search, hq.step, hq.args⟩

variable {C : Ctx P} {S : String → Prop}

/-! ### The operations -/

theorem keepW_readIdent (hq : Quiet C) (x : String) : KeepW (readIdent C x) := by
  unfold readIdent
  split
  · exact .pure _
  · exact .bind (.getS _) (fun _ => .pure _)
  · exact keepW_readLocal hq.args _
  · exact .pure _
  · exact .pure _

theorem keepW_applyEq (hq : Quiet C) (op : EqOp) (x y : XJ P) : KeepW (applyEq C op x y) := by
  unfold applyEq
  refine .bind ?_ (fun _ => .pure _)
  split
  · have hp := hq.prims
    unfold looselyEqual
    split
    all_goals first
      | exact .pure _
      | (split
         · exact .pure _
         · exact .bind (hp _) (fun _ => .pure _))
  · exact .pure _

theorem keepW_aLen (hq : Quiet C) (a : XJ P) : KeepW (aLen C.E a) := .bind (KeepW.vGet hq.fns _ _) (fun _ => .pure _)

theorem keepW_readRange (hq : Quiet C) (a : XJ P) : ∀ l, KeepW (readRange C a l)
  | [] => .pure _
  | _ :: l => .bind (KeepW.vGet hq.fns _ _) (fun _ => .bind (keepW_readRange hq a l) (fun _ => .pure _))

theorem keepW_attempt {α : Type} {m : M P α} (hm : KeepW m) : KeepW (attempt m) := by
  intro h
  unfold attempt
  apply Prg.All.bind _ _ (hm h)
  intro r hr
  cases r <;> exact hr

theorem keepW_untrack {α : Type} {m : M P α} (hm : KeepW m) : KeepW (untrack m) := by
  intro h
  unfold untrack
  apply Prg.All.bind _ _ (hm { h with untrack := true })
  intro r hr
  cases r <;> exact hr

theorem keepW_scan (hq : Quiet C) (a item : XJ P) : ∀ l, KeepW (scan C a item l)
  | [] => .pure _
  | i :: l => by
    unfold scan
    refine .bind (keepW_attempt (KeepW.vGet hq.fns _ _)) (fun r h => ?_)
    split
    · exact KeepW.pure _ h
    · exact keepW_scan hq a item l h

theorem keepW_assignTo (hq : Quiet C) (op : AsgOp) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs) : KeepW (assignTo C op o k rhs) := by
  have hg := KeepW.getMember hq.fns o k
  have hp := fun v => KeepW.putMember hq.fns hq.prims o k v
  unfold assignTo
  split
  · exact .bind hr (fun v => .bind (hp v) (fun _ => .pure _))
  · exact .bind hg (fun _ => .bind hr (fun v => .bind (hq.bin _ _ _) (fun w => .bind (hp w) (fun _ => .pure _))))
  · refine .bind hg (fun old => ?_)
    split
    · exact .pure _
    · exact .bind hr (fun v => .bind (hp v) (fun _ => .pure _))

theorem keepW_updateTo (hq : Quiet C) (dec pre : Bool) (o : XJ P) (k : PKey) : KeepW (updateTo C dec pre o k) :=
  .bind (KeepW.getMember hq.fns o k) (fun _ => .bind (hq.step _ _) (fun _ => .bind (KeepW.putMember hq.fns hq.prims o k _) (fun _ => .pure _)))

theorem emits_assignTo (hq : Quiet C) (op : AsgOp) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : Emits S rhs) : Emits S (assignTo C op o k rhs) := by
  have hg : Emits S (getMember C.E o k) := .of_keepW (KeepW.getMember hq.fns o k)
  have hp : ∀ v, Emits S (putMember C.E o k v) := fun v => .of_keepW (KeepW.putMember hq.fns hq.prims o k v)
  unfold assignTo
  split
  · exact .bind hr (fun v => .bind (hp v) (fun _ => .pure _))
  · exact .bind hg (fun _ => .bind hr (fun v => .bind (.of_keepW (hq.bin _ _ _)) (fun w => .bind (hp w) (fun _ => .pure _))))
  · refine .bind hg (fun old => ?_)
    split
    · exact .pure _
    · exact .bind hr (fun v => .bind (hp v) (fun _ => .pure _))

theorem keepW_staticKeys (hq : Quiet C) : ∀ (l : List (Key P)) m, staticKeys C l = some m → KeepW m
  | [], m, h => by cases h; exact .pure _
  | k :: l, m, h => by
    unfold staticKeys at h
    split at h
    · rename_i a b ha hb
      cases h
      refine .bind ?_ (fun _ => .bind (keepW_staticKeys hq l _ hb) (fun _ => .pure _))
      cases k <;> simp only [staticKey, Option.some.injEq, reduceCtorEq] at ha
      · subst ha; exact .pure _
      · subst ha; exact .pure _
      · subst ha; exact .bind (keepW_readIdent hq _) (fun _ => .pure _)
    · cases h

theorem emits_eqCheck (hq : Quiet C) (ha : Allowed C S) (op : EqOp) (x y : XJ P) (b : Bool) : Emits S (eqCheck C op x y b) := by
  unfold eqCheck
  split
  · rename_i hc
    exact .bind (.of_keepW (keepW_attempt (KeepW.of_mem (F := fun h => applyEq C op (unwrap C.E h x) (unwrap C.E h y)) (fun _ => keepW_applyEq hq _ _ _))))
      (fun _ => .warnIf (fun _ => ha.eq hc))
  · exact .pure _

theorem emits_searchCheck (hq : Quiet C) (ha : Allowed C S) (m : Search) (a item : XJ P) (fi : Option (XJ P)) (r : Option Nat) : Emits S (searchCheck C m a item fi r) := by
  unfold searchCheck
  split
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    exact .bind (.of_keepW (keepW_attempt (keepW_aLen hq a))) (fun _ => .bind (.of_keepW (keepW_scan hq _ _ _)) (fun _ => .warnIf (fun _ => ha.search hc.1)))
  · exact .pure _

theorem emits_callValue (hq : Quiet C) (ha : Allowed C S) (f this : XJ P) (l : List (XJ P)) : Emits S (callValue C f this l) := by
  unfold callValue
  split
  · exact .bind (.of_keepW (hq.console _ _)) (fun _ => .pure _)
  · exact .bind (.of_keepW (hq.search _ _ _ _)) (fun _ => .bind (emits_searchCheck hq ha _ _ _ _ _) (fun _ => .pure _))
  · exact .of_keepW (hq.fns _ _ _)
  · exact .of_keepW (.throw _)

theorem emits_consoleWarn (ha : Allowed C S) (c : Callee) (l : List (XJ P)) : Emits S (consoleWarn C c l) :=
  .warnIf (fun h => ha.console (by rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.1))

theorem emits_staleCheck (hq : Quiet C) (ha : Allowed C S) (used : Bool) (op : AsgOp) (o : XJ P) (k : PKey) (v : XJ P) : Emits S (staleCheck C used op o k v) := by
  unfold staleCheck
  split
  · rename_i h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact .bind (.of_keepW (keepW_attempt (keepW_untrack (KeepW.getMember hq.fns _ _)))) (fun _ => .warnIf (fun _ => ha.stale h.1.1))
  · exact .pure _

theorem emits_ownCheck (hq : Quiet C) (ha : Allowed C S) (o : Ex P) (k : Key P) : Emits S (ownCheck C o k) := by
  unfold ownCheck
  split
  · exact .pure _
  · split
    · rename_i keys _ _ hk _
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact .bind (.of_keepW (keepW_attempt (.bind (keepW_staticKeys hq _ _ hk) (fun _ => .bind (hq.args _) (fun _ => KeepW.follow hq.fns _ _)))))
          (fun _ => .warnIf (fun _ => ha.own h.1.1.1 h.1.1.2))
      · exact .pure _
    · exact .pure _

/-! ### Programs -/

theorem Allowed.under (ha : Allowed C S) (s : List (String × Loc P)) (cs : List String) : Allowed (({ C with scope := s } : Ctx P).under cs) S := by
  refine ⟨ha.eq, ha.search, ha.console, ha.stale, fun h1 h2 => ha.own h1 ?_⟩
  simp only [Ctx.under, List.contains_eq_mem, List.mem_append, decide_eq_false_iff_not, not_or] at h2 ⊢
  exact h2.1

mutual
/-- **Every expression emits only the codes that the checks of its context can emit.** -/
theorem emits_eval {C : Ctx P} (hq : Quiet C) (ha : Allowed C S) : ∀ (e : Ex P) (used : Bool), Emits S (eval C used e)
  | .undef, _ => by rw [eval]; exact .pure _
  | .prim _, _ => by rw [eval]; exact .pure _
  | .ident _, _ => by rw [eval]; exact .of_keepW (keepW_readIdent hq _)
  | .member o k, _ => by
    rw [eval]
    split
    · refine .bind (emits_evalKey hq ha k) (fun _ => ?_)
      split
      · exact .pure _
      · exact .of_keepW (hq.args _)
    · exact .bind (emits_eval hq ha o true) (fun _ => .bind (emits_evalKey hq ha k) (fun _ => .of_keepW (KeepW.getMember hq.fns _ _)))
  | .lit _ _ vs, _ => by rw [eval]; exact .bind (emits_evalArgs hq ha vs) (fun _ => .of_keepW (fun _ => rfl))
  | .eq op a b, _ => by
    rw [eval]
    exact .bind (emits_eval hq ha a true) (fun _ => .bind (emits_eval hq ha b true) (fun _ => .bind (.of_keepW (keepW_applyEq hq _ _ _)) (fun _ =>
      .bind (emits_eqCheck hq ha _ _ _ _) (fun _ => .pure _))))
  | .call f args, _ => by
    rw [eval]
    exact .bind (emits_eval hq ha f true) (fun _ => .bind (emits_evalArgs hq ha args) (fun _ => .bind (emits_consoleWarn ha _ _) (fun _ => emits_callValue hq ha _ _ _)))
  | .callMember o k args, _ => by
    rw [eval]
    exact .bind (emits_eval hq ha o true) (fun _ => .bind (emits_evalKey hq ha k) (fun _ => .bind (.of_keepW (KeepW.getMember hq.fns _ _)) (fun _ =>
      .bind (emits_evalArgs hq ha args) (fun _ => .bind (emits_consoleWarn ha _ _) (fun _ => emits_callValue hq ha _ _ _)))))
  | .assign op o k v, used => by
    rw [eval]
    exact .bind (emits_eval hq ha o true) (fun _ => .bind (emits_evalKey hq ha k) (fun _ => .bind (emits_assignTo hq _ _ _ (emits_eval hq ha v true)) (fun _ =>
      .bind (emits_staleCheck hq ha _ _ _ _ _) (fun _ => .bind (emits_ownCheck hq ha _ _) (fun _ => .pure _)))))
  | .update dec pre o k, _ => by
    rw [eval]
    exact .bind (emits_eval hq ha o true) (fun _ => .bind (emits_evalKey hq ha k) (fun _ => .bind (.of_keepW (keepW_updateTo hq _ _ _ _)) (fun _ =>
      .bind (emits_ownCheck hq ha _ _) (fun _ => .pure _))))
  | .comment cs e, used => by
    rw [eval]
    exact emits_eval (hq.scope C.scope _) (ha.under C.scope cs) e used
theorem emits_evalKey {C : Ctx P} (hq : Quiet C) (ha : Allowed C S) : ∀ k : Key P, Emits S (evalKey C k)
  | .name _ => by rw [evalKey]; exact .pure _
  | .literal _ => by rw [evalKey]; exact .pure _
  | .identifier _ => by rw [evalKey]; exact .bind (.of_keepW (keepW_readIdent hq _)) (fun _ => .pure _)
  | .other e => by rw [evalKey]; exact .bind (emits_eval hq ha e true) (fun _ => .pure _)
theorem emits_evalArgs {C : Ctx P} (hq : Quiet C) (ha : Allowed C S) : ∀ l : Args P, Emits S (evalArgs C l)
  | .nil => by rw [evalArgs]; exact .pure _
  | .cons spread e rest => by
    rw [evalArgs]
    refine .bind (emits_eval hq ha e true) (fun _ => .bind ?_ (fun _ => .bind (emits_evalArgs hq ha rest) (fun _ => .pure _)))
    split
    · exact .bind (.of_keepW (keepW_aLen hq _)) (fun _ => .of_keepW (keepW_readRange hq _ _))
    · exact .pure _
end

/-- **Every list of statements emits only the codes that the checks of its context can emit.** -/
theorem emits_exec (hq : Quiet C) (ha : Allowed C S) : ∀ (l : List (Stmt P)) (s : List (String × Loc P)), Emits S (exec { C with scope := s } l)
  | [], s => by rw [exec]; exact .pure _
  | .expr cs e :: l, s => by
    rw [exec]
    exact .bind (emits_eval (hq.scope _ _) (ha.under s cs) e false) (fun _ => emits_exec hq ha l s)
  | .const cs x e :: l, s => by
    rw [exec]
    exact .bind (emits_eval (hq.scope _ _) (ha.under s cs) e true) (fun v => emits_exec hq ha l ((x, .const v) :: s))

/-- The creation of a child component emits, besides those codes, only `ownership_invalid_binding`. -/
theorem emits_bindAttribute (hq : Quiet C) (ha : Allowed C S) (cs : List String) (b : BindVal P)
    (hb : C.checks = true → (C.under cs).ignores.contains "ownership_invalid_binding" = false → S "ownership_invalid_binding") : Emits S (bindAttribute C cs b) := by
  unfold bindAttribute
  refine .bind ?_ (fun _ => .pure _)
  unfold bindCheck
  split
  · exact .pure _
  · split
    · exact .pure _
    · split
      · split
        · rename_i h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact .bind (.attempt (emits_eval (hq.scope _ _) (ha.under C.scope cs) _ true)) (fun _ => .warnIf (fun _ => hb h.1.1.1.1 h.1.1.1.2))
        · exact .pure _
      · exact .pure _

/-! ### Production mode -/

/-- In production mode, or on the server, no code is allowed. -/
theorem allowed_production (h : C.E.dev = false ∨ C.client = false) : Allowed C (fun _ => False) := by
  have h1 : (C.E.dev && C.client) = false := by rcases h with h | h <;> simp [h]
  have h2 : C.checks = false := by unfold Ctx.checks; rw [h1]; rfl
  exact ⟨by simp [h2], by simp [h1], by simp [h2], by simp [h2], by simp [h2]⟩

theorem Emits.none {α : Type} {m : M P α} (hm : Emits (fun _ => False) m) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((m h).exec eq σ).1.mem.warns = h.warns := by
  obtain ⟨l, h1, h2⟩ := hm.run eq σ h
  cases l with
  | nil => simpa using h1
  | cons c l => exact absurd (h2 c List.mem_cons_self) id

/-- **In production mode no warning is emitted** (state.dev.production): every expression, with whatever equality operators, calls of `console` and of the searching methods, assignments and member chains it contains, in every
  context and from every state, leaves the list of warnings as it was, also if it throws. The same on the server. `Quiet` says that the functions that the program calls emit no warning themselves. -/
theorem production_none (hq : Quiet C) (hp : C.E.dev = false ∨ C.client = false) (e : Ex P) (used : Bool) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((eval C used e h).exec eq σ).1.mem.warns = h.warns := (emits_eval hq (allowed_production hp) e used).none eq σ h

/-- The same for every list of statements (state.dev.production). -/
theorem production_exec_none (hq : Quiet C) (hp : C.E.dev = false ∨ C.client = false) (l : List (Stmt P)) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((exec C l h).exec eq σ).1.mem.warns = h.warns := (emits_exec hq (allowed_production hp) l C.scope).none eq σ h

/-- The same for the creation of a child component with a `bind:` directive (state.dev.production). -/
theorem production_bind_none (hq : Quiet C) (hp : C.E.dev = false ∨ C.client = false) (cs : List String) (b : BindVal P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ((bindAttribute C cs b h).exec eq σ).1.mem.warns = h.warns := by
  refine (emits_bindAttribute hq (allowed_production hp) cs b (fun hc => ?_)).none eq σ h
  unfold Ctx.checks at hc
  rcases hp with hp | hp <;> simp [hp] at hc

/-! ### `svelte-ignore` comments -/

/-- **The codes that comments ignore** (state.dev.ownership-ignore, sec-svelteignorecodes): the comments whose text starts with `svelte-ignore` and white space, and in them the words of the list. -/
theorem mem_ignoredBy (cs : List String) (code : String) :
    code ∈ ignoredBy cs ↔ ∃ c ∈ cs, ∃ text, SvelteStatic.Pkg02Markup05.IgnoreText c text ∧ SvelteStatic.Pkg02Markup05.Listed true text code := by
  unfold ignoredBy
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩
    obtain ⟨text, ht⟩ := (SvelteStatic.Pkg02Markup05.isIgnoreComment_iff c).mp h2
    exact ⟨c, h1, text, ht, (SvelteStatic.Pkg02Markup05.mem_ignoreCodes_runes ht code).mp h3⟩
  · rintro ⟨c, h1, text, ht, h3⟩
    exact ⟨c, ⟨h1, (SvelteStatic.Pkg02Markup05.isIgnoreComment_iff c).mpr ⟨text, ht⟩⟩, (SvelteStatic.Pkg02Markup05.mem_ignoreCodes_runes ht code).mpr h3⟩

theorem ignored_contains {cs : List String} {c code : String} {text : List Char} (hc : c ∈ cs) (ht : SvelteStatic.Pkg02Markup05.IgnoreText c text)
    (hl : SvelteStatic.Pkg02Markup05.Listed true text code) : (C.under cs).ignores.contains code = true := by
  simp only [Ctx.under, List.contains_eq_mem, List.mem_append, decide_eq_true_eq]
  exact .inr ((mem_ignoredBy _ _).mpr ⟨c, hc, text, ht, hl⟩)

/-- **A `svelte-ignore ownership_invalid_mutation` comment suppresses the warning** (state.dev.ownership-ignore): when one of the comments before a statement is a `svelte-ignore` comment that lists the code, the evaluation of the
  expression of the statement, with every mutation that it contains, adds no `ownership_invalid_mutation`, in every context and from every state. -/
theorem ignored_none (hq : Quiet C) {cs : List String} {c : String} {text : List Char} (hc : c ∈ cs) (ht : SvelteStatic.Pkg02Markup05.IgnoreText c text)
    (hl : SvelteStatic.Pkg02Markup05.Listed true text "ownership_invalid_mutation") (e : Ex P) (used : Bool) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∃ l, ((eval (C.under cs) used e h).exec eq σ).1.mem.warns = h.warns ++ l ∧ "ownership_invalid_mutation" ∉ l := by
  have ha : Allowed (C.under cs) (fun x => x ≠ "ownership_invalid_mutation") :=
    ⟨by simp, by simp, by simp, by simp, fun _ h => absurd (ignored_contains hc ht hl) (by rw [h]; simp)⟩
  obtain ⟨l, h1, h2⟩ := (emits_eval (hq.scope C.scope _) ha e used).run eq σ h
  exact ⟨l, h1, fun hm => h2 _ hm rfl⟩

end SvelteReactivity.Pkg04State13
