/-
  Annex D.7 (SvelteSSR), package 08-async-09: awaiting the result of `render()` when something throws or
  rejects (async.ssr.error-failed, async.ssr.error-rejects, async.fork.server).

  The pieces of content of an awaited render settle in any order, and several can fail, so a render can end
  in several ways: `Proc.Ends` is the relation, and `ends_adv` proves that what the machine (`Proc.adv`) does
  in however many steps is one of them. Against it stand three relations on the source:

  * `Stops`: the evaluation of an expression reaches something that throws: an `await` of a promise that
    has rejected, a function of the program that throws, a function that the server does not have;
  * `Escapes`: an exception leaves the template, since no boundary around it can handle it;
  * `May`: the exceptions with which the template can fail, also those of `transformError` and of `failed`
    snippets.
-/
import SvelteSSR.Pkg08Async09Sync

namespace SvelteSSR.Pkg08Async09

open SvelteSSR

set_option linter.unusedSectionVars false

variable {V A B : Type}

/-! ## The outcome of a computation -/

/-- The completion of a computation once the promises for which it waits have settled as in `σ`; `none` if one of them
    has not settled. -/
def Comp.out (H : Host V) (σ : Store V) : Comp V A → Option (Except V A)
  | .ret a => some (.ok a)
  | .throw e => some (.error e)
  | .await p k => match ready H σ p with
    | some r => (k r).out H σ
    | none => none
  | .act _ k => k.out H σ

/-- `σ'` has the outcomes of `σ`: promises settle once. -/
def Store.Le (σ σ' : Store V) : Prop := ∀ p r, σ p = some r → σ' p = some r

theorem Store.Le.refl (σ : Store V) : σ.Le σ := fun _ _ h => h

theorem Store.Le.trans {a b c : Store V} (h : a.Le b) (h' : b.Le c) : a.Le c := fun p r hp => h' p r (h p r hp)

theorem ready_le {H : Host V} {σ σ' : Store V} (h : σ.Le σ') {p : Option Nat} {r : Except V V}
    (hr : ready H σ p = some r) : ready H σ' p = some r := by
  cases p with
  | none => exact hr
  | some p => exact h p r hr

section
variable (H : Host V)

theorem out_bind (σ : Store V) (c : Comp V A) (f : A → Comp V B) :
    (c.bind f).out H σ = match c.out H σ with
      | some (.ok a) => (f a).out H σ
      | some (.error e) => some (.error e)
      | none => none := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih =>
    simp only [Comp.bind, Comp.out]
    cases ready H σ p with
    | none => rfl
    | some r => exact ih r
  | act a k ih => exact ih

theorem out_now {c : Comp V A} {r : Except V A} (σ : Store V) (h : c.now = some r) : c.out H σ = some r := by
  induction c with
  | ret a => exact h
  | throw e => exact h
  | await p k _ => cases h
  | act a c ih => exact ih h

/-- Running a computation in steps gives its outcome. -/
theorem out_adv {σ σ' : Store V} (hle : σ.Le σ') (c : Comp V A) : (c.adv H σ).1.out H σ' = c.out H σ' := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih =>
    unfold Comp.adv
    split
    · rename_i r hr
      rw [ih r]
      simp only [Comp.out, ready_le hle hr]
    · rfl
  | act a c ih => exact ih

/-! ## How an awaited render can end -/

/-- How two concurrent pieces end: with the HTML of both, or with an exception of one of them. -/
def Joins (sh : Shape) : Except V Html → Except V Html → Except V Html → Prop
  | .ok x, .ok y, o => o = .ok (sh.apply x y)
  | .error e, .ok _, o => o = .error e
  | .ok _, .error e, o => o = .error e
  | .error e, .error e', o => o = .error e ∨ o = .error e'

/-- The ways in which content can end once the promises for which it waits have settled as in `σ`
    (sec-async-server-runtime): what the order of the settlements decides is which of several exceptions counts. -/
def Proc.Ends (σ : Store V) : Proc V → Except V Html → Prop
  | .done h, o => o = .ok h
  | .fail e, o => o = .error e
  | .await p k, o => ∃ r, ready H σ p = some r ∧ (k r).Ends σ o
  | .act _ k, o => k.Ends σ o
  | .asyn p, o => p.Ends σ o
  | .join s a b, o => ∃ x y, a.Ends σ x ∧ b.Ends σ y ∧ Joins s x y o
  | .guard a h, o => (∃ y, a.Ends σ (.ok y) ∧ o = .ok y) ∨ ∃ e, a.Ends σ (.error e) ∧ (h e).Ends σ o
  | .bg c, o => match c.out H σ with
    | some (.ok _) => o = .ok []
    | some (.error e) => o = .error e
    | none => False

theorem ends_joined {σ : Store V} {sh : Shape} {a b : Proc V} {o : Except V Html}
    (h : (joined H sh a b).Ends H σ o) : (Proc.join sh a b).Ends H σ o := by
  unfold joined at h
  split at h
  · exact ⟨_, _, rfl, rfl, h⟩
  · refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [Proc.Ends] at h
    split at h
    · exact .inl h
    · exact .inr h
  · exact ⟨_, _, rfl, rfl, h⟩
  · exact ⟨_, _, rfl, rfl, h⟩
  · exact h

/-- **The machine is sound**: however the content has gone on, it ends in one of the ways of the content from which it
    started. -/
theorem ends_adv {σ σ' : Store V} (hle : σ.Le σ') : ∀ (p : Proc V) (o : Except V Html),
    (p.adv H σ).1.Ends H σ' o → p.Ends H σ' o := by
  intro p
  induction p with
  | done x => intro o h; exact h
  | fail e => intro o h; exact h
  | await p k ih =>
    intro o h
    unfold Proc.adv at h
    split at h
    · rename_i r hr
      exact ⟨r, ready_le hle hr, ih r o h⟩
    · exact h
  | act a k ih => intro o h; exact ih o h
  | asyn p ih => intro o h; exact ih o h
  | join s a b iha ihb =>
    intro o h
    obtain ⟨x, y, hx, hy, hj⟩ := ends_joined H h
    exact ⟨x, y, iha x hx, ihb y hy, hj⟩
  | guard a k iha ihk =>
    intro o h
    unfold Proc.adv at h
    split at h
    · rename_i x l ha
      exact .inl ⟨x, iha _ (by rw [ha]; rfl), h⟩
    · rename_i e l ha
      exact .inr ⟨e, iha _ (by rw [ha]; rfl), ihk e o h⟩
    · rename_i a' l h1 h2 ha
      rcases h with ⟨x, hx, hr⟩ | ⟨e, hx, hr⟩
      · exact .inl ⟨x, iha _ (by rw [ha]; exact hx), hr⟩
      · exact .inr ⟨e, iha _ (by rw [ha]; exact hx), hr⟩
  | bg c =>
    intro o h
    have hc := out_adv H hle c
    simp only [Proc.adv] at h
    simp only [Proc.Ends]
    rw [← hc]
    split at h
    · rename_i ρ hρ; rw [hρ]; exact h
    · rename_i e he; rw [he]; exact h
    · exact h

/-- The content waits for the promise `q`. -/
def Comp.Awaits (q : Nat) : Comp V A → Prop
  | .await p _ => p = some q
  | _ => False

/-- The content waits for the promise `q`. -/
def Proc.Awaits (q : Nat) : Proc V → Prop
  | .await p _ => p = some q
  | .join _ a b => a.Awaits q ∨ b.Awaits q
  | .guard a _ => a.Awaits q
  | .bg c => c.Awaits q
  | _ => False

theorem adv_awaits_comp (σ : Store V) (c : Comp V A) :
    (∃ a, (c.adv H σ).1 = .ret a) ∨ (∃ e, (c.adv H σ).1 = .throw e) ∨ ∃ q, σ q = none ∧ (c.adv H σ).1.Awaits q := by
  induction c with
  | ret a => exact .inl ⟨a, rfl⟩
  | throw e => exact .inr (.inl ⟨e, rfl⟩)
  | await p k ih =>
    unfold Comp.adv
    split
    · rename_i r _; exact ih r
    · rename_i hp
      cases p with
      | none => cases hp
      | some q => exact .inr (.inr ⟨q, hp, rfl⟩)
  | act a c ih => exact ih

/-- **A render that has not ended waits for a promise that has not settled**: nothing else holds it up. -/
theorem adv_awaits (σ : Store V) : ∀ p : Proc V,
    ((p.adv H σ).1.result).isSome = true ∨ ∃ q, σ q = none ∧ (p.adv H σ).1.Awaits q := by
  intro p
  induction p with
  | done x => exact .inl rfl
  | fail e => exact .inl rfl
  | await p k ih =>
    unfold Proc.adv
    split
    · rename_i r _; exact ih r
    · rename_i hp
      cases p with
      | none => cases hp
      | some q => exact .inr ⟨q, hp, rfl⟩
  | act a k ih => exact ih
  | asyn p ih => exact ih
  | join s a b iha ihb =>
    simp only [Proc.adv]
    unfold joined
    split
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · rename_i h1 h2 h3 h4
      rcases iha with ha | ⟨q, hq, ha⟩
      · rcases ihb with hb | ⟨q, hq, hb⟩
        · exfalso
          revert ha hb h1 h2 h3 h4
          cases (a.adv H σ).1 <;> cases (b.adv H σ).1 <;> simp [Proc.result]
        · exact .inr ⟨q, hq, .inr hb⟩
      · exact .inr ⟨q, hq, .inl ha⟩
  | guard a k iha ihk =>
    unfold Proc.adv
    split
    · exact .inl rfl
    · exact ihk _
    · rename_i a' l h1 h2 ha
      rw [ha] at iha
      rcases iha with h | ⟨q, hq, h⟩
      · exfalso
        revert h
        cases a' with
        | done x => exact (h1 _ rfl).elim
        | fail e => exact (h2 _ rfl).elim
        | _ => simp [Proc.result]
      · exact .inr ⟨q, hq, h⟩
  | bg c =>
    simp only [Proc.adv]
    rcases adv_awaits_comp H σ c with ⟨a, h⟩ | ⟨e, h⟩ | ⟨q, hq, h⟩
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inl rfl
    · revert h
      cases (c.adv H σ).1 with
      | await p k => exact fun h => .inr ⟨q, hq, h⟩
      | ret _ => exact fun h => h.elim
      | throw _ => exact fun h => h.elim
      | act _ _ => exact fun h => h.elim

/-! ## Expressions that throw -/

theorem out_detach (σ : Store V) (v : B) (c : Comp V A) : (c.detach v).out H σ = some (.ok v) := by
  induction c with
  | act a k ih => exact ih
  | _ => rfl

/-- The evaluation of an expression in the environment `ρ` reaches something that throws `r`, when the promises have
    settled as in `σ`: an `await` of a promise that has rejected with `r`; a call of `fork` or of another function that
    the server does not have; or a function of the program that throws `r`. What comes before it has a value. An
    exception in the run of an async function (`run`) only rejects its promise. -/
inductive Stops (σ : Store V) (s : Nat) (ρ : Nat → V) : Expr V → V → Prop where
  | reject {a v p r} (ha : (evalE H s ρ a).out H σ = some (.ok v)) (hp : H.promise? v = some p)
      (hr : σ p = some (.error r)) : Stops σ s ρ (.await a) r
  | unavailable {f} (hf : f.unavailable = true) : Stops σ s ρ (.call f) (H.err "lifecycle_function_unavailable")
  | throws {f a b u v r} (ha : (evalE H s ρ a).out H σ = some (.ok u)) (hb : (evalE H s ρ b).out H σ = some (.ok v))
      (hr : H.op f u v = .error r) : Stops σ s ρ (.op f a b) r
  | opL {f a b r} (h : Stops σ s ρ a r) : Stops σ s ρ (.op f a b) r
  | opR {f a b u r} (ha : (evalE H s ρ a).out H σ = some (.ok u)) (h : Stops σ s ρ b r) : Stops σ s ρ (.op f a b) r
  | cond {c a b r} (h : Stops σ s ρ c r) : Stops σ s ρ (.cond c a b) r
  | condT {c a b u r} (hc : (evalE H s ρ c).out H σ = some (.ok u)) (hu : H.truthy u = true) (h : Stops σ s ρ a r) :
      Stops σ s ρ (.cond c a b) r
  | condF {c a b u r} (hc : (evalE H s ρ c).out H σ = some (.ok u)) (hu : H.truthy u = false) (h : Stops σ s ρ b r) :
      Stops σ s ρ (.cond c a b) r
  | say {a r} (h : Stops σ s ρ a r) : Stops σ s ρ (.say a) r
  | arg {a r} (h : Stops σ s ρ a r) : Stops σ s ρ (.await a) r

theorem out_call_unavailable (σ : Store V) (s : Nat) (ρ : Nat → V) {f : Fn} (hf : f.unavailable = true) :
    (evalE H s ρ (.call f)).out H σ = some (.error (H.err "lifecycle_function_unavailable")) := by
  cases f <;> first | rfl | cases hf

/-- **Exactly these expressions throw** (async.ssr.error-rejects, async.fork.server): the evaluation of an expression ends
    with the exception `r` if and only if it reaches something that throws `r`. -/
theorem stops_iff (σ : Store V) (s : Nat) (ρ : Nat → V) : ∀ (e : Expr V) (r : V),
    (evalE H s ρ e).out H σ = some (.error r) ↔ Stops H σ s ρ e r := by
  intro e
  induction e with
  | lit v => intro r; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | var x => intro r; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | load p => intro r; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | pending => intro r; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | run a _ => intro r; rw [evalE, out_detach]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | op f a b iha ihb =>
    intro r
    simp only [evalE, out_bind]
    constructor
    · intro h
      split at h
      · rename_i u hu
        split at h
        · rename_i v hv
          split at h
          · cases h
          · rename_i e he; cases h; exact .throws hu hv he
        · rename_i e he; cases h; exact .opR hu ((ihb r).1 he)
        · cases h
      · rename_i e he; cases h; exact .opL ((iha r).1 he)
      · cases h
    · intro h
      cases h with
      | throws ha hb hr => simp only [ha, hb, hr]; rfl
      | opL h => rw [(iha r).2 h]
      | opR ha h => simp only [ha, (ihb r).2 h]
  | cond c a b ihc iha ihb =>
    intro r
    simp only [evalE, out_bind]
    constructor
    · intro h
      split at h
      · rename_i u hu
        split at h
        · rename_i ht; exact .condT hu ht ((iha r).1 h)
        · rename_i ht; exact .condF hu (by simpa using ht) ((ihb r).1 h)
      · rename_i e he; cases h; exact .cond ((ihc r).1 he)
      · cases h
    · intro h
      cases h with
      | cond h => rw [(ihc r).2 h]
      | condT hc hu h => simp only [hc, hu, ite_true]; exact (iha r).2 h
      | condF hc hu h => simp only [hc, hu, Bool.false_eq_true, ite_false]; exact (ihb r).2 h
  | say a ih =>
    intro r
    simp only [evalE, out_bind]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i e he; cases h; exact .say ((ih r).1 he)
      · cases h
    · intro h; cases h with | say h => rw [(ih r).2 h]
  | await a ih =>
    intro r
    simp only [evalE, out_bind]
    constructor
    · intro h
      split at h
      · rename_i v hv
        simp only [Comp.out] at h
        cases hp : H.promise? v with
        | none => simp [hp, ready, Comp.out] at h
        | some p =>
          rw [hp] at h
          simp only [ready] at h
          cases hσ : σ p with
          | none => simp [hσ] at h
          | some o =>
            cases o with
            | ok u => simp [hσ, Comp.out] at h
            | error e => simp [hσ, Comp.out] at h; subst h; exact .reject hv hp hσ
      · rename_i e he; cases h; exact .arg ((ih r).1 he)
      · cases h
    · intro h
      cases h with
      | reject ha hp hr => simp [ha, Comp.out, hp, ready, hr]
      | arg h => rw [(ih r).2 h]
  | call f =>
    intro r
    constructor
    · intro h
      cases hf : f.unavailable with
      | true =>
        rw [out_call_unavailable H σ s ρ hf] at h
        cases h
        exact .unavailable hf
      | false =>
        cases f with
        | getAbortSignal => cases h
        | flushSync => cases h
        | fork => cases hf
        | mount => cases hf
        | hydrate => cases hf
        | unmount => cases hf
    · intro h; cases h with | unavailable hf => exact out_call_unavailable H σ s ρ hf

/-- `ρ` has the values of the names `xs`: those of the script steps once these have ended. -/
def Gives (σ : Store V) (env : Env V) (xs : List Nat) (ρ : Nat → V) : Prop :=
  ∀ x ∈ xs, match env x with
    | .val v => ρ x = v
    | .step c => c.out H σ = some (.ok (ρ x))

theorem evalE_congr (s : Nat) {ρ ρ' : Nat → V} : ∀ e : Expr V, (∀ x ∈ e.reads, ρ x = ρ' x) →
    evalE H s ρ e = evalE H s ρ' e
  | .lit _, _ => rfl
  | .var x, h => by simp only [evalE]; rw [h x (by simp [Expr.reads])]
  | .op f a b, h => by
    simp only [Expr.reads, List.mem_append] at h
    simp only [evalE]
    rw [evalE_congr s a fun x hx => h x (.inl hx), evalE_congr s b fun x hx => h x (.inr hx)]
  | .cond c a b, h => by
    simp only [Expr.reads, List.mem_append] at h
    simp only [evalE]
    rw [evalE_congr s c fun x hx => h x (.inl (.inl hx)), evalE_congr s a fun x hx => h x (.inl (.inr hx)),
      evalE_congr s b fun x hx => h x (.inr hx)]
  | .say a, h => by simp only [evalE]; rw [evalE_congr s a h]
  | .load _, _ => rfl
  | .await a, h => by simp only [evalE]; rw [evalE_congr s a h]
  | .call f, _ => by cases f <;> rfl
  | .pending, _ => rfl
  | .run a, h => by simp only [evalE]; rw [evalE_congr s a h]

theorem deps_gives (σ : Store V) (env : Env V) (ρ : Nat → V) : ∀ (xs : List Nat) (ρ0 : Nat → V),
    Gives H σ env xs ρ → ∃ ρ', (deps env xs ρ0).out H σ = some (.ok ρ') ∧
      ∀ x, ρ' x = ρ x ∨ (x ∉ xs ∧ ρ' x = ρ0 x)
  | [], ρ0, _ => ⟨ρ0, rfl, fun x => .inr ⟨by simp, rfl⟩⟩
  | y :: xs, ρ0, h => by
    have hy := h y (by simp)
    have hr := fun ρ1 => deps_gives σ env ρ xs ρ1 fun x hx => h x (by simp [hx])
    have key : ∃ ρ', (deps env (y :: xs) ρ0).out H σ = some (.ok ρ') ∧
        (∀ x, ρ' x = ρ x ∨ (x ∉ xs ∧ ρ' x = upd ρ0 y (ρ y) x)) := by
      unfold deps
      cases he : env y with
      | val v =>
        rw [he] at hy
        simp only at hy ⊢
        rw [← hy]
        exact hr _
      | step c =>
        rw [he] at hy
        simp only at hy ⊢
        rw [out_bind, hy]
        exact hr _
    obtain ⟨ρ', h1, h2⟩ := key
    refine ⟨ρ', h1, fun x => ?_⟩
    rcases h2 x with h | ⟨hn, h⟩
    · exact .inl h
    · by_cases hx : x = y
      · subst hx; exact .inl (by rw [h]; simp [upd])
      · exact .inr ⟨by simp [hx, hn], by rw [h]; simp [upd, hx]⟩

/-- An expression of the template is evaluated with the values of the names that it reads. -/
theorem exprC_out (σ : Store V) (s : Nat) (env : Env V) (e : Expr V) (ρ : Nat → V) (h : Gives H σ env e.reads ρ) :
    (exprC H s env e).out H σ = (evalE H s ρ e).out H σ := by
  obtain ⟨ρ', h1, h2⟩ := deps_gives H σ env ρ e.reads (fun _ => H.undef) h
  rw [exprC, out_bind, h1]
  simp only
  rw [evalE_congr H s e fun x hx => (h2 x).resolve_right fun h => h.1 hx]

/-! ## Exceptions of a template -/

variable (σ : Store V) (s : Nat) (tf : Option (V → Except V V))

/-- An exception `r` leaves the template: an expression, a script, or the conversion of a value throws `r` or waits for a
    promise that has rejected with `r`, and no boundary around it in the template can handle it (async.ssr.error-rejects): each
    has no `failed` snippet, or `transformError` is not given. It does not matter what the other content does: it is
    rendered concurrently. The content of a boundary with a `pending` snippet is not rendered. -/
inductive Escapes : T V → Env V → V → Prop where
  | expr {e env r} (h : (exprC H s env e).out H σ = some (.error r)) : Escapes (.expr e) env r
  | text {e env v r} (h : (exprC H s env e).out H σ = some (.ok v)) (ht : H.text v = .error r) : Escapes (.expr e) env r
  | seqL {a b env r} (h : Escapes a env r) : Escapes (.seq a b) env r
  | seqR {a b env r} (h : Escapes b env r) : Escapes (.seq a b) env r
  | attr {tag n e cs env r} (h : (exprC H s env e).out H σ = some (.error r)) : Escapes (.el tag (some (n, e)) cs) env r
  | attrText {tag n e cs env v r} (h : (exprC H s env e).out H σ = some (.ok v)) (ht : H.text v = .error r) :
      Escapes (.el tag (some (n, e)) cs) env r
  | el {tag a cs env r} (h : Escapes cs env r) : Escapes (.el tag a cs) env r
  | ifE {e t f env r} (h : (exprC H s env e).out H σ = some (.error r)) : Escapes (.ifb e t f) env r
  | ifT {e t f env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = true) (h : Escapes t env r) :
      Escapes (.ifb e t f) env r
  | ifF {e t f env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = false) (h : Escapes f env r) :
      Escapes (.ifb e t f) env r
  | eachE {e x t env r} (h : (exprC H s env e).out H σ = some (.error r)) : Escapes (.each e x t) env r
  | items {e x t env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (hi : H.items v = .error r) :
      Escapes (.each e x t) env r
  | item {e x t env v vs u r} (hv : (exprC H s env e).out H σ = some (.ok v)) (hi : H.items v = .ok vs) (hu : u ∈ vs)
      (h : Escapes t (upd env x (.val u)) r) : Escapes (.each e x t) env r
  | awaitE {e p x t env r} (h : (exprC H s env e.operand).out H σ = some (.error r)) : Escapes (.await e p x t) env r
  | awaitP {e p x t env v r} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = true)
      (h : Escapes p env r) : Escapes (.await e p x t) env r
  | awaitT {e p x t env v r} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = false)
      (h : Escapes t (upd env x (.val v)) r) : Escapes (.await e p x t) env r
  | prop {x e ss t env r} (h : (exprC H s env e).out H σ = some (.error r)) : Escapes (.comp x e ss t) env r
  | before {x e ss t env v r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (h : (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.error r)) :
      Escapes (.comp x e ss t) env r
  | step {x e ss t env v ρ r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (hb : (runStmts H s (Pkg08Async09.before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ))
      (h : (runStmts H s (steps ss) ρ).out H σ = some (.error r)) : Escapes (.comp x e ss t) env r
  | comp {x e ss t env v ρ r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (hb : (runStmts H s (Pkg08Async09.before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ))
      (h : Escapes t (scope H s ss ρ) r) : Escapes (.comp x e ss t) env r
  | pending {hasF x f p cs env r} (h : Escapes p env r) : Escapes (.boundary hasF x f true p cs) env r
  | content {hasF x f p cs env r} (hn : hasF = false ∨ tf = none) (h : Escapes cs env r) :
      Escapes (.boundary hasF x f false p cs) env r

/-- The exceptions with which a template can fail: those of `Escapes`, and, for a boundary that handles an exception of its
    content, what `transformError` throws for it and the exceptions of the `failed` snippet (svelte-boundary.server.transform-throws,
    svelte-boundary.server.failed-throws). -/
inductive May : T V → Env V → V → Prop where
  | expr {e env r} (h : (exprC H s env e).out H σ = some (.error r)) : May (.expr e) env r
  | text {e env v r} (h : (exprC H s env e).out H σ = some (.ok v)) (ht : H.text v = .error r) : May (.expr e) env r
  | seqL {a b env r} (h : May a env r) : May (.seq a b) env r
  | seqR {a b env r} (h : May b env r) : May (.seq a b) env r
  | attr {tag n e cs env r} (h : (exprC H s env e).out H σ = some (.error r)) : May (.el tag (some (n, e)) cs) env r
  | attrText {tag n e cs env v r} (h : (exprC H s env e).out H σ = some (.ok v)) (ht : H.text v = .error r) :
      May (.el tag (some (n, e)) cs) env r
  | el {tag a cs env r} (h : May cs env r) : May (.el tag a cs) env r
  | ifE {e t f env r} (h : (exprC H s env e).out H σ = some (.error r)) : May (.ifb e t f) env r
  | ifT {e t f env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = true) (h : May t env r) :
      May (.ifb e t f) env r
  | ifF {e t f env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = false) (h : May f env r) :
      May (.ifb e t f) env r
  | eachE {e x t env r} (h : (exprC H s env e).out H σ = some (.error r)) : May (.each e x t) env r
  | items {e x t env v r} (hv : (exprC H s env e).out H σ = some (.ok v)) (hi : H.items v = .error r) :
      May (.each e x t) env r
  | item {e x t env v vs u r} (hv : (exprC H s env e).out H σ = some (.ok v)) (hi : H.items v = .ok vs) (hu : u ∈ vs)
      (h : May t (upd env x (.val u)) r) : May (.each e x t) env r
  | awaitE {e p x t env r} (h : (exprC H s env e.operand).out H σ = some (.error r)) : May (.await e p x t) env r
  | awaitP {e p x t env v r} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = true)
      (h : May p env r) : May (.await e p x t) env r
  | awaitT {e p x t env v r} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = false)
      (h : May t (upd env x (.val v)) r) : May (.await e p x t) env r
  | prop {x e ss t env r} (h : (exprC H s env e).out H σ = some (.error r)) : May (.comp x e ss t) env r
  | before {x e ss t env v r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (h : (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.error r)) :
      May (.comp x e ss t) env r
  | step {x e ss t env v ρ r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (hb : (runStmts H s (Pkg08Async09.before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ))
      (h : (runStmts H s (steps ss) ρ).out H σ = some (.error r)) : May (.comp x e ss t) env r
  | comp {x e ss t env v ρ r} (hv : (exprC H s env e).out H σ = some (.ok v))
      (hb : (runStmts H s (Pkg08Async09.before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ))
      (h : May t (scope H s ss ρ) r) : May (.comp x e ss t) env r
  | pending {hasF x f p cs env r} (h : May p env r) : May (.boundary hasF x f true p cs) env r
  | content {hasF x f p cs env r} (hn : hasF = false ∨ tf = none) (h : May cs env r) :
      May (.boundary hasF x f false p cs) env r
  | transform {x f p cs env g e r} (htf : tf = some g) (h : May cs env e) (hg : g e = .error r) :
      May (.boundary true x f false p cs) env r
  | failed {x f p cs env g e v r} (htf : tf = some g) (h : May cs env e) (hg : g e = .ok v)
      (hf : May f (upd env x (.val v)) r) : May (.boundary true x f false p cs) env r

/-! ## The ends of a template -/

theorem ends_toProc (c : Comp V A) (k : A → Proc V) (o : Except V Html) :
    (c.toProc k).Ends H σ o ↔ ∃ r, c.out H σ = some r ∧ match r with
      | .ok a => (k a).Ends H σ o
      | .error e => o = .error e := by
  induction c with
  | ret a => simp [Comp.toProc, Comp.out]
  | throw e => simp [Comp.toProc, Comp.out, Proc.Ends]
  | await p f ih =>
    simp only [Comp.toProc, Comp.out, Proc.Ends]
    cases ready H σ p with
    | none => simp
    | some r => simp only [Option.some.injEq, exists_eq_left']; exact ih r
  | act a c ih => exact ih

theorem ends_node (env : Env V) (e : Expr V) (k : V → Proc V) (o : Except V Html) :
    (node H s env e k).Ends H σ o ↔ ∃ r, (exprC H s env e).out H σ = some r ∧ match r with
      | .ok a => (k a).Ends H σ o
      | .error e => o = .error e := by
  refine Iff.trans ?_ ((ends_toProc H σ (exprC H s env e) k o).trans ?_)
  rotate_left
  · constructor <;> rintro ⟨r, hr, h⟩ <;> refine ⟨r, hr, ?_⟩ <;> cases r <;> exact h
  unfold node
  split
  · simp [Proc.Ends, ready]
  · split
    · simp [Proc.Ends]
    · rfl

theorem ends_textP (v : V) (o : Except V Html) :
    (textP H v).Ends H σ o ↔ match H.text v with
      | .ok t => o = .ok [.text t.toList]
      | .error e => o = .error e := by
  unfold textP; split <;> rename_i h <;> simp [Proc.Ends, h]

theorem Joins.error {sh : Shape} {x y : Except V Html} {r : V} (h : Joins sh x y (.error r)) :
    x = .error r ∨ y = .error r := by
  cases x <;> cases y <;> simp_all [Joins, eq_comm]

theorem Joins.ok {sh : Shape} {x y : Except V Html} {z : Html} (h : Joins sh x y (.ok z)) :
    ∃ a b, x = .ok a ∧ y = .ok b ∧ z = sh.apply a b := by
  cases x <;> cases y <;> simp_all [Joins]

theorem ends_seqs_error : ∀ (ps : List (Proc V)) (r : V), (seqs ps).Ends H σ (.error r) →
    ∃ p ∈ ps, p.Ends H σ (.error r)
  | [], _, h => by cases h
  | p :: ps, r, h => by
    obtain ⟨x, y, hx, hy, hj⟩ := h
    rcases hj.error with rfl | rfl
    · exact ⟨p, by simp, hx⟩
    · obtain ⟨q, hq, h⟩ := ends_seqs_error ps r hy
      exact ⟨q, by simp [hq], h⟩

/-- **The exception of a failed render comes from the template** (async.ssr.error-rejects): it is one that no boundary turns into
    a `failed` snippet. -/
theorem ends_error : ∀ (t : T V) (env : Env V) (r : V), (den H s tf t env).Ends H σ (.error r) → May H σ s tf t env r := by
  intro t
  induction t with
  | nil => intro env r h; cases h
  | text _ => intro env r h; cases h
  | seq a b iha ihb =>
    intro env r h
    obtain ⟨x, y, hx, hy, hj⟩ := h
    rcases hj.error with rfl | rfl
    · exact .seqL (iha env r hx)
    · exact .seqR (ihb env r hy)
  | expr e =>
    intro env r h
    obtain ⟨v, hv, h⟩ := (ends_node H σ s env e _ _).1 h
    cases v with
    | error e => cases h; exact .expr hv
    | ok v =>
      have h := (ends_textP H σ v _).1 h
      split at h
      · cases h
      · rename_i e he; cases h; exact .text hv he
  | el tag attr cs ih =>
    intro env r h
    cases attr with
    | none =>
      obtain ⟨x, y, hx, hy, hj⟩ := h
      rcases hj.error with rfl | rfl
      · cases hx
      · exact .el (ih env r hy)
    | some a =>
      obtain ⟨x, y, hx, hy, hj⟩ := h
      rcases hj.error with rfl | rfl
      · obtain ⟨v, hv, h⟩ := (ends_node H σ s env _ _ _).1 hx
        cases v with
        | error e => cases h; exact .attr hv
        | ok v =>
          have h := (ends_textP H σ v _).1 h
          split at h
          · cases h
          · rename_i e he; cases h; exact .attrText hv he
      · exact .el (ih env r hy)
  | ifb e t f iht ihf =>
    intro env r h
    obtain ⟨v, hv, h⟩ := (ends_node H σ s env e _ _).1 h
    cases v with
    | error e => cases h; exact .ifE hv
    | ok v =>
      simp only at h
      split at h
      · rename_i ht; exact .ifT hv ht (iht env r h)
      · rename_i ht; exact .ifF hv (by simpa using ht) (ihf env r h)
  | each e x t ih =>
    intro env r h
    obtain ⟨v, hv, h⟩ := (ends_node H σ s env e _ _).1 h
    cases v with
    | error e => cases h; exact .eachE hv
    | ok v =>
      simp only at h
      split at h
      · rename_i vs hvs
        obtain ⟨p, hp, h⟩ := ends_seqs_error H σ _ r h
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
        exact .item hv hvs hu (ih _ r h)
      · rename_i e he; cases h; exact .items hv he
  | await e p x t ihp iht =>
    intro env r h
    obtain ⟨v, hv, h⟩ := (ends_node H σ s env _ _ _).1 h
    cases v with
    | error e => cases h; exact .awaitE hv
    | ok v =>
      simp only at h
      split at h
      · rename_i ht; exact .awaitP hv ht (ihp env r h)
      · rename_i ht; exact .awaitT hv (by simpa using ht) (iht _ r h)
  | comp x e ss t ih =>
    intro env r h
    obtain ⟨v, hv, h⟩ := (ends_node H σ s env e _ _).1 h
    cases v with
    | error e => cases h; exact .prop hv
    | ok v =>
      obtain ⟨ρ, hρ, h⟩ := (ends_toProc H σ _ _ _).1 h
      cases ρ with
      | error e => cases h; exact .before hv hρ
      | ok ρ =>
        obtain ⟨x', y, hx, hy, hj⟩ := h
        rcases hj.error with rfl | rfl
        · simp only [Proc.Ends] at hx
          split at hx
          · cases hx
          · rename_i e he; cases hx; exact .step hv hρ he
          · exact hx.elim
        · exact .comp hv hρ (ih _ r hy)
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro env r h
    unfold den at h
    cases hasP with
    | true => exact .pending (ihp env r h)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      unfold handled at h
      split at h
      · rcases h with ⟨y, _, h⟩ | ⟨e, ho, h⟩
        · cases h
        · simp only at h
          split at h
          · rename_i v hv; exact .failed rfl (ihcs env e ho) hv (ihf _ r h)
          · rename_i e' he'; cases h; exact .transform rfl (ihcs env e ho) he'
      · rename_i hn
        refine .content ?_ (ihcs env r h)
        cases hasF with
        | false => exact .inl rfl
        | true =>
          cases tf with
          | none => exact .inr rfl
          | some g => exact (hn _ rfl rfl).elim

theorem ends_seqs_fail : ∀ (ps : List (Proc V)) (p : Proc V), p ∈ ps → (∀ o, p.Ends H σ o → ∃ r, o = .error r) →
    ∀ o, (seqs ps).Ends H σ o → ∃ r, o = .error r
  | q :: ps, p, hp, h, o, ho => by
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    cases o with
    | error r => exact ⟨r, rfl⟩
    | ok z =>
      obtain ⟨a, b, rfl, rfl, _⟩ := hj.ok
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨r, hr⟩ := h _ hx; cases hr
      · obtain ⟨r, hr⟩ := ends_seqs_fail ps p hp h _ hy; cases hr

/-- **An exception that no boundary can handle makes the render fail** (async.ssr.error-rejects), whatever the other content does
    and in whatever order the promises settle. -/
theorem escapes_fails {t : T V} {env : Env V} {r : V} (h : Escapes H σ s tf t env r) :
    ∀ o, (den H s tf t env).Ends H σ o → ∃ r', o = .error r' := by
  induction h with
  | expr h =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv; exact ⟨_, ho⟩
  | text h ht =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    have := (ends_textP H σ _ _).1 ho
    rw [ht] at this; exact ⟨_, this⟩
  | seqL _ ih =>
    intro o ho
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    cases o with
    | error r => exact ⟨r, rfl⟩
    | ok z => obtain ⟨a, b, rfl, rfl, _⟩ := hj.ok; obtain ⟨_, h⟩ := ih _ hx; cases h
  | seqR _ ih =>
    intro o ho
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    cases o with
    | error r => exact ⟨r, rfl⟩
    | ok z => obtain ⟨a, b, rfl, rfl, _⟩ := hj.ok; obtain ⟨_, h⟩ := ih _ hy; cases h
  | attr h =>
    intro o ho
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    obtain ⟨v, hv, hx⟩ := (ends_node H σ s _ _ _ _).1 hx
    cases h.symm.trans hv; cases hx
    cases y with
    | ok b => exact ⟨_, hj⟩
    | error e => rcases hj with h | h <;> exact ⟨_, h⟩
  | attrText h ht =>
    intro o ho
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    obtain ⟨v, hv, hx⟩ := (ends_node H σ s _ _ _ _).1 hx
    cases h.symm.trans hv
    have := (ends_textP H σ _ _).1 hx
    rw [ht] at this; cases this
    cases y with
    | ok b => exact ⟨_, hj⟩
    | error e => rcases hj with h | h <;> exact ⟨_, h⟩
  | @el tag a cs env r _ ih =>
    intro o ho
    have : ∃ p, den H s tf (.el tag a cs) env = .join (.el tag (a.map (·.1))) p (den H s tf cs env) := by
      cases a <;> exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := this
    rw [hp] at ho
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    cases o with
    | error r => exact ⟨r, rfl⟩
    | ok z => obtain ⟨a, b, rfl, rfl, _⟩ := hj.ok; obtain ⟨_, h⟩ := ih _ hy; cases h
  | ifE h =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv; exact ⟨_, ho⟩
  | ifT h ht _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [ht, ite_true] at ho; exact ih o ho
  | ifF h ht _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [ht, Bool.false_eq_true, ite_false] at ho; exact ih o ho
  | eachE h =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv; exact ⟨_, ho⟩
  | items h hi =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hi] at ho; exact ⟨_, ho⟩
  | item h hi hu _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hi] at ho
    exact ends_seqs_fail H σ _ _ (List.mem_map_of_mem hu) ih o ho
  | awaitE h =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv; exact ⟨_, ho⟩
  | awaitP h hp _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hp, ite_true] at ho; exact ih o ho
  | awaitT h hp _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hp, Bool.false_eq_true, ite_false] at ho; exact ih o ho
  | prop h =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv; exact ⟨_, ho⟩
  | before h hb =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    obtain ⟨ρ, hρ, ho⟩ := (ends_toProc H σ _ _ _).1 ho
    cases hb.symm.trans hρ; exact ⟨_, ho⟩
  | step h hb hs =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    obtain ⟨ρ, hρ, ho⟩ := (ends_toProc H σ _ _ _).1 ho
    cases hb.symm.trans hρ
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    simp only [Proc.Ends, hs] at hx
    cases hx
    cases y with
    | ok b => exact ⟨_, hj⟩
    | error e => rcases hj with h | h <;> exact ⟨_, h⟩
  | comp h hb _ ih =>
    intro o ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    obtain ⟨ρ, hρ, ho⟩ := (ends_toProc H σ _ _ _).1 ho
    cases hb.symm.trans hρ
    obtain ⟨x, y, hx, hy, hj⟩ := ho
    cases o with
    | error r => exact ⟨r, rfl⟩
    | ok z => obtain ⟨a, b, rfl, rfl, _⟩ := hj.ok; obtain ⟨_, h⟩ := ih _ hy; cases h
  | pending _ ih => exact ih
  | @content hasF x f p cs env r hn _ ih =>
    intro o ho
    unfold den at ho
    simp only [Bool.false_eq_true, ite_false] at ho
    have : ∀ k, handled hasF tf (den H s tf cs env) k = den H s tf cs env := by
      intro k
      rcases hn with rfl | rfl
      · rfl
      · cases hasF <;> rfl
    rw [this] at ho
    exact ih o ho

/-- **The boundary is its `failed` snippet** (async.ssr.error-failed): when the content of a boundary with a `failed` snippet and
    without a `pending` snippet fails with `r`, and only with `r`, and `transformError` returns `v` for `r`, the boundary ends
    as the snippet does with `v` as its parameter: with the HTML of the snippet, or an exception of the snippet. -/
theorem boundary_failed {x : Nat} {f p cs : T V} {env : Env V} {g : V → Except V V} {r v : V} (htf : tf = some g)
    (h : Escapes H σ s tf cs env r) (honly : ∀ r', May H σ s tf cs env r' → r' = r) (hg : g r = .ok v)
    {o : Except V Html} (ho : (den H s tf (.boundary true x f false p cs) env).Ends H σ o) :
    (den H s tf f (upd env x (.val v))).Ends H σ o := by
  subst htf
  rcases ho with ⟨y, hy, _⟩ | ⟨r', hr, ho⟩
  · obtain ⟨_, h⟩ := escapes_fails H σ s _ h _ hy; cases h
  · cases honly r' (ends_error H σ s _ cs env r' hr)
    simp only [hg] at ho
    exact ho

/-- **The boundary is its `failed` snippet, also when several pieces of its content fail** (async.ssr.error-failed): when an exception
    leaves the content of the boundary, the boundary never ends with its content. For one of the exceptions `r'` of the content, it
    ends as the snippet does with the value of `transformError` for `r'`, or fails with what `transformError` throws for `r'`. -/
theorem boundary_failed_some {x : Nat} {f p cs : T V} {env : Env V} {g : V → Except V V} {r : V} (htf : tf = some g)
    (h : Escapes H σ s tf cs env r) {o : Except V Html} (ho : (den H s tf (.boundary true x f false p cs) env).Ends H σ o) :
    ∃ r', May H σ s tf cs env r' ∧
      ((∃ v, g r' = .ok v ∧ (den H s tf f (upd env x (.val v))).Ends H σ o) ∨ ∃ e, g r' = .error e ∧ o = .error e) := by
  subst htf
  rcases ho with ⟨y, hy, _⟩ | ⟨r', hr, ho⟩
  · obtain ⟨_, h⟩ := escapes_fails H σ s _ h _ hy; cases h
  · refine ⟨r', ends_error H σ s _ cs env r' hr, ?_⟩
    cases hg : g r' with
    | ok v => simp only [hg] at ho; exact .inl ⟨v, rfl, ho⟩
    | error e => simp only [hg] at ho; exact .inr ⟨e, rfl, ho⟩

/-! ## Places in the output -/

/-- The nodes `x` are at one place in the HTML `y`: next to each other, in an element of any depth or at the top. -/
inductive Inside (x : Html) : Html → Prop where
  | refl : Inside x x
  | seq (a) {b} (c) (h : Inside x b) : Inside x (a ++ b ++ c)
  | el (tag as) {b} (h : Inside x b) : Inside x [.element .html tag as [] b]

theorem Inside.left {x b : Html} (h : Inside x b) (c : Html) : Inside x (b ++ c) := by
  have := Inside.seq [] c h; simpa using this

theorem Inside.right {x b : Html} (h : Inside x b) (a : Html) : Inside x (a ++ b) := by
  have := Inside.seq a [] h; simpa using this

theorem Inside.apply {x b : Html} (h : Inside x b) (tag : String) (n : Option String) (a : Html) :
    Inside x ((Shape.el tag n).apply a b) := by
  cases n <;> exact .el _ _ h

/-- The rendering of `t` in `env` renders `t'` in `env'`, as a part whose output is in the output of `t`: through
    elements, the branches and items that the blocks select, the templates of components, `pending` snippets, the
    content of boundaries that does not fail, and the `failed` snippets of boundaries whose content does. -/
inductive At : T V → Env V → T V → Env V → Prop where
  | here {t env} : At t env t env
  | seqL {a b env t' env'} (h : At a env t' env') : At (.seq a b) env t' env'
  | seqR {a b env t' env'} (h : At b env t' env') : At (.seq a b) env t' env'
  | el {tag a cs env t' env'} (h : At cs env t' env') : At (.el tag a cs) env t' env'
  | ifT {e t f env v t' env'} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = true)
      (h : At t env t' env') : At (.ifb e t f) env t' env'
  | ifF {e t f env v t' env'} (hv : (exprC H s env e).out H σ = some (.ok v)) (ht : H.truthy v = false)
      (h : At f env t' env') : At (.ifb e t f) env t' env'
  | item {e x t env v vs u t' env'} (hv : (exprC H s env e).out H σ = some (.ok v)) (hi : H.items v = .ok vs)
      (hu : u ∈ vs) (h : At t (upd env x (.val u)) t' env') : At (.each e x t) env t' env'
  | awaitP {e p x t env v t' env'} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = true)
      (h : At p env t' env') : At (.await e p x t) env t' env'
  | awaitT {e p x t env v t' env'} (hv : (exprC H s env e.operand).out H σ = some (.ok v)) (hp : (H.promise? v).isSome = false)
      (h : At t (upd env x (.val v)) t' env') : At (.await e p x t) env t' env'
  | comp {x e ss t env v ρ t' env'} (hv : (exprC H s env e).out H σ = some (.ok v))
      (hb : (runStmts H s (Pkg08Async09.before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ))
      (h : At t (scope H s ss ρ) t' env') : At (.comp x e ss t) env t' env'
  | pending {hasF x f p cs env t' env'} (h : At p env t' env') : At (.boundary hasF x f true p cs) env t' env'
  | content {hasF x f p cs env t' env'} (hn : hasF = false ∨ tf = none ∨ ∀ r, ¬ May H σ s tf cs env r)
      (h : At cs env t' env') : At (.boundary hasF x f false p cs) env t' env'
  | failed {x f p cs env g r v t' env'} (htf : tf = some g) (he : Escapes H σ s tf cs env r)
      (honly : ∀ r', May H σ s tf cs env r' → r' = r) (hg : g r = .ok v)
      (h : At f (upd env x (.val v)) t' env') : At (.boundary true x f false p cs) env t' env'

theorem ends_seqs_ok : ∀ (ps : List (Proc V)) (p : Proc V) (y : Html), p ∈ ps → (seqs ps).Ends H σ (.ok y) →
    ∃ x, p.Ends H σ (.ok x) ∧ ∀ z, Inside z x → Inside z y
  | q :: ps, p, y, hp, h => by
    obtain ⟨x', y', hx, hy, hj⟩ := h
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hj.ok
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨a, hx, fun z hz => hz.left b⟩
    · obtain ⟨x, hx, h⟩ := ends_seqs_ok ps p b hp hy
      exact ⟨x, hx, fun z hz => (h z hz).right a⟩

/-- The output of a part is in the output of the whole, at its place (async.ssr.order). -/
theorem at_inside {t : T V} {env : Env V} {t' : T V} {env' : Env V} (h : At H σ s tf t env t' env') :
    ∀ y, (den H s tf t env).Ends H σ (.ok y) → ∃ x, (den H s tf t' env').Ends H σ (.ok x) ∧ Inside x y := by
  induction h with
  | here => exact fun y hy => ⟨y, hy, .refl⟩
  | seqL _ ih =>
    intro y hy
    obtain ⟨_, _, hx, hy, hj⟩ := hy
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hj.ok
    obtain ⟨x, h1, h2⟩ := ih a hx
    exact ⟨x, h1, h2.left b⟩
  | seqR _ ih =>
    intro y hy
    obtain ⟨_, _, hx, hy, hj⟩ := hy
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hj.ok
    obtain ⟨x, h1, h2⟩ := ih b hy
    exact ⟨x, h1, h2.right a⟩
  | @el tag a cs env _ _ _ ih =>
    intro y hy
    have : ∃ p, den H s tf (.el tag a cs) env = .join (.el tag (a.map (·.1))) p (den H s tf cs env) := by
      cases a <;> exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := this
    rw [hp] at hy
    obtain ⟨_, _, hx, hy, hj⟩ := hy
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hj.ok
    obtain ⟨x, h1, h2⟩ := ih b hy
    exact ⟨x, h1, h2.apply _ _ _⟩
  | ifT h ht _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [ht, ite_true] at ho; exact ih y ho
  | ifF h ht _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [ht, Bool.false_eq_true, ite_false] at ho; exact ih y ho
  | item h hi hu _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hi] at ho
    obtain ⟨x, hx, h⟩ := ends_seqs_ok H σ _ _ y (List.mem_map_of_mem hu) ho
    obtain ⟨x', h1, h2⟩ := ih x hx
    exact ⟨x', h1, h _ h2⟩
  | awaitP h hp _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hp, ite_true] at ho; exact ih y ho
  | awaitT h hp _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    simp only [hp, Bool.false_eq_true, ite_false] at ho; exact ih y ho
  | comp h hb _ ih =>
    intro y ho
    obtain ⟨v, hv, ho⟩ := (ends_node H σ s _ _ _ _).1 ho
    cases h.symm.trans hv
    obtain ⟨ρ, hρ, ho⟩ := (ends_toProc H σ _ _ _).1 ho
    cases hb.symm.trans hρ
    obtain ⟨_, _, hx, hy, hj⟩ := ho
    obtain ⟨a, b, rfl, rfl, rfl⟩ := hj.ok
    obtain ⟨x, h1, h2⟩ := ih b hy
    exact ⟨x, h1, h2.right a⟩
  | pending _ ih => exact ih
  | @content hasF x f p cs env _ _ hn _ ih =>
    intro y ho
    unfold den at ho
    simp only [Bool.false_eq_true, ite_false] at ho
    refine ih y ?_
    unfold handled at ho
    split at ho
    · rcases ho with ⟨z, ho', ho⟩ | ⟨e, ho', _⟩
      · cases ho; exact ho'
      · rcases hn with hn | hn | hn
        · cases hn
        · cases hn
        · exact absurd (ends_error H σ s _ cs env e ho') (hn e)
    · exact ho
  | failed htf he honly hg _ ih =>
    intro y ho
    exact ih y (boundary_failed H σ s tf htf he honly hg ho)

end

end SvelteSSR.Pkg08Async09
