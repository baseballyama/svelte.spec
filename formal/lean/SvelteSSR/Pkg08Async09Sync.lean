/-
  Annex D.7 (SvelteSSR), package 08-async-09: reading the result of `render()`
  (async.ssr.sync-invalid, async.ssr.sync-independent-step, async.ssr.sync-pending).

  `Reaches` says, by the structure of the template, that the rendering reaches an async expression or
  content that depends on a script step, outside the content of boundaries with a `pending` snippet;
  `invalid_iff` proves that these are exactly the renders that end with `await_invalid`. `asyncFree`
  is the check of the source that nothing outside such boundaries is asynchronous, scripts excepted.
-/
import SvelteSSR.Pkg08Async09

namespace SvelteSSR.Pkg08Async09

open SvelteSSR

set_option linter.unusedSectionVars false

variable {V A B : Type}

/-! ## Computations without a suspension -/

/-- The completion of a computation that waits for nothing; `none` if it waits. -/
def Comp.now : Comp V A → Option (Except V A)
  | .ret a => some (.ok a)
  | .throw e => some (.error e)
  | .await _ _ => none
  | .act _ k => k.now

theorem now_bind (c : Comp V A) (f : A → Comp V B) :
    (c.bind f).now = match c.now with
      | some (.ok a) => (f a).now
      | some (.error e) => some (.error e)
      | none => none := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k _ => rfl
  | act a k ih => exact ih

theorem now_bind_some {c : Comp V A} {f : A → Comp V B} (h1 : c.now.isSome = true)
    (h2 : ∀ a, (f a).now.isSome = true) : (c.bind f).now.isSome = true := by
  rw [now_bind]
  split
  · exact h2 _
  · rfl
  · rename_i h; rw [h] at h1; cases h1

theorem detach_now (v : B) (c : Comp V A) : (c.detach v).now = some (.ok v) := by
  induction c with
  | act a k ih => exact ih
  | _ => rfl

theorem operand_hasAwait (e : Expr V) : e.operand.hasAwait = e.hasAwait := by
  unfold Expr.operand; split <;> rfl

theorem operand_reads (e : Expr V) : e.operand.reads = e.reads := by
  unfold Expr.operand; split <;> rfl

theorem operand_sync {e : Expr V} (h : e.hasAwait = false) : e.operand = e := by
  rw [Expr.operand, h]; rfl

theorem isAsync_operand (env : Env V) (e : Expr V) : isAsync env e.operand = isAsync env e := by
  rw [isAsync, isAsync, blocked, blocked, operand_reads, operand_hasAwait]

theorem evalE_now (H : Host V) (s : Nat) (ρ : Nat → V) :
    ∀ e : Expr V, e.hasAwait = false → (evalE H s ρ e).now.isSome = true
  | .lit _, _ => rfl
  | .var _, _ => rfl
  | .op f a b, h => by
    simp only [Expr.hasAwait, Bool.or_eq_false_iff] at h
    refine now_bind_some (evalE_now H s ρ a h.1) fun u => now_bind_some (evalE_now H s ρ b h.2) fun v => ?_
    split <;> rfl
  | .cond c a b, h => by
    simp only [Expr.hasAwait, Bool.or_eq_false_iff] at h
    refine now_bind_some (evalE_now H s ρ c h.1.1) fun u => ?_
    split
    · exact evalE_now H s ρ a h.1.2
    · exact evalE_now H s ρ b h.2
  | .say a, h => now_bind_some (evalE_now H s ρ a h) fun _ => rfl
  | .load _, _ => rfl
  | .await _, h => by cases h
  | .call f, _ => by cases f <;> rfl
  | .pending, _ => rfl
  | .run a, _ => by rw [evalE, detach_now]; rfl

theorem deps_now (env : Env V) :
    ∀ (xs : List Nat) (ρ : Nat → V), (xs.any fun x => (env x).isStep) = false →
      ∃ ρ', (deps env xs ρ).now = some (.ok ρ')
  | [], ρ, _ => ⟨ρ, rfl⟩
  | x :: xs, ρ, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    unfold deps
    split
    · exact deps_now env xs _ h.2
    · rename_i c hc; rw [hc] at h; cases h.1

theorem exprC_now (H : Host V) (s : Nat) (env : Env V) (e : Expr V) (h : isAsync env e = false) :
    (exprC H s env e).now.isSome = true := by
  simp only [isAsync, Bool.or_eq_false_iff] at h
  obtain ⟨ρ, hρ⟩ := deps_now env e.reads (fun _ => H.undef) h.1
  exact now_bind_some (by rw [hρ]; rfl) fun ρ => evalE_now H s ρ e h.2

theorem sync_toProc {w : Option V} {c : Comp V A} {r : Except V A} (k : A → Proc V) (h : c.now = some r) :
    ((c.toProc k).sync w).2 = match r with
      | .ok a => ((k a).sync w).2
      | .error e => .threw e := by
  induction c with
  | ret a => cases h; rfl
  | throw e => cases h; rfl
  | await p k _ => cases h
  | act a c ih => cases r <;> exact ih h

theorem start_now {c : Comp V A} {r : Except V A} (h : c.now = some r) :
    c.start.2 = match r with
      | .ok _ => none
      | .error e => some e := by
  induction c with
  | ret a => cases h; rfl
  | throw e => cases h; rfl
  | await p k _ => cases h
  | act a c ih => cases r <;> exact ih h

section
variable (H : Host V) (s : Nat) (tf : Option (V → Except V V)) {w : Option V}

/-- The expression waits for nothing and has the value `v`. -/
def Val (env : Env V) (e : Expr V) (v : V) : Prop :=
  isAsync env e = false ∧ (exprC H s env e).now = some (.ok v)

variable (w)

/-- How the synchronous render of a template ends, when `w` is the exception `await_invalid` (`Proc.sync`). -/
def syncOut (t : T V) (env : Env V) : Out V := ((den H s tf t env).sync w).2

variable {w}

theorem sync_node_async {env : Env V} {e : Expr V} (k : V → Proc V) (h : isAsync env e = true) :
    ((node H s env e k).sync w).2 = .invalid := by
  unfold node
  split
  · rfl
  · split
    · rfl
    · simp_all [isAsync]

/-- A synchronous expression has a value or throws, and the content goes on with the value. -/
theorem sync_node {env : Env V} {e : Expr V} (k : V → Proc V) (h : isAsync env e = false) :
    (∃ v, Val H s env e v ∧ ((node H s env e k).sync w).2 = ((k v).sync w).2) ∨
      (∃ r, (exprC H s env e).now = some (.error r) ∧ ((node H s env e k).sync w).2 = .threw r) := by
  have hn : node H s env e k = (exprC H s env e).toProc k := by
    simp only [isAsync, Bool.or_eq_false_iff] at h
    simp [node, h.1, h.2]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (exprC_now H s env e h)
  rw [hn, sync_toProc k hr]
  cases r with
  | ok v => exact .inl ⟨v, ⟨h, hr⟩, rfl⟩
  | error r => exact .inr ⟨r, hr, rfl⟩

theorem sync_node_val {env : Env V} {e : Expr V} {v : V} (k : V → Proc V) (h : Val H s env e v) :
    ((node H s env e k).sync w).2 = ((k v).sync w).2 := by
  rcases sync_node H s k h.1 with ⟨v', hv, hk⟩ | ⟨r, hr, _⟩
  · have := h.2.symm.trans hv.2; cases this; exact hk
  · have := h.2.symm.trans hr; cases this

theorem sync_textP (v : V) :
    ((textP H v).sync w).2 = match H.text v with
      | .ok t => .ok [.text t.toList]
      | .error e => .threw e := by
  unfold textP; split <;> simp_all [Proc.sync]

/-! ## Synchronous parts of a script -/

theorem sync_join (sh : Shape) (a b : Proc V) :
    ((Proc.join sh a b).sync w).2 = match (a.sync w).2 with
      | .ok x => match (b.sync w).2 with
        | .ok y => .ok (sh.apply x y)
        | o => o
      | o => o := by
  rw [Proc.sync]
  rcases ha : a.sync w with ⟨l, o⟩
  cases o with
  | ok x =>
    rcases hb : b.sync w with ⟨l', o'⟩
    cases o' <;> rfl
  | threw e => rfl
  | invalid => rfl

theorem sync_guard (a : Proc V) (h : V → Proc V) :
    ((Proc.guard a h).sync w).2 = match (a.sync w).2 with
      | .ok x => .ok x
      | .threw e => ((h e).sync w).2
      | .invalid => match w with
        | some e => ((h e).sync w).2
        | none => .invalid := by
  rw [Proc.sync]
  rcases ha : a.sync w with ⟨l, o⟩
  cases o with
  | ok x => rfl
  | threw e => rfl
  | invalid => cases w <;> rfl

theorem sync_bg (c : Comp V (Nat → V)) :
    ((Proc.bg c).sync w).2 = match c.start.2 with
      | some e => .threw e
      | none => .ok [] := rfl

theorem before_now : ∀ (ss : List (Stmt V)) (ρ : Nat → V), (runStmts H s (before ss) ρ).now.isSome = true
  | [], _ => rfl
  | st :: ss, ρ => by
    unfold before
    rw [List.takeWhile_cons]
    split
    · rename_i h
      exact now_bind_some (evalE_now H s ρ st.2 (by simpa using h)) fun v => before_now ss _
    · rfl

/-! ## What the rendering reaches -/

variable (w)

/-- The synchronous rendering of a template, from top to bottom, reaches an async expression of the template, or
    content that depends on a binding declared or assigned in a script step, outside the content of boundaries
    with a `pending` snippet (async.ssr.sync-invalid, sec-rendercomponent step 6). What comes before it was
    rendered without an exception that no boundary handles. The content of a boundary with a `pending` snippet is
    not rendered, so nothing in it is reached; an `await` of a script is not content of the template.
    A boundary with a `failed` snippet handles the exception `w` that this throws in its content, when `transformError` is
    given (`content`, `caught`): it is then the snippet, which can reach such content itself. For `w = none` the relation
    says that the rendering reaches such content, whether or not a boundary could handle the error. -/
inductive Reaches : T V → Env V → Prop where
  | expr {e env} (h : isAsync env e = true) : Reaches (.expr e) env
  | seqL {a b env} (h : Reaches a env) : Reaches (.seq a b) env
  | seqR {a b env x} (h : syncOut H s tf w a env = .ok x) (hb : Reaches b env) : Reaches (.seq a b) env
  | attr {tag n e cs env} (h : isAsync env e = true) : Reaches (.el tag (some (n, e)) cs) env
  | el {tag cs env} (h : Reaches cs env) : Reaches (.el tag none cs) env
  | elAttr {tag n e cs env v t} (hv : Val H s env e v) (ht : H.text v = .ok t) (h : Reaches cs env) :
      Reaches (.el tag (some (n, e)) cs) env
  | ifE {e t f env} (h : isAsync env e = true) : Reaches (.ifb e t f) env
  | ifT {e t f env v} (hv : Val H s env e v) (ht : H.truthy v = true) (h : Reaches t env) : Reaches (.ifb e t f) env
  | ifF {e t f env v} (hv : Val H s env e v) (ht : H.truthy v = false) (h : Reaches f env) : Reaches (.ifb e t f) env
  | eachE {e x t env} (h : isAsync env e = true) : Reaches (.each e x t) env
  | item {e x t env v us u ws} (hv : Val H s env e v) (hi : H.items v = .ok (us ++ u :: ws))
      (hu : ∀ u' ∈ us, ∃ y, syncOut H s tf w t (upd env x (.val u')) = .ok y)
      (h : Reaches t (upd env x (.val u))) : Reaches (.each e x t) env
  | awaitE {e p x t env} (h : isAsync env e = true) : Reaches (.await e p x t) env
  | awaitP {e p x t env v} (hv : Val H s env e.operand v) (hp : (H.promise? v).isSome = true) (h : Reaches p env) :
      Reaches (.await e p x t) env
  | awaitT {e p x t env v} (hv : Val H s env e.operand v) (hp : (H.promise? v).isSome = false)
      (h : Reaches t (upd env x (.val v))) : Reaches (.await e p x t) env
  | prop {x e ss t env} (h : isAsync env e = true) : Reaches (.comp x e ss t) env
  | comp {x e ss t env v ρ} (hv : Val H s env e v)
      (hb : (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).now = some (.ok ρ))
      (hs : (runStmts H s (steps ss) ρ).start.2 = none) (h : Reaches t (scope H s ss ρ)) :
      Reaches (.comp x e ss t) env
  | pending {hasF x f p cs env} (h : Reaches p env) : Reaches (.boundary hasF x f true p cs) env
  | content {hasF x f p cs env} (hh : hasF = false ∨ tf = none ∨ w = none) (h : Reaches cs env) :
      Reaches (.boundary hasF x f false p cs) env
  | caught {x f p cs env g e v} (htf : tf = some g) (hw : w = some e) (hc : Reaches cs env) (hg : g e = .ok v)
      (h : Reaches f (upd env x (.val v))) : Reaches (.boundary true x f false p cs) env
  | failed {x f p cs env g e v} (htf : tf = some g) (he : syncOut H s tf w cs env = .threw e) (hg : g e = .ok v)
      (h : Reaches f (upd env x (.val v))) : Reaches (.boundary true x f false p cs) env

variable {w}

theorem sync_seqs_invalid : ∀ ps : List (Proc V), ((seqs ps).sync w).2 = .invalid ↔
    ∃ us p ws, ps = us ++ p :: ws ∧ (∀ q ∈ us, ∃ y, (q.sync w).2 = .ok y) ∧ (p.sync w).2 = .invalid
  | [] => by simp [seqs, Proc.sync]
  | p :: ps => by
    rw [seqs, sync_join]
    constructor
    · intro h
      split at h
      · rename_i x hx
        have hps : ((seqs ps).sync w).2 = .invalid := by
          split at h
          · cases h
          · exact h
        obtain ⟨us, q, ws, rfl, hu, hq⟩ := (sync_seqs_invalid ps).1 hps
        refine ⟨p :: us, q, ws, rfl, fun q hq => ?_, hq⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨x, hx⟩
        · exact hu q hq
      · exact ⟨[], p, ps, rfl, by simp, h⟩
    · rintro ⟨us, q, ws, he, hu, hq⟩
      cases us with
      | nil => cases he; rw [hq]
      | cons u us =>
        cases he
        obtain ⟨y, hy⟩ := hu p (by simp)
        have := (sync_seqs_invalid _).2 ⟨us, q, ws, rfl, fun q h => hu q (by simp [h]), hq⟩
        rw [hy]
        simp only [List.append_eq, this]

/-- `Reaches` for the content of an expression. -/
theorem sync_node_invalid {env : Env V} {e : Expr V} (k : V → Proc V) :
    ((node H s env e k).sync w).2 = .invalid ↔
      isAsync env e = true ∨ ∃ v, Val H s env e v ∧ ((k v).sync w).2 = .invalid := by
  cases ha : isAsync env e with
  | true => simp [sync_node_async H s k ha]
  | false =>
    rcases sync_node H s k ha with ⟨v, hv, hk⟩ | ⟨r, hr, hk⟩
    · rw [hk]
      constructor
      · exact fun h => .inr ⟨v, hv, h⟩
      · rintro (h | ⟨v', hv', h⟩)
        · cases h
        · have := hv.2.symm.trans hv'.2; cases this; exact h
    · rw [hk]
      constructor
      · intro h; cases h
      · rintro (h | ⟨v', hv', _⟩)
        · cases h
        · have := hr.symm.trans hv'.2; cases this

/-- **What makes a synchronous read fail** (async.ssr.sync-invalid): the synchronous render ends with `await_invalid`
    if and only if the rendering reaches, outside the content of boundaries with a `pending` snippet, an async
    expression of the template or content that depends on a binding of a script step, and no boundary handles the error
    there, or the `failed` snippet of the boundary that handles it reaches such content again (`Reaches`). -/
theorem invalid_iff : ∀ (t : T V) (env : Env V), syncOut H s tf w t env = .invalid ↔ Reaches H s tf w t env := by
  intro t
  induction t with
  | nil => intro env; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | text s => intro env; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | seq a b iha ihb =>
    intro env
    rw [syncOut, den, sync_join]
    have ha := iha env
    have hb := ihb env
    constructor
    · intro h
      split at h
      · rename_i x hx
        refine .seqR (x := x) hx (hb.1 ?_)
        split at h
        · cases h
        · exact h
      · exact .seqL (ha.1 h)
    · intro h
      cases h with
      | seqL h => have := ha.2 h; rw [syncOut] at this; rw [this]
      | seqR hx h =>
        have := hb.2 h
        rw [syncOut] at this hx
        rw [hx, this]
  | expr e =>
    intro env
    rw [syncOut, den, sync_node_invalid]
    constructor
    · rintro (h | ⟨v, _, h⟩)
      · exact .expr h
      · rw [sync_textP] at h; split at h <;> cases h
    · intro h; cases h with
      | expr h => exact .inl h
  | el tag attr cs ih =>
    intro env
    cases attr with
    | none =>
      rw [syncOut, den, sync_join]
      constructor
      · intro h
        refine .el ((ih env).1 ?_)
        simp only [Proc.sync] at h
        split at h
        · cases h
        · exact h
      · intro h
        cases h with
        | el h => have := (ih env).2 h; rw [syncOut] at this; simp only [Proc.sync]; rw [this]
    | some a =>
      obtain ⟨n, e⟩ := a
      rw [syncOut, den, sync_join]
      constructor
      · intro h
        split at h
        · rename_i x hx
          have hcs : syncOut H s tf w cs env = .invalid := by
            split at h
            · cases h
            · exact h
          cases ha : isAsync env e with
          | true => exact .attr ha
          | false =>
            rcases sync_node H s (textP H) ha with ⟨v, hv, hk⟩ | ⟨r, _, hk⟩
            · rw [hk, sync_textP] at hx
              split at hx
              · rename_i t ht
                exact .elAttr hv ht ((ih env).1 hcs)
              · cases hx
            · rw [hk] at hx; cases hx
        · rcases (sync_node_invalid H s (textP H)).1 h with h | ⟨v, _, h⟩
          · exact .attr h
          · rw [sync_textP] at h; split at h <;> cases h
      · intro h
        cases h with
        | attr h => rw [sync_node_async H s _ h]
        | elAttr hv ht h =>
          have := (ih env).2 h
          rw [syncOut] at this
          rw [sync_node_val H s _ hv, sync_textP, ht, this]
  | ifb e t f iht ihf =>
    intro env
    rw [syncOut, den, sync_node_invalid]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact .ifE h
      · split at h
        · rename_i ht; exact .ifT hv ht ((iht env).1 h)
        · rename_i ht; exact .ifF hv (by simpa using ht) ((ihf env).1 h)
    · intro h
      cases h with
      | ifE h => exact .inl h
      | ifT hv ht h => exact .inr ⟨_, hv, by rw [ite_eq_left ht]; exact (iht env).2 h⟩
      | ifF hv ht h => exact .inr ⟨_, hv, by rw [ite_eq_right (by simp [ht])]; exact (ihf env).2 h⟩
  | each e x t ih =>
    intro env
    rw [syncOut, den, sync_node_invalid]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact .eachE h
      · split at h
        · rename_i vs hvs
          obtain ⟨us, p, ws, hm, hu, hp⟩ := (sync_seqs_invalid _).1 h
          obtain ⟨us', r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 hm
          obtain ⟨u, ws', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
          exact .item hv hvs (fun u' h' => hu _ (List.mem_map_of_mem h')) ((ih _).1 hp)
        · cases h
    · intro h
      cases h with
      | eachE h => exact .inl h
      | item hv hi hu h =>
        refine .inr ⟨_, hv, ?_⟩
        rw [hi]
        refine (sync_seqs_invalid _).2 ⟨_, _, _, List.map_append.trans (by rw [List.map_cons]), ?_, (ih _).2 h⟩
        intro q hq
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hq
        exact hu u' hu'
  | await e p x t ihp iht =>
    intro env
    rw [syncOut, den, sync_node_invalid, isAsync_operand]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact .awaitE h
      · split at h
        · rename_i ht; exact .awaitP hv ht ((ihp env).1 h)
        · rename_i ht; exact .awaitT hv (by simpa using ht) ((iht _).1 h)
    · intro h
      cases h with
      | awaitE h => exact .inl h
      | awaitP hv ht h => exact .inr ⟨_, hv, by rw [ite_eq_left ht]; exact (ihp env).2 h⟩
      | awaitT hv ht h => exact .inr ⟨_, hv, by rw [ite_eq_right (by simp [ht])]; exact (iht _).2 h⟩
  | comp x e ss t ih =>
    intro env
    rw [syncOut, den, sync_node_invalid]
    have key : ∀ v, ∃ r, (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).now = some r := fun v =>
      Option.isSome_iff_exists.1 (before_now H s ss _)
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact .prop h
      · obtain ⟨r, hr⟩ := key v
        rw [sync_toProc _ hr] at h
        cases r with
        | error e => cases h
        | ok ρ =>
          simp only [sync_join, sync_bg] at h
          cases hs : (runStmts H s (steps ss) ρ).start.2 with
          | some e => rw [hs] at h; cases h
          | none =>
            rw [hs] at h
            simp only at h
            refine .comp hv hr hs ((ih _).1 ?_)
            split at h
            · cases h
            · exact h
    · intro h
      cases h with
      | prop h => exact .inl h
      | comp hv hb hs h =>
        refine .inr ⟨_, hv, ?_⟩
        have := (ih _).2 h
        rw [syncOut] at this
        rw [sync_toProc _ hb]
        simp only [sync_join, sync_bg, hs, this]
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro env
    rw [syncOut, den]
    cases hasP with
    | true =>
      simp only [ite_true]
      exact ⟨fun h => .pending ((ihp env).1 h), fun h => by cases h with | pending h => exact (ihp env).2 h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold handled
      split
      · rename_i g
        rw [sync_guard]
        constructor
        · intro h
          split at h
          · cases h
          · rename_i r hr
            split at h
            · rename_i v hv
              exact .failed rfl hr hv ((ihf _).1 h)
            · cases h
          · rename_i hr
            split at h
            · split at h
              · rename_i v hv
                exact .caught rfl rfl ((ihcs env).1 hr) hv ((ihf _).1 h)
              · cases h
            · exact .content (.inr (.inr rfl)) ((ihcs env).1 hr)
        · intro h
          cases h with
          | content hh h =>
            rcases hh with hh | hh | rfl
            · cases hh
            · cases hh
            · have := (ihcs env).2 h; rw [syncOut] at this; rw [this]
          | caught htf hw hc hg h =>
            cases htf; subst hw
            have := (ihcs env).2 hc
            rw [syncOut] at this
            rw [this]
            simp only [hg]
            exact (ihf _).2 h
          | failed htf he hg h =>
            cases htf
            rw [syncOut] at he
            rw [he]
            simp only [hg]
            exact (ihf _).2 h
      · rename_i hno
        constructor
        · refine fun h => .content ?_ ((ihcs env).1 h)
          cases hasF with
          | false => exact .inl rfl
          | true =>
            cases tf with
            | none => exact .inr (.inl rfl)
            | some g => exact absurd rfl (hno _ rfl)
        · intro h
          cases h with
          | content _ h => exact (ihcs env).2 h
          | caught htf _ _ _ _ => exact absurd htf (hno _ rfl)
          | failed htf he hg h => exact absurd htf (hno _ rfl)

/-- **A boundary handles `await_invalid`** (async.ssr.sync-invalid): when the content of a boundary without a `pending` snippet
    reaches an async expression, or content that depends on a script step, and no boundary inside it handles the error `e`, a
    boundary with a `failed` snippet is that snippet, with the value that `transformError` returns for `e`. -/
theorem boundary_invalid {x : Nat} {f p cs : T V} {env : Env V} {g : V → Except V V} {e v : V} (htf : tf = some g)
    (hc : Reaches H s tf (some e) cs env) (hg : g e = .ok v) :
    syncOut H s tf (some e) (.boundary true x f false p cs) env = syncOut H s tf (some e) f (upd env x (.val v)) := by
  subst htf
  have h := (invalid_iff H s (some g) cs env).2 hc
  rw [syncOut] at h
  rw [syncOut, den]
  simp only [Bool.false_eq_true, ite_false, handled]
  rw [sync_guard, h]
  simp only [hg]
  rfl

end

/-! ## Templates in which nothing is asynchronous -/

/-- The expression is not an async expression and reads none of the names `b`. -/
def plain (b : Nat → Bool) (e : Expr V) : Bool := !e.hasAwait && !(e.reads.any b)

/-- No template content outside the content of boundaries with a `pending` snippet contains an async expression or
    depends on a script step; `b` are the names that do, in the component whose template it is
    (sec-async-script-steps). The scripts can have steps (async.ssr.sync-independent-step). -/
def T.asyncFree : T V → (Nat → Bool) → Bool
  | .nil, _ => true
  | .seq a b, bl => a.asyncFree bl && b.asyncFree bl
  | .text _, _ => true
  | .expr e, bl => plain bl e
  | .el _ none cs, bl => cs.asyncFree bl
  | .el _ (some a) cs, bl => plain bl a.2 && cs.asyncFree bl
  | .ifb e t f, bl => plain bl e && t.asyncFree bl && f.asyncFree bl
  | .each e x t, bl => plain bl e && t.asyncFree (upd bl x false)
  | .await e p x t, bl => plain bl e && p.asyncFree bl && t.asyncFree (upd bl x false)
  | .comp _ e ss t, bl => plain bl e && t.asyncFree (sets (steps ss))
  | .boundary _ x f hasP p cs, bl =>
    if hasP then p.asyncFree bl else cs.asyncFree bl && f.asyncFree (upd bl x false)

/-- The environment has values for the names that do not depend on a step. -/
def Settled (env : Env V) (b : Nat → Bool) : Prop := ∀ x, b x = false → (env x).isStep = false

theorem Settled.upd {env : Env V} {b : Nat → Bool} (h : Settled env b) (x : Nat) (v : V) :
    Settled (upd env x (.val v)) (Pkg08Async09.upd b x false) := by
  intro y hy
  unfold Pkg08Async09.upd at hy ⊢
  split
  · rfl
  · rename_i hne; rw [ite_eq_right hne] at hy; exact h y hy

theorem scope_settled (H : Host V) (s : Nat) (ss : List (Stmt V)) (ρ : Nat → V) :
    Settled (scope H s ss ρ) (sets (steps ss)) := by
  intro x hx
  simp [scope, hx, Fut.isStep]

theorem plain_await {b : Nat → Bool} {e : Expr V} (hp : plain b e = true) : e.hasAwait = false := by
  simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact hp.1

theorem plain_sync {env : Env V} {b : Nat → Bool} {e : Expr V} (hp : plain b e = true) (h : Settled env b) :
    isAsync env e = false := by
  simp only [plain, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hp
  simp only [isAsync, blocked, Bool.or_eq_false_iff, List.any_eq_false, hp.1, and_true]
  intro x hx
  have := h x (by simpa using hp.2 x hx)
  simp [this]

section
variable (H : Host V) (s : Nat) (tf : Option (V → Except V V)) {w : Option V}

/-- **No async content, no `await_invalid`** (async.ssr.sync-pending, async.ssr.sync-independent-step): when all
    async expressions of the templates and all content that depends on script steps are in the content of
    boundaries with a `pending` snippet, the rendering reaches none of them, whatever the scripts wait for. -/
theorem asyncFree_not_reaches : ∀ (t : T V) (b : Nat → Bool) (env : Env V), t.asyncFree b = true → Settled env b →
    ¬ Reaches H s tf w t env := by
  intro t
  induction t with
  | nil => intro b env _ _ h; cases h
  | text _ => intro b env _ _ h; cases h
  | seq a c iha ihc =>
    intro b env hf hs h
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    cases h with
    | seqL h => exact iha b env hf.1 hs h
    | seqR _ h => exact ihc b env hf.2 hs h
  | expr e =>
    intro b env hf hs h
    cases h with
    | expr h => rw [plain_sync hf hs] at h; cases h
  | el tag attr cs ih =>
    intro b env hf hs h
    cases h with
    | el h => exact ih b env hf hs h
    | attr h =>
      simp only [T.asyncFree, Bool.and_eq_true] at hf
      rw [plain_sync hf.1 hs] at h; cases h
    | elAttr _ _ h =>
      simp only [T.asyncFree, Bool.and_eq_true] at hf
      exact ih b env hf.2 hs h
  | ifb e t f iht ihf =>
    intro b env hf hs h
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    cases h with
    | ifE h => rw [plain_sync hf.1.1 hs] at h; cases h
    | ifT _ _ h => exact iht b env hf.1.2 hs h
    | ifF _ _ h => exact ihf b env hf.2 hs h
  | each e x t ih =>
    intro b env hf hs h
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    cases h with
    | eachE h => rw [plain_sync hf.1 hs] at h; cases h
    | item _ _ _ h => exact ih _ _ hf.2 (hs.upd x _) h
  | await e p x t ihp iht =>
    intro b env hf hs h
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    cases h with
    | awaitE h => rw [plain_sync hf.1.1 hs] at h; cases h
    | awaitP _ _ h => exact ihp b env hf.1.2 hs h
    | awaitT _ _ h => exact iht _ _ hf.2 (hs.upd x _) h
  | comp x e ss t ih =>
    intro b env hf hs h
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    cases h with
    | prop h => rw [plain_sync hf.1 hs] at h; cases h
    | comp _ _ _ h => exact ih _ _ hf.2 (scope_settled H s ss _) h
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro b env hf hs h
    cases h with
    | pending h => exact ihp b env (by simpa [T.asyncFree] using hf) hs h
    | content _ h =>
      simp only [T.asyncFree, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
      exact ihcs b env hf.1 hs h
    | caught _ _ h _ _ =>
      simp only [T.asyncFree, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
      exact ihcs b env hf.1 hs h
    | failed _ _ _ h =>
      simp only [T.asyncFree, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
      exact ihf _ _ hf.2 (hs.upd x _) h

theorem asyncFree_valid (t : T V) (b : Nat → Bool) (env : Env V) (hf : t.asyncFree b = true) (hs : Settled env b) :
    syncOut H s tf w t env ≠ .invalid :=
  fun h => asyncFree_not_reaches H s tf t b env hf hs ((invalid_iff H s tf t env).1 h)

end

/-! ## Script steps on which nothing depends -/

/-- The template without the script steps: every script ends before its first statement with a suspending `await`
    (sec-async-script-steps). -/
def T.cut : T V → T V
  | .seq a b => .seq a.cut b.cut
  | .el tag a cs => .el tag a cs.cut
  | .ifb e t f => .ifb e t.cut f.cut
  | .each e x t => .each e x t.cut
  | .await e p x t => .await e p.cut x t.cut
  | .comp x e ss t => .comp x e (before ss) t.cut
  | .boundary hasF x f hasP p cs => .boundary hasF x f.cut hasP p.cut cs.cut
  | t => t

/-- No script step throws before its first suspension: `await load(p)` does not, but `await f()` does if `f` throws
    (then this exception, and not `await_invalid`, is the outcome of the read, unless a boundary handles it). -/
def StepsStart (H : Host V) (s : Nat) : T V → Prop
  | .seq a b => StepsStart H s a ∧ StepsStart H s b
  | .el _ _ cs => StepsStart H s cs
  | .ifb _ t f => StepsStart H s t ∧ StepsStart H s f
  | .each _ _ t => StepsStart H s t
  | .await _ p _ t => StepsStart H s p ∧ StepsStart H s t
  | .comp _ _ ss t => (∀ ρ, (runStmts H s (steps ss) ρ).start.2 = none) ∧ StepsStart H s t
  | .boundary _ _ f hasP p cs => if hasP then StepsStart H s p else StepsStart H s cs ∧ StepsStart H s f
  | _ => True

theorem before_before (ss : List (Stmt V)) : before (before ss) = before ss := by
  unfold before
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i h; rw [List.takeWhile_cons, ite_eq_left h, ih]
    · rfl

theorem steps_before (ss : List (Stmt V)) : steps (before ss) = [] := by
  unfold before steps
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i h; rw [List.dropWhile_cons, ite_eq_left h, ih]
    · rfl

/-- Two environments with the same values for the names that do not depend on a step. -/
def Agree (b : Nat → Bool) (env env' : Env V) : Prop := ∀ x, b x = false → env x = env' x

theorem Agree.upd {b : Nat → Bool} {env env' : Env V} (h : Agree b env env') (x : Nat) (a : Fut V) :
    Agree (Pkg08Async09.upd b x false) (Pkg08Async09.upd env x a) (Pkg08Async09.upd env' x a) := by
  intro y hy
  unfold Pkg08Async09.upd at hy ⊢
  split
  · rfl
  · rename_i hne; rw [ite_eq_right hne] at hy; exact h y hy

theorem deps_agree {env env' : Env V} : ∀ (xs : List Nat) (ρ : Nat → V), (∀ x ∈ xs, env x = env' x) →
    deps env xs ρ = deps env' xs ρ
  | [], _, _ => rfl
  | x :: xs, ρ, h => by
    unfold deps
    rw [h x (by simp)]
    split
    · exact deps_agree xs _ fun y hy => h y (by simp [hy])
    · congr 1; funext v; exact deps_agree xs _ fun y hy => h y (by simp [hy])

theorem node_agree (H : Host V) (s : Nat) {b : Nat → Bool} {env env' : Env V} {e : Expr V} (hp : plain b e = true)
    (h : Agree b env env') (k : V → Proc V) : node H s env e k = node H s env' e k := by
  simp only [plain, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hp
  have hr : ∀ x ∈ e.reads, env x = env' x := fun x hx => h x (by simpa using hp.2 x hx)
  have h1 : exprC H s env e = exprC H s env' e := by unfold exprC; rw [deps_agree _ _ hr]
  have h2 : blocked env e = blocked env' e := by
    unfold blocked
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, hr x hx ▸ h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hr x hx).symm ▸ h⟩
  unfold node
  rw [h1, h2]

theorem sync_seqs_congr {w : Option V} {α : Type} (f g : α → Proc V) (h : ∀ a, ((f a).sync w).2 = ((g a).sync w).2) :
    ∀ l : List α, ((seqs (l.map f)).sync w).2 = ((seqs (l.map g)).sync w).2
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, seqs, sync_join, h a, sync_seqs_congr f g h l]

section
variable (H : Host V) (s : Nat) (tf : Option (V → Except V V)) {w : Option V}

theorem sync_node_congr {env : Env V} {b : Nat → Bool} {e : Expr V} (hp : plain b e = true) (hs : Settled env b)
    {k k' : V → Proc V} (h : ∀ v, ((k v).sync w).2 = ((k' v).sync w).2) :
    ((node H s env e k).sync w).2 = ((node H s env e k').sync w).2 := by
  have ha := plain_sync hp hs
  rcases sync_node H s k ha with ⟨v, hv, hk⟩ | ⟨r, hr, hk⟩
  · rw [hk, sync_node_val H s k' hv, h]
  · rcases sync_node H s k' ha with ⟨v, hv, _⟩ | ⟨r', hr', hk'⟩
    · have := hr.symm.trans hv.2; cases this
    · have := hr.symm.trans hr'; cases this; rw [hk, hk']

/-- **Script steps on which nothing depends** (async.ssr.sync-independent-step): when no template content depends on a
    script step or is asynchronous, a synchronous read ends as if the scripts ended before their first step: with
    the same HTML, or the same exception. -/
theorem cut_sync : ∀ (t : T V) (b : Nat → Bool) (env env' : Env V), t.asyncFree b = true → StepsStart H s t →
    Settled env b → Agree b env env' → syncOut H s tf w t env = syncOut H s tf w t.cut env' := by
  intro t
  induction t with
  | nil => intros; rfl
  | text _ => intros; rfl
  | seq a c iha ihc =>
    intro b env env' hf hst hs hag
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    have h1 := iha b env env' hf.1 hst.1 hs hag
    have h2 := ihc b env env' hf.2 hst.2 hs hag
    unfold syncOut at h1 h2 ⊢
    simp only [T.cut, den, sync_join, h1, h2]
  | expr e =>
    intro b env env' hf _ _ hag
    unfold syncOut
    simp only [T.cut, den]
    rw [node_agree H s hf hag]
  | el tag attr cs ih =>
    intro b env env' hf hst hs hag
    cases attr with
    | none =>
      have h1 := ih b env env' hf hst hs hag
      unfold syncOut at h1 ⊢
      simp only [T.cut, den, sync_join, h1]
    | some a =>
      simp only [T.asyncFree, Bool.and_eq_true] at hf
      have h1 := ih b env env' hf.2 hst hs hag
      unfold syncOut at h1 ⊢
      simp only [T.cut, den, sync_join, h1]
      rw [node_agree H s hf.1 hag]
  | ifb e t f iht ihf =>
    intro b env env' hf hst hs hag
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    unfold syncOut
    simp only [T.cut, den]
    rw [← node_agree H s hf.1.1 hag]
    refine sync_node_congr H s hf.1.1 hs fun v => ?_
    split
    · exact iht b env env' hf.1.2 hst.1 hs hag
    · exact ihf b env env' hf.2 hst.2 hs hag
  | each e x t ih =>
    intro b env env' hf hst hs hag
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    unfold syncOut
    simp only [T.cut, den]
    rw [← node_agree H s hf.1 hag]
    refine sync_node_congr H s hf.1 hs fun v => ?_
    split
    · exact sync_seqs_congr _ _ (fun u => ih _ _ _ hf.2 hst (hs.upd x u) (hag.upd x _)) _
    · rfl
  | await e p x t ihp iht =>
    intro b env env' hf hst hs hag
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    unfold syncOut
    simp only [T.cut, den]
    rw [operand_sync (plain_await hf.1.1), ← node_agree H s hf.1.1 hag]
    refine sync_node_congr H s hf.1.1 hs fun v => ?_
    split
    · exact ihp b env env' hf.1.2 hst.1 hs hag
    · exact iht _ _ _ hf.2 hst.2 (hs.upd x _) (hag.upd x _)
  | comp x e ss t ih =>
    intro b env env' hf hst hs hag
    simp only [T.asyncFree, Bool.and_eq_true] at hf
    unfold syncOut
    simp only [T.cut, den, before_before, steps_before]
    rw [← node_agree H s hf.1 hag]
    refine sync_node_congr H s hf.1 hs fun v => ?_
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (before_now H s ss (upd (fun _ => H.undef) x v))
    rw [sync_toProc _ hr, sync_toProc _ hr]
    cases r with
    | error _ => rfl
    | ok ρ =>
      have h1 := ih _ (scope H s ss ρ) (scope H s (before ss) ρ) hf.2 hst.2 (scope_settled H s ss ρ) (by
        intro y hy
        have : sets ([] : List (Stmt V)) y = false := rfl
        simp [scope, hy, steps_before, this])
      unfold syncOut at h1
      simp only [sync_join, sync_bg, hst.1 ρ, h1]
      rfl
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro b env env' hf hst hs hag
    unfold syncOut
    simp only [T.cut, den]
    cases hasP with
    | true =>
      simp only [T.asyncFree, StepsStart, ite_true] at hf hst ⊢
      exact ihp b env env' hf hst hs hag
    | false =>
      simp only [T.asyncFree, StepsStart, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf hst ⊢
      have h1 := ihcs b env env' hf.1 hst.1 hs hag
      unfold syncOut at h1
      unfold handled
      split
      · rw [sync_guard, sync_guard, h1]
        split
        · rfl
        · split
          · exact ihf _ _ _ hf.2 hst.2 (hs.upd x _) (hag.upd x _)
          · rfl
        · split
          · split
            · exact ihf _ _ _ hf.2 hst.2 (hs.upd x _) (hag.upd x _)
            · rfl
          · rfl
      · exact h1

/-- The names that wait for a script step in `env`. -/
def Env.steps (env : Env V) (x : Nat) : Bool := (env x).isStep

theorem Agree.upd_val {env env' : Env V} (h : Agree env.steps env env') (x : Nat) (v : V) :
    Agree (Env.steps (Pkg08Async09.upd env x (.val v))) (Pkg08Async09.upd env x (.val v))
      (Pkg08Async09.upd env' x (.val v)) := by
  have : Env.steps (Pkg08Async09.upd env x (.val v)) = Pkg08Async09.upd env.steps x false := by
    funext y; simp only [Env.steps, Pkg08Async09.upd]; split <;> rfl
  rw [this]
  exact h.upd x _

theorem sync_node_reached {env env' : Env V} (hag : Agree env.steps env env') {e : Expr V} {k k' : V → Proc V}
    (h : ∀ v, ((k v).sync w).2 ≠ .invalid → ((k v).sync w).2 = ((k' v).sync w).2)
    (hne : ((node H s env e k).sync w).2 ≠ .invalid) :
    ((node H s env e k).sync w).2 = ((node H s env' e k').sync w).2 := by
  have ha : isAsync env e = false := by
    cases h' : isAsync env e with
    | false => rfl
    | true => exact absurd (sync_node_async H s k h') hne
  have hp : plain env.steps e = true := by
    simp only [isAsync, blocked, Bool.or_eq_false_iff] at ha
    simp only [plain, ha.2, Bool.not_false, Bool.true_and, Bool.not_eq_true']
    exact ha.1
  rw [← node_agree H s hp hag k']
  rcases sync_node H s k ha with ⟨v, hv, hk⟩ | ⟨r, hr, hk⟩
  · rw [hk] at hne ⊢
    rw [sync_node_val H s k' hv]
    exact h v hne
  · rcases sync_node H s k' ha with ⟨v, hv, _⟩ | ⟨r', hr', hk'⟩
    · have := hr.symm.trans hv.2; cases this
    · have := hr.symm.trans hr'; cases this; rw [hk, hk']

theorem sync_join_reached (sh : Shape) {a a' b b' : Proc V} (ha : (a.sync w).2 ≠ .invalid → (a.sync w).2 = (a'.sync w).2)
    (hb : (b.sync w).2 ≠ .invalid → (b.sync w).2 = (b'.sync w).2) (hne : ((Proc.join sh a b).sync w).2 ≠ .invalid) :
    ((Proc.join sh a b).sync w).2 = ((Proc.join sh a' b').sync w).2 := by
  rw [sync_join] at hne ⊢
  rw [sync_join]
  cases hx : (a.sync w).2 with
  | invalid => rw [hx] at hne; exact absurd rfl hne
  | threw e => rw [← ha (by rw [hx]; nofun), hx]
  | ok x =>
    rw [← ha (by rw [hx]; nofun), hx]
    rw [hx] at hne
    cases hy : (b.sync w).2 with
    | invalid => rw [hy] at hne; exact absurd rfl hne
    | threw e => rw [← hb (by rw [hy]; nofun), hy]
    | ok y => rw [← hb (by rw [hy]; nofun), hy]

theorem sync_seqs_reached {α : Type} (f g : α → Proc V) (h : ∀ a, ((f a).sync w).2 ≠ .invalid → ((f a).sync w).2 = ((g a).sync w).2) :
    ∀ l : List α, ((seqs (l.map f)).sync w).2 ≠ .invalid → ((seqs (l.map g)).sync w).2 = ((seqs (l.map f)).sync w).2
  | [], _ => rfl
  | a :: l, hne => by
    simp only [List.map_cons, seqs] at hne ⊢
    exact (sync_join_reached .seq (h a) (fun h' => (sync_seqs_reached f g h l h').symm) hne).symm

/-- A rendering that reaches no content for which it would have to wait is the same whatever handles that error. -/
theorem strict_sync (p : Proc V) (h : (p.sync none).2 ≠ .invalid) (w : Option V) : p.sync w = p.sync none := by
  induction p with
  | done _ => rfl
  | fail _ => rfl
  | await _ _ _ => rfl
  | act a k ih => simp only [Proc.sync] at h ⊢; rw [ih h]
  | asyn _ _ => rfl
  | bg _ => rfl
  | join sh a b iha ihb =>
    simp only [Proc.sync] at h ⊢
    rcases ha : a.sync none with ⟨l, o⟩
    rw [ha] at h iha
    cases o with
    | invalid => exact absurd rfl h
    | threw e => rw [iha (by nofun)]
    | ok x =>
      rw [iha (by nofun)]
      rcases hb : b.sync none with ⟨l', o'⟩
      rw [hb] at h ihb
      cases o' with
      | invalid => exact absurd rfl h
      | ok y => simp only; rw [ihb (by nofun)]
      | threw e => simp only; rw [ihb (by nofun)]
  | guard a k iha ihk =>
    simp only [Proc.sync] at h ⊢
    rcases ha : a.sync none with ⟨l, o⟩
    rw [ha] at h iha
    cases o with
    | invalid => exact absurd rfl h
    | ok x => rw [iha (by nofun)]
    | threw e => rw [iha (by nofun)]; simp only at h ⊢; rw [ihk e h]

/-- **Script steps on which nothing that is rendered depends** (async.ssr.sync-independent-step): whatever the templates contain, when
    the rendering reaches no async content and no content that depends on a script step, also none for which a boundary would handle
    the error (`w = none`, `invalid_iff`), it ends as if the scripts ended before their first step. Content that depends on a step in a branch that is not
    rendered changes nothing. -/
theorem cut_sync_reached : ∀ (t : T V) (env env' : Env V), StepsStart H s t → Agree env.steps env env' →
    syncOut H s tf none t env ≠ .invalid → syncOut H s tf none t env = syncOut H s tf none t.cut env' := by
  intro t
  induction t with
  | nil => intros; rfl
  | text _ => intros; rfl
  | seq a c iha ihc =>
    intro env env' hst hag hne
    exact sync_join_reached .seq (iha env env' hst.1 hag) (ihc env env' hst.2 hag) hne
  | expr e =>
    intro env env' _ hag hne
    exact sync_node_reached H s hag (fun _ _ => rfl) hne
  | el tag attr cs ih =>
    intro env env' hst hag hne
    cases attr with
    | none => exact sync_join_reached _ (fun _ => rfl) (ih env env' hst hag) hne
    | some a => exact sync_join_reached _ (sync_node_reached H s hag fun _ _ => rfl) (ih env env' hst hag) hne
  | ifb e t f iht ihf =>
    intro env env' hst hag hne
    refine sync_node_reached H s hag (fun v hv => ?_) hne
    split at hv
    · rename_i h; simp only [h, ite_true]; exact iht env env' hst.1 hag hv
    · rename_i h; simp only [h, Bool.false_eq_true, ite_false]; exact ihf env env' hst.2 hag hv
  | each e x t ih =>
    intro env env' hst hag hne
    refine sync_node_reached H s hag (fun v hv => ?_) hne
    cases hi : H.items v with
    | error r => rfl
    | ok vs =>
      rw [hi] at hv
      exact (sync_seqs_reached _ _ (fun u hu => ih _ _ hst (hag.upd_val x u) hu) vs hv).symm
  | await e p x t ihp iht =>
    intro env env' hst hag hne
    refine sync_node_reached H s hag (fun v hv => ?_) hne
    split at hv
    · rename_i h; simp only [h, ite_true]; exact ihp env env' hst.1 hag hv
    · rename_i h; simp only [h, Bool.false_eq_true, ite_false]; exact iht _ _ hst.2 (hag.upd_val x v) hv
  | comp x e ss t ih =>
    intro env env' hst hag hne
    refine sync_node_reached H s hag (fun v hv => ?_) hne
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (before_now H s ss (upd (fun _ => H.undef) x v))
    rw [before_before, steps_before, sync_toProc _ hr, sync_toProc _ hr]
    rw [sync_toProc _ hr] at hv
    cases r with
    | error _ => rfl
    | ok ρ =>
      refine sync_join_reached .seq (fun _ => ?_) (ih (scope H s ss ρ) (scope H s (before ss) ρ) hst.2 ?_) hv
      · rw [sync_bg, sync_bg, hst.1 ρ]; rfl
      · intro y hy
        have h0 : sets ([] : List (Stmt V)) y = false := rfl
        cases hs : sets (steps ss) y with
        | true => simp [Env.steps, scope, hs, Fut.isStep] at hy
        | false => simp [scope, hs, steps_before, h0]
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro env env' hst hag hne
    unfold syncOut at hne ⊢
    simp only [T.cut, den] at hne ⊢
    cases hasP with
    | true =>
      simp only [StepsStart, ite_true] at hst hne ⊢
      exact ihp env env' hst hag hne
    | false =>
      simp only [StepsStart, Bool.false_eq_true, ite_false] at hst hne ⊢
      have h1 := ihcs env env' hst.1 hag
      unfold syncOut at h1
      cases hasF with
      | false => exact h1 hne
      | true =>
        cases tf with
        | none => exact h1 hne
        | some g =>
          simp only [handled, sync_guard] at hne ⊢
          cases hx : ((den H s (some g) cs env).sync none).2 with
          | invalid => rw [hx] at hne; exact absurd rfl hne
          | ok y => rw [← h1 (by rw [hx]; nofun), hx]
          | threw e =>
            rw [← h1 (by rw [hx]; nofun), hx]
            rw [hx] at hne
            simp only at hne ⊢
            cases hg : g e with
            | error _ => rfl
            | ok v =>
              rw [hg] at hne
              exact ihf _ _ hst.2 (hag.upd_val x v) hne

end

/-! ## Reads that succeed -/

/-- No function of the program throws, and every value has a text and elements. -/
structure Host.Total (H : Host V) : Prop where
  op : ∀ f u v, ∃ w, H.op f u v = .ok w
  text : ∀ v, ∃ t, H.text v = .ok t
  items : ∀ v, ∃ vs, H.items v = .ok vs

/-- The expression calls no function that the server does not have. -/
def Expr.quiet : Expr V → Bool
  | .op _ a b => a.quiet && b.quiet
  | .cond c a b => c.quiet && a.quiet && b.quiet
  | .say a => a.quiet
  | .await a => a.quiet
  | .run a => a.quiet
  | .call f => !f.unavailable
  | _ => true

/-- No expression that can be evaluated during the render calls a function that the server does not have. -/
def T.quiet : T V → Bool
  | .seq a b => a.quiet && b.quiet
  | .expr e => e.quiet
  | .el _ none cs => cs.quiet
  | .el _ (some a) cs => a.2.quiet && cs.quiet
  | .ifb e t f => e.quiet && t.quiet && f.quiet
  | .each e _ t => e.quiet && t.quiet
  | .await e p _ t => e.quiet && p.quiet && t.quiet
  | .comp _ e ss t => e.quiet && ss.all (·.2.quiet) && t.quiet
  | .boundary _ _ _ hasP p cs => if hasP then p.quiet else cs.quiet
  | _ => true

/-- No script outside the content of boundaries with a `pending` snippet has a step. -/
def T.noSteps : T V → Bool
  | .seq a b => a.noSteps && b.noSteps
  | .el _ _ cs => cs.noSteps
  | .ifb _ t f => t.noSteps && f.noSteps
  | .each _ _ t => t.noSteps
  | .await _ p _ t => p.noSteps && t.noSteps
  | .comp _ _ ss t => (steps ss).isEmpty && t.noSteps
  | .boundary _ _ _ hasP p cs => if hasP then p.noSteps else cs.noSteps
  | _ => true

/-- The computation does not throw before it first waits. -/
inductive Tame : Comp V A → Prop where
  | ret (a) : Tame (.ret a)
  | await (p k) : Tame (.await p k)
  | act (a) {k} (h : Tame k) : Tame (.act a k)

theorem Tame.bind {c : Comp V A} {f : A → Comp V B} (h : Tame c) (hf : ∀ a, Tame (f a)) : Tame (c.bind f) := by
  induction h with
  | ret a => exact hf a
  | await p k => exact .await _ _
  | act a _ ih => exact .act a ih

theorem Tame.detach (v : B) (c : Comp V A) : Tame (c.detach v) := by
  induction c with
  | act a k ih => exact .act a ih
  | _ => exact .ret v

theorem Tame.start {c : Comp V A} (h : Tame c) : c.start.2 = none := by
  induction h with
  | ret a => rfl
  | await p k => rfl
  | act a _ ih => exact ih

theorem Tame.now {c : Comp V A} (h : Tame c) (hn : c.now.isSome = true) : ∃ a, c.now = some (.ok a) := by
  induction h with
  | ret a => exact ⟨a, rfl⟩
  | await p k => cases hn
  | act a _ ih => exact ih hn

theorem evalE_tame {H : Host V} (hH : H.Total) (s : Nat) (ρ : Nat → V) : ∀ e : Expr V, e.quiet = true →
    Tame (evalE H s ρ e)
  | .lit v, _ => .ret v
  | .var _, _ => .ret _
  | .op f a b, h => by
    simp only [Expr.quiet, Bool.and_eq_true] at h
    refine (evalE_tame hH s ρ a h.1).bind fun u => (evalE_tame hH s ρ b h.2).bind fun v => ?_
    obtain ⟨w, hw⟩ := hH.op f u v
    rw [hw]; exact .ret w
  | .cond c a b, h => by
    simp only [Expr.quiet, Bool.and_eq_true] at h
    refine (evalE_tame hH s ρ c h.1.1).bind fun u => ?_
    split
    · exact evalE_tame hH s ρ a h.1.2
    · exact evalE_tame hH s ρ b h.2
  | .say a, h => (evalE_tame hH s ρ a h).bind fun v => .act _ (.ret v)
  | .load p, _ => .act _ (.ret _)
  | .await a, h => (evalE_tame hH s ρ a h).bind fun v => .await _ _
  | .call f, h => by
    cases f with
    | getAbortSignal => exact .act _ (.ret _)
    | flushSync => exact .ret _
    | fork => cases h
    | mount => cases h
    | hydrate => cases h
    | unmount => cases h
  | .pending, _ => .ret _
  | .run a, _ => .detach _ _

theorem runStmts_tame {H : Host V} (hH : H.Total) (s : Nat) : ∀ (ss : List (Stmt V)) (ρ : Nat → V),
    (∀ st ∈ ss, st.2.quiet = true) → Tame (runStmts H s ss ρ)
  | [], ρ, _ => .ret ρ
  | st :: ss, ρ, h => (evalE_tame hH s ρ st.2 (h st (by simp))).bind fun v =>
      runStmts_tame hH s ss _ fun st' h' => h st' (by simp [h'])

/-- The content is complete without waiting and without an exception, with the HTML `h`. With `w`, scripts can wait. -/
inductive Calm (w : Bool) : Proc V → Html → Prop where
  | done (h) : Calm w (.done h) h
  | act (a) {k h} (hk : Calm w k h) : Calm w (.act a k) h
  | join (s) {a b x y} (ha : Calm w a x) (hb : Calm w b y) : Calm w (.join s a b) (s.apply x y)
  | guard {a x} (k) (ha : Calm w a x) : Calm w (.guard a k) x
  | bg {c ρ} (h : c.now = some (.ok ρ)) : Calm w (.bg c) []
  | wait {c} (hw : w = true) (h : c.start.2 = none) : Calm w (.bg c) []

theorem Calm.sync {w : Bool} {p : Proc V} {h : Html} (hc : Calm w p h) (e : Option V) : (p.sync e).2 = .ok h := by
  induction hc with
  | done h => rfl
  | act a _ ih => exact ih
  | join s _ _ iha ihb => rw [sync_join, iha, ihb]
  | guard k _ ih => rw [sync_guard, ih]
  | bg h => rw [sync_bg, start_now h]
  | wait _ h => rw [sync_bg, h]

theorem adv_now {c : Comp V A} {a : A} (H : Host V) (σ : Store V) (h : c.now = some (.ok a)) :
    (c.adv H σ).1 = .ret a := by
  induction c with
  | ret b => cases h; rfl
  | throw e => cases h
  | await p k _ => cases h
  | act b c ih => exact ih h

/-- Without scripts that wait, the awaited render is complete at once, with the same HTML. -/
theorem Calm.adv {p : Proc V} {h : Html} (H : Host V) (σ : Store V) (hc : Calm false p h) :
    (p.adv H σ).1 = .done h := by
  induction hc with
  | done h => rfl
  | act a _ ih => exact ih
  | join s _ _ iha ihb => simp only [Proc.adv, iha, ihb, joined]
  | @guard a x k _ ih =>
    rw [Proc.adv]
    rcases ha : a.adv H σ with ⟨a', l⟩
    rw [ha] at ih
    cases ih
    rfl
  | bg h => simp only [Proc.adv, adv_now H σ h]
  | wait hw _ => cases hw

theorem Calm.toProc {w : Bool} {c : Comp V A} {a : A} {k : A → Proc V} {h : Html} (hc : c.now = some (.ok a))
    (hk : Calm w (k a) h) : Calm w (c.toProc k) h := by
  induction c with
  | ret b => cases hc; exact hk
  | throw e => cases hc
  | await p k _ => cases hc
  | act b c ih => exact .act b (ih hc)

theorem Calm.node {H : Host V} (hH : H.Total) {s : Nat} {w : Bool} {env : Env V} {e : Expr V} (k : V → Proc V)
    (hq : e.quiet = true) (ha : isAsync env e = false) (hk : ∀ v, ∃ h, Calm w (k v) h) :
    ∃ h, Calm w (node H s env e k) h := by
  have hn := ha
  simp only [isAsync, Bool.or_eq_false_iff] at hn
  obtain ⟨ρ, hρ⟩ := deps_now env e.reads (fun _ => H.undef) hn.1
  obtain ⟨v, hv⟩ := (evalE_tame hH s ρ e hq).now (evalE_now H s ρ e hn.2)
  obtain ⟨h, hh⟩ := hk v
  refine ⟨h, ?_⟩
  rw [Pkg08Async09.node, ite_eq_right (by simp [hn.1]), ite_eq_right (by simp [hn.2])]
  refine Calm.toProc (a := v) ?_ hh
  rw [exprC, now_bind, hρ]
  exact hv

theorem Calm.textP {H : Host V} (hH : H.Total) {w : Bool} (v : V) : ∃ h, Calm w (textP H v) h := by
  obtain ⟨t, ht⟩ := hH.text v
  exact ⟨_, by rw [Pkg08Async09.textP, ht]; exact .done _⟩

theorem Calm.seqs {w : Bool} : ∀ ps : List (Proc V), (∀ p ∈ ps, ∃ h, Calm w p h) → ∃ h, Calm w (seqs ps) h
  | [], _ => ⟨_, .done _⟩
  | p :: ps, h => by
    obtain ⟨x, hx⟩ := h p (by simp)
    obtain ⟨y, hy⟩ := Calm.seqs ps fun q hq => h q (by simp [hq])
    exact ⟨_, .join _ hx hy⟩

/-- **Reading succeeds** (async.ssr.sync-pending, async.ssr.sync-independent-step): when nothing outside the content of
    boundaries with a `pending` snippet is asynchronous except scripts, and the program does not throw, the rendering is
    complete without waiting. -/
theorem quiet_calm {H : Host V} (hH : H.Total) (s : Nat) (tf : Option (V → Except V V)) (w : Bool) :
    ∀ (t : T V) (b : Nat → Bool) (env : Env V), t.asyncFree b = true → t.quiet = true → (w = true ∨ t.noSteps = true) →
      Settled env b → ∃ h, Calm w (den H s tf t env) h := by
  intro t
  induction t with
  | nil => intros; exact ⟨_, .done _⟩
  | text _ => intros; exact ⟨_, .done _⟩
  | seq a c iha ihc =>
    intro b env hf hq hw hs
    simp only [T.asyncFree, T.quiet, T.noSteps, Bool.and_eq_true] at hf hq hw
    obtain ⟨x, hx⟩ := iha b env hf.1 hq.1 (hw.imp_right (·.1)) hs
    obtain ⟨y, hy⟩ := ihc b env hf.2 hq.2 (hw.imp_right (·.2)) hs
    exact ⟨_, .join _ hx hy⟩
  | expr e =>
    intro b env hf hq _ hs
    exact Calm.node hH _ hq (plain_sync hf hs) fun v => Calm.textP hH v
  | el tag attr cs ih =>
    intro b env hf hq hw hs
    cases attr with
    | none =>
      obtain ⟨y, hy⟩ := ih b env hf hq hw hs
      exact ⟨_, .join _ (.done _) hy⟩
    | some a =>
      simp only [T.asyncFree, T.quiet, Bool.and_eq_true] at hf hq
      obtain ⟨x, hx⟩ := Calm.node (w := w) hH (s := s) (Pkg08Async09.textP H) hq.1 (plain_sync hf.1 hs) fun v => Calm.textP hH v
      obtain ⟨y, hy⟩ := ih b env hf.2 hq.2 hw hs
      exact ⟨_, .join _ hx hy⟩
  | ifb e t f iht ihf =>
    intro b env hf hq hw hs
    simp only [T.asyncFree, T.quiet, T.noSteps, Bool.and_eq_true] at hf hq hw
    refine Calm.node hH _ hq.1.1 (plain_sync hf.1.1 hs) fun v => ?_
    split
    · exact iht b env hf.1.2 hq.1.2 (hw.imp_right (·.1)) hs
    · exact ihf b env hf.2 hq.2 (hw.imp_right (·.2)) hs
  | each e x t ih =>
    intro b env hf hq hw hs
    simp only [T.asyncFree, T.quiet, Bool.and_eq_true] at hf hq
    refine Calm.node hH _ hq.1 (plain_sync hf.1 hs) fun v => ?_
    obtain ⟨vs, hvs⟩ := hH.items v
    rw [hvs]
    refine Calm.seqs _ fun p hp => ?_
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hp
    exact ih _ _ hf.2 hq.2 hw (hs.upd x u)
  | await e p x t ihp iht =>
    intro b env hf hq hw hs
    simp only [T.asyncFree, T.quiet, T.noSteps, Bool.and_eq_true] at hf hq hw
    unfold den
    rw [operand_sync (plain_await hf.1.1)]
    refine Calm.node hH _ hq.1.1 (plain_sync hf.1.1 hs) fun v => ?_
    split
    · exact ihp b env hf.1.2 hq.1.2 (hw.imp_right (·.1)) hs
    · exact iht _ _ hf.2 hq.2 (hw.imp_right (·.2)) (hs.upd x v)
  | comp x e ss t ih =>
    intro b env hf hq hw hs
    simp only [T.asyncFree, T.quiet, T.noSteps, Bool.and_eq_true, List.all_eq_true] at hf hq hw
    refine Calm.node hH _ hq.1.1 (plain_sync hf.1 hs) fun v => ?_
    obtain ⟨ρ, hρ⟩ := (runStmts_tame hH s (before ss) (upd (fun _ => H.undef) x v) fun st h =>
      hq.1.2 st (List.takeWhile_sublist _ |>.subset h)).now (before_now H s ss _)
    obtain ⟨y, hy⟩ := ih _ (scope H s ss ρ) hf.2 hq.2 (hw.imp_right (·.2)) (scope_settled H s ss ρ)
    refine ⟨_, Calm.toProc hρ (.join .seq (x := []) ?_ hy)⟩
    rcases hw with hw | hw
    · exact .wait hw (runStmts_tame hH s (steps ss) ρ fun st h =>
        hq.1.2 st (List.dropWhile_sublist _ |>.subset h)).start
    · rw [List.isEmpty_iff.1 hw.1]; exact .bg (ρ := ρ) rfl
  | boundary hasF x f hasP p cs ihf ihp ihcs =>
    intro b env hf hq hw hs
    unfold den
    cases hasP with
    | true =>
      simp only [T.asyncFree, T.quiet, T.noSteps, ite_true] at hf hq hw ⊢
      exact ihp b env hf hq hw hs
    | false =>
      simp only [T.asyncFree, T.quiet, T.noSteps, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf hq hw ⊢
      obtain ⟨y, hy⟩ := ihcs b env hf.1 hq hw hs
      unfold handled
      split
      · exact ⟨_, .guard _ hy⟩
      · exact ⟨_, hy⟩

end SvelteSSR.Pkg08Async09
