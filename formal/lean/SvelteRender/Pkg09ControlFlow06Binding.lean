/-
  Annex D.6 (SvelteRender): the steps of a compiled pattern (`exec`, server rendering) compute
  BindingInitialization of the pattern (`bindP`), with the same exceptions (`server_bind_eq`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06

namespace SvelteRender.Pkg09ControlFlow06

set_option linter.unusedSectionVars false

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## Results of sequences -/

theorem bind_eq {α β : Type} (p : Prog α) (f : α → Prog β) : p >>= f = Prog.bind p f := rfl

/-- The result of a sequence (sec-algorithm-completions). -/
theorem out_bind {α β : Type} (A : Answers) (f : α → Prog β) : ∀ p : Prog α,
    out A (p >>= f) = (out A p).bind (fun a => out A (f a))
  | .ret _ => rfl
  | .throw _ => rfl
  | .ask q k => by
    simp only [bind_eq, Prog.bind, out]
    cases A q with
    | error e => rfl
    | ok v => exact out_bind A f (k v)
  | .note i k => by simp only [bind_eq, Prog.bind, out]; exact out_bind A f k

theorem out_pure {α : Type} (A : Answers) (a : α) : out A (pure a : Prog α) = .ok a := rfl
theorem out_ret {α : Type} (A : Answers) (a : α) : out A (.ret a) = .ok a := rfl
theorem out_throw {α : Type} (A : Answers) (e : Val) : out A (.throw e : Prog α) = .error e := rfl
theorem out_askQ (A : Answers) (q : Q) : out A (askQ q) = A q := by
  simp only [askQ, out]; cases A q <;> rfl

theorem ebind_ok {α β : Type} (a : α) (f : α → Except Val β) : (Except.ok a : Except Val α).bind f = f a := rfl
theorem ebind_error {α β : Type} (e : Val) (f : α → Except Val β) :
    (Except.error e : Except Val α).bind f = .error e := rfl

theorem ebind_congr {α β : Type} {x y : Except Val α} {f g : α → Except Val β} (h : x = y)
    (hf : ∀ a, f a = g a) : x.bind f = y.bind g := by
  subst h; cases x with
  | error e => rfl
  | ok a => exact hf a

theorem ebind_assoc {α β γ : Type} (x : Except Val α) (f : α → Except Val β) (g : β → Except Val γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by cases x <;> rfl

/-! ## Expressions do not see the steps -/

/-- Two answers that agree on every question about the heap (sec-annex-d-render-javascript). -/
structure SameHeap (B A : Answers) : Prop where
  get : ∀ a k, B (.get a k) = A (.get a k)
  own : ∀ a, B (.own a) = A (.own a)

section
variable {A B : Answers} (h : SameHeap B A)
include h

theorem getP_same (v : Val) (k : PKey) : out B (getP v k) = out A (getP v k) := by
  cases v <;> simp only [getP, out_throw, out_ret, out_askQ, h.get]

theorem ownP_same (v : Val) : out B (ownP v) = out A (ownP v) := by
  cases v <;> simp only [ownP, out_ret, out_askQ, h.own]

theorem listP_same (v : Val) : out B (listP v) = out A (listP v) := by
  simp only [listP, out_bind]
  refine ebind_congr (ownP_same h v) fun c => ?_
  cases iterate c <;> rfl

omit h in
theorem binop_same (op : String) (a b : Val) : out B (binop op a b) = out A (binop op a b) := by
  unfold binop
  repeat' split
  all_goals rfl

omit h in
theorem collectP_same {α : Type} (f : α → Prog (Option String))
    (hf : ∀ a, out B (f a) = out A (f a)) : ∀ l, out B (collectP f l) = out A (collectP f l)
  | [] => rfl
  | a :: l => by
    simp only [collectP, out_bind, out_pure]
    exact ebind_congr (hf a) fun s => ebind_congr (collectP_same f hf l) fun ss => rfl

theorem jsonP_same : ∀ n v, out B (jsonP n v) = out A (jsonP n v)
  | 0, _ => rfl
  | n + 1, v => by
    simp only [jsonP, out_bind]
    refine ebind_congr (ownP_same h v) fun c => ?_
    cases c <;> simp only [out_pure, out_bind]
    · refine ebind_congr (collectP_same _ (fun e => ?_) _) fun ss => rfl
      simp only [out_bind, out_pure]
      exact ebind_congr (jsonP_same n e.2) fun s => rfl
    · refine ebind_congr (collectP_same _ (fun e => ?_) _) fun ss => rfl
      simp only [out_bind, out_pure]
      exact ebind_congr (jsonP_same n e) fun s => rfl

variable {look look' : String → Prog Val} (hl : ∀ x, out B (look x) = out A (look' x))
include hl

mutual
/-- The value of an expression depends only on the values of its identifiers and on the heap
    (sec-algorithm-runtime-semantics). -/
theorem evalE_same : ∀ e : TE, out B (evalE look e) = out A (evalE look' e)
  | .lit v => rfl
  | .var x => by simp only [evalE]; exact hl x
  | .arr es => by
    simp only [evalE, out_bind, out_pure]
    exact ebind_congr (evalL_same es) fun _ => rfl
  | .obj kvs => by
    simp only [evalE, out_bind, out_pure]
    exact ebind_congr (evalPs_same kvs) fun _ => rfl
  | .mem e k opt => by
    simp only [evalE, out_bind]
    refine ebind_congr (evalE_same e) fun v => ?_
    split
    · rfl
    · exact getP_same h v _
  | .idx e i => by
    simp only [evalE, out_bind]
    exact ebind_congr (evalE_same e) fun v => ebind_congr (evalE_same i) fun k => getP_same h v _
  | .un op e => by
    simp only [evalE, out_bind]
    refine ebind_congr (evalE_same e) fun v => ?_
    split
    · rfl
    · split <;> rfl
  | .bin op a b => by
    simp only [evalE, out_bind]
    refine ebind_congr (evalE_same a) fun x => ?_
    split
    · split
      · exact evalE_same b
      · rfl
    · split
      · split
        · rfl
        · exact evalE_same b
      · split
        · split
          · exact evalE_same b
          · rfl
        · simp only [out_bind]
          exact ebind_congr (evalE_same b) fun y => binop_same op x y
  | .cond c a b => by
    simp only [evalE, out_bind]
    refine ebind_congr (evalE_same c) fun x => ?_
    split
    · exact evalE_same a
    · exact evalE_same b
  | .call f args => by
    simp only [evalE, out_bind]
    refine ebind_congr (evalL_same args) fun vs => ?_
    split
    · simp only [out_bind, out_pure]
      exact ebind_congr (jsonP_same h _ _) fun _ => rfl
    · rfl
theorem evalL_same : ∀ es : List TE, out B (evalL look es) = out A (evalL look' es)
  | [] => rfl
  | e :: es => by
    simp only [evalL, out_bind, out_pure]
    exact ebind_congr (evalE_same e) fun v => ebind_congr (evalL_same es) fun vs => rfl
theorem evalPs_same : ∀ es : List (String × TE), out B (evalPs look es) = out A (evalPs look' es)
  | [] => rfl
  | (k, e) :: es => by
    simp only [evalPs, out_bind, out_pure]
    exact ebind_congr (evalE_same e) fun v => ebind_congr (evalPs_same es) fun vs => rfl
end
end

/-! ## The steps of a pattern perform its BindingInitialization -/

/-- The steps of the identifiers have values (each.context-pattern). -/
def EnvOk (env : Names) (vs : List Val) : Prop := ∀ e ∈ env, e.2 < vs.length

theorem EnvOk.mono {env : Names} {vs ws : List Val} (h : EnvOk env vs) : EnvOk env (vs ++ ws) :=
  fun e he => by have := h e he; simp only [List.length_append]; omega

theorem valuesOf_append {env : Names} {vs ws : List Val} (h : EnvOk env vs) :
    valuesOf env (vs ++ ws) = valuesOf env vs := by
  simp only [valuesOf]
  apply List.map_congr_left
  intro e he
  rw [List.getElem?_append_left (h e he)]

theorem lookup_valuesOf (vs : List Val) (x : String) : ∀ env : Names,
    (valuesOf env vs).lookup x = (env.lookup x).map (fun j => vs[j]?.getD .undef)
  | [] => rfl
  | (y, j) :: env => by
    simp only [valuesOf, List.map_cons, List.lookup_cons]
    cases x == y with
    | true => rfl
    | false => exact lookup_valuesOf vs x env

theorem lookup_mem {β : Type} {x : String} {j : β} : ∀ {env : List (String × β)},
    env.lookup x = some j → (x, j) ∈ env
  | [], h => by simp at h
  | (y, i) :: env, h => by
    simp only [List.lookup_cons] at h
    cases hxy : x == y with
    | true => rw [hxy] at h; simp only [Option.some.injEq] at h; subst h; rw [beq_iff_eq] at hxy; subst hxy; simp
    | false => rw [hxy] at h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem withSlots_heap (A : Answers) (vs : List Val) : SameHeap (withSlots A vs) A :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- An identifier has the same value in an expression of a step and in BindingInitialization
    (each.context-pattern, each.context-pattern.tdz). -/
theorem look_same (A : Answers) (all : List String) {env : Names} {vs : List Val} (h : EnvOk env vs)
    (x : String) : out (withSlots A vs) (lookN all env x) = out A (lookE all (valuesOf env vs) x) := by
  simp only [lookN, lookE, lookup_valuesOf]
  cases hx : env.lookup x with
  | none =>
    simp only [Option.map_none]
    split <;> simp only [out_askQ, withSlots]
  | some j =>
    have hj := h _ (lookup_mem hx)
    simp only [Option.map_some, out_askQ, withSlots, out_ret, List.getElem?_eq_getElem hj, Option.getD_some]

theorem exec_append (A : Answers) (all : List String) : ∀ (c d : Code) (vs : List Val),
    exec A all (c ++ d) vs = (exec A all c vs).bind (exec A all d)
  | [], _, _ => rfl
  | ins :: c, d, vs => by
    simp only [List.cons_append, exec]
    cases out (withSlots A vs) (ins.prog all vs.length) with
    | error e => rfl
    | ok v => exact exec_append A all c d _

theorem exec_one (A : Answers) (all : List String) (ins : Instr) (vs : List Val) :
    exec A all [ins] vs = (out (withSlots A vs) (ins.prog all vs.length)).map (fun v => vs ++ [v]) := by
  simp only [exec]; cases out (withSlots A vs) (ins.prog all vs.length) <;> rfl

/-- What the steps `d`, run after steps with the values `vs`, have to do with the result `m` of the
    binding of a part of a pattern: they throw the same exception, or give the values of the
    identifiers `env'` (each.context-pattern). -/
def Runs (A : Answers) (all : List String) (d : Code) (vs : List Val) (m : Except Val Env)
    (env' : Names) : Prop :=
  match m with
  | .error e => exec A all d vs = .error e
  | .ok E => ∃ ws, exec A all d vs = .ok (vs ++ ws) ∧ ws.length = d.length ∧
      EnvOk env' (vs ++ ws) ∧ E = valuesOf env' (vs ++ ws)

/-- One step, then others. -/
theorem Runs.cons {A : Answers} {all : List String} {ins : Instr} {d : Code} {vs : List Val}
    {m : Except Val Env} {env' : Names} {f : Val → Except Val Env}
    (hm : m = (out (withSlots A vs) (ins.prog all vs.length)).bind f)
    (h : ∀ v, out (withSlots A vs) (ins.prog all vs.length) = .ok v →
      Runs A all d (vs ++ [v]) (f v) env') : Runs A all (ins :: d) vs m env' := by
  subst hm
  cases hv : out (withSlots A vs) (ins.prog all vs.length) with
  | error e => simp only [ebind_error, Runs, exec, hv]
  | ok v =>
    have := h v hv
    simp only [ebind_ok, Runs] at this ⊢
    cases hf : f v with
    | error e => simp only [hf] at this; simp only [exec, hv, this]
    | ok E =>
      simp only [hf] at this
      obtain ⟨ws, h1, h2, h3, h4⟩ := this
      refine ⟨v :: ws, ?_, by simp [h2], by simpa using h3, by simpa using h4⟩
      simp only [exec, hv, h1, List.append_assoc, List.singleton_append]

/-- Steps, then others. -/
theorem Runs.append {A : Answers} {all : List String} {d1 d2 : Code} {vs : List Val}
    {m m' : Except Val Env} {env1 env' : Names} {f : Env → Except Val Env} (h1 : Runs A all d1 vs m env1)
    (hm : m' = m.bind f)
    (h : ∀ ws, ws.length = d1.length → EnvOk env1 (vs ++ ws) → m = .ok (valuesOf env1 (vs ++ ws)) →
      Runs A all d2 (vs ++ ws) (f (valuesOf env1 (vs ++ ws))) env') : Runs A all (d1 ++ d2) vs m' env' := by
  subst hm
  cases m with
  | error e => simp only [Runs, ebind_error] at h1 ⊢; simp only [exec_append, h1, ebind_error]
  | ok E =>
    simp only [Runs] at h1
    obtain ⟨ws, e1, e2, e3, e4⟩ := h1
    subst e4
    have := h ws e2 e3 rfl
    simp only [ebind_ok, Runs] at this ⊢
    cases hf : f (valuesOf env1 (vs ++ ws)) with
    | error e => simp only [hf] at this; simp only [exec_append, e1, ebind_ok, this]
    | ok E' =>
      simp only [hf] at this
      obtain ⟨ws', h1, h2, h3, h4⟩ := this
      refine ⟨ws ++ ws', ?_, by simp [e2, h2], by simpa using h3, by simpa using h4⟩
      simp only [exec_append, e1, ebind_ok, h1, List.append_assoc]

/-- The keys of the earlier properties, in the steps and in BindingInitialization
    (ECMA-262 14.3.3.1). -/
def KeysOk (vs : List Val) : List KRef → List PKey → Prop
  | [], [] => True
  | .lit k :: rs, k' :: ks => k = k' ∧ KeysOk vs rs ks
  | .slot j :: rs, k' :: ks => (∃ v, vs[j]? = some v ∧ toKey (toText v) = k') ∧ KeysOk vs rs ks
  | _, _ => False

theorem KeysOk.mono {vs ws : List Val} : ∀ {rs : List KRef} {ks : List PKey}, KeysOk vs rs ks →
    KeysOk (vs ++ ws) rs ks
  | [], [], _ => trivial
  | .lit _ :: _, _ :: _, h => ⟨h.1, KeysOk.mono h.2⟩
  | .slot _ :: _, _ :: _, ⟨⟨v, hv, hk⟩, h⟩ =>
    ⟨⟨v, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1]; exact hv, hk⟩,
      KeysOk.mono h⟩
  | [], _ :: _, h => h.elim
  | .lit _ :: _, [], h => h.elim
  | .slot _ :: _, [], h => h.elim

theorem KeysOk.snoc {vs : List Val} {r : KRef} {k : PKey} : ∀ {rs : List KRef} {ks : List PKey},
    KeysOk vs rs ks → KeysOk vs [r] [k] → KeysOk vs (rs ++ [r]) (ks ++ [k])
  | [], [], _, h => h
  | .lit _ :: _, _ :: _, h, h' => ⟨h.1, KeysOk.snoc h.2 h'⟩
  | .slot _ :: _, _ :: _, h, h' => ⟨h.1, KeysOk.snoc h.2 h'⟩
  | [], _ :: _, h, _ => h.elim
  | .lit _ :: _, [], h, _ => h.elim
  | .slot _ :: _, [], h, _ => h.elim

theorem krefsP_ok (A : Answers) {vs : List Val} : ∀ {rs : List KRef} {ks : List PKey}, KeysOk vs rs ks →
    out (withSlots A vs) (krefsP rs) = .ok ks
  | [], [], _ => rfl
  | .lit _ :: _, _ :: _, h => by
    simp only [krefsP, krefP, out_bind, out_ret, ebind_ok, krefsP_ok A h.2, out_pure, h.1]
  | .slot _ :: _, _ :: _, ⟨⟨v, hv, hk⟩, h⟩ => by
    simp only [krefsP, krefP, out_bind, out_askQ, withSlots, hv, out_pure, ebind_ok, krefsP_ok A h, hk]
  | [], _ :: _, h => h.elim
  | .lit _ :: _, [], h => h.elim
  | .slot _ :: _, [], h => h.elim

section compile
variable (A : Answers) (all : List String)

theorem get_last (vs : List Val) (v : Val) {n : Nat} (h : vs.length = n) : (vs ++ [v])[n]? = some v := by
  subst h; simp

mutual
/-- The steps of a binding element perform its BindingInitialization (each.context-pattern). -/
theorem cPat_runs : ∀ (p : Pat) (s : Nat) (c : Code) (env : Names),
    ∃ d, (cPat p s c env).1 = c ++ d ∧ ∀ (vs : List Val) (v : Val),
      vs.length = c.length → vs[s]? = some v → EnvOk env vs →
      Runs A all d vs (out A (bindP all p v (valuesOf env vs))) (cPat p s c env).2
  | .id x, s, c, env => by
    refine ⟨[], by simp [cPat], fun vs v hc hv he => ⟨[], by simp [exec], rfl, ?_, ?_⟩⟩
    · intro e h
      simp only [cPat, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · simpa using he e h
      · subst h; simpa using (List.getElem?_eq_some_iff.1 hv).1
    · simp [cPat, valuesOf, hv]
  | .obj ps, s, c, env => by
    obtain ⟨d, h1, h2⟩ := cProps_runs ps c.length [] (c ++ [⟨.coerce s, env⟩]) env
    refine ⟨⟨.coerce s, env⟩ :: d, by simpa [cPat] using h1, fun vs v hc hv he => ?_⟩
    simp only [cPat, bindP, out_bind]
    have hp : out (withSlots A vs) (Instr.prog all vs.length ⟨.coerce s, env⟩) = out A (coerceP v) := by
      simp only [Instr.prog, out_bind, out_askQ, withSlots, hv, ebind_ok, coerceP]
      split <;> rfl
    refine Runs.cons (by rw [hp]) fun w _ => ?_
    have := h2 (vs ++ [w]) [] w (by simp [hc]) (get_last _ _ hc) he.mono trivial
    rwa [valuesOf_append he] at this
  | .arr es, s, c, env => by
    obtain ⟨d, h1, h2⟩ := cElems_runs es c.length 0 (c ++ [⟨.list s, env⟩]) env
    refine ⟨⟨.list s, env⟩ :: d, by simpa [cPat] using h1, fun vs v hc hv he => ?_⟩
    simp only [cPat, bindP, out_bind]
    have hp : out (withSlots A vs) (Instr.prog all vs.length ⟨.list s, env⟩) = out A (listP v) := by
      simp only [Instr.prog, out_bind, out_askQ, withSlots, hv, ebind_ok]
      exact listP_same (withSlots_heap A vs) v
    refine Runs.cons (by rw [hp]) fun w _ => ?_
    have := h2 (vs ++ [w]) w (by simp [hc]) (get_last _ _ hc) he.mono
    rwa [valuesOf_append he] at this
  | .dflt p e, s, c, env => by
    obtain ⟨d, h1, h2⟩ := cPat_runs p c.length (c ++ [⟨.dflt s e, env⟩]) env
    refine ⟨⟨.dflt s e, env⟩ :: d, by simpa [cPat] using h1, fun vs v hc hv he => ?_⟩
    simp only [cPat]
    refine Runs.cons (f := fun w => out A (bindP all p w (valuesOf env vs))) ?_ fun w _ => ?_
    · simp only [Instr.prog, out_bind, out_askQ, withSlots, hv, ebind_ok]
      cases v
      case undef =>
        simp only [bindP, out_bind, out]
        exact ebind_congr (evalE_same (withSlots_heap A vs) (look_same A all he) e).symm fun _ => rfl
      all_goals simp only [bindP, out_ret, ebind_ok]
    · have := h2 (vs ++ [w]) w (by simp [hc]) (get_last _ _ hc) he.mono
      rwa [valuesOf_append he] at this
/-- The steps of the properties of an object pattern (each.context-pattern). -/
theorem cProps_runs : ∀ (ps : Props) (s : Nat) (rs : List KRef) (c : Code) (env : Names),
    ∃ d, (cProps ps s rs c env).1 = c ++ d ∧ ∀ (vs : List Val) (ks : List PKey) (o : Val),
      vs.length = c.length → vs[s]? = some o → EnvOk env vs → KeysOk vs rs ks →
      Runs A all d vs (out A (bindPs all ps o ks (valuesOf env vs))) (cProps ps s rs c env).2
  | .nil, s, rs, c, env =>
    ⟨[], by simp [cProps], fun vs ks o _ _ he _ => ⟨[], by simp [exec], rfl, by simpa [cProps] using he,
      by simp [cProps]⟩⟩
  | .rest x, s, rs, c, env => by
    refine ⟨[⟨.rest s rs, env⟩], by simp [cProps], fun vs ks o hc ho he hk =>
      Runs.cons (f := fun w => .ok (valuesOf env vs ++ [(x, w)])) ?_ ?_⟩
    · simp only [bindPs, Instr.prog, out_bind, krefsP_ok A hk, out_askQ, withSlots, ho, ebind_ok, out_pure,
        ownP_same (withSlots_heap A vs), ebind_assoc]
    · intro w _
      refine ⟨[], by simp [exec], rfl, ?_, ?_⟩
      · intro e h
        simp only [cProps, List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · have := he e h; simp; omega
        · subst h; simp [hc]
      · simp only [cProps, List.append_nil]
        have : valuesOf (env ++ [(x, c.length)]) (vs ++ [w]) =
            valuesOf env (vs ++ [w]) ++ [(x, w)] := by
          simp [valuesOf, get_last vs w hc]
        rw [this, valuesOf_append he]
  | .cons (.lit k) p ps, s, rs, c, env => by
    obtain ⟨d, h1, h2⟩ := cPat_runs p c.length (c ++ [⟨.get s (.lit k), env⟩]) env
    obtain ⟨d', h1', h2'⟩ := cProps_runs ps s (rs ++ [.lit k]) (c ++ [⟨.get s (.lit k), env⟩] ++ d)
      (cPat p c.length (c ++ [⟨.get s (.lit k), env⟩]) env).2
    simp only [cProps, h1, h1']
    refine ⟨⟨.get s (.lit k), env⟩ :: (d ++ d'), by simp, fun vs ks o hc ho he hk => ?_⟩
    have hs := (List.getElem?_eq_some_iff.1 ho).1
    simp only [bindPs, keyP, out_bind, out_ret, ebind_ok]
    refine Runs.cons (f := fun w => (out A (bindP all p w (valuesOf env vs))).bind
      (fun E => out A (bindPs all ps o (ks ++ [k]) E))) ?_ fun w _ => ?_
    · simp only [Instr.prog, krefP, out_bind, out_ret, out_askQ, withSlots, ho, ebind_ok,
        getP_same (withSlots_heap A vs)]
    · have h3 := h2 (vs ++ [w]) w (by simp [hc]) (get_last _ _ hc) he.mono
      rw [valuesOf_append he] at h3
      refine Runs.append h3 rfl fun ws hw he' _ => ?_
      refine h2' _ _ _ (by simp [hc, hw]) ?_ he' ?_
      · rw [List.append_assoc, List.getElem?_append_left hs]; exact ho
      · rw [List.append_assoc]; exact KeysOk.snoc hk.mono ⟨rfl, trivial⟩
  | .cons (.comp e) p ps, s, rs, c, env => by
    obtain ⟨d, h1, h2⟩ := cPat_runs p (c.length + 1)
      (c ++ [⟨.key e, env⟩] ++ [⟨.get s (.slot c.length), env⟩]) env
    obtain ⟨d', h1', h2'⟩ := cProps_runs ps s (rs ++ [.slot c.length])
      (c ++ [⟨.key e, env⟩] ++ [⟨.get s (.slot c.length), env⟩] ++ d)
      (cPat p (c.length + 1) (c ++ [⟨.key e, env⟩] ++ [⟨.get s (.slot c.length), env⟩]) env).2
    simp only [cProps, h1, h1']
    refine ⟨⟨.key e, env⟩ :: ⟨.get s (.slot c.length), env⟩ :: (d ++ d'), by simp,
      fun vs ks o hc ho he hk => ?_⟩
    have hs := (List.getElem?_eq_some_iff.1 ho).1
    simp only [bindPs, keyP, out_bind, out_pure, ebind_assoc, ebind_ok]
    have hev := evalE_same (withSlots_heap A vs) (look_same A all he) e
    refine Runs.cons (f := fun t => (out A (getP o (toKey (toText t)))).bind fun w =>
      (out A (bindP all p w (valuesOf env vs))).bind
        (fun E => out A (bindPs all ps o (ks ++ [toKey (toText t)]) E))) ?_ fun t _ => ?_
    · simp only [Instr.prog, out_bind, out_pure, hev, ebind_assoc, ebind_ok, toText]
    · have hlt : (vs ++ [t]).length = c.length + 1 := by simp [hc]
      have hko : KeysOk (vs ++ [t]) [.slot c.length] [toKey (toText t)] :=
        ⟨⟨t, get_last _ _ hc, rfl⟩, trivial⟩
      refine Runs.cons (f := fun w => (out A (bindP all p w (valuesOf env vs))).bind
        (fun E => out A (bindPs all ps o (ks ++ [toKey (toText t)]) E))) ?_ fun w _ => ?_
      · simp only [Instr.prog, krefP, out_bind, out_askQ, withSlots, get_last vs t hc, out_pure,
          List.getElem?_append_left hs, ho, ebind_ok, getP_same (withSlots_heap A (vs ++ [t]))]
      · have h3 := h2 (vs ++ [t] ++ [w]) w (by simp [hc]) (get_last _ _ hlt) he.mono.mono
        rw [valuesOf_append he.mono, valuesOf_append he] at h3
        refine Runs.append h3 rfl fun ws hw he' _ => ?_
        refine h2' _ _ _ (by simp [hc, hw]) ?_ he' ?_
        · simp only [List.append_assoc, List.getElem?_append_left hs]; exact ho
        · exact KeysOk.snoc hk.mono.mono.mono hko.mono.mono
/-- The steps of the elements of an array pattern (each.context-pattern). -/
theorem cElems_runs : ∀ (es : Elems) (s n : Nat) (c : Code) (env : Names),
    ∃ d, (cElems es s n c env).1 = c ++ d ∧ ∀ (vs : List Val) (l : Val),
      vs.length = c.length → vs[s]? = some l → EnvOk env vs →
      Runs A all d vs (out A (bindEs all es l n (valuesOf env vs))) (cElems es s n c env).2
  | .nil, s, n, c, env =>
    ⟨[], by simp [cElems], fun vs l _ _ he => ⟨[], by simp [exec], rfl, by simpa [cElems] using he,
      by simp [cElems]⟩⟩
  | .rest p, s, n, c, env => by
    obtain ⟨d, h1, h2⟩ := cPat_runs p c.length (c ++ [⟨.drop s n, env⟩]) env
    refine ⟨⟨.drop s n, env⟩ :: d, by simpa [cElems] using h1, fun vs l hc hl he => ?_⟩
    simp only [cElems, bindEs]
    refine Runs.cons (f := fun w => out A (bindP all p w (valuesOf env vs))) ?_ fun w _ => ?_
    · simp only [Instr.prog, out_bind, out_askQ, withSlots, hl, out_pure, ebind_ok]
    · have := h2 (vs ++ [w]) w (by simp [hc]) (get_last _ _ hc) he.mono
      rwa [valuesOf_append he] at this
  | .hole es, s, n, c, env => by
    obtain ⟨d, h1, h2⟩ := cElems_runs es s (n + 1) c env
    exact ⟨d, by simpa only [cElems] using h1, fun vs l hc hl he => by
      simpa only [cElems, bindEs] using h2 vs l hc hl he⟩
  | .cons p es, s, n, c, env => by
    obtain ⟨d, h1, h2⟩ := cPat_runs p c.length (c ++ [⟨.at s n, env⟩]) env
    obtain ⟨d', h1', h2'⟩ := cElems_runs es s (n + 1) (c ++ [⟨.at s n, env⟩] ++ d)
      (cPat p c.length (c ++ [⟨.at s n, env⟩]) env).2
    simp only [cElems, h1, h1']
    refine ⟨⟨.at s n, env⟩ :: (d ++ d'), by simp, fun vs l hc hl he => ?_⟩
    have hs := (List.getElem?_eq_some_iff.1 hl).1
    simp only [bindEs, out_bind]
    refine Runs.cons (f := fun w => (out A (bindP all p w (valuesOf env vs))).bind
      (fun E => out A (bindEs all es l (n + 1) E))) ?_ fun w _ => ?_
    · simp only [Instr.prog, out_bind, out_askQ, withSlots, hl, out_pure, ebind_ok]
    · have h3 := h2 (vs ++ [w]) w (by simp [hc]) (get_last _ _ hc) he.mono
      rw [valuesOf_append he] at h3
      refine Runs.append h3 rfl fun ws hw he' _ => h2' _ _ (by simp [hc, hw]) ?_ he'
      rw [List.append_assoc, List.getElem?_append_left hs]; exact hl
end
end compile

/-- **The binding of a pattern is a BindingInitialization** (each.context-pattern,
    each.context-pattern.tdz, await.value-pattern): for every pattern, state and value `v`, the
    steps that the implementation runs give the identifiers and values of BindingInitialization of
    the pattern with `v` (ECMA-262 8.6.2), or throw its exception. -/
theorem server_bind_eq (A : Answers) (p : Pat) (v : Val) (hv : A .elem = .ok v) :
    serverBind A p = out A (bindP p.names p v []) := by
  obtain ⟨d, h1, h2⟩ := cPat_runs A p.names p 0 [⟨.elem, []⟩] []
  have h3 := h2 [v] v rfl rfl (fun e h => by simp at h)
  have he : exec A p.names [⟨.elem, []⟩] [] = .ok [v] := by
    simp only [exec_one, Instr.prog, out_askQ, withSlots, hv]; rfl
  simp only [serverBind, codeOf, h1, exec_append, he, ebind_ok]
  change Runs A p.names d [v] (out A (bindP p.names p v [])) _ at h3
  cases hb : out A (bindP p.names p v []) with
  | error e => rw [hb] at h3; simp only [Runs] at h3; rw [h3]; rfl
  | ok E =>
    rw [hb] at h3
    obtain ⟨ws, h4, -, -, h5⟩ := h3
    rw [h4, h5]; rfl

end SvelteRender.Pkg09ControlFlow06
