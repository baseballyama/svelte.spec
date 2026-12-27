/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: what a read of a const tag yields, and when the
  initializers run (`SvelteRender/Pkg10TemplateTags11.lean`).

  * `val`, `look`: the value that a name has for the present state variables, without a store: the initializers
    run whenever the name is read;
  * `Inv`: the invariant of a store: what a derived keeps is the result of a run with the values that its
    dependencies had at the kept versions, and the number of runs is bounded by the number of changes;
  * `Valid`: a derived whose dependencies, and theirs, have not changed;
  * `Rel`, `Quiet`: how reads change a store;
  * `get_spec`: a read yields `val`, and leaves the derived valid.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat askQ out asks referenceError noSlot strictEq)

set_option autoImplicit false

/-! ## Values without a store -/

/-- What reading each name of a scope yields. -/
abbrev PEnv := String → Except Val Val

/-- The answers to the questions of an evaluation in a scope. -/
def answers (ρ : PEnv) : Answers
  | .glob x => ρ x
  | .late _ => .error referenceError
  | _ => .error noSlot

/-- The value of the name `x` of the const tag `d`, whose initializer is evaluated in the scope `ρ`
    (const.value). -/
def tagVal (ρ : PEnv) (d : Tag) (x : String) : Except Val Val := pickR (out (answers ρ) d.prog) x

mutual
/-- The value of a binding, where `σ` are the values of the state variables and `L` gives the bindings that are
    not initialized. -/
def val (L : Nat → String → Except Val Val) (σ : Nat → Val) : Bnd → Except Val Val
  | .sig n => .ok (σ n)
  | .value v => .ok v
  | .late c x => L c x
  | .tag _ d x env => tagVal (look L σ env) d x
/-- The value of a name in a scope. -/
def look (L : Nat → String → Except Val Val) (σ : Nat → Val) : List (String × Bnd) → String → Except Val Val
  | [], _ => .error referenceError
  | (y, b) :: env, x => if y = x then val L σ b else look L σ env x
end

/-- The values of the state variables. -/
def Store.vals (s : Store) (n : Nat) : Val := (s.sig n).2

/-- Whether the const tag of a cell is initialized. -/
def Live (s : Store) (c : Nat) : Prop := ∃ d env m, s.cells[c]? = some (.live d env m)

/-- What reading a binding of a const tag that follows yields. -/
def Cfg.lateV (C : Cfg) (s : Store) (c : Nat) (x : String) : Except Val Val := match s.cells[c]? with
  | some (.live _ _ _) => .ok (C.unspec x)
  | _ => .error referenceError

/-! ## Versions -/

/-- The present version and value of a binding, without running anything. -/
def cur (C : Cfg) (s : Store) : Bnd → Option (Nat × Except Val Val)
  | .sig n => some ((s.sig n).1, .ok (s.sig n).2)
  | .value v => some (0, .ok v)
  | .late _ x => some (0, .ok (C.unspec x))
  | .tag c _ x _ => match s.cells[c]? with
    | some (.live _ _ (some m)) => some (m.ver, pickR m.value x)
    | _ => none

/-- `cur` of a name. -/
def curS (C : Cfg) (s : Store) : Scope → String → Option (Nat × Except Val Val)
  | [], _ => some (0, .error referenceError)
  | (y, b) :: env, x => if y = x then cur C s b else curS C s env x

/-- The number of changes of what a name is bound to. -/
def verS (C : Cfg) (s : Store) (env : Scope) (x : String) : Nat := ((curS C s env x).map (·.1)).getD 0

mutual
/-- The cells of a binding are initialized with these initializers and scopes, each scope has only older cells,
    and all of them are older than `k`. -/
def WfB (s : Store) : Nat → Bnd → Prop
  | k, .tag c d _ env => c < k ∧ (∃ m, s.cells[c]? = some (.live d env m)) ∧ WfS s c env
  | _, .sig _ | _, .value _ | _, .late _ _ => True
/-- `WfB` for the bindings of a scope. -/
def WfS (s : Store) : Nat → List (String × Bnd) → Prop
  | _, [] => True
  | k, (_, b) :: env => WfB s k b ∧ WfS s k env
end

mutual
/-- The binding has the version `n`, and if it is a derived, it has run and nothing that it depends on has
    changed. -/
def Valid (s : Store) : Bnd → Nat → Prop
  | .sig i, n => (s.sig i).1 = n
  | .value _, n => n = 0
  | .late c _, n => n = 0 ∧ Live s c
  | .tag c d _ env, n => ∃ m, s.cells[c]? = some (.live d env (some m)) ∧ m.ver = n ∧
      ∀ dep ∈ m.deps, ValidS s env dep.1 dep.2.1
/-- `Valid` for a name; that a name has no binding never changes. -/
def ValidS (s : Store) : List (String × Bnd) → String → Nat → Prop
  | [], _, n => n = 0
  | (y, b) :: env, x, n => if y = x then Valid s b n else ValidS s env x n
end

/-! ## Invariant -/

/-- The reads and the result, a value or an exception, of a run of a computation. -/
inductive Trace {α : Type} : P α → List Dep → Except Val α → Prop
  | ret (a : α) : Trace (.ret a) [] (.ok a)
  | throw (e : Val) : Trace (.throw e) [] (.error e)
  | note {i : Nat} {k : P α} {ds : List Dep} {a : Except Val α} : Trace k ds a → Trace (.note i k) ds a
  | ask {x : String} {k : Val → P α} {n : Nat} {w : Val} {ds : List Dep} {a : Except Val α} :
      Trace (k w) ds a → Trace (.ask (.glob x) k) ((x, n, .ok w) :: ds) a
  | askThrow {x : String} {k : Val → P α} {n : Nat} {e : Val} : Trace (.ask (.glob x) k) [(x, n, .error e)] (.error e)
  | askLate {x : String} {k : Val → P α} : Trace (.ask (.late x) k) [] (.error referenceError)
  | other {q : Q} {k : Val → P α} : (∀ x, q ≠ .glob x) → (∀ x, q ≠ .late x) → Trace (.ask q k) [] (.error noSlot)

/-- The number of runs of the initializer of a cell. -/
def Store.runs (s : Store) (c : Nat) : Nat := (s.log.filter (·.1 == c)).length

/-- The number of changes of the names that a const tag references, `sn` giving the changes of each. -/
def changes (d : Tag) (sn : String → Nat) : Nat := (d.refs.eraseDups.map sn).sum

/-- A dependency: its version has not become smaller, and with the same version it has the same value. -/
def DepOk (C : Cfg) (s : Store) (env : Scope) (dep : Dep) : Prop :=
  ∃ n w, curS C s env dep.1 = some (n, w) ∧ dep.2.1 ≤ n ∧ (n = dep.2.1 → w = dep.2.2)

/-- The invariant of what a derived keeps. -/
def MemoOk (C : Cfg) (s : Store) (c : Nat) (d : Tag) (env : Scope) : Option Memo → Prop
  | none => s.runs c = 0
  | some m => Trace d.prog m.deps m.value ∧ (∀ dep ∈ m.deps, DepOk C s env dep) ∧
      1 ≤ s.runs c ∧ ∃ sn : String → Nat, (∀ x, sn x ≤ verS C s env x) ∧
        (∀ dep ∈ m.deps, sn dep.1 = dep.2.1) ∧ s.runs c ≤ 1 + changes d sn

/-- The invariant of a store. -/
structure Inv (C : Cfg) (s : Store) : Prop where
  wf : ∀ c d env m, s.cells[c]? = some (.live d env m) → WfS s c env
  memo : ∀ c d env m, s.cells[c]? = some (.live d env m) → MemoOk C s c d env m
  zero : ∀ c, ¬ Live s c → s.runs c = 0

/-! ## How reads change a store -/

/-- An initialized cell stays initialized, with the same const tag and the same scope. -/
def Lives (s s' : Store) : Prop := ∀ (c : Nat) (d : Tag) (env : Scope) (m : Option Memo),
  s.cells[c]? = some (.live d env m) → ∃ m', s'.cells[c]? = some (.live d env m')

/-- No version has become smaller, and a binding with the same version has the same value. -/
def Mono (C : Cfg) (s s' : Store) : Prop := ∀ (b : Bnd) (n : Nat) (w : Except Val Val), cur C s b = some (n, w) →
  ∃ n' w', cur C s' b = some (n', w') ∧ n ≤ n' ∧ (n' = n → w' = w)

/-- Every initializer that has run has run once, and nothing that it depends on has changed. -/
def Once (s : Store) : Prop := ∀ (c : Nat) (d : Tag) (env : Scope) (m : Memo),
  s.cells[c]? = some (.live d env (some m)) → s.runs c = 1 ∧ ∀ dep ∈ m.deps, ValidS s env dep.1 dep.2.1

/-- The initializer of the cell `c` has run, and nothing that it depends on has changed since. -/
def Fresh (s : Store) (c : Nat) : Prop := ∃ k d x env n, WfB s k (.tag c d x env) ∧ Valid s (.tag c d x env) n

/-- From `s` to `s'` without an assignment. Each initializer runs at most once (`log`), and only if it has not run or
    something that it depends on had changed in `s`. -/
structure Rel (C : Cfg) (s s' : Store) : Prop where
  sigs : s'.sigs = s.sigs
  live : Lives s s'
  mono : Mono C s s'
  keep : ∀ k b n, WfB s k b → Valid s b n → Valid s' b n
  log : ∃ l, s'.log = s.log ++ l ∧ (l.map (·.1)).Nodup ∧ (∀ e ∈ l, Fresh s' e.1) ∧
    ∀ e ∈ l, ∀ k d x env n, WfB s k (.tag e.1 d x env) → ¬ Valid s (.tag e.1 d x env) n
  once : Once s → Once s'

/-- `Rel` for reads of bindings whose cells are older than `k`: no cell is created. -/
structure Quiet (C : Cfg) (k : Nat) (s s' : Store) : Prop extends Rel C s s' where
  above : ∀ c, k ≤ c → s'.cells[c]? = s.cells[c]?
  same : ∀ c, Live s' c → Live s c
  length : s'.cells.length = s.cells.length
  below : ∃ l, s'.log = s.log ++ l ∧ ∀ e ∈ l, e.1 < k

section
variable {C : Cfg}

mutual
theorem WfB.mono {s s' : Store} (hl : Lives s s') : ∀ {k k' : Nat} {b : Bnd}, k ≤ k' → WfB s k b → WfB s' k' b
  | _, _, .sig _, _, _ | _, _, .value _, _, _ | _, _, .late _ _, _, _ => by simp only [WfB]
  | _, _, .tag c d x env, hk, h => by
    simp only [WfB] at h ⊢
    obtain ⟨h1, ⟨m, h2⟩, h3⟩ := h
    exact ⟨Nat.lt_of_lt_of_le h1 hk, hl _ _ _ _ h2, WfS.mono hl (Nat.le_refl _) h3⟩
theorem WfS.mono {s s' : Store} (hl : Lives s s') :
    ∀ {k k' : Nat} {env : List (String × Bnd)}, k ≤ k' → WfS s k env → WfS s' k' env
  | _, _, [], _, _ => by simp only [WfS]
  | _, _, (_, _) :: _, hk, h => by
    simp only [WfS] at h ⊢
    exact ⟨WfB.mono hl hk h.1, WfS.mono hl hk h.2⟩
end

theorem Rel.refl (s : Store) : Rel C s s :=
  ⟨rfl, fun _ _ _ m h => ⟨m, h⟩, fun _ n w h => ⟨n, w, h, Nat.le_refl _, fun _ => rfl⟩, fun _ _ _ _ h => h,
    ⟨[], by simp, by simp, fun _ h => (by cases h), fun _ h => by cases h⟩, id⟩

theorem Rel.trans {s1 s2 s3 : Store} (h : Rel C s1 s2) (h' : Rel C s2 s3) : Rel C s1 s3 := by
  refine ⟨h'.sigs.trans h.sigs, fun c d env m hc => ?_, fun b n w hb => ?_, fun k b n hw hv => ?_, ?_,
    h'.once ∘ h.once⟩
  · obtain ⟨m', h1⟩ := h.live _ _ _ _ hc
    exact h'.live _ _ _ _ h1
  · obtain ⟨n1, w1, h1, h2, h3⟩ := h.mono _ _ _ hb
    obtain ⟨n2, w2, h4, h5, h6⟩ := h'.mono _ _ _ h1
    refine ⟨n2, w2, h4, Nat.le_trans h2 h5, fun he => ?_⟩
    have : n1 = n := by omega
    rw [h6 (by omega), h3 this]
  · exact h'.keep k b n (WfB.mono h.live (Nat.le_refl _) hw) (h.keep k b n hw hv)
  · obtain ⟨l1, h1, h5, h6, h2⟩ := h.log
    obtain ⟨l2, h3, h7, h8, h4⟩ := h'.log
    refine ⟨l1 ++ l2, by rw [h3, h1, List.append_assoc], ?_, fun e he => ?_, fun e he k d x env n hw hv => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h5, h7, fun a ha b hb hab => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, d, x, env, n, h9, h10⟩ := h6 e he
      rw [hab] at h9 h10
      exact h4 e' he' k d x env n h9 h10
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨k, d, x, env, n, h9, h10⟩ := h6 e he
        exact ⟨k, d, x, env, n, WfB.mono h'.live (Nat.le_refl _) h9, h'.keep _ _ _ h9 h10⟩
      · exact h8 e he
    rcases List.mem_append.mp he with he | he
    · exact h2 e he k d x env n hw hv
    · exact h4 e he k d x env n (WfB.mono h.live (Nat.le_refl _) hw) (h.keep k _ n hw hv)

theorem Quiet.refl (k : Nat) (s : Store) : Quiet C k s s :=
  { Rel.refl s with above := fun _ _ => rfl, same := fun _ h => h, length := rfl,
                    below := ⟨[], by simp, fun _ h => by cases h⟩ }

theorem Quiet.trans {k : Nat} {s1 s2 s3 : Store} (h : Quiet C k s1 s2) (h' : Quiet C k s2 s3) :
    Quiet C k s1 s3 :=
  { h.toRel.trans h'.toRel with
    above := fun c hc => (h'.above c hc).trans (h.above c hc)
    same := fun c hc => h.same c (h'.same c hc)
    length := h'.length.trans h.length
    below := by
      obtain ⟨l1, h1, h2⟩ := h.below
      obtain ⟨l2, h3, h4⟩ := h'.below
      refine ⟨l1 ++ l2, by rw [h3, h1, List.append_assoc], fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact h2 e he
      · exact h4 e he }

theorem Quiet.le {k k' : Nat} {s s' : Store} (h : Quiet C k s s') (hk : k ≤ k') : Quiet C k' s s' :=
  { h with
    above := fun c hc => h.above c (Nat.le_trans hk hc)
    below := by
      obtain ⟨l, h1, h2⟩ := h.below
      exact ⟨l, h1, fun e he => Nat.lt_of_lt_of_le (h2 e he) hk⟩ }

theorem Rel.vals {s s' : Store} (h : Rel C s s') : s'.vals = s.vals := by
  funext n; simp only [Store.vals, Store.sig, h.sigs]

theorem Quiet.lateV {k : Nat} {s s' : Store} (h : Quiet C k s s') : C.lateV s' = C.lateV s := by
  funext c x
  unfold Cfg.lateV
  cases h1 : s.cells[c]? with
  | none =>
    cases h2 : s'.cells[c]? with
    | none => rfl
    | some y =>
      cases y with
      | uninit => rfl
      | live d env m => obtain ⟨_, _, _, h3⟩ := h.same c ⟨_, _, _, h2⟩; rw [h1] at h3; cases h3
  | some y =>
    cases y with
    | live d env m => obtain ⟨m', h3⟩ := h.live _ _ _ _ h1; rw [h3]
    | uninit =>
      cases h2 : s'.cells[c]? with
      | none => rfl
      | some y =>
        cases y with
        | uninit => rfl
        | live d env m => obtain ⟨_, _, _, h3⟩ := h.same c ⟨_, _, _, h2⟩; rw [h1] at h3; cases h3

theorem Rel.wfS {s s' : Store} (h : Rel C s s') {k : Nat} {env : Scope} (hw : WfS s k env) : WfS s' k env :=
  WfS.mono h.live (Nat.le_refl _) hw

theorem Mono.monoS {s s' : Store} (h : Mono C s s') (x : String) : ∀ (env : Scope) (n : Nat) (w : Except Val Val),
    curS C s env x = some (n, w) → ∃ n' w', curS C s' env x = some (n', w') ∧ n ≤ n' ∧ (n' = n → w' = w)
  | [], n, w, he => ⟨n, w, he, Nat.le_refl _, fun _ => rfl⟩
  | (y, b) :: env, n, w, he => by
    simp only [curS] at he ⊢
    split at he
    · rw [ite_eq_left ‹_›]; exact h _ _ _ he
    · rw [ite_eq_right ‹_›]; exact h.monoS x env n w he

theorem Mono.depOk {s s' : Store} (h : Mono C s s') {env : Scope} {dep : Dep} (hd : DepOk C s env dep) :
    DepOk C s' env dep := by
  obtain ⟨n, w, h1, h2, h3⟩ := hd
  obtain ⟨n', w', h4, h5, h6⟩ := h.monoS dep.1 env n w h1
  refine ⟨n', w', h4, Nat.le_trans h2 h5, fun he => ?_⟩
  have : n = dep.2.1 := by omega
  rw [h6 (by omega), h3 this]

theorem Mono.verS_le {s s' : Store} (h : Mono C s s') (env : Scope) (x : String) :
    verS C s env x ≤ verS C s' env x := by
  unfold verS
  cases h1 : curS C s env x with
  | none => simp
  | some p =>
    obtain ⟨n, w⟩ := p
    obtain ⟨n', w', h2, h3, _⟩ := h.monoS x env n w h1
    rw [h2]; simpa using h3

theorem Rel.monoS {s s' : Store} (h : Rel C s s') (x : String) (env : Scope) (n : Nat) (w : Except Val Val)
    (he : curS C s env x = some (n, w)) :
    ∃ n' w', curS C s' env x = some (n', w') ∧ n ≤ n' ∧ (n' = n → w' = w) := h.mono.monoS x env n w he

theorem Rel.depOk {s s' : Store} (h : Rel C s s') {env : Scope} {dep : Dep} (hd : DepOk C s env dep) :
    DepOk C s' env dep := h.mono.depOk hd

theorem Rel.verS_le {s s' : Store} (h : Rel C s s') (env : Scope) (x : String) :
    verS C s env x ≤ verS C s' env x := h.mono.verS_le env x

theorem Rel.keepS {s s' : Store} (h : Rel C s s') {x : String} {n k : Nat} : ∀ {env : Scope},
    WfS s k env → ValidS s env x n → ValidS s' env x n
  | [], _, hv => by simpa only [ValidS] using hv
  | (y, b) :: env, hw, hv => by
    simp only [WfS] at hw
    simp only [ValidS] at hv ⊢
    split at hv
    · rw [ite_eq_left ‹_›]; exact h.keep k _ _ hw.1 hv
    · rw [ite_eq_right ‹_›]; exact h.keepS hw.2 hv

/-- A valid binding has the version that `Valid` names. -/
theorem valid_cur {s : Store} {b : Bnd} {n : Nat} (h : Valid s b n) : ∃ w, cur C s b = some (n, w) := by
  cases b with
  | sig i => simp only [Valid] at h; exact ⟨_, by rw [cur, h]⟩
  | value v => simp only [Valid] at h; exact ⟨_, by rw [cur, h]⟩
  | late c x => simp only [Valid] at h; exact ⟨_, by rw [cur, h.1]⟩
  | tag c d x env =>
    simp only [Valid] at h
    obtain ⟨m, h1, h2, _⟩ := h
    exact ⟨pickR m.value x, by simp only [cur, h1, h2]⟩

theorem validS_cur {s : Store} {x : String} {n : Nat} : ∀ {env : Scope}, ValidS s env x n →
    ∃ w, curS C s env x = some (n, w)
  | [], h => by simp only [ValidS] at h; exact ⟨_, by rw [curS, h]⟩
  | (y, b) :: env, h => by
    simp only [ValidS] at h
    simp only [curS]
    split at h
    · rw [ite_eq_left ‹_›]; exact valid_cur h
    · rw [ite_eq_right ‹_›]; exact validS_cur h

/-! ## The run of an initializer -/

/-- The value of a read, without its version. -/
def got : Except Val (Nat × Except Val Val) → Except Val Val
  | .ok nv => nv.2
  | .error e => .error e
/-- The result of a run, without its reads. -/
def ran {α : Type} : Except Val (Except Val α × List Dep) → Except Val α
  | .ok r => r.1
  | .error e => .error e

/-- What a read must do: it yields the value `v`, and leaves the binding valid. -/
structure ReadOk (C : Cfg) (k : Nat) (s : Store) (v : Except Val Val) (now : Store → Nat → Except Val Val → Prop)
    (valid : Store → Nat → Prop) (r : Res (Nat × Except Val Val)) : Prop where
  inv : Inv C r.2
  quiet : Quiet C k s r.2
  value : got r.1 = v
  ok : ∀ n w, r.1 = .ok (n, w) → now r.2 n w ∧ valid r.2 n

/-- `rd` reads the names of `env`. -/
def ReadS (C : Cfg) (k : Nat) (env : Scope) (rd : String → Store → Res (Nat × Except Val Val)) : Prop :=
  ∀ s, Inv C s → WfS s k env → ∀ x, ReadOk C k s (look (C.lateV s) s.vals env x)
    (fun s' n w => curS C s' env x = some (n, w)) (fun s' n => ValidS s' env x n) (rd x s)

/-- The names that a computation reads in the scope, in the answers of a run, have these versions and
    are valid. -/
def Reads (C : Cfg) (s : Store) (env : Scope) (ds : List Dep) : Prop :=
  ∀ dep ∈ ds, curS C s env dep.1 = some (dep.2.1, dep.2.2) ∧ ValidS s env dep.1 dep.2.1

theorem Reads.keep {s s' : Store} {k : Nat} {env : Scope} {ds : List Dep} (h : Reads C s env ds)
    (hr : Rel C s s') (hw : WfS s k env) : Reads C s' env ds := fun dep hd => by
  obtain ⟨h1, h2⟩ := h dep hd
  have h3 := hr.keepS hw h2
  refine ⟨?_, h3⟩
  obtain ⟨n', w', h4, _, h6⟩ := hr.monoS _ _ _ _ h1
  obtain ⟨w'', h7⟩ := validS_cur (C := C) h3
  rw [h4] at h7
  cases h7
  rw [h4, h6 rfl]

variable {k : Nat} {env : Scope} {rd : String → Store → Res (Nat × Except Val Val)}

theorem reads_one {s s2 : Store} {x : String} {n : Nat} {w : Except Val Val} (hr : Rel C s s2) (hw : WfS s k env)
    (h : curS C s env x = some (n, w) ∧ ValidS s env x n) : Reads C s2 env [(x, n, w)] :=
  Reads.keep (ds := [(x, n, w)]) (fun dep hd => by cases List.mem_singleton.mp hd; exact h) hr hw

theorem runP_spec {α : Type} (hrd : ReadS C k env rd) : ∀ (p : P α) (s : Store), Inv C s → WfS s k env →
    Inv C (runP rd p s).2 ∧ Quiet C k s (runP rd p s).2 ∧
    ran (runP rd p s).1 = out (answers (look (C.lateV s) s.vals env)) p ∧
    ∀ a ds, (runP rd p s).1 = .ok (a, ds) → Trace p ds a ∧ Reads C (runP rd p s).2 env ds
  | .ret a, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.ret _, fun _ h => by cases h⟩⟩
  | .throw e, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.throw _, fun _ h => by cases h⟩⟩
  | .note i p, s, hi, hw => by
    obtain ⟨h1, h2, h3, h4⟩ := runP_spec hrd p s hi hw
    exact ⟨h1, h2, h3, fun a ds h => ⟨.note (h4 a ds h).1, (h4 a ds h).2⟩⟩
  | .ask (.glob x) p, s, hi, hw => by
    have h := hrd s hi hw x
    simp only [runP, out, answers]
    revert h
    generalize rd x s = r
    obtain ⟨r, s1⟩ := r
    intro h
    cases r with
    | error e =>
      refine ⟨h.inv, h.quiet, ?_, fun _ _ h => by cases h⟩
      have := h.value
      simp only [got] at this
      simp only [Res.andThen, ← this, ran]
    | ok nv =>
      obtain ⟨n, v⟩ := nv
      have hv := h.value
      simp only [got] at hv
      have hw1 := h.quiet.toRel.wfS hw
      cases v with
      | error e =>
        simp only [Res.andThen, ← hv]
        refine ⟨h.inv, h.quiet, rfl, fun a ds he => ?_⟩
        cases he
        exact ⟨.askThrow, reads_one (Rel.refl _) hw1 (h.ok _ _ rfl)⟩
      | ok v =>
        obtain ⟨h1, h2, h3, h4⟩ := runP_spec hrd (p v) s1 h.inv hw1
        rw [h.quiet.lateV, h.quiet.toRel.vals] at h3
        simp only [Res.andThen, ← hv]
        revert h1 h2 h3 h4
        generalize runP rd (p v) s1 = r2
        obtain ⟨r2, s2⟩ := r2
        intro h1 h2 h3 h4
        cases r2 with
        | error e => exact ⟨h1, h.quiet.trans h2, h3, fun _ _ h => by cases h⟩
        | ok ads =>
          obtain ⟨a, ds⟩ := ads
          refine ⟨h1, h.quiet.trans h2, h3, fun a' ds' he => ?_⟩
          cases he
          obtain ⟨h5, h6⟩ := h4 a ds rfl
          refine ⟨.ask h5, fun dep hd => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact reads_one h2.toRel hw1 (h.ok _ _ rfl) _ (.head _)
          · exact h6 dep hd
  | .ask (.late x) p, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.askLate, fun _ h => by cases h⟩⟩
  | .ask .elem p, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.other (fun _ h => by cases h) (fun _ h => by cases h), fun _ h => by cases h⟩⟩
  | .ask (.slot _) p, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.other (fun _ h => by cases h) (fun _ h => by cases h), fun _ h => by cases h⟩⟩
  | .ask (.get _ _) p, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.other (fun _ h => by cases h) (fun _ h => by cases h), fun _ h => by cases h⟩⟩
  | .ask (.own _) p, s, hi, _ => ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by
      cases h; exact ⟨.other (fun _ h => by cases h) (fun _ h => by cases h), fun _ h => by cases h⟩⟩

/-- The dependencies of a run, read again: either each has the version of that run, and a run now would have the same
    result, value or exception; or one of them has changed; or a run now would read a const tag that is not
    initialized. -/
theorem check_spec {α : Type} (hrd : ReadS C k env rd) {p : P α} {ds : List Dep} {a : Except Val α}
    (ht : Trace p ds a) :
    ∀ (s : Store), Inv C s → WfS s k env → (∀ dep ∈ ds, DepOk C s env dep) →
    Inv C (check rd ds s).2 ∧ Quiet C k s (check rd ds s).2 ∧
    match (check rd ds s).1 with
    | .ok true => out (answers (look (C.lateV s) s.vals env)) p = a ∧ Reads C (check rd ds s).2 env ds
    | .ok false => ∃ dep ∈ ds, ∃ n w, curS C (check rd ds s).2 env dep.1 = some (n, w) ∧ dep.2.1 < n
    | .error e => out (answers (look (C.lateV s) s.vals env)) p = .error e := by
  induction ht with
  | ret a => exact fun s hi _ _ => ⟨hi, Quiet.refl _ _, rfl, fun _ h => by cases h⟩
  | throw e => exact fun s hi _ _ => ⟨hi, Quiet.refl _ _, rfl, fun _ h => by cases h⟩
  | askLate => exact fun s hi _ _ => ⟨hi, Quiet.refl _ _, rfl, fun _ h => by cases h⟩
  | @other q p h1 h2 =>
    refine fun s hi _ _ => ⟨hi, Quiet.refl _ _, ?_, fun _ h => by cases h⟩
    cases q <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _)
  | note _ ih => exact fun s hi hw hd => ih s hi hw hd
  | @askThrow x p n e =>
    intro s hi hw hd
    have h := hrd s hi hw x
    simp only [check, out, answers]
    revert h
    generalize rd x s = r
    obtain ⟨r, s1⟩ := r
    intro h
    have hv := h.value
    cases r with
    | error e =>
      simp only [got] at hv
      simp only [Res.andThen, ← hv]
      exact ⟨h.inv, h.quiet, trivial⟩
    | ok nv =>
      obtain ⟨n', v⟩ := nv
      simp only [got] at hv
      obtain ⟨h1, h2⟩ := h.ok n' v rfl
      obtain ⟨n2, w2, h3, h4, h5⟩ := h.quiet.toRel.depOk (hd _ (.head _))
      simp only at h1 h3 h4 h5
      rw [h1] at h3
      cases h3
      simp only [Res.andThen, ← hv]
      by_cases hn : n' = n
      · subst hn
        cases h5 rfl
        rw [ite_eq_left rfl]
        exact ⟨h.inv, h.quiet, rfl, reads_one (Rel.refl _) (h.quiet.toRel.wfS hw) ⟨h1, h2⟩⟩
      · rw [ite_eq_right hn]
        refine ⟨h.inv, h.quiet, _, .head _, n', v, h1, ?_⟩
        simp only
        omega
  | @ask x p n w ds a _ ih =>
    intro s hi hw hd
    have h := hrd s hi hw x
    simp only [check, out, answers]
    revert h
    generalize rd x s = r
    obtain ⟨r, s1⟩ := r
    intro h
    have hv := h.value
    cases r with
    | error e =>
      simp only [got] at hv
      simp only [Res.andThen, ← hv]
      exact ⟨h.inv, h.quiet, trivial⟩
    | ok nv =>
      obtain ⟨n', v⟩ := nv
      simp only [got] at hv
      obtain ⟨h1, h2⟩ := h.ok n' v rfl
      obtain ⟨n2, w2, h3, h4, h5⟩ := h.quiet.toRel.depOk (hd _ (.head _))
      simp only at h1 h3 h4 h5
      rw [h1] at h3
      cases h3
      simp only [Res.andThen, ← hv]
      by_cases hn : n' = n
      · subst hn
        cases h5 rfl
        rw [ite_eq_left rfl]
        have hw1 := h.quiet.toRel.wfS hw
        obtain ⟨h6, h7, h8⟩ := ih s1 h.inv hw1 (fun dep hm => h.quiet.toRel.depOk (hd dep (.tail _ hm)))
        rw [h.quiet.lateV, h.quiet.toRel.vals] at h8
        refine ⟨h6, h.quiet.trans h7, ?_⟩
        revert h6 h7 h8
        generalize check rd ds s1 = r2
        obtain ⟨r2, s2⟩ := r2
        intro h6 h7 h8
        cases r2 with
        | error e => exact h8
        | ok b =>
          cases b with
          | false =>
            obtain ⟨dep, hm, h9⟩ := h8
            exact ⟨dep, .tail _ hm, h9⟩
          | true =>
            refine ⟨h8.1, fun dep hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm
            · exact reads_one h7.toRel hw1 ⟨h1, h2⟩ _ (.head _)
            · exact h8.2 dep hm
      · rw [ite_eq_right hn]
        refine ⟨h.inv, h.quiet, _, .head _, n', v, h1, ?_⟩
        simp only
        omega

end

end SvelteRender.Pkg10TemplateTags11
