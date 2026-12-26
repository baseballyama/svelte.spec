/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: assignments to `$name` and to member expressions rooted at it
  (store.sub.assign, store.sub.compound, store.sub.update-expression, store.sub.mutate), writes to context
  bindings of each blocks (store.sub.each-item-mutation), `bind:` directives (store.sub.bind) and mutations
  of a prop that is bound to a store subscription (store.sub.bind-component-mutation).
-/
import SvelteStdlib.Pkg03Scoping06Frame

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

variable {E : Env} {α β : Type}

/-! ## The definitions, case by case -/

theorem assignSub_nil (md : Mode) (h : How) (n : Nat) : assignSub E md h n [] = (do
    let s ← refVal E md n
    let x ← compute (readSub E md n) h
    if x.2.2 || E.shortSet then do setStore E md s x.1; pure x.2.1 else pure x.2.1) := rfl

theorem assignSub_cons (md : Mode) (h : How) (n : Nat) (k : String) (ks : List String) : assignSub E md h n (k :: ks) = (do
    let s ← refVal E md n
    let root ← readSub E md.untrack n
    let v ← assignMem h root k ks
    let cur ← readSub E md.untrack n
    setStore E md s cur
    pure v) := rfl

theorem compute_eq (old rhs : M JV) : compute old (.eq rhs) = (do let v ← rhs; pure (v, v, true)) := rfl
theorem compute_upd (old : M JV) (f : JV → M (JV × JV × Bool)) : compute old (.upd f) = (do let o ← old; f o) := rfl

theorem setStore_obj (md : Mode) (s : Nat) (v : JV) : setStore E md (.obj s) v = (do let _ ← act E md (.set s (enc v)); pure ()) := rfl

theorem invalidate_some (md : Mode) (n : Nat) : invalidate E md (some n) = (do
    let s ← refVal E md.untrack n
    if s.nullish then pure () else do
      let cur ← readSub E md.untrack n
      setStore E md s cur) := rfl

theorem assignKey_eq (h : How) (v : JV) (k : String) : assignKey h v k = (do
    let x ← compute (getKey v k) h
    if x.2.2 then do putKey v k x.1; pure x.2.1 else pure x.2.1) := rfl

theorem assignMem_cons (h : How) (v : JV) (k k' : String) (ks : List String) : assignMem h v k (k' :: ks) = (do
    let x ← getKey v k
    assignMem h x k' ks) := rfl

theorem refVal_const {n : Nat} {v : Val} (h : (E.sub n).ref = .const v) (md : Mode) : refVal E md n = pure v := by unfold refVal; rw [h]
theorem refVal_sig {n k : Nat} (h : (E.sub n).ref = .sig k) (md : Mode) : refVal E md n = act E md (.sig k) := by unfold refVal; rw [h]
theorem refVal_var {n x : Nat} (h : (E.sub n).ref = .var x) (md : Mode) : refVal E md n = fun w => (.ok (enc (w.loc x)), [], w) := by
  unfold refVal; rw [h]

theorem eval_assign (md : Mode) (op : AOp) (r : Root) (path : List String) (e : Expr) :
    eval E md (.assign op r path e) = assignTo E md (op.how E.js (eval E md e)) r path := by rw [eval]

theorem eval_update (md : Mode) (inc pre : Bool) (r : Root) (path : List String) :
    eval E md (.update inc pre r path) = assignTo E md (updHow E.js inc pre) r path := by rw [eval]

/-! ## One call of `set` -/

/-- From the world `w`, the computation with the outcome `r` calls `set` of the store `s` with the value `v`, once,
    and does nothing else: the log gets this call and what the code of the store does in it. The outcome is
    the value `x`, or the exception that `set` throws. -/
def Sets (E : Env) (md : Mode) (s : Nat) (v x : JV) (w : W) (r : Except Exn JV × List Dep × W) : Prop :=
  calls r.2.2.st = (s, enc v) :: calls w.st ∧
  (∃ l, r.2.2.st.log = l ++ .setCall s (enc v) :: w.st.log ∧ ∀ e ∈ l, e.fromStore = true) ∧
  r.2.2 = { w with st := (callSet E.cfg md s (enc v) w.st).2.2 } ∧
  r.1 = match (callSet E.cfg md s (enc v) w.st).1 with | .ok _ => .ok x | .err e => .error e

theorem callSet_calls {cfg : Cfg} {s : Nat} (hc : cfg.callable s = true) (md : Mode) (v : Val) (st : St) :
    calls (callSet cfg md s v st).2.2 = (s, v) :: calls st ∧
    ∃ l, (callSet cfg md s v st).2.2.log = l ++ .setCall s v :: st.log ∧ ∀ e ∈ l, e.fromStore = true := by
  obtain ⟨l, h1, h2, _⟩ := set_always (md := md) (v := v) (st := st) hc (readDer cfg 0)
  have h1 : (callSet cfg md s v st).2.2.log = l ++ .setCall s v :: st.log := h1
  refine ⟨?_, l, h1, h2⟩
  unfold calls; rw [h1, List.filterMap_append, fromStore_setOf h2]; rfl

/-- `store.set(v)` followed by the value `x`. -/
theorem setStore_sets {s : Nat} (hc : E.cfg.callable s = true) (md : Mode) (v x : JV) (w : W) :
    Sets E md s v x w ((do setStore E md (.obj s) v; pure x : M JV) w) := by
  obtain ⟨h1, h2⟩ := callSet_calls hc md (enc v) w.st
  rcases e : callSet E.cfg md s (enc v) w.st with ⟨r, ds, st⟩
  have a : act E md (.set s (enc v)) w = (ofRes r, ds, { w with st := st }) := by
    have : act E md (.set s (enc v)) w = (ofRes (callSet E.cfg md s (enc v) w.st).1, (callSet E.cfg md s (enc v) w.st).2.1,
        { w with st := (callSet E.cfg md s (enc v) w.st).2.2 }) := rfl
    rw [this, e]
  rw [e] at h1 h2
  unfold Sets; rw [e]
  cases r with
  | err x' =>
    have b : (do setStore E md (.obj s) v; pure x : M JV) w = (.error x', ds, { w with st := st }) :=
      bind_err (by rw [setStore_obj]; exact bind_err a)
    rw [b]; exact ⟨h1, h2, rfl, rfl⟩
  | ok u =>
    have b : (do setStore E md (.obj s) v; pure x : M JV) w = (.ok x, (ds ++ []) ++ [], { w with st := st }) :=
      bind_ok (a := ()) (by rw [setStore_obj]; exact bind_ok a)
    rw [b]; exact ⟨h1, h2, rfl, rfl⟩

theorem Sets.pre {md : Mode} {s : Nat} {v x : JV} {w : W} {r : Except Exn JV × List Dep × W} (h : Sets E md s v x w r)
    (ds : List Dep) : Sets E md s v x w (r.1, ds ++ r.2.1, r.2.2) := h

/-- When `set` does not throw, the expression has the value `x`. -/
theorem Sets.value {md : Mode} {s : Nat} {v x : JV} {w : W} {r : Except Exn JV × List Dep × W} (h : Sets E md s v x w r)
    (hs : (callSet E.cfg md s (enc v) w.st).1 = .ok .undef) : r.1 = .ok x := by rw [h.2.2.2, hs]

/-! ## `$name = v` -/

/-- store.sub.assign: `$name = e` evaluates `e`, calls `store.set` once with its value `v`, and evaluates to `v`
    (or throws what `set` throws). `s` is the store that the store name holds. -/
theorem assign_store {md : Mode} {n s : Nat} {e : Expr} {v : JV} {w w0 w1 : W} {d0 d1 : List Dep} (hc : E.cfg.callable s = true)
    (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (he : eval E md e w0 = (.ok v, d1, w1)) :
    Sets E md s v v w1 (eval E md (.assign .eq (.base (.sub n)) [] e) w) := by
  have h : eval E md (.assign .eq (.base (.sub n)) [] e) w = assignSub E md (.eq (eval E md e)) n [] w := by rw [eval_assign]; rfl
  rw [h, assignSub_nil]
  rw [bind_ok hs, bind_ok (a := (v, v, true)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok he)]
  exact setStore_sets hc md v v w1

/-- If the right-hand side throws, `set` is not called by the assignment. -/
theorem assign_store_throws {md : Mode} {n : Nat} {e : Expr} {s : Val} {x : Exn} {w w0 w1 : W} {d0 d1 : List Dep}
    (hs : refVal E md n w = (.ok s, d0, w0)) (he : eval E md e w0 = (.error x, d1, w1)) :
    eval E md (.assign .eq (.base (.sub n)) [] e) w = (.error x, d0 ++ d1, w1) := by
  have h : eval E md (.assign .eq (.base (.sub n)) [] e) w = assignSub E md (.eq (eval E md e)) n [] w := by rw [eval_assign]; rfl
  rw [h, assignSub_nil]
  rw [bind_ok hs, bind_err (by rw [compute_eq]; exact bind_err he)]

/-- The store name is read without a call of `set`. -/
theorem refVal_calls {md : Mode} {n : Nat} (w : W) : calls (refVal E md n w).2.2.st = calls w.st :=
  keeps_refVal (calls_stable (calls w.st)) (fun _ => trivial) md n w rfl

theorem readSub_calls {md : Mode} {n : Nat} (w : W) : calls (readSub E md n w).2.2.st = calls w.st :=
  keeps_readSub (calls_stable (calls w.st)) (fun _ => trivial) (fun _ _ _ => trivial) md n w rfl

/-! ## The next read -/

theorem act_store {md : Mode} {i n : Nat} {v : Val} {w : W} : act E md (.store i n v) w =
    (ofRes (storeGet E.cfg md i n v w.st).1, (storeGet E.cfg md i n v w.st).2.1,
      { w with st := (storeGet E.cfg md i n v w.st).2.2 }) := rfl

/-- What an evaluation of `$name` is, with the store name read. -/
theorem readSub_eq {md : Mode} {n : Nat} {s : Val} {w w0 : W} {d0 ds : List Dep} {r : Res} {st : St} (hs : refVal E md n w = (.ok s, d0, w0))
    (h : storeGet E.cfg md (E.sub n).inst (E.sub n).n s w0.st = (r, ds, st)) :
    readSub E md n w = (match r with | .ok v => .ok (dec v) | .err e => .error e, d0 ++ ds, { w0 with st := st }) := by
  have a : act E md (.store (E.sub n).inst (E.sub n).n s) w0 = (ofRes r, ds, { w0 with st := st }) := by rw [act_store, h]
  unfold readSub; rw [bind_ok hs]
  cases r with
  | ok v => rw [bind_ok a]; simp [pure_eq]
  | err e => rw [bind_err a]

/-- For stores of `writable`, the next evaluation of `$name` gives the value that `set` got, in any code outside a
    teardown function: the assigned value is the value of the store subscription. The two values are equal, or both are
    the number 0 (`writable` keeps 0 when it is set to -0). -/
theorem read_after_sets {md md' : Mode} {n s : Nat} {v x y : JV} {w w2 w3 : W} {r : Except Exn JV × List Dep × W} {d0 d : List Dep}
    (h : Sets E md s v x w r) (hr : Reach E.cfg w.st) (hf : E.cfg.fixed = true) (hw : E.cfg.sto s = writable) (hc : E.cfg.callable s = true)
    (hg : w.st.gone (E.sub n).inst = false) (hs : refVal E md' n r.2.2 = (.ok (.obj s), d0, w2)) (hs' : w2.st = r.2.2.st)
    (hv : readSub E md' n r.2.2 = (.ok y, d, w3)) (ht : md'.tear = false) (hn : NoRefused w3.st) : (enc y).same (enc v) := by
  rcases e : storeGet E.cfg md' (E.sub n).inst (E.sub n).n (.obj s) w2.st with ⟨q, ds, st⟩
  rw [readSub_eq hs e] at hv
  cases q with
  | err z => simp at hv
  | ok z =>
    simp only [Prod.mk.injEq, Except.ok.injEq] at hv
    rw [hs', h.2.2.1] at e
    have k := script_read_writable hr hf hw hc hg e (fun t => by rw [ht] at t; simp at t) (by rw [← hv.2.2] at hn; exact hn)
    -- the source of a store subscription holds an encoded value
    have enc_dec : ∀ {a : Val}, a.same (enc v) → enc (dec a) = a := by
      intro a ha
      rcases ha with ha | ⟨ha, _⟩
      · rw [ha, dec_enc]
      · simp only [Val.zero, Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with rfl | rfl <;> rfl
    rw [← hv.1, enc_dec k]; exact k

/-! ## Compound and logical assignment -/

theorem assignSub_upd {md : Mode} {n s : Nat} {old v x : JV} {f : JV → M (JV × JV × Bool)} {w w0 w1 w2 : W} {d0 d1 d2 : List Dep} {b : Bool}
    (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (ho : readSub E md n w0 = (.ok old, d1, w1))
    (hf : f old w1 = (.ok (v, x, b), d2, w2)) (hb : (b || E.shortSet) = true) : Sets E md s v x w2 (assignSub E md (.upd f) n [] w) := by
  rw [assignSub_nil, bind_ok hs, bind_ok (a := (v, x, b)) (ds := d1 ++ d2) (w1 := w2) (by rw [compute_upd]; rw [bind_ok ho, hf])]
  simp only [hb, ite_true]
  exact setStore_sets hc md v x w2

/-- store.sub.compound, compound operators: `$name op= e` applies the operator of ECMA-262 to the current value of the
    store subscription and the value of `e`, calls `store.set` once with the result, and evaluates to it. -/
theorem compound_store {md : Mode} {n s : Nat} {e : Expr} {op : String} {old r v : JV} {w w0 w1 w2 : W} {d0 d1 d2 : List Dep}
    (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (ho : readSub E md n w0 = (.ok old, d1, w1))
    (he : eval E md e w1 = (.ok r, d2, w2)) (hv : E.js.bin op old r = .ok v) :
    Sets E md s v v w2 (eval E md (.assign (.bin op) (.base (.sub n)) [] e) w) := by
  have h : eval E md (.assign (.bin op) (.base (.sub n)) [] e) w = assignSub E md (AOp.how E.js (.bin op) (eval E md e)) n [] w := by rw [eval_assign]; rfl
  rw [h]; unfold AOp.how
  refine assignSub_upd (b := true) (d2 := d2 ++ ([] ++ [])) hc hs ho ?_ rfl
  rw [bind_ok he, bind_ok (a := v) (ds := []) (w1 := w2) (by rw [hv]; rfl)]; rfl

/-- When the operator throws (as `1n + 1` does), `set` is not called. -/
theorem compound_store_throws {md : Mode} {n : Nat} {e : Expr} {op : String} {old r : JV} {s : Val} {x : Exn} {w w0 w1 w2 : W} {d0 d1 d2 : List Dep}
    (hs : refVal E md n w = (.ok s, d0, w0)) (ho : readSub E md n w0 = (.ok old, d1, w1))
    (he : eval E md e w1 = (.ok r, d2, w2)) (hv : E.js.bin op old r = .error x) :
    ∃ ds, eval E md (.assign (.bin op) (.base (.sub n)) [] e) w = (.error x, ds, w2) := by
  have h : eval E md (.assign (.bin op) (.base (.sub n)) [] e) w = assignSub E md (AOp.how E.js (.bin op) (eval E md e)) n [] w := by rw [eval_assign]; rfl
  refine ⟨d0 ++ (d1 ++ (d2 ++ [])), ?_⟩
  rw [h, assignSub_nil]; unfold AOp.how
  rw [bind_ok hs, bind_err (e := x) (ds := d1 ++ (d2 ++ [])) (w1 := w2)]
  rw [compute_upd, bind_ok ho]
  rw [bind_ok he, bind_err (e := x) (ds := []) (w1 := w2) (by rw [hv]; rfl)]

/-- Whether a logical assignment operator takes the old value and does not evaluate its right-hand side (ECMA-262). -/
def AOp.short : AOp → JV → Option Bool
  | .and, o => some !o.truthy
  | .or, o => some o.truthy
  | .nullish, o => some !o.nullish
  | _, _ => none

/-- store.sub.compound, logical operators that do not short-circuit: `set` gets the value of the right-hand side, which
    is the value of the expression. -/
theorem logical_store {md : Mode} {n s : Nat} {e : Expr} {op : AOp} {old v : JV} {w w0 w1 w2 : W} {d0 d1 d2 : List Dep}
    (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (ho : readSub E md n w0 = (.ok old, d1, w1))
    (hop : op.short old = some false) (he : eval E md e w1 = (.ok v, d2, w2)) :
    Sets E md s v v w2 (eval E md (.assign op (.base (.sub n)) [] e) w) := by
  have h : eval E md (.assign op (.base (.sub n)) [] e) w = assignSub E md (op.how E.js (eval E md e)) n [] w := by rw [eval_assign]; rfl
  rw [h]
  have k : ((do let r ← eval E md e; pure (r, r, true) : M (JV × JV × Bool)) w1) = (.ok (v, v, true), d2 ++ [], w2) := bind_ok he
  cases op with
  | eq => simp [AOp.short] at hop
  | bin _ => simp [AOp.short] at hop
  | and =>
    simp only [AOp.short, Option.some.injEq, Bool.not_eq_false'] at hop
    exact assignSub_upd hc hs ho (by rw [hop]; exact k) rfl
  | or =>
    simp only [AOp.short, Option.some.injEq] at hop
    exact assignSub_upd hc hs ho (by rw [hop]; exact k) rfl
  | nullish =>
    simp only [AOp.short, Option.some.injEq, Bool.not_eq_false'] at hop
    exact assignSub_upd hc hs ho (by rw [hop]; exact k) rfl

/-- store.sub.compound, logical operators that short-circuit: the right-hand side is not evaluated and the value of the
    expression is the current value. `set` is not called, or called once with the current value, as
    the implementation chooses (`Env.shortSet`). -/
theorem logical_store_short {md : Mode} {n s : Nat} {e : Expr} {op : AOp} {old : JV} {w w0 w1 : W} {d0 d1 : List Dep}
    (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (ho : readSub E md n w0 = (.ok old, d1, w1))
    (hop : op.short old = some true) :
    let r := eval E md (.assign op (.base (.sub n)) [] e) w
    (E.shortSet = false → r.1 = .ok old ∧ r.2.2 = w1 ∧ calls r.2.2.st = calls w.st) ∧ (E.shortSet = true → Sets E md s old old w1 r) := by
  have h : eval E md (.assign op (.base (.sub n)) [] e) w = assignSub E md (op.how E.js (eval E md e)) n [] w := by rw [eval_assign]; rfl
  have c : calls w1.st = calls w.st := by
    have a := refVal_calls (E := E) (md := md) (n := n) w
    have b := readSub_calls (E := E) (md := md) (n := n) w0
    rw [hs] at a; rw [ho] at b; exact Eq.trans b a
  have gen : ∀ f : JV → M (JV × JV × Bool), f old w1 = (.ok (old, old, false), [], w1) →
      (E.shortSet = false → (assignSub E md (.upd f) n [] w).1 = .ok old ∧ (assignSub E md (.upd f) n [] w).2.2 = w1) ∧
      (E.shortSet = true → Sets E md s old old w1 (assignSub E md (.upd f) n [] w)) := by
    intro f hf
    refine ⟨fun b => ?_, fun b => assignSub_upd hc hs ho hf (by rw [b]; rfl)⟩
    rw [assignSub_nil, bind_ok hs, bind_ok (a := (old, old, false)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_upd]; rw [bind_ok ho, hf])]
    simp [b, pure_eq]
  dsimp only; rw [h]
  suffices k : ∀ f, op.how E.js (eval E md e) = .upd f → f old w1 = (.ok (old, old, false), [], w1) by
    cases hh : op.how E.js (eval E md e) with
    | eq rhs => cases op <;> simp [AOp.how, AOp.short] at hh hop
    | upd f =>
      have g := gen f (k f hh)
      exact ⟨fun b => ⟨(g.1 b).1, (g.1 b).2, by rw [(g.1 b).2]; exact c⟩, g.2⟩
  intro f hf
  cases op <;> simp [AOp.how, AOp.short] at hf hop <;> subst hf <;> simp [hop, pure_eq]

/-! ## Update expressions -/

/-- store.sub.update-expression: with `old` = ToNumeric(the current value) and `new` = `old` plus or minus 1 in the
    arithmetic of its type, `store.set(new)` is called once; `$name++` and `$name--` evaluate to `old`,
    `++$name` and `--$name` to `new`. -/
theorem update_store {md : Mode} {n s : Nat} {inc pre : Bool} {cur : JV} {old : Numeric} {w w0 w1 : W} {d0 d1 : List Dep}
    (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0)) (ho : readSub E md n w0 = (.ok cur, d1, w1))
    (hn : toNumeric E.js cur = .ok old) :
    Sets E md s (old.step E.js inc).jv (if pre then (old.step E.js inc).jv else old.jv) w1 (eval E md (.update inc pre (.base (.sub n)) []) w) := by
  have h : eval E md (.update inc pre (.base (.sub n)) []) w = assignSub E md (updHow E.js inc pre) n [] w := by rw [eval_update]; rfl
  rw [h]; unfold updHow
  exact assignSub_upd (b := true) (d2 := [] ++ []) hc hs ho (by rw [hn]; exact bind_ok rfl) rfl

/-- When ToNumeric throws, `set` is not called. -/
theorem update_store_throws {md : Mode} {n : Nat} {inc pre : Bool} {cur : JV} {s : Val} {x : Exn} {w w0 w1 : W} {d0 d1 : List Dep}
    (hs : refVal E md n w = (.ok s, d0, w0)) (ho : readSub E md n w0 = (.ok cur, d1, w1)) (hn : toNumeric E.js cur = .error x) :
    ∃ ds, eval E md (.update inc pre (.base (.sub n)) []) w = (.error x, ds, w1) := by
  have h : eval E md (.update inc pre (.base (.sub n)) []) w = assignSub E md (updHow E.js inc pre) n [] w := by rw [eval_update]; rfl
  refine ⟨d0 ++ (d1 ++ []), ?_⟩
  rw [h, assignSub_nil]; unfold updHow
  rw [bind_ok hs, bind_err (e := x) (ds := d1 ++ []) (w1 := w1)]
  rw [compute_upd, bind_ok ho]
  rw [bind_err (e := x) (ds := []) (w1 := w1) (by rw [hn]; rfl)]

/-- The arithmetic of the two types: a BigInt stays a BigInt, whose value changes by exactly 1, and any other value
    becomes a Number to which 1 or -1 is added by Number::add (the string "1" becomes 2, not "11"). -/
theorem update_types (J : Js) (inc : Bool) :
    (∀ b : Int, toNumeric J (.big b) = .ok (.big b) ∧ (Numeric.big b).step J inc = .big (b + if inc then 1 else -1)) ∧
    (∀ x : Num, toNumeric J (.num x) = .ok (.num x) ∧ (Numeric.num x).step J inc = .num (J.add x (.int (if inc then 1 else -1)))) ∧
    (∀ t : String, toNumeric J (.str t) = .ok (.num (J.strNum t))) ∧
    toNumeric J .undef = .ok (.num .nan) ∧ toNumeric J .null = .ok (.num (.int 0)) ∧
    toNumeric J (.bool true) = .ok (.num (.int 1)) ∧ toNumeric J (.bool false) = .ok (.num (.int 0)) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ## Member expressions -/

/-- The write that the assignment to `v.k.ks...` makes: `o` is the object that the target names, reached
    through the properties before the last one, and `k'` the last property. -/
inductive Target (heap : Nat → Obj) : JV → String → List String → Nat → String → Prop where
  | here (o : Nat) (k : String) : Target heap (.obj o) k [] o k
  | step (o o' : Nat) (k k' q : String) (ks : List String) : Target heap ((heap o).get k) k' ks o' q →
      Target heap (.obj o) k (k' :: ks) o' q

theorem lookup_setKey (k : String) (v : JV) (l : List (String × JV)) (q : String) :
    (setKey k v l).lookup q = if q = k then some v else l.lookup q := by
  induction l with
  | nil =>
    by_cases h : q = k <;> simp [setKey, List.lookup, h]
    rw [beq_false_of_ne h]
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases h : a = k
    · subst h; by_cases h' : q = a <;> simp [setKey, List.lookup, h']
      rw [beq_false_of_ne h']
    · by_cases h' : q = k
      · subst h'; simp [setKey, h, List.lookup, ih, Ne.symm h]
        rw [beq_false_of_ne (Ne.symm h)]
      · simp [setKey, h, List.lookup, ih, h']

theorem get_put (o : Obj) (k : String) (v : JV) (q : String) : (o.put k v).get q = if q = k then v else o.get q := by
  unfold Obj.put Obj.get; simp only [lookup_setKey]; split <;> rfl

/-- What an assignment `v.k.ks... = e` does: the property that the target names gets the value of `e`, and nothing
    else changes; the value of the expression is this value. The target is found before the right-hand
    side is evaluated. -/
theorem assignMem_eq {rhs : M JV} (ks : List String) : ∀ {v : JV} {k : String} {x : JV} {w w1 : W} {d : List Dep} {o : Nat} {q : String},
    Target w.heap v k ks o q → rhs w = (.ok x, d, w1) →
    ∃ d', assignMem (.eq rhs) v k ks w = (.ok x, d', { w1 with heap := upd w1.heap o ((w1.heap o).put q x) }) ∧ ∀ a ∈ d', a ∈ d := by
  induction ks with
  | nil =>
    intro v k x w w1 d o q ht hr
    cases ht
    refine ⟨(d ++ []) ++ ([] ++ []), ?_, by simp⟩
    show assignKey _ _ _ _ = _
    rw [assignKey_eq, bind_ok (a := (x, x, true)) (ds := d ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok hr)]
    rfl
  | cons k' ks ih =>
    intro v k x w w1 d o q ht hr
    cases ht with
    | step a o' _ _ _ _ h =>
      obtain ⟨d', h1, h2⟩ := ih h hr
      refine ⟨[] ++ d', ?_, by simpa using h2⟩
      rw [assignMem_cons, bind_ok (a := (w.heap a).get k) (ds := []) (w1 := w) rfl, h1]

/-- An assignment to a member expression changes only the heap and what its right-hand side changes. -/
theorem assignMem_keeps {P : W → Prop} (hp : ∀ (w : W) heap, P w → P { w with heap := heap }) {h : How} (hh : h.Keeps P) (v : JV) (k : String)
    (ks : List String) : Keeps P (assignMem h v k ks) := by
  have g : ∀ v k, Keeps P (getKey v k) := fun v k w hw => by cases v <;> exact hw
  induction ks generalizing v k with
  | nil =>
    exact (keeps_compute (g v k) hh).bind fun x => .ite (Keeps.bind (fun w hw => by
      cases v <;> first | exact hw | exact hp w _ hw) fun _ => .pure _) (.pure _)
  | cons k' ks ih => exact (g v k).bind fun x => ih x k'

/-- store.sub.mutate: an assignment (with any operator, `++` or `--`) to a member expression rooted at `$name` is performed
    on the current value `root` of the store, read without a dependency; then `set` is called once with the current value
    `cur` of `$name`, and the expression has the value `v` of the assignment. -/
theorem mutate_store {md : Mode} {h : How} {n s : Nat} {k : String} {ks : List String} {root v cur : JV} {w w0 w1 w2 w3 : W}
    {d0 d1 d2 d3 : List Dep} (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0))
    (hr : readSub E md.untrack n w0 = (.ok root, d1, w1)) (ha : assignMem h root k ks w1 = (.ok v, d2, w2))
    (hu : readSub E md.untrack n w2 = (.ok cur, d3, w3)) :
    Sets E md s cur v w3 (assignTo E md h (.base (.sub n)) (k :: ks) w) := by
  show Sets E md s cur v w3 (assignSub E md h n (k :: ks) w)
  rw [assignSub_cons, bind_ok hs, bind_ok hr, bind_ok ha, bind_ok hu]
  exact setStore_sets hc md cur v w3

/-- An evaluation of a store name changes nothing. -/
theorem refVal_world (md : Mode) (n : Nat) (w : W) : (refVal E md n w).2.2 = w := by
  cases h : (E.sub n).ref with
  | const v => rw [refVal_const h]; rfl
  | sig k => rw [refVal_sig h]; rfl
  | var x => rw [refVal_var h]

/-- store.sub.mutate: `set` gets the same object that was mutated, if the evaluation of the right-hand side neither
    changed the value of the store subscription nor its store. -/
theorem mutate_same {md : Mode} {n s : Nat} {root cur : JV} {w0 w1 w2 w3 : W} {d1 d3 : List Dep}
    (hr : Reach E.cfg w0.st) (hf : E.cfg.fixed = true) (hc : E.cfg.callable s = true) (hg : w0.st.gone (E.sub n).inst = false) (ht : md.tear = false)
    (hs : (refVal E md.untrack n w0).1 = .ok (.obj s)) (hs2 : (refVal E md.untrack n w2).1 = .ok (.obj s)) (h1 : readSub E md.untrack n w0 = (.ok root, d1, w1)) (g : Grow w1.st w2.st) (hr2 : Reach E.cfg w2.st)
    (hg2 : w2.st.gone (E.sub n).inst = false) (hp : prevStore (E.sub n).inst (E.sub n).n w2.st.log = .obj s)
    (hv : (w2.st.cell (.rcd (E.sub n).inst (E.sub n).n)).val = (w1.st.cell (.rcd (E.sub n).inst (E.sub n).n)).val)
    (h2 : readSub E md.untrack n w2 = (.ok cur, d3, w3)) : cur = root := by
  have ref : ∀ w, (refVal E md.untrack n w).1 = .ok (.obj s) → refVal E md.untrack n w = (.ok (.obj s), (refVal E md.untrack n w).2.1, w) :=
    fun w h => Prod.ext h (Prod.ext rfl (refVal_world _ _ _))
  have rd : ∀ st i m, readSrc md.untrack st (.rcd i m) = (st.cell (.rcd i m)).val := by
    intro st i m; simp [readSrc, Mode.untrack, ht]
  rcases e1 : storeGet E.cfg md.untrack (E.sub n).inst (E.sub n).n (.obj s) w0.st with ⟨a, x, y⟩
  rcases e2 : storeGet E.cfg md.untrack (E.sub n).inst (E.sub n).n (.obj s) w2.st with ⟨b, x', y'⟩
  rw [readSub_eq (ref _ hs) e1] at h1
  rw [readSub_eq (ref _ hs2) e2] at h2
  cases a with
  | err z => simp at h1
  | ok a =>
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    have p := (storeGet_post e1 hg).2.1
    have q := (same_store_no_call hr2 hf (md := md.untrack) hg2 (.obj hc) hp).2.2.2
    rw [e2] at q; simp only at q; subst q
    simp only [Prod.mk.injEq, Except.ok.injEq] at h2
    simp only [Val.nullish, Bool.and_false, Bool.false_eq_true, ite_false, rd] at p h2
    rw [← h2.1, ← h1.1, p, hv, ← h1.2.2]

/-- The dependencies of the evaluation of a store name: only the state variable. -/
theorem refVal_deps {md : Mode} {n : Nat} {w : W} : ∀ d ∈ (refVal E md n w).2.1, ∃ k, d.on = .src (.sig k) := by
  intro d hd
  cases h : (E.sub n).ref with
  | const v => rw [refVal_const h] at hd; simp [pure_eq] at hd
  | sig k =>
    rw [refVal_sig h] at hd
    simp only [act, doAct, track] at hd
    split at hd <;> simp at hd
    exact ⟨k, by rw [hd]⟩
  | var x => rw [refVal_var h] at hd; simp at hd

/-- Untrack: an evaluation of `$name` in untracked code records nothing. -/
theorem readSub_untracked {md : Mode} (hm : md.tr = false) (n : Nat) (w : W) : (readSub E md n w).2.1 = [] := by
  have cu : ∀ (cfg : Cfg) h st, (callUnsub cfg md h st).2.1 = [] := by
    intro cfg h st; unfold callUnsub; dsimp only; split
    · rfl
    · exact sexec_untracked _ _ hm _ _ _ _
  have tk : ∀ st x b, track md st x b = [] := fun st x b => by simp [track, hm]
  have ro : ∀ (cfg : Cfg) i m v ds st, (reopen cfg md i m v ds st).2.1 = ds := by
    intro cfg i m v ds st
    unfold reopen; split
    · split
      · simp [readRec, tk]
      · rfl
    · rename_i s _
      have b := subscribe_untracked (cfg := cfg) md st.nsub (openRec cfg i m s st)
      dsimp only
      split <;> rename_i e2 <;> rw [e2] at b <;> simp only at b <;> simp [b, readRec, tk]
  have sg : ∀ (cfg : Cfg) i m v st, (storeGet cfg md i m v st).2.1 = [] := by
    intro cfg i m v st
    unfold storeGet; dsimp only; split
    · rfl
    · split
      · split
        · simp [readRec, tk]
        · split
          · rename_i s _
            unfold peek; dsimp only
            have a := subscribe_untracked (cfg := cfg) md (touch i m st).nsub (note (.peek (touch i m st).nsub s) (newSub (touch i m st) i m s true))
            split <;> rename_i e1 <;> rw [e1] at a
            · exact a
            · rename_i y
              have b := cu cfg (touch i m st).nsub y
              split <;> rename_i e2 <;> rw [e2] at b <;> simp only at a b <;> simp [a, b]
          · rfl
      · split
        · simp [readRec, tk]
        · have a : (release cfg md i m (note (.change i m v) (touch i m st))).2.1 = [] := by
            unfold release; dsimp only; split
            · rfl
            · exact cu _ _ _
          split <;> rename_i e1 <;> rw [e1] at a
          · exact a
          · simp only at a; subst a
            exact ro cfg i m v [] _
  have rf : (refVal E md n w).2.1 = [] := by
    cases h : (E.sub n).ref with
    | const v => rw [refVal_const h]; rfl
    | sig k => rw [refVal_sig h]; simp [act, doAct, tk]
    | var x => rw [refVal_var h]
  rcases e : refVal E md n w with ⟨r, d, w0⟩
  rw [e] at rf; simp only at rf; subst rf
  cases r with
  | error x => unfold readSub; rw [bind_err e]
  | ok s =>
    have a := sg E.cfg (E.sub n).inst (E.sub n).n s w0.st
    rcases e2 : storeGet E.cfg md (E.sub n).inst (E.sub n).n s w0.st with ⟨r, ds, st⟩
    rw [e2] at a; simp only at a; subst a
    rw [readSub_eq e e2]; rfl

theorem setStore_deps {md : Mode} {s : Val} {v x : JV} {w : W} : ∀ d ∈ ((do setStore E md s v; pure x : M JV) w).2.1, ∃ o, d.from_ = .set o := by
  intro d hd
  have k : ∀ d ∈ (setStore E md s v w).2.1, ∃ o, d.from_ = .set o := by
    intro d hd
    cases hs : s.object with
    | some o =>
      have hd : d ∈ ((do let _ ← act E md (.set o (enc v)); pure () : M Unit) w).2.1 := by unfold setStore at hd; rw [hs] at hd; exact hd
      have a : ∀ d ∈ (act E md (.set o (enc v)) w).2.1, d.from_ = .set o := by
        intro d hd
        have hd : d ∈ (callSet E.cfg md o (enc v) w.st).2.1 := hd
        unfold callSet at hd; split at hd
        · exact sexec_by _ _ _ _ _ _ d hd
        · simp at hd
      rcases e : act E md (.set o (enc v)) w with ⟨r, ds, w'⟩
      rw [e] at a
      cases r with
      | error z => rw [bind_err e] at hd; exact ⟨o, a d hd⟩
      | ok z => rw [bind_ok e] at hd; simp only [pure_eq, List.append_nil] at hd; exact ⟨o, a d hd⟩
    | none => unfold setStore at hd; rw [hs] at hd; simp [throw'] at hd
  rcases e : setStore E md s v w with ⟨r, ds, w'⟩
  rw [e] at k
  cases r with
  | error z => rw [bind_err e] at hd; exact k d hd
  | ok z => rw [bind_ok e] at hd; simp only [pure_eq, List.append_nil] at hd; exact k d hd

/-- store.sub.mutate, without a dependency: what a member assignment rooted at `$name` depends on are the state variable
    of the store name, what the right-hand side reads (`d2`), and what the code of `set` reads. The
    reads of the current value add nothing, so an effect that only assigns `$name.k = v` does not depend on the store. -/
theorem mutate_untracked {md : Mode} {h : How} {n : Nat} {k : String} {ks : List String} {root v cur : JV} {s : Val} {w w0 w1 w2 w3 : W}
    {d0 d1 d2 d3 : List Dep} (hs : refVal E md n w = (.ok s, d0, w0))
    (hr : readSub E md.untrack n w0 = (.ok root, d1, w1)) (ha : assignMem h root k ks w1 = (.ok v, d2, w2))
    (hu : readSub E md.untrack n w2 = (.ok cur, d3, w3)) :
    ∀ d ∈ (assignTo E md h (.base (.sub n)) (k :: ks) w).2.1, (∃ x, d.on = .src (.sig x) ∧ d ∈ d0) ∨ d ∈ d2 ∨ ∃ o, d.from_ = .set o := by
  intro d hd
  have hd : d ∈ (assignSub E md h n (k :: ks) w).2.1 := hd
  rw [assignSub_cons, bind_ok hs, bind_ok hr, bind_ok ha, bind_ok hu] at hd
  have r1 := readSub_untracked (E := E) (md := md.untrack) rfl n w0
  have r3 := readSub_untracked (E := E) (md := md.untrack) rfl n w2
  rw [hr] at r1; rw [hu] at r3; simp only at r1 r3; subst r1; subst r3
  simp only [List.nil_append, List.mem_append] at hd
  rcases hd with hd | hd | hd
  · have k := refVal_deps (E := E) (md := md) (n := n) (w := w) d (by rw [hs]; exact hd)
    obtain ⟨x, hx⟩ := k; exact .inl ⟨x, hx, hd⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr (setStore_deps d hd))

/-! ## Context bindings of each blocks -/

/-- store.sub.each-item-mutation: an assignment whose target is a context binding of an each block (`path = []`; in legacy
    mode it writes the element of the collection `c`), or a member expression rooted at one, writes the
    collection first; then `set` of the store that the collection expression references is called once, with the current value
    `cur` of `$name`. -/
theorem each_item_store {md : Mode} {h : How} {b n s : Nat} {path : List String} {v cur : JV} {w w2 w3 w4 : W}
    {d2 d3 d4 : List Dep} (hi : (E.item b).store = some n) (hc : E.cfg.callable s = true)
    (ha : assignMem h (w.coll (E.item b).block) (E.item b).key ((E.item b).path ++ path) w = (.ok v, d2, w2))
    (hs : refVal E md.untrack n w2 = (.ok (.obj s), d3, w3)) (hu : readSub E md.untrack n w3 = (.ok cur, d4, w4)) :
    Sets E md s cur v w4 (assignTo E md h (.base (.item b)) path w) := by
  show Sets E md s cur v w4 (assignItem E md h b path w)
  unfold assignItem
  rw [bind_ok (a := w.coll (E.item b).block) (ds := []) (w1 := w) rfl, bind_ok ha]
  have q := setStore_sets hc md cur v w4
  rcases z : setStore E md (.obj s) cur w4 with ⟨r, ds, w5⟩
  have i : invalidate E md (E.item b).store w2 = (r, d3 ++ (d4 ++ ds), w5) := by
    rw [hi, invalidate_some, bind_ok hs]
    change (((do let cur ← readSub E md.untrack n; setStore E md (.obj s) cur : M Unit) w3).1,
      d3 ++ ((do let cur ← readSub E md.untrack n; setStore E md (.obj s) cur : M Unit) w3).2.1,
      ((do let cur ← readSub E md.untrack n; setStore E md (.obj s) cur : M Unit) w3).2.2) = _
    rw [bind_ok hu, z]
  cases r with
  | error x => rw [bind_err z] at q; rw [bind_err i]; exact q
  | ok u => rw [bind_ok z] at q; rw [bind_ok i]; exact q

/-- store.sub.each-item-mutation: if the store name holds `undefined` or `null` after the write, no `set` is called:
    nothing happens after the read of the store name, and the expression has the value of the write. -/
theorem each_item_nullish {md : Mode} {h : How} {b n : Nat} {path : List String} {v : JV} {s : Val} {w w2 w3 : W}
    {d2 d3 : List Dep} (hi : (E.item b).store = some n) (hs0 : s.nullish = true)
    (ha : assignMem h (w.coll (E.item b).block) (E.item b).key ((E.item b).path ++ path) w = (.ok v, d2, w2))
    (hs : refVal E md.untrack n w2 = (.ok s, d3, w3)) :
    (assignTo E md h (.base (.item b)) path w).1 = .ok v ∧ (assignTo E md h (.base (.item b)) path w).2.2 = w3 := by
  show (assignItem E md h b path w).1 = _ ∧ (assignItem E md h b path w).2.2 = _
  unfold assignItem
  rw [bind_ok (a := w.coll (E.item b).block) (ds := []) (w1 := w) rfl, bind_ok ha]
  have i : invalidate E md (E.item b).store w2 = (.ok (), d3 ++ [], w3) := by
    rw [hi, invalidate_some, bind_ok hs, ite_eq_left hs0]; rfl
  rw [bind_ok i]
  exact ⟨rfl, rfl⟩

/-- Which store subscription that is: in a component with the code `code`, whose each block has the collection expression `e`,
    the one that `e` references, wherever it stands in `e` (`$name`, `$name.list`, ...). -/
theorem each_item_refs {code : List Expr} {i n : Nat} {e : Expr} (hb : code.findSome? (·.collection (E.item i).block) = some e)
    (hn : n ∈ e.subs) (h1 : ∀ m ∈ e.subs, m = n) : ((E.items code).item i).store = some n := by
  show collStore code (E.item i).block = some n
  unfold collStore; rw [hb]
  show e.subs.head? = some n
  cases h : e.subs with
  | nil => rw [h] at hn; simp at hn
  | cons m l => rw [h] at h1; rw [h1 m (by simp)]; rfl

/-- If the collection expression references no store subscription, the write is all that happens. -/
theorem each_item_plain {code : List Expr} {md : Mode} {h : How} {i : Nat} {path : List String} {e : Expr} {w : W}
    (hb : code.findSome? (·.collection (E.item i).block) = some e) (hn : e.subs = []) :
    let r := assignTo (E.items code) md h (.base (.item i)) path w
    let a := assignMem h (w.coll (E.item i).block) (E.item i).key ((E.item i).path ++ path) w
    r.1 = a.1 ∧ r.2.2 = a.2.2 := by
  have hs : ((E.items code).item i).store = none := by
    show collStore code (E.item i).block = none
    unfold collStore; rw [hb]; show e.subs.head? = none; rw [hn]; rfl
  dsimp only
  show (assignItem (E.items code) md h i path w).1 = _ ∧ (assignItem (E.items code) md h i path w).2.2 = _
  unfold assignItem; rw [hs]
  rw [bind_ok (a := w.coll (E.item i).block) (ds := []) (w1 := w) rfl]
  dsimp only
  change ((do let v ← assignMem h (w.coll (E.item i).block) (E.item i).key ((E.item i).path ++ path); invalidate (E.items code) md none; pure v : M JV) w).1 = _ ∧
    ((do let v ← assignMem h (w.coll (E.item i).block) (E.item i).key ((E.item i).path ++ path); invalidate (E.items code) md none; pure v : M JV) w).2.2 = _
  rcases a : assignMem h (w.coll (E.item i).block) (E.item i).key ((E.item i).path ++ path) w with ⟨r, d, w2⟩
  cases r with
  | ok v => rw [bind_ok a]; exact ⟨rfl, rfl⟩
  | error x => rw [bind_err a]; exact ⟨rfl, rfl⟩

end Pkg03Scoping06
end SvelteStdlib
