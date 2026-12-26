/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: store subscriptions in destructuring assignments and in the
  heads of `for-of` and `for-in` statements (store.sub.assign-pattern).

  `Pat.vals` is the assignment of ECMA-262 without the machine: the targets of a pattern in the order in which they are
  assigned, each with its value, computed from the value of the right-hand side and the heap. The
  theorems compare the calls of `set` that `eval` makes with it.
-/
import SvelteStdlib.Pkg03Scoping06Bind

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

variable {E : Env} {α β : Type}

/-! ## AssignedNames -/

mutual

/-- AssignedNames (sec-assignednames): the identifiers that the pattern assigns, in order. A member expression has none
    (step 7). -/
def Pat.names : Pat → List Root
  | .tgt r path => if path.isEmpty then [r] else []
  | .dflt p _ => p.names
  | .arr es => es.names
  | .obj ps => ps.names

def Elems.names : Elems → List Root
  | .nil => []
  | .skip es => es.names
  | .elem p es => p.names ++ es.names
  | .rest p => p.names

def Props.names : Props → List Root
  | .nil => []
  | .prop _ p ps => p.names ++ ps.names
  | .rest p => p.names

end

/-! ## Code that calls no `set` -/

/-- Code without assignments and calls: it reads and logs. -/
def Expr.quiet : Expr → Bool
  | .lit _ => true
  | .get _ => true
  | .mem e _ => e.quiet
  | .seq a b => a.quiet && b.quiet
  | .say e => e.quiet
  | _ => false

theorem quiet_getKey {P : W → Prop} (v : JV) (k : String) : Keeps P (getKey v k) := fun w hw => by cases v <;> exact hw

theorem quiet_root {P : W → Prop} (h : ∀ md a, Act.silent a → Keeps P (act E md a)) (md : Mode) (r : Root) : Keeps P (readRoot E md r) := by
  have gp : ∀ ks v, Keeps P (getPath v ks) := by
    intro ks; induction ks with
    | nil => exact fun v => .pure v
    | cons k ks ih => exact fun v => (quiet_getKey v k).bind ih
  have rf : ∀ n, Keeps P (refVal E md n) := by
    intro n
    cases e : (E.sub n).ref with
    | const v => rw [refVal_const e]; exact .pure _
    | sig k => rw [refVal_sig e]; exact h md (.sig k) trivial
    | var x => rw [refVal_var e]; exact fun _ h => h
  have rb : ∀ b, Keeps P (readBase E md b) := by
    intro b
    cases b with
    | sub n => exact (rf n).bind fun s => (h md (.store _ _ _) trivial).bind fun x => .pure _
    | loc x => exact fun _ h => h
    | sig k => exact (h md (.sig k) trivial).bind fun x => .pure _
    | name n => exact (rf n).bind fun x => .pure _
    | item b => exact Keeps.bind (fun _ h => h) fun c => gp _ _
  cases r with
  | base b => exact rb b
  | prop p => exact (rb _).bind fun v => gp _ v

theorem quiet_keeps {P : W → Prop} (h : ∀ md a, Act.silent a → Keeps P (act E md a)) (md : Mode) : ∀ (e : Expr), e.quiet = true → Keeps P (eval E md e)
  | .lit v, _ => by rw [eval]; exact .pure _
  | .get r, _ => by rw [eval]; exact quiet_root h md r
  | .mem e k, hq => by rw [eval]; exact (quiet_keeps h md e hq).bind fun v => quiet_getKey v k
  | .seq a b, hq => by
    simp only [Expr.quiet, Bool.and_eq_true] at hq
    rw [eval]; exact (quiet_keeps h md a hq.1).bind fun _ => quiet_keeps h md b hq.2
  | .say e, hq => by rw [eval]; intro w hw; exact h md (.say _) trivial _ (quiet_keeps h md e hq w hw)
  | .assign _ _ _ _, hq => by simp [Expr.quiet] at hq
  | .update _ _ _ _, hq => by simp [Expr.quiet] at hq
  | .destr _ _, hq => by simp [Expr.quiet] at hq
  | .forHead _ _ _ _, hq => by simp [Expr.quiet] at hq
  | .set _ _, hq => by simp [Expr.quiet] at hq
  | .each _ _, hq => by simp [Expr.quiet] at hq
  | .comp _ _, hq => by simp [Expr.quiet] at hq

/-- The calls of `set`, the objects. -/
def Same (l : List (Nat × Val)) (heap : Nat → Obj) (nobj : Nat) (w : W) : Prop := calls w.st = l ∧ w.heap = heap ∧ w.nobj = nobj

theorem quiet_same (md : Mode) (e : Expr) (hq : e.quiet = true) {w w' : W} {r : Except Exn JV} {d : List Dep} (h : eval E md e w = (r, d, w')) :
    calls w'.st = calls w.st ∧ w'.heap = w.heap ∧ w'.nobj = w.nobj := by
  have k := quiet_keeps (E := E) (P := Same (calls w.st) w.heap w.nobj) (fun md a ha x hx =>
    ⟨(calls_stable (E := E) (calls w.st)).act md a ha x hx.1, hx.2⟩) md e hq w ⟨rfl, rfl, rfl⟩
  rw [h] at k; exact k

/-! ## The assignment of a pattern in ECMA-262 -/

structure Mem where
  heap : Nat → Obj
  nobj : Nat

def Mem.alloc (m : Mem) (o : Obj) : JV × Mem := (.obj m.nobj, ⟨upd m.heap m.nobj o, m.nobj + 1⟩)

/-- The property `k` of a value that is neither `undefined` nor `null`. -/
def propOf (heap : Nat → Obj) (v : JV) (k : String) : JV := match v with | .obj o => (heap o).get k | _ => .undef

/-- The object of a rest property. -/
def restOf (heap : Nat → Obj) (v : JV) (used : List String) : Obj := match v with | .obj o => (heap o).without used | _ => ⟨none, []⟩

def Expr.lit? : Expr → Option JV
  | .lit v => some v
  | _ => none

mutual

/-- The targets that are identifiers, each with the value that is assigned to it, in the order of ECMA-262, for the value
    `v`; a rest element makes a new object. `none` for a value that cannot be destructured, and for the patterns that this
    function does not describe: with a member expression as a target, or a default that is no literal. -/
def Pat.vals : Pat → JV → Mem → Option (List (Root × JV) × Mem)
  | .tgt r path, v, m => if path.isEmpty then some ([(r, v)], m) else none
  | .dflt p e, v, m => e.lit?.bind fun d => if v = .undef then p.vals d m else p.vals v m
  | .arr es, v, m =>
    match v with
    | .obj o => if (m.heap o).len.isSome then es.vals o 0 m else none
    | _ => none
  | .obj ps, v, m => if v.nullish then none else ps.vals v [] m

def Elems.vals : Elems → Nat → Nat → Mem → Option (List (Root × JV) × Mem)
  | .nil, _, _, m => some ([], m)
  | .skip es, o, i, m => es.vals o (i + 1) m
  | .elem p es, o, i, m =>
    (p.vals ((m.heap o).elem i) m).bind fun (a, m) => (es.vals o (i + 1) m).map fun (b, m) => (a ++ b, m)
  | .rest p, o, i, m => let x := m.alloc (arrayObj ((m.heap o).from i)); p.vals x.1 x.2

def Props.vals : Props → JV → List String → Mem → Option (List (Root × JV) × Mem)
  | .nil, _, _, m => some ([], m)
  | .prop k p ps, v, used, m =>
    (p.vals (propOf m.heap v k) m).bind fun (a, m) => (ps.vals v (k :: used) m).map fun (b, m) => (a ++ b, m)
  | .rest p, v, used, m =>
    let x := m.alloc (restOf m.heap v used)
    p.vals x.1 x.2

end

mutual

/-- The identifiers are those of AssignedNames, in the same order. -/
theorem Pat.vals_names : ∀ (p : Pat) {v : JV} {m m' : Mem} {l : List (Root × JV)}, p.vals v m = some (l, m') → l.map (·.1) = p.names
  | .tgt r path, v, m, m', l, h => by
    unfold Pat.vals at h; unfold Pat.names
    split at h
    · rename_i c; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1, ite_eq_left c]; rfl
    · simp at h
  | .dflt p e, v, m, m', l, h => by
    unfold Pat.vals at h; unfold Pat.names
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> exact p.vals_names h
  | .arr es, v, m, m', l, h => by
    unfold Pat.vals at h; unfold Pat.names
    split at h
    · split at h
      · exact es.vals_names h
      · simp at h
    · simp at h
  | .obj ps, v, m, m', l, h => by
    unfold Pat.vals at h; unfold Pat.names
    split at h
    · simp at h
    · exact ps.vals_names h

theorem Elems.vals_names : ∀ (es : Elems) {o i : Nat} {m m' : Mem} {l : List (Root × JV)}, es.vals o i m = some (l, m') → l.map (·.1) = es.names
  | .nil, _, _, _, _, _, h => by simp only [Elems.vals, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | .skip es, _, _, _, _, _, h => by unfold Elems.vals at h; unfold Elems.names; exact es.vals_names h
  | .elem p es, _, _, _, _, _, h => by
    unfold Elems.vals at h; unfold Elems.names
    obtain ⟨⟨a, m1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨b, m2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at h4
    rw [← h4.1, List.map_append, p.vals_names h1, es.vals_names h3]
  | .rest p, _, _, _, _, _, h => by unfold Elems.vals at h; unfold Elems.names; exact p.vals_names h

theorem Props.vals_names : ∀ (ps : Props) {v : JV} {u : List String} {m m' : Mem} {l : List (Root × JV)}, ps.vals v u m = some (l, m') → l.map (·.1) = ps.names
  | .nil, _, _, _, _, _, h => by simp only [Props.vals, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | .prop k p ps, _, _, _, _, _, h => by
    unfold Props.vals at h; unfold Props.names
    obtain ⟨⟨a, m1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨b, m2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at h4
    rw [← h4.1, List.map_append, p.vals_names h1, ps.vals_names h3]
  | .rest p, _, _, _, _, _, h => by unfold Props.vals at h; unfold Props.names; exact p.vals_names h

end

/-! ## The calls of `set` of a pattern -/

/-- The identifiers of the patterns below: store subscriptions whose store name holds a store and is not reassigned,
    local variables and state variables. -/
def Root.Plain (E : Env) : Root → Prop
  | .base (.sub n) => ∃ s, (E.sub n).ref = .const (.obj s)
  | .base (.loc _) => True
  | .base (.sig _) => True
  | _ => False

/-- The store of an identifier that is a store subscription. -/
def Root.store (E : Env) : Root → Option Nat
  | .base (.sub n) => match (E.sub n).ref with | .const (.obj s) => some s | _ => none
  | _ => none

/-- `set(v)` for a store subscription; no call for another identifier. -/
def setFor (E : Env) (x : Root × JV) : Option (Nat × Val) := (x.1.store E).map fun s => (s, enc x.2)

theorem calls_put {md : Mode} {k : Nat} {v : Val} (w : W) : calls (act E md (.put k v) w).2.2.st = calls w.st :=
  NoSet.log (setSrc_sub md w.st (.sig k) v).2

theorem assignVar_nil (md : Mode) (h : How) (b : Base) : assignVar E md h b [] = (do
    let x ← compute (readBase E md b) h
    if x.2.2 then do writeVar E md b x.1; pure x.2.1 else pure x.2.1) := rfl

/-- An assignment to an identifier, as by `name = v`: for a store subscription one call `set(v)`, for another
    identifier none. -/
theorem tgt_calls {md : Mode} {r : Root} {v x : JV} {w w' : W} {d : List Dep} (hp : r.Plain E)
    (h : assignTo E md (.eq (pure v)) r [] w = (.ok x, d, w')) :
    calls w'.st = (setFor E (r, v)).toList ++ calls w.st ∧ w'.heap = w.heap ∧ w'.nobj = w.nobj := by
  cases r with
  | prop p => exact absurd hp (by simp [Root.Plain])
  | base b =>
    cases b with
    | sub n =>
      obtain ⟨s, hs⟩ := hp
      have hr : refVal E md n w = (.ok (.obj s), [], w) := by rw [refVal_const hs]; rfl
      have st : setFor E (.base (.sub n), v) = some (s, enc v) := by simp [setFor, Root.store, hs]
      rw [st]
      by_cases hc : E.cfg.callable s = true
      · have k : Sets E md s v v w (assignTo E md (.eq (pure v)) (.base (.sub n)) [] w) := bind_store hc hr
        rw [h] at k
        refine ⟨k.1, ?_⟩
        have := k.2.2.1; simp only at this; rw [this]; exact ⟨rfl, rfl⟩
      · exfalso
        have a : act E md (.set s (enc v)) w = (.error .typeError, [], w) := by
          have : act E md (.set s (enc v)) w = (ofRes (callSet E.cfg md s (enc v) w.st).1, (callSet E.cfg md s (enc v) w.st).2.1,
            { w with st := (callSet E.cfg md s (enc v) w.st).2.2 }) := rfl
          rw [this]; unfold callSet; rw [ite_eq_right hc]; rfl
        have e : assignTo E md (.eq (pure v)) (.base (.sub n)) [] w = (.error .typeError, [] ++ ([] ++ []), w) := by
          show assignSub E md _ n [] w = _
          rw [assignSub_nil, bind_ok hr, bind_ok (a := (v, v, true)) (ds := []) (w1 := w) rfl]
          change (((do setStore E md (.obj s) v; pure v : M JV) w).1, [] ++ ([] ++ ((do setStore E md (.obj s) v; pure v : M JV) w).2.1),
            ((do setStore E md (.obj s) v; pure v : M JV) w).2.2) = _
          rw [bind_err (by rw [setStore_obj]; exact bind_err a)]
        rw [e] at h; simp at h
    | loc y =>
      have e : assignTo E md (.eq (pure v)) (.base (.loc y)) [] w = (.ok v, _, { w with loc := upd w.loc y v }) := rfl
      rw [e] at h; simp only [Prod.mk.injEq] at h; rw [← h.2.2]; exact ⟨rfl, rfl, rfl⟩
    | sig k =>
      have c := calls_put (E := E) (md := md) (k := k) (v := enc v) w
      have g : assignTo E md (.eq (pure v)) (.base (.sig k)) [] w = (((do let _ ← act E md (.put k (enc v)); pure () : M Unit) >>= fun _ => pure v : M JV) w) := by
        show assignVar E md _ (.sig k) [] w = _
        rw [assignVar_nil, bind_ok (a := (v, v, true)) (ds := []) (w1 := w) rfl]; rfl
      rw [g] at h
      rcases e : act E md (.put k (enc v)) w with ⟨q, d', w1⟩
      rw [e] at c
      have wd : w1 = { w with st := w1.st } := by
        have : (act E md (.put k (enc v)) w).2.2 = { w with st := (act E md (.put k (enc v)) w).2.2.st } := rfl
        rw [e] at this; exact this
      cases q with
      | error z => rw [bind_err (bind_err e)] at h; simp at h
      | ok z =>
        rw [bind_ok (bind_ok e)] at h
        simp only [pure_eq, Prod.mk.injEq] at h
        rw [← h.2.2]; exact ⟨c, by rw [wd], by rw [wd]⟩
    | name n => exact absurd hp (by simp [Root.Plain])
    | item b => exact absurd hp (by simp [Root.Plain])

/-- The outcome of the assignment of a pattern: the calls of `set` are those of `l`, one for each store subscription, in
    this order (`calls` has the newest first), and the new objects are those of `m'`. -/
def Assigns (E : Env) (l : List (Root × JV)) (m' : Mem) (w w' : W) : Prop :=
  calls w'.st = (l.filterMap (setFor E)).reverse ++ calls w.st ∧ w'.heap = m'.heap ∧ w'.nobj = m'.nobj

theorem Assigns.append {a b : List (Root × JV)} {m1 m2 : Mem} {w w1 w2 : W} (h : Assigns E a m1 w w1) (k : Assigns E b m2 w1 w2) :
    Assigns E (a ++ b) m2 w w2 := by
  refine ⟨?_, k.2⟩
  rw [k.1, h.1]; simp

theorem lit_of {e : Expr} {d : JV} (h : e.lit? = some d) : e = .lit d := by
  cases e <;> simp [Expr.lit?] at h; rw [h]

mutual

/-- store.sub.assign-pattern, destructuring assignments: when the assignment of the pattern completes, `store.set` has been
    called for every store subscription in AssignedNames of the pattern (`Pat.vals_names`), once for each, in the
    order in which ECMA-262 assigns the targets, with the values of ECMA-262 (`Pat.vals`). -/
theorem assignPat_calls {md : Mode} : ∀ (p : Pat) {v : JV} {w w' : W} {d : List Dep} {l : List (Root × JV)} {m' : Mem}, (∀ r ∈ p.names, r.Plain E) →
    p.vals v ⟨w.heap, w.nobj⟩ = some (l, m') → assignPat E md p v w = (.ok (), d, w') → Assigns E l m' w w'
  | .tgt r path, v, w, w', d, l, m', hp, hv, h => by
    unfold Pat.vals at hv; unfold Pat.names at hp
    cases path with
    | cons k ks => simp at hv
    | nil =>
      simp only [List.isEmpty_nil, ite_true, Option.some.injEq, Prod.mk.injEq] at hv
      rw [assignPat] at h
      obtain ⟨a, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
      simp only [pure_eq, Prod.mk.injEq] at h2
      have k := tgt_calls (hp r (by simp)) h1
      obtain ⟨rfl, rfl⟩ := hv
      rw [← h2.2.2]
      refine ⟨?_, k.2⟩
      rw [k.1]; cases e : setFor E (r, v) <;> simp [List.filterMap_cons, e]
  | .dflt p e, v, w, w', d, l, m', hp, hv, h => by
    unfold Pat.vals at hv; unfold Pat.names at hp
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hv
    rw [lit_of hx, assignPat] at h
    split at hv
    · rename_i c
      rw [ite_eq_left c, bind_ok (a := x) (ds := []) (w1 := w) (by rw [eval]; rfl)] at h
      exact assignPat_calls p hp hv (d := (assignPat E md p x w).2.1) (by
        simp only [Prod.mk.injEq] at h; rw [← h.1, ← h.2.2])
    · rename_i c; rw [ite_eq_right c] at h; exact assignPat_calls p hp hv h
  | .arr es, v, w, w', d, l, m', hp, hv, h => by
    unfold Pat.vals at hv; unfold Pat.names at hp
    split at hv
    · rename_i o
      split at hv
      · rename_i c
        rw [assignPat, bind_ok (a := o) (ds := []) (w1 := w) (by show (if (w.heap o).len.isSome = true then _ else _) = _; rw [ite_eq_left c])] at h
        exact assignElems_calls es hp hv (d := (assignElems E md es o 0 w).2.1) (by
          simp only [Prod.mk.injEq] at h; rw [← h.1, ← h.2.2])
      · simp at hv
    · simp at hv
  | .obj ps, v, w, w', d, l, m', hp, hv, h => by
    unfold Pat.vals at hv; unfold Pat.names at hp
    split at hv
    · simp at hv
    · rename_i c
      rw [assignPat, bind_ok (a := ()) (ds := []) (w1 := w) (by unfold coercible; rw [ite_eq_right c]; rfl)] at h
      exact assignProps_calls ps hp hv (d := (assignProps E md ps v [] w).2.1) (by
        simp only [Prod.mk.injEq] at h; rw [← h.1, ← h.2.2])

theorem assignElems_calls {md : Mode} : ∀ (es : Elems) {o i : Nat} {w w' : W} {d : List Dep} {l : List (Root × JV)} {m' : Mem}, (∀ r ∈ es.names, r.Plain E) →
    es.vals o i ⟨w.heap, w.nobj⟩ = some (l, m') → assignElems E md es o i w = (.ok (), d, w') → Assigns E l m' w w'
  | .nil, o, i, w, w', d, l, m', hp, hv, h => by
    simp only [Elems.vals, Option.some.injEq, Prod.mk.injEq] at hv
    rw [assignElems] at h; simp only [pure_eq, Prod.mk.injEq] at h
    rw [← hv.1, ← hv.2, ← h.2.2]; exact ⟨rfl, rfl, rfl⟩
  | .skip es, o, i, w, w', d, l, m', hp, hv, h => by
    unfold Elems.vals at hv; unfold Elems.names at hp; rw [assignElems] at h
    exact assignElems_calls es hp hv h
  | .elem p es, o, i, w, w', d, l, m', hp, hv, h => by
    unfold Elems.vals at hv; unfold Elems.names at hp
    rw [assignElems] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    obtain ⟨_, d2, w1, d3, h1, h2, _⟩ := of_bind_ok h
    simp only [Prod.mk.injEq, Except.ok.injEq] at h0; obtain ⟨rfl, _, rfl⟩ := h0
    obtain ⟨⟨a, m1⟩, v1, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨⟨b, m2⟩, v2, hv⟩ := Option.map_eq_some_iff.1 hv
    simp only [Prod.mk.injEq] at hv
    have k1 := assignPat_calls p (fun r hr => hp r (List.mem_append_left _ hr)) v1 h1
    have k2 := assignElems_calls es (fun r hr => hp r (List.mem_append_right _ hr)) (by rw [k1.2.1, k1.2.2]; exact v2) h2
    rw [← hv.1, ← hv.2]; exact k1.append k2
  | .rest p, o, i, w, w', d, l, m', hp, hv, h => by
    unfold Elems.vals at hv; unfold Elems.names at hp
    rw [assignElems] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    simp only [alloc, Prod.mk.injEq, Except.ok.injEq] at h0; obtain ⟨rfl, _, rfl⟩ := h0
    have k := assignPat_calls p hp hv h
    exact k

theorem assignProps_calls {md : Mode} : ∀ (ps : Props) {v : JV} {u : List String} {w w' : W} {d : List Dep} {l : List (Root × JV)} {m' : Mem}, (∀ r ∈ ps.names, r.Plain E) →
    ps.vals v u ⟨w.heap, w.nobj⟩ = some (l, m') → assignProps E md ps v u w = (.ok (), d, w') → Assigns E l m' w w'
  | .nil, v, u, w, w', d, l, m', hp, hv, h => by
    simp only [Props.vals, Option.some.injEq, Prod.mk.injEq] at hv
    rw [assignProps] at h; simp only [pure_eq, Prod.mk.injEq] at h
    rw [← hv.1, ← hv.2, ← h.2.2]; exact ⟨rfl, rfl, rfl⟩
  | .prop k p ps, v, u, w, w', d, l, m', hp, hv, h => by
    unfold Props.vals at hv; unfold Props.names at hp
    rw [assignProps] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    obtain ⟨_, d2, w1, d3, h1, h2, _⟩ := of_bind_ok h
    have gk : w0 = w ∧ x = propOf w.heap v k := by
      cases v <;> simp only [getKey, propOf, Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at h0 <;> exact ⟨h0.2.2.symm, h0.1.symm⟩
    obtain ⟨rfl, hx⟩ := gk
    obtain ⟨⟨a, m1⟩, v1, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨⟨b, m2⟩, v2, hv⟩ := Option.map_eq_some_iff.1 hv
    simp only [Prod.mk.injEq] at hv
    have k1 := assignPat_calls p (fun r hr => hp r (List.mem_append_left _ hr)) (by rw [hx]; exact v1) h1
    have k2 := assignProps_calls ps (fun r hr => hp r (List.mem_append_right _ hr)) (by rw [k1.2.1, k1.2.2]; exact v2) h2
    rw [← hv.1, ← hv.2]; exact k1.append k2
  | .rest p, v, u, w, w', d, l, m', hp, hv, h => by
    unfold Props.vals at hv; unfold Props.names at hp
    rw [assignProps] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    have ro : x = .obj w.nobj ∧ w0 = (alloc (restOf w.heap v u) w).2.2 := by
      cases v <;> simp only [restObj, restOf, alloc, Prod.mk.injEq, Except.ok.injEq] at h0 ⊢ <;> exact ⟨h0.1.symm, h0.2.2.symm⟩
    obtain ⟨rfl, rfl⟩ := ro
    have k := assignPat_calls p hp hv h
    exact k

end

/-- store.sub.assign-pattern: a destructuring assignment evaluates its right-hand side, assigns the pattern, and has the
    value of the right-hand side. -/
theorem destr_value {md : Mode} {p : Pat} {e : Expr} {x : JV} {w w' : W} {d : List Dep} (h : eval E md (.destr p e) w = (.ok x, d, w')) :
    ∃ w1 d1 d2, eval E md e w = (.ok x, d1, w1) ∧ assignPat E md p x w1 = (.ok (), d2, w') := by
  rw [eval] at h
  obtain ⟨v, d1, w1, d2, h1, h, _⟩ := of_bind_ok h
  obtain ⟨u, d3, w2, d4, h2, h, _⟩ := of_bind_ok h
  simp only [pure_eq, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨rfl, _, rfl⟩ := h
  exact ⟨w1, d1, d3, h1, h2⟩

/-- store.sub.assign-pattern for the whole expression, with a right-hand side that calls no `set`. -/
theorem destr_store {md : Mode} {p : Pat} {e : Expr} {x : JV} {w w' : W} {d : List Dep} {l : List (Root × JV)} {m' : Mem} (hq : e.quiet = true)
    (hp : ∀ r ∈ p.names, r.Plain E) (hv : p.vals x ⟨w.heap, w.nobj⟩ = some (l, m')) (h : eval E md (.destr p e) w = (.ok x, d, w')) :
    calls w'.st = (l.filterMap (setFor E)).reverse ++ calls w.st ∧ l.map (·.1) = p.names := by
  obtain ⟨w1, d1, d2, h1, h2⟩ := destr_value h
  have s := quiet_same md e hq h1
  have k := assignPat_calls p hp (by rw [s.2.1, s.2.2]; exact hv) h2
  exact ⟨by rw [k.1, s.1], p.vals_names hv⟩

/-- store.sub.assign-pattern: "assigned as by `$name = v`", for every target, any store name and any state. -/
theorem tgt_assign (md : Mode) (r : Root) (path : List String) (v : JV) :
    assignPat E md (.tgt r path) v = (do let _ ← eval E md (.assign .eq r path (.lit v)); pure ()) := by
  have l : eval E md (.lit v) = pure v := by rw [eval]
  rw [assignPat, eval_assign]; unfold AOp.how; dsimp only; rw [l]

/-! ## The heads of `for` statements -/

theorem loop_cons (f : JV → M Unit) (v : JV) (vs : List JV) : loop f (v :: vs) = (do f v; loop f vs) := rfl

/-- One iteration: the pattern gets the value, then the body runs. -/
def iteration (E : Env) (md : Mode) (p : Pat) (body : Expr) (x : JV) : M Unit := do assignPat E md p x; let _ ← eval E md body; pure ()

theorem eval_forHead (md : Mode) (keys : Bool) (p : Pat) (e body : Expr) : eval E md (.forHead keys p e body) = (do
    let v ← eval E md e
    let l ← iterates keys v
    loop (iteration E md p body) l
    pure .undef) := by rw [eval]; rfl

/-- store.sub.assign-pattern, heads: `for ($name of e)` and `for ($name in e)` call `set` once at the start of each iteration
    with the value `x` of the iteration, as by `$name = x`; if `set` does not throw, the body runs next, then the other iterations. -/
theorem for_head_store {md : Mode} {n s : Nat} {body : Expr} {x : JV} {xs : List JV} {w w0 : W} {d0 : List Dep} (hc : E.cfg.callable s = true)
    (hs : refVal E md n w = (.ok (.obj s), d0, w0)) :
    let a := assignTo E md (.eq (pure x)) (.base (.sub n)) [] w
    let r := loop (iteration E md (.tgt (.base (.sub n)) []) body) (x :: xs) w
    Sets E md s x x w0 a ∧
    (a.1 = .ok x → r.1 = (((do let _ ← eval E md body; pure () : M Unit) >>= fun _ => loop (iteration E md (.tgt (.base (.sub n)) []) body) xs) a.2.2).1 ∧
      r.2.2 = (((do let _ ← eval E md body; pure () : M Unit) >>= fun _ => loop (iteration E md (.tgt (.base (.sub n)) []) body) xs) a.2.2).2.2) ∧
    (∀ z, a.1 = .error z → r.1 = .error z ∧ r.2.2 = a.2.2) := by
  dsimp only
  refine ⟨bind_store hc hs, ?_, ?_⟩
  · intro ha
    rcases e : assignTo E md (.eq (pure x)) (.base (.sub n)) [] w with ⟨q, d, w1⟩
    rw [e] at ha; simp only at ha; subst ha
    have ap : assignPat E md (.tgt (.base (.sub n)) []) x w = (.ok (), d ++ [], w1) := by rw [assignPat]; exact bind_ok e
    rw [loop_cons]
    rcases b : (do let _ ← eval E md body; pure () : M Unit) w1 with ⟨q, d', w2⟩
    have it : iteration E md (.tgt (.base (.sub n)) []) body x w = (q, (d ++ []) ++ d', w2) := by
      unfold iteration; rw [bind_ok ap, b]
    cases q with
    | ok u => rw [bind_ok it, bind_ok b]; exact ⟨rfl, rfl⟩
    | error z => rw [bind_err it, bind_err b]; exact ⟨rfl, rfl⟩
  · intro z ha
    rcases e : assignTo E md (.eq (pure x)) (.base (.sub n)) [] w with ⟨q, d, w1⟩
    rw [e] at ha; simp only at ha; subst ha
    have ap : assignPat E md (.tgt (.base (.sub n)) []) x w = (.error z, d, w1) := by rw [assignPat]; exact bind_err e
    rw [loop_cons, bind_err (e := z) (ds := d) (w1 := w1) (by unfold iteration; exact bind_err ap)]
    exact ⟨rfl, rfl⟩

/-- The targets and values of all iterations. -/
def Pat.each (p : Pat) : List JV → Mem → Option (List (Root × JV) × Mem)
  | [], m => some ([], m)
  | x :: xs, m => (p.vals x m).bind fun (a, m) => (p.each xs m).map fun (b, m) => (a ++ b, m)

/-- The calls of `set` of a whole loop whose body calls none: those of the iterations, in order. -/
theorem for_head_calls {md : Mode} {p : Pat} {body : Expr} (hq : body.quiet = true) (hp : ∀ r ∈ p.names, r.Plain E) (xs : List JV) :
    ∀ {w w' : W} {d : List Dep} {l : List (Root × JV)} {m' : Mem}, p.each xs ⟨w.heap, w.nobj⟩ = some (l, m') →
      loop (iteration E md p body) xs w = (.ok (), d, w') → Assigns E l m' w w' := by
  induction xs with
  | nil =>
    intro w w' d l m' hv h
    simp only [Pat.each, Option.some.injEq, Prod.mk.injEq] at hv
    simp only [loop, pure_eq, Prod.mk.injEq] at h
    rw [← hv.1, ← hv.2, ← h.2.2]; exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro w w' d l m' hv h
    rw [loop_cons] at h
    obtain ⟨_, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
    unfold iteration at h1
    obtain ⟨_, d3, w2, d4, h3, h4, _⟩ := of_bind_ok h1
    obtain ⟨y, d5, w3, d6, h5, h6, _⟩ := of_bind_ok h4
    simp only [pure_eq, Prod.mk.injEq] at h6; obtain ⟨_, _, rfl⟩ := h6
    unfold Pat.each at hv
    obtain ⟨⟨a, m1⟩, v1, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨⟨b, m2⟩, v2, hv⟩ := Option.map_eq_some_iff.1 hv
    simp only [Prod.mk.injEq] at hv
    have k1 := assignPat_calls p hp v1 h3
    have q := quiet_same md body hq h5
    have k1 : Assigns E a m1 w w3 := ⟨by rw [q.1]; exact k1.1, by rw [q.2.1]; exact k1.2.1, by rw [q.2.2]; exact k1.2.2⟩
    have k2 := ih (by rw [k1.2.1, k1.2.2]; exact v2) h2
    rw [← hv.1, ← hv.2]; exact k1.append k2

/-- The values of the iterations: the elements of an array for `for-of`, the names of the properties for `for-in`. -/
theorem iterates_obj (o : Nat) (w : W) :
    ((w.heap o).len.isSome = true → iterates false (.obj o) w = (.ok ((w.heap o).from 0), [], w)) ∧
    iterates true (.obj o) w = (.ok ((w.heap o).props.map fun p => .str p.1), [], w) :=
  ⟨fun h => by unfold iterates; simp [h], rfl⟩

/-- store.sub.assign-pattern for a whole `for-of` or `for-in` statement: the calls of `set` are those for the values `xs` of the
    iterations, in order. -/
theorem for_statement_calls {md : Mode} {keys : Bool} {p : Pat} {e body : Expr} (he : e.quiet = true) (hq : body.quiet = true)
    (hp : ∀ r ∈ p.names, r.Plain E) {v x : JV} {xs : List JV} {w w1 w' : W} {d d1 d2 : List Dep} {l : List (Root × JV)} {m' : Mem}
    (h1 : eval E md e w = (.ok v, d1, w1)) (h2 : iterates keys v w1 = (.ok xs, d2, w1)) (hv : p.each xs ⟨w.heap, w.nobj⟩ = some (l, m'))
    (h : eval E md (.forHead keys p e body) w = (.ok x, d, w')) : Assigns E l m' w w' := by
  have s := quiet_same md e he h1
  rw [eval_forHead, bind_ok h1, bind_ok h2] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, _, b⟩ := h
  rcases k : loop (iteration E md p body) xs w1 with ⟨r, d3, w3⟩
  cases r with
  | error z => rw [bind_err k] at a; simp at a
  | ok u =>
    rw [bind_ok k] at b
    have b : w3 = w' := b
    subst b
    have g := for_head_calls hq hp xs (by rw [s.2.1, s.2.2]; exact hv) k
    exact ⟨by rw [g.1, s.1], g.2⟩

/-! ## Defaults with any reads, and member expressions among the targets -/

/-- A target that calls no `set` or is a store subscription itself: a plain identifier, or a member expression
    rooted at a variable. -/
def Root.Simple (E : Env) (path : List String) (r : Root) : Prop :=
  if path.isEmpty then r.Plain E else (∃ x, r = .base (.loc x)) ∨ ∃ k, r = .base (.sig k)

mutual

def Pat.Simple (E : Env) : Pat → Prop
  | .tgt r path => r.Simple E path
  | .dflt p e => p.Simple E ∧ e.quiet = true
  | .arr es => es.Simple E
  | .obj ps => ps.Simple E

def Elems.Simple (E : Env) : Elems → Prop
  | .nil => True
  | .skip es => es.Simple E
  | .elem p es => p.Simple E ∧ es.Simple E
  | .rest p => p.Simple E

def Props.Simple (E : Env) : Props → Prop
  | .nil => True
  | .prop _ p ps => p.Simple E ∧ ps.Simple E
  | .rest p => p.Simple E

end

/-- The calls of `set` from `w` to `w'` are to the stores `l`, in this order. -/
def Order (l : List Nat) (w w' : W) : Prop := ∃ c : List (Nat × Val), calls w'.st = c.reverse ++ calls w.st ∧ c.map (·.1) = l

theorem Order.same {w w' : W} (h : calls w'.st = calls w.st) : Order [] w w' := ⟨[], by simpa using h, rfl⟩
theorem Order.append {a b : List Nat} {w w1 w2 : W} (h : Order a w w1) (k : Order b w1 w2) : Order (a ++ b) w w2 := by
  obtain ⟨c, h1, h2⟩ := h; obtain ⟨c', k1, k2⟩ := k
  exact ⟨c ++ c', by rw [k1, h1]; simp, by rw [List.map_append, h2, k2]⟩

theorem member_calls {md : Mode} {r : Root} {v : JV} {k : String} {ks : List String} (hr : (∃ x, r = .base (.loc x)) ∨ ∃ k, r = .base (.sig k)) (w : W) :
    calls (assignTo E md (.eq (pure v)) r (k :: ks) w).2.2.st = calls w.st := by
  have s := calls_stable (E := E) (calls w.st)
  have m : ∀ root, Keeps (fun x : W => calls x.st = calls w.st) (assignMem (.eq (pure v)) root k ks) := fun root =>
    keeps_assignMem s (h := .eq (pure v)) (Keeps.pure v) ks root k
  rcases hr with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact (Keeps.bind (P := fun x : W => calls x.st = calls w.st) (keeps_readBase s (fun _ => trivial) (fun _ _ _ => trivial) md (.loc x)) m) w rfl
  · exact (Keeps.bind (P := fun x : W => calls x.st = calls w.st) (keeps_readBase s (fun _ => trivial) (fun _ _ _ => trivial) md (.sig j)) m) w rfl

mutual

/-- store.sub.assign-pattern, the order for patterns whose defaults read anything (also store subscriptions that the pattern has
    assigned before) and that have member expressions among the targets: `set` is called for the store
    subscriptions of AssignedNames, once for each, in order. -/
theorem assignPat_order {md : Mode} : ∀ (p : Pat) {v : JV} {w w' : W} {d : List Dep}, p.Simple E →
    assignPat E md p v w = (.ok (), d, w') → Order (p.names.filterMap (Root.store E)) w w'
  | .tgt r path, v, w, w', d, hp, h => by
    unfold Pat.Simple Root.Simple at hp; unfold Pat.names
    rw [assignPat] at h
    obtain ⟨a, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
    simp only [pure_eq, Prod.mk.injEq] at h2; obtain ⟨_, _, rfl⟩ := h2
    cases path with
    | nil =>
      simp only [List.isEmpty_nil, ite_true] at hp ⊢
      have k := tgt_calls hp h1
      refine ⟨(setFor E (r, v)).toList, ?_, ?_⟩
      · rw [k.1]; cases setFor E (r, v) <;> rfl
      · unfold setFor; cases e : r.store E <;> simp [List.filterMap_cons, e]
    | cons k ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at hp ⊢
      have c := member_calls (E := E) (md := md) (v := v) (k := k) (ks := ks) hp w
      rw [h1] at c; exact .same c
  | .dflt p e, v, w, w', d, hp, h => by
    unfold Pat.Simple at hp; unfold Pat.names
    rw [assignPat] at h
    split at h
    · obtain ⟨x, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
      have q := quiet_same md e hp.2 h1
      obtain ⟨c, k1, k2⟩ := assignPat_order p hp.1 h2
      exact ⟨c, by rw [k1, q.1], k2⟩
    · exact assignPat_order p hp.1 h
  | .arr es, v, w, w', d, hp, h => by
    unfold Pat.Simple at hp; unfold Pat.names
    rw [assignPat] at h
    obtain ⟨o, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
    have e : w1 = w := by
      have : (arrayOf v w).2.2 = w := by cases v <;> simp only [arrayOf] <;> split <;> rfl
      rw [h1] at this; exact this
    subst e; exact assignElems_order es hp h2
  | .obj ps, v, w, w', d, hp, h => by
    unfold Pat.Simple at hp; unfold Pat.names
    rw [assignPat] at h
    obtain ⟨o, d1, w1, d2, h1, h2, _⟩ := of_bind_ok h
    have e : w1 = w := by
      have : (coercible v w).2.2 = w := by unfold coercible; split <;> rfl
      rw [h1] at this; exact this
    subst e; exact assignProps_order ps hp h2

theorem assignElems_order {md : Mode} : ∀ (es : Elems) {o i : Nat} {w w' : W} {d : List Dep}, es.Simple E →
    assignElems E md es o i w = (.ok (), d, w') → Order (es.names.filterMap (Root.store E)) w w'
  | .nil, o, i, w, w', d, hp, h => by
    rw [assignElems] at h; simp only [pure_eq, Prod.mk.injEq] at h; rw [← h.2.2]; exact .same rfl
  | .skip es, o, i, w, w', d, hp, h => by
    unfold Elems.Simple at hp; unfold Elems.names; rw [assignElems] at h; exact assignElems_order es hp h
  | .elem p es, o, i, w, w', d, hp, h => by
    unfold Elems.Simple at hp; unfold Elems.names
    rw [assignElems] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    obtain ⟨_, d2, w1, d3, h1, h2, _⟩ := of_bind_ok h
    simp only [Prod.mk.injEq] at h0; obtain ⟨_, _, rfl⟩ := h0
    rw [List.filterMap_append]
    exact (assignPat_order p hp.1 h1).append (assignElems_order es hp.2 h2)
  | .rest p, o, i, w, w', d, hp, h => by
    unfold Elems.Simple at hp; unfold Elems.names
    rw [assignElems] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    simp only [alloc, Prod.mk.injEq] at h0; obtain ⟨_, _, rfl⟩ := h0
    obtain ⟨c, k1, k2⟩ := assignPat_order p hp h
    exact ⟨c, k1, k2⟩

theorem assignProps_order {md : Mode} : ∀ (ps : Props) {v : JV} {u : List String} {w w' : W} {d : List Dep}, ps.Simple E →
    assignProps E md ps v u w = (.ok (), d, w') → Order (ps.names.filterMap (Root.store E)) w w'
  | .nil, v, u, w, w', d, hp, h => by
    rw [assignProps] at h; simp only [pure_eq, Prod.mk.injEq] at h; rw [← h.2.2]; exact .same rfl
  | .prop k p ps, v, u, w, w', d, hp, h => by
    unfold Props.Simple at hp; unfold Props.names
    rw [assignProps] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    obtain ⟨_, d2, w1, d3, h1, h2, _⟩ := of_bind_ok h
    have e : w0 = w := by
      have : (getKey v k w).2.2 = w := by cases v <;> rfl
      rw [h0] at this; exact this
    subst e
    rw [List.filterMap_append]
    exact (assignPat_order p hp.1 h1).append (assignProps_order ps hp.2 h2)
  | .rest p, v, u, w, w', d, hp, h => by
    unfold Props.Simple at hp; unfold Props.names
    rw [assignProps] at h
    obtain ⟨x, d0, w0, d1, h0, h, _⟩ := of_bind_ok h
    have e : w0.st = w.st := by
      have : (restObj v u w).2.2.st = w.st := by cases v <;> rfl
      rw [h0] at this; exact this
    obtain ⟨c, k1, k2⟩ := assignPat_order p hp h
    exact ⟨c, by rw [k1, e], k2⟩

end

end Pkg03Scoping06
end SvelteStdlib
