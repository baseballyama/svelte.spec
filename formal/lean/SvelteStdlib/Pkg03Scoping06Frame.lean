/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: what the evaluation of code keeps. Every evaluation is made
  of operations of the machine of Pkg03Scoping05, so its states are points of runs there
  (`eval_reach`), and only calls of `store.set` add calls of `set` to the log.
-/
import SvelteStdlib.Pkg03Scoping06

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

variable {E : Env} {α β : Type}

/-! ## Values -/

/-- The encoding loses no value. -/
theorem dec_enc (v : JV) : dec (enc v) = v := by
  cases v with
  | num x => cases x <;> rfl
  | big n =>
    have h : ("n" ++ n.repr).toList = 'n' :: n.repr.toList := by simp
    simp only [enc, dec, h, String.ofList_toList, Int.toInt?_repr, Option.getD_some]
  | str s =>
    have h : ("s" ++ s).toList = 's' :: s.toList := by simp
    simp only [enc, dec, h]
    split
    · rename_i e; exact absurd (List.cons.inj e).1 (by decide)
    · rename_i e; rw [← (List.cons.inj e).2, String.ofList_toList]
    · rename_i e; simp at e
  | _ => rfl

theorem enc_inj {a b : JV} (h : enc a = enc b) : a = b := by rw [← dec_enc a, h, dec_enc]

theorem enc_nullish (v : JV) : (enc v).nullish = v.nullish := by
  cases v with
  | num x => cases x <;> rfl
  | _ => rfl

theorem enc_object (v : JV) : (enc v).object = match v with | .obj o => some o | _ => none := by
  cases v with
  | num x => cases x <;> rfl
  | _ => rfl

/-- SafeEquals (sec-safeequals) on the values of this package: NaN is equal to itself, 0 to -0, and no object
    is equal to anything. -/
def JV.safeEq : JV → JV → Bool
  | .obj _, _ => false
  | .num (.int 0), .num .negz => true
  | .num .negz, .num (.int 0) => true
  | a, b => a = b

/-- The machine of Pkg03Scoping05 compares the encoded values as SafeEquals compares the values. -/
theorem enc_safeEq (a b : JV) : Pkg03Scoping05.safeEq (enc a) (enc b) = a.safeEq b := by
  have key : ∀ x y : JV, decide (enc x = enc y) = decide (x = y) := fun x y =>
    decide_eq_decide.2 ⟨enc_inj, fun h => by rw [h]⟩
  have big : ∀ (n m : Int), ("n" ++ n.repr = "n" ++ m.repr) ↔ n = m := fun n m =>
    ⟨fun h => by have := enc_inj (a := .big n) (b := .big m) (congrArg Val.str h); injection this, fun h => by rw [h]⟩
  have str : ∀ (n m : String), ("s" ++ n = "s" ++ m) ↔ n = m := fun n m =>
    ⟨fun h => by have := enc_inj (a := .str n) (b := .str m) (congrArg Val.str h); injection this, fun h => by rw [h]⟩
  have ns : ∀ (n : Int) (m : String), "n" ++ n.repr ≠ "s" ++ m := fun n m h => by
    have := enc_inj (a := .big n) (b := .str m) (congrArg Val.str h); injection this
  cases a with
  | num x =>
    cases b with
    | num y =>
      cases x with
      | int n =>
        cases y with
        | int m => simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, JV.safeEq]; rintro rfl rfl; rfl
        | negz =>
          by_cases h : n = 0
          · subst h; rfl
          · simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, h, JV.safeEq]
        | nan => simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, JV.safeEq]
      | negz =>
        cases y with
        | int m =>
          by_cases h : m = 0
          · subst h; rfl
          · simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, h, JV.safeEq]
        | negz => rfl
        | nan => rfl
      | nan => cases y <;> simp [enc, Pkg03Scoping05.safeEq, JV.safeEq]
    | _ => cases x <;> simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, JV.safeEq]
  | obj o => simp [enc, Pkg03Scoping05.safeEq, JV.safeEq]
  | _ =>
    cases b with
    | num y => cases y <;> simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, JV.safeEq]
    | _ => simp [enc, Pkg03Scoping05.safeEq, strictEq, Val.zero, JV.safeEq, big, str, ns, Ne.symm (ns _ _)]

/-! ## Computations -/

theorem bind_ok {m : M α} {f : α → M β} {w w1 : W} {a : α} {ds : List Dep} (h : m w = (.ok a, ds, w1)) :
    (m >>= f) w = ((f a w1).1, ds ++ (f a w1).2.1, (f a w1).2.2) := by
  show M.bind m f w = _
  unfold M.bind; rw [h]

theorem bind_err {m : M α} {f : α → M β} {w w1 : W} {e : Exn} {ds : List Dep} (h : m w = (.error e, ds, w1)) :
    (m >>= f) w = (.error e, ds, w1) := by
  show M.bind m f w = _
  unfold M.bind; rw [h]

/-- A computation that completes normally: its parts do. -/
theorem of_bind_ok {m : M α} {f : α → M β} {w w' : W} {b : β} {ds : List Dep} (h : (m >>= f) w = (.ok b, ds, w')) :
    ∃ a d1 w1 d2, m w = (.ok a, d1, w1) ∧ f a w1 = (.ok b, d2, w') ∧ ds = d1 ++ d2 := by
  rcases e : m w with ⟨r, d1, w1⟩
  cases r with
  | error x => rw [bind_err e] at h; simp at h
  | ok a =>
    rw [bind_ok e] at h
    rcases e2 : f a w1 with ⟨r2, d2, w2⟩
    rw [e2] at h; simp only [Prod.mk.injEq] at h
    exact ⟨a, d1, w1, d2, rfl, by rw [h.1, h.2.2] at e2; exact e2, h.2.1.symm⟩

theorem pure_eq (a : α) (w : W) : (pure a : M α) w = (.ok a, [], w) := rfl

/-! ## Properties of the world that every computation keeps -/

/-- The computation keeps the property `P` of the world. -/
def Keeps (P : W → Prop) (m : M α) : Prop := ∀ w, P w → P (m w).2.2

theorem Keeps.pure {P : W → Prop} (a : α) : Keeps P (Pure.pure a : M α) := fun _ h => h
theorem Keeps.throw {P : W → Prop} (e : Exn) : Keeps P (throw' e : M α) := fun _ h => h
theorem Keeps.lift {P : W → Prop} (x : Except Exn α) : Keeps P (lift x) := by
  cases x
  · exact .throw _
  · exact .pure _

theorem Keeps.bind {P : W → Prop} {m : M α} {f : α → M β} (h : Keeps P m) (k : ∀ a, Keeps P (f a)) : Keeps P (m >>= f) := by
  intro w hw
  have h1 := h w hw
  rcases e : m w with ⟨r, d, w1⟩
  rw [e] at h1
  cases r with
  | error x => rw [bind_err e]; exact h1
  | ok a => rw [bind_ok e]; exact k a w1 h1

theorem Keeps.ite {P : W → Prop} {c : Prop} [Decidable c] {m m' : M α} (h : Keeps P m) (h' : Keeps P m') :
    Keeps P (if c then m else m') := by split <;> assumption

/-- A property of the world that depends on the state of the machine and the effects only, and that the operations of
    a class of the machine keep. -/
structure Stable (E : Env) (A : Act → Prop) (P : W → Prop) : Prop where
  act : ∀ md a, A a → Keeps P (act E md a)
  data : ∀ (w : W) heap nobj loc coll, P w → P ⟨w.st, heap, nobj, loc, coll, w.eff⟩

/-- The operations of code that does not write: reads, evaluations of store subscriptions, and `console.log`. -/
def Act.silent : Act → Prop
  | .sig _ => True
  | .store _ _ _ => True
  | .say _ => True
  | _ => False

variable {A : Act → Prop} {P : W → Prop}

theorem Stable.mono {A B : Act → Prop} (h : Stable E A P) (k : ∀ a, B a → A a) : Stable E B P :=
  ⟨fun md a ha => h.act md a (k a ha), h.data⟩

theorem Stable.same (h : Stable E A P) {m : M α} (hm : ∀ w, ∃ heap nobj loc coll, (m w).2.2 = ⟨w.st, heap, nobj, loc, coll, w.eff⟩) :
    Keeps P m := by
  intro w hw; obtain ⟨a, b, c, d, e⟩ := hm w; rw [e]; exact h.data w _ _ _ _ hw

theorem keeps_getKey (h : Stable E A P) (v : JV) (k : String) : Keeps P (getKey v k) :=
  h.same fun w => ⟨w.heap, w.nobj, w.loc, w.coll, by cases v <;> rfl⟩
theorem keeps_putKey (h : Stable E A P) (v : JV) (k : String) (x : JV) : Keeps P (putKey v k x) :=
  h.same fun w => by cases v <;> exact ⟨_, _, _, _, rfl⟩
theorem keeps_getPath (h : Stable E A P) (ks : List String) : ∀ v, Keeps P (getPath v ks) := by
  induction ks with
  | nil => exact fun v => .pure v
  | cons k ks ih => exact fun v => (keeps_getKey h v k).bind ih
theorem keeps_alloc (h : Stable E A P) (o : Obj) : Keeps P (alloc o) := h.same fun w => ⟨_, _, _, _, rfl⟩
theorem keeps_arrayOf (h : Stable E A P) (v : JV) : Keeps P (arrayOf v) :=
  h.same fun w => ⟨w.heap, w.nobj, w.loc, w.coll, by cases v <;> simp only [arrayOf] <;> split <;> rfl⟩
theorem keeps_restObj (h : Stable E A P) (v : JV) (u : List String) : Keeps P (restObj v u) :=
  h.same fun w => by cases v <;> exact ⟨_, _, _, _, rfl⟩
theorem keeps_coercible (v : JV) : Keeps P (coercible v) := .ite (.throw _) (.pure _)
theorem keeps_collVal (b : Nat) : Keeps P (collVal b) := fun _ h => h

theorem keeps_refVal (h : Stable E A P) (hs : ∀ k, A (.sig k)) (md : Mode) (n : Nat) : Keeps P (refVal E md n) := by
  unfold refVal; split
  · exact .pure _
  · exact h.act _ _ (hs _)
  · exact fun _ h => h

theorem keeps_readSub (h : Stable E A P) (hs : ∀ k, A (.sig k)) (hg : ∀ i n v, A (.store i n v)) (md : Mode) (n : Nat) : Keeps P (readSub E md n) :=
  (keeps_refVal h hs md n).bind fun s => (h.act _ _ (hg _ _ _)).bind fun x => .pure _

theorem keeps_readBase (h : Stable E A P) (hs : ∀ k, A (.sig k)) (hg : ∀ i n v, A (.store i n v)) (md : Mode) (b : Base) : Keeps P (readBase E md b) := by
  cases b with
  | sub n => exact keeps_readSub h hs hg md n
  | loc x => exact fun _ h => h
  | sig k => exact (h.act _ _ (hs _)).bind fun x => .pure _
  | name n => exact (keeps_refVal h hs md n).bind fun x => .pure _
  | item b => exact (keeps_collVal _).bind fun c => keeps_getPath h _ _

theorem keeps_readPlace (h : Stable E A P) (hs : ∀ k, A (.sig k)) (hg : ∀ i n v, A (.store i n v)) (md : Mode) (p : Place) : Keeps P (readPlace E md p) :=
  (keeps_readBase h hs hg md p.base).bind fun v => keeps_getPath h _ v

theorem keeps_readRoot (h : Stable E A P) (hs : ∀ k, A (.sig k)) (hg : ∀ i n v, A (.store i n v)) (md : Mode) (r : Root) : Keeps P (readRoot E md r) := by
  cases r with
  | base b => exact keeps_readBase h hs hg md b
  | prop p => exact keeps_readPlace h hs hg md _

/-- The computations of a way to get the new value keep `P`. -/
def How.Keeps (P : W → Prop) : How → Prop
  | .eq rhs => Pkg03Scoping06.Keeps P rhs
  | .upd f => ∀ v, Pkg03Scoping06.Keeps P (f v)

theorem keeps_compute {old : M JV} {h : How} (ho : Keeps P old) (hh : h.Keeps P) : Keeps P (compute old h) := by
  cases h with
  | eq rhs => exact Keeps.bind hh fun v => .pure _
  | upd f => exact ho.bind hh

theorem keeps_assignKey (s : Stable E A P) {h : How} (hh : h.Keeps P) (v : JV) (k : String) : Keeps P (assignKey h v k) :=
  (keeps_compute (keeps_getKey s v k) hh).bind fun x => .ite ((keeps_putKey s v k _).bind fun _ => .pure _) (.pure _)

theorem keeps_assignMem (s : Stable E A P) {h : How} (hh : h.Keeps P) (ks : List String) : ∀ v k, Keeps P (assignMem h v k ks) := by
  induction ks with
  | nil => exact fun v k => keeps_assignKey s hh v k
  | cons k' ks ih => exact fun v k => (keeps_getKey s v k).bind fun x => ih x k'

theorem keeps_how {J : Js} {op : AOp} {rhs : M JV} (h : Keeps P rhs) : (op.how J rhs).Keeps P := by
  cases op with
  | eq => exact h
  | bin op => exact fun v => h.bind fun r => (Keeps.lift _).bind fun x => .pure _
  | and => exact fun v => .ite (h.bind fun r => .pure _) (.pure _)
  | or => exact fun v => .ite (.pure _) (h.bind fun r => .pure _)
  | nullish => exact fun v => .ite (h.bind fun r => .pure _) (.pure _)

theorem keeps_updHow {J : Js} {inc pre : Bool} : (updHow J inc pre).Keeps P := fun v => (Keeps.lift _).bind fun x => .pure _

/-! ### All code -/

section All
variable (s : Stable E (fun _ => True) P)
include s

theorem keeps_setStore (md : Mode) (x : Val) (v : JV) : Keeps P (setStore E md x v) := by
  unfold setStore; split
  · exact (s.act _ _ trivial).bind fun _ => .pure _
  · exact .throw _

theorem keeps_assignSub (md : Mode) {h : How} (hh : h.Keeps P) (n : Nat) (path : List String) : Keeps P (assignSub E md h n path) := by
  have r := fun md => keeps_readSub s (fun _ => trivial) (fun _ _ _ => trivial) md n
  cases path with
  | nil =>
    exact (keeps_refVal s (fun _ => trivial) md n).bind fun x => (keeps_compute (r md) hh).bind fun y =>
      .ite ((keeps_setStore s _ _ _).bind fun _ => .pure _) (.pure _)
  | cons k ks =>
    exact (keeps_refVal s (fun _ => trivial) md n).bind fun x => (r _).bind fun root => (keeps_assignMem s hh ks root k).bind fun v =>
      (r _).bind fun cur => (keeps_setStore s _ _ _).bind fun _ => .pure _

theorem keeps_invalidate (md : Mode) (o : Option Nat) : Keeps P (invalidate E md o) := by
  cases o with
  | none => exact .pure _
  | some n =>
    exact (keeps_refVal s (fun _ => trivial) _ n).bind fun x => .ite (.pure _)
      ((keeps_readSub s (fun _ => trivial) (fun _ _ _ => trivial) _ n).bind fun cur => keeps_setStore s _ _ _)

theorem keeps_assignItem (md : Mode) {h : How} (hh : h.Keeps P) (b : Nat) (path : List String) : Keeps P (assignItem E md h b path) :=
  (keeps_collVal _).bind fun c => (keeps_assignMem s hh _ c _).bind fun v => (keeps_invalidate s md _).bind fun _ => .pure _

theorem keeps_writeVar (md : Mode) (b : Base) (v : JV) : Keeps P (writeVar E md b v) := by
  cases b with
  | loc x => exact s.same fun w => ⟨_, _, _, _, rfl⟩
  | sig k => exact (s.act _ _ trivial).bind fun _ => .pure _
  | name n =>
    unfold writeVar; dsimp only; split
    · exact .throw _
    · exact (s.act _ _ trivial).bind fun _ => .pure _
    · exact s.same fun w => ⟨_, _, _, _, rfl⟩
  | sub n => exact .throw _
  | item b => exact .throw _

theorem keeps_assignVar (md : Mode) {h : How} (hh : h.Keeps P) (b : Base) (path : List String) : Keeps P (assignVar E md h b path) := by
  have r := keeps_readBase s (fun _ => trivial) (fun _ _ _ => trivial) md b
  cases path with
  | nil => exact (keeps_compute r hh).bind fun x => .ite ((keeps_writeVar s md b _).bind fun _ => .pure _) (.pure _)
  | cons k ks => exact r.bind fun root => keeps_assignMem s hh ks root k

theorem keeps_assignBase (md : Mode) {h : How} (hh : h.Keeps P) (b : Base) (path : List String) : Keeps P (assignBase E md h b path) := by
  cases b with
  | sub n => exact keeps_assignSub s md hh n path
  | item b => exact keeps_assignItem s md hh b path
  | loc x => exact keeps_assignVar s md hh _ path
  | sig k => exact keeps_assignVar s md hh _ path
  | name n => exact keeps_assignVar s md hh _ path

theorem keeps_bindSet (md : Mode) (p : Place) (v : JV) : Keeps P (bindSet E md p v) :=
  keeps_assignBase s md (h := .eq (pure v)) (Keeps.pure v) _ _

theorem keeps_assignProp (md : Mode) {h : How} (hh : h.Keeps P) (p : Nat) (path : List String) : Keeps P (assignProp E md h p path) := by
  have r := keeps_readPlace s (fun _ => trivial) (fun _ _ _ => trivial) md (E.prop p)
  cases path with
  | nil => exact (keeps_compute r hh).bind fun x => .ite ((keeps_bindSet s md _ _).bind fun _ => .pure _) (.pure _)
  | cons k ks =>
    refine r.bind fun root => (keeps_assignMem s hh ks root k).bind fun v => ?_
    split
    · rename_i e
      exact r.bind fun cur => (keeps_bindSet s md _ _).bind fun _ => .pure _
    · exact .pure _

theorem keeps_assignTo (md : Mode) {h : How} (hh : h.Keeps P) (r : Root) (path : List String) : Keeps P (assignTo E md h r path) := by
  cases r with
  | base b => exact keeps_assignBase s md hh b path
  | prop p => exact keeps_assignProp s md hh p path

theorem keeps_logged (md : Mode) {m : M JV} (hm : Keeps P m) : Keeps P (logged E md m) := by
  intro w hw; exact s.act md _ trivial _ (hm w hw)

theorem keeps_iterates (keys : Bool) (v : JV) : Keeps P (iterates keys v) :=
  s.same fun w => ⟨w.heap, w.nobj, w.loc, w.coll, by cases v <;> simp only [iterates] <;> split <;> (first | rfl | (split <;> rfl))⟩

omit s in
theorem keeps_loop {f : JV → M Unit} (hf : ∀ v, Keeps P (f v)) (l : List JV) : Keeps P (loop f l) := by
  induction l with
  | nil => exact .pure _
  | cons v l ih => exact (hf v).bind fun _ => ih

mutual

/-- The evaluation of any code keeps a property that the operations of the machine and the end of an instance
    keep. -/
theorem keeps_eval (hc : ∀ (w : W) i, P w → P { w with st := close E.cfg i w.st }) (md : Mode) : ∀ e : Expr, Keeps P (eval E md e)
  | .lit v => by unfold eval; exact .pure _
  | .get r => by unfold eval; exact keeps_readRoot s (fun _ => trivial) (fun _ _ _ => trivial) md r
  | .mem e k => by unfold eval; exact (keeps_eval hc md e).bind fun v => keeps_getKey s v k
  | .assign op r path e => by unfold eval; exact keeps_assignTo s md (keeps_how (keeps_eval hc md e)) r path
  | .update inc pre r path => by unfold eval; exact keeps_assignTo s md keeps_updHow r path
  | .destr p e => by unfold eval; exact (keeps_eval hc md e).bind fun v => (keeps_assignPat hc md p v).bind fun _ => .pure _
  | .forHead keys p e body => by
    unfold eval
    exact (keeps_eval hc md e).bind fun v => (keeps_iterates s keys v).bind fun l =>
      (keeps_loop (fun x => (keeps_assignPat hc md p x).bind fun _ => (keeps_eval hc md body).bind fun _ => .pure _) l).bind fun _ => .pure _
  | .seq a b => by unfold eval; exact (keeps_eval hc md a).bind fun _ => keeps_eval hc md b
  | .say e => by unfold eval; exact keeps_logged s md (keeps_eval hc md e)
  | .set x e => by unfold eval; exact (keeps_eval hc md e).bind fun v => (keeps_setStore s md _ v).bind fun _ => .pure _
  | .each b e => by unfold eval; exact (keeps_eval hc md e).bind fun v => s.same fun w => ⟨_, _, _, _, rfl⟩
  | .comp i body => by
    unfold eval; intro w hw
    have h := keeps_eval hc md body w hw
    unfold rendered; dsimp only; split
    · exact hc _ i h
    · dsimp only; split
      · exact hc _ i h
      · exact h

theorem keeps_assignPat (hc : ∀ (w : W) i, P w → P { w with st := close E.cfg i w.st }) (md : Mode) : ∀ (p : Pat) (v : JV), Keeps P (assignPat E md p v)
  | .tgt r path, v => by unfold assignPat; exact (keeps_assignTo s md (h := .eq (pure v)) (Keeps.pure v) r path).bind fun _ => .pure _
  | .dflt p e, v => by
    unfold assignPat
    exact .ite ((keeps_eval hc md e).bind fun d => keeps_assignPat hc md p d) (keeps_assignPat hc md p v)
  | .arr es, v => by unfold assignPat; exact (keeps_arrayOf s v).bind fun o => keeps_assignElems hc md es o 0
  | .obj ps, v => by unfold assignPat; exact (keeps_coercible v).bind fun _ => keeps_assignProps hc md ps v []

theorem keeps_assignElems (hc : ∀ (w : W) i, P w → P { w with st := close E.cfg i w.st }) (md : Mode) : ∀ (es : Elems) (o i : Nat), Keeps P (assignElems E md es o i)
  | .nil, _, _ => by unfold assignElems; exact .pure _
  | .skip es, o, i => by unfold assignElems; exact keeps_assignElems hc md es o (i + 1)
  | .elem p es, o, i => by
    unfold assignElems
    exact Keeps.bind (fun _ h => h) fun v => (keeps_assignPat hc md p v).bind fun _ => keeps_assignElems hc md es o (i + 1)
  | .rest p, o, i => by
    unfold assignElems
    exact Keeps.bind (s.same fun w => ⟨_, _, _, _, rfl⟩) fun v => keeps_assignPat hc md p v

theorem keeps_assignProps (hc : ∀ (w : W) i, P w → P { w with st := close E.cfg i w.st }) (md : Mode) : ∀ (ps : Props) (v : JV) (u : List String), Keeps P (assignProps E md ps v u)
  | .nil, _, _ => by unfold assignProps; exact .pure _
  | .prop k p ps, v, u => by
    unfold assignProps
    exact (keeps_getKey s v k).bind fun x => (keeps_assignPat hc md p x).bind fun _ => keeps_assignProps hc md ps v (k :: u)
  | .rest p, v, u => by unfold assignProps; exact (keeps_restObj s v u).bind fun x => keeps_assignPat hc md p x

end

end All

/-! ## Points of runs -/

theorem reach_note {cfg : Cfg} {st : St} (h : Reach cfg st) {e : Ev} (he : e.plain = true) : Reach cfg (note e st) := by
  obtain ⟨C, sig, cur, h⟩ := h; exact ⟨C, sig, cur, .note st e he h⟩

theorem reach_close {cfg : Cfg} {st : St} (h : Reach cfg st) (i : Nat) : Reach cfg (close cfg i st) := by
  obtain ⟨C, sig, cur, h⟩ := h; exact ⟨C, sig, cur, .close st i h⟩

theorem reach_doAct {cfg : Cfg} {st : St} (h : Reach cfg st) (md : Mode) (a : Act) :
    Reach cfg (doAct cfg (readDer cfg cfg.nDer) md a st).2.2 := by
  have k := h.exec md (.act a fun _ => .ret .undef)
  exact k

theorem reach_stable : Stable E (fun _ => True) (fun w => Reach E.cfg w.st) :=
  ⟨fun md a _ w h => reach_doAct h md a, fun _ _ _ _ _ h => h⟩

/-- Every state of the evaluation of code is a point of a run of the machine of Pkg03Scoping05, whose theorems
    therefore hold there. -/
theorem eval_reach (md : Mode) (e : Expr) {w : W} (h : Reach E.cfg w.st) : Reach E.cfg (eval E md e w).2.2.st :=
  keeps_eval reach_stable (fun _ i h => reach_close h i) md e w h

theorem grow_doAct (cfg : Cfg) (md : Mode) (a : Act) (st : St) : Grow st (doAct cfg (readDer cfg cfg.nDer) md a st).2.2 := by
  have k := (steps_execAll (cfg := cfg) (C := [.act a fun _ => .ret .undef]) md (.act a fun _ => .ret .undef) st
    fun b hb => .code _ (by simp) hb).grow
  exact k

theorem grow_stable (a : St) : Stable E (fun _ => True) (fun w => Grow a w.st) :=
  ⟨fun md x _ w h => h.trans (grow_doAct _ md x _), fun _ _ _ _ _ h => h⟩

theorem eval_grow (md : Mode) (e : Expr) (w : W) : Grow w.st (eval E md e w).2.2.st :=
  keeps_eval (grow_stable w.st) (fun _ i h => h.trans (grow_close _ i _)) md e w (Grow.refl _)

theorem eff_stable (f : Nat → Eff) : Stable E (fun _ => True) (fun w => w.eff = f) :=
  ⟨fun md x _ w h => h, fun _ _ _ _ _ h => h⟩

theorem eval_eff (md : Mode) (e : Expr) (w : W) : (eval E md e w).2.2.eff = w.eff :=
  keeps_eval (eff_stable w.eff) (fun _ i h => h) md e w rfl

/-! ## Calls of `set` -/

/-- The calls of `store.set` in a log, with the store and the value, newest first. -/
def Ev.setOf : Ev → Option (Nat × Val)
  | .setCall s v => some (s, v)
  | _ => none

def calls (st : St) : List (Nat × Val) := st.log.filterMap Ev.setOf

theorem fromStore_setOf {l : List Ev} (h : ∀ e ∈ l, e.fromStore = true) : l.filterMap Ev.setOf = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he; have := h e he; cases e <;> simp_all [Ev.fromStore, Ev.setOf]

/-- The log gets no call of `set`. -/
def NoSet (a b : St) : Prop := calls b = calls a

theorem NoSet.trans {a b c : St} (h : NoSet a b) (k : NoSet b c) : NoSet a c := Eq.trans k h
theorem NoSet.log {a b : St} (h : b.log = a.log) : NoSet a b := by unfold NoSet calls; rw [h]
theorem noSet_note {e : Ev} (st : St) (h : Ev.setOf e = none) : NoSet st (note e st) := by
  unfold NoSet calls note; simp [List.filterMap_cons, h]
theorem noSet_frame {a b : St} (h : SFrame a b) : NoSet a b := by
  obtain ⟨l, h1, h2⟩ := h.log
  unfold NoSet calls; rw [h1, List.filterMap_append, fromStore_setOf h2]; rfl

theorem noSet_callUnsub (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : NoSet st (callUnsub cfg md h st).2.2 := by
  unfold callUnsub; dsimp only; split
  · exact NoSet.log rfl
  · exact ((NoSet.log rfl : NoSet st (setSub st h _)).trans (noSet_note _ rfl)).trans (noSet_frame (sexec_frame _ _ _ _ _ _))

theorem noSet_release (cfg : Cfg) (md : Mode) (i n : Nat) (st : St) : NoSet st (release cfg md i n st).2.2 := by
  unfold release; dsimp only; split
  · rfl
  · exact (NoSet.log rfl : NoSet st (setRec st i n _)).trans (noSet_callUnsub _ _ _ _)

theorem noSet_subscribeTo (cfg : Cfg) (md : Mode) (h : Nat) (st : St) : NoSet st (subscribeTo cfg md h st).2.2 := by
  unfold subscribeTo; dsimp only; split
  · have k := noSet_frame (sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st)
    split
    · exact k
    · exact k
    · exact k.trans (NoSet.log rfl)
  · rfl

theorem noSet_peek (cfg : Cfg) (md : Mode) (i n s : Nat) (st : St) : NoSet st (peek cfg md i n s st).2.2 := by
  have k := ((NoSet.log rfl : NoSet st (newSub st i n s true)).trans (noSet_note (e := .peek st.nsub s) _ rfl)).trans (noSet_subscribeTo cfg md st.nsub _)
  unfold peek; dsimp only
  split <;> rename_i e1 <;> rw [e1] at k
  · exact k
  · rename_i st1
    have k2 := noSet_callUnsub cfg md st.nsub st1
    split <;> rename_i e2 <;> rw [e2] at k2 <;> exact k.trans k2

theorem noSet_reopen (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) :
    NoSet st (reopen cfg md i n v ds st).2.2 := by
  have c : NoSet st (clearRec i n v st) := by
    unfold clearRec
    exact ((NoSet.log rfl : NoSet st (setRec (silent st (.rcd i n) .undef) i n ⟨v, none, none⟩)).trans (noSet_note _ rfl)).trans (noSet_note _ rfl)
  unfold reopen; split
  · split <;> exact c
  · rename_i s _
    have o : NoSet st (openRec cfg i n s st) := by
      unfold openRec; dsimp only
      refine ((NoSet.log ?_ : NoSet st _).trans (noSet_note _ rfl)).trans (noSet_note _ rfl)
      split <;> rfl
    have k := o.trans (noSet_subscribeTo cfg md st.nsub _)
    dsimp only
    split <;> rename_i e1 <;> rw [e1] at k
    · exact k
    · exact k.trans (NoSet.log rfl)

/-- An evaluation of a store subscription calls no `set`. -/
theorem noSet_storeGet (cfg : Cfg) (md : Mode) (i n : Nat) (v : Val) (st : St) : NoSet st (storeGet cfg md i n v st).2.2 := by
  have t : NoSet st (touch i n st) := NoSet.log (touch_eq st i n).2.2.2.2.1
  unfold storeGet; dsimp only; split
  · rfl
  · split
    · split
      · exact t
      · split
        · exact t.trans (noSet_peek _ _ _ _ _ _)
        · exact t
    · split
      · exact t.trans (noSet_note _ rfl)
      · have k := (t.trans (noSet_note (e := .change i n v) _ rfl)).trans (noSet_release cfg md i n _)
        split <;> rename_i e1 <;> rw [e1] at k
        · exact k
        · exact k.trans (noSet_reopen _ _ _ _ _ _ _)

/-- Reads, evaluations of store subscriptions and `console.log` call no `set`. -/
theorem calls_stable (l : List (Nat × Val)) : Stable E Act.silent (fun w => calls w.st = l) := by
  refine ⟨fun md a ha w h => ?_, fun _ _ _ _ _ h => h⟩
  cases a with
  | sig k => exact h
  | store i n v => exact Eq.trans (noSet_storeGet E.cfg md i n v w.st) h
  | say v => exact Eq.trans (noSet_note (e := .say v) w.st rfl) h
  | _ => exact absurd ha (by simp [Act.silent])

end Pkg03Scoping06
end SvelteStdlib
