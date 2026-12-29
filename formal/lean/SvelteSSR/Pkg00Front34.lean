/-
  Annex D.7 (SvelteSSR), work package 00-front-34: a hydrated component is the mounted one (conformance.profile.hydration).

  The program that `hydrate` runs and the one that `mount` runs differ in the first value of one variable, the flag `AppY.hyVar`, which the first run of an
  `{#await}` and of a boundary with a `pending` snippet read (package 00-front-26). `Sto.off i x` gives the flag, the variable number `i` of the root
  instance, the value `x v` in place of `v`. This file shows that every function of the machine that runs while content is created does the same whatever the flag is, if no expression of
  the tree names the flag (`OkN`), and that the tree afterwards does not name it either. `Pkg00Front34Start.lean` draws the conclusions for `hydrate`.

  What is needed of the machine are the lemmas `*_off`, one for each function of packages 00-front-22 and 00-front-26: a change of the machine has to repair only these.
-/
import SvelteSSR.Pkg00Front31

namespace SvelteSSR.Pkg00Front34

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23 SvelteSSR.Pkg00Front26
open SvelteSSR.Pkg00Front11 hiding inst instL Made

set_option autoImplicit false

/-! ## Expressions that do not name the flag -/

/-- The flag: the variable number `i` of the root instance. -/
abbrev flag (i : Nat) : Src := ([], i)

/-- The source is neither the flag nor a variable of the root instance before it (there is none: they are props). -/
def OkS (i : Nat) (s : Src) : Prop := s.1 = [] → i < s.2

/-- The expression does not name the flag. -/
def OkE (i : Nat) : CE → Prop
  | .lit _ => True
  | .get s => OkS i s
  | .memo _ e | .prop e | .nth e _ | .un _ e => OkE i e
  | .add a b | .cat a b | .eq a b => OkE i a ∧ OkE i b
  | .cond c a b => OkE i c ∧ OkE i a ∧ OkE i b

/-- The statement neither. -/
def OkA (i : Nat) : CAct → Prop
  | .log _ e => OkE i e
  | .set s e => OkS i s ∧ OkE i e
  | .skip => True

/-- The expression is the flag, also as an instance gets it. -/
def IsF (i : Nat) : CE → Prop
  | .get s => s = flag i
  | .prop c => IsF i c
  | _ => False

/-- The scope has the flag at its place, and nothing else in it names the flag. -/
structure OkV (i : Nat) (env : Env) : Prop where
  at_ : ∃ c, env[i]? = some c ∧ IsF i c
  other : ∀ (j : Nat) (c : CE), j ≠ i → env[j]? = some c → OkE i c

theorem OkV.len {i : Nat} {env : Env} (h : OkV i env) : i < env.length := by
  obtain ⟨c, h, _⟩ := h.at_; exact (List.getElem?_eq_some_iff.mp h).1

theorem get_ne {i : Nat} {s : Src} (h : OkS i s) : CE.get s ≠ .get (flag i) := by
  intro e; cases e; exact absurd (h rfl) (Nat.lt_irrefl _)

/-! ## The flag in the store -/

/-- The store with the value `x v` of the flag in place of `v`. The flag is not a signal of the document: nothing else changes, no version and no list of reactions. -/
def _root_.SvelteSSR.Pkg00Front22.Sto.off (i : Nat) (x : V → V) (S : Sto) : Sto := { S with val := fun c => if c = .get (flag i) then x (S.val c) else S.val c }

/-- The two values of the flag are both `true` or both something else, which is all that the first value of a staged `$effect.pre` asks (`Pkg00Front26.prgScript`). -/
class Same (x : V → V) : Prop where
  same : ∀ v, (x v).v = .bool true ↔ v.v = .bool true

section
variable {i : Nat} {x : V → V}

@[simp] theorem off_ver (S : Sto) : (S.off i x).ver = S.ver := rfl
@[simp] theorem off_dd (S : Sto) : (S.off i x).dd = S.dd := rfl
@[simp] theorem off_now (S : Sto) : (S.off i x).now = S.now := rfl
@[simp] theorem off_ed (S : Sto) : (S.off i x).ed = S.ed := rfl

theorem off_val {S : Sto} {c : CE} (h : c ≠ .get (flag i)) : (S.off i x).val c = S.val c := by simp [Sto.off, h]

theorem off_get {S : Sto} {s : Src} (h : OkS i s) : (S.off i x).val (.get s) = S.val (.get s) := off_val (get_ne h)

theorem off_memo {S : Sto} {s : Src} {e : CE} : (S.off i x).val (.memo s e) = S.val (.memo s e) := off_val (by simp)

theorem put_off (S : Sto) {c : CE} (h : c ≠ .get (flag i)) (y : V) : (S.off i x).put c y = (S.put c y).off i x := by
  unfold Sto.put Sto.off
  congr 1
  funext d
  by_cases h1 : d = c
  · subst h1; simp [h]
  · simp [h1]

theorem set_off (S : Sto) {c : CE} (h : c ≠ .get (flag i)) (y : V) : (S.off i x).set c y = ((S.set c y).1.off i x, (S.set c y).2) := by
  unfold Sto.set
  rw [off_val h]
  split
  · rfl
  · rw [put_off S h]

theorem commit_off {c : CE} (h : c ≠ .get (flag i)) (S : Sto) (q : V × Deps) : Pkg00Front22.commit c (S.off i x, q) = (Pkg00Front22.commit c (S, q)).off i x := by
  unfold Pkg00Front22.commit
  dsimp only
  rw [off_val h, off_dd, put_off S h]
  split <;> rfl

/-- The operations of the table do not see the flag. -/
def TblOff (i : Nat) (x : V → V) (T : Tbl) : Prop := ∀ c S, T.op c (S.off i x) = (T.op c S).off i x

theorem TblOff.eq {T : Tbl} (h : TblOff i x T) (c : CE) (S : Sto) : T.op c (S.off i x) = (T.op c S).off i x := h c S

theorem ev_off {T : Tbl} (hT : TblOff i x T) : ∀ {e : CE} (S : Sto), OkE i e → ev T e (S.off i x) = ((ev T e S).1.off i x, (ev T e S).2)
  | .lit _, _, _ => rfl
  | .get s, S, h => by simp only [ev, off_ver, off_get h]
  | .memo s e, S, _ => by simp only [ev, hT.eq, off_memo, off_ver]
  | .prop e, S, h => by simp only [ev]; exact ev_off hT (e := e) S h
  | .nth e _, S, h => by simp only [ev]; rw [ev_off hT (e := e) S h]
  | .un _ e, S, h => by simp only [ev]; rw [ev_off hT (e := e) S h]
  | .add a b, S, h | .cat a b, S, h | .eq a b, S, h => by simp only [ev]; rw [ev_off hT (e := a) S h.1]; dsimp only; rw [ev_off hT (e := b) _ h.2]
  | .cond c a b, S, h => by
    simp only [ev]; rw [ev_off hT (e := c) S h.1]; dsimp only
    split
    · rw [ev_off hT (e := a) _ h.2.1]
    · rw [ev_off hT (e := b) _ h.2.2]

theorem chk_off {T : Tbl} (hT : TblOff i x T) : ∀ (ds : Deps) (S : Sto), chk T ds (S.off i x) = ((chk T ds S).1.off i x, (chk T ds S).2)
  | [], _ => rfl
  | d :: ds, S => by
    simp only [chk, hT.eq, off_ver]
    split
    · exact chk_off hT ds _
    · rfl

theorem bring_off {T : Tbl} (hT : TblOff i x T) {c e : CE} (hc : c ≠ .get (flag i)) (he : OkE i e) (S : Sto) : bring T c e (S.off i x) = (bring T c e S).off i x := by
  cases hd : S.dd c with
  | none =>
    have hd' : (S.off i x).dd c = none := hd
    simp only [bring, hd, hd', ite_true]; rw [ev_off hT _ he, commit_off hc]
  | some ds =>
    have hd' : (S.off i x).dd c = some ds := hd
    simp only [bring, hd, hd', chk_off hT]
    split
    · rw [ev_off hT _ he, commit_off hc]
    · rfl

theorem tbl_nil : TblOff i x [] := fun _ _ => rfl

theorem tbl_append {T T' : Tbl} (h : TblOff i x T) (k : TblOff i x T') : TblOff i x (T ++ T') := by
  intro c S
  have h := h c S; have k := k c S
  unfold Tbl.op at *
  rw [lookup_append]
  cases hl : List.lookup c T with
  | none => simpa [hl] using k
  | some f => simpa [hl] using h

theorem subs_off : ∀ {e : CE}, OkE i e → TblOff i x (subs e)
  | .lit _, _ | .get _, _ => tbl_nil
  | .memo s e, h => by
    unfold subs; split
    · exact tbl_nil
    · intro c S
      have ih := subs_off (e := e) h
      show ((List.lookup c ((CE.memo s e, bring (subs e) (.memo s e) e) :: subs e)).getD id) _ = _
      rw [show Tbl.op _ c S = ((List.lookup c ((CE.memo s e, bring (subs e) (.memo s e) e) :: subs e)).getD id) S from rfl]
      simp only [List.lookup]
      split
      · exact bring_off ih (c := .memo s e) (e := e) (by simp) h S
      · exact ih c S
  | .prop e, h | .nth e _, h | .un _ e, h => by unfold subs; exact subs_off (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by unfold subs; exact tbl_append (subs_off h.1) (subs_off h.2)
  | .cond c a b, h => by unfold subs; exact tbl_append (tbl_append (subs_off h.1) (subs_off h.2.1)) (subs_off h.2.2)

/-- **An evaluation does not see the flag**, if the expression does not name it. -/
theorem run_off {e : CE} (h : OkE i e) (S : Sto) : Pkg00Front22.run e (S.off i x) = ((Pkg00Front22.run e S).1.off i x, (Pkg00Front22.run e S).2) := ev_off (subs_off h) S h

theorem isF_run {c : CE} (h : IsF i c) (T : Tbl) (S : Sto) : ev T c S = (S, S.val (.get (flag i)), [(.get (flag i), S.ver (.get (flag i)))]) := by
  induction c with
  | get s => cases h; rfl
  | prop c ih => simp only [ev]; exact ih h
  | _ => cases h

/-- The first value of the cell of a staged `$effect.pre`: whether the flag is `true`. -/
def stageC : CE → Option CE
  | .cond (.eq c (.lit (.bool true))) (.lit (.num 3)) (.lit .undef) => some c
  | _ => none

/-- **It is the same for two flags that are not `true`.** -/
theorem run_stage [hx : Same x] {e c : CE} (he : stageC e = some c) (h : IsF i c) (S : Sto) :
    Pkg00Front22.run e (S.off i x) = ((Pkg00Front22.run e S).1.off i x, (Pkg00Front22.run e S).2) := by
  unfold stageC at he
  split at he
  · cases he
    have h1 : ((S.off i x).val (.get (flag i))) = x (S.val (.get (flag i))) := by simp [Sto.off]
    have h2 : ∀ a : V, a.same ⟨.bool true, none⟩ = decide (a.v = .bool true) := fun a => by
      unfold V.same
      by_cases h : a.v = .bool true
      · simp [h, Val.isArr]
      · simp [h]
    have h3 : (x (S.val (.get (flag i)))).same ⟨.bool true, none⟩ = (S.val (.get (flag i))).same ⟨.bool true, none⟩ := by
      rw [h2, h2]; exact decide_eq_decide.mpr (hx.same _)
    unfold Pkg00Front22.run
    simp only [ev, isF_run h, h1, h3, off_ver]
    split <;> rfl
  · cases he

/-! ## Marks and lists of reactions -/

theorem hitT_off (S : Sto) (ws : List CE) : ∀ e : CE, hitT (S.off i x) ws e = hitT S ws e
  | .lit _ | .get _ => rfl
  | .memo s e => by unfold hitT; rw [hitT_off S ws e]; rfl
  | .prop e | .nth e _ | .un _ e => by unfold hitT; exact hitT_off S ws e
  | .add a b | .cat a b | .eq a b => by unfold hitT; rw [hitT_off S ws a, hitT_off S ws b]
  | .cond c a b => by unfold hitT; rw [hitT_off S ws c, hitT_off S ws a, hitT_off S ws b]

@[simp] theorem hits_off (S : Sto) (ws : List CE) (e : CE) (ds : Deps) : hits (S.off i x) ws e ds = hits S ws e ds := by unfold hits; rw [hitT_off]

@[simp] theorem markM_off (p : Phase) (S : Sto) (ws : List CE) : markM p (S.off i x) ws = markM p S ws := by
  unfold markM Eff.mark; simp only [hits_off]

theorem conT_off (S : Sto) : ∀ e : CE, conT (S.off i x) e = conT S e
  | .lit _ | .get _ => rfl
  | .memo s e => by unfold conT; rw [conT_off S e]; rfl
  | .prop e | .nth e _ | .un _ e => by unfold conT; exact conT_off S e
  | .add a b | .cat a b | .eq a b => by unfold conT; rw [conT_off S a, conT_off S b]
  | .cond c a b => by unfold conT; rw [conT_off S c, conT_off S a, conT_off S b]

theorem edgesOf_off {α : Type} (S : Sto) (L : Path) (born : Nat) (f : α → CE × Eff) : ∀ (xs : List α) (j : Nat), edgesOf (S.off i x) L born f j xs = edgesOf S L born f j xs
  | [], _ => rfl
  | a :: xs, j => by simp only [edgesOf, touchE, conT_off, edgesOf_off S L born f xs]

mutual
theorem edges_off (S : Sto) : ∀ (n : Nd) (L : Path) (born : Nat), n.edges (S.off i x) L born = n.edges S L born
  | .text r, L, born => by simp only [Nd.edges, edgesOf_off]
  | .el _ as _ kids, L, born => by simp only [Nd.edges, edgesOf_off, edgesL_off S kids]
  | .blk _ L' _ n _ r items, L, born => by simp only [Nd.edges, touchE, conT_off, edgesI_off S items]
  | .item k n _ _ kids, L, born => by simp only [Nd.edges, edgesL_off S kids]
  | .inst L' n pres tpl lates, L, born => by simp only [Nd.edges, edgesOf_off, edgesL_off S tpl]

theorem edgesL_off (S : Sto) : ∀ (ns : List Nd) (L : Path) (born j : Nat), edgesL (S.off i x) L born j ns = edgesL S L born j ns
  | [], _, _, _ => rfl
  | n :: ns, L, born, j => by simp only [edgesL, edges_off S n, edgesL_off S ns]

theorem edgesI_off (S : Sto) : ∀ (ns : List Nd) (L : Path), edgesI (S.off i x) L ns = edgesI S L ns
  | [], _ => rfl
  | n :: ns, L => by simp only [edgesI, edges_off S n, edgesI_off S ns]
end

theorem sync_off (S : Sto) (n : Nd) : (S.off i x).sync n = (S.sync n).off i x := by
  unfold Sto.sync Nd.links; simp only [edges_off]; rfl

theorem freshT_off (S : Sto) : ∀ e : CE, freshT (S.off i x) e = freshT S e
  | .lit _ | .get _ => rfl
  | .memo s e => by unfold freshT; rw [freshT_off S e]; rfl
  | .prop e | .nth e _ | .un _ e => by unfold freshT; exact freshT_off S e
  | .add a b | .cat a b | .eq a b => by unfold freshT; rw [freshT_off S a, freshT_off S b]
  | .cond c a b => by unfold freshT; rw [freshT_off S c, freshT_off S a, freshT_off S b]

@[simp] theorem selfNx_off (S : Sto) (e : CE) (ds : Deps) (ws : List CE) : selfNx (S.off i x) e ds ws = selfNx S e ds ws := by unfold selfNx; rw [freshT_off]; rfl

/-! ## Functions -/

/-- The result of a function with another value of the flag. -/
def outOff (i : Nat) (x : V → V) (r : FOut) : FOut := { r with S := r.S.off i x }

theorem runFn_off (t : Option Tag) (w : Bool) : ∀ {as : List CAct} (S : Sto), (∀ a ∈ as, OkA i a) → runFn t w as (S.off i x) = outOff i x (runFn t w as S)
  | [], _, _ => rfl
  | .log l e :: as, S, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [runFn]; rw [run_off h1]; dsimp only; rw [runFn_off t w _ h2]; rfl
  | .set s e :: as, S, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [runFn]; split
    · rw [run_off h1.2]; dsimp only; rw [set_off _ (get_ne h1.1)]; dsimp only; rw [runFn_off t w _ h2]; rfl
    · exact runFn_off t w S h2
  | .skip :: as, S, h => by simp only [runFn]; exact runFn_off t w S (List.forall_mem_cons.mp h).2

theorem fnExp_ok : ∀ {as : List CAct}, (∀ a ∈ as, OkA i a) → OkE i (fnExp as)
  | [], _ => trivial
  | .log _ _ :: _, h => ⟨h _ List.mem_cons_self, fnExp_ok fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  | .set _ _ :: _, h => ⟨(h _ List.mem_cons_self).2, fnExp_ok fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  | .skip :: as, h => fnExp_ok (as := as) fun a ha => h a (List.mem_cons_of_mem _ ha)

/-! ## Trees that do not name the flag -/

/-- The effect does not name the flag, and is not the mark of an `{#await}`. -/
def OkX (i : Nat) (s : Spec) : Prop := s.l ≠ awaitM ∧ ∀ a ∈ s.fn, OkA i a

/-- An expression of a component that does not name the variable number `i`. -/
def freeE (i : Nat) : Exp → Bool
  | .lit _ => true
  | .var j => j != i
  | .add a b | .cat a b | .eq a b => freeE i a && freeE i b
  | .cond c a b => freeE i c && freeE i a && freeE i b
  | .un _ e => freeE i e

/-- A statement of a function. -/
def freeA (i : Nat) : Act → Bool
  | .log _ e => freeE i e
  | .set y e => y != i && freeE i e

/-- The first value of the cell of a staged `$effect.pre` (`Pkg00Front26.prgScript`). -/
def stageE (i : Nat) : Exp → Bool
  | .cond (.eq (.var j) (.lit (.bool true))) (.lit (.num 3)) (.lit .undef) => j == i
  | _ => false

/-- A statement of a script. -/
def freeS (i : Nat) : Stmt → Bool
  | .state e => freeE i e || stageE i e
  | .derived e | .log _ e => freeE i e
  | .eff _ l fn _ => l != awaitM && fn.all (freeA i)

/-- The expression is the variable. -/
def isVar (i : Nat) : Exp → Bool
  | .var j => j == i
  | _ => false

/-- The props `ps` from the number `j` on: only the one that hands the flag on names it. -/
def freeP (i : Nat) : Nat → List (Exp × Bool) → Bool
  | _, [] => true
  | j, p :: ps => (if j = i then isVar i p.1 else freeE i p.1) && freeP i (j + 1) ps

mutual
/-- **A template that does not name the flag**, the variable number `i`; an instance hands it on. There is then no `{#await}` and no boundary with a `pending` snippet in it. A `$effect.pre` behind which the component creates
    something asks only whether the flag is `true` (`stageE`). -/
def freeT (i : Nat) : Tm → Bool
  | .text e => freeE i e
  | .el _ as _ kids => as.all (fun a => freeE i a.2) && freeL i kids
  | .ifb c a b => freeE i c && freeL i a && freeL i b
  | .each _ c body => freeE i c && freeL i body
  | .comp ps sc body => decide (i < ps.length) && freeP i 0 ps && sc.all (freeS i) && freeL i body

/-- `freeT` of each node. -/
def freeL (i : Nat) : List Tm → Bool
  | [] => true
  | t :: ts => freeT i t && freeL i ts
end

/-- The templates of a block. -/
def OkB (i : Nat) : Blk → Prop
  | .ifb a b => freeL i a = true ∧ freeL i b = true
  | .each _ body => freeL i body = true

mutual
/-- **Nothing in the tree names the flag.** -/
def OkN (i : Nat) : Nd → Prop
  | .text r => OkE i r.e
  | .el _ as _ kids => (∀ r ∈ as, OkE i r.e) ∧ OkL i kids
  | .blk b _ env _ _ r items => OkB i b ∧ OkV i env ∧ OkE i r.e ∧ OkL i items
  | .item _ _ _ _ kids => OkL i kids
  | .inst _ _ pres tpl lates => (∀ y ∈ pres, OkX i y.spec) ∧ OkL i tpl ∧ ∀ y ∈ lates, OkX i y.spec

/-- `OkN` of each node. -/
def OkL (i : Nat) : List Nd → Prop
  | [] => True
  | n :: ns => OkN i n ∧ OkL i ns
end

theorem okL_iff : ∀ {ns : List Nd}, OkL i ns ↔ ∀ n ∈ ns, OkN i n
  | [] => by simp [OkL]
  | n :: ns => by simp [OkL, okL_iff (ns := ns)]

theorem close_ok {env : Env} (hv : OkV i env) : ∀ {e : Exp}, freeE i e = true → OkE i (e.close env)
  | .lit _, _ => trivial
  | .var j, h => by
    simp only [Exp.close]
    cases hj : env[j]? with
    | none => trivial
    | some c => exact hv.other j c (by simpa [freeE] using h) hj
  | .add a b, h | .cat a b, h | .eq a b, h => by simp only [freeE, Bool.and_eq_true] at h; exact ⟨close_ok hv h.1, close_ok hv h.2⟩
  | .cond c a b, h => by simp only [freeE, Bool.and_eq_true] at h; exact ⟨close_ok hv h.1.1, close_ok hv h.1.2, close_ok hv h.2⟩
  | .un _ e, h => close_ok (e := e) hv h

theorem act_ok {env : Env} (hv : OkV i env) {a : Act} (h : freeA i a = true) : OkA i (a.close env) := by
  cases a with
  | log l e => exact close_ok hv h
  | set y e =>
    simp only [freeA, Bool.and_eq_true, bne_iff_ne] at h
    simp only [Act.close]
    split
    · rename_i s hs; exact ⟨hv.other y _ h.1 hs, close_ok hv h.2⟩
    · trivial

theorem spec_ok {env : Env} (hv : OkV i env) {L : Path} {j : Nat} {k : Kind} {l : Nat} {fn : List Act} {td : Bool} (h : freeS i (.eff k l fn td) = true) : OkX i (specOf L j env k l fn td) := by
  simp only [freeS, Bool.and_eq_true, bne_iff_ne] at h
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact act_ok hv (List.all_eq_true.mp h.2 b hb)

/-- One more variable. -/
theorem env_snoc {env : Env} (hv : OkV i env) {c : CE} (hc : OkE i c) : OkV i (env ++ [c]) := by
  refine ⟨?_, fun j d hj hd => ?_⟩
  · obtain ⟨d, h1, h2⟩ := hv.at_; exact ⟨d, by rw [List.getElem?_append_left hv.len]; exact h1, h2⟩
  by_cases h : j < env.length
  · rw [List.getElem?_append_left h] at hd; exact hv.other j d hj hd
  · rw [List.getElem?_append_right (by omega)] at hd
    have : d = c := by
      cases hk : j - env.length with
      | zero => rw [hk] at hd; simpa using hd.symm
      | succ m => rw [hk] at hd; simp at hd
    subst this; exact hc

theorem bind_ok {env : Env} (hv : OkV i env) (L : Path) {s : Stmt} (h : freeS i s = true) : OkV i (s.bind L env) := by
  cases s with
  | state e => exact env_snoc hv fun _ => hv.len
  | derived e => exact env_snoc hv (close_ok (e := e) hv h)
  | log l e => exact hv
  | eff k l fn td => exact hv

theorem script_ok (L : Path) : ∀ {ss : List Stmt} {env : Env}, OkV i env → ss.all (freeS i) = true → OkV i (scriptEnv L env ss)
  | [], _, hv, _ => hv
  | s :: ss, env, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact script_ok L (env := s.bind L env) (bind_ok hv L h.1) h.2

theorem freeP_get : ∀ {ps : List (Exp × Bool)} {j k : Nat} {p : Exp × Bool}, freeP i j ps = true → ps[k]? = some p → j + k ≠ i → freeE i p.1 = true
  | [], _, _, _, _, h, _ => by simp at h
  | q :: ps, j, 0, p, h, hp, hn => by
    simp only [freeP, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    have h1 := h.1
    rwa [ite_eq_right (by simpa using hn)] at h1
  | q :: ps, j, k + 1, p, h, hp, hn => by
    simp only [freeP, Bool.and_eq_true] at h
    exact freeP_get h.2 (by simpa using hp) (by omega)

theorem freeP_at : ∀ {ps : List (Exp × Bool)} {j k : Nat} {p : Exp × Bool}, freeP i j ps = true → ps[k]? = some p → j + k = i → isVar i p.1 = true
  | [], _, _, _, _, h, _ => by simp at h
  | q :: ps, j, 0, p, h, hp, hn => by
    simp only [freeP, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    have h1 := h.1
    rwa [ite_eq_left (by simpa using hn)] at h1
  | q :: ps, j, k + 1, p, h, hp, hn => by
    simp only [freeP, Bool.and_eq_true] at h
    exact freeP_at h.2 (by simpa using hp) (by omega)

theorem isVar_eq {e : Exp} (h : isVar i e = true) : e = .var i := by
  cases e <;> simp_all [isVar]

/-- The flag in the scope. -/
theorem var_isF {env : Env} (hv : OkV i env) : IsF i ((Exp.var i).close env) := by
  obtain ⟨c, h1, h2⟩ := hv.at_
  simp only [Exp.close, h1]; exact h2

/-- The expression that starts the cell of a staged `$effect.pre`, in its scope. -/
theorem stage_close {env : Env} (hv : OkV i env) {e : Exp} (h : stageE i e = true) : ∃ c, stageC (e.close env) = some c ∧ IsF i c := by
  unfold stageE at h
  split at h
  · rename_i j
    have : j = i := by simpa using h
    subst this
    exact ⟨_, rfl, var_isF hv⟩
  · cases h

theorem props_ok {env : Env} (hv : OkV i env) {ps : List (Exp × Bool)} (h1 : i < ps.length) (h : freeP i 0 ps = true) : OkV i (propEnv env ps) := by
  refine ⟨?_, fun j c hj hc => ?_⟩
  · have hp := List.getElem?_eq_getElem h1
    have h2 := isVar_eq (freeP_at h hp (by omega))
    refine ⟨_, by simp only [propEnv, List.getElem?_map, hp, Option.map_some]; rfl, ?_⟩
    have h3 := var_isF hv
    rw [← h2] at h3
    split
    · exact h3
    · exact h3
  simp only [propEnv, List.getElem?_map, Option.map_eq_some_iff] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  have := close_ok hv (freeP_get h hp (by omega))
  split
  · exact this
  · exact this

theorem item_ok {L : Path} {keyed : Bool} {e : CE} (he : OkE i e) (k : Nat) : OkE i (itemOf L keyed e k) := by
  unfold itemOf; split
  · trivial
  · exact he

/-- A change of the records that keeps their expressions and the effects. -/
structure OkM (i : Nat) (m : Mk) : Prop where
  r : ∀ r, OkE i r.e → OkE i (m.r r).e
  b : ∀ r, OkE i r.e → OkE i (m.b r).e
  e : ∀ y : ENd, OkX i y.spec → OkX i (m.e y).spec

theorem mark_ok (p : Phase) (S : Sto) (ws : List CE) : OkM i (markM p S ws) := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

mutual
theorem map_ok {m : Mk} (hm : OkM i m) : ∀ {n : Nd}, OkN i n → OkN i (n.map m)
  | .text r, h => hm.r r h
  | .el _ as _ kids, h => ⟨fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hm.r q (h.1 q hq), mapL_ok hm h.2⟩
  | .blk _ _ _ _ _ r items, h => ⟨h.1, h.2.1, hm.b r h.2.2.1, mapL_ok hm h.2.2.2⟩
  | .item _ _ _ _ kids, h => mapL_ok (ns := kids) hm h
  | .inst _ _ pres tpl lates, h =>
    ⟨fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hm.e q (h.1 q hq), mapL_ok hm h.2.1,
      fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hm.e q (h.2.2 q hq)⟩

theorem mapL_ok {m : Mk} (hm : OkM i m) : ∀ {ns : List Nd}, OkL i ns → OkL i (mapL m ns)
  | [], _ => trivial
  | _ :: _, h => ⟨map_ok hm h.1, mapL_ok hm h.2⟩
end

/-! ## Creation -/

/-- What was created with another value of the flag. -/
def madeOff {α : Type} (i : Nat) (x : V → V) (r : Made α) : Made α := { r with S := r.S.off i x }

theorem newRec_off (name : String) {e : CE} (h : OkE i e) (S : Sto) : newRec name e (S.off i x) = ((newRec name e S).1.off i x, (newRec name e S).2) := by
  unfold newRec; rw [run_off h]

theorem newAs_off {env : Env} (hv : OkV i env) : ∀ {as : List (String × Exp)} (S : Sto), (as.all fun a => freeE i a.2) = true →
    newAs env as (S.off i x) = ((newAs env as S).1.off i x, (newAs env as S).2) ∧ ∀ r ∈ (newAs env as S).2, OkE i r.e
  | [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | a :: as, S, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have he := close_ok hv h.1
    have ih := newAs_off hv (newRec a.1 (a.2.close env) S).1 h.2
    simp only [newAs]
    rw [newRec_off _ he]; dsimp only; rw [ih.1]
    exact ⟨rfl, List.forall_mem_cons.mpr ⟨he, ih.2⟩⟩

theorem runP_off {s : Spec} (h : OkX i s) (S : Sto) : runP s (S.off i x) = ((runP s S).1.off i x, (runP s S).2) := by
  unfold runP; rw [runFn_off _ _ _ h.2]; rfl

theorem runSc_off [Same x] (L : Path) : ∀ {ss : List Stmt} (j : Nat) {env : Env} (S : Sto), OkV i env → ss.all (freeS i) = true →
    runSc L j env ss (S.off i x) = madeOff i x (runSc L j env ss S) ∧ (∀ y ∈ (runSc L j env ss S).n.1, OkX i y.spec) ∧ ∀ y ∈ (runSc L j env ss S).n.2, OkX i y.spec
  | [], _, _, _, _, _ => ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | s :: ss, j, env, S, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hv' := bind_ok hv L h.1
    cases s with
    | state e =>
      have he : ∀ S : Sto, Pkg00Front22.run (e.close env) (S.off i x) = ((Pkg00Front22.run (e.close env) S).1.off i x, (Pkg00Front22.run (e.close env) S).2) := fun S => by
        have h1 := h.1
        simp only [freeS, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact run_off (close_ok hv h1) S
        · obtain ⟨c, hc, hf⟩ := stage_close hv h1; exact run_stage hc hf S
      have hs : CE.get (L, env.length) ≠ .get (flag i) := get_ne fun _ => hv.len
      have ih := runSc_off L (j + 1) ((Pkg00Front22.run (e.close env) S).1.put (.get (L, env.length)) (Pkg00Front22.run (e.close env) S).2.1) hv' h.2
      simp only [runSc]; rw [he]; dsimp only; rw [put_off _ hs, ih.1]
      exact ⟨rfl, ih.2⟩
    | derived e => exact runSc_off L (j + 1) S hv' h.2
    | log l e =>
      have he := close_ok hv (e := e) h.1
      have ih := runSc_off L (j + 1) (Pkg00Front22.run (e.close env) S).1 hv' h.2
      simp only [runSc]; rw [run_off he]; dsimp only; rw [ih.1]
      exact ⟨rfl, ih.2⟩
    | eff k l fn td =>
      have hx := spec_ok hv (L := L) (j := j) h.1
      cases k with
      | pre =>
        have ih := runSc_off L (j + 1) (runP (specOf L j env .pre l fn td) S).1 hv' h.2
        simp only [runSc]; rw [runP_off hx]; dsimp only; rw [ih.1]
        refine ⟨?_, List.forall_mem_cons.mpr ⟨hx, ih.2.1⟩, ih.2.2⟩
        simp only [madeOff, markM_off]
      | user | mount | destroy =>
        have ih := runSc_off L (j + 1) S hv' h.2
        simp only [runSc]; rw [ih.1]
        exact ⟨rfl, ih.2.1, List.forall_mem_cons.mpr ⟨hx, ih.2.2⟩⟩

theorem putVar_off {o : Option CE} (h : ∀ c, o = some c → c ≠ .get (flag i)) (v : V) (k : Nat) (S : Sto) : putVar o v k (S.off i x) = ((putVar o v k S).1.off i x, (putVar o v k S).2) := by
  cases o with
  | none => rfl
  | some c => simp only [putVar, put_off S (h c rfl)]

theorem var_ne (b : Blk) (L : Path) (e : CE) (k : Nat) : ∀ c, b.var L e k = some c → c ≠ .get (flag i) := by
  intro c h
  unfold Blk.var at h
  split at h
  · cases h; simp
  · cases h

/-- Creation with `f` does not see the flag, and what it creates does not name it. -/
def Makes (i : Nat) (x : V → V) (f : Sto → Made Nd) : Prop := ∀ S, f (S.off i x) = madeOff i x (f S) ∧ OkN i (f S).n

theorem mkKeys_off {f : Nat → Sto → Made Nd} (hf : ∀ k, Makes i x (f k)) : ∀ (ks : List Nat) (S : Sto), mkKeys f ks (S.off i x) = madeOff i x (mkKeys f ks S) ∧ OkL i (mkKeys f ks S).n
  | [], _ => ⟨rfl, trivial⟩
  | k :: ks, S => by
    have h1 := hf k S
    have ih := mkKeys_off hf ks (f k S).S
    simp only [mkKeys]; rw [h1.1]; simp only [madeOff] at ih ⊢; rw [ih.1]
    refine ⟨by simp only [markM_off], map_ok (mark_ok _ _ _) h1.2, ih.2⟩

mutual
/-- **Creation does not see the flag** (sec-instantiatefragment). -/
theorem inst_off [Same x] : ∀ {t : Tm} (L : Path) {env : Env} (S : Sto), OkV i env → freeT i t = true → inst t L env (S.off i x) = madeOff i x (inst t L env S) ∧ OkN i (inst t L env S).n
  | .text e, L, env, S, hv, h => by
    have he := close_ok hv (e := e) h
    simp only [inst]; rw [newRec_off _ he]
    exact ⟨rfl, he⟩
  | .el tag as click kids, L, env, S, hv, h => by
    simp only [freeT, Bool.and_eq_true] at h
    have ha := newAs_off (x := x) hv S h.1
    have ih := instL_off (ts := kids) L 0 (newAs env as S).1 hv h.2
    simp only [inst]; rw [ha.1]; dsimp only; rw [ih.1]
    refine ⟨by simp only [madeOff, markM_off], ?_, ih.2⟩
    intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact ha.2 q hq
  | .ifb c a b, L, env, S, hv, h => by
    simp only [freeT, Bool.and_eq_true] at h
    have he := close_ok hv h.1.1
    have h1 := instL_off (ts := a) (L ++ [0]) 0 (newRec "" (c.close env) S).1 hv h.1.2
    have h2 := instL_off (ts := b) (L ++ [1]) 0 (newRec "" (c.close env) S).1 hv h.2
    simp only [inst]; rw [newRec_off _ he]; dsimp only
    split
    · rw [h1.1]; exact ⟨by simp only [madeOff, markM_off, off_now], ⟨h.1.2, h.2⟩, hv, he, h1.2, trivial⟩
    · rw [h2.1]; exact ⟨by simp only [madeOff, markM_off, off_now], ⟨h.1.2, h.2⟩, hv, he, h2.2, trivial⟩
  | .each keyed c body, L, env, S, hv, h => by
    simp only [freeT, Bool.and_eq_true] at h
    have he := close_ok hv h.1
    have hk := fun (v : V) => mkKeys_off (i := i) (x := x) (f := fun k S =>
      let p := putVar ((Blk.each keyed body).var L (c.close env) k) v k S
      let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
      ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩) fun k S => by
        have ih := instL_off (ts := body) (L ++ [k]) 0 (putVar ((Blk.each keyed body).var L (c.close env) k) v k S).1 (env_snoc hv (item_ok (L := L) (keyed := keyed) he k)) h.2
        dsimp only
        rw [putVar_off (var_ne _ _ _ _)]; dsimp only; rw [ih.1]
        exact ⟨rfl, ih.2⟩
    simp only [inst]; rw [newRec_off _ he]; dsimp only
    rw [(hk _ _ _).1]
    exact ⟨by simp only [madeOff, markM_off, off_now], h.2, hv, he, (hk _ _ _).2⟩
  | .comp ps sc body, L, env, S, hv, h => by
    simp only [freeT, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := props_ok hv h.1.1.1 h.1.1.2
    have h1 := runSc_off (x := x) L 0 S hp h.1.2
    have ih := instL_off (ts := body) L 0 (runSc L 0 (propEnv env ps) sc S).S (script_ok L hp h.1.2) h.2
    simp only [inst]; rw [h1.1]; simp only [madeOff] at ih ⊢; rw [ih.1]
    refine ⟨by simp only [markM_off, off_now], ?_, ih.2, ?_⟩
    · intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact h1.2.1 q hq
    · intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact h1.2.2 q hq

theorem instL_off [Same x] : ∀ {ts : List Tm} (L : Path) (j : Nat) {env : Env} (S : Sto), OkV i env → freeL i ts = true →
    instL ts L j env (S.off i x) = madeOff i x (instL ts L j env S) ∧ OkL i (instL ts L j env S).n
  | [], _, _, _, _, _, _ => ⟨rfl, trivial⟩
  | t :: ts, L, j, env, S, hv, h => by
    simp only [freeL, Bool.and_eq_true] at h
    have h1 := inst_off (t := t) (L ++ [j]) S hv h.1
    have h2 := instL_off (ts := ts) L (j + 1) (inst t (L ++ [j]) env S).S hv h.2
    simp only [instL]; rw [h1.1]; simp only [madeOff] at h2 ⊢; rw [h2.1]
    exact ⟨by simp only [markM_off], map_ok (mark_ok _ _ _) h1.2, h2.2⟩
end

/-! ## Visits -/

theorem body_ok {b : Blk} (h : OkB i b) (k : Nat) : freeL i (b.body k) = true := by
  cases b with
  | ifb a b => simp only [Blk.body]; split <;> first | exact h.1 | exact h.2
  | each _ body => exact h

theorem benv_ok {b : Blk} {L : Path} {env : Env} {e : CE} (hv : OkV i env) (he : OkE i e) (k : Nat) : OkV i (b.env L env e k) := by
  cases b with
  | ifb a b => exact hv
  | each keyed body => exact env_snoc hv (item_ok he k)

theorem mkItem_off [Same x] {b : Blk} {L : Path} {env : Env} {e : CE} (hb : OkB i b) (hv : OkV i env) (he : OkE i e) (v : V) (sh : Bool) (k : Nat) : Makes i x (mkItem b L env e v sh k) := by
  intro S
  have h := instL_off (x := x) (ts := b.body k) (L ++ [k]) 0 (env := b.env L env e k) (putVar (b.var L e k) v k S).1 (benv_ok (b := b) (L := L) (env := env) hv he k) (body_ok hb k)
  unfold mkItem
  rw [putVar_off (var_ne _ _ _ _)]; dsimp only; rw [h.1]
  exact ⟨rfl, h.2⟩

theorem setVars_off (b : Blk) (L : Path) (e : CE) (v : V) : ∀ (ks : List Nat) (S : Sto), setVars b L e v ks (S.off i x) = ((setVars b L e v ks S).1.off i x, (setVars b L e v ks S).2)
  | [], _ => rfl
  | k :: ks, S => by
    simp only [setVars]
    cases hc : b.var L e k with
    | none => dsimp only; rw [setVars_off b L e v ks]
    | some c => dsimp only; rw [set_off S (var_ne b L e k c hc)]; dsimp only; rw [setVars_off b L e v ks]

/-- A visit with another value of the flag. -/
def resOff {α : Type} (i : Nat) (x : V → V) (q : Res α) : Res α := { q with S := q.S.off i x }

theorem pick_ok {ks : List Nat} {ns : List Nd} (h : OkL i ns) : OkL i (pick ks ns) := by
  rw [okL_iff] at *
  intro n hn
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hn
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hk
  have := h m (List.mem_of_find?_eq_some hm)
  cases m <;> exact this

theorem okL_append {a b : List Nd} : OkL i (a ++ b) ↔ OkL i a ∧ OkL i b := by
  simp only [okL_iff, List.mem_append]
  exact ⟨fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩, fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

theorem runB_off [Same x] (eager : Bool) (ea : Option Nat) {b : Blk} (L : Path) {env : Env} (born : Nat) {r : Rec} {items : List Nd} (hb : OkB i b) (hv : OkV i env) (he : OkE i r.e) (hi : OkL i items) (S : Sto) :
    runB eager ea b L env born r items (S.off i x) = resOff i x (runB eager ea b L env born r items S) ∧ ∀ m, OkM i m → OkN i ((runB eager ea b L env born r items S).n m) := by
  have hk := fun v => mkKeys_off (i := i) (x := x) (f := mkItem b L env r.e v !eager) (fun k => mkItem_off hb hv he v _ k)
  unfold runB
  rw [run_off he]; dsimp only; rw [setVars_off]; dsimp only; rw [(hk _ _ _).1]
  refine ⟨by simp only [resOff, madeOff, markM_off], fun m hm => ?_⟩
  have hc := (hk (Pkg00Front22.run r.e S).2.1 ((b.keys (Pkg00Front22.run r.e S).2.1.v).filter fun k => !(items.any fun n => n.key = k))
    (setVars b L r.e (Pkg00Front22.run r.e S).2.1 ((b.keys (Pkg00Front22.run r.e S).2.1.v).filter fun k => items.any fun n => n.key = k) (Pkg00Front22.run r.e S).1).1).2
  have ho := mapL_ok hm hi
  split
  · refine ⟨hb, hv, he, okL_append.mpr ⟨?_, hc⟩⟩
    rw [okL_iff] at ho ⊢
    intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    have := ho q hq
    cases q <;> exact this
  · exact ⟨hb, hv, he, pick_ok (okL_append.mpr ⟨ho, hc⟩)⟩

theorem dec_off {e : CE} (h : OkE i e) (y : Eff) (S : Sto) : dec e y (S.off i x) = ((dec e y S).1.off i x, (dec e y S).2) := by
  unfold dec; split
  · rfl
  · rfl
  · exact chk_off (subs_off h) _ _

theorem visR_off (S : Sto) {r : Rec} (h : OkE i r.e) : visR (S.off i x) r = ((visR S r).1.off i x, (visR S r).2) ∧ OkE i (visR S r).2.e := by
  unfold visR; rw [dec_off h]; dsimp only
  split
  · rw [run_off h]; exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

theorem visP_off (S : Sto) {y : ENd} (h : OkX i y.spec) : visP (S.off i x) y = ((visP S y).1.off i x, (visP S y).2) ∧ OkX i (visP S y).2.2.spec := by
  unfold visP; rw [dec_off (e := y.e) (fnExp_ok h.2)]; dsimp only
  split
  · rw [runP_off h]; exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

theorem split_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {a b : List α} {y : α}, split p l = some (a, y, b) → l = a ++ y :: b
  | [], _, _, _, h => by cases h
  | z :: l, a, b, y, h => by
    simp only [split] at h
    split at h
    · cases h; rfl
    · obtain ⟨⟨a', y', b'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [split_mem hr]; rfl

theorem map_all {α : Type} {P : α → Prop} {f : α → α} (hf : ∀ a, P a → P (f a)) {a b : List α} {y z : α} (h : ∀ r ∈ a ++ y :: b, P r) (hz : P z) : ∀ r ∈ a.map f ++ z :: b.map f, P r := by
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.mem_map] at hr h
  rcases hr with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
  · exact hf q (h q (.inl hq))
  · exact hz
  · exact hf q (h q (.inr (.inr hq)))

/-- What a visit makes of the tree does not name the flag. -/
def Good (i : Nat) (o : Option (Res Nd)) : Prop := ∀ q, o = some q → ∀ m, OkM i m → OkN i (q.n m)

mutual
/-- **A visit does not see the flag** (sec-traverseeffecttree). -/
theorem stp_off [Same x] (g : Option BName) (S : Sto) : ∀ {n : Nd}, OkN i n → stp g (S.off i x) n = (stp g S n).map (resOff i x) ∧ Good i (stp g S n)
  | .text r, h => by
    have hr := visR_off (x := x) S h
    simp only [stp]
    split
    · rw [hr.1]; exact ⟨rfl, fun q hq m _ => by cases hq; exact hr.2⟩
    · exact ⟨rfl, fun q hq => by cases hq⟩
  | .el tag as click kids, h => by
    have ih := stpL_off g S h.2
    simp only [stp]
    split
    · rename_i a r c hs
      have hm : as = a ++ r :: c := by
        split at hs
        · cases hs
        · exact split_mem hs
      subst hm
      have hr := visR_off (x := x) S (h.1 r (by simp))
      rw [hr.1]
      exact ⟨rfl, fun q hq m hm => by cases hq; exact ⟨map_all hm.r h.1 hr.2, mapL_ok hm h.2⟩⟩
    · rw [ih.1]
      refine ⟨by cases stpL g S kids <;> rfl, fun q hq m hm => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hm.r q (h.1 q hq), ih.2 p hp m hm⟩
  | .blk b L env born p r items, h => by
    have ih := stpL_off g S h.2.2.2
    have h1 := fun ea => runB_off (x := x) true ea L born h.1 h.2.1 h.2.2.1 h.2.2.2 S
    have h2 := runB_off (x := x) false none L born h.1 h.2.1 h.2.2.1 h.2.2.2 (dec r.e r.x S).1
    simp only [stp]
    split
    · rw [(h1 _).1]; exact ⟨rfl, fun q hq m hm => by cases hq; exact (h1 _).2 m hm⟩
    split
    · rw [dec_off h.2.2.1]; dsimp only
      split
      · rw [h2.1]; exact ⟨rfl, fun q hq m hm => by cases hq; exact h2.2 m hm⟩
      · exact ⟨rfl, fun q hq m hm => by cases hq; exact ⟨h.1, h.2.1, h.2.2.1, mapL_ok hm h.2.2.2⟩⟩
    · rw [ih.1]
      refine ⟨by cases stpL g S items <;> rfl, fun q hq m hm => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨h.1, h.2.1, hm.b r h.2.2.1, ih.2 p hp m hm⟩
  | .item k born s hh kids, h => by
    have ih := stpL_off g S (ns := kids) h
    simp only [stp]
    split
    · exact ⟨rfl, fun q hq => by cases hq⟩
    · rw [ih.1]
      refine ⟨by cases stpL g S kids <;> rfl, fun q hq m hm => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ih.2 p hp m hm
  | .inst L born pres tpl lates, h => by
    have ih := stpL_off g S h.2.1
    have hall : ∀ {m : Mk} {ys : List ENd}, OkM i m → (∀ y ∈ ys, OkX i y.spec) → ∀ y ∈ ys.map m.e, OkX i y.spec := fun hm hy y hh => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh; exact hm.e q (hy q hq)
    simp only [stp]
    split
    · rename_i a y c hs
      have hm : pres = a ++ y :: c := by
        split at hs
        · cases hs
        · exact split_mem hs
      subst hm
      have hr := visP_off (x := x) S (h.1 y (by simp))
      rw [hr.1]
      exact ⟨rfl, fun q hq m hm => by cases hq; exact ⟨map_all (P := fun y : ENd => OkX i y.spec) hm.e h.1 hr.2, mapL_ok hm h.2.1, hall hm h.2.2⟩⟩
    · rw [ih.1]
      cases hs : stpL g S tpl with
      | some q => exact ⟨rfl, fun q' hq m hm => by cases hq; exact ⟨hall hm h.1, ih.2 q hs m hm, hall hm h.2.2⟩⟩
      | none =>
        dsimp only [Option.map]
        split
        · rename_i a y c hs
          have hm : lates = a ++ y :: c := by
            split at hs
            · cases hs
            · exact split_mem hs
          subst hm
          exact ⟨rfl, fun q hq m hm => by
            cases hq; exact ⟨hall hm h.1, mapL_ok hm h.2.1, map_all (P := fun y : ENd => OkX i y.spec) hm.e h.2.2 (h.2.2 y (by simp))⟩⟩
        · exact ⟨rfl, fun q hq => by cases hq⟩

theorem stpL_off [Same x] (g : Option BName) (S : Sto) : ∀ {ns : List Nd}, OkL i ns → stpL g (S.off i x) ns = (stpL g S ns).map (resOff i x) ∧
    ∀ q, stpL g S ns = some q → ∀ m, OkM i m → OkL i (q.n m)
  | [], _ => ⟨rfl, fun q hq => by cases hq⟩
  | n :: ns, h => by
    have h1 := stp_off g S h.1
    have h2 := stpL_off g S h.2
    simp only [stpL]; rw [h1.1, h2.1]
    cases hs : stp g S n with
    | some q => exact ⟨rfl, fun q' hq m hm => by cases hq; exact ⟨h1.2 q hs m hm, mapL_ok hm h.2⟩⟩
    | none =>
      refine ⟨by cases stpL g S ns <;> rfl, fun q hq m hm => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨map_ok hm h.1, h2.2 p hp m hm⟩
end

end
end SvelteSSR.Pkg00Front34
