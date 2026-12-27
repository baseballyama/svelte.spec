/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the programs of `Pkg91AnnexBLegacy13` with props that
  the parent binds (`bind:p={x}`), and what their expressions and statements read and write.

  A program extends `Pkg91AnnexBLegacy13.Prog` by the set of its bound attributes. The definitions here have
  the names of those that they replace; they differ where a variable is looked up (`src`), because a bound prop
  has no source of its own: a read and a write of it are a read and a write of the variable of the parent
  (step 6 of sec-createlegacyprop), which can be a bound prop itself. Without a bound prop they are the same (`src_unbound`).

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Runs

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

/-! ## Programs -/

/-- A program: `binds` has `(i, x)` if the attribute `x` of the component element of instance `i` is
    `bind:x={y}` for a variable `y` of the parent (in `args`, `(x, .var y)`). -/
structure Prog extends Pkg91AnnexBLegacy13.Prog where
  binds : List (Nat × String) := []
deriving DecidableEq, Repr, Lean.FromJson

instance : Coe Prog Pkg91AnnexBLegacy13.Prog := ⟨Prog.toProg⟩

/-- The parent of an instance. -/
def parOf (p : Prog) (i : Nat) : Option Nat := ((p.entries .client).find? fun l => l.i == i).bind (·.par)

/-- The variable of the parent that is bound to the declared prop `x` of instance `i`. -/
def bindOf (p : Prog) (i : Nat) (x : String) : Option (Nat × String) :=
  if (p.comp i).props.contains x && p.binds.contains (i, x) then
    match parOf p i, (p.args i).lookup x with
    | some q, some (.var y) => some (q, y)
    | _, _ => none
  else none

/-- The variable that a read or a write of `x` in instance `i` reaches, through at most `f` bound props. -/
def owner (p : Prog) : Nat → Nat → String → Nat × String
  | 0, i, x => (i, x)
  | f + 1, i, x => match bindOf p i x with
    | some b => owner p f b.1 b.2
    | none => (i, x)

/-- Whether a component element in the template of instance `i` binds `x`. -/
def bound (p : Prog) (i : Nat) (x : String) : Bool :=
  (p.tree.kids i).any fun j => (p.args j).any fun a => a.2 == .var x && p.binds.contains (j, a.1)

/-- IsLegacyState (sec-islegacystate). A `bind:` directive updates the variable. -/
def isLegacyState (p : Prog) (i : Nat) (x : String) : Bool :=
  let c := p.comp i
  c.lets.contains x && !c.props.contains x && (c.updated x || bound p i x) && (p.inTemplate i x || c.inStmt x)

def reactive (p : Prog) (i : Nat) (x : String) : Bool :=
  isLegacyState p i x || (p.comp i).implicit x || (p.comp i).mutImport x

/-- The location of a variable that is not a bound prop. -/
def srcAt (p : Prog) (o : Nat × String) : Src :=
  if (p.comp o.1).props.contains o.2 then .prop o.1 o.2
  else if reactive p o.1 o.2 then .var o.1 o.2
  else .raw o.1 o.2

/-- The location of variable `x` of instance `i`. -/
def src (p : Prog) (i : Nat) (x : String) : Src := srcAt p (owner p p.insts.length i x)

/-- The signals that a read of `x` reads: its source if it is reactive. -/
def sig (p : Prog) (i : Nat) (x : String) : List Src :=
  match src p i x with
  | .raw _ _ => []
  | s => [s]

/-! ## Evaluation -/

def evalE (p : Prog) (i : Nat) (env : E) : Expr → Val
  | .lit v => v
  | .var x => valOf env (src p i x)
  | .mem x k => memV env (valOf env (src p i x)) k
  | .add a b => addV (evalE p i env a) (evalE p i env b)
  | .min a b => minV (evalE p i env a) (evalE p i env b)

def evalT (p : Prog) (i : Nat) (env : E) : TE → Val
  | .expr e => evalE p i env e
  | .sub s => valOf env (.sub i s)

/-- The signals that the evaluation of a template expression of a marked legacy component reads
    (sec-legacytemplatedependencies). -/
def sigT (p : Prog) (i : Nat) (env : E) (e : Expr) : List Src :=
  e.refs.flatMap fun x => sig p i x ++
    (if e.hasMem && readsNested (p.comp i) x then nested p env (valOf env (src p i x)) else [])

/-- The signals that the evaluation of an expression in a function reads (sec-get). -/
def sigC (p : Prog) (i : Nat) (env : E) : Expr → List Src
  | .lit _ => []
  | .var x => sig p i x
  | .mem x k => sig p i x ++ (match valOf env (src p i x) with
      | .obj r => if p.isProxy r then [.field r k] else []
      | _ => [])
  | .add a b => sigC p i env a ++ sigC p i env b
  | .min a b => sigC p i env a ++ sigC p i env b

/-! ## Writes -/

/-- Whether the instance that has a source is immutable: the equality of the source is its. -/
def immAt (p : Prog) : Src → Bool
  | .var j _ | .prop j _ => (p.comp j).immutable
  | _ => false

/-- `x = v` in instance `i` (sec-legacyassign for legacy state, sec-createlegacyprop for a prop: the
    assignment of a bound prop is that of the variable of the parent). -/
def assignW (p : Prog) (i : Nat) (x : String) (v : Val) (env : E) : W :=
  match src p i x with
  | .raw j y => [(.raw j y, .val v 0)]
  | s => [(s, setCell (immAt p s) env s v)]

/-- The invalidation of `x` after a mutation (sec-legacymutate step 3; legacy.state.import-mutation: an
    import has no equality of its own). -/
def invalidateW (p : Prog) (i : Nat) (x : String) (env : E) : W :=
  match src p i x with
  | .raw _ _ => []
  | s => [(s, setCell (immAt p s && !(p.comp i).mutImport x) env s (valOf env s))]

def stmtW (p : Prog) (i : Nat) : Stmt → E → W
  | .set x e, env => assignW p i x (evalE p i env e) env
  | .mut x k e, env =>
    match valOf env (src p i x) with
    | .obj r => seqW [fieldW p r k (evalE p i env e), invalidateW p i x] env
    | _ => []
  | .setStore s e, env => storeW p s (evalE p i env e) env
  | .setField r k e, env => fieldW p r k (evalE p i env e) env

def callOf (p : Prog) (i : Nat) (k : Kind) (fn : Nat) (cb : CB) (env : E) : Call :=
  ⟨i, k, fn, cb.logs.map fun x => valOf env (src p i x), domOf env i⟩

def callsW (p : Prog) (i : Nat) (k : Kind) : Nat → List CB → List (E → W)
  | _, [] => []
  | n, cb :: cbs => logW (callOf p i k n cb) :: (cb.body.map (stmtW p i) ++ callsW p i k (n + 1) cbs)

def declW (p : Prog) (i : Nat) (x : String) (te : TE) (env : E) : W := [(src p i x, .val (evalT p i env te) 0)]

def domW (p : Prog) (i : Nat) (env : E) : W := [(.dom i, .vals ((p.comp i).texts.map (evalT p i env)))]

def itemW (p : Prog) (i : Nat) : Item → E → W
  | .letD x te, env => seqW [teSubW i te, declW p i x te] env
  | .imp x r, _ => [(src p i x, .val (.obj r) 0)]
  | _, _ => []

/-- The value of the attribute `(q, e)` of name `x`. For a prop that is not bound it is its derived
    (sec-createlegacyprop); for a bound one it is only the value of the property of the props object. -/
def propW (p : Prog) (i : Nat) (x : String) (a : Nat × Expr) (env : E) : W :=
  [(.prop i x, setCell (p.comp i).immutable env (.prop i x) (evalE p a.1 env a.2))]

/-- The writes of a run of an entry; the version of the props is not one (`compW`). -/
def bodyL (p : Prog) (sd : Side) (l : Lab) (env : E) : W :=
  let c := p.comp l.i
  match l.role with
  | .prop k => match (p.args l.i)[k]?, (argsAt p l)[k]? with
    | some (x, _), some a => propW p l.i x a env
    | _, _ => []
  | .ver => []
  | .script =>
    seqW (logW (fun env => ⟨l.i, .script, 0, [], domOf env l.i⟩) ::
      (((c.stmts.map Prod.fst).filter c.implicit).map (implicitW l.i) ++ c.script.map (itemW p l.i))) env
  | .stmt k => match c.stmts[k]? with
    | some (x, te) => seqW [teSubW l.i te, fun env => assignW p l.i x (evalT p l.i env te) env] env
    | none => []
  | .before => seqW (callsW p l.i .before 0 (regs sd c).before) env
  | .tmpl => seqW (c.texts.map (teSubW l.i) ++ [domW p l.i]) env
  | .mount => seqW (callsW p l.i .mount 0 (regs sd c).mount) env
  | .after => seqW (callsW p l.i .after 0 (regs sd c).after) env

/-! ## What is read before the code runs -/

def stateNames (p : Prog) (i : Nat) : List String :=
  let c := p.comp i
  c.lets.filter (isLegacyState p i) ++ (c.stmts.map Prod.fst).filter c.implicit

/-- The signals that ReadNestedState of the props object reads (sec-readnestedstate; the props object is
    not a state proxy, so step 4 applies): those of the expression of every attribute, and, if its value is a
    state proxy, the state nested in it. -/
def propSignals (p : Prog) (l : Lab) (env : E) : List Src :=
  (argsAt p l).flatMap fun a => sigT p a.1 env a.2 ++ nestedProxy p env (evalE p a.1 env a.2)

/-- The signals that the computation of a derived reads. -/
def derReads (p : Prog) (l : Lab) (env : E) : List Src :=
  match l.role with
  | .prop k => match (argsAt p l)[k]? with
    | some a => sigT p a.1 env a.2
    | none => []
  | .ver => (argsAt p l).flatMap fun a => sigT p a.1 env a.2
  | _ => []

/-- The signals that the effect of the template reads. -/
def tmplReads (p : Prog) (l : Lab) (env : E) : List Src :=
  (p.comp l.i).texts.flatMap fun
    | .expr e => sigT p l.i env e
    | .sub s => [.sub l.i s]

/-! ## The location of a variable -/

variable {p : Prog}

theorem src_cases (p : Prog) (i : Nat) (x : String) : ∃ o, owner p p.insts.length i x = o ∧
    ((src p i x = .prop o.1 o.2 ∧ sig p i x = [.prop o.1 o.2]) ∨ (src p i x = .var o.1 o.2 ∧ sig p i x = [.var o.1 o.2]) ∨
      (src p i x = .raw o.1 o.2 ∧ sig p i x = [])) := by
  refine ⟨_, rfl, ?_⟩
  have : src p i x = srcAt p (owner p p.insts.length i x) := rfl
  unfold sig
  rw [this]
  unfold srcAt
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem owner_unbound {f i : Nat} {x : String} (h : bindOf p i x = none) : owner p f i x = (i, x) := by
  cases f with
  | zero => rfl
  | succ f => unfold owner; rw [h]

/-- **Without bound props the location of a variable is that of `Pkg91AnnexBLegacy13`**. -/
theorem src_unbound (h : p.binds = []) (i : Nat) (x : String) : src p i x = Pkg91AnnexBLegacy13.src p i x := by
  have h1 : bindOf p i x = none := by unfold bindOf; simp [h]
  have h2 : bound p i x = false := by simp [bound, h]
  unfold src srcAt Pkg91AnnexBLegacy13.src
  rw [owner_unbound h1]
  simp only [reactive, isLegacyState, h2, Bool.or_false, Pkg91AnnexBLegacy13.reactive, Pkg91AnnexBLegacy13.isLegacyState]
  rfl

theorem src_ne {i : Nat} {x : String} : (∀ j, src p i x ≠ .dom j) ∧ (∀ j, src p i x ≠ .ver j) ∧
    (∀ j, src p i x ≠ .prev j) ∧ src p i x ≠ .log ∧ (∀ j s, src p i x ≠ .sub j s) := by
  obtain ⟨o, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ := src_cases p i x <;> rw [h1] <;> simp

theorem sig_cases {i : Nat} {x : String} {s : Src} (h : s ∈ sig p i x) : ∃ o, owner p p.insts.length i x = o ∧
    (s = .prop o.1 o.2 ∨ s = .var o.1 o.2) := by
  obtain ⟨o, h0, ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩⟩ := src_cases p i x <;> rw [h1] at h
  · exact ⟨o, h0, Or.inl (List.mem_singleton.mp h)⟩
  · exact ⟨o, h0, Or.inr (List.mem_singleton.mp h)⟩
  · cases h

theorem sig_signal {i : Nat} {x : String} {s : Src} (h : s ∈ sig p i x) : s.isSignal = true := by
  obtain ⟨_, _, rfl | rfl⟩ := sig_cases h <;> rfl

/-- The signals of a template expression: those of its variables, and nested state. -/
theorem mem_sigT {i : Nat} {env : E} {e : Expr} {s : Src} (h : s ∈ sigT p i env e) :
    (∃ x ∈ e.refs, s ∈ sig p i x) ∨ ∃ r k, s = .field r k := by
  simp only [sigT, List.mem_flatMap, List.mem_append] at h
  obtain ⟨x, hx, h | h⟩ := h
  · exact Or.inl ⟨x, hx, h⟩
  · split at h
    · exact Or.inr (nested_signal h)
    · cases h

theorem sigT_mem {i : Nat} {env : E} {e : Expr} {x : String} (hx : x ∈ e.refs) {s : Src} (hs : s ∈ sig p i x) :
    s ∈ sigT p i env e := by
  simp only [sigT, List.mem_flatMap, List.mem_append]
  exact ⟨x, hx, Or.inl hs⟩

/-! ## What the statements write -/

/-- What no statement and no effect writes, except the callbacks, which write the log. -/
def Src.Free (s : Src) : Prop := (∀ j, s ≠ .ver j) ∧ (∀ j, s ≠ .prev j) ∧ s ≠ .log

theorem src_free {i : Nat} {x : String} : Src.Free (src p i x) := ⟨src_ne.2.1, src_ne.2.2.1, src_ne.2.2.2.1⟩

theorem assignW_free {i : Nat} {x : String} {v : Val} {env : E} {w : Src × Cell} (h : w ∈ assignW p i x v env) :
    Src.Free w.1 := by
  have : w.1 = src p i x := by
    unfold assignW at h
    split at h <;> simp only [List.mem_singleton] at h <;> subst h
    · rename_i hs; exact hs.symm
    · rfl
  rw [this]; exact src_free

theorem invalidateW_free {i : Nat} {x : String} {env : E} {w : Src × Cell} (h : w ∈ invalidateW p i x env) :
    Src.Free w.1 := by
  unfold invalidateW at h
  split at h
  · cases h
  · simp only [List.mem_singleton] at h; subst h; exact src_free

theorem stmtW_free {i : Nat} {s : Stmt} {env : E} {w : Src × Cell} (h : w ∈ stmtW p i s env) : Src.Free w.1 := by
  cases s with
  | set x e => exact assignW_free h
  | «mut» x k e =>
    simp only [stmtW] at h
    split at h
    · obtain ⟨f, hf, env', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [fieldW, List.mem_singleton] at h; subst h; simp [Src.Free]
      · exact invalidateW_free h
    · cases h
  | setStore t e =>
    simp only [stmtW, storeW, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨j, _, h⟩
    · simp [Src.Free]
    · split at h
      · simp only [List.mem_singleton] at h; subst h; simp [Src.Free]
      · cases h
  | setField r k e =>
    simp only [stmtW, fieldW, List.mem_singleton] at h; subst h; simp [Src.Free]

theorem itemW_free {i : Nat} {it : Item} {env : E} {w : Src × Cell} (h : w ∈ itemW p i it env) : Src.Free w.1 := by
  cases it with
  | letD x te =>
    obtain ⟨f, hf, env'', hw⟩ := mem_seqW h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain ⟨s, _, h⟩ := teSubW_fst hw; rw [h]; simp [Src.Free]
    · simp only [declW, List.mem_singleton] at hw; subst hw; exact src_free
  | imp x r => simp only [itemW, List.mem_singleton] at h; subst h; exact src_free
  | before _ => cases h
  | after _ => cases h
  | mount _ => cases h

/-- The effects of the reactive statements and of the template. -/
theorem bodyL_free {l : Lab} (hr : (∃ k, l.role = .stmt k) ∨ l.role = .tmpl) {env : E} {w : Src × Cell}
    (h : w ∈ bodyL p .client l env) : Src.Free w.1 := by
  rcases hr with ⟨k, hr⟩ | hr <;> simp only [bodyL, hr] at h
  · split at h
    · obtain ⟨f, hf, env', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h]; simp [Src.Free]
      · exact assignW_free h
    · cases h
  · obtain ⟨f, hf, env', h⟩ := mem_seqW h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨te, _, rfl⟩ | rfl
    · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h]; simp [Src.Free]
    · simp only [domW, List.mem_singleton] at h; subst h; simp [Src.Free]

/-! ## The order of the instances -/

/-- The entries before the template of instance `i` come before position `a`. -/
def Pre (p : Prog) (a i : Nat) : Prop := ∀ r, InPre p .client i r → Earlier (p.entries .client) a i r

theorem pre_par {a q : Nat} {l : Lab} (h : (p.entries .client)[a]? = some l) (hq : l.par = some q) : Pre p a q := by
  rcases (flat_order h).2 with h2 | ⟨q', h1, h2⟩
  · rw [hq] at h2; cases h2
  · rw [hq] at h1; cases h1; exact h2

/-- The entries before the template of the parent come before those of the child. -/
theorem pre_bind {a i : Nat} {x : String} {b : Nat × String} (h : Pre p a i) (hb : bindOf p i x = some b) : Pre p a b.1 := by
  have hp : parOf p i = some b.1 := by
    unfold bindOf at hb
    split at hb
    · split at hb
      · rename_i h1 _; cases hb; exact h1
      · cases hb
    · cases hb
  obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨h3, as, bs, h4, h5⟩ := List.find?_eq_some_iff_append.mp h1
  obtain ⟨j, hj, s, h6, h7, _⟩ := h .script trivial
  have hle : as.length ≤ j := by
    refine Nat.le_of_not_lt fun hlt => ?_
    rw [h4, List.getElem?_append_left hlt] at h6
    have := h5 s (List.mem_of_getElem? h6)
    simp [h7] at this
  have hl : (p.entries .client)[as.length]? = some l := by rw [h4]; simp
  intro r hr
  obtain ⟨j', hj', c, hc⟩ := pre_par hl h2 r hr
  exact ⟨j', by omega, c, hc⟩

theorem pre_owner {a : Nat} : ∀ {f i : Nat} {x : String}, Pre p a i → Pre p a (owner p f i x).1
  | 0, _, _, h => h
  | f + 1, i, x, h => by
    unfold owner
    split
    · rename_i b hb; exact pre_owner (pre_bind h hb)
    · exact h

/-- The entries of an instance have the same parent. -/
theorem flat_par_eq {q : Pkg91AnnexBLegacy13.Prog} {sd : Side} : ∀ {t : Tree} {par : Option Nat} {a b : Lab}, t.ids.Nodup →
    a ∈ flat q sd par t → b ∈ flat q sd par t → a.i = b.i → a.par = b.par
  | .nil, _, _, _, _, h, _, _ => by cases h
  | .node i ks nx, par, a, b, hn, ha, hb, hi => by
    simp only [Tree.ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
    simp only [flat, List.mem_append, mem_preE, mem_postE] at ha hb
    have key : ∀ {c : Lab}, (c.par = par ∧ c.i = i ∧ InPre q sd i c.role) ∨ c ∈ flat q sd (some i) ks ∨
        (c.par = par ∧ c.i = i ∧ InPost q sd i c.role) ∨ c ∈ flat q sd par nx →
        (c.par = par ∧ c.i = i) ∨ (c ∈ flat q sd (some i) ks ∧ c.i ∈ ks.ids) ∨ (c ∈ flat q sd par nx ∧ c.i ∈ nx.ids) := by
      rintro c (⟨h, h', _⟩ | h | ⟨h, h', _⟩ | h)
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inl ⟨h, (flat_mem h).1⟩)
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr ⟨h, (flat_mem h).1⟩)
    rcases key ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases key hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a1, b1]
    · rw [← hi, a2] at b2; exact absurd b2 h1
    · rw [← hi, a2] at b2; exact absurd b2 h2
    · rw [hi, b2] at a2; exact absurd a2 h1
    · exact flat_par_eq h3 a1 b1 hi
    · exact absurd (hi.symm ▸ rfl) (h5 _ a2 _ b2)
    · rw [hi, b2] at a2; exact absurd a2 h2
    · exact absurd (hi.symm ▸ rfl) (h5 _ b2 _ a2)
    · exact flat_par_eq h4 a1 b1 hi

/-- The variables of the attributes of an instance are not its own. -/
theorem owner_ne (hd : p.Distinct) {l : Lab} (hl : l ∈ p.entries .client) {q : Nat} (hq : l.par = some q) (f : Nat) (y : String) :
    (owner p f q y).1 ≠ l.i := by
  intro hc
  obtain ⟨s, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) (flat_mem hl).1 .script (Or.inl trivial)
  obtain ⟨a, ha⟩ := List.getElem?_of_mem h1
  have hp : s.par = some q := (flat_par_eq hd h1 hl h2).trans hq
  obtain ⟨j, hj, c, h4, h5, h6⟩ := pre_owner (f := f) (x := y) (pre_par ha hp) .script trivial
  have := entries_unique hd ha h4 (h2.trans (hc.symm.trans h5.symm)) (h3.trans h6.symm)
  omega

end SvelteLegacy.Pkg91AnnexBLegacy16
