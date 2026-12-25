/-
  Annex D.6 (SvelteRender), package 01-source-text-05: what the steps of a script do to the state of a
  run (sec-component-structure-runtime, sec-component-instance-exports).

  * `blocks`: the graph of a run meets the hypotheses of the theorems of Annex D.1, for every program;
  * `eval_val`: an expression has the value for the current values of the signals and variables;
  * `Steps R A w w'`: from `w` to `w'` only Get and Set were performed, outputs were appended to the
    trace, and only sources with `A` were written;
  * `runStmt_steps`: a statement writes only properties of state proxies and variables that are not
    `const` or are exported states (`Asg`); `callFn_own`: a function that assigns to variables only writes the variables that
    the names of its own scope denote.
-/
import SvelteRender.Pkg01SourceText05Machine
import SvelteRender.Pkg01SourceText05Flush

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteRender.Pkg15Components03 (RP Blocks)

/-! ## The graph -/

theorem toProg_below (n : Nat) : ∀ p : RP Val Val, (toProg n p).Below n
  | .pure _ => trivial
  | .read (.der j) k => by
    unfold toProg
    split
    · rename_i h
      exact ⟨fun j' hj => by cases hj; exact h, fun v => toProg_below n (k v)⟩
    · trivial
  | .read (.src i) k => ⟨fun j hj => (by cases hj), fun v => toProg_below n (k v)⟩
  | .plain i k => ⟨fun j hj => (by cases hj), fun v => toProg_below n (k v)⟩

/-- The graph of every run meets the hypotheses of the theorems of Annex D.1 (sec-reactivity). -/
theorem blocks (R : Run) : Blocks R.graph (fun _ => true) R.prog where
  acyclic d := by
    show (R.derFn d).Below d
    unfold Run.derFn
    dsimp only
    generalize (R.items _)[d % R.p.width]? = o
    split
    · exact toProg_below _ _
    · trivial
  std := ⟨rfl, fun k v w h _ _ => by simpa [Graph.derEquals, Run.graph] using h⟩
  flat _ := rfl
  eff _ := rfl
  teardown _ _ := rfl
  boundary _ := rfl

/-! ## Positions and sources -/

/-- What `locate` finds is a declaration of the name (sec-scope-tree). -/
theorem locate_spec {x : String} : ∀ {its : List Item} {k n : Nat} {d : DK},
    locate x its k = some (n, d) → k ≤ n ∧ ∃ it, its[n - k]? = some it ∧ it.declares = some (x, d)
  | [], _, _, _, h => by cases h
  | it :: its, k, n, d, h => by
    have next : locate x its (k + 1) = some (n, d) →
        k ≤ n ∧ ∃ it', (it :: its)[n - k]? = some it' ∧ it'.declares = some (x, d) := by
      intro h
      obtain ⟨h1, it', h2, h3⟩ := locate_spec h
      refine ⟨by omega, it', ?_, h3⟩
      rw [show n - k = (n - (k + 1)) + 1 by omega]; simpa using h2
    unfold locate at h
    split at h
    · rename_i y d' hd
      split at h
      · rename_i hy
        cases h; subst hy
        exact ⟨Nat.le_refl _, it, by simp, hd⟩
      · exact next h
    · exact next h

theorem locate_lt {x : String} {its : List Item} {n : Nat} {d : DK} (h : locate x its 0 = some (n, d)) :
    n < its.length := by
  obtain ⟨-, it, h, -⟩ := locate_spec h
  exact (List.getElem?_eq_some_iff.mp h).1

theorem le_sum {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := ih h; omega

/-- The number of statements of the two scripts of a module. -/
def Module.size (M : Module) : Nat :=
  M.items.length + (match M.comp with | some c => c.items.length | none => 0)

theorem size_lt {P : Program} {m : Nat} {M : Module} (h : P.mods[m]? = some M) : M.size < P.width := by
  have h1 := le_sum (List.mem_map_of_mem (f := Module.size) (List.mem_of_getElem? h))
  have h2 : P.width = 1 + (P.mods.map Module.size).sum := rfl
  omega

theorem items_lt (R : Run) (s : Scope) : (R.items s).length < R.p.width := by
  cases s with
  | mod m =>
    unfold Run.items Program.items
    dsimp only
    split
    · rename_i M hM; have := size_lt hM; unfold Module.size at this; omega
    · unfold Program.width; simp; omega
  | inst i =>
    unfold Run.items Program.instItems Program.comp
    dsimp only
    cases hM : R.p.mods[R.modOf i]? with
    | none => unfold Program.width; simp; omega
    | some M =>
      have := size_lt hM
      unfold Module.size at this
      dsimp only
      cases hc : M.comp with
      | none => rw [hc] at this; unfold Program.width; simp; omega
      | some c => rw [hc] at this; dsimp only at this ⊢; omega

theorem code_inj {s s' : Scope} (h : s.code = s'.code) : s = s' := by
  cases s <;> cases s' <;> simp only [Scope.code] at h <;> first | (congr 1; omega) | omega

theorem div_mod_inj {w a b k l : Nat} (hk : k < w) (hl : l < w) (h : a * w + k = b * w + l) :
    a = b ∧ k = l := by
  have h1 : (a * w + k) / w = (b * w + l) / w := by rw [h]
  have h2 : (a * w + k) % w = (b * w + l) % w := by rw [h]
  have hw : 0 < w := by omega
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_add_div hw, Nat.mul_add_div hw, Nat.div_eq_of_lt hk,
    Nat.div_eq_of_lt hl] at h1
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hl] at h2
  exact ⟨by omega, h2⟩

/-- **Every variable of every module and of every instance has a source of its own**
    (source.module-script.once, source.instance-script.per-instance). -/
theorem cell_inj (R : Run) {s s' : Scope} {k k' : Nat} (hk : k < R.p.width) (hk' : k' < R.p.width)
    (h : R.cell s k = R.cell s' k') : s = s' ∧ k = k' := by
  unfold Run.cell at h
  obtain ⟨a, b⟩ := div_mod_inj hk hk' (show s.code * R.p.width + k = s'.code * R.p.width + k' by omega)
  exact ⟨code_inj a, b⟩

theorem cell_prop (R : Run) (s : Scope) (k n : Nat) : R.cell s k ≠ propCell n := by
  unfold Run.cell propCell; omega

theorem propCell_inj {n m : Nat} (h : propCell n = propCell m) : n = m := by
  unfold propCell at h; omega

/-! ## Reads outside any reaction -/

section
variable {R : Run}

theorem getAll_gets (g : Graph Val) : ∀ (p : RP Val Val) (st : St Val),
    Gets g st (getAll g p st).1 ∧ (getAll g p st).1.src = st.src
  | .pure _, st => ⟨.refl st, rfl⟩
  | .read s k, st => by
    obtain ⟨a, b⟩ := getAll_gets g (k (SvelteReactivity.get g st.src s st.ds).2)
      { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
    exact ⟨Gets.trans (.get s (.refl st)) a, b⟩
  | .plain i k, st => getAll_gets g (k (st.src.val i)) st

/-- A read outside any reaction gives the current values (sec-get, reactivity.inv.derived-value). -/
theorem getAll_val {g : Graph Val} (hg : g.Acyclic) (hs : g.Std) : ∀ (p : RP Val Val) {st : St Val},
    Calm g st → (getAll g p st).2 = p.run (trueVal g st.src) st.src.val
  | .pure _, _, _ => rfl
  | .read s k, st, h => by
    have h1 := SvelteReactivity.pull hg hs h.reach s
    show (getAll g (k (SvelteReactivity.get g st.src s st.ds).2) _).2 = _
    rw [h1, getAll_val hg hs _ (h.get s)]; rfl
  | .plain i k, st, h => getAll_val hg hs (k (st.src.val i)) h

/-- The value of a program for the current values of the signals and of the variables. -/
def now (R : Run) (w : World) (p : RP Val Val) : Val := p.run (trueVal R.graph w.st.src) w.st.src.val

/-- An expression evaluated outside any reaction has the value for the current values. -/
theorem eval_val {w : World} (h : Calm R.graph w.st) (p : RP Val Val) : (w.eval R p).2 = now R w p :=
  getAll_val (blocks R).acyclic (blocks R).std p h

/-! ## Steps -/

/-- From `w` to `w'` a script performed only Get and Set, appended outputs to the trace, and wrote
    only sources with `A`. -/
structure Steps (R : Run) (A : Nat → Prop) (w w' : World) : Prop where
  gets : Gets R.graph w.st w'.st
  evald : w'.evald = w.evald
  cnt : w'.cnt = w.cnt
  shown : w'.shown = w.shown
  next : w.next ≤ w'.next
  tr : ∃ L, w'.tr = w.tr ++ L ∧ ∀ t ∈ L, ∃ v, t = .log v
  only : ∀ c, ¬ A c → w'.st.src.val c = w.st.src.val c

variable {A B : Nat → Prop} {w w' w'' : World}

theorem Steps.refl (w : World) : Steps R A w w :=
  ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩

theorem Steps.trans (h : Steps R A w w') (h' : Steps R A w' w'') : Steps R A w w'' := by
  obtain ⟨L, h1, h2⟩ := h.tr
  obtain ⟨L', h1', h2'⟩ := h'.tr
  exact ⟨h.gets.trans h'.gets, h'.evald.trans h.evald, h'.cnt.trans h.cnt, h'.shown.trans h.shown,
    Nat.le_trans h.next h'.next, ⟨L ++ L', by rw [h1', h1, List.append_assoc], fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · exact h2 t ht
      · exact h2' t ht⟩, fun c hc => (h'.only c hc).trans (h.only c hc)⟩

theorem Steps.mono (h : Steps R A w w') (hAB : ∀ c, A c → B c) : Steps R B w w' :=
  ⟨h.gets, h.evald, h.cnt, h.shown, h.next, h.tr, fun c hc => h.only c (fun ha => hc (hAB c ha))⟩

theorem Steps.calm (h : Steps R A w w') (hc : Calm R.graph w.st) : Calm R.graph w'.st :=
  (h.gets.keep hc).1

theorem eval_steps (p : RP Val Val) (w : World) :
    Steps R A w (w.eval R p).1 ∧ (w.eval R p).1.st.src = w.st.src ∧ (w.eval R p).1.next = w.next := by
  obtain ⟨a, b⟩ := getAll_gets R.graph p w.st
  exact ⟨⟨a, rfl, rfl, rfl, Nat.le_refl _, ⟨[], by simp [World.eval], by simp⟩, fun c _ => by
    show (getAll R.graph p w.st).1.src.val c = _; rw [b]⟩, b, rfl⟩

theorem put_val (c : Nat) (v : Val) (w : World) :
    (w.put R c v).st.src.val = SvelteReactivity.fset w.st.src.val c v := set_val rfl w.st c v

theorem put_steps {c : Nat} (hc : A c) (v : Val) (w : World) : Steps R A w (w.put R c v) :=
  ⟨.set c v (.refl _), rfl, rfl, rfl, Nat.le_refl _, ⟨[], by simp [World.put], by simp⟩, fun c' h => by
    rw [put_val, SvelteReactivity.fset_ne _ _ (fun h' => h (by rw [h']; exact hc))]⟩

theorem alloc_steps (w : World) : Steps R A w w.alloc.1 :=
  ⟨.refl _, rfl, rfl, rfl, Nat.le_succ _, ⟨[], by simp [World.alloc], by simp⟩, fun _ _ => rfl⟩

theorem log_steps (v : Val) (w : World) : Steps R A w (w.emit (.log v)) :=
  ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _, ⟨[.log v], rfl, fun t ht => ⟨v, by simpa using ht⟩⟩,
    fun _ _ => rfl⟩

/-- The sources of properties created from `n` on. -/
def Fresh (n : Nat) (c : Nat) : Prop := ∃ k, n ≤ k ∧ c = propCell k

mutual
/-- CreateStateProxy writes only the sources that it creates (sec-createstateproxy). -/
theorem proxify_steps : ∀ (v : Val) (w : World), Steps R (Fresh w.next) w (proxify R v w).1
  | .obj _ ps, w => by
    unfold proxify
    exact (proxifyProps_steps ps w).trans (alloc_steps _)
  | .undef, w | .bool _, w | .int _, w | .str _, w | .fn _ _, w | .comp _, w | .exp _, w | .ns _, w
  | .prx _ _, w => by unfold proxify; exact .refl w
theorem proxifyProps_steps : ∀ (ps : List (String × Val)) (w : World),
    Steps R (Fresh w.next) w (proxifyProps R ps w).1
  | [], w => by unfold proxifyProps; exact .refl w
  | (k, v) :: ps, w => by
    unfold proxifyProps
    dsimp only
    have h1 := proxify_steps v w
    have h2 : Steps R (Fresh w.next) (proxify R v w).1 (proxify R v w).1.alloc.1 := alloc_steps _
    have h3 : Steps R (Fresh w.next) (proxify R v w).1.alloc.1
        ((proxify R v w).1.alloc.1.put R (propCell (proxify R v w).1.alloc.2) (proxify R v w).2) :=
      put_steps ⟨_, h1.next, rfl⟩ _ _
    have h4 := (h1.trans h2).trans h3
    exact h4.trans ((proxifyProps_steps ps _).mono
      (fun c ⟨n, h, e⟩ => ⟨n, Nat.le_trans h4.next h, e⟩))
end

/-- An export specifier of the instance script of a component of the run names the variable `x` of `s`, so
    that an assignment to a property of an instance exports object can reach it
    (source.interface.instance-export-assign-state). -/
def Exposed (R : Run) (s : Scope) (x : String) : Prop :=
  ∃ i n l, (n, l, true) ∈ instanceExports R.p (R.modOf i) ∧ R.ownBnd i l = some (.var s x)

/-- The sources that a statement can write: properties of state proxies, variables that are not
    `const` (sec-state-variables), and states that an instance script exports with a specifier. -/
def Asg (R : Run) (c : Nat) : Prop := (∃ n, c = propCell n) ∨
  (∃ s x k r, locate x (R.items s) 0 = some (k, .var false r) ∧ c = R.cell s k) ∨
  ∃ s x k r, Exposed R s x ∧ locate x (R.items s) 0 = some (k, .var true r) ∧ (r = .state ∨ r = .raw) ∧
    c = R.cell s k

theorem Fresh.asg {n c : Nat} (h : Fresh n c) : Asg R c := .inl (h.elim fun k h => ⟨k, h.2⟩)

mutual
theorem build_steps (s : Scope) (loc : List (String × Val)) : ∀ (x : Init) (w : World),
    Steps R A w (build R s loc x w).1 ∧ (build R s loc x w).1.st.src = w.st.src
  | .e x, w => by unfold build; exact ⟨(eval_steps _ w).1, (eval_steps (A := A) _ w).2.1⟩
  | .obj ps, w => by
    unfold build
    obtain ⟨a, b⟩ := buildProps_steps s loc ps w
    exact ⟨a.trans (alloc_steps _), b⟩
theorem buildProps_steps (s : Scope) (loc : List (String × Val)) :
    ∀ (ps : List (String × Init)) (w : World),
    Steps R A w (buildProps R s loc ps w).1 ∧ (buildProps R s loc ps w).1.st.src = w.st.src
  | [], w => by unfold buildProps; exact ⟨.refl w, rfl⟩
  | (k, x) :: ps, w => by
    unfold buildProps
    obtain ⟨a, b⟩ := build_steps s loc x w
    obtain ⟨a', b'⟩ := buildProps_steps s loc ps (build R s loc x w).1
    exact ⟨a.trans a', b'.trans b⟩
end

theorem store_steps (r : Rune) (v : Val) (w : World) : Steps R (Fresh w.next) w (store R r v w).1 := by
  unfold store
  split
  · exact proxify_steps v w
  · exact .refl w

/-- The variables, other than constants, that the binding is. -/
def OfBnd (R : Run) (b : Option Bnd) (c : Nat) : Prop :=
  ∃ s x k r, b = some (.var s x) ∧ locate x (R.items s) 0 = some (k, .var false r) ∧ c = R.cell s k

theorem assign_steps (b : Option Bnd) (v : Val) (w : World) :
    Steps R (fun c => Fresh w.next c ∨ OfBnd R b c) w (assign R b v w) := by
  unfold assign
  split
  · rename_i s x
    split
    · rename_i k r hl
      split
      · exact .refl w
      · exact ((store_steps r v w).mono (fun _ h => .inl h)).trans
          (put_steps (.inr ⟨s, x, k, r, rfl, hl, rfl⟩) _ _)
    · exact .refl w
  · exact .refl w

theorem OfBnd.asg {b : Option Bnd} {c : Nat} (h : OfBnd R b c) : Asg R c := by
  obtain ⟨s, x, k, r, -, h, e⟩ := h
  exact .inr (.inl ⟨s, x, k, r, h, e⟩)

theorem assign_asg (b : Option Bnd) (v : Val) (w : World) : Steps R (Asg R) w (assign R b v w) :=
  (assign_steps b v w).mono (fun _ h => h.elim Fresh.asg OfBnd.asg)

/-- For a variable that is not `const` the setter is the assignment. -/
theorem setState_assign {s : Scope} {x : String} {k : Nat} {r : Rune}
    (h : locate x (R.items s) 0 = some (k, .var false r)) (hr : r ≠ .derived) (v : Val) (w : World) :
    setState R (.var s x) v w = assign R (some (.var s x)) v w := by
  unfold setState assign
  dsimp only
  rw [h]
  dsimp only
  rw [ite_eq_right hr]

theorem isState_locate {s : Scope} {x : String} (h : isState R (.var s x) = true) :
    ∃ k c r, locate x (R.items s) 0 = some (k, .var c r) ∧ (r = .state ∨ r = .raw) := by
  unfold isState at h
  dsimp only at h
  split at h
  · rename_i hl; exact ⟨_, _, _, hl, .inl rfl⟩
  · rename_i hl; exact ⟨_, _, _, hl, .inr rfl⟩
  · cases h

theorem lookup_some_mem {β : Type} {n : String} {v : β} : ∀ {l : List (String × β)},
    l.lookup n = some v → (n, v) ∈ l
  | [], h => by cases h
  | (k, u) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      cases h
      rw [show n = k by simpa using hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_some_mem h)

theorem setExport_steps (i : Nat) (n : String) (v : Val) (w : World) :
    Steps R (Asg R) w (setExport R i n v w) := by
  unfold setExport
  split
  · rename_i l hlk
    split
    · rename_i b hb
      split
      · rename_i hst
        cases b with
        | comp m => cases hst
        | ns m => cases hst
        | var s x =>
          obtain ⟨k, c, r, hl, hr⟩ := isState_locate hst
          unfold setState
          dsimp only
          rw [hl]
          dsimp only
          refine ((store_steps r v w).mono (fun _ => Fresh.asg)).trans (put_steps ?_ _ _)
          cases c with
          | false => exact .inr (.inl ⟨s, x, k, r, hl, rfl⟩)
          | true => exact .inr (.inr ⟨s, x, k, r, ⟨i, n, l, lookup_some_mem hlk, hb⟩, hl, hr, rfl⟩)
      · exact .refl w
    · exact .refl w
  · exact .refl w

theorem setMember_steps (o : Val) (k : String) (v : Val) (w : World) :
    Steps R (Asg R) w (setMember R o k v w) := by
  unfold setMember
  split
  · split
    · exact ((proxify_steps v w).mono (fun _ => Fresh.asg)).trans (put_steps (.inl ⟨_, rfl⟩) _ _)
    · exact .refl w
  · exact setExport_steps _ _ _ _
  · exact .refl w

theorem runAct_steps (s : Scope) (loc : List (String × Val)) (a : Act) (w : World) :
    Steps R (Asg R) w (runAct R s loc a w) := by
  unfold runAct
  split
  · exact (eval_steps _ w).1.trans (log_steps _ _)
  · exact (build_steps _ _ _ w).1.trans (assign_asg _ _ _)
  · exact ((eval_steps _ w).1.trans (build_steps _ _ _ _).1).trans (setMember_steps _ _ _ _)

theorem foldl_steps {α : Type} (f : World → α → World) : ∀ (l : List α),
    (∀ a ∈ l, ∀ w, Steps R A w (f w a)) → ∀ w, Steps R A w (l.foldl f w)
  | [], _, w => .refl w
  | a :: l, h, w => (h a List.mem_cons_self w).trans
      (foldl_steps f l (fun b hb => h b (List.mem_cons_of_mem _ hb)) _)

theorem callFn_steps (s : Scope) (f : String) (args : List Val) (w : World) :
    Steps R (Asg R) w (callFn R s f args w).1 := by
  unfold callFn
  split
  · exact (foldl_steps _ _ (fun a _ w => runAct_steps s _ a w) w).trans (eval_steps _ _).1
  · exact .refl w

theorem buildArgs_steps (s : Scope) : ∀ (xs : List Init) (w : World),
    Steps R A w (buildArgs R s xs w).1 ∧ (buildArgs R s xs w).1.st.src = w.st.src
  | [], w => ⟨.refl w, rfl⟩
  | x :: xs, w => by
    unfold buildArgs
    obtain ⟨a, b⟩ := build_steps (R := R) (A := A) s [] x w
    obtain ⟨a', b'⟩ := buildArgs_steps s xs (build R s [] x w).1
    exact ⟨a.trans a', b'.trans b⟩

/-- A statement of a script, of a function that it calls or of an event handler writes no constant, and
    evaluates no statement of a script. -/
theorem runStmt_steps (s : Scope) (x : Stmt) (w : World) : Steps R (Asg R) w (runStmt R s x w) := by
  unfold runStmt
  split
  · exact runAct_steps s [] _ w
  · dsimp only
    have h := ((eval_steps (R := R) (A := Asg R) (R.evalE s [] ‹Expr›) w).1).trans
      (buildArgs_steps s ‹List Init› _).1
    split
    · rename_i dst f args _ s' f' _
      refine h.trans ((callFn_steps s' f' (buildArgs R s args (w.eval R (R.evalE s [] f)).1).2 _).trans ?_)
      split
      · exact assign_asg _ _ _
      · exact .refl _
    · exact h

/-! ## A function of an instance -/

/-- The statement assigns to no property (it can still assign to variables and output). -/
def Act.varsOnly : Act → Bool
  | .setMem _ _ _ => false
  | _ => true

/-- A function whose body assigns to variables only writes the variables that the names of the scope
    in which it is declared denote (source.interface.instance-export-functions). -/
theorem callFn_own (s : Scope) (f : String) (args : List Val) (w : World)
    (h : ∀ ps body ret, funcAt (R.items s) f = some (ps, body, ret) → ∀ a ∈ body, a.varsOnly = true) :
    Steps R (fun c => (∃ n, c = propCell n) ∨ ∃ x, OfBnd R (R.bnd s x) c) w (callFn R s f args w).1 := by
  unfold callFn
  split
  · rename_i ps body ret hf
    refine (foldl_steps _ _ (fun a ha w => ?_) w).trans (eval_steps _ _).1
    have := h ps body ret hf a ha
    unfold runAct
    split
    · exact (eval_steps _ w).1.trans (log_steps _ _)
    · rename_i x v
      refine (build_steps _ _ _ w).1.trans ((assign_steps _ _ _).mono fun c hc => hc.elim
        (fun ⟨k, h⟩ => .inl ⟨k, h.2⟩) (fun h => .inr ⟨x, h⟩))
    · cases this
  · exact .refl w

end

end SvelteRender.Pkg01SourceText05
