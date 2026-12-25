/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the current value of a binding, assignments, and
  what the effects show after a flush (sec-state-variables, sec-createstateproxy, sec-flush).

  * `cur R w b`: the value that a read of the binding `b` gives in `w`. `cur_var`, `cur_derived`: it is the
    content of the variable, or the value of the expression of the derived for the current values;
  * `Mirror σ v p`: `p` is `v`, with a state proxy in the place of each object, at every depth;
  * `assign_cur`, `assign_other`: an assignment sets the binding, and no other variable;
  * `flush_shows`: after a flush every effect has output the current value of its expression;
  * `tracked`: a signal that an effect read is a dependency: a change of its value makes the next flush
    run the effect, which outputs the new value.
-/
import SvelteRender.Pkg01SourceText05Exports

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteRender.Pkg15Components03 (RP Blocks Ran Recorded)

section
variable {R : Run}

/-! ## The value of a binding -/

/-- The current value of a binding: what a read of it gives (source.interface.instance-export-value). -/
def cur (R : Run) (w : World) (b : Bnd) : Val := now R w (R.read b)

/-- A variable without a rune, a state and a raw state have their content as value. -/
theorem cur_var {w : World} {s : Scope} {x : String} {k : Nat} {c : Bool} {r : Rune}
    (h : locate x (R.items s) 0 = some (k, .var c r)) (hr : r ≠ .derived) :
    cur R w (.var s x) = w.st.src.val (R.cell s k) := by
  unfold cur now Run.read
  dsimp only
  rw [h]
  cases r <;> first | exact absurd rfl hr | rfl

theorem cur_fn {w : World} {s : Scope} {x : String} {k : Nat}
    (h : locate x (R.items s) 0 = some (k, .fn)) : cur R w (.var s x) = .fn s x := by
  unfold cur now Run.read
  dsimp only
  rw [h]; rfl

theorem toProg_eval (n : Nat) (o : Sig → Val) (u : Nat → Val) (hu : ∀ i, o (.src i) = u i) :
    ∀ p : RP Val Val, (∀ d, .der d ∈ p.reads o u → d < n) → (toProg n p).eval o = p.run o u
  | .pure _, _ => rfl
  | .read (.der j) k, h => by
    have hj : j < n := h j (by simp [RP.reads])
    show (toProg n (.read (.der j) k)).eval o = _
    unfold toProg
    rw [ite_eq_left hj]
    exact toProg_eval n o u hu (k (o (.der j))) (fun d hd => h d (List.mem_cons_of_mem _ hd))
  | .read (.src i) k, h =>
    toProg_eval n o u hu (k (o (.src i))) (fun d hd => h d (List.mem_cons_of_mem _ hd))
  | .plain i k, h => by
    show (toProg n (k (o (.src i)))).eval o = _
    rw [hu]; exact toProg_eval n o u hu (k (u i)) h

theorem derFn_der {s : Scope} {k : Nat} {c : Bool} {x : String} {e : Expr} {ex : Bool}
    (h : (R.items s)[k]? = some (.decl c .derived x (.e e) ex)) :
    R.derFn (R.der s k) = toProg (R.der s k) (R.evalE s [] e) := by
  have hk : k < R.p.width := Nat.lt_trans (List.getElem?_eq_some_iff.mp h).1 (items_lt R s)
  have hw : 0 < R.p.width := by omega
  have hd : ∀ a, (a * R.p.width + k) / R.p.width = a ∧ (a * R.p.width + k) % R.p.width = k := by
    intro a
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    exact ⟨by omega, rfl⟩
  have hs : (if R.der s k / R.p.width < R.p.mods.length then Scope.mod (R.der s k / R.p.width)
      else .inst (R.der s k / R.p.width - R.p.mods.length)) = s ∧ R.der s k % R.p.width = k := by
    cases s with
    | mod m =>
      have hm : m < R.p.mods.length := Nat.lt_of_not_le fun hle => by
        have : R.p.mods[m]? = none := List.getElem?_eq_none hle
        simp [Run.items, Program.items, this] at h
      refine ⟨?_, (hd m).2⟩
      rw [show R.der (.mod m) k / R.p.width = m from (hd m).1, ite_eq_left hm]
    | inst i =>
      refine ⟨?_, (hd _).2⟩
      rw [show R.der (.inst i) k / R.p.width = R.p.mods.length + i from (hd _).1,
        ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold Run.derFn
  dsimp only
  rw [hs.1, hs.2, h]

/-- **The value of a derived** (sec-derived): the value of its expression for the current values, when the
    deriveds that it reads are declared before it. -/
theorem cur_derived {w : World} {s : Scope} {x : String} {k : Nat} {c c' : Bool} {e : Expr} {ex : Bool}
    (h : locate x (R.items s) 0 = some (k, .var c .derived))
    (hi : (R.items s)[k]? = some (.decl c' .derived x (.e e) ex))
    (hd : ∀ d, .der d ∈ (R.evalE s [] e).reads (trueVal R.graph w.st.src) w.st.src.val → d < R.der s k) :
    cur R w (.var s x) = now R w (R.evalE s [] e) := by
  unfold cur now Run.read
  dsimp only
  rw [h]
  show SvelteReactivity.trueDer R.graph w.st.src (R.der s k) = _
  rw [SvelteReactivity.trueDer_eq _ (blocks R).acyclic]
  show (R.derFn (R.der s k)).eval _ = _
  rw [derFn_der hi]
  exact toProg_eval _ _ _ (fun _ => rfl) _ hd

theorem now_var {w : World} {s : Scope} {loc : List (String × Val)} {x : String} {b : Bnd}
    (hl : loc.lookup x = none) (hb : R.bnd s x = some b) : now R w (R.evalE s loc (.var x)) = cur R w b := by
  unfold cur now Run.evalE
  rw [hl, hb]

theorem now_mem {w : World} {s : Scope} {loc : List (String × Val)} {o : Expr} {k : String} :
    now R w (R.evalE s loc (.mem o k)) = now R w (R.readMem k (now R w (R.evalE s loc o))) := by
  unfold now
  rw [Run.evalE, RP.run_bind]

theorem reads_bind {α β : Type} (o : Sig → Val) (u : Nat → Val) (f : α → RP Val β) : ∀ p : RP Val α,
    (p.bind f).reads o u = p.reads o u ++ (f (p.run o u)).reads o u
  | .pure _ => rfl
  | .read s k => congrArg (s :: ·) (reads_bind o u f (k (o s)))
  | .plain i k => reads_bind o u f (k (u i))

/-! ## State proxies -/

mutual
/-- `p` is the value `v` with a state proxy in the place of each ordinary object, at every depth
    (sec-createstateproxy); `σ` gives the contents of the sources. -/
def Mirror (σ : Nat → Val) : Val → Val → Prop
  | .obj _ ps, p => ∃ id qs, p = .prx id qs ∧ MirrorProps σ ps qs
  | .undef, p => p = .undef
  | .bool b, p => p = .bool b
  | .int n, p => p = .int n
  | .str s, p => p = .str s
  | .fn s f, p => p = .fn s f
  | .comp m, p => p = .comp m
  | .exp i, p => p = .exp i
  | .ns m, p => p = .ns m
  | .prx i qs, p => p = .prx i qs
/-- The same properties, in order, each with a source that holds the mirrored value. -/
def MirrorProps (σ : Nat → Val) : List (String × Val) → List (String × Nat) → Prop
  | [], qs => qs = []
  | (k, v) :: ps, qs => ∃ c qs', qs = (k, c) :: qs' ∧ Mirror σ v (σ (propCell c)) ∧ MirrorProps σ ps qs'
end

/-- The value is an ordinary object, which `$state` makes a state proxy. -/
def Val.isObj : Val → Bool
  | .obj _ _ => true
  | _ => false

theorem mirror_prim {σ : Nat → Val} {v p : Val} (h : v.isObj = false) (hm : Mirror σ v p) : p = v := by
  cases v with
  | obj _ _ => cases h
  | _ => unfold Mirror at hm; exact hm

theorem proxify_prim {v : Val} (h : v.isObj = false) (w : World) : proxify R v w = (w, v) := by
  cases v with
  | obj _ _ => cases h
  | _ => unfold proxify; rfl

mutual
/-- **CreateStateProxy** (sec-createstateproxy): the result mirrors the value, whatever happens later to
    other sources. -/
theorem proxify_mirror : ∀ (v : Val) (w : World) (σ : Nat → Val),
    (∀ c, w.next ≤ c → c < (proxify R v w).1.next →
      σ (propCell c) = (proxify R v w).1.st.src.val (propCell c)) → Mirror σ v (proxify R v w).2
  | .obj id ps, w, σ, h => by
    unfold proxify at h ⊢
    unfold Mirror
    exact ⟨_, _, rfl, proxifyProps_mirror ps w σ (fun c h1 h2 => h c h1 (Nat.lt_succ_of_lt h2))⟩
  | .undef, w, _, _ | .bool _, w, _, _ | .int _, w, _, _ | .str _, w, _, _ | .fn _ _, w, _, _
  | .comp _, w, _, _ | .exp _, w, _, _ | .ns _, w, _, _ | .prx _ _, w, _, _ => by
    unfold proxify Mirror; rfl
theorem proxifyProps_mirror : ∀ (ps : List (String × Val)) (w : World) (σ : Nat → Val),
    (∀ c, w.next ≤ c → c < (proxifyProps R ps w).1.next →
      σ (propCell c) = (proxifyProps R ps w).1.st.src.val (propCell c)) →
    MirrorProps σ ps (proxifyProps R ps w).2
  | [], w, _, _ => by unfold proxifyProps MirrorProps; rfl
  | (k, v) :: ps, w, σ, h => by
    unfold proxifyProps at h ⊢
    unfold MirrorProps
    dsimp only at h ⊢
    have h1 := (proxify_steps (R := R) v w).next
    have hn : ((proxify R v w).1.alloc.1.put R (propCell (proxify R v w).1.alloc.2)
        (proxify R v w).2).next = (proxify R v w).1.next + 1 := rfl
    have hr := proxifyProps_steps (R := R) ps ((proxify R v w).1.alloc.1.put R
      (propCell (proxify R v w).1.alloc.2) (proxify R v w).2)
    have h2 := hr.next
    rw [hn] at h2
    have hold : ∀ c, c < (proxify R v w).1.next + 1 →
        (proxifyProps R ps ((proxify R v w).1.alloc.1.put R (propCell (proxify R v w).1.alloc.2)
          (proxify R v w).2)).1.st.src.val (propCell c) =
        SvelteReactivity.fset (proxify R v w).1.st.src.val (propCell (proxify R v w).1.next)
          (proxify R v w).2 (propCell c) := by
      intro c hc
      rw [hr.only _ (fun ⟨j, hj, e⟩ => by have := propCell_inj e; omega), put_val]; rfl
    refine ⟨_, _, rfl, ?_, proxifyProps_mirror ps _ σ (fun c h3 h4 => h c (by omega) h4)⟩
    have hc : σ (propCell (proxify R v w).1.alloc.2) = (proxify R v w).2 := by
      show σ (propCell (proxify R v w).1.next) = _
      rw [h _ h1 (by omega), hold _ (Nat.lt_succ_self _), SvelteReactivity.fset_same]
    rw [hc]
    refine proxify_mirror v w σ (fun c h3 h4 => ?_)
    rw [h c h3 (by omega), hold c (by omega),
      SvelteReactivity.fset_ne _ _ (fun e => by have := propCell_inj e; omega)]
end

/-! ## Assignments -/

/-- What the value `v` becomes when it is assigned to a variable with the rune `r` (sec-state-variables):
    for `$state`, `v` with state proxies in the place of objects; otherwise `v` itself. -/
def Stored (σ : Nat → Val) (r : Rune) (v p : Val) : Prop := match r with
  | .state => Mirror σ v p
  | _ => p = v

/-- **An assignment to a variable** (sec-state-variables): the variable then has the assigned value. -/
theorem assign_cur {w : World} {s : Scope} {x : String} {k : Nat} {r : Rune} (v : Val)
    (h : locate x (R.items s) 0 = some (k, .var false r)) (hr : r ≠ .derived) :
    Stored (assign R (some (.var s x)) v w).st.src.val r v (cur R (assign R (some (.var s x)) v w) (.var s x)) := by
  rw [cur_var h hr]
  have ha : assign R (some (.var s x)) v w = (store R r v w).1.put R (R.cell s k) (store R r v w).2 := by
    unfold assign; dsimp only; rw [h]; dsimp only; rw [ite_eq_right hr]
  rw [ha, put_val, SvelteReactivity.fset_same]
  cases r with
  | state =>
    exact proxify_mirror v w _ (fun c _ _ => SvelteReactivity.fset_ne _ _ (Ne.symm (cell_prop R s k c)))
  | derived => exact absurd rfl hr
  | none => rfl
  | raw => rfl

/-- The state behind a binding is set (source.interface.instance-export-assign-state), whether the variable
    is declared with `let` or with `const`. -/
theorem setState_cur {w : World} {s : Scope} {x : String} {k : Nat} {c : Bool} {r : Rune} (v : Val)
    (h : locate x (R.items s) 0 = some (k, .var c r)) (hr : r = .state ∨ r = .raw) :
    Stored (setState R (.var s x) v w).st.src.val r v (cur R (setState R (.var s x) v w) (.var s x)) := by
  rw [cur_var h (by rcases hr with rfl | rfl <;> simp)]
  have ha : setState R (.var s x) v w = (store R r v w).1.put R (R.cell s k) (store R r v w).2 := by
    unfold setState; dsimp only; rw [h]
  rw [ha, put_val, SvelteReactivity.fset_same]
  rcases hr with rfl | rfl
  · exact proxify_mirror v w _ (fun c _ _ => SvelteReactivity.fset_ne _ _ (Ne.symm (cell_prop R s k c)))
  · rfl

/-- **An assignment changes no other variable.** -/
theorem assign_other {w : World} {b : Option Bnd} (v : Val) {s : Scope} {x : String} {k : Nat} {d : DK}
    (h : locate x (R.items s) 0 = some (k, d)) (hb : b ≠ some (.var s x)) :
    (assign R b v w).st.src.val (R.cell s k) = w.st.src.val (R.cell s k) := by
  refine (assign_steps b v w).only _ fun hc => ?_
  rcases hc with ⟨n, -, e⟩ | ⟨s', x', k', r, h1, h2, e⟩
  · exact cell_prop R s k n e
  · obtain ⟨rfl, rfl⟩ := cell_inj R (Nat.lt_trans (locate_lt h) (items_lt R _))
      (Nat.lt_trans (locate_lt h2) (items_lt R _)) e
    obtain ⟨-, it, i1, i2⟩ := locate_spec h
    obtain ⟨-, it', j1, j2⟩ := locate_spec h2
    rw [i1] at j1; cases j1
    rw [i2] at j2; cases j2
    exact hb h1

/-- An assignment `x = v` in the scope `s` is an assignment to the binding of `x`, of the value of `v`. -/
theorem runAct_set {w : World} (s : Scope) (loc : List (String × Val)) (x : String) (v : Init) :
    runAct R s loc (.set x v) w = assign R (R.bnd s x) (build R s loc v w).2 (build R s loc v w).1 := rfl

/-- A constant, a derived and a function are not assignable (sec-state-variables), except for a constant
    state that an instance script exports with a specifier. -/
theorem not_asg {s : Scope} {k : Nat} {it : Item} (hi : (R.items s)[k]? = some it)
    (hd : ∀ x r, it.declares ≠ some (x, .var false r))
    (hx : ∀ x r, it.declares = some (x, .var true r) → r = .state ∨ r = .raw → ¬ Exposed R s x) :
    ¬ Asg R (R.cell s k) := by
  rintro (⟨n, e⟩ | ⟨s', x', k', r, h2, e⟩ | ⟨s', x', k', r, h1, h2, hr, e⟩)
  · exact cell_prop R s k n e
  rotate_left
  · obtain ⟨rfl, rfl⟩ := cell_inj R (Nat.lt_trans (List.getElem?_eq_some_iff.mp hi).1 (items_lt R _))
      (Nat.lt_trans (locate_lt h2) (items_lt R _)) e
    obtain ⟨-, it', j1, j2⟩ := locate_spec h2
    rw [Nat.sub_zero, hi] at j1; cases j1
    exact hx _ _ j2 hr h1
  · obtain ⟨rfl, rfl⟩ := cell_inj R (Nat.lt_trans (List.getElem?_eq_some_iff.mp hi).1 (items_lt R _))
      (Nat.lt_trans (locate_lt h2) (items_lt R _)) e
    obtain ⟨-, it', j1, j2⟩ := locate_spec h2
    rw [Nat.sub_zero, hi] at j1; cases j1
    exact hd _ _ j2

/-! ## What the effects show -/

/-- The effect has a value that does not depend on variables that are not signals: in `w`, each variable
    that it reads is a signal. -/
def SignalsOnly (R : Run) (w : World) (p : RP Val Val) : Prop :=
  ∀ u, p.run (trueVal R.graph w.st.src) u = now R w p

/-- **After a flush every effect has output its current value** (sec-flush,
    reactivity.inv.no-lost-updates): the last output of an effect that exists is the value of its
    expression for the current values of the signals; a variable that is no signal has the value `u` that
    it had at the last run of the effect. -/
theorem flush_shows {w : World} (h : Good R w) {e : Nat} (he : e < R.graph.nEff) (ha : Alive R w e) :
    (∃ u, (flush R w).shown e = some ((R.prog e).run (trueVal R.graph (flush R w).st.src) u)) ∧
      (SignalsOnly R (flush R w) (R.prog e) → (flush R w).shown e = some (now R (flush R w) (R.prog e))) := by
  obtain ⟨g, -, hr⟩ := h.flush
  have hd := (h.alive e he).mpr ha
  obtain ⟨st', L, hf, -, -, h2, h3, h4, -⟩ := flush_spec h
  obtain ⟨σ, s1, s2⟩ := g.outputs e he (by rw [h4, h3]; exact hd) (hr e he hd)
  rw [h4] at s1
  have := output_current (blocks R) h.calm limit hf he hd s1
  have hs : (flush R w).shown e = some ((R.prog e).run (trueVal R.graph (flush R w).st.src) σ.val) := by
    rw [s2, h4, this]
  exact ⟨⟨σ.val, hs⟩, fun hp => by rw [hs, hp]⟩

/-- **A read by an effect creates a dependency** (source.interface.instance-export-value, sec-get): when
    the expression of an effect reads the signal `s` and scripts then change its value, the next flush
    runs the effect, which outputs the value for the new state. -/
theorem tracked {w w2 : World} (h : Good R w) {e : Nat} (he : e < R.graph.nEff) (ha : Alive R w e)
    {s : Sig} (hs : ∀ u, s ∈ (R.prog e).reads (trueVal R.graph (flush R w).st.src) u)
    (h2 : Steps R (Asg R) (flush R w) w2)
    (hv : trueVal R.graph w2.st.src s ≠ trueVal R.graph (flush R w).st.src s) :
    ∃ A B, (flush R w2).tr = w2.tr ++ A ++ .out e (now R w2 (R.prog e)) :: B ∧
      (flush R w2).shown e = some (now R w2 (R.prog e)) := by
  obtain ⟨g, -, hr⟩ := h.flush
  have hd := (h.alive e he).mpr ha
  obtain ⟨st', L, hf, -, -, -, h3, h4, -⟩ := flush_spec h
  have hd1 : (flush R w).st.dead e = false := by rw [h4, h3]; exact hd
  obtain ⟨σ, s1, -⟩ := g.outputs e he hd1 (hr e he hd)
  have hdeps := (deps_current (blocks R) h.calm limit hf he hd).2
  rw [← h4] at hdeps
  have hmem : s ∈ (R.prog e).reads (trueVal R.graph σ) σ.val := by
    rw [(RP.run_congr _ (trueVal R.graph (flush R w).st.src) _ _ (fun s hs => by
      obtain ⟨d, hm, h1, h2⟩ := s1 s hs
      rw [← h2, hdeps d hm, h1])).2]
    exact hs σ.val
  obtain ⟨d, hm, hsig, -⟩ := s1 s hmem
  have g2 := g.steps h2
  obtain ⟨-, k2, k3, -, -⟩ := h2.gets.keep g.calm
  have hd2 : w2.st.dead e = false := by rw [k2]; exact hd1
  obtain ⟨st2, L2, hf2, hL2, -, -, -, -, -, -, -, t7, t8⟩ := flush_spec g2
  have hrun := rerun (blocks R) g2.calm limit hf2 he hd2 (d := d) (by rw [k3]; exact hm)
    (by rw [hsig, hdeps d hm, hsig]; exact hv) hL2
  have hin : e ∈ (runsOf L2).filter (fun e => !w2.st.dead e) :=
    List.mem_filter.mpr ⟨mem_runsOf.mpr hrun, by simp [hd2]⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hin
  refine ⟨A.map (fun e => .out e (now R w2 (R.prog e))), B.map (fun e => .out e (now R w2 (R.prog e))), ?_,
    ((t8 e he hd2).2.1 hrun).2⟩
  rw [t7, hAB]; simp

end

end SvelteRender.Pkg01SourceText05
