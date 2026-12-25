/-
  Annex D.1, package 05-derived-effects-05: the theorems of `derived.destructure`, `derived.destructure.iterable`
  and `derived.destructure.override`, for any pattern, any derived expression and any state of any history.

  Clause references: sec-derived-variables, sec-desugarderiveddestructuring, sec-initializederiveddeclarator,
  sec-derived-override.
-/
import SvelteReactivity.Pkg05DerivedEffects05Pattern

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### The declaration -/

/-- The deriveds of a declaration exist: they have their functions, and only the variables of a `let` declaration
  can be assigned. -/
def Installed (isLet : Bool) (st : St) (l : List DDecl) : Prop :=
  ∀ d ∈ l, st.made d.num = true ∧ st.fn d.num = d.code ∧ st.lets d.num = (isLet && d.name.isSome)

/-- They exist forever. -/
theorem Installed.mono {isLet : Bool} {a b : St} {l : List DDecl} (h : Installed isLet a l) (hg : Grows a b) : Installed isLet b l := by
  intro d hd
  obtain ⟨h1, h2, h3⟩ := h d hd
  obtain ⟨x, y, z⟩ := hg.fn d.num (.inl h1)
  exact ⟨x.trans h1, y.trans h2, z.trans h3⟩

theorem Installed.inst {isLet : Bool} {st : St} {l : List DDecl} (hi : Inv st) (h : Installed isLet st l) : Inst st l := by
  intro d hd
  obtain ⟨_, h2, h3⟩ := h d hd
  refine ⟨h2, fun hn => ?_⟩
  cases ha : st.d.asg d.num with
  | false => rfl
  | true => have := (hi.asg _ ha).1; rw [h3, hn] at this; simp at this

/-- **A declaration evaluates nothing** (derived.lazy, derived.lazy.expression): whatever the deriveds are and however
  the declaration ends, no derived is evaluated, no state variable is written, and no ordinary variable, iterator
  or console is touched; only the bindings are initialized. -/
theorem declare_lazy (isLet : Bool) (up : Nat → St → St) : ∀ (l : List DDecl) (st : St) (acc : List (Dep Cmp)),
    let b := (exec up .none (declare isLet l) st acc).st
    b.d = st.d ∧ b.rd = st.rd ∧ b.asn = st.asn ∧ b.bad = st.bad ∧
      ∃ q, b.host = { st.host with dlive := q }
  | [], st, _ => ⟨rfl, rfl, rfl, rfl, st.host.dlive, rfl⟩
  | d :: ds, st, acc => by
    dsimp only
    unfold declare exec
    split
    · exact ⟨rfl, rfl, rfl, rfl, st.host.dlive, rfl⟩
    · obtain ⟨h1, h2, h3, h4, q, h5⟩ := declare_lazy isLet up ds { newDer d.num (isLet && d.name.isSome) d.code st with
        host := if d.name.isSome then { st.host with dlive := fset st.host.dlive d.num true } else st.host } acc
      refine ⟨h1, h2, h3, h4, q, h5.trans ?_⟩
      dsimp only; split <;> rfl

theorem declare_live (isLet : Bool) (up : Nat → St → St) (k : Nat) : ∀ (l : List DDecl) (st : St) (acc : List (Dep Cmp)),
    st.host.dlive k = true → (exec up .none (declare isLet l) st acc).st.host.dlive k = true
  | [], _, _, h => h
  | d :: ds, st, acc, h => by
    unfold declare exec
    split
    · exact h
    · refine declare_live isLet up k ds _ acc ?_
      dsimp only; split
      · simp only [fset]; split
        · rfl
        · exact h
      · exact h

/-- After a declaration that completes, its deriveds exist and the variables are initialized. -/
theorem declare_installs (isLet : Bool) : ∀ (l : List DDecl) (st : St) (v : Val), Inv st →
    (exec upd .none (declare isLet l) st []).res = .ok v →
    Installed isLet (exec upd .none (declare isLet l) st []).st l ∧
    (∀ x k, (x, k) ∈ binds l → (exec upd .none (declare isLet l) st []).st.host.dlive k = true)
  | [], _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩
  | d :: ds, st, v, hi, h => by
    have hup : ∀ j, Mode.none.below j = true → UpOK upd j := fun j _ => upd_ok j
    unfold declare exec at h ⊢
    split at h
    · cases h
    · rename_i hg
      rw [ite_eq_right hg]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hg
      obtain ⟨_, i1⟩ := newDer_grows d.num (isLet && d.name.isSome) d.code st hi hg.1.2 (by omega)
      have i2 : Inv { newDer d.num (isLet && d.name.isSome) d.code st with
          host := if d.name.isSome then { st.host with dlive := fset st.host.dlive d.num true } else st.host } :=
        i1.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) id
      obtain ⟨h1, h2⟩ := declare_installs isLet ds _ v i2 h
      have hgr := (exec_ok hup (declare isLet ds) _ [] (Pre.start i2)).grows
      refine ⟨fun d' hd' => ?_, fun x k hk => ?_⟩
      · rcases List.mem_cons.mp hd' with rfl | hd'
        · obtain ⟨a, b, c⟩ := hgr.fn d'.num (.inl (by simp [newDer]))
          exact ⟨a.trans (by simp [newDer]), b.trans (by simp [newDer]), c.trans (by simp [newDer])⟩
        · exact h1 d' hd'
      · have hk : (x, k) ∈ (d.name.map (fun x => (x, d.num))).toList ++ binds ds := by
          cases hn : d.name <;> simpa [binds, hn] using hk
        rcases List.mem_append.mp hk with hk | hk
        · cases hn : d.name with
          | none => rw [hn] at hk; simp at hk
          | some y =>
            rw [hn] at hk; simp at hk
            refine declare_live isLet upd k ds _ [] ?_
            simp [hk.2]
        · exact h2 x k hk

mutual
/-- The deriveds of a target have consecutive numbers. -/
theorem dTgt_nums : ∀ (p : Pat) (f : Code) (b : Nat), (dTgt p f b).map (·.num) = List.range' b (dTgt p f b).length
  | .id x, f, b => by simp [dTgt]
  | .obj ps, f, b => by simp [dTgt, List.range'_succ, dProps_nums ps b [] (b + 1)]
  | .arr es, f, b => by simp [dTgt, List.range'_succ, dElems_nums es (b + 1) 0 (b + 2)]
theorem dProps_nums : ∀ (ps : PProps) (src : Nat) (excl : List String) (b : Nat),
    (dProps ps src excl b).map (·.num) = List.range' b (dProps ps src excl b).length
  | .nil, _, _, _ => by simp [dProps]
  | .rest x, _, _, b => by simp [dProps]
  | .cons key d p ps, src, excl, b => by
    simp only [dProps, List.map_append, List.length_append, dTgt_nums p, dProps_nums ps, List.range'_append_1]
theorem dElems_nums : ∀ (es : PElems) (l i b : Nat), (dElems es l i b).map (·.num) = List.range' b (dElems es l i b).length
  | .nil, _, _, _ => by simp [dElems]
  | .rest p, l, i, b => by simp only [dElems, dTgt_nums p]
  | .hole es, l, i, b => by simp only [dElems, dElems_nums es]
  | .cons d p es, l, i, b => by
    simp only [dElems, List.map_append, List.length_append, dTgt_nums p, dElems_nums es, List.range'_append_1]
end

/-- A declaration completes if its numbers are new. -/
theorem declare_completes (isLet : Bool) (up : Nat → St → St) : ∀ (l : List DDecl) (st : St) (acc : List (Dep Cmp)),
    (l.map (·.num)).Nodup → (∀ d ∈ l, st.made d.num = false ∧ st.d.runs d.num = 0) →
    (exec up .none (declare isLet l) st acc).res = .ok .undef
  | [], _, _, _, _ => rfl
  | d :: ds, st, acc, hn, h => by
    obtain ⟨h1, h2⟩ := h d (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold declare exec
    rw [ite_eq_right (by simp [Mode.isDer, h1, h2])]
    refine declare_completes isLet up ds _ acc hn.2 (fun d' hd' => ?_)
    have hne : d'.num ≠ d.num := fun h => hn.1 (h ▸ List.mem_map_of_mem hd')
    obtain ⟨a, b⟩ := h d' (List.mem_cons_of_mem _ hd')
    exact ⟨by simpa [newDer, fset, hne] using a, b⟩

/-- **The declaration of a pattern** (sec-initializederiveddeclarator, step 5): from numbers that are not used, it
  completes, creates the deriveds of DesugarDerivedDestructuring, initializes the variables, and evaluates
  nothing (`declare_lazy`). -/
theorem declare_pattern {st : St} (hi : Inv st) (isLet : Bool) (p : Pat) (f : Code) (w : Nat)
    (hnew : ∀ k, w ≤ k → st.made k = false ∧ st.d.runs k = 0) :
    let o := exec upd .none (declare isLet (dTgt p f w)) st []
    o.res = .ok .undef ∧ Inv o.st ∧ Installed isLet o.st (dTgt p f w) ∧ (∀ x k, (x, k) ∈ binds (dTgt p f w) → o.st.host.dlive k = true) ∧
      o.st.d = st.d := by
  have hr : (exec upd .none (declare isLet (dTgt p f w)) st []).res = .ok .undef := by
    refine declare_completes isLet upd _ st [] (by rw [dTgt_nums]; exact List.nodup_range') (fun d hd => hnew d.num ?_)
    have : d.num ∈ (dTgt p f w).map (·.num) := List.mem_map_of_mem hd
    rw [dTgt_nums, List.mem_range'_1] at this; exact this.1
  obtain ⟨h1, h2⟩ := declare_installs isLet _ st _ hi hr
  exact ⟨hr, (prog_ok (m := .none) _ hi).2.1, h1, h2, (declare_lazy isLet upd _ st []).1⟩

/-! ### derived.destructure -/

/-- A derived that depends on the derived `b` for its value: if it is up to date and not assigned, so is `b`, and it
  throws what `b` throws. -/
def From (st : St) (b k : Nat) : Prop :=
  XM.fresh st.d (.der k) → st.d.asg k = false →
    XM.fresh st.d (.der b) ∧ st.d.asg b = false ∧ ∀ e, st.d.cur (.der b) = .error e → st.d.cur (.der k) = .error e

theorem From.trans {st : St} {a b c : Nat} (h1 : From st a b) (h2 : From st b c) : From st a c := by
  intro hf ha
  obtain ⟨x, y, z⟩ := h2 hf ha
  obtain ⟨x', y', z'⟩ := h1 x y
  exact ⟨x', y', fun e he => z e (z' e he)⟩

theorem from_src {st : St} (hi : Inv st) (hb : st.bad = false) {k src : Nat} {f : Val → Code} (hc : st.fn k = (getDer src).then f)
    (ha : st.d.asg src = false) : From st src k := by
  intro hf hk
  obtain ⟨r, h1, h2⟩ := consistent hi hf hk hb
  rw [hc] at h2
  have h2 := h2.mono (R' := Fresh st) (o' := st.d.cur) (fun s hs => ⟨hs.2, rfl⟩)
  obtain ⟨x, h3, h4⟩ := poss_then h2
  obtain ⟨hfs, rfl⟩ := poss_getDer h3
  refine ⟨hfs, ha, fun e he => ?_⟩
  rcases h4 with ⟨v, h4, _⟩ | ⟨e', h4, h5⟩
  · rw [he] at h4; cases h4
  · rw [he] at h4; cases h4
    rw [fresh_cur hf] at h1; exact (Option.some.inj h1).trans h5

theorem dTgt_head (p : Pat) (f : Code) (b : Nat) : ∃ nm, (⟨b, f, nm⟩ : DDecl) ∈ dTgt p f b := by
  cases p with
  | id x => exact ⟨some x, by simp [dTgt]⟩
  | obj ps => exact ⟨none, by simp [dTgt]⟩
  | arr es => exact ⟨none, by simp [dTgt]⟩

mutual
theorem tgt_from {st : St} (hi : Inv st) (hb : st.bad = false) : ∀ (p : Pat) (f : Code) (b : Nat), Inst st (dTgt p f b) →
    ∀ x k, (x, k) ∈ binds (dTgt p f b) → From st b k
  | .id x, f, b, _, y, k, h => by
    simp [dTgt, binds] at h
    rw [h.2]; exact fun h1 h2 => ⟨h1, h2, fun _ h => h⟩
  | .obj ps, f, b, hin, y, k, h => by
    have ha := (hin ⟨b, f, none⟩ (by simp [dTgt])).2 rfl
    exact props_from hi hb ps b [] (b + 1) (fun d hd => hin d (by simp [dTgt, hd])) ha y k (by simpa [dTgt, binds] using h)
  | .arr es, f, b, hin, y, k, h => by
    have ha := (hin ⟨b, f, none⟩ (by simp [dTgt])).2 rfl
    obtain ⟨hl, hla⟩ := hin ⟨b + 1, listCode b es.count es.hasRest, none⟩ (by simp [dTgt])
    exact (from_src hi hb hl ha).trans
      (elems_from hi hb es (b + 1) 0 (b + 2) (fun d hd => hin d (by simp [dTgt, hd])) (hla rfl) y k (by simpa [dTgt, binds] using h))
theorem props_from {st : St} (hi : Inv st) (hb : st.bad = false) : ∀ (ps : PProps) (src : Nat) (excl : List String) (b : Nat),
    Inst st (dProps ps src excl b) → st.d.asg src = false → ∀ x k, (x, k) ∈ binds (dProps ps src excl b) → From st src k
  | .nil, _, _, _, _, _, _, _, h => by simp [dProps, binds] at h
  | .rest x, src, excl, b, hin, ha, y, k, h => by
    simp [dProps, binds] at h
    rw [h.2]; exact from_src hi hb (hin ⟨b, restCode src excl, some x⟩ (by simp [dProps])).1 ha
  | .cons key d p ps, src, excl, b, hin, ha, y, k, h => by
    simp only [dProps] at hin h
    rw [binds_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨nm, hm⟩ := dTgt_head p (propCode src key d) b
      exact (from_src hi hb (hin.left _ hm).1 ha).trans (tgt_from hi hb p _ b hin.left y k h)
    · exact props_from hi hb ps src _ _ hin.right ha y k h
theorem elems_from {st : St} (hi : Inv st) (hb : st.bad = false) : ∀ (es : PElems) (l i b : Nat),
    Inst st (dElems es l i b) → st.d.asg l = false → ∀ x k, (x, k) ∈ binds (dElems es l i b) → From st l k
  | .nil, _, _, _, _, _, _, _, h => by simp [dElems, binds] at h
  | .rest p, l, i, b, hin, ha, y, k, h => by
    simp only [dElems] at hin h
    obtain ⟨nm, hm⟩ := dTgt_head p (tailCode l i) b
    exact (from_src hi hb (hin _ hm).1 ha).trans (tgt_from hi hb p _ b hin y k h)
  | .hole es, l, i, b, hin, ha, y, k, h => by
    simp only [dElems] at hin h
    exact elems_from hi hb es l _ b hin ha y k h
  | .cons d p es, l, i, b, hin, ha, y, k, h => by
    simp only [dElems] at hin h
    rw [binds_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨nm, hm⟩ := dTgt_head p (elemCode l i d) b
      exact (from_src hi hb (hin.left _ hm).1 ha).trans (tgt_from hi hb p _ b hin.left y k h)
    · exact elems_from hi hb es l _ _ hin.right ha y k h
end

/-- **A destructured variable has the value that ECMAScript destructuring binds** (derived.destructure). Let a
  destructuring declarator with the pattern `p`, whose derived expression is evaluated by `f`, have created its
  deriveds from the number `w`, at any time before the state `st`, whatever the program did since. Read the
  variable `x`, by any code. Then in the state `s` after the read, unless `x` holds an assigned value:
  * `w` is up to date: it holds the completion of the derived expression on the current values of the signals that
    it reads;
  * if that is a value `v`, and `esPat`, the destructuring of ECMA-262, binds `env` when it destructures `v`, then
    the read returns the value that `env` has for `x`, unless the evaluation of a default value of the pattern threw:
    then it throws that exception (`Fits`; without default values it returns the value, `destructure_value`);
  * if the derived expression throws, the read throws the same value.
  `D` gives the values of the default values that `esPat` needs; `bad = false` says that the numbering is
  topological. -/
theorem destructure {st : St} (hi : Inv st) {isLet : Bool} {p : Pat} {f : Code} {w : Nat} (hin : Installed isLet st (dTgt p f w))
    {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) :
    let s := readSt k st
    s.bad = false → s.d.asg k = false →
    (XM.fresh s.d (.der w) ∧ Poss s.d.cur (Fresh s) f (s.d.cur (.der w))) ∧
    (∀ (D : Code → Cmp) (v : Val) (env : Binds), s.d.cur (.der w) = .ok v → (∀ c ∈ p.defs, IsDefault s D c) →
      esPat s.d.cur D p v = .ok env → ∃ a, (x, a) ∈ env ∧ Fits s p.defs a (s.d.cur (.der k))) ∧
    (∀ e, s.d.cur (.der w) = .error e → s.d.cur (.der k) = .error e) := by
  intro s hb ha
  obtain ⟨hE, hs, hf, _⟩ := read_ok k hi
  have hin' : Inst s (dTgt p f w) := (hin.mono hE.toGrows).inst hs
  obtain ⟨h1, h2, h3⟩ := tgt_from hs hb p f w hin' x k hx hf ha
  obtain ⟨nm, hm⟩ := dTgt_head p f w
  refine ⟨⟨h1, ?_⟩, fun D v env hv hd h => ?_, h3⟩
  · obtain ⟨r, h4, h5⟩ := consistent hs h1 h2 hb
    rw [fresh_cur h1] at h4; cases h4
    rw [(hin' _ hm).1] at h5
    exact h5.mono (fun s hs => ⟨hs.2, rfl⟩)
  · have := tgt_binds hs hb D p.defs p f w v env (fun c hc => ⟨hc, hd c hc⟩) hin' (fun _ _ => .inl ⟨v, hv, rfl⟩) h
    obtain ⟨a, ha1, ha2⟩ := this.mem hx
    exact ⟨a, ha1, ha2 hf ha⟩

/-- Without default values nothing can fail: the completion is the value. -/
theorem fits_value {st : St} {v : Val} {r : Cmp} (h : Fits st [] v r) : ∃ w, r = .ok w ∧ like v w := by
  rcases h with h | ⟨_, h, _⟩
  · exact h
  · exact absurd h List.not_mem_nil

/-- **The value of a variable of a pattern without default values** (derived.destructure): if ECMAScript destructuring of
  the value `v` of the derived expression binds `env`, a read of `x` returns the value that `env` has for it. -/
theorem destructure_value {st : St} (hi : Inv st) {isLet : Bool} {p : Pat} {f : Code} {w : Nat} (hin : Installed isLet st (dTgt p f w))
    (hd : p.defs = []) {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) (hb : (readSt k st).bad = false)
    (ha : (readSt k st).d.asg k = false) {v : Val} {env : Binds} (hv : (readSt k st).d.cur (.der w) = .ok v)
    (h : esPat (readSt k st).d.cur (fun _ => .ok .undef) p v = .ok env) :
    ∃ a r, (x, a) ∈ env ∧ (readSt k st).d.cur (.der k) = .ok r ∧ like a r := by
  obtain ⟨a, h1, h2⟩ := (destructure hi hin hx hb ha).2.1 _ v env hv (by rw [hd]; exact fun _ h => absurd h List.not_mem_nil) h
  rw [hd] at h2
  obtain ⟨r, h3, h4⟩ := fits_value h2
  exact ⟨a, r, h1, h3, h4⟩

/-- **At most one evaluation of the derived expression per change** (derived.destructure): however many variables the
  pattern binds, and however often and in whatever order they are read, the derived expression is evaluated at
  most once if nothing is written in between; and it is not evaluated at all while none of its dependencies
  changes, whatever else the program does. -/
theorem destructure_once {st : St} (hi : Inv st) (w : Nat) (ks : List Nat) :
    (readAll ks st).d.runs w ≤ st.d.runs w + 1 ∧
    (XM.fresh st.d (.der w) → ∀ b, Grows st b → Unchanged w st b → b.d.runs w = st.d.runs w) :=
  ⟨reads_once hi ks w, fun hf _ hg hu => (memo hf hg hu).1⟩

/-- **A change of a dependency changes the variables** (derived.destructure): after the variable `x` was read in the
  state `a`, if a dependency that the derived expression had then has changed at the time of a later read of `x`,
  the derived expression was evaluated again in between; so `destructure` gives `x` the value for the new one. -/
theorem destructure_reruns {a b : St} (hb : Inv b) (hg : Grows a b) {isLet : Bool} {p : Pat} {f : Code} {w : Nat}
    (hin : Installed isLet a (dTgt p f w)) {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) (hf : XM.fresh a.d (.der w))
    (hbad : (readSt k b).bad = false) (hasg : (readSt k b).d.asg k = false)
    (hch : ∃ e ∈ a.d.deps w, (readSt k b).d.curVer e.sig ≠ a.d.curVer e.sig) : a.d.runs w < (readSt k b).d.runs w := by
  have h := (destructure hb (hin.mono hg) hx hbad hasg).1.1
  exact (changed_reruns (hg.trans (read_ok k hb).1.toGrows) hf h hch).1

/-! ### derived.destructure.iterable -/

/-- The target number `j` of an array pattern, with its default value; none for a hole and for the rest element. -/
def PElems.target : PElems → Nat → Option (Option Code × Pat)
  | .nil, _ => none
  | .rest _, _ => none
  | .hole _, 0 => none
  | .hole es, j + 1 => es.target j
  | .cons d p _, 0 => some (d, p)
  | .cons _ _ es, j + 1 => es.target j

/-- The derived of a target of an array pattern reads the derived of the list at the index of the target. -/
theorem elem_decl : ∀ (es : PElems) (l i b j : Nat) (d : Option Code) (p : Pat), es.target j = some (d, p) →
    ∃ b' nm, (⟨b', elemCode l (i + j) d, nm⟩ : DDecl) ∈ dElems es l i b
  | .nil, _, _, _, _, _, _, h => by cases h
  | .rest _, _, _, _, _, _, _, h => by cases h
  | .hole _, _, _, _, 0, _, _, h => by cases h
  | .hole es, l, i, b, j + 1, d, p, h => by
    simp only [dElems]
    have := elem_decl es l (i + 1) b j d p h
    rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
  | .cons d' p' es, l, i, b, 0, d, p, h => by
    cases h
    obtain ⟨nm, hm⟩ := dTgt_head p' (elemCode l i d') b
    exact ⟨b, nm, by simp only [dElems]; exact List.mem_append_left _ hm⟩
  | .cons d' p' es, l, i, b, j + 1, d, p, h => by
    simp only [dElems]
    obtain ⟨b', nm, h'⟩ := elem_decl es l (i + 1) (b + (dTgt p' (elemCode l i d') b).length) j d p h
    rw [Nat.add_assoc, Nat.add_comm 1 j] at h'
    exact ⟨b', nm, List.mem_append_right _ h'⟩

/-- What an iteration does to the host state (ECMA-262): the iterable is opened once; there are `m` steps, as many as
  the pattern has elements, or up to the one that finds the iterator done; the iterator is closed exactly if it
  was not found done; nothing else is iterated. -/
theorem itTake_host (id : Nat) (name : String) (items : List Slot) : ∀ (n : Nat) (h : Host),
    let q := itTake id name items n h
    q.1.opens = h.opens ∧ q.1.next = h.next ∧ q.1.cells = h.cells ∧
    q.2.2 = decide (items.length - h.pos id < n) ∧
    q.1.log = h.log ++ List.replicate (min n (items.length - h.pos id + 1)) (.str (name ++ " next")) ∧
    q.1.pos = fset h.pos id (h.pos id + min n (items.length - h.pos id))
  | 0, h => by
    refine ⟨rfl, rfl, rfl, by simp [itTake], by simp [itTake], ?_⟩
    funext j; simp only [itTake, fset]; split <;> simp_all
  | n + 1, h => by
    unfold itTake
    dsimp only
    split
    · rename_i hn
      have : items.length ≤ h.pos id := List.getElem?_eq_none_iff.mp hn
      have h0 : items.length - h.pos id = 0 := by omega
      refine ⟨rfl, rfl, rfl, by simp [h0], by simp [h0], ?_⟩
      funext j; simp only [h0, fset]; split <;> simp_all
    · rename_i x hx
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := itTake_host id name items n
        { h with log := h.log ++ [.str (name ++ " next")], pos := fset h.pos id (h.pos id + 1) }
      refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
      · rw [h4]; simp only [fset_same, decide_eq_decide]; omega
      · rw [h5]; simp only [fset_same, List.append_assoc]
        rw [show min (n + 1) (items.length - h.pos id + 1) = min n (items.length - (h.pos id + 1) + 1) + 1 by omega,
          List.replicate_succ]; rfl
      · rw [h6]; funext j
        simp only [fset]; split
        · simp only [ite_true]; omega
        · rfl

theorem iterate_host (id : Nat) (once : Bool) (name : String) (items : List Slot) (n : Nat) (rest : Bool) (h : Host) :
    let h' := (iterate id once name items n rest h).1
    let left := items.length - (if once then h.pos id else 0)
    h'.opens = fset h.opens id (h.opens id + 1) ∧
    h'.log = h.log ++ .str (name ++ " open") ::
      (List.replicate (if rest then left + 1 else min n (left + 1)) (.str (name ++ " next")) ++
        if rest || decide (left < n) then [] else [.str (name ++ " return")]) ∧
    (once = true → items.length ≤ h'.pos id) := by
  dsimp only
  have hp : (itOpen id once name h).pos id = if once then h.pos id else 0 := by cases once <;> simp [itOpen]
  have ho : (itOpen id once name h).opens = fset h.opens id (h.opens id + 1) := rfl
  have hl : (itOpen id once name h).log = h.log ++ [.str (name ++ " open")] := rfl
  obtain ⟨h1, _, _, h4, h5, h6⟩ := itTake_host id name items (if rest then items.length + 1 else n) (itOpen id once name h)
  rw [hp] at h4 h5 h6
  rw [ho] at h1; rw [hl] at h5
  generalize hleft : items.length - (if once then h.pos id else 0) = left at h4 h5 h6 ⊢
  have hle : left ≤ items.length := by omega
  have hm : min (if rest then items.length + 1 else n) (left + 1) = if rest then left + 1 else min n (left + 1) := by
    cases rest
    · rfl
    · simp only [ite_true]; omega
  have hd : (itTake id name items (if rest then items.length + 1 else n) (itOpen id once name h)).2.2 = (rest || decide (left < n)) := by
    rw [h4]; cases rest
    · rfl
    · simp only [ite_true, Bool.true_or, decide_eq_true_eq]; omega
  rw [hm] at h5
  have hc : (itTake id name items (if rest then items.length + 1 else n) (itOpen id once name h)).1 =
      (itTake id name items (if rest then items.length + 1 else n) (itOpen id once name h)).1 := rfl
  unfold iterate
  dsimp only
  rw [hd]
  generalize itTake id name items (if rest then items.length + 1 else n) (itOpen id once name h) = q at h1 h5 h6 ⊢
  cases hr : (rest || decide (left < n)) with
  | true =>
    simp only [ite_true]
    refine ⟨h1, by rw [h5]; simp, fun ho => ?_⟩
    subst ho
    rw [h6]; simp only [fset_same, ite_true] at hleft ⊢
    cases rest
    · simp at hr ⊢; omega
    · simp only [ite_true]; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨h1, by simp only [itClose, h5]; simp, fun ho => by simp [itClose, ho]⟩

/-- **The value is iterated once per evaluation** (derived.destructure.iterable). `l` is the derived of the list of an
  array pattern, whose value comes from the derived `src` (for the pattern of the declarator, the derived
  expression). When a read evaluates `l` and the value of `src` is an iterable, then, from the host state `s1.host`
  in which `src` is up to date, the iteration `iterate` is performed exactly once (its effects, among them one call
  of `[Symbol.iterator]`, are those of `iterate_host`), and `l` holds the values that this one iteration gave. The
  only dependency of `l` is `src`. -/
theorem iterated_once {st : St} (hi : Inv st) {l src n : Nat} {rest : Bool} (hl : st.fn l = listCode src n rest) (hs : src < l)
    (hrun : (readSt l st).d.runs l ≠ st.d.runs l) {id : Nat} {once : Bool} {name : String} {items : Slots}
    (hv : (readSt l st).d.cur (.der src) = .ok (.iter id once name items)) :
    ∃ s1 id', Eval l st s1 ∧ XM.fresh s1.d (.der src) ∧ (XM.fresh st.d (.der src) → st.d.runs l = 0 → s1.host = st.host) ∧
      (readSt l st).host = { (iterate id once name items.toList n rest s1.host).1 with
        next := (iterate id once name items.toList n rest s1.host).1.next + 1 } ∧
      (readSt l st).d.cur (.der l) = .ok (.arr id' (.ofList ((iterate id once name items.toList n rest s1.host).2.map .data))) ∧
      (readSt l st).d.deps l = [⟨.der src, (readSt l st).d.curVer (.der src), .ok (.iter id once name items)⟩] := by
  obtain ⟨_, _, _, ho⟩ := read_ok l hi
  cases ho with
  | kept h _ _ => exact absurd h.runs hrun
  | evaluated s h1 h2 h3 _ h4 h5 =>
    have h4 : Stored l _ (readSt l st) (exec (upBelow l) (.derived l) (st.fn l) s []) := h4
    have h5 : Eval (l + 1) (exec (upBelow l) (.derived l) (st.fn l) s []).st (readSt l st) := h5
    rw [hl] at h4 h5
    -- the read of the source
    have hup : ∀ j, (Mode.derived l).below j = true → UpOK (upBelow l) j := fun j h => upBelow_ok (below_lt h)
    have hbl : (Mode.derived l).below src = true := by simpa [Mode.below] using hs
    obtain ⟨hE, hi1, hf1⟩ := hup src hbl _ (count_inv h2 src) (.inl (by simp))
    have hs1 : upBelow l src { s with rd := fset s.rd src (s.rd src + 1) } = readSt src s := by simp [upBelow, hs, readSt]
    rw [hs1] at hE hi1 hf1
    have hget : exec (upBelow l) (.derived l) (getDer src) s [] =
        ⟨readSt src s, (readSt src s).d.cur (.der src), [⟨.der src, (readSt src s).d.curVer (.der src), (readSt src s).d.cur (.der src)⟩]⟩ := by
      have : exec (upBelow l) (.derived l) (getDer src) s [] =
          ⟨readSt src s, (readSt src s).d.cur (.der src), note (.derived l) true (.der src) (readSt src s) []⟩ := by
        simp only [getDer, exec, readSig, hbl, ite_true, hs1]
        cases (readSt src s).d.cur (.der src) <;> rfl
      rw [this]; simp [note, XM.recordX, lookup]
    -- the state after the evaluation
    have hE1 : Eval l s (readSt src s) := (count_eval l s src).trans (hE.weaken (by omega))
    have hE2 : ∃ k, Eval k (readSt src s) (exec (upBelow l) (.derived l) (listCode src n rest) s []).st := by
      refine ⟨l, ?_⟩
      unfold listCode Code.then
      rw [exec_bind, hget]
      exact ((exec_ok hup _ _ _ ⟨hi1, fun e he => by
        simp only [List.mem_singleton] at he; subst he
        exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, fun m hm => by cases hm; exact Nat.lt_of_lt_of_le (by simp) (hE.rd _)⟩⟩).der l rfl).1
    obtain ⟨k2, hE2⟩ := hE2
    have hf2 := fresh_sig hE2 hf1
    have hf3 := fresh_sig h5 hf2.1
    have hcur : (readSt src s).d.cur (.der src) = .ok (.iter id once name items) := by rw [← hf2.2.2, ← hf3.2.2]; exact hv
    have hex : exec (upBelow l) (.derived l) (listCode src n rest) s [] =
        ⟨{ readSt src s with host := { (iterate id once name items.toList n rest (readSt src s).host).1 with
            next := (iterate id once name items.toList n rest (readSt src s).host).1.next + 1 } },
          .ok (.arr (iterate id once name items.toList n rest (readSt src s).host).1.next
            (.ofList ((iterate id once name items.toList n rest (readSt src s).host).2.map .data))),
          [⟨.der src, (readSt src s).d.curVer (.der src), .ok (.iter id once name items)⟩]⟩ := by
      unfold listCode
      rw [exec_then_ok (by rw [hget]; exact hcur), hget, hcur]
      rfl
    refine ⟨readSt src s, (iterate id once name items.toList n rest (readSt src s).host).1.next, ((count_eval l st l).trans h1).trans hE1, hf1, fun hfs hr => ?_, ?_, ?_, ?_⟩
    · have := h3 ((hi.noneIff l).2 hr)
      subst this
      have hfs' := (fresh_sig (count_eval l st l) hfs).1
      show (upd src _).host = _
      rw [upd_fresh src _ (fresh_sig (count_eval l _ src) hfs').1]
    · rw [h4.host, hex]
    · simp only [XM.DS.cur]; rw [h4.dval, hex]; rfl
    · rw [h4.deps, hex]
      have : (readSt l st).d.curVer (.der src) = (readSt src s).d.curVer (.der src) := hf3.2.1.trans hf2.2.1
      rw [this]

/-- **It is not iterated again for the same value** (derived.destructure.iterable): after the read of the list,
  whatever the program does, as long as `src` has no new value (sec-setderivedvalue), the function of `l`, the only
  one that iterates, is not called. -/
theorem not_iterated_again {st b : St} {l src : Nat} {x : Cmp} {ver : Nat} (hf : XM.fresh st.d (.der l))
    (hd : st.d.deps l = [⟨.der src, ver, x⟩]) (hg : Grows st b) (hu : b.d.curVer (.der src) = st.d.curVer (.der src)) :
    b.d.runs l = st.d.runs l :=
  (memo hf hg (fun e he => by rw [hd] at he; simp only [List.mem_singleton] at he; subst he; exact hu)).1

/-- **The variables receive consecutive values of that one iteration** (derived.destructure.iterable): in any later
  state in which the derived `k` of the target at index `i` is up to date and holds no assigned value, the list is
  up to date, and `k` holds its value at index `i` (undefined past the end). For a one-shot iterator that had
  given `pos` items before the iteration, that is item `pos + i` (`iterate_vals`). -/
theorem element_value {st : St} (hi : Inv st) (hb : st.bad = false) {k l i : Nat} (hk : st.fn k = elemCode l i none)
    (hf : XM.fresh st.d (.der k)) (ha : st.d.asg k = false) {id : Nat} {vs : List Val}
    (hl : st.d.cur (.der l) = .ok (.arr id (.ofList (vs.map .data)))) :
    XM.fresh st.d (.der l) ∧ st.d.cur (.der k) = .ok ((vs[i]?).getD .undef) := by
  obtain ⟨r, h1, h2⟩ := consistent hi hf ha hb
  rw [hk] at h2
  obtain ⟨x, h3, h4⟩ := poss_then h2
  obtain ⟨hfl, rfl⟩ := poss_getDer h3
  refine ⟨hfl.2, ?_⟩
  rw [fresh_cur hf] at h1
  rcases h4 with ⟨v, h4, h5⟩ | ⟨e, h4, _⟩
  · rw [hl] at h4; cases h4
    rw [Option.some.inj h1, show r = _ from h5]
    simp only [listAt, slots_ofList, List.getElem?_map, Option.map_map, Function.comp_def, itemVal, Option.map_id_fun', _root_.id]
  · rw [hl] at h4; cases h4

theorem one_shot_values (id : Nat) (name : String) (items : List Slot) (n i : Nat) (rest : Bool) (h : Host) (hi : i < n ∨ rest = true) :
    ((iterate id true name items n rest h).2)[i]? = (items[h.pos id + i]?).map itemVal := by
  rw [iterate_vals]
  simp only [ite_true, List.getElem?_map]
  cases rest with
  | true => simp
  | false =>
    have : i < n := by rcases hi with h | h; exact h; cases h
    simp [List.getElem?_take, this]

/-- **Reading a variable does not iterate**: when the list is up to date, the first read of the derived of a target
  without a default value leaves the host state, with all iterators, as it is. -/
theorem element_read_host {st : St} (hi : Inv st) {k l i : Nat} (hk : st.fn k = elemCode l i none) (hr : st.d.runs k = 0)
    (hlk : l < k) (hf : XM.fresh st.d (.der l)) : (readSt k st).host = st.host := by
  rw [(first_read hi k hr).2.1, hk]
  have hbl : (Mode.derived k).below l = true := by simpa [Mode.below] using hlk
  have hf1 := (fresh_sig (count_eval (l + 1) st k) hf).1
  have hs1 : upBelow k l { { st with rd := fset st.rd k (st.rd k + 1) } with
      rd := fset (fset st.rd k (st.rd k + 1)) l (fset st.rd k (st.rd k + 1) l + 1) } =
      { { st with rd := fset st.rd k (st.rd k + 1) } with rd := fset (fset st.rd k (st.rd k + 1)) l (fset st.rd k (st.rd k + 1) l + 1) } := by
    simp only [upBelow, hlk, ite_true]
    exact upd_fresh l _ (fresh_sig (count_eval (l + 1) _ l) hf1).1
  unfold elemCode Code.then
  rw [exec_bind]
  simp only [getDer, exec, readSig, hbl, ite_true, hs1]
  cases st.d.cur (.der l) <;> rfl

/-! ### derived.destructure.override -/

/-- **An assignment to a destructured variable affects only that variable** (derived.destructure.override). Let the
  variables of a `let` declarator exist, and assign `v` to the variable `x`, with the derived `k`, by any code that
  is not the function of a derived. Then
  * `x` can be assigned, and a read of it returns `v`;
  * every up-to-date derived that does not depend on `x` keeps its value and its dependencies and is not evaluated
    again: the derived expression and the list of an array pattern, and every other variable `y`, unless its
    default value reads `x`;
  * a later read of another variable `y` that holds no assigned value returns what ECMAScript destructuring of the
    value of the derived expression binds to `y` (`destructure`). -/
theorem destructure_override {st : St} (hi : Inv st) {p : Pat} {f : Code} {w : Nat} (hin : Installed true st (dTgt p f w))
    {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) (v : Val) :
    (∀ (m : Mode) acc, m.isDer = false → assignD upd m k v st acc = ⟨assignSt k v st, .ok v, acc⟩) ∧
    (readSt k (assignSt k v st)).d.cur (.der k) = .ok v ∧
    (∀ j, XM.fresh st.d (.der j) → ¬ Reach st k j → Eq1 j st (assignSt k v st) ∧ XM.fresh (assignSt k v st).d (.der j)) ∧
    Inv (assignSt k v st) ∧ Installed true (assignSt k v st) (dTgt p f w) := by
  have hl : st.lets k = true := by
    obtain ⟨d, hd, hdx⟩ := List.mem_filterMap.mp hx
    cases hn : d.name with
    | none => rw [hn] at hdx; cases hdx
    | some y => rw [hn] at hdx; cases hdx; rw [(hin d hd).2.2, hn]; rfl
  obtain ⟨h1, h2, _, _, h5, _⟩ := assign_read hi hl v
  exact ⟨fun m acc hm => assign_run hm hl v acc, h5, fun j hf hn => assign_frame hi hl v hf hn, h1, hin.mono h2⟩

/-- The variables of a pattern other than the assigned one are not marked as assigned by the assignment. -/
theorem assign_other_asg {st : St} (hi : Inv st) {k : Nat} (hl : st.lets k = true) (v : Val) {j : Nat} (hj : j ≠ k)
    (ha : st.d.asg j = false) : (assignSt k v st).d.asg j = false := by
  obtain ⟨_, _, _, hE⟩ := broughtUp_ok k hi
  have : (broughtUp k st).d.asg j = false := by
    rcases hE.der j with h | h
    · rw [(h.val (by rw [hE.asnE])).2.1]; exact ha
    · exact h.asg (by rw [hE.asnE])
  rw [assign_eq hl]
  rcases assignStep_cases (broughtUp k st).d k v with ⟨h, _⟩ | ⟨h, _⟩
  · dsimp only; rw [h]; exact this
  · dsimp only; rw [h]; simpa [XM.ovr, fset, hj] using this

/-- **The derived expression is not affected** by an assignment to a variable of the pattern (derived.destructure.override):
  it is not evaluated again, and keeps its value. -/
theorem override_keeps_whole {st : St} (hi : Inv st) {k w : Nat} (hl : st.lets k = true) (v : Val) (hk : w < k)
    (hf : XM.fresh st.d (.der w)) : Eq1 w st (assignSt k v st) ∧ XM.fresh (assignSt k v st).d (.der w) :=
  assign_frame hi hl v hf (fun h => absurd (reach_le hi h) (by omega))

/-- **The other variables after an assignment** (derived.destructure.override): assign `v` to `x`, and read another
  variable `y` of the pattern that held no assigned value. If the derived expression was up to date with the value
  `u`, and ECMAScript destructuring of `u` binds `env`, then the read returns the value that `env` has for `y` (or
  throws the exception of a default value, as in `destructure`), as if `x` had not been assigned, and the derived expression is not evaluated. -/
theorem override_others {st : St} (hi : Inv st) {p : Pat} {f : Code} {w : Nat} (hin : Installed true st (dTgt p f w))
    {x y : String} {k j : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) (hy : (y, j) ∈ binds (dTgt p f w)) (hjk : j ≠ k) (hwk : w < k) (v u : Val)
    (hf : XM.fresh st.d (.der w)) (hu : st.d.cur (.der w) = .ok u) (ha : st.d.asg j = false) :
    let s := readSt j (assignSt k v st)
    s.bad = false →
    s.d.runs w = st.d.runs w ∧
    ∀ (D : Code → Cmp) (env : Binds), (∀ c ∈ p.defs, IsDefault s D c) → esPat s.d.cur D p u = .ok env →
      ∃ a, (y, a) ∈ env ∧ Fits s p.defs a (s.d.cur (.der j)) := by
  intro s hb
  obtain ⟨_, _, _, h4, h5⟩ := destructure_override hi hin hx v
  have hl : st.lets k = true := by
    obtain ⟨d, hd, hdx⟩ := List.mem_filterMap.mp hx
    cases hn : d.name with
    | none => rw [hn] at hdx; cases hdx
    | some y => rw [hn] at hdx; cases hdx; rw [(hin d hd).2.2, hn]; rfl
  obtain ⟨e1, f1⟩ := override_keeps_whole hi hl v hwk hf
  obtain ⟨hE, _, _, _⟩ := read_ok j h4
  obtain ⟨e2, f2⟩ := fresh_frame hE w f1
  have hasg : s.d.asg j = false := by
    rcases hE.der j with h | h
    · rw [(h.val (by rw [hE.asnE])).2.1]; exact assign_other_asg hi hl v hjk ha
    · exact h.asg (by rw [hE.asnE])
  refine ⟨e2.runs.trans e1.runs, fun D env hd he => ?_⟩
  refine (destructure h4 h5 hy hb hasg).2.1 D u env ?_ hd he
  rw [← hu]; simp only [XM.DS.cur]; rw [e2.dval, e1.dval]

end SvelteReactivity.Pkg05DerivedEffects05
