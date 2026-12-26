/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the requirements of sec-legacy-dollar-props about
  the content of `$$props` and `$$restProps`, their assignment and the deletion of their keys, stated on
  the executions of `Pkg91AnnexBLegacy08`.
-/
import SvelteLegacy.Pkg91AnnexBLegacy08Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open SvelteCore

variable {P : Prog}

/-! ## Induction over the views of an instance -/

/-- A view of a new instance: no override, no deleted key. -/
def freshView : VSt := ⟨⟨[], []⟩, 0⟩

theorem flushInst_views (vars : Nat → Val) (i : Inst) :
    (flushInst P vars i).1.views = (runWriter P vars i).views :=
  (visits_core vars (readers P) (runWriter P vars i, [])).2.1

/-- The conditions under which a property `K` of the bindings of the parent and of the views holds after an
    operation: the parent's changes keep it, and so do the writing statement of the component, and the
    assignments and deletions of the operations `ops`. -/
structure Kept (P : Prog) (ops : List Op) (K : (Nat → Val) → (Bool → VSt) → Prop) : Prop where
  deliver : ∀ old new i, K old i.views → K new (deliver P old new i).views
  writer : ∀ w, P.comp.writer = some w → ∀ vars i, K vars i.views →
    K vars (viewSet P vars i w.rest w.k w.u).views
  set : ∀ r k u, .vset r k u ∈ ops → ∀ vars i, K vars i.views → K vars (viewSet P vars i r k u).views
  del : ∀ r k, .vdel r k ∈ ops → ∀ vars i, K vars i.views → K vars (viewDelete P vars i r k).views

variable {K : (Nat → Val) → (Bool → VSt) → Prop}

theorem runWriter_kept {ops : List Op} (hK : Kept P ops K) {vars : Nat → Val} {i : Inst}
    (h : K vars i.views) : K vars (runWriter P vars i).views := by
  simp only [runWriter]
  split
  · exact h
  · split
    · exact h
    · rename_i w hw _; exact hK.writer w hw vars i h

/-- `K` holds for the child instance, if there is one. -/
def Holds (K : (Nat → Val) → (Bool → VSt) → Prop) (st : St) : Prop :=
  ∀ i, st.inst = some i → K st.vars i.views

theorem setVar_kept {ops : List Op} (hK : Kept P ops K) {st : St} (h : Holds K st) (x : Nat) (v : Val) :
    Holds K (setVar P st x v) := by
  intro i' hi'
  simp only [setVar, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  exact hK.deliver _ _ _ (h i hi)

theorem assignProp_kept {ops : List Op} (hK : Kept P ops K) {st : St} (h : Holds K st) (x n : String)
    (v : Val) : Holds K (assignProp P st x n v) := by
  simp only [assignProp]
  split
  · exact setVar_kept hK h _ _
  · intro i' hi'
    simp only [Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact h i hi

theorem flush_kept {ops : List Op} (hK : Kept P ops K) {st : St} (h : Holds K st) : Holds K (flush P st) := by
  intro i' hi'
  rw [flush_inst, Option.map_eq_some_iff] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  rw [flush_vars, flushInst_views]
  exact runWriter_kept hK (h i hi)

theorem create_kept {ops : List Op} (hK : Kept P ops K) (hn : ∀ vars, K vars fun _ => freshView) (st : St) :
    Holds K (create P st) := by
  have : ∀ (l : List (String × Nat)) (g : String → Val) (st : St), Holds K st →
      Holds K (l.foldl (fun s e => setVar P s e.2 (g e.1)) st) := by
    intro l g
    induction l with
    | nil => intro st h; exact h
    | cons e l ih => intro st h; exact ih _ (setVar_kept hK h _ _)
  refine this _ _ _ fun i hi => ?_
  simp only [Option.some.injEq] at hi
  subst hi
  rw [(visits_core _ (readers P) (runWriter P _ _, [])).2.1]
  exact runWriter_kept hK (hn _)

/-- An operation keeps `K`; creating the child needs it for the views of a new instance. -/
theorem step_kept {ops : List Op} (hK : Kept P ops K) {op : Op} (ho : op ∈ ops)
    (hn : op = .toggle → ∀ vars, K vars fun _ => freshView) {st : St} (h : Holds K st) :
    Holds K (step P st op) := by
  cases op with
  | write x v => exact setVar_kept hK h x v
  | assign x v =>
    simp only [step]
    split
    · exact assignProp_kept hK h _ _ _
    · exact h
  | vset r k u =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact hK.set r k u ho _ _ (h i hi)
  | vdel r k =>
    intro i' hi'
    simp only [step, Option.map_eq_some_iff] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    exact hK.del r k ho _ _ (h i hi)
  | iget n => simp only [step]; split <;> exact h
  | ihas n => exact h
  | iset n v =>
    simp only [step]
    split
    · simp only [instSet]
      split
      · exact flush_kept hK (assignProp_kept hK h _ _ _)
      · exact h
    · exact h
  | dom => simp only [step]; split <;> exact h
  | toggle =>
    simp only [step]
    refine flush_kept hK ?_
    split
    · intro i hi; rw [destroy_inst] at hi; cases hi
    · exact create_kept hK (hn rfl) st
  | flush => exact flush_kept hK h

theorem steps_kept {ops : List Op} (hK : Kept P ops K) (hn : .toggle ∈ ops → ∀ vars, K vars fun _ => freshView)
    {st : St} (h : Holds K st) : Holds K (steps P st ops) := by
  have : ∀ (l : List Op), (∀ o ∈ l, o ∈ ops) → ∀ st, Holds K st → Holds K (steps P st l) := by
    intro l
    induction l with
    | nil => intro _ st h; exact h
    | cons o l ih =>
      intro hl st h
      have ho := hl o List.mem_cons_self
      exact ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) _
        (step_kept hK ho (fun he => hn (he ▸ ho)) h)
  exact this ops (fun _ h => h) st h

theorem exec_kept {ops : List Op} (hK : Kept P ops K) (hn : ∀ vars, K vars fun _ => freshView) :
    Holds K (exec P ops) :=
  steps_kept hK (fun _ => hn) (flush_kept hK (create_kept hK hn _))

/-- An operation other than the destruction of the child leaves the child in place. -/
theorem step_alive {st : St} {op : Op} (ho : op ≠ .toggle) (h : st.inst.isSome) : (step P st op).inst.isSome := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  have ha : ∀ x n v, (assignProp P st x n v).inst.isSome := fun x n v => by
    simp only [assignProp]; split <;> simp [setVar, hi]
  have hf : ∀ st' : St, st'.inst.isSome → (flush P st').inst.isSome := fun st' h => by
    rw [flush_inst]; simpa using h
  cases op with
  | write x v => simp [step, setVar, hi]
  | assign x v => simp only [step]; split; exact ha _ _ _; exact h
  | vset r k u => simp [step, hi]
  | vdel r k => simp [step, hi]
  | iget n => simp only [step, hi]; simp [out, hi]
  | ihas n => exact h
  | iset n v =>
    simp only [step, h, ↓reduceIte, instSet]
    split
    · exact hf _ (ha _ _ _)
    · exact h
  | dom => simp only [step, hi]; simp [out, hi]
  | toggle => exact absurd rfl ho
  | flush => exact hf _ h

/-! ## The content of the views -/

theorem deliver_deleted (old new : Nat → Val) (i : Inst) (r : Bool) :
    ((deliver P old new i).views r).st.deleted = (i.views r).st.deleted := (deliver_view old new i r).1

theorem viewSet_deleted (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (u : Upd) (r' : Bool) :
    ((viewSet P vars i r k u).views r').st.deleted = (i.views r').st.deleted := by
  rw [viewSet_views]
  split
  · rename_i h; subst h; rfl
  · rfl

theorem viewSet_lookup (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (u : Upd) (r' : Bool) (j : String)
    (h : ¬(r' = r ∧ j = k)) :
    ((viewSet P vars i r k u).views r').st.overrides.lookup j = (i.views r').st.overrides.lookup j := by
  rw [viewSet_views]
  split
  · rename_i hr
    subst hr
    have hj : j ≠ k := fun he => h ⟨rfl, he⟩
    have : (j == k) = false := by simp [hj]
    simp [viewStep, List.lookup, this, lookup_filter, hj]
  · rfl

theorem viewDelete_views (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (r' : Bool) :
    ((viewDelete P vars i r k).views r').st.overrides = (i.views r').st.overrides ∧
      (∀ j, j ∈ ((viewDelete P vars i r k).views r').st.deleted →
        j ∈ (i.views r').st.deleted ∨ (r' = r ∧ j = k)) ∧
      ∀ j ∈ (i.views r').st.deleted, j ∈ ((viewDelete P vars i r k).views r').st.deleted := by
  simp only [viewDelete]
  split
  · exact ⟨rfl, fun j h => .inl h, fun j h => h⟩
  · by_cases hr : r' = r
    · subst hr
      refine ⟨by simp [setView, viewStep], fun j h => ?_, fun j h => by simp [setView, viewStep, h]⟩
      simp only [setView, ↓reduceIte, viewStep, List.mem_cons] at h
      rcases h with h | h
      · exact .inr ⟨rfl, h⟩
      · exact .inl h
    · exact ⟨by simp [setView, hr], fun j h => .inl (by simpa [setView, hr] using h),
        fun j h => by simpa [setView, hr] using h⟩

/-- No operation of the list, and not the writing statement of the component, assigns or deletes the
    property `k` of the view `r`. -/
def Untouched (P : Prog) (r : Bool) (k : String) (ops : List Op) : Prop :=
  (∀ w, P.comp.writer = some w → ¬(r = w.rest ∧ k = w.k)) ∧
    ∀ op ∈ ops, (∀ u, op ≠ .vset r k u) ∧ op ≠ .vdel r k

theorem untouched_kept {r : Bool} {k : String} {ops : List Op} (h : Untouched P r k ops) :
    Kept P ops fun _ vs => P.excluded r k = false → k ∉ (vs r).st.deleted ∧ (vs r).st.overrides.lookup k = none where
  deliver old new i hk he := by
    have hd := deliver_view (P := P) old new i r
    obtain ⟨h1, h2⟩ := hk he
    refine ⟨by rw [hd.1]; exact h1, ?_⟩
    rw [hd.2.1 k he h1, h2]; simp
  writer w hw vars i hk he := by
    obtain ⟨h1, h2⟩ := hk he
    exact ⟨by rw [viewSet_deleted]; exact h1, by rw [viewSet_lookup _ _ _ _ _ _ _ (h.1 w hw)]; exact h2⟩
  set r' k' u ho vars i hk he := by
    obtain ⟨h1, h2⟩ := hk he
    refine ⟨by rw [viewSet_deleted]; exact h1, ?_⟩
    rw [viewSet_lookup _ _ _ _ _ _ _ fun hc => ?_]
    · exact h2
    · obtain ⟨rfl, rfl⟩ := hc; exact (h.2 _ ho).1 u rfl
  del r' k' ho vars i hk he := by
    obtain ⟨h1, h2⟩ := hk he
    have hd := viewDelete_views (P := P) vars i r' k' r
    refine ⟨fun hc => ?_, by rw [hd.1]; exact h2⟩
    rcases hd.2.1 k hc with hc | ⟨rfl, rfl⟩
    · exact h1 hc
    · exact (h.2 _ ho).2 rfl

/-- **The content of a view** (legacy.props.dollar-props, legacy.props.rest-props). In every state that a
    program reaches, for a key `k` that the component neither assigned nor deleted in the view `r`: `k` is an
    own key of the view exactly if it is an own key of the props object that the view does not leave out, and
    reading it gives the value that the parent passes now (undefined for a key that is left out). -/
theorem view_content {r : Bool} {k : String} {ops : List Op} (h : Untouched P r k ops) {i : Inst}
    (hi : (exec P ops).inst = some i) :
    (k ∈ vkeys P (exec P ops).vars i r ↔ k ∈ P.propKeys (exec P ops).vars ∧ P.excluded r k = false) ∧
      vget P (exec P ops).vars i r k =
        if P.excluded r k then .undef else P.passed (exec P ops).vars k := by
  have hk := exec_kept (untouched_kept h) (fun _ _ => ⟨by simp [freshView], by simp [freshView]⟩) i hi
  cases he : P.excluded r k with
  | true => exact ⟨by simp [mem_vkeys, he], by simp [vget, he]⟩
  | false =>
    obtain ⟨h1, h2⟩ := hk he
    exact ⟨by simp [mem_vkeys, he, h1], by rw [vget_eq _ _ _ _ he h1, h2]; simp⟩

theorem excluded_props (k : String) : P.excluded false k = true ↔ k ∈ reserved := by
  simp [Prog.excluded]

theorem excluded_rest (k : String) : P.excluded true k = true ↔
    k ∈ reserved ∨ (∃ d ∈ P.props, d.prop = k) ∨ ∃ e ∈ P.exports, e.2 = k := by
  simp [Prog.excluded]

/-- **`$$props`** (legacy.props.dollar-props). In every state reached, `$$props` has the key `k` (which the
    component did not assign or delete in it) exactly if the parent passes a prop `k` by an attribute, a
    `bind:` directive or a spread attribute, declared or not, and then with the current value; it never has
    one of the keys that represent slot content, the `children` content, event listeners and bindings. -/
theorem dollar_props {k : String} {ops : List Op} (h : Untouched P false k ops) {i : Inst}
    (hi : (exec P ops).inst = some i) :
    (k ∈ reserved → k ∉ vkeys P (exec P ops).vars i false ∧ vget P (exec P ops).vars i false k = .undef) ∧
    (k ∉ reserved →
      (k ∈ vkeys P (exec P ops).vars i false ↔
        (∃ src, Attr.attr k src ∈ P.attrs) ∨ (∃ x, Attr.bind k x ∈ P.attrs) ∨
          ∃ src, Attr.spread src ∈ P.attrs ∧ k ∈ (src.val (exec P ops).vars).entries.map (·.1)) ∧
      vget P (exec P ops).vars i false k = P.passed (exec P ops).vars k) := by
  obtain ⟨h1, h2⟩ := view_content h hi
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have he := (excluded_props (P := P) k).mpr hr
    exact ⟨fun hc => by rw [h1, he] at hc; exact absurd hc.2 (by simp), by rw [h2, he]; rfl⟩
  · have he : P.excluded false k = false := by
      cases h : P.excluded false k with
      | false => rfl
      | true => exact absurd ((excluded_props k).mp h) hr
    rw [h1, h2, he, mem_propKeys _ hr]
    simp

/-- The reserved keys are never in a view, whatever the component does with it. -/
theorem reserved_absent (vars : Nat → Val) (i : Inst) (r : Bool) {k : String} (h : k ∈ reserved) :
    k ∉ vkeys P vars i r ∧ vget P vars i r k = .undef := by
  have he : P.excluded r k = true := by simp [Prog.excluded, h]
  exact ⟨fun hc => by rw [mem_vkeys, he] at hc; exact absurd hc.2.1 (by simp), vget_absent _ _ _ _ (.inl he)⟩

theorem undeleted_kept {r : Bool} {ops : List Op} (h : ∀ k, .vdel r k ∉ ops) :
    Kept P ops fun _ vs => (vs r).st.deleted = [] where
  deliver old new i hk := by rw [deliver_deleted]; exact hk
  writer w _ vars i hk := by rw [viewSet_deleted]; exact hk
  set r' k' u _ vars i hk := by rw [viewSet_deleted]; exact hk
  del r' k' ho vars i hk := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
    rcases (viewDelete_views (P := P) vars i r' k' r).2.1 j hj with hj | ⟨rfl, rfl⟩
    · rw [hk] at hj; cases hj
    · exact h _ ho

/-- **The order of the keys** (legacy.props.rest-props, second sentence; also for `$$props`): in every state
    reached without a deletion, the own keys of a view are the own keys of the props object, in its order,
    without the keys that the view leaves out. With deletions they are a sublist, so the order is the same
    (`viewKeys_sublist`). -/
theorem view_order {r : Bool} {ops : List Op} (h : ∀ k, .vdel r k ∉ ops) {i : Inst}
    (hi : (exec P ops).inst = some i) :
    vkeys P (exec P ops).vars i r = (P.propKeys (exec P ops).vars).filter fun k => !P.excluded r k := by
  have := exec_kept (undeleted_kept h) (fun _ => rfl) i hi
  simp only at this
  simp [vkeys, viewKeys, this]

/-- **`$$restProps`** (legacy.props.rest-props). In every state reached, `$$restProps` has the key `k` (which
    the component did not assign or delete in it) exactly if `$$props` has it as passed by the parent and it
    is neither the prop name of a declared prop nor an exported name; and then it has the value that the parent
    passes now. The keys are in the order of the keys of the props object. -/
theorem rest_props {k : String} {ops : List Op} (h : Untouched P true k ops) {i : Inst}
    (hi : (exec P ops).inst = some i) :
    (k ∈ vkeys P (exec P ops).vars i true ↔ (k ∈ P.propKeys (exec P ops).vars ∧ k ∉ reserved) ∧
      (∀ d ∈ P.props, d.prop ≠ k) ∧ ∀ e ∈ P.exports, e.2 ≠ k) ∧
    (k ∈ vkeys P (exec P ops).vars i true →
      vget P (exec P ops).vars i true k = P.passed (exec P ops).vars k) ∧
    (vkeys P (exec P ops).vars i true).Sublist (P.propKeys (exec P ops).vars) := by
  obtain ⟨h1, h2⟩ := view_content h hi
  have he : P.excluded true k = false ↔ k ∉ reserved ∧ (∀ d ∈ P.props, d.prop ≠ k) ∧ ∀ e ∈ P.exports, e.2 ≠ k := by
    rw [← Bool.not_eq_true, excluded_rest]
    simp only [not_or, not_exists, not_and, ne_eq]
  refine ⟨by rw [h1, he, and_assoc], fun hk => ?_, (viewKeys_sublist _ _ _).1⟩
  rw [h2, (h1.mp hk).2]
  rfl

/-- **Readers show the current values** (legacy.props.dollar-props "with its current value",
    legacy.props.rest-props "MUST reflect the current values"): after any operations and a flush, every
    template expression and reactive statement of the child shows what its expressions are worth: for a view,
    its content as stated by `dollar_props`, `rest_props` and `view_write`. -/
theorem readers_current (ops : List Op) {i : Inst} (hi : (exec P (ops ++ [.flush])).inst = some i) :
    ∀ e ∈ readers P, Shows P (exec P (ops ++ [.flush])) i e := by
  rw [exec, steps_append] at hi ⊢
  exact flush_shows (exec_inv ops) hi

/-! ## Assignments to a property of a view -/

/-- An operation that invalidates the view `r` makes every reader of `r` run in the next flush, once, with
    the current values. -/
theorem flush_runs {st st' : St} {i i' : Inst} (hs : StInv P st) (hi : st.inst = some i)
    (hi' : st'.inst = some i') (hl : i'.last = i.last) {r : Bool} (hv : (i.views r).ver < (i'.views r).ver)
    {e : Reader} {n : Nat} (he : (e, n) ∈ readers P) {rd : Read} (hr : rd ∈ e.reads) (hside : rd.side = some r) :
    ∃ j new, (flush P st').inst = some j ∧ (flush P st').log = st'.log ++ new ∧
      Ev.run n (e.reads.map (readVal P (flush P st').vars j)) ∈ new := by
  obtain ⟨m, hm, _⟩ := flush_log (P := P) hi'
  refine ⟨(flushInst P st'.vars i').1, (flushInst P st'.vars i').2 ++ m, by rw [flush_inst, hi']; rfl,
    by rw [hm, List.append_assoc], List.mem_append_left _ ?_⟩
  rw [flush_vars, mem_flushInst]
  refine ⟨e, he, ?_, List.map_congr_left fun rd _ => flushInst_readVal _ _ rd⟩
  refine stale_of_lt (hs i hi) ((runWriter_last _ _).trans hl) ?_ hr hside
  rcases runWriter_adv (P := P) st'.vars i' r with h | h
  · omega
  · omega

/-- **Assignments to a view** (legacy.props.dollar-props-write). In every state reached, let the component
    assign the property `k` of the view `r` (`=`, a compound assignment or an update expression, `u`), where
    `k` is a key that the view does not leave out and that has not been deleted. Then:

    * reading `k` through the view gives the assigned value, computed from the value before;
    * the other properties of the view, its keys, the bindings of the parent, the bindings of the component
      and the other view, with everything read from it, do not change;
    * every reader of the view, whichever property it reads, runs in the next flush, with the current values;
      a reader that does not read the view runs only if it had to run before. -/
theorem view_write (ops : List Op) {i : Inst} (hi : (exec P ops).inst = some i) (r : Bool) (k : String)
    (u : Upd) (h1 : P.excluded r k = false) (h2 : k ∉ (i.views r).st.deleted) :
    ∃ i', (step P (exec P ops) (.vset r k u)).inst = some i' ∧
      (step P (exec P ops) (.vset r k u)).vars = (exec P ops).vars ∧
      vget P (exec P ops).vars i' r k = u.eval (vget P (exec P ops).vars i r k) ∧
      (∀ j, j ≠ k → vget P (exec P ops).vars i' r j = vget P (exec P ops).vars i r j) ∧
      vkeys P (exec P ops).vars i' r = vkeys P (exec P ops).vars i r ∧
      (∀ rd : Read, rd.side ≠ some r → readVal P (exec P ops).vars i' rd = readVal P (exec P ops).vars i rd) ∧
      (∀ e n rd, (e, n) ∈ readers P → rd ∈ e.reads → rd.side = some r →
        ∃ j new, (exec P (ops ++ [.vset r k u, .flush])).inst = some j ∧
          (exec P (ops ++ [.vset r k u, .flush])).log = (exec P ops).log ++ new ∧
          Ev.run n (e.reads.map (readVal P (exec P (ops ++ [.vset r k u, .flush])).vars j)) ∈ new) ∧
      ∀ n e, (∀ rd ∈ e.reads, rd.side ≠ some r) →
        stale P (exec P ops).vars i' n e = stale P (exec P ops).vars i n e := by
  have hst : (step P (exec P ops) (.vset r k u)).inst = some (viewSet P (exec P ops).vars i r k u) := by
    simp only [step, hi, Option.map_some]
  have hvr : (viewSet P (exec P ops).vars i r k u).views r =
      ⟨(viewStep (P.passed (exec P ops).vars, (i.views r).st)
        (.write k (u.eval (vget P (exec P ops).vars i r k)))).2, (i.views r).ver + 1⟩ := by
    rw [viewSet_views, ite_eq_left rfl]
  have hother : ∀ r', r' ≠ r → (viewSet P (exec P ops).vars i r k u).views r' = i.views r' := fun r' h => by
    rw [viewSet_views, ite_eq_right h]
  have hread : ∀ rd : Read, rd.side ≠ some r →
      readVal P (exec P ops).vars (viewSet P (exec P ops).vars i r k u) rd = readVal P (exec P ops).vars i rd := by
    intro rd hs
    cases rd with
    | name x => rfl
    | view r' _ | keys r' | has r' _ =>
      have hr : r' ≠ r := fun h => hs (by simp [Read.side, h])
      simp only [readVal, vget, vkeys, hother r' hr]
  refine ⟨_, hst, rfl, ?_, fun j hj => ?_, ?_, hread, fun e n rd he hr hs => ?_, fun n e he => ?_⟩
  · have hd : k ∉ ((viewSet P (exec P ops).vars i r k u).views r).st.deleted := by
      rw [viewSet_deleted]; exact h2
    rw [vget_eq _ _ _ _ h1 hd, hvr]
    simp [viewStep]
  · simp only [vget]
    split
    · rfl
    · simp only [viewGet, viewSet_deleted, viewSet_lookup _ _ _ _ _ _ _ (fun hc : r = r ∧ j = k => hj hc.2)]
  · simp only [vkeys, viewKeys, viewSet_deleted]
  · have hrun := flush_runs (exec_inv ops) hi hst rfl (r := r) (by rw [hvr]; exact Nat.lt_succ_self _) he hr hs
    have hx : exec P (ops ++ [.vset r k u, .flush]) = flush P (step P (exec P ops) (.vset r k u)) := by
      rw [exec, steps_append]; rfl
    rw [hx]
    exact hrun
  · simp only [stale]
    have hl : (viewSet P (exec P ops).vars i r k u).last = i.last := rfl
    rw [hl]
    cases i.last n with
    | none => rfl
    | some f =>
      simp only
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      have hdep : ∀ rd ∈ e.reads, readDep P (exec P ops).vars (viewSet P (exec P ops).vars i r k u) rd =
          readDep P (exec P ops).vars i rd := by
        intro rd hr
        rw [readDep_side, readDep_side, hread rd (he rd hr)]
        cases hs : rd.side with
        | none => rfl
        | some r' =>
          have hne : r' ≠ r := fun h => he rd hr (by rw [hs, h])
          simp only [hother r' hne]
      exact ⟨fun ⟨rd, hr, h⟩ => ⟨rd, hr, by rw [hdep rd hr] at h; exact h⟩,
        fun ⟨rd, hr, h⟩ => ⟨rd, hr, by rw [hdep rd hr]; exact h⟩⟩

/-- The parent passes the same thing (a value, or nothing) for the key `k` in every state through which the
    operations go. -/
def PassesSame (P : Prog) (k : String) : St → List Op → Prop
  | _, [] => True
  | st, op :: ops => (P.propsObject (step P st op).vars).lookup k = (P.propsObject st.vars).lookup k ∧
      PassesSame P k (step P st op) ops

/-- The view `r` has the override `v` for `k`. -/
def Over (r : Bool) (k : String) (v : Val) (i : Inst) : Prop :=
  k ∉ (i.views r).st.deleted ∧ (i.views r).st.overrides.lookup k = some v

theorem deliver_Over {r : Bool} {k : String} {v : Val} (he : P.excluded r k = false) {old new : Nat → Val}
    (hp : (P.propsObject new).lookup k = (P.propsObject old).lookup k) {i : Inst} (h : Over r k v i) :
    Over r k v (deliver P old new i) :=
  ⟨by rw [deliver_deleted]; exact h.1, by rw [(deliver_view old new i r).2.1 k he h.1, hp]; simpa using h.2⟩

theorem viewSet_Over {r : Bool} {k : String} {v : Val} {vars : Nat → Val} {i : Inst} (h : Over r k v i)
    {r' : Bool} {k' : String} (u : Upd) (hn : ¬(r = r' ∧ k = k')) : Over r k v (viewSet P vars i r' k' u) :=
  ⟨by rw [viewSet_deleted]; exact h.1, by rw [viewSet_lookup _ _ _ _ _ _ _ hn]; exact h.2⟩

theorem flushInst_Over {r : Bool} {k : String} {v : Val} {vars : Nat → Val} {i : Inst} (h : Over r k v i)
    (hn : ∀ w, P.comp.writer = some w → ¬(r = w.rest ∧ k = w.k)) : Over r k v (flushInst P vars i).1 := by
  simp only [Over, flushInst_views]
  simp only [runWriter]
  split
  · exact h
  · split
    · exact h
    · rename_i w hw _; exact viewSet_Over h _ (hn w hw)

theorem flush_Over {r : Bool} {k : String} {v : Val} {st : St} {i : Inst} (hi : st.inst = some i)
    (h : Over r k v i) (hn : ∀ w, P.comp.writer = some w → ¬(r = w.rest ∧ k = w.k)) :
    ∃ i', (flush P st).inst = some i' ∧ Over r k v i' :=
  ⟨_, by rw [flush_inst, hi]; rfl, flushInst_Over h hn⟩

theorem assignProp_Over {r : Bool} {k : String} {v : Val} (he : P.excluded r k = false) {st : St} {i : Inst}
    (hi : st.inst = some i) (h : Over r k v i) (x n : String) (w : Val)
    (hp : (P.propsObject (assignProp P st x n w).vars).lookup k = (P.propsObject st.vars).lookup k) :
    ∃ i', (assignProp P st x n w).inst = some i' ∧ Over r k v i' := by
  cases hs : P.setterOf n with
  | none =>
    simp only [assignProp, hs, hi, Option.map_some]
    exact ⟨_, rfl, h⟩
  | some y =>
    simp only [assignProp, hs] at hp
    simp only [assignProp, hs, setVar, hi, Option.map_some]
    exact ⟨_, rfl, deliver_Over he hp h⟩

/-- One operation keeps an override that it does not touch, if the parent still passes the same thing. -/
theorem step_Over {r : Bool} {k : String} {v : Val} (he : P.excluded r k = false) {st : St} {i : Inst}
    (hi : st.inst = some i) (h : Over r k v i) {op : Op} (hu : Untouched P r k [op]) (ht : op ≠ .toggle)
    (hp : (P.propsObject (step P st op).vars).lookup k = (P.propsObject st.vars).lookup k) :
    ∃ i', (step P st op).inst = some i' ∧ Over r k v i' := by
  cases op with
  | write x w =>
    simp only [step, setVar, hi, Option.map_some]
    exact ⟨_, rfl, deliver_Over he hp h⟩
  | assign x w =>
    cases hx : P.propOf x with
    | none => exact ⟨i, by simp only [step, hi, hx], h⟩
    | some n =>
      simp only [step, hi, hx] at hp ⊢
      exact assignProp_Over he hi h x n w hp
  | vset r' k' u =>
    simp only [step, hi, Option.map_some]
    refine ⟨_, rfl, viewSet_Over h u fun hc => ?_⟩
    obtain ⟨rfl, rfl⟩ := hc
    exact (hu.2 _ List.mem_cons_self).1 u rfl
  | vdel r' k' =>
    simp only [step, hi, Option.map_some]
    refine ⟨_, rfl, fun hc => ?_, by rw [(viewDelete_views _ _ _ _ _).1]; exact h.2⟩
    rcases (viewDelete_views _ _ _ _ _).2.1 k hc with hc | ⟨rfl, rfl⟩
    · exact h.1 hc
    · exact (hu.2 _ List.mem_cons_self).2 rfl
  | iget n => exact ⟨i, by simp only [step, hi]; exact hi, h⟩
  | ihas n => exact ⟨i, hi, h⟩
  | iset n w =>
    cases hl : (exportsObject P).lookup n with
    | none => exact ⟨i, by simp only [step, hi, instSet, hl]; exact hi, h⟩
    | some f =>
      cases f with
      | exp x => exact ⟨i, by simp only [step, hi, instSet, hl]; exact hi, h⟩
      | acc x m =>
        simp only [step, hi, Option.isSome_some, ↓reduceIte, instSet, hl, flush_vars] at hp ⊢
        obtain ⟨j, hj, hjo⟩ := assignProp_Over he hi h x m w hp
        exact flush_Over hj hjo hu.1
  | dom => exact ⟨i, by simp only [step, hi]; exact hi, h⟩
  | toggle => exact absurd rfl ht
  | flush => exact flush_Over hi h hu.1

/-- **The override holds until the parent passes a new value** (legacy.props.dollar-props-write). A value `v`
    that the component assigned to the property `k` of the view `r` is read through any further operations
    (other assignments, flushes, changes of other props, ...) that do not assign or delete it again, as long
    as the parent passes the same value for `k` and the instance is not destroyed. -/
theorem override_lasts {r : Bool} {k : String} {v : Val} : ∀ (ops : List Op) {st : St} {i : Inst},
    st.inst = some i → P.excluded r k = false → k ∉ (i.views r).st.deleted →
    (i.views r).st.overrides.lookup k = some v → Untouched P r k ops → .toggle ∉ ops → PassesSame P k st ops →
    ∃ i', (steps P st ops).inst = some i' ∧ vget P (steps P st ops).vars i' r k = v
  | [], st, i, hi, h1, h2, h3, _, _, _ => ⟨i, hi, by
      show vget P st.vars i r k = v
      rw [vget_eq _ _ _ _ h1 h2, h3]; rfl⟩
  | op :: ops, st, i, hi, h1, h2, h3, hu, ht, hp => by
    obtain ⟨i', hi', h'⟩ := step_Over h1 hi ⟨h2, h3⟩
      (⟨hu.1, fun o ho => hu.2 o (by rw [List.mem_singleton] at ho; exact ho ▸ List.mem_cons_self)⟩ : Untouched P r k [op])
      (fun h => ht (h ▸ List.mem_cons_self)) hp.1
    exact override_lasts ops hi' h1 h'.1 h'.2 ⟨hu.1, fun o ho => hu.2 o (List.mem_cons_of_mem _ ho)⟩
      (fun h => ht (List.mem_cons_of_mem _ h)) hp.2

/-- After an assignment the view has the override with the assigned value, so `override_lasts` applies. -/
theorem viewSet_has (vars : Nat → Val) (i : Inst) (r : Bool) (k : String) (u : Upd)
    (h : k ∉ (i.views r).st.deleted) : Over r k (u.eval (vget P vars i r k)) (viewSet P vars i r k u) :=
  ⟨by rw [viewSet_deleted]; exact h, by rw [viewSet_views, ite_eq_left rfl]; simp [viewStep]⟩

/-- **A new value of the parent ends the override** (legacy.props.dollar-props-write). When an assignment of
    the parent changes what it passes for `k`, reading `k` through the view gives the value of the parent
    again, in every state (also right after an assignment to `k`), and every reader of the view runs in the
    next flush. If what the parent passes for `k` does not change, reading `k` gives what it gave before. -/
theorem parent_replaces (ops : List Op) {i : Inst} (hi : (exec P ops).inst = some i) (r : Bool) (k : String)
    (h1 : P.excluded r k = false) (h2 : k ∉ (i.views r).st.deleted) (x : Nat) (v : Val) :
    ∃ i', (step P (exec P ops) (.write x v)).inst = some i' ∧
      ((P.propsObject (upd (exec P ops).vars x v)).lookup k ≠ (P.propsObject (exec P ops).vars).lookup k →
        vget P (upd (exec P ops).vars x v) i' r k = P.passed (upd (exec P ops).vars x v) k ∧
        ∀ e n rd, (e, n) ∈ readers P → rd ∈ e.reads → rd.side = some r →
          ∃ j new, (exec P (ops ++ [.write x v, .flush])).inst = some j ∧
            (exec P (ops ++ [.write x v, .flush])).log = (exec P ops).log ++ new ∧
            Ev.run n (e.reads.map (readVal P (exec P (ops ++ [.write x v, .flush])).vars j)) ∈ new) ∧
      ((P.propsObject (upd (exec P ops).vars x v)).lookup k = (P.propsObject (exec P ops).vars).lookup k →
        vget P (upd (exec P ops).vars x v) i' r k = vget P (exec P ops).vars i r k) := by
  have hst : (step P (exec P ops) (.write x v)).inst =
      some (deliver P (exec P ops).vars (upd (exec P ops).vars x v) i) := by
    simp only [step, setVar, hi, Option.map_some]
  have hg := deliver_vget (P := P) (exec P ops).vars (upd (exec P ops).vars x v) i r k h1 h2
  refine ⟨_, hst, fun hc => ⟨by rw [hg, ite_eq_left (Ne.symm hc)], fun e n rd he hr hs => ?_⟩, fun hc => ?_⟩
  · have hv : (i.views r).ver < ((deliver P (exec P ops).vars (upd (exec P ops).vars x v) i).views r).ver := by
      rcases (deliver_view (P := P) (exec P ops).vars (upd (exec P ops).vars x v) i r).2.2 with h | ⟨_, _, h⟩
      · omega
      · exact absurd (h k h1 h2).symm hc
    have hx : exec P (ops ++ [.write x v, .flush]) = flush P (step P (exec P ops) (.write x v)) := by
      rw [exec, steps_append]; rfl
    rw [hx]
    exact flush_runs (exec_inv ops) hi hst rfl hv he hr hs
  · rw [hg, ite_eq_right (fun h => h hc.symm)]

/-- **Assignments by a reactive statement** (legacy.props.dollar-props-write, "also from a reactive
    statement"). When a flush reaches the statement `$: view.k = ...` and the view has been invalidated since
    the statement last ran (or it has not run), the statement assigns `k`: after the flush, reading `k` gives
    the value computed from the one before the flush, every reader of the child shows it, and the statement does
    not run again until the view is invalidated once more. -/
theorem statement_write {st : St} (hs : StInv P st) {i : Inst} (hi : st.inst = some i) {w : Writer}
    (hw : P.comp.writer = some w) (hv : i.wlast ≠ some (i.views w.rest).ver)
    (h1 : P.excluded w.rest w.k = false) (h2 : w.k ∉ (i.views w.rest).st.deleted) :
    ∃ i', (flush P st).inst = some i' ∧
      vget P (flush P st).vars i' w.rest w.k = w.u.eval (vget P st.vars i w.rest w.k) ∧
      (∀ e ∈ readers P, Shows P (flush P st) i' e) ∧ i'.wlast = some (i'.views w.rest).ver := by
  have hf : (flush P st).inst = some (flushInst P st.vars i).1 := by rw [flush_inst, hi]; rfl
  refine ⟨_, hf, ?_, flush_shows hs hf, ?_⟩
  · rw [flush_vars]
    have : vget P st.vars (flushInst P st.vars i).1 w.rest w.k =
        vget P st.vars (runWriter P st.vars i) w.rest w.k := flushInst_readVal st.vars i (.view w.rest w.k)
    rw [this]
    simp only [runWriter, hw, hv, ↓reduceIte]
    have ho := viewSet_has (P := P) st.vars i w.rest w.k w.u h2
    show vget P st.vars (viewSet P st.vars i w.rest w.k w.u) w.rest w.k = _
    rw [vget_eq _ _ _ _ h1 ho.1, ho.2]
    rfl
  · have hc := visits_core (P := P) st.vars (readers P) (runWriter P st.vars i, [])
    have h3 : (flushInst P st.vars i).1.wlast = (runWriter P st.vars i).wlast := hc.2.2
    rw [h3, flushInst_views]
    simp only [runWriter, hw, hv, ↓reduceIte]

/-- The assignment of a reactive statement runs every reader of the view, whichever property it reads
    (legacy.props.dollar-props-write, "MUST invalidate every reader of that view"), in the flush in which
    the statement runs, after it, with the current values. -/
theorem statement_write_runs {st : St} (hs : StInv P st) {i : Inst} (hi : st.inst = some i) {w : Writer}
    (hw : P.comp.writer = some w) (hv : i.wlast ≠ some (i.views w.rest).ver) {e : Reader} {n : Nat}
    (he : (e, n) ∈ readers P) {rd : Read} (hr : rd ∈ e.reads) (hside : rd.side = some w.rest) :
    ∃ j new, (flush P st).inst = some j ∧ (flush P st).log = st.log ++ new ∧
      Ev.run n (e.reads.map (readVal P (flush P st).vars j)) ∈ new := by
  obtain ⟨m, hm, _⟩ := flush_log (P := P) hi
  refine ⟨(flushInst P st.vars i).1, (flushInst P st.vars i).2 ++ m, by rw [flush_inst, hi]; rfl,
    by rw [hm, List.append_assoc], List.mem_append_left _ ?_⟩
  rw [flush_vars, mem_flushInst]
  refine ⟨e, he, ?_, List.map_congr_left fun rd _ => flushInst_readVal _ _ rd⟩
  refine stale_of_lt (hs i hi) (runWriter_last _ _) ?_ hr hside
  simp only [runWriter, hw, hv, ↓reduceIte, viewSet_views]
  omega

/-! ## Deletion -/

theorem deleted_kept (r : Bool) (k : String) (ops : List Op) :
    Kept P ops fun _ vs => k ∈ (vs r).st.deleted where
  deliver old new i hk := by rw [deliver_deleted]; exact hk
  writer w _ vars i hk := by rw [viewSet_deleted]; exact hk
  set r' k' u _ vars i hk := by rw [viewSet_deleted]; exact hk
  del r' k' _ vars i hk := (viewDelete_views vars i r' k' r).2.2 k hk

/-- **Deletion** (legacy.props.rest-props-delete). In every state reached, let the component delete the
    property `k` of the view `r`, a key that the view does not leave out and that it has not deleted. Then:

    * after any further operations that do not destroy the instance (new values of the parent, assignments
      to `k` itself, ...), `k` is no own key of the view and reading it gives undefined;
    * the other view, the other keys and the bindings of the component do not change;
    * every reader of the view runs in the next flush. -/
theorem view_delete (ops : List Op) {i : Inst} (hi : (exec P ops).inst = some i) (r : Bool) (k : String)
    (h1 : P.excluded r k = false) (h2 : k ∉ (i.views r).st.deleted) :
    (∀ ops', .toggle ∉ ops' → ∃ i', (exec P (ops ++ .vdel r k :: ops')).inst = some i' ∧
      k ∉ vkeys P (exec P (ops ++ .vdel r k :: ops')).vars i' r ∧
      vget P (exec P (ops ++ .vdel r k :: ops')).vars i' r k = .undef) ∧
    (∃ i', (step P (exec P ops) (.vdel r k)).inst = some i' ∧
      (step P (exec P ops) (.vdel r k)).vars = (exec P ops).vars ∧
      (∀ j, j ≠ k → vget P (exec P ops).vars i' r j = vget P (exec P ops).vars i r j) ∧
      vkeys P (exec P ops).vars i' r = (vkeys P (exec P ops).vars i r).filter (· ≠ k) ∧
      ∀ rd : Read, rd.side ≠ some r → readVal P (exec P ops).vars i' rd = readVal P (exec P ops).vars i rd) ∧
    ∀ e n rd, (e, n) ∈ readers P → rd ∈ e.reads → rd.side = some r →
      ∃ j new, (exec P (ops ++ [.vdel r k, .flush])).inst = some j ∧
        (exec P (ops ++ [.vdel r k, .flush])).log = (exec P ops).log ++ new ∧
        Ev.run n (e.reads.map (readVal P (exec P (ops ++ [.vdel r k, .flush])).vars j)) ∈ new := by
  have hst : (step P (exec P ops) (.vdel r k)).inst = some (viewDelete P (exec P ops).vars i r k) := by
    simp only [step, hi, Option.map_some]
  have hd : viewDelete P (exec P ops).vars i r k =
      setView i r ⟨(viewStep (P.passed (exec P ops).vars, (i.views r).st) (.delete k)).2, (i.views r).ver + 1⟩ := by
    simp [viewDelete, h1, h2]
  refine ⟨fun ops' ht => ?_, ⟨_, hst, rfl, fun j hj => ?_, ?_, fun rd hs => ?_⟩, fun e n rd he hr hs => ?_⟩
  · have hx : exec P (ops ++ .vdel r k :: ops') = steps P (step P (exec P ops) (.vdel r k)) ops' := by
      rw [exec, steps_append]; rfl
    rw [hx]
    have halive : ∀ (l : List Op) (st : St), .toggle ∉ l → st.inst.isSome → (steps P st l).inst.isSome := by
      intro l
      induction l with
      | nil => intro st _ h; exact h
      | cons o l ih =>
        intro st hl h
        exact ih _ (fun h => hl (List.mem_cons_of_mem _ h))
          (step_alive (fun h => hl (h ▸ List.mem_cons_self)) h)
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp (halive ops' _ ht (by rw [hst]; rfl))
    have hk : k ∈ (i'.views r).st.deleted := by
      refine steps_kept (K := fun _ vs => k ∈ (vs r).st.deleted) (deleted_kept r k ops')
        (fun h => absurd h ht) ?_ i' hi'
      intro j hj
      rw [hst] at hj
      cases hj
      rw [hd]
      simp [setView, viewStep]
    exact ⟨i', hi', fun hc => ((mem_vkeys _ _ _ _).mp hc).2.2 hk, vget_absent _ _ _ _ (.inr hk)⟩
  · rw [hd]
    simp only [vget, setView, ↓reduceIte, viewGet, viewStep, List.contains_cons]
    have : (j == k) = false := by simp [hj]
    simp [this]
  · rw [hd]
    simp only [vkeys, viewKeys, setView, ↓reduceIte, viewStep, List.filter_filter, List.contains_cons]
    refine List.filter_congr fun j _ => ?_
    by_cases hj : j = k
    · simp [hj]
    · have : (j == k) = false := by simp [hj]
      simp [hj, this]
  · rw [hd]
    cases rd with
    | name x => rfl
    | view r' _ | keys r' | has r' _ =>
      have hr : r' ≠ r := fun h => hs (by simp [Read.side, h])
      simp [readVal, vget, vkeys, setView, hr]
  · have hx : exec P (ops ++ [.vdel r k, .flush]) = flush P (step P (exec P ops) (.vdel r k)) := by
      rw [exec, steps_append]; rfl
    rw [hx]
    refine flush_runs (exec_inv ops) hi hst (viewDelete_last _ _ _ _) (r := r) ?_ he hr hs
    rw [hd]
    simp [setView]

/-- **Deleting an absent key** (legacy.props.rest-props-delete, "no further effect"): if the view leaves `k`
    out or has deleted it already, the deletion changes nothing at all. -/
theorem view_delete_absent (st : St) {i : Inst} (hi : st.inst = some i) (r : Bool) (k : String)
    (h : P.excluded r k = true ∨ k ∈ (i.views r).st.deleted) : step P st (.vdel r k) = st := by
  have : viewDelete P st.vars i r k = i := by
    rcases h with h | h <;> simp [viewDelete, h]
  cases st
  simp only at hi
  subst hi
  simp only [step, Option.map_some, this]

end SvelteLegacy.Pkg91AnnexBLegacy08
