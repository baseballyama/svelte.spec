/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): the executions of a program, and what holds in
  every state of them: what the callbacks recorded, which locations are private to an entry, and that the
  templates show the current values.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Facts

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet setAt)
open Pkg91AnnexBLegacy07 (Val O seq)

variable {p : Prog}

/-! ## Executions -/

/-- The writes of an event. -/
def IsEvent (p : Prog) (env : E) (ws : W) : Prop := ∃ ev, ws = evW p ev env

/-- The states of the executions of a program: after `mount`, after a batch, and after an event. -/
abbrev Prog.Reach (p : Prog) (st : St) : Prop := Pkg91AnnexBLegacy13.Reach (sysOf p) (IsEvent p) p.env0 st

theorem mounted_reach : p.Reach p.mounted := .init

theorem event_reach {st : St} (h : p.Reach st) (ev : Ev) : p.Reach (p.event ev st) := .ext _ ⟨ev, rfl⟩ h

theorem flush_reach {st : St} (h : p.Reach st) (f : Nat) : p.Reach (p.flush f st) := Reach.flush h f

/-- No effect is dirty: a flush has ended. -/
def Settled (p : Prog) (st : St) : Prop := pending (sysOf p) st = false

instance (st : St) : Decidable (Settled p st) := inferInstanceAs (Decidable (_ = _))

theorem Settled.clean {st : St} (h : Settled p st) {e : Nat} (he : e < (sysOf p).n)
    (ho : (sysOf p).once e = false) : st.stale e = false := by
  cases hs : st.stale e
  · rfl
  · have := (pending_iff (M := sysOf p) st).mpr ⟨e, he, ho, hs⟩
    rw [h] at this; cases this

/-! ## The two lists -/

/-- The callbacks of `beforeUpdate` or those of `afterUpdate`. -/
inductive Which where
  | before
  | after
deriving DecidableEq, Repr

def Which.role : Which → Role
  | .before => .before
  | .after => .after

def Which.kind : Which → Kind
  | .before => .before
  | .after => .after

/-- The callbacks of the list that instance `i` registered. -/
def Which.cbs (k : Which) (p : Prog) (i : Nat) : List CB :=
  match k with
  | .before => (regs .client (p.comp i)).before
  | .after => (regs .client (p.comp i)).after

/-- Entry `e` is the one of instance `i` with role `r`. -/
def At (p : Prog) (e i : Nat) (r : Role) : Prop := ∃ l, (p.entries .client)[e]? = some l ∧ l.i = i ∧ l.role = r

theorem at_which {i : Nat} (hi : i ∈ p.tree.ids) {k : Which} (hk : k.cbs p i ≠ []) : ∃ e, At p e i k.role := by
  obtain ⟨a, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) hi k.role
    (by cases k <;> first | exact Or.inl hk | exact Or.inr hk)
  obtain ⟨e, he, h⟩ := List.getElem_of_mem h1
  exact ⟨e, a, by rw [← h]; exact List.getElem?_eq_getElem he, h2, h3⟩

theorem at_script {i : Nat} (hi : i ∈ p.tree.ids) : ∃ e, At p e i .script := by
  obtain ⟨a, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) hi .script (Or.inl trivial)
  obtain ⟨e, he, h⟩ := List.getElem_of_mem h1
  exact ⟨e, a, by rw [← h]; exact List.getElem?_eq_getElem he, h2, h3⟩

theorem at_tmpl {i : Nat} (hi : i ∈ p.tree.ids) : ∃ e, At p e i .tmpl := by
  obtain ⟨a, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) hi .tmpl (Or.inr trivial)
  obtain ⟨e, he, h⟩ := List.getElem_of_mem h1
  exact ⟨e, a, by rw [← h]; exact List.getElem?_eq_getElem he, h2, h3⟩

theorem At.lt {e i : Nat} {r : Role} (h : At p e i r) : e < (sysOf p).n := by
  obtain ⟨l, h, _⟩ := h; exact sys_lt h

theorem At.once {e i : Nat} {r : Role} (h : At p e i r) (hr : r ≠ .script) : (sysOf p).once e = false := by
  obtain ⟨l, h, _, h2⟩ := h; rw [sys_once h, h2]; simpa using hr

theorem At.user {e i : Nat} {r : Role} (h : At p e i r) : (sysOf p).user e = r.isUser := by
  obtain ⟨l, h, _, h2⟩ := h; rw [sys_user h, h2]

theorem At.ids {e i : Nat} {r : Role} (h : At p e i r) : i ∈ p.tree.ids := by
  obtain ⟨l, h, rfl, _⟩ := h; exact (flat_mem (List.mem_of_getElem? h)).1

theorem At.unique {e e' i : Nat} {r : Role} (hd : p.Distinct) (h : At p e i r) (h' : At p e' i r) : e = e' := by
  obtain ⟨l, h, rfl, rfl⟩ := h
  obtain ⟨l', h', h1, h2⟩ := h'
  exact entries_unique hd h h' h1.symm h2.symm

/-- The script of an instance comes before its other entries that follow the script. -/
theorem At.after_script {e i : Nat} {r : Role} (h : At p e i r) (hr : 2 < r.rank) :
    ∃ j, j < e ∧ At p j i .script := by
  obtain ⟨l, h, rfl, rfl⟩ := h
  obtain ⟨j, hj, a, h1, h2, h3⟩ := (flat_order h).1 .script trivial hr
  exact ⟨j, hj, a, h1, h2, h3⟩

theorem Which.rank (k : Which) : 2 < k.role.rank := by cases k <;> decide

theorem Which.ne_script (k : Which) : k.role ≠ .script := by cases k <;> simp [Which.role]

/-! ## The calls of a flush -/

/-- The label of an entry. -/
def labTags (p : Prog) (e : Nat) : List (Nat × Kind × Nat) :=
  match (p.entries .client)[e]? with
  | some l => entryTags p .client l
  | none => []

theorem path_tags {st st' : St} {l} (h : Path (sysOf p) st l st') :
    tagsOf st'.env = tagsOf st.env ++ (l.map Prod.snd).flatMap (labTags p) := by
  refine Path.log (M := sysOf p) (L := tagsOf) (fun e he env => ?_) h
  obtain ⟨l, hl⟩ := sys_label he
  rw [sys_body hl, bodyT_tags]; simp [labTags, hl]

/-- **The callbacks run**: between the states, every callback of the list is called, in order, one after
    the other. -/
def Calls (p : Prog) (i : Nat) (k : Which) (st st' : St) : Prop :=
  ∃ A B, tagsOf st'.env = tagsOf st.env ++ A ++ cbTags i k.kind 0 (k.cbs p i).length ++ B

/-- **The callbacks do not run**: no callback of the list is called between the states. -/
def NoCalls (i : Nat) (k : Which) (st st' : St) : Prop :=
  ∃ T, tagsOf st'.env = tagsOf st.env ++ T ∧ ∀ t ∈ T, ¬ (t.1 = i ∧ t.2.1 = k.kind)

theorem At.tags {e i : Nat} {k : Which} (h : At p e i k.role) :
    labTags p e = cbTags i k.kind 0 (k.cbs p i).length := by
  obtain ⟨l, h, rfl, h2⟩ := h
  simp only [labTags, h, entryTags, h2]
  cases k <;> rfl

theorem mem_entryTags {sd : Side} {l : Lab} {t : Nat × Kind × Nat} (h : t ∈ entryTags p sd l) :
    t.1 = l.i ∧ (t.2.1 = .before → l.role = .before) ∧ (t.2.1 = .after → l.role = .after) := by
  unfold entryTags cbTags at h
  split at h <;> rename_i hr
  · simp only [List.mem_singleton] at h; subst h; simp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp [hr]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp [hr]
  · cases h

/-- Only the entry of the list calls its callbacks. -/
theorem mem_labTags {e i : Nat} {k : Which} {t : Nat × Kind × Nat} (h : t ∈ labTags p e) (h1 : t.1 = i)
    (h2 : t.2.1 = k.kind) : At p e i k.role := by
  unfold labTags at h
  split at h
  · rename_i l hl
    have := mem_entryTags h
    refine ⟨l, hl, this.1.symm.trans h1, ?_⟩
    cases k
    · exact this.2.1 h2
    · exact this.2.2 h2
  · cases h

theorem path_calls {st st' : St} {l} (h : Path (sysOf p) st l st') {e i : Nat} {k : Which} (ha : At p e i k.role)
    (he : e ∈ l.map Prod.snd) : Calls p i k st st' := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem he
  exact ⟨A.flatMap (labTags p), B.flatMap (labTags p), by rw [path_tags h, hAB]; simp [ha.tags]⟩

theorem path_noCalls {st st' : St} {l} (h : Path (sysOf p) st l st') {i : Nat} {k : Which}
    (he : ∀ e, At p e i k.role → e ∉ l.map Prod.snd) : NoCalls i k st st' := by
  refine ⟨_, path_tags h, fun t ht hc => ?_⟩
  obtain ⟨e, h1, h2⟩ := List.mem_flatMap.mp ht
  exact he e (mem_labTags h2 hc.1 hc.2) h1

/-! ## Events -/

theorem ev_target0 {ev : Ev} {env : E} {w : Src × Cell} (h : w ∈ evW0 p ev env) :
    ∃ i s, StmtTgt p i s w.1 ∧ (s ∈ (p.comp i).fnStmts ∨ i = p.insts.length) := by
  obtain ⟨f, hf, env', h⟩ := mem_seqW h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  refine ⟨_, s, stmtW_tgt h, ?_⟩
  cases ev with
  | call i n =>
    left
    simp only [evStmts] at hs ⊢
    cases hh : (p.comp i).handlers[n]? with
    | none => simp [hh] at hs
    | some ss =>
      simp only [hh, Option.getD_some] at hs
      exact List.mem_append_left _ (List.mem_flatten.mpr ⟨ss, List.mem_of_getElem? hh, hs⟩)
  | ext ss => exact Or.inr rfl

/-- What an event writes: the targets of its statements, and deriveds. -/
theorem ev_target {ev : Ev} {env : E} {w : Src × Cell} (h : w ∈ evW p ev env) :
    (∃ i s, StmtTgt p i s w.1 ∧ (s ∈ (p.comp i).fnStmts ∨ i = p.insts.length)) ∨
      ∃ l ∈ derLabs p, (∃ env', w ∈ bodyL p .client l env') ∧ DerTgt l w.1 :=
  (mem_total h).imp ev_target0 id

theorem event_tags (ev : Ev) (st : St) : tagsOf (p.event ev st).env = tagsOf st.env := by
  unfold Prog.event
  rw [external_eq]
  refine tags_keep fun w hw => ?_
  rcases ev_target hw with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
  · exact h.ne.2.2.2
  · exact h.ne.1

theorem Calls.of_event {st st' : St} {i : Nat} {k : Which} {ev : Ev} (h : Calls p i k (p.event ev st) st') :
    Calls p i k st st' := by unfold Calls at h ⊢; rwa [event_tags] at h

theorem NoCalls.of_event {st st' : St} {i : Nat} {k : Which} {ev : Ev} (h : NoCalls i k (p.event ev st) st') :
    NoCalls i k st st' := by unfold NoCalls at h ⊢; rwa [event_tags] at h

/-! ## What the callbacks recorded -/

theorem recorded_or_stale {st : St} (h : p.Reach st) {e i : Nat} {r : Role} (ha : At p e i r) (hr : r ≠ .script) :
    st.stale e = true ∨ ∃ env, st.last e = some env ∧ st.deps e = (sysOf p).reads e env := by
  rcases Reach.good (P := fun _ _ => False) ⟨fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩ h e ha.lt (ha.once hr)
    with h1 | ⟨env, h1, _⟩
  · exact Or.inl h1
  · rcases h.recorded e with ⟨h2, _⟩ | ⟨env', h2, h3⟩
    · rw [h2] at h1; cases h1
    · exact Or.inr ⟨env', h2, h3⟩

/-- **A change of what an effect reads makes it dirty**. -/
theorem change_dirties {st : St} (h : p.Reach st) {e i : Nat} {r : Role} (ha : At p e i r) (hr : r ≠ .script)
    {s : Src} (hs : ∀ env, st.last e = some env → s ∈ (sysOf p).reads e env) {ev : Ev}
    (hc : s ∈ changed st.env (evW p ev st.env)) : (p.event ev st).stale e = true := by
  refine (external_stale (sysOf p) _ st e ha.lt).mpr ?_
  rcases recorded_or_stale h ha hr with h1 | ⟨env, h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨s, hc, by rw [h2]; exact hs env h1⟩

/-- A dirty list of callbacks is called in the next flush. -/
theorem stale_calls {st : St} {e i : Nat} {k : Which} (ha : At p e i k.role) (hs : st.stale e = true) (f : Nat) :
    Calls p i k st (p.flush (f + 1) st) := by
  obtain ⟨l, h1, h2⟩ := flush_dirty (M := sysOf p) f st e ha.lt (ha.once k.ne_script) hs
  exact path_calls h1 ha h2

/-! ## What exists -/

/-- The variables of an instance that have a source of legacy state: those of IsLegacyState
    (sec-islegacystate) and those that a reactive statement declares implicitly. -/
def StateVar (p : Prog) (i : Nat) (x : String) : Prop :=
  (p.comp i).lets.contains x = true ∧ isLegacyState p i x = true ∨ (p.comp i).implicit x = true

theorem StateVar.src {i : Nat} {x : String} (h : StateVar p i x) :
    Pkg91AnnexBLegacy13.src p i x = .var i x ∧ (p.comp i).props.contains x = false := by
  have hp : (p.comp i).props.contains x = false := by
    rcases h with ⟨_, h⟩ | h
    · simp only [isLegacyState, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.2
    · simp only [Comp.implicit, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  refine ⟨?_, hp⟩
  have hr : reactive p i x = true := by
    simp only [reactive, Bool.or_eq_true]
    rcases h with ⟨_, h⟩ | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  simp only [Pkg91AnnexBLegacy13.src, hp, Bool.false_eq_true, ↓reduceIte, hr]

theorem script_creates {l : Lab} (hr : l.role = .script) {x : String} (hx : StateVar p l.i x) (env : E) :
    (applyW env (bodyL p .client l env) (.var l.i x)).isSome := by
  simp only [bodyL, hr]
  apply seqW_some
  rcases hx with hx | hx
  · obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hx.1)
    cases it with
    | letD y te =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨itemW p l.i (.letD y te), ?_, fun env => ?_⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr ⟨_, hit, rfl⟩)
      · refine seqW_some ⟨declW p l.i y te, by simp, fun env => ?_⟩
        simp only [declW, StateVar.src (Or.inl hx)]
        simp [applyW, upd]
    | _ => cases h
  · refine ⟨implicitW l.i x, ?_, fun env => by simp [implicitW, applyW, upd]⟩
    have : x ∈ (p.comp l.i).stmts.map Prod.fst := by
      simp only [Comp.implicit, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨a, ha, rfl⟩, _⟩, _⟩, _⟩ := hx
      exact List.mem_map_of_mem ha
    simp only [List.mem_cons, List.mem_append, List.mem_map (f := implicitW l.i), List.mem_filter]
    exact Or.inr (Or.inl ⟨x, ⟨this, hx⟩, rfl⟩)

/-- The sources of the legacy state exist whenever the callbacks run. -/
theorem state_exists {st : St} (h : p.Reach st) {e i : Nat} {r : Role} (ha : At p e i r) (hr : 2 < r.rank)
    {x : String} (hx : StateVar p i x) :
    (st.env (.var i x)).isSome ∧ ∀ env, st.last e = some env → (env (.var i x)).isSome := by
  obtain ⟨j, hj, hjs⟩ := ha.after_script hr
  have hu := hjs.user
  obtain ⟨l, h1, rfl, h2⟩ := hjs
  have := h.created (sys_lt h1) hu (s := .var l.i x) (fun env => by rw [sys_body h1]; exact bodyT_some (script_creates h2 hx env))
  exact ⟨this.1, fun env hl => this.2 e (Or.inl hj) env hl⟩

/-- The stores that the script and the reactive statements read. -/
def Comp.scriptSubs (c : Comp) : List String :=
  (c.script.flatMap fun | .letD _ te => te.subs | _ => []) ++ c.stmts.flatMap (·.2.subs)

theorem teSubW_creates {i : Nat} {te : TE} {t : String} (h : t ∈ te.subs) (env : E) :
    (applyW env (teSubW i te env) (.sub i t)).isSome := by
  cases te with
  | expr _ => cases h
  | sub s =>
    simp only [TE.subs, List.mem_singleton] at h; subst h
    simp only [teSubW, subW]
    split
    · assumption
    · simp [applyW, upd]

theorem sub_creator {i : Nat} (hi : i ∈ p.tree.ids) {t : String} (ht : t ∈ (p.comp i).subs) :
    ∃ j r, At p j i r ∧ r.isUser = false ∧ (t ∈ (p.comp i).scriptSubs → r.rank < 4) ∧
      ∀ env, (applyW env ((sysOf p).body j env) (.sub i t)).isSome := by
  have get : ∀ r, InPre p .client i r ∨ InPost p .client i r → ∃ j, At p j i r := by
    intro r hr
    obtain ⟨a, h1, h2, h3⟩ := flat_has (p := p) (sd := .client) (par := none) hi r hr
    obtain ⟨e, he, h⟩ := List.getElem_of_mem h1
    exact ⟨e, a, by rw [← h]; exact List.getElem?_eq_getElem he, h2, h3⟩
  by_cases hs : t ∈ (p.comp i).scriptSubs
  · rcases List.mem_append.mp hs with h | h <;> obtain ⟨x, h1, h2⟩ := List.mem_flatMap.mp h
    · obtain ⟨j, l, hl, rfl, hr⟩ := get .script (Or.inl trivial)
      refine ⟨j, .script, ⟨l, hl, rfl, hr⟩, rfl, fun _ => by decide, fun env => ?_⟩
      rw [sys_body hl]
      refine bodyT_some ?_
      simp only [bodyL, hr]
      cases x with
      | letD y te =>
        refine seqW_some ⟨itemW p l.i (.letD y te), ?_, fun env => ?_⟩
        · simp only [List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr ⟨_, h1, rfl⟩)
        · exact seqW_some ⟨teSubW l.i te, by simp, fun env => teSubW_creates h2 env⟩
      | _ => cases h2
    · obtain ⟨n, hn, hx⟩ := List.getElem_of_mem h1
      obtain ⟨j, l, hl, rfl, hr⟩ := get (.stmt n) (Or.inl hn)
      refine ⟨j, .stmt n, ⟨l, hl, rfl, hr⟩, rfl, fun _ => by simp [Role.rank], fun env => ?_⟩
      rw [sys_body hl]
      refine bodyT_some ?_
      have hx' : (p.comp l.i).stmts[n]? = some (x.1, x.2) := by rw [List.getElem?_eq_getElem hn, hx]
      simp only [bodyL, hr, hx']
      exact seqW_some ⟨teSubW l.i x.2, by simp, fun env => teSubW_creates h2 env⟩
  · have : t ∈ (p.comp i).texts.flatMap TE.subs := (List.mem_append.mp ht).resolve_left hs
    obtain ⟨te, h1, h2⟩ := List.mem_flatMap.mp this
    obtain ⟨j, l, hl, rfl, hr⟩ := get .tmpl (Or.inr trivial)
    refine ⟨j, .tmpl, ⟨l, hl, rfl, hr⟩, rfl, fun h => absurd h hs, fun env => ?_⟩
    rw [sys_body hl]
    refine bodyT_some ?_
    simp only [bodyL, hr]
    exact seqW_some ⟨teSubW l.i te, by simp only [List.mem_append, List.mem_map]; exact Or.inl ⟨te, h1, rfl⟩,
      fun env => teSubW_creates h2 env⟩

/-- **Every subscription of an instance exists after `mount`**, and it existed whenever the `afterUpdate`
    callbacks ran. -/
theorem sub_exists {st : St} (h : p.Reach st) {i : Nat} (hi : i ∈ p.tree.ids) {t : String}
    (ht : t ∈ (p.comp i).subs) : (st.env (.sub i t)).isSome ∧
      ∀ e, At p e i .after → ∀ env, st.last e = some env → (env (.sub i t)).isSome := by
  obtain ⟨j, r, hj, hu, _, hb⟩ := sub_creator hi ht
  have := h.created hj.lt (by rw [hj.user, hu]) (s := .sub i t) hb
  exact ⟨this.1, fun e he env hl => this.2 e (Or.inr he.user) env hl⟩

/-! ## Well-formed programs -/

/-- Whether the component assigns only variables that it declares: everything else is an error in
    JavaScript or an assignment to a global. -/
def Comp.inScope (c : Comp) : Bool :=
  c.fnStmts.all (fun | .set x _ => c.declares x | _ => true) && c.stmts.all fun r => c.declares r.1

/-- What the syntax of a program does not say: the instances are distinct and have components, assignments
    are to declared variables, no variable is declared twice, and no attribute is given twice. -/
structure Prog.Wf (p : Prog) : Prop where
  distinct : p.Distinct
  insts : ∀ i ∈ p.tree.ids, i < p.insts.length
  inScope : ∀ i ∈ p.tree.ids, (p.comp i).inScope = true
  once : ∀ i ∈ p.tree.ids, ∀ x ∈ (p.comp i).props, x ∉ (p.comp i).lets ∧ x ∉ (p.comp i).imports
  attrs : ∀ i ∈ p.tree.ids, ((p.args i).map Prod.fst).Nodup

theorem scoped_declares {c : Comp} (h : c.inScope = true) {x : String} (hx : c.assigned x = true) :
    c.declares x = true := by
  simp only [Comp.inScope, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨s, hs, hx⟩ | ⟨r, hr, rfl⟩
  · cases s with
    | set y e => simp only [Stmt.assigns, beq_iff_eq] at hx; subst hx; exact h.1 _ hs
    | _ => simp [Stmt.assigns] at hx
  · exact h.2 r hr

/-- **A variable that the template shows and that has no source is never assigned**
    (sec-islegacystate step 3). -/
theorem raw_unassigned (hw : p.Wf) {i : Nat} (hi : i ∈ p.tree.ids) {x : String} (ht : p.inTemplate i x = true)
    (hr : src p i x = .raw i x) : (p.comp i).assigned x = false := by
  cases h : (p.comp i).assigned x
  · rfl
  · exact absurd hr (reactive_of_updated (scoped_declares (hw.inScope i hi) h) (assigned_updated h) ht)

/-! ## Private locations -/

/-- The locations that only entry `e` changes after its run, or that nothing changes any more: variables
    that are never assigned, and what a template shows. -/
inductive Priv (p : Prog) (e : Nat) : Src → Prop where
  | raw (q : Nat) (x : String) (j : Nat) : (p.comp q).assigned x = false → q < p.insts.length → j < e →
      At p j q .script → Priv p e (.raw q x)
  | dom (i : Nat) : At p e i .tmpl → Priv p e (.dom i)

theorem src_eq_prop {i j : Nat} {x y : String} (h : src p i x = .prop j y) : i = j ∧ x = y := by
  rcases src_cases p i x with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem StmtTgt.updated {i : Nat} {s : Stmt} {t : Src} (h : StmtTgt p i s t) (hs : s ∈ (p.comp i).fnStmts)
    {j : Nat} {x : String} (ht : t = .prop j x) : i = j ∧ (p.comp i).updated x = true := by
  cases h with
  | set y hy =>
    obtain ⟨rfl, rfl⟩ := src_eq_prop ht
    refine ⟨rfl, ?_⟩
    simp only [Comp.updated, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨s, hs, by simp [hy]⟩
  | inval y hy _ =>
    obtain ⟨rfl, rfl⟩ := src_eq_prop ht
    refine ⟨rfl, ?_⟩
    simp only [Comp.updated, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨s, hs, by simp [hy]⟩
  | _ => cases ht

/-- What writes a prop: its derived, code that updates it, and a declaration of the same name. -/
theorem body_prop {sd : Side} {l : Lab} {env : E} {w : Src × Cell} (h : w ∈ bodyL p sd l env) {i : Nat} {x : String}
    (hx : w.1 = .prop i x) : l.i = i ∧ ((∃ k a, l.role = .prop k ∧ (p.args i)[k]? = some (x, a) ∧ l.par ≠ none) ∨
      l.role = .script ∨ (p.comp i).updated x = true) := by
  cases hr : l.role with
  | prop k =>
    simp only [bodyL, hr] at h
    split at h
    · rename_i y e' a h1 h2
      simp only [propW, List.mem_singleton] at h; subst h
      simp only [Src.prop.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨rfl, Or.inl ⟨k, e', rfl, h1, ?_⟩⟩
      intro hn; simp [argsAt, hn] at h2
    · cases h
  | _ =>
    have ht := body_target h
    generalize w.1 = s at ht hx
    cases ht with
    | log _ => cases hx
    | prop k y h => rw [hr] at h; cases h
    | ver _ => cases hx
    | prev _ => cases hx
    | decl y h => rw [hr] at h; cases h <;> exact ⟨(src_eq_prop hx).1, Or.inr (Or.inl rfl)⟩
    | impl y _ => cases hx
    | sub _ _ => cases hx
    | dom _ => cases hx
    | stmt k y _ hu =>
      obtain ⟨rfl, rfl⟩ := src_eq_prop hx
      exact ⟨rfl, Or.inr (Or.inr (assigned_updated hu))⟩
    | call cb s _ _ _ h3 h4 =>
      obtain ⟨rfl, h⟩ := h4.updated h3 hx
      exact ⟨rfl, Or.inr (Or.inr h)⟩

theorem script_not_prop (hw : p.Wf) {i : Nat} (hi : i ∈ p.tree.ids) {l : Lab} (hl : l.i = i) (hr : l.role = .script)
    {sd : Side} {env : E} {w : Src × Cell} (h : w ∈ bodyL p sd l env) {x : String}
    (hp : (p.comp i).props.contains x = true) : w.1 ≠ .prop i x := by
  subst hl
  have hd := hw.once _ hi x (List.contains_iff_mem.mp hp)
  simp only [bodyL, hr] at h
  obtain ⟨f, hf, env', h⟩ := mem_seqW h
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hf
  rcases hf with rfl | ⟨y, _, rfl⟩ | ⟨it, hit, rfl⟩
  · simp only [logW, List.mem_singleton] at h; subst h; simp
  · simp only [implicitW, List.mem_singleton] at h; subst h; simp
  · intro hc
    cases it with
    | letD y te =>
      obtain ⟨f, hf, env'', h⟩ := mem_seqW h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · obtain ⟨s, _, h⟩ := teSubW_fst h; rw [h] at hc; cases hc
      · simp only [declW, List.mem_singleton] at h; subst h
        obtain ⟨_, rfl⟩ := src_eq_prop hc
        exact hd.1 (List.mem_filterMap.mpr ⟨_, hit, rfl⟩)
    | imp y r =>
      simp only [itemW, List.mem_singleton] at h; subst h
      obtain ⟨_, rfl⟩ := src_eq_prop hc
      exact hd.2 (List.mem_filterMap.mpr ⟨_, hit, rfl⟩)
    | before _ => cases h
    | after _ => cases h
    | mount _ => cases h

/-- The private locations are private. -/
theorem priv_private (hw : p.Wf) : Private (sysOf p) (IsEvent p) (Priv p) := by
  have hder : ∀ {l : Lab} {e : Nat} {s : Src}, DerTgt l s → ¬ Priv p e s := by
    intro l e s hd hP
    cases hP with
    | raw q x _ _ _ _ _ => exact hd.ne.2.1 _ _ rfl
    | dom i _ => exact hd.ne.2.2.1 _ rfl
  constructor
  · intro e j hj ho env w hm hP
    by_cases hn : j < (sysOf p).n
    · obtain ⟨l, hl⟩ := sys_label hn
      rw [sys_body hl] at hm
      rcases mem_bodyT hm with hm | ⟨_, _, _, _, hm⟩
      · have ht := body_target hm
        generalize hs : w.1 = s at hP
        cases hP with
        | raw q x j' h1 h2 h3 h4 =>
          rw [hs] at ht
          obtain ⟨rfl, _, h | h⟩ := ht.raw
          · have hj2 : j = j' := At.unique hw.distinct ⟨l, hl, rfl, h⟩ h4
            rcases ho with ho | ho
            · omega
            · rw [sys_once hl, h] at ho; cases ho
          · rw [h1] at h; cases h
        | dom i h =>
          rw [hs] at ht
          exact hj (At.unique hw.distinct ⟨l, hl, ht.dom_role.1, ht.dom_role.2⟩ h)
      · exact hder hm hP
    · rw [sys_body_none hn] at hm; cases hm
  · rintro e env ws ⟨ev, rfl⟩ w hm hP
    rcases ev_target hm with ⟨i, s, ht, hs⟩ | ⟨_, _, _, hm⟩
    · generalize h : w.1 = t at hP
      rw [h] at ht
      cases hP with
      | dom j _ => exact ht.ne.1 j rfl
      | raw q x j h1 h2 h3 h4 =>
        generalize h : Src.raw q x = t at ht
        cases ht with
        | set y hy =>
          obtain ⟨rfl, rfl⟩ := src_eq_raw h.symm
          rcases hs with hs | hs
          · have : (p.comp i).assigned y = true := by
              simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨s, hs, hy⟩
            rw [h1] at this; cases this
          · omega
        | inval y _ hn => exact hn _ _ h.symm
        | _ => cases h
    · exact hder hm hP

/-- In a state in which no effect is dirty, every effect saw the current values. -/
theorem settled_agrees (hw : p.Wf) {st : St} (h : p.Reach st) (hs : Settled p st) {e i : Nat} {r : Role}
    (ha : At p e i r) (hr : r ≠ .script) : Agrees (sysOf p) (Priv p) st e := by
  rcases h.good (priv_private hw) e ha.lt (ha.once hr) with h1 | h1
  · rw [hs.clean ha.lt (ha.once hr)] at h1; cases h1
  · exact h1

/-! ## The templates show the current values -/

theorem Which.kind_cases (k : Which) : k.kind = .before ∨ k.kind = .after := by cases k <;> simp [Which.kind]

/-- Whether a text contains a member expression. -/
def TE.hasMem : TE → Bool
  | .expr e => e.hasMem
  | .sub _ => false

theorem evalT_congr {i : Nat} {env env' : E} {te : TE} (hm : te.hasMem = false)
    (hv : ∀ x ∈ te.refs, valOf env (src p i x) = valOf env' (src p i x))
    (hs : ∀ t ∈ te.subs, valOf env (.sub i t) = valOf env' (.sub i t)) : evalT p i env te = evalT p i env' te := by
  cases te with
  | expr e => exact evalE_congr hm hv
  | sub t => exact hs t (by simp [TE.subs])

/-- The value of a variable that an agreeing effect read is the one that it saw at the end of its run. -/
theorem agrees_var (hw : p.Wf) {st : St} (h : p.Reach st) {e : Nat}
    {env : E} (hag : st.last e = some env ∧ ∀ s, s ∈ st.deps e ∨ Priv p e s →
      st.env s = applyW env ((sysOf p).body e env) s) {q : Nat} {x : String} (hq : q ∈ p.tree.ids)
    (hj : ∃ j, j < e ∧ At p j q .script) (ht : p.inTemplate q x = true)
    (hs : ∀ s ∈ sig p q x, s ∈ (sysOf p).reads e env) :
    st.env (src p q x) = applyW env ((sysOf p).body e env) (src p q x) := by
  have hd : st.deps e = (sysOf p).reads e env := by
    rcases h.recorded e with ⟨h2, _⟩ | ⟨env', h2, h3⟩
    · rw [h2] at hag; cases hag.1
    · rw [h2] at hag; cases hag.1; exact h3
  rcases src_cases p q x with ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _⟩
  · exact hag.2 _ (Or.inl (by rw [hd, h1]; exact hs _ (by rw [h2]; simp)))
  · exact hag.2 _ (Or.inl (by rw [hd, h1]; exact hs _ (by rw [h2]; simp)))
  · obtain ⟨j, hj, hjs⟩ := hj
    refine hag.2 _ (Or.inr ?_)
    rw [h1]
    exact .raw q x j (raw_unassigned hw hq ht h1) (hw.insts q hq) hj hjs

/-- **The template is updated with the written values** (legacy.lifecycle.self-write): whenever a flush has
    ended, whoever made the writes, every text of the template of every instance that is not a member
    expression shows the current value of its expression. -/
theorem template_current (hw : p.Wf) {st : St} (h : p.Reach st) (hs : Settled p st) {i : Nat}
    (hi : i ∈ p.tree.ids) {n : Nat} {te : TE} (hn : (p.comp i).texts[n]? = some te) (hm : te.hasMem = false) :
    ∃ vs, domOf st.env i = some vs ∧ vs[n]? = some (evalT p i st.env te) := by
  obtain ⟨e, he⟩ := at_tmpl hi
  obtain ⟨env, hag⟩ := settled_agrees hw h hs he (by simp)
  have hte := List.mem_of_getElem? hn
  have hj := he.after_script (by decide)
  obtain ⟨l, hl, rfl, hr⟩ := id he
  have hb : (sysOf p).body e env = seqW ((p.comp l.i).texts.map (teSubW l.i) ++ [domW p l.i]) env := by
    have h0 : bodyL p .client l env = seqW ((p.comp l.i).texts.map (teSubW l.i) ++ [domW p l.i]) env := by
      simp only [bodyL, hr]
    rw [sys_body hl, ← h0]
    unfold bodyT
    simp only [hr, Role.isDer, Bool.false_eq_true, ↓reduceIte]
    refine total_eq fun w hw => ?_
    rw [h0] at hw
    obtain ⟨g, hg, env', hw⟩ := mem_seqW hw
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨te, _, rfl⟩ | rfl
    · obtain ⟨t, _, h⟩ := teSubW_fst hw; rw [h]; simp
    · simp only [domW, List.mem_singleton] at hw; subst hw; simp
  have hreads : ∀ te ∈ (p.comp l.i).texts, ∀ s, (s ∈ (match te with
      | .expr e => sigT p l.i env e
      | .sub s => [.sub l.i s]) → s ∈ (sysOf p).reads e env) := by
    intro te hte s hs
    rw [sys_reads hl]; simp only [readsL, hr]
    exact List.mem_flatMap.mpr ⟨te, hte, hs⟩
  have hfin : applyW env ((sysOf p).body e env) =
      applyW (applyW env (seqW ((p.comp l.i).texts.map (teSubW l.i)) env))
        (domW p l.i (applyW env (seqW ((p.comp l.i).texts.map (teSubW l.i)) env))) := by
    rw [hb, seqW_append]; simp [seqW]
  generalize applyW env (seqW ((p.comp l.i).texts.map (teSubW l.i)) env) = E1 at hfin
  have hsame : ∀ s, s ≠ .dom l.i → applyW env ((sysOf p).body e env) s = E1 s := by
    intro s hs; rw [hfin]; exact applyW_keep (by simp [domW]; exact fun h => hs h.symm)
  refine ⟨(p.comp l.i).texts.map (evalT p l.i E1), ?_, ?_⟩
  · unfold domOf
    rw [hag.2 (.dom l.i) (Or.inr (.dom l.i he)), hfin]
    simp [domW, applyW, upd]
  · rw [List.getElem?_map, hn]
    simp only [Option.map_some, Option.some.injEq]
    refine evalT_congr hm (fun x hx => valOf_congr ?_) (fun t ht => valOf_congr ?_)
    · rw [agrees_var hw h hag hi hj ?_ ?_, hsame _ (src_ne.1 _)]
      · simp only [Prog.inTemplate, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨te, hte, List.contains_iff_mem.mpr hx⟩
      · intro s hs
        cases te with
        | expr a => exact hreads _ hte s (sigT_mem hx hs)
        | sub _ => cases hx
    · have hd : st.deps e = (sysOf p).reads e env := by
        rcases h.recorded e with ⟨h2, _⟩ | ⟨env', h2, h3⟩
        · rw [h2] at hag; cases hag.1
        · rw [h2] at hag; cases hag.1; exact h3
      rw [hag.2 (.sub l.i t) (Or.inl ?_), hsame _ (by simp)]
      rw [hd]
      cases te with
      | expr _ => cases ht
      | sub t' =>
        simp only [TE.subs, List.mem_singleton] at ht; subst ht
        exact hreads _ hte _ (by simp)

end SvelteLegacy.Pkg91AnnexBLegacy13
