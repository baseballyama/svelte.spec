/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 (sec-annex-d-render-rows-1016): context reads in
  the branches that updates create, on the update machine.

  The instance scripts of the instances that a flush creates read their context with
  GetContextMap on the store of the machine, from the [[Context]] of the block effect that creates
  them. `machine_flush_reads` proves, for every reachable state, that every value that such a read
  gives (getContext, hasContext, getAllContexts) is the one that the statement gives at a mount of
  the template with the current values of the sources: the map of the root context with the
  setContext calls of the instance scripts of the ancestors of the instance, and those of its own
  script before the statement, applied (`mount_read`). So a branch created by an update sees the
  context of the component that contains the block, as set during its initialization
  (context.get, context.get.nearest, context.set.no-effect-on-ancestors).
-/
import SvelteRender.Rows1016Main

namespace SvelteRender.Upd

open SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K]

theorem tdL_no_read (es : List (Eff K V)) : ∀ e ∈ tdL es, e.isRead = false := by
  intro e he
  rw [tdL_users] at he
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp he
  simp only [tdEv] at hu
  split at hu <;> simp at hu
  subst hu; rfl

theorem destroyBranch_no_read (c : Path) (alts : List (Tmpl K V)) (key : Option Nat) (br : List (Eff K V)) :
    ∀ e ∈ destroyBranch c alts key br, e.isRead = false := by
  intro e he
  unfold destroyBranch at he
  split at he
  · split at he
    · rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact tdL_no_read br e he
    · exact tdL_no_read br e he
  · exact tdL_no_read br e he

mutual
/-- The context reads of an update do not depend on whether the user effects have run: they come
    from the instantiation of the new branches only (sec-updatebranchslot step 3). -/
theorem updE_reads_erase (σ' : Nat → Option Nat) : ∀ (e : Eff K V),
    (updE σ' e).1.filter Ev.isRead = (updE σ' (eraseE e)).1.filter Ev.isRead
  | .user .. => rfl
  | .slot s c ch alts key br => by
    simp only [updE, eraseE]
    split
    · exact updL_reads_erase σ' br
    · have d1 : (destroyBranch c alts key br).filter Ev.isRead = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [destroyBranch_no_read c alts key br x hx])
      have d2 : (destroyBranch c alts key (eraseL br)).filter Ev.isRead = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [destroyBranch_no_read c alts key (eraseL br) x hx])
      rw [List.filter_append, List.filter_append, d1, d2]

theorem updL_reads_erase (σ' : Nat → Option Nat) : ∀ (es : List (Eff K V)),
    (updL σ' es).1.filter Ev.isRead = (updL σ' (eraseL es)).1.filter Ev.isRead
  | [] => rfl
  | e :: es => by
    simp only [updL, eraseL, List.filter_append]
    rw [updE_reads_erase σ' e, updL_reads_erase σ' es]
end

theorem runScript_upd_ev (σ' : Nat → Option Nat) (c : Path) (inh : CMap K V) (S : List (Stmt K V)) :
    ∀ (r : Nat) (own : Option (CMap K V)), (updL σ' (runScript c inh r own S).2.2).1 = [] := by
  induction S with
  | nil => intro r own; rfl
  | cons s ss ih =>
    intro r own
    simp only [runScript]
    rw [updL_append]
    simp only [ih, List.append_nil]
    cases s <;> rfl

mutual
/-- **The context reads of an update are those of a mount with the new keys**
    (sec-updatebranchslot step 3, sec-instantiatecomponent, sec-getcontextmap): every context read
    that the update of the effects of an instantiation logs is one that the instantiation with the
    new keys logs. -/
theorem inst_upd_reads (σ σ' : Nat → Option Nat) : ∀ (t : Tmpl K V) (ch : List (Option (CMap K V))) (p : Path)
    (e : Ev K V), e ∈ (updL σ' (inst σ ch p t).2).1 → e.isRead = true → e ∈ (inst σ' ch p t).1
  | .comp S b, ch, p, e, he, hr => by
    simp only [inst] at he ⊢
    rw [updL_append, runScript_upd_ev, List.append_nil] at he
    exact List.mem_append_right _ (instL_upd_reads σ σ' b _ p 0 e he hr)
  | .slot s alts, ch, p, e, he, hr => by
    simp only [inst, updL, updE, List.append_nil] at he ⊢
    split at he
    · rename_i hk
      rw [hk]
      exact instSel_upd_reads σ σ' alts ch p (σ s) 0 e he hr
    · rcases List.mem_append.mp he with he | he
      · exact he
      · rw [destroyBranch_no_read _ _ _ _ e he] at hr; cases hr

theorem instL_upd_reads (σ σ' : Nat → Option Nat) : ∀ (b : List (Tmpl K V)) (ch : List (Option (CMap K V)))
    (p : Path) (i : Nat) (e : Ev K V), e ∈ (updL σ' (instL σ ch p i b).2).1 → e.isRead = true →
      e ∈ (instL σ' ch p i b).1
  | [], _, _, _, e, he, _ => by simp [instL, updL] at he
  | t :: ts, ch, p, i, e, he, hr => by
    simp only [instL] at he ⊢
    rw [updL_append] at he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ (inst_upd_reads σ σ' t ch (p ++ [i]) e he hr)
    · exact List.mem_append_right _ (instL_upd_reads σ σ' ts ch p (i + 1) e he hr)

theorem instSel_upd_reads (σ σ' : Nat → Option Nat) : ∀ (alts : List (Tmpl K V)) (ch : List (Option (CMap K V)))
    (p : Path) (key : Option Nat) (i : Nat) (e : Ev K V), e ∈ (updL σ' (instSel σ ch p key i alts).2).1 →
      e.isRead = true → e ∈ (instSel σ' ch p key i alts).1
  | [], _, _, _, _, e, he, _ => by simp [instSel, updL] at he
  | t :: ts, ch, p, key, i, e, he, hr => by
    simp only [instSel] at he ⊢
    split
    · rename_i hk; rw [ite_eq_left hk] at he; exact inst_upd_reads σ σ' t ch (p ++ [i]) e he hr
    · rename_i hk; rw [ite_eq_right hk] at he; exact instSel_upd_reads σ σ' ts ch p key (i + 1) e he hr
end

/-- **Context reads in the branches created by any flush** (sec-getcontextmap, sec-setcontext,
    sec-getcontext, sec-hascontext, sec-getallcontexts, sec-updatebranchslot step 3;
    context.get, context.get.nearest, context.get.missing, context.has, context.all,
    context.set.own-component, context.set.no-effect-on-ancestors): in every reachable state of the
    machine, every value that a context-reading statement gives during `flushSync()` (in the
    instance script of an instance that the flush creates) is what that statement gives at a mount
    of the template with the current values of the sources: the map of the root context (the
    `context` option, or the map inherited from the caller of `mount`) with the setContext calls of
    the instance scripts of the ancestors of the instance, and then of its own script before the
    statement, applied. The machine computes it by walking the [[Parent]] links of its store from
    the [[Context]] of the block effect that creates the branch. -/
theorem machine_flush_reads {src : Nat → Option Nat} {caller : List (Option (CMap K V))}
    {opt : Option (CMap K V)} {t : Tmpl K V} {st : MS K V} (h : MReach src caller opt t st) :
    ∃ evs, (flushM st).log = st.log ++ evs ∧
      ∀ e ∈ evs, e.isRead = true →
        ∃ c A S j s, Loc st.src [] t c A S ∧ S[j]? = some s ∧
          readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j))
            (ctxMap (inherit caller) opt)) s = some e := by
  rcases flush_events h with hr | ⟨es, _, hl, hi⟩
  · exact ⟨[], by simp [flushM_none hr], by simp⟩
  · refine ⟨_, hl, fun e he hrd => ?_⟩
    simp only [step] at he
    rcases List.mem_append.mp he with he | he
    · have hshape : ∃ σ, eraseL es = (Comp.mount σ caller opt t).2 := by
        rcases hi with ⟨σ, rfl⟩ | ⟨σ, hr⟩
        · exact ⟨σ, inst_erase σ t _ []⟩
        · exact ⟨σ, reach_shape hr⟩
      obtain ⟨σ, hσ⟩ := hshape
      have he' : e ∈ (updL st.src (eraseL es)).1.filter Ev.isRead := by
        rw [← updL_reads_erase]; exact List.mem_filter.mpr ⟨he, by simp [hrd]⟩
      rw [hσ] at he'
      have := inst_upd_reads σ st.src t (opt :: caller) [] e (List.mem_filter.mp he').1 hrd
      exact mount_read st.src caller opt t e this hrd
    · rw [flushL_events] at he
      obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp he
      simp only [runEv] at hu
      split at hu <;> simp at hu
      subst hu; simp [Ev.isRead] at hrd

end SvelteRender.Upd
