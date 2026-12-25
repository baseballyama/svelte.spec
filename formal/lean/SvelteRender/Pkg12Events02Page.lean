/-
  Annex D.6 (SvelteRender), work package 12-events-02: the invariant of the pages that operations
  produce (`PInv`, `preach_inv`): which handler functions the delegated handlers and the managed
  listeners of a node hold, and with which options each listener was added
  (sec-attacheventattribute, sec-applyspreadeventhandler, sec-createdelegationroot).
-/
import SvelteRender.Pkg12Events02

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {U : Type}

/-- What a listener of the node `y` holds. A delegation listener has the `passive` option of
    CreateDelegationRoot. A managed listener whose handler comes from an event attribute or from a
    merged object belongs to that element, listens to the type and phase of EventAttributeTarget, not
    to a delegated type in the bubble phase (except for the special elements), and has the options of
    AttachEventAttribute or of ApplySpreadEventHandler. -/
def LisOK (y : Nat) (l : PLis U) : Prop := match l.lis with
  | .root t => l.passive = some (isPassiveEventType t)
  | .native _ _ h => h.src = .user
  | .managed t c h => match h.src with
    | .attr x n => x = y ∧ eventAttributeTarget n = ⟨t, c⟩ ∧ (c = true ∨ isDelegatedEventType t = false) ∧
        l.passive = passiveOption t
    | .special x n => x = y ∧ eventAttributeTarget n = ⟨t, c⟩ ∧ l.passive = passiveOption t
    | .spread x k => x = y ∧ eventAttributeTarget k = ⟨t, c⟩ ∧ (c = true ∨ isDelegatedEventType t = false) ∧
        l.passive = none
    | .user => True

/-- What a delegated handler of the node `y` for the type `t` holds: a handler of an event attribute or of
    a merged object of `y` whose type is `t`, a delegated type, without the `capture` suffix. -/
def DelOK (y : Nat) (t : String) (h : H U) : Prop := match h.src with
  | .attr x n | .spread x n => x = y ∧ eventAttributeTarget n = ⟨t, false⟩ ∧ isDelegatedEventType t = true
  | .special _ _ | .user => False

/-- The invariant of a page. -/
structure PInv (D : Page U) : Prop where
  doc : DInv D.doc
  sync : ∀ y, (D.ls y).map (·.lis) = (D.doc.nd y).listeners
  lis : ∀ y, ∀ l ∈ D.ls y, LisOK y l
  del : ∀ y, ∀ p ∈ (D.doc.nd y).dels, DelOK y p.1 p.2

theorem addRootP_map (ls : List (PLis U)) (t : String) :
    (addRootP ls t).map (·.lis) = addRoot (ls.map (·.lis)) t := by
  unfold addRootP addRoot
  simp only [List.any_map, Function.comp_def]
  split <;> simp

theorem addRootsP_map : ∀ (ts : List String) (ls : List (PLis U)),
    (ts.foldl addRootP ls).map (·.lis) = ts.foldl addRoot (ls.map (·.lis))
  | [], _ => rfl
  | t :: ts, ls => by rw [List.foldl_cons, addRootsP_map ts, addRootP_map]; rfl

theorem addRootsP_ok {y : Nat} : ∀ (ts : List String) (ls : List (PLis U)), (∀ l ∈ ls, LisOK y l) →
    ∀ l ∈ ts.foldl addRootP ls, LisOK y l
  | [], _, h => h
  | t :: ts, ls, h => by
    refine addRootsP_ok ts _ (fun l hl => ?_)
    unfold addRootP at hl
    split at hl
    · exact h l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact h l hl
      · simp only [List.mem_singleton] at hl; subst hl; simp [LisOK]

theorem listenLs_ok {roots : List Nat} {ls : Nat → List (PLis U)} (ts : List String)
    (h : ∀ y, ∀ l ∈ ls y, LisOK y l) : ∀ y, ∀ l ∈ listenLs roots ls ts y, LisOK y l := by
  intro y
  unfold listenLs
  split
  · exact addRootsP_ok ts _ (h y)
  · exact h y

theorem listenLs_sync (d : Doc (H U)) {ls : Nat → List (PLis U)} (ts : List String)
    (h : ∀ y, (ls y).map (·.lis) = (d.nd y).listeners) (y : Nat) :
    (listenLs d.roots ls ts y).map (·.lis) = ((d.listen ts).nd y).listeners := by
  rw [(listen_nd d ts y).2.2.2.2.2]
  unfold listenLs
  split
  · rw [addRootsP_map, h y]
  · exact h y

theorem PInv.init : PInv (Page.init : Page U) :=
  ⟨dinv_init, fun _ => rfl, by simp [Page.init], by simp [Page.init, Doc.init]⟩

theorem Page.register_doc (D : Page U) (t : String) :
    (D.register t).doc = step D.doc (.register t) := rfl

theorem PInv.register {D : Page U} (h : PInv D) (t : String) : PInv (D.register t) := by
  refine ⟨dinv_step h.doc (.register t), fun y => ?_, ?_, fun y p hp => ?_⟩
  · simp only [Page.register, Doc.register]
    split
    · exact h.sync y
    · exact listenLs_sync { D.doc with registered := D.doc.registered ++ [t] } [t] h.sync y
  · simp only [Page.register]
    split
    · exact h.lis
    · exact listenLs_ok [t] h.lis
  · rw [show ((D.register t).doc.nd y).dels = (D.doc.nd y).dels from (register_nd D.doc t y).2.2.1] at hp
    exact h.del y p hp

theorem mem_setDel {V : Type} {dels : List (String × V)} {t : String} {h : Option V} {p : String × V}
    (hp : p ∈ setDel dels t h) : p ∈ dels ∨ ∃ g, h = some g ∧ p = (t, g) := by
  unfold setDel at hp
  rcases List.mem_append.mp hp with hp | hp
  · cases h with
    | none => cases hp
    | some g => simp only [List.mem_singleton] at hp; exact .inr ⟨g, rfl, hp⟩
  · exact .inl (List.mem_filter.mp hp).1

theorem PInv.setDelegated {D : Page U} (h : PInv D) (x : Nat) (t : String) (g : Option (H U))
    (hg : ∀ k, g = some k → DelOK x t k) : PInv (D.setDelegated x t g) := by
  unfold Page.setDelegated
  split
  · rename_i ho
    let d1 := D.doc.upd x fun n => { n with dels := setDel n.dels t g }
    have hl : ∀ y, (d1.nd y).listeners = (D.doc.nd y).listeners := fun y => by
      by_cases e : y = x
      · subst e; simp [d1, upd_self]
      · simp [d1, upd_other _ _ e]
    refine ⟨dinv_run h.doc _ ho, fun y => ?_, (h.register t).lis, fun y p hp => ?_⟩
    · simp only [Page.register, Op.run, Doc.register]
      split
      · rename_i hc; rw [ite_eq_left (by exact hc)]; rw [h.sync y]; exact (hl y).symm
      · rename_i hc; rw [ite_eq_right (by exact hc)]
        exact listenLs_sync { d1 with registered := D.doc.registered ++ [t] } [t]
          (fun y => (h.sync y).trans (hl y).symm) y
    · have hp' : p ∈ (d1.nd y).dels := by rw [← (register_nd d1 t y).2.2.1]; exact hp
      by_cases e : y = x
      · subst e
        simp only [d1, upd_self] at hp'
        rcases mem_setDel hp' with hp' | ⟨k, rfl, rfl⟩
        · exact h.del y p hp'
        · exact hg k rfl
      · rw [show (d1.nd y) = D.doc.nd y from upd_other _ _ e] at hp'
        exact h.del y p hp'
  · exact h

theorem PInv.updListeners {D : Page U} (h : PInv D) {x : Nat} (hx : x < D.doc.size)
    (f : List (Lis (H U)) → List (Lis (H U))) (g : List (PLis U) → List (PLis U))
    (hr : ∀ ls t, .root t ∈ f ls ↔ .root t ∈ ls)
    (hfg : (g (D.ls x)).map (·.lis) = f ((D.ls x).map (·.lis))) (hok : ∀ l ∈ g (D.ls x), LisOK x l) :
    PInv { D with doc := D.doc.upd x fun n => { n with listeners := f n.listeners }, ls := updLs D.ls x g } := by
  refine ⟨dinv_upd h.doc hx (fun n => { n with listeners := f n.listeners }) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun n t => hr n.listeners t),
    fun y => ?_, fun y l hl => ?_, fun y p hp => ?_⟩
  · by_cases e : y = x
    · subst e; simp only [updLs, ite_true, upd_self]; rw [hfg, h.sync]
    · simp only [updLs, e, ite_false, upd_other _ _ e]; exact h.sync y
  · by_cases e : y = x
    · subst e; simp only [updLs, ite_true] at hl; exact hok l hl
    · simp only [updLs, e, ite_false] at hl; exact h.lis y l hl
  · refine h.del y p ?_
    by_cases e : y = x
    · subst e; simpa only [upd_self] using hp
    · simpa only [upd_other _ _ e] using hp

theorem PInv.addListener {D : Page U} (h : PInv D) (m : Bool) (x : Nat) (t : String) (c : Bool)
    (p : Option Bool) (k : H U) (hk : LisOK x ⟨if m then .managed t c k else .native t c k, p⟩) :
    PInv (D.addListener m x t c p k) := by
  unfold Page.addListener
  split
  · rename_i hx
    have := h.updListeners hx (· ++ [if m then .managed t c k else .native t c k])
      (· ++ [⟨if m then .managed t c k else .native t c k, p⟩])
      (fun ls u => by cases m <;> simp) (by simp) (fun l hl => by
        rcases List.mem_append.mp hl with hl | hl
        · exact h.lis x l hl
        · simp only [List.mem_singleton] at hl; subst hl; exact hk)
    cases m <;> exact this
  · exact h

theorem PInv.removeSpread {D : Page U} (h : PInv D) (x : Nat) (key : String) :
    PInv (D.removeSpread x key) := by
  unfold Page.removeSpread
  split
  · rename_i hx
    exact h.updListeners hx (·.filter (fun l => !isSpreadLis x key l))
      (·.filter (fun l => !isSpreadLis x key l.lis))
      (fun ls u => by simp [List.mem_filter, isSpreadLis]) (by simp only [List.filter_map]; rfl)
      (fun l hl => h.lis x l (List.mem_filter.mp hl).1)
  · exact h

theorem PInv.attach {D : Page U} (h : PInv D) (r : Bool) (x : Nat) (name : String) (e : HExpr U) :
    PInv (D.attach r x name e) := by
  unfold Page.attach
  split
  · exact h
  · simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨hr, h1⟩, h2⟩ := hc
      subst hr
      refine h.setDelegated x _ _ (fun k hk => ?_)
      cases hk
      exact ⟨rfl, by rw [← h1], h2⟩
    · rename_i hc
      refine h.addListener true x _ _ _ _ ?_
      cases r with
      | false => exact ⟨rfl, rfl, rfl⟩
      | true =>
        refine ⟨rfl, rfl, ?_, rfl⟩
        cases h1 : (eventAttributeTarget name).capture <;>
          cases h2 : isDelegatedEventType (eventAttributeTarget name).type <;> simp_all

theorem PInv.applySpread {D : Page U} (h : PInv D) (x : Nat) (key : String) (v : Val U) :
    PInv (D.applySpread x key v) := by
  unfold Page.applySpread
  split
  · exact h
  · simp only
    have h1 : PInv { D with merged := fun y k => if y = x ∧ k = key then v else D.merged y k } :=
      ⟨h.doc, h.sync, h.lis, h.del⟩
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine h1.setDelegated x _ _ (fun k hk => ?_)
      split at hk
      · cases hk
      · cases hk; exact ⟨rfl, by rw [← hc.1], hc.2⟩
    · rename_i hc
      split
      · split
        · exact h1
        · exact h1.removeSpread x key
      · split
        · exact h1
        · refine h1.addListener true x _ _ _ _ ⟨rfl, rfl, ?_, rfl⟩
          cases h3 : (eventAttributeTarget key).capture <;>
            cases h4 : isDelegatedEventType (eventAttributeTarget key).type <;> simp_all

theorem step_ok {V : Type} {d : Doc V} {o : Op V} (h : o.ok d = true) : step d o = o.run d := by
  unfold step; exact ite_eq_left h

/-- An operation on the tree that changes neither listeners nor delegated handlers. -/
theorem PInv.move {D : Page U} (h : PInv D) (o : Op (H U))
    (hs : ∀ y, ((step D.doc o).nd y).listeners = (D.doc.nd y).listeners ∧
      ((step D.doc o).nd y).dels = (D.doc.nd y).dels) : PInv (D.move o) :=
  ⟨dinv_step h.doc o, fun y => (h.sync y).trans (hs y).1.symm, h.lis,
    fun y p hp => h.del y p ((hs y).2 ▸ hp)⟩

theorem upd_same {V : Type} (d : Doc V) (x : Nat) (f : Nd V → Nd V)
    (hf : ∀ n, (f n).listeners = n.listeners ∧ (f n).dels = n.dels) (y : Nat) :
    ((d.upd x f).nd y).listeners = (d.nd y).listeners ∧ ((d.upd x f).nd y).dels = (d.nd y).dels := by
  by_cases e : y = x
  · subst e; rw [upd_self]; exact hf _
  · rw [upd_other _ _ e]; exact ⟨rfl, rfl⟩

/-- A new node has no listener and no delegated handler. -/
theorem PInv.fresh {D : Page U} (h : PInv D) (o : Op (H U)) (ho : o.ok D.doc = true)
    (hn : ((o.run D.doc).nd D.doc.size).listeners = [] ∧ ((o.run D.doc).nd D.doc.size).dels = [])
    (hs : ∀ y, y ≠ D.doc.size → (o.run D.doc).nd y = D.doc.nd y) :
    PInv { D.move o with ls := updLs D.ls D.doc.size fun _ => [] } := by
  refine ⟨dinv_step h.doc o, fun y => ?_, fun y l hl => ?_, fun y p hp => ?_⟩
  · simp only [Page.move, step_ok ho]
    by_cases e : y = D.doc.size
    · subst e; simp [updLs, hn.1]
    · simp only [updLs, e, ite_false, hs y e]; exact h.sync y
  · by_cases e : y = D.doc.size
    · subst e; simp [updLs] at hl
    · simp only [updLs, e, ite_false] at hl; exact h.lis y l hl
  · simp only [Page.move, step_ok ho] at hp
    by_cases e : y = D.doc.size
    · subst e; rw [hn.2] at hp; cases hp
    · rw [hs y e] at hp; exact h.del y p hp

theorem PInv.step {D : Page U} (h : PInv D) (o : POp U) : PInv (pstep D o) := by
  cases o with
  | create => exact h.fresh .create rfl (by simp [Op.run]) (fun y e => by simp [Op.run, e])
  | attachShadow a c =>
    simp only [pstep]
    split
    · rename_i ho; exact h.fresh _ ho (by simp [Op.run]) (fun y e => by simp [Op.run, e])
    · exact h
  | insert x p =>
    refine h.move _ (fun y => ?_)
    unfold Pkg12Events01.step; split
    · exact upd_same D.doc x (fun n => { n with parent := some p }) (fun _ => ⟨rfl, rfl⟩) y
    · exact ⟨rfl, rfl⟩
  | remove x =>
    refine h.move _ (fun y => ?_)
    unfold Pkg12Events01.step; split
    · exact upd_same D.doc x (fun n => { n with parent := none }) (fun _ => ⟨rfl, rfl⟩) y
    · exact ⟨rfl, rfl⟩
  | disable x b =>
    refine h.move _ (fun y => ?_)
    unfold Pkg12Events01.step; split
    · exact upd_same D.doc x (fun n => { n with disabled := b }) (fun _ => ⟨rfl, rfl⟩) y
    · exact ⟨rfl, rfl⟩
  | register t => exact h.register t
  | mount r =>
    simp only [pstep]
    split
    · rename_i ho
      refine ⟨dinv_step h.doc _, fun y => ?_, listenLs_ok _ h.lis, fun y p hp => ?_⟩
      · simp only [Page.move, step_ok ho, Op.run]
        exact listenLs_sync { D.doc with roots := r :: D.doc.roots } D.doc.registered h.sync y
      · simp only [Page.move, step_ok ho, Op.run] at hp
        rw [(listen_nd _ _ y).2.2.1] at hp
        exact h.del y p hp
    · exact h
  | unmount r =>
    simp only [pstep]
    split
    · rename_i ho
      refine ⟨dinv_step h.doc _, fun y => ?_, fun y l hl => ?_, fun y p hp => ?_⟩
      · simp only [Page.move, step_ok ho, Op.run, unlistenLs]
        split
        · exact h.sync y
        · rw [← h.sync y, List.filter_map]; rfl
      · simp only [unlistenLs] at hl
        split at hl
        · exact h.lis y l hl
        · exact h.lis y l (List.mem_filter.mp hl).1
      · simp only [Page.move, step_ok ho, Op.run] at hp
        refine h.del y p ?_
        split at hp <;> exact hp
    · exact h
  | attr x name e => exact h.attach true x name e
  | special x name e => exact h.attach false x name e
  | spread x key v => exact h.applySpread x key v
  | on x t c p u => exact h.addListener true x t c p _ trivial
  | listen x t c p u => exact h.addListener false x t c p _ rfl

/-- The pages that operations produce satisfy the invariant. -/
theorem preach_inv {D : Page U} (h : PReach D) : PInv D := by
  obtain ⟨os, rfl⟩ := h
  suffices ∀ (os : List (POp U)) (D : Page U), PInv D → PInv (os.foldl pstep D) from this os _ PInv.init
  intro os
  induction os with
  | nil => exact fun _ h => h
  | cons o os ih => exact fun D h => ih _ (h.step o)

end SvelteRender.Pkg12Events02
