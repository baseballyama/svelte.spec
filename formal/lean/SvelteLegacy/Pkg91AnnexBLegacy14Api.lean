/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the invariants of an instance of the Svelte 4
  component API (sec-legacy-component-api), which `mount`, `createClassComponent` and every operation keep,
  and what they say about the DOM.
-/
import SvelteLegacy.Pkg91AnnexBLegacy14Machine

set_option linter.unusedSectionVars false

namespace SvelteLegacy.Pkg91AnnexBLegacy14

open SvelteLegacy.LegacyFull

section
variable {V : Type}

/-! ## The entries of a component -/

/-- The entries before the template, the template, and the entries after it. -/
def Comp.after (c : Comp V) (intro : Bool) : List (EKind × Ent V) :=
  (if intro then c.intros.map (fun l => (EKind.user, { label := l, reads := [], writes := fun _ => [] })) else []) ++
  c.users.map (fun e => (EKind.user, e))

theorem ents_eq (c : Comp V) (intro : Bool) :
    c.ents intro = c.pres.map (fun e => (EKind.render, e)) ++
      (EKind.render, { label := "", reads := c.nodes.flatMap (·.parts), writes := fun _ => [] }) ::
        c.after intro := by
  simp [Comp.ents, Comp.after]

theorem after_user (c : Comp V) (intro : Bool) : ∀ e ∈ c.after intro, e.1 = EKind.user := by
  intro e he
  unfold Comp.after at he
  rcases List.mem_append.mp he with h | h
  · split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · exact absurd h List.not_mem_nil
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl

theorem effs_length (c : Comp V) (intro : Bool) : (c.effs intro).length = (c.ents intro).length := by
  simp [Comp.effs]

theorem tpl_lt (c : Comp V) (intro : Bool) : c.tpl < (c.effs intro).length := by
  rw [effs_length, ents_eq]; simp [Comp.tpl]

theorem ents_tpl (c : Comp V) (intro : Bool) : (c.ents intro)[c.tpl]? =
    some (EKind.render, { label := "", reads := c.nodes.flatMap (·.parts), writes := fun _ => [] }) := by
  rw [ents_eq, List.getElem?_append_right (by simp [Comp.tpl])]; simp [Comp.tpl]

theorem userAt_ents (c : Comp V) (intro : Bool) (j : Nat) :
    userAt (c.effs intro) j = (((c.ents intro)[j]?).map (·.1.isUser)).getD false := by
  unfold userAt Comp.effs; rw [List.getElem?_map]; cases (c.ents intro)[j]? <;> rfl

theorem userAt_tpl (c : Comp V) (intro : Bool) : userAt (c.effs intro) c.tpl = false := by
  rw [userAt_ents, ents_tpl]; rfl

theorem readsAt_tpl (c : Comp V) (intro : Bool) :
    readsAt (c.effs intro) c.tpl = c.nodes.flatMap (·.parts) := by
  unfold readsAt Comp.effs; rw [List.getElem?_map, ents_tpl]; rfl

theorem userAt_after (c : Comp V) (intro : Bool) (j : Nat) (h : c.tpl < j)
    (hj : j < (c.effs intro).length) : userAt (c.effs intro) j = true := by
  rw [effs_length, ents_eq] at hj
  rw [userAt_ents, ents_eq, List.getElem?_append_right (by simp [Comp.tpl] at h ⊢; omega)]
  simp only [List.length_map]
  obtain ⟨m, hm⟩ : ∃ m, j - c.pres.length = m + 1 := ⟨j - c.pres.length - 1, by simp [Comp.tpl] at h; omega⟩
  rw [hm, List.getElem?_cons_succ]
  simp at hj
  have hlt : m < (c.after intro).length := by omega
  rw [List.getElem?_eq_getElem hlt]
  simp [after_user c intro _ (List.getElem_mem hlt), EKind.isUser]

/-! ## The texts -/

variable [Inhabited V]

theorem splitParts_flat {α β : Type} (f : α → β) : ∀ ls : List (List α),
    splitParts (ls.map (·.length)) ((ls.flatMap id).map f) = ls.map (·.map f)
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, splitParts, List.flatMap_cons, id, List.map_append]
    rw [List.take_left' (by simp), List.drop_left' (by simp), splitParts_flat f ls]

/-- The texts after the template has read the values `env`. -/
theorem texts_env (c : Comp V) (env : Src → Option V) :
    texts c ((c.nodes.flatMap (·.parts)).map env) = c.nodes.map fun n => n.parts.map (val env) := by
  unfold texts
  have h := splitParts_flat (val env) (c.nodes.map (·.parts))
  rw [List.map_map, List.map_map] at h
  rw [List.map_map]
  have e : (c.nodes.map (·.parts)).flatMap id = c.nodes.flatMap (·.parts) := by
    rw [List.flatMap_map]; rfl
  rw [e] at h
  exact h

variable [DecidableEq V]

omit [DecidableEq V] in
theorem body_tpl (c : Comp V) (intro : Bool) (thru : String → Bool) (env : Src → Option V) :
    c.body intro thru c.tpl env = [] := by
  unfold Comp.body; rw [ents_tpl]; rfl

omit [DecidableEq V] in
theorem calm_tpl (c : Comp V) (intro : Bool) (thru : String → Bool) :
    Calm (c.effs intro) (c.body intro thru) c.tpl := by
  intro env w hw; rw [body_tpl] at hw; exact absurd hw List.not_mem_nil

/-! ## The invariant of an instance -/

/-- Every source exists, the template has seen the current values unless it is marked, and nothing is left
    for a later batch. -/
structure Good (i : Inst V) : Prop where
  inv : Inv (i.comp.effs i.intro) i.comp.tpl i.st
  rest : Rest i.st

/-- The flush has completed: no effect is dirty. (A flush that reaches the bound of its batches throws
    `effect_update_depth_exceeded` instead, batch.depth-limit.) -/
def Settled (i : Inst V) : Prop := pending (i.comp.effs i.intro) i.st = false

/-- The DOM of the instance shows the current values. -/
def Synced (i : Inst V) : Prop := i.shown = i.comp.nodes.map fun n => n.parts.map (val i.st.env)

theorem synced_of_seen (i : Inst V)
    (h : lastSeen i.comp.tpl i.st = some ((readsAt (i.comp.effs i.intro) i.comp.tpl).map i.st.env)) :
    Synced i := by
  unfold Synced Inst.shown
  rw [h, readsAt_tpl, Option.getD_some, texts_env]

theorem Good.synced {i : Inst V} (h : Good i) (hs : Settled i) : Synced i :=
  synced_of_seen i (settled_seen _ _ (tpl_lt i.comp i.intro) i.st h.inv h.rest hs)

theorem Good.flush {i : Inst V} (h : Good i) : Good i.flush := by
  unfold Inst.flush; split
  · obtain ⟨a, b⟩ := flushL_inv (i.comp.effs i.intro) (i.comp.body i.intro i.thru) i.comp.tpl
      (tpl_lt _ _) (userAt_tpl _ _) (calm_tpl _ _ _) rounds i.st h.inv h.rest
    exact ⟨a, b⟩
  · exact h

theorem Good.write {i : Inst V} (h : Good i) (ws : List (Src × V)) : Good (i.write ws) :=
  ⟨external_inv _ _ (tpl_lt _ _) ws i.st h.inv, external_rest _ ws i.st h.rest⟩

theorem Good.assign {i : Inst V} (h : Good i) (k : String) (v : V) : Good (i.assign k v) := by
  unfold Inst.assign; split
  · exact (h.write _).flush
  · exact ⟨h.inv, h.rest⟩

theorem Good.setKey {i : Inst V} (h : Good i) (kv : String × V) : Good (i.setKey kv) := by
  unfold Inst.setKey; split
  · exact h
  · exact h.write _

theorem Good.set {i : Inst V} (h : Good i) (next : JObj V) : Good (i.set next) := by
  unfold Inst.set; split
  · exact fold_keeps Good _ (fun _ _ h => h.setKey _) _ _ h
  · refine fold_keeps Good _ (fun i k h => ?_) _ _ h
    split
    · exact h.assign _ _
    · exact h

theorem Good.destroy {i : Inst V} (h : Good i) : Good i.destroy := by
  unfold Inst.destroy; split
  · exact ⟨h.inv, h.rest⟩
  · exact h

/-- Every operation keeps the invariant. -/
theorem Good.step {i : Inst V} (h : Good i) (op : Op V) : Good (i.step op) := by
  cases op
  · exact h.flush
  · exact h.assign _ _
  · exact h.set _
  · exact h.destroy

theorem env0_some (c : Comp V) (o : Opts V) (s : Src) : (env0 c o s).isSome = true := by
  cases s <;> rfl

theorem inv_start (c : Comp V) (o : Opts V) (intro : Bool) :
    Inv (c.effs intro) c.tpl (start (env0 c o)) :=
  ⟨env0_some c o, rfl, fun h => by simp [start] at h⟩

/-- What `mount` returns: its fields, the invariant, and that the DOM shows the values of the sources at
    once, before any flush. -/
theorem mount_facts (api : Api) (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V)
    (h : mountWith api c pg o = .ok i) :
    i.api = api ∧ i.comp = c ∧ i.intro = o.intro ∧ i.alive = true ∧ i.downs = [] ∧
      (∀ k, i.data k = c.exports.lookup k) ∧ place c pg o = .ok i.page ∧
      (∀ k, i.thru k = true ↔ api = .klass ∧ k ∈ c.through ∧ k ∈ o.props.map (·.1)) ∧
      i.st = creation (i.comp.effs i.intro) (i.comp.body i.intro i.thru) (start (env0 c o)) ∧
      Good i ∧ Synced i := by
  unfold mountWith at h
  cases hp : place c pg o with
  | error e => rw [hp] at h; cases h
  | ok page =>
    rw [hp] at h
    have h := (Except.ok.inj h).symm
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, by simp [and_assoc], rfl, ?_, ?_⟩
    · refine ⟨?_, creation_rest _ _ _ (fun _ => rfl)⟩
      exact (phases_keep _ _ (Inv (c.effs o.intro) c.tpl)
        (fun ph j st h => runEff_inv _ _ _ (calm_tpl _ _ _) ph j st h) _ (inv_start c o _)).2.2
    · apply synced_of_seen
      exact (creation_seen _ _ _ (tpl_lt c o.intro) (userAt_tpl _ _) (userAt_after c o.intro)
        (calm_tpl _ _ _) _ (inv_start c o _) (fun _ => rfl)).1

/-! ## The view of the page -/

omit [DecidableEq V] in
theorem look_own (i : Inst V) (hs : Synced i) (j id : Nat) (hj : j < i.comp.nodes.length) :
    i.look (.own id j) = ((i.comp.nodes[j]).tag, (i.comp.nodes[j]).parts.map (val i.st.env)) := by
  unfold Synced at hs
  simp [Inst.look, hs, hj]

/-- What the root elements of an instance show, from the values of the sources. -/
def Inst.rendered (i : Inst V) : List (String × List V) :=
  i.comp.nodes.map fun n => (n.tag, n.parts.map (val i.st.env))

/-- The nodes `own _ 0`, `own _ 1`, … of the instance, whatever their identities. -/
def IsOwn (c : Comp V) (l : List (Node V)) : Prop :=
  l.length = c.nodes.length ∧ ∀ j (h : j < l.length), ∃ id, l[j] = .own id j

omit [DecidableEq V] in
theorem look_isOwn (i : Inst V) (hs : Synced i) (l : List (Node V)) (h : IsOwn i.comp l) :
    l.map i.look = i.rendered := by
  apply List.ext_getElem
  · simp [Inst.rendered, h.1]
  · intro j h1 h2
    simp only [List.length_map] at h1
    obtain ⟨id, he⟩ := h.2 j h1
    rw [List.getElem_map, he, look_own i hs j id (h.1 ▸ h1)]
    simp [Inst.rendered]

omit [Inhabited V] [DecidableEq V] in
theorem isOwn_new (c : Comp V) (n : Nat) : IsOwn c (newNodes c n) :=
  ⟨by simp [newNodes], fun j h => ⟨n + j, by simp [newNodes]⟩⟩

omit [Inhabited V] [DecidableEq V] in
theorem isOwn_claim (c : Comp V) (l : List (Node V)) (h : matches? c l = true) : IsOwn c (claim l) := by
  refine ⟨?_, fun j h => ⟨(l[j]'(by simpa [claim] using h)).id, by simp [claim]⟩⟩
  unfold matches? at h
  have := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have := congrArg List.length this
  simpa [claim] using this

/-- A page without a live instance. -/
def Page.Free (pg : Page V) : Prop := ∀ t, ∀ n ∈ pg.docs t, n.isOwn = false

/-- What a node that does not belong to an instance looks like. -/
def Node.still : Node V → String × List V
  | .other _ tag text _ => (tag, text)
  | .own .. => ("", [])

omit [DecidableEq V] in
theorem look_still (i : Inst V) (l : List (Node V)) (h : ∀ n ∈ l, n.isOwn = false) :
    l.map i.look = l.map Node.still := by
  apply List.map_congr_left
  intro n hn
  cases n with
  | other => rfl
  | own id j => exact absurd (h _ hn) (by simp [Node.isOwn])

/-- Where `mount` and `hydrate` put the nodes: `before` and `after` are the children of the target that
    stay, `own` the nodes of the instance (sec-mount, sec-hydrate). -/
structure Placed (c : Comp V) (pg : Page V) (o : Opts V) (page : Page V)
    (before own after : List (Node V)) : Prop where
  target : page.docs o.target = before ++ own ++ after
  others : ∀ t, t ≠ o.target → page.docs t = pg.docs t
  isOwn : IsOwn c own
  /-- Without hydration, the other children stay where they are, and the new nodes, which have new
      identities, are before the anchor or at the end. -/
  mounted : o.hydrate = false → pg.docs o.target = before ++ after ∧ own = newNodes c pg.fresh ∧
    match o.anchor with
    | none => after = []
    | some a => ∃ n rest, after = n :: rest ∧ n.id = a
  /-- Hydration keeps the nodes that the server has rendered; without that markup the target is cleared
      and the nodes are new. -/
  hydrated : o.hydrate = true → before = [] ∧ after = [] ∧
    if matches? c (pg.docs o.target) then own.map Node.id = (pg.docs o.target).map Node.id
    else o.recover = true ∧ own = newNodes c pg.fresh

omit [Inhabited V] [DecidableEq V] in
theorem place_spec (c : Comp V) (pg : Page V) (o : Opts V) (page : Page V) (h : place c pg o = .ok page) :
    ∃ before own after, Placed c pg o page before own after := by
  unfold place at h
  by_cases hh : o.hydrate = true
  · simp only [hh, ite_true] at h
    by_cases hm : matches? c (pg.docs o.target) = true
    · simp only [hm, ite_true] at h
      have h := Except.ok.inj h; subst h
      refine ⟨[], claim (pg.docs o.target), [], by simp [setDoc], fun t ht => by simp [setDoc, ht],
        isOwn_claim c _ hm, by simp [hh], fun _ => ⟨rfl, rfl, ?_⟩⟩
      rw [ite_eq_left hm]
      apply List.ext_getElem
      · simp [claim]
      · intro j h1 h2; simp [claim, Node.id]
    · simp only [hm, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i hr
        have h := Except.ok.inj h; subst h
        exact ⟨[], newNodes c pg.fresh, [], by simp [setDoc], fun t ht => by simp [setDoc, ht],
          isOwn_new c _, by simp [hh], fun _ => ⟨rfl, rfl, by simp [hm, hr]⟩⟩
      · cases h
  · simp only [hh, Bool.false_eq_true, ite_false] at h
    cases ha : o.anchor with
    | none =>
      rw [ha] at h
      have h := Except.ok.inj h; subst h
      exact ⟨pg.docs o.target, newNodes c pg.fresh, [], by simp [setDoc], fun t ht => by simp [setDoc, ht],
        isOwn_new c _, fun _ => ⟨by simp, rfl, by simp [ha]⟩, by simp [hh]⟩
    | some a =>
      rw [ha] at h
      simp only [] at h
      split at h
      · rename_i hany
        have h := Except.ok.inj h; subst h
        refine ⟨(pg.docs o.target).takeWhile (·.id != a), newNodes c pg.fresh,
          (pg.docs o.target).dropWhile (·.id != a), by simp [setDoc], fun t ht => by simp [setDoc, ht],
          isOwn_new c _, fun _ => ⟨List.takeWhile_append_dropWhile.symm, rfl, ?_⟩, by simp [hh]⟩
        rw [ha]
        simp only []
        generalize pg.docs o.target = l at hany
        induction l with
        | nil => simp at hany
        | cons n l ih =>
          by_cases hn : n.id = a
          · exact ⟨n, l, by simp [hn], hn⟩
          · have : l.any (fun n => n.id == a) = true := by simpa [hn] using hany
            simpa [hn] using ih this
      · cases h

omit [Inhabited V] [DecidableEq V] in
/-- `mount` succeeds without an anchor, and with an anchor that is a child of the target. -/
theorem place_ok (c : Comp V) (pg : Page V) (o : Opts V) (hh : o.hydrate = false)
    (ha : ∀ a, o.anchor = some a → ∃ n ∈ pg.docs o.target, n.id = a) : ∃ page, place c pg o = .ok page := by
  unfold place
  simp only [hh, Bool.false_eq_true, ite_false]
  cases e : o.anchor with
  | none => exact ⟨_, rfl⟩
  | some a =>
    obtain ⟨n, hn, hid⟩ := ha a e
    have : (pg.docs o.target).any (·.id == a) = true := List.any_eq_true.mpr ⟨n, hn, by simp [hid]⟩
    simp only [this, ite_true]
    exact ⟨_, rfl⟩

omit [Inhabited V] [DecidableEq V] in
/-- Hydration succeeds unless the markup is missing and `recover` is false. -/
theorem hydrate_ok_iff (c : Comp V) (pg : Page V) (o : Opts V) (hh : o.hydrate = true) :
    (∃ page, place c pg o = .ok page) ↔ matches? c (pg.docs o.target) = true ∨ o.recover = true := by
  unfold place
  simp only [hh, ite_true]
  cases matches? c (pg.docs o.target) <;> cases o.recover <;> simp

/-- The page while an instance is mounted: the look of every container. -/
theorem view_placed (i : Inst V) (hs : Synced i) (pg : Page V) (o : Opts V) (hf : pg.Free)
    (before own after : List (Node V)) (h : Placed i.comp pg o i.page before own after) :
    i.view o.target = before.map Node.still ++ i.rendered ++ after.map Node.still ∧
      ∀ t, t ≠ o.target → i.view t = (pg.docs t).map Node.still := by
  have hba : (∀ n ∈ before, n.isOwn = false) ∧ (∀ n ∈ after, n.isOwn = false) := by
    cases hh : o.hydrate with
    | true =>
      obtain ⟨h1, h2, _⟩ := h.hydrated hh
      subst h1; subst h2; simp
    | false =>
      have := (h.mounted hh).1
      exact ⟨fun n hn => hf o.target n (by rw [this]; simp [hn]),
        fun n hn => hf o.target n (by rw [this]; simp [hn])⟩
  constructor
  · unfold Inst.view
    rw [h.target, List.map_append, List.map_append, look_isOwn i hs own h.isOwn,
      look_still i before hba.1, look_still i after hba.2]
  · intro t ht
    unfold Inst.view
    rw [h.others t ht, look_still i _ (hf t)]

end
end SvelteLegacy.Pkg91AnnexBLegacy14
