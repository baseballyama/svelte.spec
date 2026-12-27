/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the requirements of the Svelte 4 component API on
  the client: legacy.api.create-class-component, legacy.api.create-class-component-sync,
  legacy.api.as-class-component, legacy.api.v4.new, legacy.api.v4.accessors, legacy.api.v4.mount,
  legacy.api.v4.set and legacy.api.v4.destroy (sec-legacy-component-api).
-/
import SvelteLegacy.Pkg91AnnexBLegacy14Api

set_option linter.unusedSectionVars false

namespace SvelteLegacy.Pkg91AnnexBLegacy14

open SvelteLegacy.LegacyFull

section
variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ## What the effects of a component write -/

/-- No effect of the component assigns the prop `k`. -/
def Comp.Keeps (c : Comp V) (k : String) : Prop :=
  ∀ e ∈ c.pres ++ c.users, ∀ f, ∀ w ∈ e.writes f, w.1 ≠ .prop k

/-- The effects of the component assign nothing. -/
def Comp.Quiet (c : Comp V) : Prop := ∀ e ∈ c.pres ++ c.users, ∀ f, e.writes f = []

theorem ents_writes (c : Comp V) (intro : Bool) (e : EKind × Ent V) (h : e ∈ c.ents intro) :
    e.2 ∈ c.pres ++ c.users ∨ ∀ f, e.2.writes f = [] := by
  rw [ents_eq] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact .inl (List.mem_append_left _ ha)
  · rcases List.mem_cons.mp h with rfl | h
    · exact .inr fun _ => rfl
    · unfold Comp.after at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact .inr fun _ => rfl
        · exact absurd h List.not_mem_nil
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact .inl (List.mem_append_right _ ha)

theorem body_mem (c : Comp V) (intro : Bool) (thru : String → Bool) (i : Nat) (env : Src → Option V)
    (w : Src × V) (h : w ∈ c.body intro thru i env) :
    ∃ e ∈ c.pres ++ c.users, ∃ a ∈ e.writes (val env), w ∈ asgWrites thru a := by
  unfold Comp.body at h
  split at h
  · rename_i e he
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp h
    rcases ents_writes c intro e (List.mem_of_getElem? he) with h' | h'
    · exact ⟨e.2, h', a, ha, hw⟩
    · rw [h'] at ha; exact absurd ha List.not_mem_nil
  · exact absurd h List.not_mem_nil

theorem unwritten_prop (c : Comp V) (intro : Bool) (thru : String → Bool) (k : String) (h : c.Keeps k) :
    Unwritten (c.body intro thru) (.prop k) := by
  intro i env w hw
  obtain ⟨e, he, a, ha, hwa⟩ := body_mem c intro thru i env w hw
  have hne := h e he _ a ha
  obtain ⟨a, v⟩ := a
  cases a with
  | var x => simp [asgWrites] at hwa; subst hwa; simp
  | prop j =>
    have hj : j ≠ k := fun e => hne (by simp [e])
    simp only [asgWrites] at hwa
    split at hwa <;> simp at hwa
    · rcases hwa with rfl | rfl <;> simp [hj]
    · subst hwa; simp [hj]

theorem unwritten_ctx (c : Comp V) (intro : Bool) (thru : String → Bool) (k : String) :
    Unwritten (c.body intro thru) (.ctx k) := by
  intro i env w hw
  obtain ⟨e, he, a, ha, hwa⟩ := body_mem c intro thru i env w hw
  obtain ⟨a, v⟩ := a
  cases a with
  | var x => simp [asgWrites] at hwa; subst hwa; simp
  | prop j =>
    simp only [asgWrites] at hwa
    split at hwa <;> simp at hwa
    · rcases hwa with rfl | rfl <;> simp
    · subst hwa; simp

theorem quiet_body (c : Comp V) (intro : Bool) (thru : String → Bool) (h : c.Quiet) (i : Nat)
    (env : Src → Option V) : c.body intro thru i env = [] := by
  cases hb : c.body intro thru i env with
  | nil => rfl
  | cons w l =>
    obtain ⟨e, he, a, ha, _⟩ := body_mem c intro thru i env w (by rw [hb]; exact List.mem_cons_self)
    rw [h e he] at ha; exact absurd ha List.not_mem_nil

/-- The flushes of a component whose effects assign nothing complete. -/
theorem settled_quiet (i : Inst V) (hg : Good i) (ha : i.alive = true) (h : i.comp.Quiet) :
    Settled i.flush := by
  unfold Settled Inst.flush
  simp only [ha, ite_true]
  exact quiet_settles _ _ (quiet_body i.comp i.intro i.thru h) 999 i.st hg.rest

/-! ## Flush, writes and the values of the sources -/

theorem flush_fields (i : Inst V) : i.flush.comp = i.comp ∧ i.flush.intro = i.intro ∧
    i.flush.api = i.api ∧ i.flush.thru = i.thru ∧ i.flush.alive = i.alive ∧ i.flush.page = i.page ∧
    i.flush.data = i.data ∧ i.flush.downs = i.downs := by
  unfold Inst.flush; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flush_env (i : Inst V) (s : Src) (h : Unwritten (i.comp.body i.intro i.thru) s) :
    i.flush.st.env s = i.st.env s := by
  unfold Inst.flush; split
  · exact flushL_env _ _ s h rounds i.st
  · rfl

/-- `flush_env` after a write. -/
theorem write_flush_env (i : Inst V) (ws : List (Src × V)) (s : Src)
    (h : Unwritten (i.comp.body i.intro i.thru) s) :
    (i.write ws).flush.st.env s = (i.write ws).st.env s := flush_env (i.write ws) s h

theorem write_seen (i : Inst V) (ws : List (Src × V)) :
    (i.write ws).st.trace = i.st.trace ∧ (i.write ws).st.seen = i.st.seen := by
  unfold Inst.write external
  exact ⟨writes_trace _ _ _ ws i.st, writes_seen _ _ _ ws i.st⟩

/-- Writes do not change the DOM: it waits for a flush. -/
theorem write_shown (i : Inst V) (ws : List (Src × V)) :
    (i.write ws).shown = i.shown ∧ ∀ t, (i.write ws).view t = i.view t := by
  have h : (i.write ws).shown = i.shown := by
    unfold Inst.shown lastSeen
    rw [(write_seen i ws).1, (write_seen i ws).2]; rfl
  refine ⟨h, fun t => ?_⟩
  unfold Inst.view
  apply List.map_congr_left
  intro n _
  cases n with
  | other => rfl
  | own => simp only [Inst.look, h]; rfl

theorem write1_env (effs : List (Eff Src)) (ph : Phase) (j : Nat) (st : LState Src V) (w : Src × V) (s : Src) :
    (write1 effs ph j st w).env s = if s = w.1 then some w.2 else st.env s := by
  unfold write1; split
  · rename_i h; split
    · rename_i e; rw [e, h]
    · rfl
  · rfl

/-- An assignment gives the prop its value. -/
theorem write_asg_env (i : Inst V) (k : String) (v : V) (s : Src) (hs : ∀ j, s ≠ .base j) :
    (i.write (asgWrites i.thru (.prop k, v))).st.env s = if s = .prop k then some v else i.st.env s := by
  have hb : s ≠ .base k := hs k
  simp only [Inst.write, external, asgWrites]
  split <;> simp [write1_env, hb]

/-! ## Props whose assignments reach the props object -/

/-- The component has no value of its own for the prop `k`: it sees the property of the props object. -/
def Linked (i : Inst V) (k : String) : Prop := i.st.env (.prop k) = i.st.env (.base k)

theorem asgWrites_linked (effs : List (Eff Src)) (ph : Phase) (j : Nat) (thru : String → Bool) (k : String)
    (hk : thru k = true) : ∀ (l : List (Asg × V)) (st : LState Src V), st.env (.prop k) = st.env (.base k) →
      ((l.flatMap (asgWrites thru)).foldl (write1 effs ph j) st).env (.prop k) =
        ((l.flatMap (asgWrites thru)).foldl (write1 effs ph j) st).env (.base k)
  | [], _, h => h
  | a :: l, st, h => by
    rw [List.flatMap_cons, List.foldl_append]
    apply asgWrites_linked effs ph j thru k hk l
    obtain ⟨a, v⟩ := a
    cases a with
    | var x => simp [asgWrites, write1_env, h]
    | prop m =>
      unfold asgWrites
      by_cases e : m = k
      · subst e; simp [hk, write1_env]
      · have e' : ¬ k = m := fun h => e h.symm
        simp only []; split <;> simp [write1_env, h, e']

theorem flush_linked (i : Inst V) (k : String) (hk : i.thru k = true) (h : Linked i k) : Linked i.flush k := by
  unfold Linked Inst.flush; split
  · apply flushL_keeps _ _ (fun st : LState Src V => st.env (.prop k) = st.env (.base k)) _ (fun _ h => h)
      rounds i.st h
    intro ph j st hst
    unfold runEff Comp.body
    split
    · exact asgWrites_linked _ ph j i.thru k hk _ _ hst
    · exact hst
  · exact h

theorem write_linked (i : Inst V) (k : String) (hk : i.thru k = true) (h : Linked i k) (l : List (Asg × V)) :
    Linked (i.write (l.flatMap (asgWrites i.thru))) k := by
  unfold Linked Inst.write external
  exact asgWrites_linked _ _ _ i.thru k hk l i.st h

theorem setKey_env (i : Inst V) (kv : String × V) (k : String) :
    (i.setKey kv).st.env (.base k) = (if k = kv.1 then some kv.2 else i.st.env (.base k)) ∧
    (i.setKey kv).st.env (.prop k) =
      if k = kv.1 ∧ i.st.env (.base k) ≠ some kv.2 then some kv.2 else i.st.env (.prop k) := by
  unfold Inst.setKey
  split
  · rename_i h
    by_cases e : k = kv.1
    · subst e; simp [h]
    · simp [e]
  · rename_i h
    unfold Inst.write external
    by_cases e : k = kv.1
    · subst e; simp [write1_env, h]
    · simp [write1_env, e]

theorem setKey_fields (i : Inst V) (kv : String × V) : (i.setKey kv).comp = i.comp ∧
    (i.setKey kv).intro = i.intro ∧ (i.setKey kv).api = i.api ∧ (i.setKey kv).thru = i.thru ∧
    (i.setKey kv).alive = i.alive ∧ (i.setKey kv).page = i.page ∧ (i.setKey kv).data = i.data ∧
    (i.setKey kv).st.trace = i.st.trace ∧ (i.setKey kv).st.seen = i.st.seen ∧
    (i.setKey kv).downs = i.downs := by
  unfold Inst.setKey; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (write_seen i _).1, (write_seen i _).2, rfl⟩

theorem setKey_linked (i : Inst V) (kv : String × V) (k : String) (h : Linked i k) : Linked (i.setKey kv) k := by
  unfold Linked at h ⊢
  rw [(setKey_env i kv k).1, (setKey_env i kv k).2]
  by_cases e : k = kv.1
  · subst e
    by_cases hb : i.st.env (.base kv.1) = some kv.2
    · simp [hb, h]
    · simp [hb]
  · simp [e, h]

theorem assign_fields (i : Inst V) (k : String) (v : V) : (i.assign k v).comp = i.comp ∧
    (i.assign k v).intro = i.intro ∧ (i.assign k v).api = i.api ∧ (i.assign k v).thru = i.thru ∧
    (i.assign k v).alive = i.alive ∧ (i.assign k v).page = i.page ∧ (i.assign k v).downs = i.downs := by
  unfold Inst.assign; split
  · obtain ⟨a, b, c, d, e, f, _, g⟩ := flush_fields (i.write (asgWrites i.thru (.prop k, v)))
    exact ⟨a, b, c, d, e, f, g⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem assign_linked (i : Inst V) (k j : String) (v : V) (hk : i.thru k = true) (h : Linked i k) :
    Linked (i.assign j v) k := by
  unfold Inst.assign; split
  · have hw : Linked (i.write (asgWrites i.thru (.prop j, v))) k := by
      simpa using write_linked i k hk h [(.prop j, v)]
    exact flush_linked (i.write (asgWrites i.thru (.prop j, v))) k hk hw
  · exact h

/-- In every state, an instance whose component writes the prop `k` through to the props object has no
    value of its own for it (sec-props): every operation keeps `Linked`. -/
theorem linked_step (i : Inst V) (k : String) (hk : i.thru k = true) (h : Linked i k) (op : Op V) :
    Linked (i.step op) k ∧ (i.step op).thru = i.thru := by
  cases op with
  | flush => exact ⟨flush_linked i k hk h, (flush_fields i).2.2.2.1⟩
  | assign j v => exact ⟨assign_linked i k j v hk h, (assign_fields i j v).2.2.2.1⟩
  | set next =>
    show Linked (i.set next) k ∧ (i.set next).thru = i.thru
    unfold Inst.set; split
    · exact fold_keeps (fun x : Inst V => Linked x k ∧ x.thru = i.thru) _
        (fun x kv hx => ⟨setKey_linked x kv k hx.1, by rw [(setKey_fields x kv).2.2.2.1]; exact hx.2⟩) _ i ⟨h, rfl⟩
    · refine fold_keeps (fun x : Inst V => Linked x k ∧ x.thru = i.thru) _ (fun x j hx => ?_) _ i ⟨h, rfl⟩
      split
      · exact ⟨assign_linked x k j _ (by rw [hx.2]; exact hk) hx.1, by rw [(assign_fields x j _).2.2.2.1]; exact hx.2⟩
      · exact hx
  | destroy =>
    show Linked i.destroy k ∧ i.destroy.thru = i.thru
    unfold Inst.destroy; split <;> exact ⟨h, rfl⟩

/-- After `mount` or `createClassComponent` every prop is linked if the component writes it through. -/
theorem linked_mount (api : Api) (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V)
    (h : mountWith api c pg o = .ok i) (k : String) (hk : i.thru k = true) : Linked i k := by
  obtain ⟨_, _, _, _, _, _, _, _, hst, _, _⟩ := mount_facts api c pg o i h
  unfold Linked; rw [hst]
  apply (phases_keep _ _ (fun st : LState Src V => st.env (.prop k) = st.env (.base k)) _ _ rfl).2.2
  intro ph j st hst'
  unfold runEff Comp.body
  split
  · exact asgWrites_linked _ ph j i.thru k hk _ _ hst'
  · exact hst'

/-! ## createClassComponent -/

theorem createInst_ok {c : Comp V} {pg : Page V} {o : Opts V} {i : Inst V} (h : createInst c pg o = .ok i) :
    ∃ m, mountWith .klass c pg o = .ok m ∧ i = if o.sync then m.flush else m := by
  unfold createInst at h
  cases hm : mountWith .klass c pg o with
  | error e => rw [hm] at h; cases h
  | ok m => rw [hm] at h; exact ⟨m, rfl, (Except.ok.inj h).symm⟩

/-- `createClassComponent` succeeds exactly when the nodes can be placed. -/
theorem createInst_isOk (c : Comp V) (pg : Page V) (o : Opts V) :
    (∃ i, createInst c pg o = .ok i) ↔ ∃ page, place c pg o = .ok page := by
  unfold createInst mountWith
  cases place c pg o with
  | error e => constructor <;> rintro ⟨_, h⟩ <;> cases h
  | ok p => exact ⟨fun _ => ⟨p, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-- The facts about an instance of `createClassComponent` that all theorems below need: its component and
    options, the invariant, and that it is mounted. -/
theorem createInst_facts {c : Comp V} {pg : Page V} {o : Opts V} {i : Inst V}
    (h : createInst c pg o = .ok i) :
    i.api = .klass ∧ i.comp = c ∧ i.intro = o.intro ∧ i.alive = true ∧ Good i ∧
      (∀ k, i.data k = c.exports.lookup k) ∧ place c pg o = .ok i.page ∧
      (∀ k, i.thru k = true ↔ k ∈ c.through ∧ k ∈ o.props.map (·.1)) ∧
      (∀ k, i.thru k = true → Linked i k) := by
  obtain ⟨m, hm, rfl⟩ := createInst_ok h
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, _, h10, _⟩ := mount_facts .klass c pg o m hm
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, _⟩ := flush_fields m
  have hl := linked_mount .klass c pg o m hm
  cases o.sync
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨h1, h2, h3, h4, h10, h6, h7, fun k => by rw [h8]; simp, hl⟩
  · simp only [ite_true]
    refine ⟨by rw [f3, h1], by rw [f1, h2], by rw [f2, h3], by rw [f5, h4], h10.flush, by rw [f7]; exact h6,
      by rw [f6]; exact h7, fun k => by rw [f4, h8]; simp, fun k hk => ?_⟩
    rw [f4] at hk
    exact flush_linked m k hk (hl k hk)

/-- The value that a source has at the start stays when no effect writes it. -/
theorem createInst_env {c : Comp V} {pg : Page V} {o : Opts V} {i : Inst V}
    (h : createInst c pg o = .ok i) (s : Src) (hs : Unwritten (c.body i.intro i.thru) s) :
    i.st.env s = env0 c o s := by
  obtain ⟨m, hm, rfl⟩ := createInst_ok h
  obtain ⟨_, h2, _, _, _, _, _, _, h9, _, _⟩ := mount_facts .klass c pg o m hm
  obtain ⟨f1, f2, _, f4, _⟩ := flush_fields m
  have hm' : ∀ hs : Unwritten (m.comp.body m.intro m.thru) s, m.st.env s = env0 c o s := by
    intro hs; rw [h9]; rw [creation_env _ _ s hs]; rfl
  cases hb : o.sync
  · rw [hb] at hs
    exact hm' (by rw [h2]; exact hs)
  · rw [hb] at hs
    simp only [ite_true, f2, f4] at hs
    simp only [ite_true]
    rw [← h2] at hs
    rw [flush_env m s hs]; exact hm' hs

/-- **The DOM after `createClassComponent`** (legacy.api.create-class-component, legacy.api.v4.new, sec-mount):
    when the call returns, also with `sync: false`, the target has the children that it had and the root elements
    of the component, before the anchor or at the end (`Placed`), and no other container has changed; each
    root element shows the current values of the sources that it reads. A declared prop has the value of
    `options.props` unless an effect of the component has assigned it, and a context has the value of
    `options.context`. (`Settled` for the flush of the call: a flush that does not complete throws.) -/
theorem create_dom (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V) (h : createInst c pg o = .ok i)
    (hf : pg.Free) (hs : o.sync = true → Settled i) :
    (∃ before own after, Placed c pg o i.page before own after ∧
      i.view o.target = before.map Node.still ++ i.rendered ++ after.map Node.still) ∧
    (∀ t, t ≠ o.target → i.view t = (pg.docs t).map Node.still) ∧
    (∀ k, c.Keeps k → val i.st.env (.prop k) = (o.props.lookup k).getD default) ∧
    (∀ k, val i.st.env (.ctx k) = (o.context.lookup k).getD default) := by
  obtain ⟨_, h2, _, _, h5, _, h7, _⟩ := createInst_facts h
  have hsync : Synced i := by
    cases hb : o.sync with
    | true => exact h5.synced (hs hb)
    | false =>
      obtain ⟨m, hm, rfl⟩ := createInst_ok h
      simp only [hb, Bool.false_eq_true, ite_false]
      exact (mount_facts .klass c pg o m hm).2.2.2.2.2.2.2.2.2.2
  obtain ⟨b, own, a, hp⟩ := place_spec c pg o i.page h7
  have hv := view_placed i hsync pg o hf b own a (by rw [h2]; exact hp)
  refine ⟨⟨b, own, a, hp, hv.1⟩, hv.2, ?_, ?_⟩
  · intro k hk
    unfold val; rw [createInst_env h _ (unwritten_prop c _ _ k hk)]; rfl
  · intro k
    unfold val; rw [createInst_env h _ (unwritten_ctx c _ _ k)]; rfl

/-- **The call flushes** (legacy.api.create-class-component, legacy.api.v4.new: the initial render is complete
    when the call returns): every effect of the component has run when the call returns, also every
    `onMount` callback and `$effect`. -/
theorem create_effects_ran (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V)
    (h : createInst c pg o = .ok i) (hs : o.sync = true) (j : Nat) (hj : j < (c.effs o.intro).length) :
    j ∈ i.st.trace := by
  obtain ⟨m, hm, rfl⟩ := createInst_ok h
  obtain ⟨_, h2, h3, h4, _, _, _, _, h9, _, _⟩ := mount_facts .klass c pg o m hm
  simp only [hs, ite_true]
  unfold Inst.flush; simp only [h4, ite_true]
  rw [← h2, ← h3] at hj
  cases hu : userAt (m.comp.effs m.intro) j with
  | true =>
    have : m.st.stale j = true := by rw [h9]; exact creation_user_stale _ _ _ j hu
    obtain ⟨A, B, hAB⟩ := flushL_runs _ (m.comp.body m.intro m.thru) 999 m.st j hj this
    show j ∈ (flushL _ _ (999 + 1) m.st).trace
    rw [hAB]; simp
  | false =>
    obtain ⟨T, hT⟩ := flushL_trace_prefix (m.comp.effs m.intro) (m.comp.body m.intro m.thru) rounds m.st
    simp only [hT, List.mem_append]
    left
    rw [h9, creation_trace]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hu]⟩

/-- **Without the flush** (legacy.api.create-class-component-sync): with `sync: false` none of the effects that
    wait for a flush (`onMount` callbacks, `$effect`s, intros) has run when the call returns, and the next
    flush runs each of them. The template has been rendered (`create_dom`), and the entries that ran are those
    before and including it, once each. -/
theorem create_no_sync (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V)
    (h : createInst c pg o = .ok i) (hs : o.sync = false) :
    i.st.trace = List.range (c.tpl + 1) ∧
    ∀ j, c.tpl < j → j < (c.effs o.intro).length → j ∉ i.st.trace ∧ j ∈ i.flush.st.trace := by
  obtain ⟨m, hm, rfl⟩ := createInst_ok h
  obtain ⟨_, h2, h3, h4, _, _, _, _, h9, _, _⟩ := mount_facts .klass c pg o m hm
  simp only [hs, Bool.false_eq_true, ite_false]
  have ht : m.st.trace = List.range (c.tpl + 1) := by
    rw [h9, creation_trace, h2]
    obtain ⟨n, hn⟩ : ∃ n, (c.effs m.intro).length = c.tpl + 1 + n :=
      ⟨(c.effs m.intro).length - (c.tpl + 1), by have := tpl_lt c m.intro; omega⟩
    rw [hn, List.range_add, List.filter_append]
    have e1 : (List.range (c.tpl + 1)).filter (fun i => !userAt (c.effs m.intro) i) = List.range (c.tpl + 1) := by
      rw [List.filter_eq_self]
      intro x hx
      have hx := List.mem_range.mp hx
      by_cases e : x = c.tpl
      · rw [e, userAt_tpl]; rfl
      · rw [userAt_ents, ents_eq, List.getElem?_append_left (by simp [Comp.tpl] at hx e ⊢; omega)]
        have : x < c.pres.length := by simp [Comp.tpl] at hx e; omega
        simp [this, EKind.isUser]
    have e2 : ((List.range n).map (c.tpl + 1 + ·)).filter (fun i => !userAt (c.effs m.intro) i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy := List.mem_range.mp hy
      rw [userAt_after c m.intro _ (by omega) (by omega)]; decide
    rw [e1, e2, List.append_nil]
  refine ⟨ht, fun j hj1 hj2 => ⟨by rw [ht, List.mem_range]; omega, ?_⟩⟩
  rw [← h2, ← h3] at hj2
  have hu : userAt (m.comp.effs m.intro) j = true := userAt_after _ _ j (by rw [h2]; exact hj1) hj2
  have hst : m.st.stale j = true := by rw [h9]; exact creation_user_stale _ _ _ j hu
  obtain ⟨A, B, hAB⟩ := flushL_runs _ (m.comp.body m.intro m.thru) 999 m.st j hj2 hst
  unfold Inst.flush; simp only [h4, ite_true]
  show j ∈ (flushL _ _ (999 + 1) m.st).trace
  rw [hAB]; simp

/-! ## $set of a class instance -/

theorem setFold_fields (i : Inst V) (l : List (String × V)) :
    (l.foldl Inst.setKey i).comp = i.comp ∧ (l.foldl Inst.setKey i).intro = i.intro ∧
    (l.foldl Inst.setKey i).api = i.api ∧ (l.foldl Inst.setKey i).thru = i.thru ∧
    (l.foldl Inst.setKey i).alive = i.alive ∧ (l.foldl Inst.setKey i).page = i.page ∧
    (l.foldl Inst.setKey i).data = i.data ∧ (l.foldl Inst.setKey i).st.trace = i.st.trace ∧
    (l.foldl Inst.setKey i).st.seen = i.st.seen := by
  induction l generalizing i with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons kv l ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (i.setKey kv)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _⟩ := setKey_fields i kv
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
      a8.trans b8, a9.trans b9⟩

theorem setFold_other (k : String) : ∀ (l : List (String × V)) (i : Inst V), k ∉ l.map (·.1) →
    (l.foldl Inst.setKey i).st.env (.prop k) = i.st.env (.prop k) ∧
      (l.foldl Inst.setKey i).st.env (.base k) = i.st.env (.base k)
  | [], _, _ => ⟨rfl, rfl⟩
  | kv :: l, i, h => by
    have h1 : k ≠ kv.1 := fun e => h (by simp [e])
    have h2 : k ∉ l.map (·.1) := fun e => h (by simp only [List.map_cons, List.mem_cons]; exact .inr e)
    obtain ⟨a, b⟩ := setFold_other k l (i.setKey kv) h2
    simp only [List.foldl_cons]
    rw [a, b, (setKey_env i kv k).1, (setKey_env i kv k).2]
    simp [h1]

theorem setFold_env (k : String) (v : V) : ∀ (l : List (String × V)) (i : Inst V), (l.map (·.1)).Nodup →
    (k, v) ∈ l →
    (l.foldl Inst.setKey i).st.env (.base k) = some v ∧
      (l.foldl Inst.setKey i).st.env (.prop k) =
        if i.st.env (.base k) = some v then i.st.env (.prop k) else some v
  | [], _, _, h => absurd h List.not_mem_nil
  | kv :: l, i, hnd, h => by
    simp only [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · subst e
      obtain ⟨a, b⟩ := setFold_other k l (i.setKey (k, v)) hnd.1
      rw [a, b, (setKey_env i (k, v) k).1, (setKey_env i (k, v) k).2]
      by_cases hb : i.st.env (.base k) = some v <;> simp [hb]
    · have hk : k ≠ kv.1 := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(k, v), h, rfl⟩)
      obtain ⟨a, b⟩ := setFold_env k v l (i.setKey kv) hnd.2 h
      rw [a, b, (setKey_env i kv k).1, (setKey_env i kv k).2]
      simp [hk]

/-- **`$set` waits for the flush** (legacy.api.v4.set, legacy.api.create-class-component). Let `i` be a class
    instance. When `$set(next)` returns, no effect has run and the page looks as before. The props object has
    the values of `next`; each prop of `next` has the given value in the component, and the other props are
    unchanged. The hypothesis `hl` is about a prop that the component assigned without a change of the props
    object (sec-props): if `next` then gives the value that the props object already has, nothing changes. It
    holds for every prop of a legacy component that was given in `options.props`
    (`createInst_facts`, `linked_step`). After the next flush, if it completes, every root element shows the
    current values, and a prop that no effect assigns still has the given value. -/
theorem set_class (i : Inst V) (hg : Good i) (hk : i.api = .klass) (next : JObj V)
    (hn : (next.own.map (·.1)).Nodup) :
    ((i.set next).st.trace = i.st.trace ∧ ∀ t, (i.set next).view t = i.view t) ∧
    (∀ k v, (k, v) ∈ next.own → (Linked i k ∨ i.st.env (.base k) ≠ some v) →
      val (i.set next).st.env (.prop k) = v ∧ (i.comp.Keeps k → val (i.set next).flush.st.env (.prop k) = v)) ∧
    (∀ k, k ∉ next.own.map (·.1) → val (i.set next).st.env (.prop k) = val i.st.env (.prop k)) ∧
    (Settled (i.set next).flush → Synced (i.set next).flush) := by
  have e : i.set next = next.own.foldl Inst.setKey i := by unfold Inst.set; rw [hk]
  obtain ⟨f1, f2, _, f4, f5, f6, _, f8, f9⟩ := setFold_fields i next.own
  rw [← e] at f1 f2 f4 f5 f6 f8 f9
  refine ⟨⟨f8, fun t => ?_⟩, ?_, ?_, fun h => ((hg.set next).flush).synced h⟩
  · have hsh : (i.set next).shown = i.shown := by unfold Inst.shown lastSeen; rw [f1, f8, f9]
    unfold Inst.view; rw [f6]
    apply List.map_congr_left
    intro n _
    cases n with
    | other => rfl
    | own => simp only [Inst.look, hsh, f1]
  · intro k v hm hl
    have hv : (i.set next).st.env (.prop k) = some v := by
      rw [e, (setFold_env k v next.own i hn hm).2]
      split
      · rename_i hb
        rcases hl with hl | hl
        · exact hl.trans hb
        · exact absurd hb hl
      · rfl
    refine ⟨by unfold val; rw [hv]; rfl, fun hkeep => ?_⟩
    unfold val
    rw [flush_env _ _ (by rw [f1]; exact unwritten_prop i.comp _ _ k hkeep), hv]; rfl
  · intro k hk'
    unfold val; rw [e, (setFold_other k next.own i hk').1]

/-- **`$set` with a value that the props object already holds** (sec-createclasscomponent step 5.b, legacy.api.v4.set):
    the prop keeps the value that it has in the component, also one of its own; if this is so for every
    property of `next`, the call changes nothing at all. -/
theorem set_same (i : Inst V) (hk : i.api = .klass) (next : JObj V) (hn : (next.own.map (·.1)).Nodup) :
    (∀ k v, (k, v) ∈ next.own → i.st.env (.base k) = some v →
      (i.set next).st.env (.prop k) = i.st.env (.prop k)) ∧
    ((∀ kv ∈ next.own, i.st.env (.base kv.1) = some kv.2) → i.set next = i) := by
  have e : i.set next = next.own.foldl Inst.setKey i := by unfold Inst.set; rw [hk]
  rw [e]
  refine ⟨fun k v hm hb => by rw [(setFold_env k v next.own i hn hm).2, ite_eq_left hb], fun h => ?_⟩
  clear e hn
  generalize next.own = l at h
  induction l with
  | nil => rfl
  | cons kv l ih =>
    rw [List.foldl_cons]
    have : i.setKey kv = i := by unfold Inst.setKey; rw [ite_eq_left (h kv List.mem_cons_self)]
    rw [this]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The class instances that a program can have: what `createClassComponent` returns, and then any operations. -/
theorem reachable {c : Comp V} {pg : Page V} {o : Opts V} {i0 : Inst V} (h : createInst c pg o = .ok i0)
    (ops : List (Op V)) : Good (ops.foldl Inst.step i0) ∧ (ops.foldl Inst.step i0).comp = c ∧
      (ops.foldl Inst.step i0).api = .klass ∧
      ∀ k, k ∈ c.through → k ∈ o.props.map (·.1) → Linked (ops.foldl Inst.step i0) k := by
  obtain ⟨h1, h2, _, _, h5, _, _, h8, h9⟩ := createInst_facts h
  have := fold_keeps (fun x : Inst V => (Good x ∧ x.comp = c ∧ x.api = .klass) ∧ x.thru = i0.thru ∧
      ∀ k, i0.thru k = true → Linked x k) Inst.step (fun x op hx => by
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hx
    refine ⟨⟨a1.step op, ?_⟩, ?_, fun k hk => (linked_step x k (by rw [a4]; exact hk) (a5 k hk) op).1⟩
    · rw [← a2, ← a3]
      cases op with
      | flush => obtain ⟨b1, _, b3, _⟩ := flush_fields x; exact ⟨b1, b3⟩
      | assign k v => obtain ⟨b1, _, b3, _⟩ := assign_fields x k v; exact ⟨b1, b3⟩
      | set next =>
        have e : x.set next = next.own.foldl Inst.setKey x := by unfold Inst.set; rw [a3]
        obtain ⟨b1, _, b3, _⟩ := setFold_fields x next.own
        show (x.set next).comp = _ ∧ (x.set next).api = _
        rw [e]; exact ⟨b1, b3⟩
      | destroy =>
        show x.destroy.comp = _ ∧ x.destroy.api = _
        unfold Inst.destroy; split <;> exact ⟨rfl, rfl⟩
    · cases op with
      | flush => exact (flush_fields x).2.2.2.1.trans a4
      | assign k v => exact (assign_fields x k v).2.2.2.1.trans a4
      | set next =>
        have e : x.set next = next.own.foldl Inst.setKey x := by unfold Inst.set; rw [a3]
        show (x.set next).thru = _
        rw [e]; exact (setFold_fields x next.own).2.2.2.1.trans a4
      | destroy => show x.destroy.thru = _; unfold Inst.destroy; split <;> exact a4)
    ops i0 ⟨⟨h5, h2, h1⟩, rfl, h9⟩
  exact ⟨this.1.1, this.1.2.1, this.1.2.2, fun k hk hp => this.2.2 k ((h8 k).mpr ⟨hk, hp⟩)⟩

/-- **`$set` updates the given props** (legacy.api.v4.set): at any time, for a prop that was given in
    `options.props` and whose assignments reach the props object (every prop of a legacy component, every
    `$bindable` prop in runes mode), `$set` gives it the new value, whatever ran before; the DOM shows it
    after the next flush (`set_class`). -/
theorem set_given {c : Comp V} {pg : Page V} {o : Opts V} {i0 : Inst V} (h : createInst c pg o = .ok i0)
    (ops : List (Op V)) (next : JObj V) (hn : (next.own.map (·.1)).Nodup) (k : String) (v : V)
    (hm : (k, v) ∈ next.own) (hk : k ∈ c.through) (hp : k ∈ o.props.map (·.1)) :
    val ((ops.foldl Inst.step i0).set next).st.env (.prop k) = v ∧
      (c.Keeps k → val ((ops.foldl Inst.step i0).set next).flush.st.env (.prop k) = v) := by
  obtain ⟨hg, hc, ha, hl⟩ := reachable h ops
  have := (set_class _ hg ha next hn).2.1 k v hm (.inl (hl k hk hp))
  rw [hc] at this; exact this

/-! ## Accessors -/

/-- **Accessors** (legacy.api.v4.accessors, legacy.accessors.option). A component compiled with
    `compatibility.componentApi: 4` has them in either mode, whatever the `accessors` option is: the
    object has each declared prop `k`, the getter returns the current value of the prop in the component, and
    after an assignment, before anything else happens, the effects have run, the prop has the value (unless an
    effect assigned it), the other props that no effect assigns are as before, and the root elements show the
    current values. (`hs`: the flush of the setter completes.) -/
theorem accessors (i : Inst V) (hg : Good i) (c : Comp V) (acc : Bool) (hc : i.comp = c.compile true acc)
    (k : String) (hk : k ∈ c.props) :
    i.has k = true ∧ i.get k = val i.st.env (.prop k) ∧
    ∀ v, (Settled (i.assign k v) → Synced (i.assign k v)) ∧
      (c.Keeps k → (i.assign k v).get k = v) ∧
      (∀ j, j ≠ k → c.Keeps j → val (i.assign k v).st.env (.prop j) = val i.st.env (.prop j)) := by
  have hacc : i.acc k = true := by
    unfold Inst.acc; rw [hc]; simp [Comp.compile, hk]
  have hkeep : ∀ j, c.Keeps j → i.comp.Keeps j := fun j h => by rw [hc]; exact h
  refine ⟨by simp [Inst.has, hacc], by simp [Inst.get, hacc], fun v => ⟨(hg.assign k v).synced, ?_, ?_⟩⟩
  · intro h
    have hacc' : (i.assign k v).acc k = true := by
      unfold Inst.acc; rw [(assign_fields i k v).1]; exact hacc
    unfold Inst.get; rw [ite_eq_left hacc']
    unfold val Inst.assign; rw [ite_eq_left hacc]
    rw [write_flush_env _ _ _ (unwritten_prop i.comp _ _ k (hkeep k h)), write_asg_env i k v _ (by simp)]
    simp
  · intro j hj h
    unfold val Inst.assign; rw [ite_eq_left hacc]
    rw [write_flush_env _ _ _ (unwritten_prop i.comp _ _ j (hkeep j h)), write_asg_env i k v _ (by simp)]
    simp [hj]

/-- Without the option, the object of a runes component has no accessors, and an assignment changes neither
    the component nor the DOM (legacy.accessors.runes). -/
theorem no_accessors (i : Inst V) (c : Comp V) (acc : Bool) (hc : i.comp = c.compile false acc)
    (hr : c.runes = true) (k : String) (v : V) : (i.assign k v).st = i.st ∧ (i.assign k v).page = i.page := by
  have : i.acc k = false := by unfold Inst.acc; rw [hc]; simp [Comp.compile, hr]
  unfold Inst.assign; rw [this]; exact ⟨rfl, rfl⟩

/-! ## $destroy -/

/-- **`$destroy`** (legacy.api.v4.destroy, legacy.api.create-class-component, sec-unmount). It removes the nodes
    of the instance, and only them: the page has the nodes that were there before the instance and its
    markup. The functions returned by the `onMount` callbacks that have run are called. Afterwards no operation
    runs an effect, changes the page or calls such a function again. -/
theorem destroy_spec (c : Comp V) (pg : Page V) (o : Opts V) (i : Inst V) (ha : i.alive = true)
    (before own after : List (Node V)) (hf : pg.Free)
    (h : Placed c pg o i.page before own after) :
    i.destroy.page.docs o.target = before ++ after ∧
    (∀ t, t ≠ o.target → i.destroy.page.docs t = pg.docs t) ∧
    i.destroy.page.Free ∧ i.destroy.downs = i.downs ++ i.toCall ∧
    ∀ ops : List (Op V), (ops.foldl Inst.step i.destroy).page = i.destroy.page ∧
      (ops.foldl Inst.step i.destroy).st.trace = i.st.trace ∧
      (ops.foldl Inst.step i.destroy).downs = i.destroy.downs := by
  have hba : (∀ n ∈ before, n.isOwn = false) ∧ (∀ n ∈ after, n.isOwn = false) := by
    cases hh : o.hydrate with
    | true =>
      obtain ⟨h1, h2, _⟩ := h.hydrated hh
      subst h1; subst h2; simp
    | false =>
      have := (h.mounted hh).1
      exact ⟨fun n hn => hf o.target n (by rw [this]; simp [hn]),
        fun n hn => hf o.target n (by rw [this]; simp [hn])⟩
  have hown : own.filter (fun n => !n.isOwn) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    obtain ⟨id, e⟩ := h.isOwn.2 j hj
    rw [e]; simp [Node.isOwn]
  have hid : ∀ l : List (Node V), (∀ n ∈ l, n.isOwn = false) → l.filter (fun n => !n.isOwn) = l := by
    intro l hl; rw [List.filter_eq_self]; intro n hn; simp [hl n hn]
  have hd : i.destroy = { i with
      alive := false
      downs := i.downs ++ i.toCall
      page := { i.page with docs := fun t => (i.page.docs t).filter fun n => !n.isOwn } } := by
    unfold Inst.destroy; rw [ite_eq_left ha]
  refine ⟨?_, ?_, ?_, by rw [hd], ?_⟩
  · rw [hd]; simp only [h.target, List.filter_append, hown, hid _ hba.1, hid _ hba.2, List.append_nil]
  · intro t ht; rw [hd]; simp only [h.others t ht]; exact hid _ (hf t)
  · intro t n hn; rw [hd] at hn; simpa using (List.mem_filter.mp hn).2
  · intro ops
    have hP : ∀ x : Inst V, x.alive = false → ∀ op, (x.step op).alive = false ∧ (x.step op).page = x.page ∧
        (x.step op).st.trace = x.st.trace ∧ (x.step op).downs = x.downs := by
      have hfl : ∀ x : Inst V, x.alive = false → x.flush = x := by
        intro x hx; unfold Inst.flush; simp [hx]
      have has : ∀ x : Inst V, x.alive = false → ∀ k v, (x.assign k v).alive = false ∧
          (x.assign k v).page = x.page ∧ (x.assign k v).st.trace = x.st.trace ∧ (x.assign k v).downs = x.downs := by
        intro x hx k v
        unfold Inst.assign; split
        · rw [hfl (x.write (asgWrites x.thru (.prop k, v))) hx]
          exact ⟨hx, rfl, (write_seen x _).1, rfl⟩
        · exact ⟨hx, rfl, rfl, rfl⟩
      intro x hx op
      cases op with
      | flush => rw [show x.step .flush = x from hfl x hx]; exact ⟨hx, rfl, rfl, rfl⟩
      | assign k v => exact has x hx k v
      | set next =>
        show (x.set next).alive = false ∧ (x.set next).page = x.page ∧
          (x.set next).st.trace = x.st.trace ∧ (x.set next).downs = x.downs
        unfold Inst.set; split
        · refine fold_keeps (fun y : Inst V => y.alive = false ∧ y.page = x.page ∧ y.st.trace = x.st.trace ∧
            y.downs = x.downs) _ (fun y kv hy => ?_) _ x ⟨hx, rfl, rfl, rfl⟩
          obtain ⟨_, _, _, _, b5, b6, _, b8, _, b10⟩ := setKey_fields y kv
          exact ⟨b5.trans hy.1, b6.trans hy.2.1, b8.trans hy.2.2.1, b10.trans hy.2.2.2⟩
        · refine fold_keeps (fun y : Inst V => y.alive = false ∧ y.page = x.page ∧ y.st.trace = x.st.trace ∧
            y.downs = x.downs) _ (fun y k hy => ?_) _ x ⟨hx, rfl, rfl, rfl⟩
          split
          · obtain ⟨a1, a2, a3, a4⟩ := has y hy.1 k (next.get k)
            exact ⟨a1, a2.trans hy.2.1, a3.trans hy.2.2.1, a4.trans hy.2.2.2⟩
          · exact hy
      | destroy =>
        have : x.step .destroy = x := by show x.destroy = x; unfold Inst.destroy; simp [hx]
        rw [this]; exact ⟨hx, rfl, rfl, rfl⟩
    have hd1 : i.destroy.alive = false := by rw [hd]
    have hd2 : i.destroy.st.trace = i.st.trace := by rw [hd]
    have := fold_keeps (fun y : Inst V => y.alive = false ∧ y.page = i.destroy.page ∧
        y.st.trace = i.st.trace ∧ y.downs = i.destroy.downs) Inst.step (fun y op hy => by
      obtain ⟨a1, a2, a3, a4⟩ := hP y hy.1 op
      exact ⟨a1, a2.trans hy.2.1, a3.trans hy.2.2.1, a4.trans hy.2.2.2⟩) ops i.destroy ⟨hd1, rfl, hd2, rfl⟩
    exact this.2

/-- Before `$destroy` no operation moves a node or unmounts the instance. -/
theorem step_keeps (i : Inst V) (op : Op V) (h : op ≠ .destroy) :
    (i.step op).alive = i.alive ∧ (i.step op).page = i.page ∧ (i.step op).downs = i.downs := by
  cases op with
  | flush => obtain ⟨_, _, _, _, a, b, _, c⟩ := flush_fields i; exact ⟨a, b, c⟩
  | assign k v => obtain ⟨_, _, _, _, a, b, c⟩ := assign_fields i k v; exact ⟨a, b, c⟩
  | set next =>
    show (i.set next).alive = i.alive ∧ (i.set next).page = i.page ∧ (i.set next).downs = i.downs
    unfold Inst.set; split
    · refine fold_keeps (fun x : Inst V => x.alive = i.alive ∧ x.page = i.page ∧ x.downs = i.downs) _
        (fun x kv hx => ?_) _ i ⟨rfl, rfl, rfl⟩
      obtain ⟨_, _, _, _, a, b, _, _, _, c⟩ := setKey_fields x kv
      exact ⟨a.trans hx.1, b.trans hx.2.1, c.trans hx.2.2⟩
    · refine fold_keeps (fun x : Inst V => x.alive = i.alive ∧ x.page = i.page ∧ x.downs = i.downs) _
        (fun x k hx => ?_) _ i ⟨rfl, rfl, rfl⟩
      split
      · obtain ⟨_, _, _, _, a, b, c⟩ := assign_fields x k (next.get k)
        exact ⟨a.trans hx.1, b.trans hx.2.1, c.trans hx.2.2⟩
      · exact hx
  | destroy => exact absurd rfl h

/-- **`$destroy` of an instance of `createClassComponent`** (legacy.api.v4.destroy) after any flushes, assignments and
    calls of `$set`: the target has again the children that it had when the instance was mounted without
    hydration, and is empty after hydration, which has taken it over; no other container has changed; and the
    functions returned by the `onMount` callbacks that have run are called, once. The hypotheses of
    `destroy_spec` hold. -/
theorem destroy_created {c : Comp V} {pg : Page V} {o : Opts V} {i0 : Inst V} (h : createInst c pg o = .ok i0)
    (hf : pg.Free) (ops : List (Op V)) (hops : ∀ op ∈ ops, op ≠ .destroy) :
    let i := ops.foldl Inst.step i0
    i.alive = true ∧ (∃ before own after, Placed c pg o i.page before own after) ∧
      i.destroy.page.docs o.target = (if o.hydrate then [] else pg.docs o.target) ∧
      (∀ t, t ≠ o.target → i.destroy.page.docs t = pg.docs t) ∧ i.destroy.downs = i.toCall := by
  intro i
  obtain ⟨_, _, _, h4, _, _, h7, _, _⟩ := createInst_facts h
  have hd : i0.downs = [] := by
    obtain ⟨m, hm, rfl⟩ := createInst_ok h
    have := (mount_facts .klass c pg o m hm).2.2.2.2.1
    split
    · rw [(flush_fields m).2.2.2.2.2.2.2]; exact this
    · exact this
  have hi : i.alive = true ∧ i.page = i0.page ∧ i.downs = [] := by
    have : ∀ (l : List (Op V)), (∀ op ∈ l, op ≠ .destroy) → ∀ x : Inst V,
        (l.foldl Inst.step x).alive = x.alive ∧ (l.foldl Inst.step x).page = x.page ∧
          (l.foldl Inst.step x).downs = x.downs := by
      intro l; induction l with
      | nil => intro _ x; exact ⟨rfl, rfl, rfl⟩
      | cons op l ih =>
        intro hl x
        obtain ⟨a, b, c⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (x.step op)
        obtain ⟨a', b', c'⟩ := step_keeps x op (hl op List.mem_cons_self)
        exact ⟨a.trans a', b.trans b', c.trans c'⟩
    obtain ⟨a, b, c⟩ := this ops hops i0
    exact ⟨a.trans h4, b, c.trans hd⟩
  obtain ⟨before, own, after, hp⟩ := place_spec c pg o i0.page h7
  rw [← hi.2.1] at hp
  obtain ⟨d1, d2, _, d4, _⟩ := destroy_spec c pg o i hi.1 before own after hf hp
  refine ⟨hi.1, ⟨before, own, after, hp⟩, ?_, d2, by rw [d4, hi.2.2, List.nil_append]⟩
  rw [d1]
  cases hh : o.hydrate with
  | true => obtain ⟨rfl, rfl, _⟩ := hp.hydrated hh; rfl
  | false => exact (hp.mounted hh).1.symm

/-! ## $set of the object returned by mount -/

/-- The state of `$set(next)` after some of its keys. -/
def setKeys (i : Inst V) (next : JObj V) (ks : List String) : Inst V :=
  ks.foldl (fun i k => if i.has k then i.assign k (next.get k) else i) i

theorem setKeys_fields (i : Inst V) (next : JObj V) (ks : List String) :
    (setKeys i next ks).comp = i.comp ∧ (setKeys i next ks).intro = i.intro ∧
      (setKeys i next ks).thru = i.thru ∧ (setKeys i next ks).api = i.api := by
  refine fold_keeps (fun y : Inst V => y.comp = i.comp ∧ y.intro = i.intro ∧ y.thru = i.thru ∧ y.api = i.api) _
    (fun y k hy => ?_) ks i ⟨rfl, rfl, rfl, rfl⟩
  split
  · obtain ⟨a, b, c, d, _⟩ := assign_fields y k (next.get k)
    exact ⟨a.trans hy.1, b.trans hy.2.1, d.trans hy.2.2.1, c.trans hy.2.2.2⟩
  · exact hy

theorem assign_data (i : Inst V) (k j : String) (v : V) :
    (i.assign k v).data j = if i.acc k = false ∧ j = k then some v else i.data j := by
  unfold Inst.assign
  cases h : i.acc k
  · simp
  · simp only [ite_true]
    rw [(flush_fields _).2.2.2.2.2.2.1]; simp [Inst.write]

/-- Which keys the object has does not change during `$set`. -/
theorem setKeys_has (i : Inst V) (next : JObj V) (ks : List String) (k : String) :
    (setKeys i next ks).has k = i.has k := by
  refine fold_keeps (fun y : Inst V => (y.comp = i.comp ∧ y.api = i.api) ∧ y.has k = i.has k) _ (fun y j hy => ?_)
    ks i ⟨⟨rfl, rfl⟩, rfl⟩ |>.2
  split
  · rename_i hj
    obtain ⟨a, _, b, _⟩ := assign_fields y j (next.get j)
    refine ⟨⟨a.trans hy.1.1, b.trans hy.1.2⟩, ?_⟩
    rw [← hy.2]
    have hm : methods (y.assign j (next.get j)) = methods y := by unfold methods; rw [a, b]
    have hac : ∀ m, (y.assign j (next.get j)).acc m = y.acc m := fun m => by unfold Inst.acc; rw [a]
    unfold Inst.has; rw [hm, hac, assign_data]
    split
    · rename_i h
      obtain ⟨h1, rfl⟩ := h
      unfold Inst.has at hj
      rw [h1] at hj ⊢
      cases hd : (y.data k).isSome
      · simpa [hd] using hj
      · simp
    · rfl
  · exact hy

theorem forIn_nodup (o : JObj V) (h : (o.own.map (·.1)).Nodup) (hp : ∀ l ∈ o.proto, (l.map (·.1)).Nodup) :
    o.forIn.Nodup := by
  unfold JObj.forIn
  generalize o.own.map (·.1) = ks at h
  generalize o.proto = p at hp
  induction p generalizing ks with
  | nil => exact h
  | cons l p ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun l hl => hp l (List.mem_cons_of_mem _ hl))
    rw [List.nodup_append]
    refine ⟨h, (hp l List.mem_cons_self).filter _, ?_⟩
    rintro a ha b hb rfl
    simpa [ha] using (List.mem_filter.mp hb).2

/-- The keys of `for`-`in` are the own and the inherited ones. -/
theorem forIn_mem (o : JObj V) (k : String) : k ∈ o.forIn ↔ ∃ l ∈ o.own :: o.proto, k ∈ l.map (·.1) := by
  unfold JObj.forIn
  have : ∀ (p : List (List (String × V))) (ks : List String),
      k ∈ p.foldl (fun ks l => ks ++ (l.map (·.1)).filter (fun k => !decide (k ∈ ks))) ks ↔
        k ∈ ks ∨ ∃ l ∈ p, k ∈ l.map (·.1) := by
    intro p; induction p with
    | nil => simp
    | cons l p ih =>
      intro ks
      rw [List.foldl_cons, ih, List.mem_append, List.mem_filter]
      by_cases hk : k ∈ ks <;> simp [hk]
  rw [this]; simp

/-- **`$set` of the object returned by `mount`** (legacy.api.v4.mount). For each key `k` of `for`-`in` of `next`,
    own or inherited, `A` are the keys before it. If `k` is a property of the object: for a declared prop, the
    assignment by its accessor has run the effects, so that the root elements show the current values before the
    next key is assigned, and the prop has the given value after the whole call, if no effect assigns it; for
    another property (an export), the property has the value and neither the props nor the DOM change. If `k`
    is not a property of the object it is ignored, and it is not one afterwards. -/
theorem set_mounted (i : Inst V) (hg : Good i) (hm : i.api = .mounted) (hacc : i.comp.accessors = true)
    (next : JObj V) (hnd : next.forIn.Nodup)
    (A B : List String) (k : String) (hsplit : next.forIn = A ++ k :: B) :
    i.set next = setKeys (setKeys i next (A ++ [k])) next B ∧
    (k ∈ i.comp.props →
      (Settled (setKeys i next (A ++ [k])) → Synced (setKeys i next (A ++ [k]))) ∧
      (i.comp.Keeps k → val (setKeys i next (A ++ [k])).st.env (.prop k) = next.get k ∧
        (i.set next).get k = next.get k)) ∧
    (k ∉ i.comp.props → i.has k = true → (i.set next).get k = next.get k ∧
      (setKeys i next (A ++ [k])).st = (setKeys i next A).st) ∧
    (i.has k = false → setKeys i next (A ++ [k]) = setKeys i next A ∧ (i.set next).has k = false) := by
  have hset : i.set next = setKeys i next next.forIn := by unfold Inst.set setKeys; rw [hm]
  have hsteps : i.set next = setKeys (setKeys i next (A ++ [k])) next B := by
    rw [hset, hsplit]; unfold setKeys; simp [List.foldl_append]
  have hone : setKeys i next (A ++ [k]) = (if (setKeys i next A).has k then
      (setKeys i next A).assign k (next.get k) else setKeys i next A) := by
    unfold setKeys; simp [List.foldl_append]
  have hB : k ∉ B := by
    rw [hsplit, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  have hgA : ∀ ks, Good (setKeys i next ks) := by
    intro ks
    refine fold_keeps Good _ (fun i k h => ?_) _ _ hg
    split
    · exact h.assign _ _
    · exact h
  obtain ⟨a1, a2, a3, a4⟩ := setKeys_fields i next A
  obtain ⟨b1, b2, b3, b4⟩ := setKeys_fields i next (A ++ [k])
  refine ⟨hsteps, ?_, ?_, ?_⟩
  · intro hk
    have hac : ∀ x : Inst V, x.comp = i.comp → x.acc k = true := by
      intro x hx; unfold Inst.acc; rw [hx, hacc]; simp [hk]
    have hh : (setKeys i next A).has k = true := by unfold Inst.has; rw [hac _ a1]; rfl
    refine ⟨(hgA _).synced, fun hkeep => ?_⟩
    have hv : (setKeys i next (A ++ [k])).st.env (.prop k) = some (next.get k) := by
      rw [hone, ite_eq_left hh]
      unfold Inst.assign; rw [ite_eq_left (hac _ a1)]
      rw [write_flush_env _ _ _ (unwritten_prop _ _ _ k (by show (setKeys i next A).comp.Keeps k; rw [a1]; exact hkeep)),
        write_asg_env _ k _ _ (by simp)]
      simp
    refine ⟨by unfold val; rw [hv]; rfl, ?_⟩
    have hrest : ∀ (B : List String) (x : Inst V), x.comp = i.comp → k ∉ B →
        x.st.env (.prop k) = some (next.get k) → (setKeys x next B).st.env (.prop k) = some (next.get k) := by
      intro B; induction B with
      | nil => intro x _ _ h; exact h
      | cons j B ih =>
        intro x hx hkB h
        have hj : k ≠ j := fun e => hkB (e ▸ List.mem_cons_self)
        show (setKeys (if x.has j then x.assign j (next.get j) else x) next B).st.env _ = _
        apply ih _ _ (fun h => hkB (List.mem_cons_of_mem _ h))
        · split
          · unfold Inst.assign; split
            · rw [write_flush_env _ _ _ (unwritten_prop _ _ _ k (by show x.comp.Keeps k; rw [hx]; exact hkeep)),
                write_asg_env _ j _ _ (by simp)]
              simp [hj, h]
            · exact h
          · exact h
        · split
          · rw [(assign_fields x j _).1, hx]
          · exact hx
    have hfin := hrest B _ b1 hB hv
    have hc := (setKeys_fields (setKeys i next (A ++ [k])) next B).1
    rw [hsteps]; unfold Inst.get
    rw [ite_eq_left (hac _ (hc.trans b1))]; unfold val; rw [hfin]; rfl
  · intro hk hhas
    have hac : ∀ x : Inst V, x.comp = i.comp → x.acc k = false := by
      intro x hx; unfold Inst.acc; rw [hx]; simp [hk]
    have hh : (setKeys i next A).has k = true := by rw [setKeys_has]; exact hhas
    have hone' : setKeys i next (A ++ [k]) = (setKeys i next A).assign k (next.get k) := by
      rw [hone, ite_eq_left hh]
    have hdata : (setKeys i next (A ++ [k])).data k = some (next.get k) := by
      rw [hone', assign_data]; simp [hac _ a1]
    have hrest : ∀ (B : List String) (x : Inst V), k ∉ B → x.data k = some (next.get k) →
        (setKeys x next B).data k = some (next.get k) := by
      intro B; induction B with
      | nil => intro x _ h; exact h
      | cons j B ih =>
        intro x hkB h
        have hj : k ≠ j := fun e => hkB (e ▸ List.mem_cons_self)
        show (setKeys (if x.has j then x.assign j (next.get j) else x) next B).data _ = _
        apply ih _ (fun h => hkB (List.mem_cons_of_mem _ h))
        split
        · rw [assign_data]; simp [hj, h]
        · exact h
    refine ⟨?_, ?_⟩
    · have hc := (setKeys_fields (setKeys i next (A ++ [k])) next B).1
      rw [hsteps]; unfold Inst.get
      rw [hac _ (hc.trans b1), hrest B _ hB hdata]; rfl
    · rw [hone']; unfold Inst.assign; rw [hac _ a1]; rfl
  · intro hno
    have hh : (setKeys i next A).has k = false := by rw [setKeys_has]; exact hno
    refine ⟨by rw [hone, hh]; rfl, ?_⟩
    rw [hset, setKeys_has]; exact hno

/-- **The methods of the object** (legacy.api.v4.mount): with `compatibility.componentApi: 4` the object returned by
    `mount` has `$set` and `$on`, its exports, and each declared prop; without the option and without
    accessors it has only the exports (and what every object inherits). -/
theorem mounted_has (hydrate : Bool) (c : Comp V) (api4 acc : Bool) (pg : Page V) (o : OObj V) (i : Inst V)
    (h : mountComponent hydrate (c.compile api4 acc) pg o = .ok i) :
    i.api = .mounted ∧ Good i ∧ i.comp = c.compile api4 acc ∧
    (api4 = true → i.comp.accessors = true ∧ i.has "$set" = true ∧ i.has "$on" = true ∧
      ∀ k ∈ c.props, i.has k = true) ∧
    (∀ k v, c.exports.lookup k = some v → i.has k = true ∧ (k ∉ c.props → i.get k = v)) ∧
    (api4 = false → c.exports.lookup "$set" = none → "$set" ∉ c.props → i.has "$set" = false) := by
  unfold mountComponent at h
  split at h
  · rename_i opts _
    obtain ⟨h1, h2, _, _, _, h6, _, _, _, h10, _⟩ := mount_facts .mounted _ pg _ i h
    refine ⟨h1, h10, h2, ?_, ?_, ?_⟩
    · intro ha
      refine ⟨by rw [h2]; simp [Comp.compile, ha], ?_, ?_, ?_⟩
      · simp [Inst.has, methods, h1, h2, Comp.compile, ha]
      · simp [Inst.has, methods, h1, h2, Comp.compile, ha]
      · intro k hk; simp [Inst.has, Inst.acc, h2, Comp.compile, ha, hk]
    · intro k v hv
      refine ⟨by simp [Inst.has, h6, Comp.compile, hv], fun hk => ?_⟩
      simp [Inst.get, Inst.acc, h2, h6, Comp.compile, hv, hk]
    · intro ha he hp
      simp [Inst.has, Inst.acc, methods, h1, h2, h6, Comp.compile, ha, he, hp]
  · cases h

/-! ## The constructors -/

theorem lookup_filter_keep (b : OObj V) (k : String) (h : b.lookup k = none) : ∀ a : OObj V,
    (a.filter (fun p => (b.lookup p.1).isNone)).lookup k = a.lookup k
  | [] => rfl
  | p :: a => by
    by_cases e : k = p.1
    · subst e; simp [h, List.lookup]
    · have hb : (k == p.1) = false := by simpa using e
      by_cases hp : (b.lookup p.1).isNone = true
      · rw [List.filter_cons, ite_eq_left hp, List.lookup, List.lookup, hb]
        exact lookup_filter_keep b k h a
      · rw [List.filter_cons, ite_eq_right hp, lookup_filter_keep b k h a, List.lookup, hb]

theorem lookup_filter_drop (b : OObj V) (k : String) (x : OVal V) (h : b.lookup k = some x) : ∀ a : OObj V,
    (a.filter (fun p => (b.lookup p.1).isNone)).lookup k = none
  | [] => rfl
  | p :: a => by
    by_cases hp : (b.lookup p.1).isNone = true
    · have e : k ≠ p.1 := by intro e; rw [← e, h] at hp; simp at hp
      have hb : (k == p.1) = false := by simpa using e
      rw [List.filter_cons, ite_eq_left hp, List.lookup, hb]
      exact lookup_filter_drop b k x h a
    · rw [List.filter_cons, ite_eq_right hp]
      exact lookup_filter_drop b k x h a

/-- A property of `{ ...a, ...b }` is that of `b`, or else that of `a` (ECMA-262). -/
theorem spread_lookup (a b : OObj V) (k : String) : (spread a b).lookup k = ((b.lookup k).or (a.lookup k)) := by
  unfold spread
  rw [List.lookup_append]
  cases h : b.lookup k with
  | none => rw [lookup_filter_keep b k h]; simp
  | some x => rw [lookup_filter_drop b k x h]; simp

theorem readOpts_congr (a b : OObj V) (h : ∀ k, k ≠ "component" → a.lookup k = b.lookup k) :
    readOpts a = readOpts b := by
  unfold readOpts
  rw [h "target" (by decide), h "anchor" (by decide), h "props" (by decide), h "context" (by decide),
    h "intro" (by decide), h "hydrate" (by decide), h "recover" (by decide), h "sync" (by decide)]

/-- The object of options of `createClassComponent` for the component `c` and the Svelte 4 options `o`: it
    has `c` as its `component` and otherwise the properties of `o`, in any order. -/
structure WithComponent (c : Comp V) (o o' : OObj V) : Prop where
  component : o'.lookup "component" = some (.comp c)
  options : ∀ k, k ≠ "component" → o'.lookup k = o.lookup k

/-- **`asClassComponent`** (legacy.api.as-class-component): calling the constructor with Svelte 4 options (which have
    no `component`) is calling `createClassComponent` with an object that has these options and the
    component, on every page. -/
theorem as_class_eq (c : Comp V) (pg : Page V) (o o' : OObj V) (ho : o.lookup "component" = none)
    (h : WithComponent c o o') : asClassComponent c pg o = createClassComponent pg o' := by
  unfold asClassComponent createClassComponent
  have e1 : (spread [("component", .comp c)] o).lookup "component" = some (.comp c) := by
    rw [spread_lookup, ho]; rfl
  have e2 : readOpts (spread [("component", .comp c)] o) = readOpts o' := by
    apply readOpts_congr
    intro k hk
    have : (k == "component") = false := by simpa using hk
    rw [spread_lookup, h.options k hk]
    simp [List.lookup, this]
  rw [e1, e2, h.component]

/-- **`new C(options)`** (legacy.api.v4.new): for a component compiled with `compatibility.componentApi: 4` it is
    the call of `createClassComponent` with an object that has the options and the component, on every
    page. Without the option `new` is not supported. -/
theorem new_eq (c : Comp V) (api4 acc : Bool) (pg : Page V) (o o' : OObj V)
    (ho : o.lookup "component" = none) (h : WithComponent (c.compile api4 acc) o o') :
    newComponent (c.compile api4 acc) pg o = if api4 then createClassComponent pg o' else .error "new" := by
  unfold newComponent
  cases api4
  · rfl
  · exact as_class_eq (c.compile true acc) pg o o' ho h

/-- **The options** (legacy.api.v4.new, legacy.api.as-class-component, sec-createclasscomponent step 2): what
    `new C(options)` and `new (asClassComponent(C))(options)` return, from the properties of `options`. With
    `create_dom` and `create_effects_ran` this says where the nodes are, what they show, and that the
    effects have run; `intro` decides whether the `in:` directives play, and `hydrate` and `recover` which
    nodes are used (`Placed`). -/
theorem new_options (c : Comp V) (acc : Bool) (pg : Page V) (o : OObj V) (i : Inst V)
    (ho : o.lookup "component" = none)
    (h : newComponent (c.compile true acc) pg o = .ok i ∨ asClassComponent (c.compile true acc) pg o = .ok i) :
    ∃ opts, createInst (c.compile true acc) pg opts = .ok i ∧
      o.lookup "target" = some (.container opts.target) ∧
      (∀ a, opts.anchor = some a ↔ o.lookup "anchor" = some (.node a)) ∧
      (∀ l, o.lookup "props" = some (.obj l) → opts.props = l) ∧
      (∀ l, o.lookup "context" = some (.obj l) → opts.context = l) ∧
      (opts.intro = true ↔ o.lookup "intro" = some (.bool true)) ∧
      (opts.hydrate = true ↔ o.lookup "hydrate" = some (.bool true)) ∧
      (opts.recover = false ↔ o.lookup "recover" = some (.bool false)) ∧
      (opts.sync = false ↔ o.lookup "sync" = some (.bool false)) := by
  have hw : WithComponent (c.compile true acc) o (("component", .comp (c.compile true acc)) :: o) :=
    ⟨rfl, fun k hk => by have : (k == "component") = false := by simpa using hk
                         simp [List.lookup, this]⟩
  have h' : createClassComponent pg (("component", .comp (c.compile true acc)) :: o) = .ok i := by
    rcases h with h | h
    · rw [new_eq c true acc pg o _ ho hw] at h; exact h
    · rw [as_class_eq _ pg o _ ho hw] at h; exact h
  unfold createClassComponent at h'
  rw [hw.component, readOpts_congr _ o hw.options] at h'
  cases hr : readOpts o with
  | none => rw [hr] at h'; cases h'
  | some opts =>
    rw [hr] at h'
    refine ⟨opts, h', ?_⟩
    unfold readOpts at hr
    split at hr
    · rename_i t ht
      have hr := (Option.some.inj hr).symm
      subst hr
      refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; simp only []; split
        · rename_i b hb; rw [hb]; simp
        · rename_i hb; simp only [reduceCtorEq, false_iff]; exact hb a
      · intro l hl; simp only [hl]
      · intro l hl; simp only [hl]
      · simp only []; split
        · rename_i b hb; rw [hb]; simp
        · rename_i hb; simp only [Bool.false_eq_true, false_iff]; exact hb true
      · simp only []; split
        · rename_i b hb; rw [hb]; simp
        · rename_i hb; simp only [Bool.false_eq_true, false_iff]; exact hb true
      · simp only []; split
        · rename_i b hb; rw [hb]; simp
        · rename_i hb; simp only [Bool.true_eq_false, false_iff]; exact hb false
      · simp only []; split
        · rename_i b hb; rw [hb]; simp
        · rename_i hb; simp only [Bool.true_eq_false, false_iff]; exact hb false
    · cases hr

/-- Intros (sec-mount): the effect of the `n`-th `in:` directive exists, right after the template, exactly
    when `intro` is true. -/
theorem intros_iff (c : Comp V) (intro : Bool) (n : Nat) (hn : n < c.intros.length) :
    ((c.ents intro)[c.tpl + 1 + n]?.map (·.2.label) = some c.intros[n] ∧ intro = true) ∨
      (intro = false ∧ (c.ents intro).length = c.tpl + 1 + c.users.length) := by
  cases intro
  · right; simp [ents_eq, Comp.after, Comp.tpl]; omega
  · left
    refine ⟨?_, rfl⟩
    rw [ents_eq, List.getElem?_append_right (by simp [Comp.tpl]; omega)]
    have : c.tpl + 1 + n - (c.pres.map (fun e => (EKind.render, e))).length = n + 1 := by
      simp [Comp.tpl]; omega
    rw [this, List.getElem?_cons_succ]
    simp [Comp.after, List.getElem?_append_left, hn]

end
end SvelteLegacy.Pkg91AnnexBLegacy14
