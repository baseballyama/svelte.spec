/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: hydration of `bind:group`.

  * `group_effect`: the binding effect of a member in hydration.
  * `derived_checkbox`, `derived_radio`: the value derived from the DOM.
  * `hydrate_group` (bind.hydrate.group): in a hydrated page no member that differs from its default is changed, the others
    show the bound value, and the microtasks assign the derived value for each member that differs from its default.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05Hydrate

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## One member -/

/-- **The binding effect of a member in hydration** (bind.hydrate.group): if its checked property differs from its
    defaultChecked property, no element and no variable changes, and the assignment of the derived value is queued;
    otherwise the checked property is set from the bound value (bind.group.radio, bind.group.checkbox). -/
theorem group_effect (E : Env V) (i gid : Nat) (box : Bool) (g : V) (p : Page V) (hk : (E.ctl i).kind = .group gid box g) :
    ((p.els i).checkedness ≠ (p.els i).dfltChecked →
      (runEffect E true i p).els = p.els ∧ (runEffect E true i p).vars = p.vars ∧
        (runEffect E true i p).micro = p.micro ++ [.derive i]) ∧
    ((p.els i).checkedness = (p.els i).dfltChecked →
      ((runEffect E true i p).els i).checkedness = E.want box (p.vars (E.ctl i).var) g ∧
        (runEffect E true i p).micro = p.micro) := by
  unfold runEffect effectBody
  simp only [hk]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (by simpa using h)]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right (by simp [h])]
    exact ⟨by rw [setChecked_self]; rfl, rfl⟩

/-- **The derived value of a checkbox group** is the array that a `change` event of the member would assign
    (bind.hydrate.group). -/
theorem derived_checkbox (E : Env V) (i gid : Nat) (g : V) (p : Page V) (hk : (E.ctl i).kind = .group gid true g) :
    (listener E i p).sets = p.sets ++ [((E.ctl i).var, E.derived p.els i)] := by
  unfold listener Env.derived; simp only [hk]; simp

/-- **The derived value of a radio group** is the group value of the first checked member in member order
    (bind.hydrate.group). -/
theorem derived_radio (E : Env V) (i gid : Nat) (g : V) (els : Nat → El V) (hk : (E.ctl i).kind = .group gid false g)
    (l r : List Nat) (m : Nat) (hm : E.members gid = l ++ m :: r) (hl : ∀ x ∈ l, (els x).checkedness = false)
    (hc : (els m).checkedness = true) : E.derived els i = E.gv m := by
  unfold Env.derived; simp only [hk]
  rw [hm, List.find?_append, List.find?_eq_none.mpr (fun x hx => by simp [hl x hx])]
  simp [hc]

theorem mem_members (E : Env V) (gid j : Nat) : j ∈ E.members gid ↔ j < E.n ∧ ∃ box g, (E.ctl j).kind = .group gid box g := by
  unfold Env.members
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    split at h2
    · rename_i g box gv hk; simp only [beq_iff_eq] at h2; subst h2; exact ⟨box, gv, hk⟩
    · cases h2
  · rintro ⟨h1, box, g, h2⟩; exact ⟨h1, by simp [h2]⟩

/-! ## A hydrated page -/

/-- A page with server-rendered inputs, before hydration, seen from the group `gid` bound to the variable `b`: exactly the
    members bind `b`; at most one radio button of a group of the host is checked, whose radio buttons are all members or none
    is (HTML); and the server gave the radio buttons that the host groups with another member the `checked` attribute for the
    bound value (bind.server.group). Nothing is supposed about the `checked` attribute of the other members, for which the
    server output can differ from what the client shows (a member without a `value` attribute, a falsy bound value). The checked
    properties are arbitrary: the user may have changed them. -/
structure GroupPage (E : Env V) (gid b : Nat) (p : Page V) : Prop where
  var : ∀ j, j < E.n → ((E.ctl j).var = b ↔ j ∈ E.members gid)
  server : ∀ i j box g, i ∈ E.members gid → j ∈ E.members gid → i ≠ j → mates (p.els i) (p.els j) = true →
    (E.ctl j).kind = .group gid box g → (p.els j).dfltChecked = E.want box (p.vars b) g
  radio : ∀ i j, i ∈ E.members gid → j ∈ E.members gid → i ≠ j → mates (p.els i) (p.els j) = true →
    (p.els i).checkedness = true → (p.els j).checkedness = false
  host : ∀ i j, i < E.n → i ∉ E.members gid → j ∈ E.members gid → mates (p.els i) (p.els j) = false

theorem mates_symm {a c : El V} (h : mates a c = true) : mates c a = true := by
  unfold mates at h ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨h2, h1⟩, by rw [← h4]; exact h3⟩, h4.symm⟩

/-- The member differs from its default. -/
def differs (p : Page V) (j : Nat) : Bool := (p.els j).checkedness != (p.els j).dfltChecked

/-- The checked property that the binding effects of the hydration leave a member (bind.hydrate.group): the one it has if it
    differs from its default, and otherwise the one for the bound value. -/
def settled (E : Env V) (b : Nat) (p : Page V) (j : Nat) : Bool :=
  if differs p j then (p.els j).checkedness else
  match (E.ctl j).kind with
  | .group _ box g => E.want box (p.vars b) g
  | _ => (p.els j).checkedness

/-- A radio button that the host groups with another member keeps its checked property in any case. -/
theorem settled_mate {E : Env V} {gid b : Nat} {p : Page V} (hg : GroupPage E gid b p) {i j : Nat} (hi : i ∈ E.members gid)
    (hj : j ∈ E.members gid) (hij : i ≠ j) (hm : mates (p.els i) (p.els j) = true) :
    settled E b p j = (p.els j).checkedness := by
  obtain ⟨_, box, g, hkind⟩ := (mem_members E gid j).mp hj
  unfold settled
  split
  · rfl
  · rename_i hd
    simp only [hkind]
    rw [← hg.server i j box g hi hj hij hm hkind]
    unfold differs at hd; simpa using Eq.symm (by simpa using hd : (p.els j).checkedness = (p.els j).dfltChecked)

/-- The checked properties of the members when the first `k` bindings have been set up. -/
def checkedAt (E : Env V) (b : Nat) (p : Page V) (k j : Nat) : Bool :=
  if j < k then settled E b p j else (p.els j).checkedness

theorem effect_attr (E : Env V) (h : Bool) (i : Nat) (p : Page V) (j : Nat) (n : String) (hn : n ≠ "value") :
    ((effectBody E h i p).els j).attr n = (p.els j).attr n := by
  by_cases hj : j = i
  · subst hj
    unfold effectBody
    dsimp only
    split
    · split
      · rename_i e' he
        rcases valueEffect_ok he with ⟨rfl, _⟩ | ⟨s, _, rfl⟩
        · simp [setEl]
        · simp only [setEl, upd_same]; exact setVal_attr _ _ _ _ hn
      · rfl
    · rw [setChecked_self]; rfl
    · split
      · rfl
      · rw [setChecked_self]; rfl
    · simp only [setEl, upd_same, filesEffect]; split <;> rfl
    · split
      · rename_i e' he
        simp only [setEl, upd_same]
        unfold contentEffect at he
        split at he
        · simp at he; rw [← he]
        · split at he
          · simp at he
          · split at he
            · simp at he; rw [← he]; rfl
            · simp at he
      · rename_i e' w he
        simp only [setVar_els, setEl, upd_same]
        unfold contentEffect at he
        split at he
        · simp at he
        · split at he
          · simp at he; rw [← he.1]
          · split at he <;> simp at he
      · rfl
    · rfl
  · rcases effect_other E h i p j hj with h' | ⟨d, h'⟩ <;> rw [h'] <;> rfl

/-- What the setups and the flush of a hydration keep of the page `p0`; `ck` are the checked properties of the members. -/
structure Same (E : Env V) (gid b : Nat) (ck : Nat → Bool) (p0 p : Page V) : Prop where
  type : ∀ k, (p.els k).type = (p0.els k).type
  name : ∀ k, (p.els k).attr "name" = (p0.els k).attr "name"
  dflt : ∀ k, (p.els k).attr "checked" = (p0.els k).attr "checked"
  checked : ∀ j, j ∈ E.members gid → (p.els j).checkedness = ck j
  var : p.vars b = p0.vars b
  dirty : ∀ j, j ∈ E.members gid → p.dirty j = false

theorem Same.congr {E : Env V} {gid b : Nat} {ck ck' : Nat → Bool} {p0 p : Page V} (h : Same E gid b ck p0 p)
    (hc : ∀ j, j ∈ E.members gid → ck j = ck' j) : Same E gid b ck' p0 p :=
  ⟨h.type, h.name, h.dflt, fun j hj => (h.checked j hj).trans (hc j hj), h.var, h.dirty⟩

theorem Same.mates {E : Env V} {gid b : Nat} {ck : Nat → Bool} {p0 p : Page V} (h : Same E gid b ck p0 p) (i j : Nat) :
    mates (p.els i) (p.els j) = SvelteRender.Pkg11Bindings05.mates (p0.els i) (p0.els j) :=
  mates_congr (h.type i) (h.name i) (h.type j) (h.name j)

theorem setChecked_checkedness (i : Nat) (c : Bool) (p : Page V) (j : Nat) (hj : j ≠ i)
    (h : c = true → SvelteRender.Pkg11Bindings05.mates (p.els i) (p.els j) = true → (p.els j).checkedness = false) :
    ((setChecked i c p).els j).checkedness = (p.els j).checkedness := by
  unfold setChecked; dsimp only
  rw [ite_eq_right hj]
  split
  · rename_i h'; simp only [Bool.and_eq_true] at h'; rw [h h'.1 h'.2]; rfl
  · rfl

/-- The binding effect of an element that is not a member. -/
theorem effect_foreign {E : Env V} {gid b : Nat} {ck : Nat → Bool} {p0 p : Page V} (hg : GroupPage E gid b p0)
    (h : Same E gid b ck p0 p) (hyd : Bool) {k : Nat} (hk : k < E.n) (hm : k ∉ E.members gid) :
    Same E gid b ck p0 (runEffect E hyd k p) := by
  have hvk : (E.ctl k).var ≠ b := fun hc => hm ((hg.var k hk).mp hc)
  have hne : ∀ j, j ∈ E.members gid → j ≠ k := fun j hj hc => hm (hc ▸ hj)
  have hmate : ∀ j, j ∈ E.members gid → SvelteRender.Pkg11Bindings05.mates (p.els k) (p.els j) = false := by
    intro j hj; rw [h.mates]; exact hg.host k j hk hm hj
  unfold runEffect
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [effect_type]; exact h.type j
  · rw [effect_attr _ _ _ _ _ _ (by decide)]; exact h.name j
  · rw [effect_attr _ _ _ _ _ _ (by decide)]; exact h.dflt j
  · rw [← h.checked j hj]
    have hjk := hne j hj
    have hsc : ∀ c, ((setChecked k c { p with dirty := upd p.dirty k false }).els j).checkedness = (p.els j).checkedness := by
      intro c
      exact setChecked_checkedness k c { p with dirty := upd p.dirty k false } j hjk
        (fun _ h2 => by rw [show SvelteRender.Pkg11Bindings05.mates _ _ = false from hmate j hj] at h2; cases h2)
    unfold effectBody; dsimp only
    split
    · split <;> simp [setEl, hjk]
    · exact hsc _
    · split
      · rfl
      · exact hsc _
    · simp [setEl, hjk]
    · split <;> simp [setEl, hjk]
    · rfl
  · rw [effect_vars_other _ _ _ _ _ hvk]; exact h.var
  · rw [effect_dirty_other]
    · simp [hne j hj, h.dirty j hj]
    · rw [(hg.var j ((mem_members E gid j).mp hj).1).mpr hj]; exact Ne.symm hvk

/-- The binding effect of a member in hydration. -/
theorem effect_member {E : Env V} {gid b : Nat} {ck : Nat → Bool} {p0 p : Page V} (hg : GroupPage E gid b p0)
    (h : Same E gid b ck p0 p) {k : Nat} (hm : k ∈ E.members gid) (hck : ck k = (p0.els k).checkedness)
    (ho : ∀ j, ck j = (p0.els j).checkedness ∨ ck j = settled E b p0 j) :
    Same E gid b (upd ck k (settled E b p0 k)) p0 (runEffect E true k p) := by
  obtain ⟨hk, box, g, hkind⟩ := (mem_members E gid k).mp hm
  have hvk : (E.ctl k).var = b := (hg.var k hk).mpr hm
  have hdf : (p.els k).dfltChecked = (p0.els k).dfltChecked := by unfold El.dfltChecked; rw [h.dflt]
  have hcf : (p.els k).checkedness = (p0.els k).checkedness := by rw [h.checked k hm, hck]
  have hkk := effect_vars_kind E true k { p with dirty := upd p.dirty k false } (by simp [hkind])
  unfold runEffect
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [effect_type]; exact h.type j
  · rw [effect_attr _ _ _ _ _ _ (by decide)]; exact h.name j
  · rw [effect_attr _ _ _ _ _ _ (by decide)]; exact h.dflt j
  · unfold effectBody; simp only [hkind]
    split
    · rename_i hmis
      have hd : differs p0 k = true := by
        unfold differs; rw [← hdf, ← hcf]; simpa using hmis
      show (p.els j).checkedness = _
      by_cases hjk : j = k
      · subst hjk; rw [upd_same, hcf]; unfold settled; rw [hd]; rfl
      · rw [upd_other _ _ _ _ hjk]; exact h.checked j hj
    · rename_i hmis
      have hmis : (p.els k).checkedness = (p.els k).dfltChecked := by simpa using hmis
      have hd : differs p0 k = false := by
        unfold differs; rw [← hdf, ← hcf]; simpa using hmis
      have hw : settled E b p0 k = E.want box (p0.vars b) g := by unfold settled; rw [hd]; simp [hkind]
      by_cases hjk : j = k
      · subst hjk; rw [setChecked_self, upd_same, hw, ← h.var, ← hvk]; rfl
      · rw [upd_other _ _ _ _ hjk, ← h.checked j hj]
        refine setChecked_checkedness k _ { p with dirty := upd p.dirty k false } j hjk (fun h1 h2 => ?_)
        have h1 : E.want box (p.vars (E.ctl k).var) g = true := h1
        have h2 : SvelteRender.Pkg11Bindings05.mates (p.els k) (p.els j) = true := h2
        rw [h.mates] at h2
        have h3 : (p0.els k).checkedness = true := by
          rw [← hcf, hmis, hdf, hg.server j k box g hj hm hjk (mates_symm h2) hkind, ← h.var, ← hvk]; exact h1
        have h4 := hg.radio k j hm hj (Ne.symm hjk) h2 h3
        show (p.els j).checkedness = false
        rw [h.checked j hj]
        rcases ho j with h5 | h5
        · rw [h5]; exact h4
        · rw [h5, settled_mate hg hm hj (Ne.symm hjk) h2]; exact h4
  · rw [hkk.1]; exact h.var
  · rw [hkk.2.1]; dsimp only
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, h.dirty j hj]

theorem same_setupPre {E : Env V} {gid b : Nat} {ck : Nat → Bool} {p0 p : Page V} (hg : GroupPage E gid b p0)
    (h : Same E gid b ck p0 p) (hyd : Bool) {k : Nat} (hk : k < E.n) : Same E gid b ck p0 (setupPre E hyd k p) := by
  by_cases hm : k ∈ E.members gid
  · obtain ⟨_, box, g, hkind⟩ := (mem_members E gid k).mp hm
    obtain ⟨a, c, _⟩ := setupPre_vars_none E hyd k p (by simp [setupValue, hkind])
    exact ⟨by rw [setupPre_els]; exact h.type, by rw [setupPre_els]; exact h.name, by rw [setupPre_els]; exact h.dflt,
      by rw [setupPre_els]; exact h.checked, by rw [a]; exact h.var, by rw [c]; exact h.dirty⟩
  · have hvk : (E.ctl k).var ≠ b := fun hc => hm ((hg.var k hk).mp hc)
    refine ⟨by rw [setupPre_els]; exact h.type, by rw [setupPre_els]; exact h.name, by rw [setupPre_els]; exact h.dflt,
      by rw [setupPre_els]; exact h.checked, by rw [setupPre_vars_other _ _ _ _ _ hvk]; exact h.var, fun j hj => ?_⟩
    rw [setupPre_dirty_other]
    · exact h.dirty j hj
    · rw [(hg.var j ((mem_members E gid j).mp hj).1).mpr hj]; exact Ne.symm hvk

theorem same_setup {E : Env V} {gid b : Nat} {p0 p : Page V} (hg : GroupPage E gid b p0) {k : Nat}
    (h : Same E gid b (checkedAt E b p0 k) p0 p) (hk : k < E.n) (he : p.error = none) :
    Same E gid b (checkedAt E b p0 (k + 1)) p0 (setup E true k p) := by
  rw [setup_eq E true k p he]
  have h1 := same_setupPre hg h true hk
  by_cases hm : k ∈ E.members gid
  · refine (effect_member hg h1 hm (by simp [checkedAt]) (fun j => ?_)).congr (fun j _ => ?_)
    · unfold checkedAt; split
      · exact .inr rfl
      · exact .inl rfl
    · by_cases hjk : j = k
      · subst hjk; simp [checkedAt]
      · rw [upd_other _ _ _ _ hjk]; unfold checkedAt
        have : j < k + 1 ↔ j < k := by omega
        simp only [this]
  · refine (effect_foreign hg h1 true hk hm).congr (fun j hj => ?_)
    have hjk : j ≠ k := fun hc => hm (hc ▸ hj)
    unfold checkedAt
    have : j < k + 1 ↔ j < k := by omega
    simp only [this]

/-- Whether a microtask assigns the derived value for a member of the group. -/
def ofGroup (E : Env V) (gid : Nat) : Micro → Bool
  | .derive j => decide (j ∈ E.members gid)
  | .removeDefaults _ => false

theorem setup_queue {E : Env V} {gid b : Nat} {p0 p : Page V} {k : Nat} (h : Same E gid b (checkedAt E b p0 k) p0 p)
    (he : p.error = none) :
    (setup E true k p).micro.filter (ofGroup E gid) = p.micro.filter (ofGroup E gid) ++
      (if decide (k ∈ E.members gid) && differs p0 k then [.derive k] else []) := by
  rw [setup_eq E true k p he]
  have hpre : (setupPre E true k p).micro.filter (ofGroup E gid) = p.micro.filter (ofGroup E gid) := by
    unfold setupPre; dsimp only
    split <;> split <;> simp [List.filter_append, ofGroup]
  by_cases hm : k ∈ E.members gid
  · obtain ⟨_, box, g, hkind⟩ := (mem_members E gid k).mp hm
    obtain ⟨g1, g2⟩ := group_effect E k gid box g (setupPre E true k p) hkind
    rw [setupPre_els] at g1 g2
    have hd : differs p0 k = ((p.els k).checkedness != (p.els k).dfltChecked) := by
      unfold differs El.dfltChecked; rw [h.checked k hm, h.dflt]; simp [checkedAt]
    simp only [hm, decide_true, Bool.true_and, hd]
    by_cases hc : (p.els k).checkedness = (p.els k).dfltChecked
    · rw [(g2 hc).2, hpre]; simp [hc]
    · rw [(g1 hc).2.2, List.filter_append, hpre]; simp [hc, ofGroup, hm]
  · simp only [hm, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
    rw [← hpre]
    unfold runEffect effectBody; dsimp only
    split
    · split <;> rfl
    · rfl
    · split
      · rw [List.filter_append]; simp [ofGroup, hm]
      · rfl
    · rfl
    · split <;> simp [setEl]
    · rfl

theorem setups_group {E : Env V} {gid b : Nat} {p0 : Page V} (hg : GroupPage E gid b p0) (hm : p0.micro = [])
    (hd : ∀ j, j ∈ E.members gid → p0.dirty j = false) :
    ∀ k, k ≤ E.n → (setups E true p0 k).error = none → Same E gid b (checkedAt E b p0 k) p0 (setups E true p0 k) ∧
      (setups E true p0 k).micro.filter (ofGroup E gid) =
        ((List.range k).filter (fun j => decide (j ∈ E.members gid) && differs p0 j)).map .derive := by
  intro k
  induction k with
  | zero => intro _ _; exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => by simp [checkedAt, setups], rfl, hd⟩, by simp [setups, hm]⟩
  | succ k ih =>
    intro hk he
    have he' := setups_error_none E true p0 (k + 1) k (by omega) he
    obtain ⟨a, c⟩ := ih (by omega) he'
    show Same _ _ _ _ _ (memo _ _) ∧ (memo _ _).micro.filter _ = _
    rw [memo_eq]
    refine ⟨same_setup hg a (by omega) he', ?_⟩
    rw [setup_queue a he', c, List.range_succ, List.filter_append, List.map_append]
    congr 1
    simp only [List.filter_cons, List.filter_nil]
    split <;> rfl

section
variable [DecidableEq V]

theorem flush_group {E : Env V} {gid b : Nat} {ck : Nat → Bool} {p0 p : Page V} (hg : GroupPage E gid b p0)
    (h : Same E gid b ck p0 p) : Same E gid b ck p0 (flush E p) := by
  refine flushLoop_inv E (Same E gid b ck p0) (fun q _ _ hq => ?_) (fun j q _ _ hj hd hq => ?_)
    (fun q x hq => ⟨hq.type, hq.name, hq.dflt, hq.checked, hq.var, hq.dirty⟩) _ p h
  · have hel : ∀ j, ∃ c, (updateContents E q).els j = { q.els j with content := c } := by
      intro j; unfold updateContents; dsimp only; split
      · exact ⟨_, rfl⟩
      · exact ⟨(q.els j).content, rfl⟩
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j hj => ?_, hq.var, hq.dirty⟩ <;> obtain ⟨c, hc⟩ := hel j <;> rw [hc]
    · exact hq.type j
    · exact hq.name j
    · exact hq.dflt j
    · exact hq.checked j hj
  · refine effect_foreign hg hq false hj (fun hm => ?_)
    rw [hq.dirty j hm] at hd; cases hd

end

/-! ## The microtasks -/

/-- What the microtasks of hydration keep. -/
structure Kept (E : Env V) (gid : Nat) (p0 p : Page V) : Prop where
  type : ∀ k, (p.els k).type = (p0.els k).type
  name : ∀ k, (p.els k).attr "name" = (p0.els k).attr "name"
  checked : ∀ j, j ∈ E.members gid → (p.els j).checkedness = (p0.els j).checkedness

theorem strip_keeps (H : Host V) (e : El V) : (strip H e).checkedness = e.checkedness ∧ (strip H e).type = e.type := by
  unfold strip; dsimp only; split
  · exact ⟨removeValue_checkedness H e, removeValue_type H e⟩
  · exact ⟨removeValue_checkedness H e, removeValue_type H e⟩

theorem filter_checked_congr {E : Env V} {gid : Nat} {f g : Nat → El V}
    (h : ∀ j, j ∈ E.members gid → (f j).checkedness = (g j).checkedness) :
    (E.members gid).filter (fun j => (f j).checkedness) = (E.members gid).filter (fun j => (g j).checkedness) :=
  List.filter_congr (fun j hj => h j hj)

/-- The derived value depends only on the checked properties of the members. -/
theorem derived_congr {E : Env V} {gid : Nat} {f g : Nat → El V} {k : Nat} (hk : k ∈ E.members gid)
    (h : ∀ j, j ∈ E.members gid → (f j).checkedness = (g j).checkedness) : E.derived f k = E.derived g k := by
  obtain ⟨_, box, gv, hkind⟩ := (mem_members E gid k).mp hk
  unfold Env.derived
  cases box with
  | true => simp only [hkind, Env.changeValue, ite_true]; rw [filter_checked_congr h, h k hk]
  | false =>
    simp only [hkind]
    rw [← List.head?_filter, ← List.head?_filter, filter_checked_congr h]

theorem kept_removeDefaults {E : Env V} {gid b : Nat} {p0 p : Page V} (hg : GroupPage E gid b p0) (h : Kept E gid p0 p) (k : Nat)
    (hk : k < E.n) : Kept E gid p0 (runMicro E (.removeDefaults k) p) := by
  obtain ⟨a, c, _⟩ := runMicro_removeDefaults E k p
  have hmate : ∀ j, mates (p.els k) (p.els j) = mates (p0.els k) (p0.els j) := fun j =>
    mates_congr (h.type k) (h.name k) (h.type j) (h.name j)
  have hform : ∀ j, ((runMicro E (.removeDefaults k) p).els j).type = (p.els j).type ∧
      ((runMicro E (.removeDefaults k) p).els j).attr "name" = (p.els j).attr "name" := by
    intro j
    by_cases hj : j = k
    · subst hj; rw [a]; exact ⟨(strip_keeps _ _).2, strip_name _ _⟩
    · rcases c j hj with c | ⟨_, c⟩ <;> rw [c] <;> exact ⟨rfl, rfl⟩
  refine ⟨fun j => (hform j).1.trans (h.type j), fun j => (hform j).2.trans (h.name j), fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk; rw [a, (strip_keeps _ _).1]; exact h.checked j hj
  · rcases c j hjk with c | ⟨c1, c2⟩
    · rw [c]; exact h.checked j hj
    · simp only [Bool.and_eq_true] at c1
      rw [removeValue_checkedness, hmate] at c1
      by_cases hm : k ∈ E.members gid
      · have := hg.radio k j hm hj (Ne.symm hjk) c1.2 (by rw [← h.checked k hm]; exact c1.1)
        rw [c2, this]; rfl
      · rw [hg.host k j hk hm hj] at c1; cases c1.2

/-- The calls of [[Set]] for the variable `b`. -/
def setsOf (b : Nat) (p : Page V) : List (Nat × V) := p.sets.filter (fun s => s.1 == b)

/-- The assignments of the microtasks `l` for the group. -/
def groupSets (E : Env V) (gid b : Nat) (p0 : Page V) (l : List Micro) : List (Nat × V) :=
  (l.filter (ofGroup E gid)).map (fun m => match m with
    | .derive j => (b, E.derived p0.els j)
    | .removeDefaults _ => (b, E.J.undef))

theorem micros_group {E : Env V} {gid b : Nat} {p0 : Page V} (hg : GroupPage E gid b p0) :
    ∀ (l : List Micro) (q : Page V), (∀ m ∈ l, match m with | .derive j => j < E.n | .removeDefaults j => j < E.n) → Kept E gid p0 q →
      let r := l.foldl (fun q m => runMicro E m q) q
      Kept E gid p0 r ∧ setsOf b r = setsOf b q ++ groupSets E gid b p0 l ∧
        (groupSets E gid b p0 l = [] → r.vars b = q.vars b) ∧
        ∀ w, (groupSets E gid b p0 l).getLast? = some w → r.vars b = w.2 ∨ E.J.strictEq w.2 (r.vars b) = true := by
  intro l
  induction l with
  | nil => intro q _ h; exact ⟨h, by simp [groupSets], fun _ => rfl, by simp [groupSets]⟩
  | cons m l ih =>
    intro q hl h
    dsimp only
    rw [List.foldl_cons]
    have hl' : ∀ m ∈ l, match m with | .derive j => j < E.n | .removeDefaults j => j < E.n := fun m hm => hl m (by simp [hm])
    have hm := hl m (by simp)
    have quiet : ∀ q', Kept E gid p0 q' → setsOf b q' = setsOf b q → q'.vars b = q.vars b → ofGroup E gid m = false →
        let r := l.foldl (fun q m => runMicro E m q) q'
        Kept E gid p0 r ∧ setsOf b r = setsOf b q ++ groupSets E gid b p0 (m :: l) ∧
        (groupSets E gid b p0 (m :: l) = [] → r.vars b = q.vars b) ∧
        ∀ w, (groupSets E gid b p0 (m :: l)).getLast? = some w → r.vars b = w.2 ∨ E.J.strictEq w.2 (r.vars b) = true := by
      intro q' h1 h2 h3 h4
      have : groupSets E gid b p0 (m :: l) = groupSets E gid b p0 l := by unfold groupSets; rw [List.filter_cons, h4]; rfl
      dsimp only
      rw [this, ← h2, ← h3]; exact ih q' hl' h1
    cases m with
    | removeDefaults k =>
      obtain ⟨_, _, c, _, _, d, _⟩ := runMicro_removeDefaults E k q
      exact quiet _ (kept_removeDefaults hg h k hm) (by unfold setsOf; rw [d]) (by rw [c]) rfl
    | derive k =>
      have hels : (runMicro E (.derive k) q).els = q.els := by simp [runMicro]
      have hkeep : Kept E gid p0 (runMicro E (.derive k) q) :=
        ⟨by rw [hels]; exact h.type, by rw [hels]; exact h.name, by rw [hels]; exact h.checked⟩
      by_cases hk : k ∈ E.members gid
      · have hv : (E.ctl k).var = b := (hg.var k hm).mpr hk
        have hder : E.derived q.els k = E.derived p0.els k := derived_congr hk h.checked
        have hs : setsOf b (runMicro E (.derive k) q) = setsOf b q ++ [(b, E.derived p0.els k)] := by
          unfold setsOf runMicro; rw [setVar_sets, List.filter_append, hder, hv]; simp
        have hgs : groupSets E gid b p0 (.derive k :: l) = (b, E.derived p0.els k) :: groupSets E gid b p0 l := by
          unfold groupSets; rw [List.filter_cons]; simp [ofGroup, hk]
        have hvar : (runMicro E (.derive k) q).vars b = E.derived p0.els k ∨
            E.J.strictEq (E.derived p0.els k) ((runMicro E (.derive k) q).vars b) = true := by
          have := setVar_vars E b (E.derived p0.els k) q
          unfold runMicro; dsimp only; rw [hder, hv]; exact this
        obtain ⟨i1, i2, i3, i4⟩ := ih _ hl' hkeep
        refine ⟨i1, by rw [i2, hs, hgs]; simp, fun hc => (by rw [hgs] at hc; cases hc), fun w hw => ?_⟩
        rw [hgs] at hw
        cases hc : groupSets E gid b p0 l with
        | nil =>
          rw [hc] at hw; simp only [List.getLast?_singleton, Option.some.injEq] at hw
          rw [← hw, i3 hc]; exact hvar
        | cons a as =>
          rw [hc, List.getLast?_cons_cons, ← hc] at hw; exact i4 w hw
      · have hv : (E.ctl k).var ≠ b := fun hc => hk ((hg.var k hm).mp hc)
        refine quiet _ hkeep ?_ ?_ (by simp [ofGroup, hk])
        · unfold setsOf runMicro; rw [setVar_sets, List.filter_append]; simp [hv]
        · unfold runMicro; rw [setVar_other _ _ _ _ _ (Ne.symm hv)]

theorem setups_micro_lt (E : Env V) (h : Bool) (p : Page V) (hp : p.micro = []) : ∀ k, k ≤ E.n →
    ∀ m ∈ (setups E h p k).micro, match m with | .derive j => j < E.n | .removeDefaults j => j < E.n := by
  refine setups_inv E h (fun q => ∀ m ∈ q.micro, match m with | .derive j => j < E.n | .removeDefaults j => j < E.n)
    (fun i q hi he hq => ?_) p (by simp [hp])
  rw [setup_eq E h i q he]
  have hpre : ∀ m ∈ (setupPre E h i q).micro, match m with | .derive j => j < E.n | .removeDefaults j => j < E.n := by
    have h1 : ∀ m ∈ q.micro ++ [.removeDefaults i], match m with | .derive j => j < E.n | .removeDefaults j => j < E.n := by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hq m hm
      · rw [List.mem_singleton.mp hm]; exact hi
    unfold setupPre; dsimp only
    split <;> split <;> first | simpa using h1 | simpa using hq
  intro m hm
  unfold runEffect effectBody at hm
  dsimp only at hm
  split at hm
  · split at hm <;> exact hpre m hm
  · exact hpre m hm
  · split at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hpre m hm
      · rw [List.mem_singleton.mp hm]; exact hi
    · exact hpre m hm
  · exact hpre m hm
  · split at hm
    · exact hpre m hm
    · simp only [setVar_micro] at hm; exact hpre m hm
    · exact hpre m hm
  · exact hpre m hm

/-- The hydrated page satisfies `GroupPage` again. -/
theorem groupPage_same {E : Env V} {gid b : Nat} {p q : Page V} (hg : GroupPage E gid b p)
    (h : Same E gid b (settled E b p) p q) : GroupPage E gid b q := by
  refine ⟨hg.var, fun i j box g hi hj hij hm hk => ?_, fun i j hi hj hij hm hc => ?_, fun i j hi hn hj => ?_⟩
  · rw [h.mates] at hm
    rw [h.var, ← hg.server i j box g hi hj hij hm hk]; unfold El.dfltChecked; rw [h.dflt]
  · rw [h.mates] at hm
    rw [h.checked i hi, settled_mate hg hj hi (Ne.symm hij) (mates_symm hm)] at hc
    rw [h.checked j hj, settled_mate hg hi hj hij hm]; exact hg.radio i j hi hj hij hm hc
  · rw [h.mates]; exact hg.host i j hi hn hj

/-- **Hydration of a group keeps what the user checked** (bind.hydrate.group). In a hydrated page of any elements, let `gid` be a
    group bound to the variable `b` (`GroupPage`), whose members the user may have checked or unchecked. Then, without error,
    * the binding effects do not change a member whose checked property differs from its defaultChecked property (the others show
      the bound value), the microtasks change no member, and the variable is unchanged until the microtasks;
    * the microtasks assign `b` exactly once for each member whose checked property differs from its defaultChecked property,
      in member order, the value derived from the DOM as the hydration left it (`derived_checkbox`, `derived_radio`);
    * afterwards the variable has the last of these values (or one strictly equal to it), and it is unchanged if no member
      differs. -/
theorem hydrate_group [DecidableEq V] {E : Env V} {gid b : Nat} {p : Page V} (hg : GroupPage E gid b p) (hm : p.micro = [])
    (hd : ∀ j, j ∈ E.members gid → p.dirty j = false) :
    let q := mount E true p
    let r := drain E q
    let derived := ((E.members gid).filter (differs p)).map (fun j => (b, E.derived q.els j))
    q.error = none →
      (∀ j box g, j < E.n → (E.ctl j).kind = .group gid box g →
        (q.els j).checkedness = (if (p.els j).checkedness ≠ (p.els j).dfltChecked then (p.els j).checkedness
          else E.want box (p.vars b) g) ∧ (r.els j).checkedness = (q.els j).checkedness) ∧
      q.vars b = p.vars b ∧ setsOf b r = setsOf b q ++ derived ∧ (derived = [] → r.vars b = p.vars b) ∧
      ∀ w, derived.getLast? = some w → r.vars b = w.2 ∨ E.J.strictEq w.2 (r.vars b) = true := by
  intro q r derived he
  have hse := flush_error_none E _ he
  obtain ⟨h1, h2⟩ := setups_group hg hm hd E.n (Nat.le_refl _) hse
  have h3 : Same E gid b (settled E b p) p q := (flush_group hg h1).congr (fun j hj => by
    simp [checkedAt, ((mem_members E gid j).mp hj).1])
  have hg' := groupPage_same hg h3
  have hmi : q.micro = (setups E true p E.n).micro := flush_micro E _ _ rfl
  have hr : r = q.micro.foldl (fun q m => runMicro E m q) { q with micro := [] } := by
    show drain E q = _
    unfold drain; rw [ite_eq_right (by simp [he])]; simp only [memo_eq]
  obtain ⟨k1, k2, k3, k4⟩ := micros_group hg' q.micro { q with micro := [] }
    (by rw [hmi]; exact setups_micro_lt E true p hm E.n (Nat.le_refl _)) ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have hder : groupSets E gid b q q.micro = derived := by
    unfold groupSets; rw [hmi, h2, List.map_map]
    show _ = ((E.members gid).filter (differs p)).map _
    have : (E.members gid).filter (differs p) =
        (List.range E.n).filter (fun j => decide (j ∈ E.members gid) && differs p j) := by
      have hmem : E.members gid = (List.range E.n).filter (fun j => decide (j ∈ E.members gid)) := by
        conv => lhs; unfold Env.members
        apply List.filter_congr
        intro j hj
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        have := mem_members E gid j
        unfold Env.members at this ⊢
        simp only [List.mem_filter, hj, true_and]
      conv => lhs; rw [hmem]
      rw [List.filter_filter]
      apply List.filter_congr
      intro j _; exact Bool.and_comm _ _
    rw [this]
    rfl
  rw [← hr, hder] at k2 k3 k4
  rw [← hr] at k1
  refine ⟨fun j box g hj hk => ?_, h3.var, k2, fun hc => (k3 hc).trans h3.var, k4⟩
  have hmem := (mem_members E gid j).mpr ⟨hj, box, g, hk⟩
  refine ⟨?_, k1.checked j hmem⟩
  rw [h3.checked j hmem]; unfold settled differs; simp only [hk, bne_iff_ne]

end SvelteRender.Pkg11Bindings05
