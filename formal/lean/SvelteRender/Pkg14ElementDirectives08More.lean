/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: what connects the theorems about the
  merged object and about `receives` with the text of the requirements.

  * attach.key: `spread_merged`, `own_value`, `own_missing`: the value under an attachment key of the merged
    object is that of the last spread object with the key; `key_spread`: so the property of a spread object is
    applied on the mount; `calls_shown`: every call of an attachment happens when its element is in the
    document.
  * attach.key.update: `key_update_same_any`, `key_update_throws_flush`: also in a flush that throws.
  * attach.component.spread, attach.component.unused: `receives_iff`: which elements get the property, as an
    inductive definition (`Has`); `component_never`: if no element gets it, the page has no event of the tag.
-/
import SvelteRender.Pkg14ElementDirectives08Comp

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign notifies Laws)

section
variable {V H : Type} {W : World V H}

/-! ## attach.key: the property of a spread object -/

/-- The value under a key of an object made from a list of properties is the last one. -/
theorem putAll_last (k : PKey) (u : PV V) (l l' : Obj V) (hl : ∀ q ∈ l', q.1 ≠ k) (o : Obj V) :
    getP (putAll o (l ++ (k, u) :: l')) k = some u := by
  unfold putAll
  rw [List.foldl_append, List.foldl_cons]
  have h := getP_putAll_none (q := l') (k := k)
    (o := setP (l.foldl (fun o p => setP o p.1 p.2) o) k u) (by
      intro hm
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      exact hl q hq he)
  unfold putAll at h
  rw [h, getP_setP, ite_eq_left rfl]

/-- An own property of a spread value is a property of the object that the spread copies. -/
theorem own_value {v u : V} {k : PKey} {l l' : List (PKey × V)} (h : W.own v = l ++ (k, u) :: l')
    (hl : ∀ q ∈ l', q.1 ≠ k) : getP (ownObj W (.js v)) k = some (.js u) := by
  unfold ownObj
  dsimp only
  rw [h, List.map_append, List.map_cons]
  refine putAll_last k (.js u) _ _ (fun q hq => ?_) []
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact hl r hr

/-- A key that a spread value does not have is not copied. -/
theorem own_missing {v : V} {k : PKey} (h : ∀ q ∈ W.own v, q.1 ≠ k) : getP (ownObj W (.js v)) k = none := by
  unfold ownObj
  dsimp only
  rw [getP_putAll_none]
  · rfl
  · intro hm
    rw [List.map_map] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    exact h q hq he

/-- What an item of an element gives for an attachment key: nothing for an attribute; the property of the
    spread object, or of the props object of the component. -/
def partValue (W : World V H) (vals : Nat → PV V) (P : Obj V) (k : Nat) : Part Site → Option (PV V)
  | .attr _ _ => none
  | .view _ => getP P (.att k)
  | .obj s => getP (ownObj W (vals s.n)) (.att k)

theorem addPart_value {vals : Nat → PV V} {P o : Obj V} (hP : Keyed P) (k : Nat) (p : Part Site) :
    getP (addPart W vals P o p) (.att k) = (partValue W vals P k p).or (getP o (.att k)) := by
  cases p with
  | attr n s => unfold addPart; rw [getP_setP, ite_eq_right (by simp)]; rfl
  | view w => unfold addPart; rw [getP_putAll (keyed_view w hP), getP_view]; rfl
  | obj s => unfold addPart; rw [getP_putAll (keyed_own _)]; rfl

/-- The merged object has the value of the last item that has the key (as by object spread). -/
theorem hostObj_value {vals : Nat → PV V} {P : Obj V} (hP : Keyed P) (k : Nat) (parts : List (Part Site)) :
    getP (hostObj W vals P parts) (.att k) = parts.reverse.findSome? (partValue W vals P k) := by
  unfold hostObj
  suffices ∀ (parts : List (Part Site)) (o : Obj V), getP (parts.foldl (addPart W vals P) o) (.att k) =
      (parts.reverse.findSome? (partValue W vals P k)).or (getP o (.att k)) by
    rw [this]; simp [getP_nil]
  intro parts
  induction parts with
  | nil => intro o; rfl
  | cons p parts ih =>
    intro o
    rw [List.foldl_cons, ih, addPart_value hP, List.reverse_cons, List.findSome?_append]
    cases List.findSome? (partValue W vals P k) parts.reverse with
    | some u => rfl
    | none =>
      rw [List.findSome?_cons]
      cases partValue W vals P k p <;> rfl

theorem keyed_props (vals : Nat → PV V) (b : Nat) (cs : List (Comp Site)) (i : Option Nat) :
    Keyed (propsAt (propsOf W vals b cs) i) := by
  unfold propsOf
  suffices ∀ (cs : List (Comp Site)) (ps : List (Obj V)), (∀ i, Keyed (propsAt ps i)) →
      ∀ i, Keyed (propsAt (cs.foldl (fun ps c => ps ++ [compObj W vals b (propsAt ps c.parent) c.items]) ps) i) from
    this cs [] (fun i => by cases i <;> simp [Keyed, propsAt]) i
  intro cs
  induction cs with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    intro ps h
    refine ih _ fun i => ?_
    cases i with
    | none => exact h none
    | some i =>
      show Keyed (List.getD _ i [])
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : i < ps.length
      · rw [List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
        exact h (some i)
      · rw [List.getElem?_append_right (by omega)]
        cases i - ps.length with
        | zero => exact keyed_comp _ _ _ _
        | succ m => simp [Keyed]

/-- **The merged object of an element of a page has, under an attachment key, the property of the last spread
    object that has the key** (sec-attach-spread, attach.key): with this, `key_mount`, `flush_view` and
    `key_update_same`, `..._other` and `..._falsy` are about the properties of the spread objects. -/
theorem spread_merged {p : Page V H} {j : Nat} {g : Host Site} {next : Obj V} (hg : p.tmpl.hosts[j]? = some g)
    (hn : InObj W p j next) (k : Nat) :
    getP next (.att k) = g.parts.reverse.findSome?
      (partValue W p.vals (propsAt (propsOf W p.vals p.base p.tmpl.comps) (some g.owner)) k) := by
  obtain ⟨g', hg', rfl⟩ := hostObjs_get hn.1
  cases Option.some.inj (hg.symm.trans hg')
  exact hostObj_value (keyed_props _ _ _ _) k _

theorem numList_all {α β : Type} {f : Nat → α → β × Nat} {P : β → Prop} (hf : ∀ n a, P (f n a).1) :
    ∀ (l : List α) (n : Nat), ∀ b ∈ (numList f n l).1, P b
  | [], _, _, h => by cases h
  | a :: l, n, b, h => by
    have h : b ∈ (f n a).1 :: (numList f (f n a).2 l).1 := h
    rcases List.mem_cons.mp h with rfl | h
    · exact hf n a
    · exact numList_all hf l _ b h

/-- The expression of a spread attribute is not that of an attach tag. -/
theorem number_obj (T : Tmpl Js) {g : Host Site} (hg : g ∈ (number T).1.hosts) {s : Site} (hs : .obj s ∈ g.parts) :
    s.att = false := by
  have h : ∀ p ∈ g.parts, ∀ s, p = .obj s → s.att = false := by
    refine numList_all (f := numHost) (P := fun g => ∀ p ∈ g.parts, ∀ s, p = .obj s → s.att = false) ?_ T.hosts _ g hg
    intro n h
    refine numList_all (f := numPart) (P := fun p => ∀ s, p = .obj s → s.att = false) ?_ h.parts n
    intro n p s hp
    cases p <;> cases hp
    rfl
  exact h _ hs s rfl

/-- After a mount the expression of a spread attribute has been evaluated to its value. -/
theorem mount_obj {b : Bool} {p : Page V H} {T : Tmpl Js} (h2 : (mountOn W b p T).1.phase = .shown) {s : Site}
    (hs : s ∈ (number T).1.sites) (ha : s.att = false) :
    ∃ v, (mountOn W b p T).1.vals s.n = .js v ∧ Value W (mountOn W b p T).1.sc s.e v := by
  obtain ⟨h3, h4, h5⟩ := mount_quiet h2
  have hok := refresh_vals h3 (by rw [h4]; simp)
  obtain ⟨_, _, _, _, p5⟩ := mountOn_parts (W := W) b p T
  have hv : (mountOn W b p T).1.vals = (evalSites W (p.enter W T).sc (p.enter W T).base (fun _ => true)
      (p.enter W T).tmpl.sites (p.enter W T).vals (p.enter W T).heap).1 := by
    rw [h5]
    exact (frame_parts (exec_frame b _ _)).2.2.1.trans (frame_parts (refresh_frame b _ _)).2.2.1
  obtain ⟨h, h', he⟩ := (evalSites_ok _ _ _ (number_nodup T) hok).2 s hs
  rw [hv, p5]
  unfold evalSite at he
  simp only [ha, Bool.false_and, Bool.false_eq_true, ite_false] at he
  cases hr : (W.O.evaluate (hostH (p.enter W T).sc) s.e : HM V H V) h with
  | mk r h2 =>
    rw [hr] at he
    cases r with
    | error e => cases he
    | ok v =>
      refine ⟨v, ?_, h, h2, hr⟩
      exact (Except.ok.inj (congrArg Prod.fst he)).symm

/-- **attach.key, from the spread object**: on a mount without an exception, for a spread attribute of an
    element whose expression has the value `v`, the value `u` of an own property of `v` under an attachment key is
    called once with the element, if it is truthy (`Does`), unless a later item of the start tag has the key too. -/
theorem key_spread {b : Bool} {p : Page V H} {T : Tmpl Js} (hp : Core p) (h1 : (mountOn W b p T).2 = none)
    (h2 : (mountOn W b p T).1.phase = .shown) {j : Nat} {g : Host Site} (hg : (number T).1.hosts[j]? = some g)
    {pre post : List (Part Site)} {s : Site} (hs : g.parts = pre ++ .obj s :: post) :
    let q := (mountOn W b p T).1
    let P := propsAt (propsOf W q.vals q.base q.tmpl.comps) (some g.owner)
    ∃ v, Value W q.sc s.e v ∧ ∀ (k : Nat) (u : V) (l l' : List (PKey × V)), W.own v = l ++ (.att k, u) :: l' →
      (∀ r ∈ l', r.1 ≠ .att k) → (∀ r ∈ post, partValue W q.vals P k r = none) →
      Does W q.sc (W.el (q.hb + j)) u (q.logAt (q.att j k)) (pend none (q.logAt (q.att j k))) := by
  intro q P
  have hgm : g ∈ (number T).1.hosts := List.mem_of_getElem? hg
  have hsm : .obj s ∈ g.parts := by rw [hs]; simp
  have hss : s ∈ (number T).1.sites := by
    unfold Tmpl.sites
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hgm, List.mem_flatMap.mpr ⟨_, hsm, ?_⟩⟩)
    simp [Part.sites]
  obtain ⟨v, hv, hval⟩ := mount_obj h2 hss (number_obj T hgm hsm)
  refine ⟨v, hval, fun k u l l' ho hl hpost => ?_⟩
  obtain ⟨next, hn, _⟩ := mount_view hp h1 h2 hg
  have ht : q.tmpl.hosts[j]? = some g := by
    show (mountOn W b p T).1.tmpl.hosts[j]? = _
    rw [(mountOn_parts (W := W) b p T).1]; exact hg
  have hm := spread_merged ht hn k
  have hu : partValue W q.vals P k (.obj s) = some (.js u) := by
    show getP (ownObj W (q.vals s.n)) _ = _
    rw [show q.vals s.n = .js v from hv]
    exact own_value ho hl
  rw [hs, List.reverse_append, List.reverse_cons, List.append_assoc, List.findSome?_append,
    List.findSome?_eq_none_iff.mpr (fun r hr => hpost r (List.mem_reverse.mp hr))] at hm
  have hm : getP next (.att k) = some (.js u) := by
    rw [hm]
    show Option.or none (List.findSome? _ (.obj s :: pre.reverse)) = _
    rw [List.findSome?_cons, show partValue W (mountOn W b p T).1.vals _ k (.obj s) = _ from hu]
    rfl
  have hk := key_mount hp h1 h2 hn k
  rw [hm] at hk
  exact hk

/-! ## Calls happen in the document -/

/-- Every call of an attachment in the log happened when its element was in the document. -/
def Shown (p : Page V H) : Prop := ∀ e ∈ p.log, ∀ f t as, e.ev = .call f t as → e.live = true

theorem mem_mark {p : Page V H} {x : Nat × Nat} {evs : List (Ev V)} {e : Entry V} (h : e ∈ p.mark x evs) :
    e ∈ p.log ∨ (e.ev ∈ evs ∧ e.id = x ∧ e.live = decide (p.phase = .shown)) := by
  unfold Page.mark at h
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · obtain ⟨ev, h1, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨h1, rfl, rfl⟩

theorem shown_closed : Closed W (Shown (V := V) (H := H)) where
  destroy p y h := by
    cases hk : p.kidAt y with
    | none => rw [destroy_none hk]; exact h
    | some c =>
      rw [destroy_some hk]
      intro e he f t as hc
      rcases mem_mark he with he | ⟨he, _, _⟩
      · exact h e he f t as hc
      · rw [callClean_evs, hc] at he
        cases hg : c.clean with
        | none => rw [hg] at he; cases he
        | some g => rw [hg] at he; cases List.mem_singleton.mp he
  handled _ _ h := h
  phase _ _ h := h
  drop _ h := h

theorem shown_cmd (p : Page V H) (c : Cmd V) (h : Shown p) (hc : c.block = true ∨ p.phase = .shown) :
    Shown (doCmd W p c).1 := by
  cases c with
  | merge i o => exact h
  | destroy y => exact shown_closed.destroy p y h
  | apply y n =>
    have hd := (shown_closed (W := W)).destroy p y h
    cases he : (doCmd W p (.destroy y)).2 with
    | none => rw [apply_ok he]; exact hd
    | some e => rw [apply_err he]; exact hd
  | run y =>
    have hs : p.phase = .shown := hc.resolve_left (by simp [Cmd.block])
    cases hk : p.kidAt y with
    | none => rw [run_none hk]; exact h
    | some c =>
      rw [run_some hk]
      intro e he f t as hc
      rcases mem_mark he with he | ⟨_, _, he⟩
      · exact h e he f t as hc
      · rw [he, hs]; rfl

theorem shown_exec (b : Bool) : ∀ (cs : List (Cmd V)) (p : Page V H), (∀ c ∈ cs, c.block = true) ∨ p.phase = .shown →
    Shown p → Shown (exec W b cs p).1
  | [], _, _, h => h
  | c :: cs, p, hc, h => by
    have h1 := shown_cmd (W := W) p c h (hc.imp (fun h => h c List.mem_cons_self) id)
    unfold exec
    dsimp only
    split
    · exact shown_exec b cs _ (hc.imp (fun h d hd => h d (List.mem_cons_of_mem _ hd)) (doCmd_phase p c).trans) h1
    · exact fail_closed shown_closed b _ _ h1

theorem shown_refresh (b : Bool) (sel : Site → Bool) (p : Page V H) (h : Shown p) : Shown (refresh W b sel p).1 := by
  unfold refresh
  dsimp only
  split
  · exact fail_closed shown_closed b (evaled W sel p) _ h
  · exact shown_exec b _ (evaled W sel p) (.inl fun c hc => (blockPass_mem hc).1) h

theorem shown_mount (b : Bool) (p : Page V H) (T : Tmpl Js) (h : Shown p) : Shown (mountOn W b p T).1 := by
  have hr := shown_refresh (W := W) b (fun _ => true) (p.enter W T) h
  unfold mountOn
  dsimp only
  split
  · exact shown_exec b _ _ (.inr rfl) hr
  · exact hr

theorem shown_step (b : Bool) (m : Mode) (a : Act V) (p : Page V H) (h : Shown p) : Shown (step W b m p a).1 := by
  cases a with
  | write sets =>
    unfold step; dsimp only
    split
    · have hr := shown_refresh (W := W) b (stale W (changed W.O m p.sc sets)) { p with sc := assign p.sc sets } h
      unfold flush; dsimp only
      split
      · rename_i h2; exact shown_exec b _ _ (.inr h2) hr
      · exact hr
    · exact h
  | remove => exact remove_closed shown_closed b p h
  | unmount => exact remove_closed shown_closed false p h
  | swap T =>
    unfold step; dsimp only
    split
    · split
      · exact shown_mount b _ T (remove_closed shown_closed b p h)
      · exact remove_closed shown_closed b p h
    · exact h

/-- **An attachment is called only when its element is in the document**, as an attach tag of the element
    (attach.key, attach.component.spread, attach.call), on every page of `run`, also after exceptions. -/
theorem calls_shown (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V)) :
    ∀ e ∈ (run W b m T sc h k0 as).1.log, ∀ f t args, e.ev = .call f t args → e.live = true := by
  suffices ∀ (as : List (Act V)) (p : Page V H), Shown p → Shown (steps W b m p as).1 from
    this as _ (shown_mount b (blank W sc h k0) T (fun e he => by cases he))
  intro as
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun p h => ih _ (shown_step b m a p h)

/-! ## attach.key.update in a flush that throws -/

/-- An attachment is unchanged, or destroyed. -/
theorem same_kept {p : Page V H} {x : Nat × Nat} (hd : ∀ c, p.kidAt x = some c → c.due = false) :
    Kept W x (fun t => t = p.view x ∨ t = tear W (p.view x)) := by
  refine ⟨fun t ht => .inr ?_, fun t ht => ?_⟩
  · rcases ht with rfl | rfl
    · rfl
    · simp [tear, evClean]
  · rcases ht with rfl | rfl
    · left
      refine Prod.ext ?_ rfl
      show (p.kidAt x).map _ = p.kidAt x
      cases hc : p.kidAt x with
      | none => rfl
      | some c =>
        show some ({ c with due := false } : Kid V) = some c
        rw [← hd c hc]
    · exact .inr rfl

/-- The steps for an attachment whose value is truthy. -/
theorem planHost_about {p : Page V H} {j k : Nat} {prev : Option (Obj V)} {next : Obj V} {n : PV V} (hk : Keyed next)
    (hn : getP next (.att k) = some n) (ht : truthy W n = true) :
    (planHost W p j prev next).filter (Cmd.about (p.hb + j, k)) =
      if isNew W prev k n then [.apply (p.hb + j, k) n] else [] := by
  unfold planHost planAtt
  rw [List.filter_cons_of_neg (by simp [Cmd.about]), List.filter_append, planProps_about _ _ _ _ hk, hn]
  have : (((((p.keys.filter (·.1 = p.hb + j)).map (·.2)).filter (gone W next)).map
      (fun k => (Cmd.destroy (p.hb + j, k) : Cmd V))).filter (Cmd.about (p.hb + j, k))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc ha
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hc
    have he : k = k' := by simpa [Cmd.about] using ha
    have hg := (List.mem_filter.mp hk').2
    rw [← he] at hg
    unfold gone at hg
    rw [hn] at hg
    simp [ht] at hg
  rw [this, List.nil_append]

theorem hostObjs_keyed {vals : Nat → PV V} {b j : Nat} {T : Tmpl Site} {next : Obj V}
    (h : (hostObjs W vals b T)[j]? = some next) : Keyed next := by
  obtain ⟨g, _, rfl⟩ := hostObjs_get h
  exact keyed_host _ _ _

theorem flush_vals_eq (b : Bool) (cs : List String) (p : Page V H) :
    (flush W b cs p).1.vals = (evaled W (stale W cs) p).vals := by
  have hf := frame_parts (refresh_frame (W := W) b (stale W cs) p)
  unfold flush
  dsimp only
  split
  · exact (frame_parts (exec_frame (W := W) b _ _)).2.2.1.trans hf.2.2.1
  · exact hf.2.2.1

/-- **attach.key.update, the same value, in any flush**: also when something in the flush throws, an attachment
    whose value is strictly equal to the previous one is not called again; it is unchanged, or it is destroyed
    with its element or by the end of the page. (`next` is the merged object of the values after the flush.) -/
theorem key_update_same_any {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p) (hsh : p.phase = .shown)
    {j k : Nat} {s : HostSt V} {prev next : Obj V} (hs : p.hosts[j]? = some s) (hpr : s.obj = some prev)
    (hn : (hostObjs W (flush W b cs p).1.vals p.base p.tmpl)[j]? = some next) {n o : PV V}
    (h3 : getP next (.att k) = some n) (h4 : getP prev (.att k) = some o) (ht : truthy W n = true)
    (he : strictEq W n o = true)
    (hown : ∀ c, p.kidAt (p.att j k) = some c → (fnDeps W c.fn ++ c.own).any cs.contains = false) :
    (flush W b cs p).1.view (p.att j k) = p.view (p.att j k) ∨
      (flush W b cs p).1.view (p.att j k) = tear W (p.view (p.att j k)) := by
  have hk : Kept W (p.att j k) (fun t => t = p.view (p.att j k) ∨ t = tear W (p.view (p.att j k))) :=
    same_kept (fun c hc => hp.due hsh c (kidAt_some hc).1)
  rw [flush_vals_eq] at hn
  have hab : (blockPass W (evaled W (stale W cs) p)).filter (Cmd.about (p.att j k)) = [] := by
    have h := blockPass_about (W := W) (evaled W (stale W cs) p) j k s next hs hn
    have h' := planHost_about (p := evaled W (stale W cs) p) (j := j) (prev := s.obj) (hostObjs_keyed hn) h3 ht
    have hi : isNew W s.obj k n = false := by unfold isNew; rw [hpr]; dsimp only; rw [h4]; simp [he]
    rw [hi] at h'
    exact h.trans h'
  have h1 : (refresh W b (stale W cs) p).1.view (p.att j k) = p.view (p.att j k) ∨
      (refresh W b (stale W cs) p).1.view (p.att j k) = tear W (p.view (p.att j k)) := by
    unfold refresh
    dsimp only
    split
    · exact fail_kept hk b (evaled W (stale W cs) p) _ (.inl rfl)
    · refine exec_kept hk b _ (evaled W (stale W cs) p) (fun c hc r hr => ?_) (.inl rfl)
      have : c.about (p.att j k) = false := by
        simpa using List.filter_eq_nil_iff.mp hab c hc
      rw [doCmd_other r c this]; exact hr
  unfold flush
  dsimp only
  split
  · refine exec_kept hk b _ _ (fun c hc r hr => ?_) h1
    cases hca : c.about (p.att j k) with
    | false => rw [doCmd_other r c hca]; exact hr
    | true =>
      exfalso
      unfold userPass at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have hdx : p.att j k = d.id := by simpa [Cmd.about] using hca
      obtain ⟨hdm, hdw⟩ := List.mem_filter.mp hd
      have hcore := refresh_core (W := W) (b := b) (sel := stale W cs) hp.core hp.hosts
      have hkd := kidAt_of_mem hcore.listed.1 hdm
      rw [← hdx] at hkd
      rcases h1 with h1 | h1
      · have hc : p.kidAt (p.att j k) = some d := (congrArg Prod.fst h1).symm.trans hkd
        unfold wants at hdw
        rw [hown d hc, hp.due hsh d (kidAt_some hc).1] at hdw
        cases hdw
      · have := congrArg Prod.fst h1
        rw [show (refresh W b (stale W cs) p).1.kidAt (p.att j k) = none from this] at hkd
        cases hkd
  · exact h1

/-- Steps of which only one, `apply x n`, concerns the attachment `x`, whose cleanup throws. -/
theorem exec_throws (b : Bool) {x : Nat × Nat} {n : PV V} {c : Kid V} (hd : c.due = false)
    (ht : ∀ sc h, (callClean W.O (hostH sc) c.clean h).2.2 ≠ none) : ∀ (cs : List (Cmd V)) (p : Page V H),
    cs.filter (Cmd.about x) = [.apply x n] → p.kidAt x = some c →
    ((exec W b cs p).1.view x = p.view x ∨ (exec W b cs p).1.view x = tear W (p.view x)) ∧
      ((exec W b cs p).2 ≠ none ∨ (exec W b cs p).1.phase = .gone)
  | [], _, h, _ => by cases h
  | d :: cs, p, h, hc => by
    have hk : Kept W x (fun t => t = p.view x ∨ t = tear W (p.view x)) :=
      same_kept (fun c' hc' => by rw [hc] at hc'; cases hc'; exact hd)
    cases hda : d.about x with
    | true =>
      rw [List.filter_cons_of_pos hda] at h
      have hde : d = .apply x n := (List.cons.inj h).1
      subst hde
      cases he : (callClean W.O (hostH p.sc) c.clean p.heap).2.2 with
      | none => exact absurd he (ht _ _)
      | some e =>
        obtain ⟨h1, h2⟩ := key_update_throws b p x n cs hc he
        refine ⟨.inr ?_, h2⟩
        rw [h1]
        unfold tear Page.view
        rw [hc]; rfl
    | false =>
      rw [List.filter_cons_of_neg (by simp [hda])] at h
      have hv := doCmd_other (W := W) p d hda
      unfold exec
      dsimp only
      split
      · have := exec_throws b hd ht cs (doCmd W p d).1 h ((congrArg Prod.fst hv).trans hc)
        rw [hv] at this
        exact this
      · exact ⟨fail_kept hk b _ _ (.inl hv), fail_ends _ _ _⟩

/-- **attach.key.update, an exception of the cleanup, in a flush**: if the function that the attachment returned
    throws, and the merged object has another truthy value under the key, that value is not called: the
    attachment is unchanged (something threw before) or destroyed, and the flush throws or the boundary has
    destroyed the element. -/
theorem key_update_throws_flush {b : Bool} {cs : List String} {p : Page V H} (hp : Inv p) (hsh : p.phase = .shown)
    {j k : Nat} {s : HostSt V} {next : Obj V} (hs : p.hosts[j]? = some s)
    (hn : (hostObjs W (flush W b cs p).1.vals p.base p.tmpl)[j]? = some next) {n : PV V}
    (h3 : getP next (.att k) = some n) (ht : truthy W n = true) (hi : isNew W s.obj k n = true) {c : Kid V}
    (hc : p.kidAt (p.att j k) = some c) (hthrow : ∀ sc h, (callClean W.O (hostH sc) c.clean h).2.2 ≠ none) :
    ((flush W b cs p).1.view (p.att j k) = p.view (p.att j k) ∨
      (flush W b cs p).1.view (p.att j k) = tear W (p.view (p.att j k))) ∧
      ((flush W b cs p).2 ≠ none ∨ (flush W b cs p).1.phase = .gone) := by
  have hd := hp.due hsh c (kidAt_some hc).1
  have hk : Kept W (p.att j k) (fun t => t = p.view (p.att j k) ∨ t = tear W (p.view (p.att j k))) :=
    same_kept (fun c hc => hp.due hsh c (kidAt_some hc).1)
  rw [flush_vals_eq] at hn
  have hab : (blockPass W (evaled W (stale W cs) p)).filter (Cmd.about (p.att j k)) = [.apply (p.att j k) n] := by
    have h := blockPass_about (W := W) (evaled W (stale W cs) p) j k s next hs hn
    have h' := planHost_about (p := evaled W (stale W cs) p) (j := j) (prev := s.obj) (hostObjs_keyed hn) h3 ht
    rw [hi] at h'
    exact h.trans h'
  have h1 : ((refresh W b (stale W cs) p).1.view (p.att j k) = p.view (p.att j k) ∨
      (refresh W b (stale W cs) p).1.view (p.att j k) = tear W (p.view (p.att j k))) ∧
      ((refresh W b (stale W cs) p).2 ≠ none ∨ (refresh W b (stale W cs) p).1.phase = .gone) := by
    unfold refresh
    dsimp only
    split
    · exact ⟨fail_kept hk b (evaled W (stale W cs) p) _ (.inl rfl), fail_ends _ _ _⟩
    · exact exec_throws b hd hthrow _ (evaled W (stale W cs) p) hab hc
  unfold flush
  dsimp only
  split
  · rename_i h4 h5
    rcases h1.2 with h | h
    · exact absurd h4 h
    · rw [h] at h5; cases h5
  · exact h1

/-! ## Which elements receive an attach tag -/

/-- The component at position `i` has the property of the attach tag `n` among its props: its tag has the
    attach tag, or it has a spread of the props object, a rest object, `$$props` or `$$restProps` of the
    component that contains it, and that one has the property. -/
inductive Has (T : Tmpl Site) (n : Nat) : Nat → Prop where
  | tag {i : Nat} {c : Comp Site} {s : Site} : T.comps[i]? = some c → .attach s ∈ c.items → s.n = n → Has T n i
  | pass {i j : Nat} {c : Comp Site} {w : View} : T.comps[i]? = some c → c.parent = some j → j < i →
      .part (.view w) ∈ c.items → Has T n j → Has T n i

theorem getsOf_get (n : Nat) (cs : List (Comp Site)) : (getsOf n cs).length = cs.length ∧
    ∀ i c, cs[i]? = some c → (getsOf n cs).getD i false =
      c.items.any (CItem.gives n (at? ((getsOf n cs).take i) c.parent)) := by
  unfold getsOf
  suffices ∀ (cs : List (Comp Site)) (gs : List Bool), ∃ l,
      cs.foldl (fun gs c => gs ++ [c.items.any (CItem.gives n (at? gs c.parent))]) gs = gs ++ l ∧ l.length = cs.length ∧
      ∀ i c, cs[i]? = some c → l.getD i false = c.items.any (CItem.gives n (at? ((gs ++ l).take (gs.length + i)) c.parent)) by
    obtain ⟨l, h1, h2, h3⟩ := this cs []
    rw [h1]
    refine ⟨by simpa using h2, fun i c hc => ?_⟩
    simpa using h3 i c hc
  intro cs
  induction cs with
  | nil => exact fun gs => ⟨[], by simp, rfl, fun i c h => by simp at h⟩
  | cons d cs ih =>
    intro gs
    obtain ⟨l, h1, h2, h3⟩ := ih (gs ++ [d.items.any (CItem.gives n (at? gs d.parent))])
    refine ⟨d.items.any (CItem.gives n (at? gs d.parent)) :: l, ?_, by simp [h2], fun i c hc => ?_⟩
    · rw [List.foldl_cons, h1, List.append_assoc]; rfl
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        simp
      | succ i =>
        have := h3 i c (by simpa using hc)
        rw [List.length_append, List.append_assoc] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem at_take {gs : List Bool} {i : Nat} {o : Option Nat} :
    at? (gs.take i) o = true ↔ ∃ j, o = some j ∧ j < i ∧ at? gs (some j) = true := by
  cases o with
  | none => simp [at?]
  | some j =>
    unfold at?
    dsimp only
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases h : j < i <;> simp [h]

theorem has_iff (T : Tmpl Site) (n i : Nat) : at? (getsOf n T.comps) (some i) = true ↔ Has T n i := by
  obtain ⟨hlen, hget⟩ := getsOf_get n T.comps
  constructor
  · induction i using Nat.strongRecOn with
    | _ i ih =>
      intro h
      have h : (getsOf n T.comps).getD i false = true := h
      cases hc : T.comps[i]? with
      | none =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; exact List.getElem?_eq_none_iff.mp hc)] at h
        cases h
      | some c =>
        rw [hget i c hc, List.any_eq_true] at h
        obtain ⟨it, hi, hg⟩ := h
        cases it with
        | attach s => exact .tag hc hi (of_decide_eq_true hg)
        | part q =>
          cases q with
          | view w =>
            obtain ⟨j, hj, hlt, hh⟩ := at_take.mp hg
            exact .pass hc hj hlt hi (ih j hlt hh)
          | attr => cases hg
          | obj => cases hg
  · intro h
    induction h with
    | tag hc hi hn => exact getsOf_attach n _ _ _ _ hc hi hn
    | pass hc hj hlt hi _ ih =>
      show (getsOf n T.comps).getD _ false = true
      rw [hget _ _ hc, List.any_eq_true]
      exact ⟨_, hi, at_take.mpr ⟨_, hj, hlt, ih⟩⟩

/-- **An element receives an attach tag** exactly if it has a spread of a view of the props object of its
    component, and that component has the property (`Has`): what `component_spread`, `component_update`,
    `component_stable` and `component_unused` assume. -/
theorem receives_iff (T : Tmpl Site) (n : Nat) (g : Host Site) :
    receives T n g = true ↔ (∃ w, .view w ∈ g.parts) ∧ Has T n g.owner := by
  unfold receives
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hg⟩
    cases q with
    | view w => exact ⟨⟨w, hq⟩, (has_iff T n _).mp hg⟩
    | attr => cases hg
    | obj => cases hg
  · rintro ⟨⟨w, hw⟩, h⟩
    exact ⟨_, hw, (has_iff T n _).mpr h⟩

theorem has_site {T : Tmpl Site} {n i : Nat} (h : Has T n i) : ∃ s ∈ T.sites, s.n = n := by
  induction h with
  | tag hc hi hn =>
    refine ⟨_, ?_, hn⟩
    unfold Tmpl.sites
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hc, List.mem_flatMap.mpr ⟨_, hi, ?_⟩⟩)
    simp [CItem.sites]
  | pass _ _ _ _ _ ih => exact ih

/-! ## attach.component.unused, for the whole page -/

/-- Nothing has happened under the keys that no instance has yet, nor under those of this instance on elements
    that are not its own. -/
structure Tidy (p : Page V H) : Prop where
  fresh : ∀ x, p.next ≤ x.2 → p.view x = (none, [])
  own : ∀ x, p.base ≤ x.2 → ¬ (p.hb ≤ x.1 ∧ x.1 < p.hb + p.hosts.length) → p.view x = (none, [])

/-- A key of a merged object is older than those of the next instance. -/
theorem merged_key {b0 : Nat} (hW : OldKeys W b0) {p : Page V H} (hk : Keys b0 p) {vals : Nat → PV V} {j k : Nat}
    {next : Obj V} {n : PV V} (hn : (hostObjs W vals p.base p.tmpl)[j]? = some next) (h : getP next (.att k) = some n) :
    k < p.next ∨ k < p.base := by
  by_cases hb : k < p.base
  · exact .inr hb
  · left
    obtain ⟨g, _, rfl⟩ := hostObjs_get hn
    have e : k = p.base + (k - p.base) := by omega
    rw [e, getP_host (k - p.base) hW hk.new p.tmpl g] at h
    split at h
    · rename_i hr
      obtain ⟨s, hs, hsn⟩ := has_site ((receives_iff _ _ _).mp hr).2
      have := hk.lt s hs
      omega
    · cases h

theorem refresh_stays {b : Bool} {sel : Site → Bool} {p : Page V H} {x : Nat × Nat} (h : p.view x = (none, []))
    (hx : ∀ j next n, (hostObjs W (evaled W sel p).vals p.base p.tmpl)[j]? = some next → j < p.hosts.length →
      x = p.att j x.2 → getP next (.att x.2) = some n → False) : (refresh W b sel p).1.view x = (none, []) := by
  unfold refresh
  dsimp only
  split
  · exact fail_kept (empty_kept _) b (evaled W sel p) _ h
  · refine exec_kept (empty_kept _) b _ (evaled W sel p) (fun c hc r hr => ?_) h
    cases c with
    | merge i o => exact hr
    | destroy y => exact destroy_kept (empty_kept _) r y hr
    | run y => have := (blockPass_mem hc).1; cases this
    | apply y u =>
      rw [apply_view]
      split
      · rename_i hxy
        subst hxy
        obtain ⟨j, t, next, ht, hn, hy, hg, _⟩ := blockPass_apply hc
        exact (hx j next u hn (List.getElem?_eq_some_iff.mp ht).1 hy hg).elim
      · exact hr

theorem tidy_refresh {b0 : Nat} (hW : OldKeys W b0) {b : Bool} {sel : Site → Bool} {p : Page V H} (hk : Keys b0 p)
    (hb : p.base ≤ p.next) (h : Tidy p) : Tidy (refresh W b sel p).1 := by
  obtain ⟨_, _, _, f4, f5, f6, _, f8⟩ := frame_parts (refresh_frame (W := W) b sel p)
  refine ⟨fun x hx => ?_, fun x hx ho => ?_⟩
  · rw [f5] at hx
    have hx : p.next ≤ x.2 := hx
    refine refresh_stays (h.fresh x hx) fun j next n hn _ _ hg => ?_
    have := merged_key hW hk hn hg
    omega
  · rw [f4] at hx
    rw [f6, f8] at ho
    refine refresh_stays (h.own x hx ho) fun j next n _ hj hx' _ => ho ?_
    have : x.1 = p.hb + j := congrArg Prod.fst hx'
    show p.hb ≤ x.1 ∧ x.1 < p.hb + p.hosts.length
    omega

theorem tidy_user {b : Bool} {cs : List String} {p : Page V H} (h : Tidy p) : Tidy (exec W b (userPass W cs p) p).1 := by
  obtain ⟨_, _, _, f4, f5, f6, _, f8⟩ := frame_parts (exec_frame (W := W) b (userPass W cs p) p)
  refine ⟨fun x hx => userPass_empty (h.fresh x (by rw [← f5]; exact hx)), fun x hx ho => userPass_empty (h.own x ?_ ?_)⟩
  · rw [← f4]; exact hx
  · rw [← f6, ← f8]; exact ho

theorem tidy_remove (b : Bool) {p : Page V H} (h : Tidy p) : Tidy (remove W b p).1 := by
  obtain ⟨_, _, _, f4, f5, f6, _, f8⟩ := frame_parts (remove_frame (W := W) b p)
  refine ⟨fun x hx => remove_kept (empty_kept x) b p (h.fresh x (by rw [← f5]; exact hx)),
    fun x hx ho => remove_kept (empty_kept x) b p (h.own x ?_ ?_)⟩
  · rw [← f4]; exact hx
  · rw [← f6, ← f8]; exact ho

theorem tidy_mount {b0 : Nat} (hW : OldKeys W b0) (b : Bool) {p : Page V H} (T : Tmpl Js) (hb : b0 ≤ p.next)
    (h : ∀ x, p.next ≤ x.2 → p.view x = (none, [])) : Tidy (mountOn W b p T).1 := by
  have hk : Keys b0 (p.enter W T) := ⟨number_nodup T, fun s hs => by
    have := number_lt T hs
    show p.next + s.n < p.next + (number T).2
    omega, hb⟩
  have he : Tidy (p.enter W T) :=
    ⟨fun x hx => h x (Nat.le_trans (Nat.le_add_right _ _) hx), fun x hx _ => h x hx⟩
  have hr := tidy_refresh hW (b := b) (sel := fun _ => true) hk (Nat.le_add_right _ _) he
  unfold mountOn
  dsimp only
  split
  · exact tidy_user (p := { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown }) ⟨hr.fresh, hr.own⟩
  · exact ⟨hr.fresh, hr.own⟩

theorem tidy_step {b0 : Nat} (hW : OldKeys W b0) (b : Bool) (m : Mode) (a : Act V) {p : Page V H}
    (hk : Keys b0 p ∧ b0 ≤ p.next) (hb : p.base ≤ p.next) (h : Tidy p) :
    Tidy (step W b m p a).1 ∧ (step W b m p a).1.base ≤ (step W b m p a).1.next := by
  refine ⟨?_, ?_⟩
  · cases a with
    | write sets =>
      unfold step; dsimp only
      split
      · have hr := tidy_refresh hW (b := b) (sel := stale W (changed W.O m p.sc sets))
          (p := { p with sc := assign p.sc sets }) ⟨hk.1.nodup, hk.1.lt, hk.1.new⟩ hb ⟨h.fresh, h.own⟩
        unfold flush; dsimp only
        split
        · exact tidy_user hr
        · exact hr
      · exact ⟨h.fresh, h.own⟩
    | remove => exact tidy_remove b h
    | unmount => exact tidy_remove false h
    | swap T =>
      unfold step; dsimp only
      split
      · split
        · have hf := (frame_parts (remove_frame (W := W) b p)).2.2.2.2.1
          exact tidy_mount hW b T (by rw [hf]; exact hk.2) (tidy_remove b h).fresh
        · exact tidy_remove b h
      · exact h
  · rcases component_keys_instance (W := W) b m p a with h' | ⟨T, _, _, h2, h3⟩
    · rw [h'.2.1, h'.2.2]; exact hb
    · rw [h2, h3]; exact Nat.le_add_right _ _

theorem tidy_run (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    (hW : OldKeys W k0) : Tidy (run W b m T sc h k0 as).1 := by
  suffices ∀ (as : List (Act V)) (p : Page V H), Keys k0 p ∧ k0 ≤ p.next → p.base ≤ p.next → Tidy p →
      Tidy (steps W b m p as).1 by
    refine this as _ (keys_mount b (blank W sc h k0) T (Nat.le_refl _)) ?_
      (tidy_mount hW b T (Nat.le_refl _) (fun _ _ => rfl))
    obtain ⟨_, h2, h3, _⟩ := mountOn_parts (W := W) b (blank W sc h k0) T
    rw [h2, h3]; exact Nat.le_add_right _ _
  intro as
  induction as with
  | nil => exact fun _ _ _ h => h
  | cons a as ih =>
    intro p hk hb h
    have := tidy_step hW b m a hk hb h
    exact ih _ (keys_step b m a hk) this.2 this.1

/-- **attach.component.unused, for the whole page**: if no element with a spread of the props is in a component
    that has the property of an attach tag, the log has no event under the key of the tag, on any element of
    this or of an earlier instance: the attachment is never called. -/
theorem component_never (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    (hW : OldKeys W k0) {n : Nat}
    (hu : ∀ g ∈ (run W b m T sc h k0 as).1.tmpl.hosts, (∃ w, .view w ∈ g.parts) →
      ¬ Has (run W b m T sc h k0 as).1.tmpl n g.owner) :
    ∀ e ∈ (run W b m T sc h k0 as).1.log, e.id.2 ≠ (run W b m T sc h k0 as).1.base + n := by
  intro e he hx
  have hnone : (run W b m T sc h k0 as).1.logAt e.id = [] := by
    by_cases ho : (run W b m T sc h k0 as).1.hb ≤ e.id.1 ∧
        e.id.1 < (run W b m T sc h k0 as).1.hb + (run W b m T sc h k0 as).1.hosts.length
    · have hi := inv_run (W := W) b m T sc h k0 as
      have hj : e.id.1 - (run W b m T sc h k0 as).1.hb < (run W b m T sc h k0 as).1.tmpl.hosts.length := by
        rw [← hi.len]; omega
      have hg := List.getElem?_eq_getElem hj
      have hr : receives (run W b m T sc h k0 as).1.tmpl n (run W b m T sc h k0 as).1.tmpl.hosts[
          e.id.1 - (run W b m T sc h k0 as).1.hb] = false := by
        rw [Bool.eq_false_iff]
        intro hr
        obtain ⟨h1, h2⟩ := (receives_iff _ _ _).mp hr
        exact hu _ (List.getElem_mem hj) h1 h2
      have := component_unused b m T sc h k0 as hW hg hr
      have hid : e.id = (run W b m T sc h k0 as).1.att (e.id.1 - (run W b m T sc h k0 as).1.hb)
          ((run W b m T sc h k0 as).1.base + n) := by
        refine Prod.ext ?_ hx
        show e.id.1 = _ + (e.id.1 - _)
        omega
      rw [hid]; exact this
    · exact congrArg Prod.snd ((tidy_run b m T sc h k0 as hW).own e.id (by omega) ho)
  have hm : e.ev ∈ (run W b m T sc h k0 as).1.logAt e.id := by
    unfold Page.logAt
    exact List.mem_filterMap.mpr ⟨e, he, by simp⟩
  rw [hnone] at hm
  cases hm

/-! ## The function `PV.wrap` -/

/-- **The other form of the property of an attach tag** (Annex E): the first run of its effect evaluates the
    expression, and then does what the effect of an attach tag of the element with that value does, also when
    the call throws or the value is not callable; for a falsy value it does nothing. -/
theorem wrap_runs_as_tag (sc : Scope V) (el v : V) (x : Nat × Nat) (k : Nat) (h h' : H) (e : Js) (d : Bool)
    (he : (W.O.evaluate (hostH sc) e : HM V H V) h = (.ok v, h')) :
    let q := runKid W sc el ⟨x, .wrap k e, none, [], d⟩ h
    let r := Pkg14ElementDirectives07.runTag W.O (hostH sc) el
      ⟨e, v, if W.O.toBoolean v then some ⟨v, none, d⟩ else none⟩ h'
    q.evs = r.evs ∧ q.heap = r.heap ∧ q.err = r.err ∧ q.clean = r.att.cleanup? := by
  cases ht : W.O.toBoolean v with
  | false =>
    simp [runKid, callClean, callPV, he, ht, Pkg14ElementDirectives07.runTag, Pkg14ElementDirectives07.Att.cleanup?]
  | true =>
    have hk := kid_runs_as_tag (W := W) sc el v ⟨x, .js v, none, [], d⟩ h' e d rfl
    simp only [ite_true]
    have hr : runKid W sc el ⟨x, .wrap k e, none, [], d⟩ h = runKid W sc el ⟨x, .js v, none, [], d⟩ h' := by
      simp [runKid, callClean, callPV, he, ht]
    rw [hr]
    exact hk

end

end SvelteRender.Pkg14ElementDirectives08
