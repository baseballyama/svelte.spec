/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: the requirements on `svelte:head` and title elements on the client
  (sec-svelte-head-client, sec-svelte-head-title-client), for every template, every state that operations produce (`Reach`) and all values.

  * svelte-head.client.insert: `mount_head`, `head_only`, `head_order`;
  * svelte-head.client.order: `head_order`, `head_before`, `head_sorted`;
  * svelte-head.client.destroy: `unmount_head`, `flush_destroy`;
  * svelte-head.title.client: `title_current`, `title_updated`, `title_shown`, `title_mount`;
  * svelte-head.title.client-several: `title_mount`, `first_runs`, `title_shown`;
  * svelte-head.title.client-unchanged: `title_unchanged`;
  * svelte-head.title.nullish: `title_nullish`, `titleText_value`;
  * svelte-head.title.no-reset: `unmount_title`, `flush_title_kept`, `destroyed_silent`.

  More theorems are in `Pkg16SpecialElements06Shown.lean`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06State

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Where the nodes are -/

/-- Two different boxes have no node in common. -/
theorem box_disjoint {is : List Inst} (h : (idsL is).Nodup) {b c : Slot × List Nat} (hb : b ∈ boxesL is) (hc : c ∈ boxesL is) {x : Nat}
    (hx : x ∈ b.2) (hy : x ∈ c.2) : b = c := by
  have h1 : ((boxesL is).flatMap (·.2)).Nodup := by
    rw [List.nodup_iff_count]; intro y
    have := placedL_le y is; have := count_le_one h y; omega
  clear h
  generalize boxesL is = B at hb hc h1
  induction B with
  | nil => cases hb
  | cons d L ih =>
    rw [List.flatMap_cons, List.nodup_append] at h1
    rcases List.mem_cons.1 hb with rfl | hb' <;> rcases List.mem_cons.1 hc with rfl | hc'
    · rfl
    · exact absurd rfl (h1.2.2 x hx x (List.mem_flatMap.2 ⟨c, hc', hy⟩))
    · exact absurd rfl (h1.2.2 x hy x (List.mem_flatMap.2 ⟨b, hb', hx⟩))
    · exact ih hb' hc' h1.2.1

/-- A node of `document.head` or of the target is one of another program, or one in the content of a box. -/
theorem kids_mem {T : List Inst} {D : Dom} (i : Inv T D) {q : Nat} (hq : q < 2) {n : Nat} (hn : n ∈ D.kids q) :
    Slot.host n ∈ D.hist q ∨ ∃ s l, s ∈ D.hist q ∧ (s, l) ∈ boxesL T ∧ n ∈ l := by
  rw [i.hist q hq, List.mem_flatMap] at hn
  obtain ⟨s, hs, hn⟩ := hn
  by_cases hh : ∃ m, s = .host m
  · obtain ⟨m, rfl⟩ := hh
    simp only [look, List.mem_singleton] at hn; subst hn; exact .inl hs
  · have hh' : ∀ m, s ≠ .host m := fun m e => hh ⟨m, e⟩
    by_cases he : ∃ l, (s, l) ∈ boxesL T
    · obtain ⟨l, hl⟩ := he
      rw [look_mem i.nd hl hh'] at hn; exact .inr ⟨s, l, hs, hl, hn⟩
    · rw [look_none (fun l hl => he ⟨l, hl⟩) hh'] at hn; cases hn

/-- **The content of `svelte:head` is in `document.head` only** (svelte-head.client.insert): in every state that operations produce,
    each node of the content of an instantiated `svelte:head` element, whether a mount or a later update instantiated it, is a child node of `document.head`, and neither of
    the target nor of an element that the program created. -/
theorem head_only {W : World} (h : Reach W) {a : Nat} {l : List Nat} (hb : (Slot.seg a, l) ∈ boxesL W.roots) {n : Nat} (hn : n ∈ l) :
    n ∈ W.doc.dom.kids 0 ∧ n ∉ W.doc.dom.kids 1 ∧ ∀ e l', (Slot.el e, l') ∈ boxesL W.roots → n ∉ W.doc.dom.kids e := by
  have i := (reach_ok h).inv
  refine ⟨?_, fun m => ?_, fun e l' he m => ?_⟩
  · rw [i.hist 0 (by decide)]
    exact List.mem_flatMap.2 ⟨.seg a, i.segs a l hb, by rw [look_mem i.nd hb (by simp)]; exact hn⟩
  · rcases kids_mem i (by decide) m with hs | ⟨s, l', hs, hl, hn'⟩
    · obtain ⟨r, e⟩ := i.tgt _ hs; cases e
    · obtain ⟨r, rfl⟩ := i.tgt s hs
      cases box_disjoint i.nd hb hl hn hn'
  · rw [i.els e l' he] at m
    cases box_disjoint i.nd hb he hn m

theorem setTitle_lab (P : Doc) (s : String) {n : Nat} (h : n < P.dom.next) : (P.setTitle s).dom.lab n = P.dom.lab n := by
  simp only [Doc.setTitle]; split
  · rfl
  · simp only [Dom.append]; rw [ite_eq_right (by omega)]

theorem mount_lab (W : World) (hyd : Bool) (body : List Node) {n : Nat} (h : n < (W.mounted body).2.next) :
    (W.mount hyd body).doc.dom.lab n = (W.mounted body).2.lab n := by
  unfold World.mount
  simp only
  split
  · split
    · rfl
    · exact setTitle_lab { W.doc with dom := (W.mounted body).2 } _ h
  · rfl

/-- **A mount inserts the content of `svelte:head` after everything that `document.head` has** (svelte-head.client.insert): the nodes `ns` come after all
    nodes of `document.head`, and they are the content of the `svelte:head` elements that the template gives (`outN`), in the order of these elements; the
    target gets the other nodes of the component, and none of `ns`. (`hs` is empty, or for a hydration the `title` element of the server output.) -/
theorem mount_head {W : World} (h : Reach W) (hyd : Bool) (body : List Node) :
    ∃ ns ts hs, (step W (.mount hyd body)).doc.dom.kids 0 = W.doc.dom.kids 0 ++ ns ++ hs ∧
      (step W (.mount hyd body)).doc.dom.kids 1 = W.doc.dom.kids 1 ++ ts ∧
      (step W (.mount hyd body)).doc.dom.labels ns = (outN W.env (.comp body)).head ∧
      (step W (.mount hyd body)).doc.dom.labels ts = (outN W.env (.comp body)).here ∧
      (∀ n ∈ ns, n ∉ (step W (.mount hyd body)).doc.dom.kids 1) ∧ (hyd = false → hs = []) := by
  have i := (reach_ok h).inv
  have m := mounted_mk i body
  have im := inv_mount i m
  obtain ⟨_, e2, _, _, _, hs, _, _, e6, e7, e8, _⟩ := mount_eq i hyd body
  have hn : W.doc.dom.next + 1 ≤ (W.mounted body).2.next := m.next
  have hnew : ∀ x ∈ idsL (W.mounted body).1, x < (W.mounted body).2.next := fun x hx => (m.new x hx).2
  show ∃ ns ts hs, (W.mount hyd body).doc.dom.kids 0 = _ ∧ (W.mount hyd body).doc.dom.kids 1 = _ ∧ (W.mount hyd body).doc.dom.labels ns = _ ∧
    (W.mount hyd body).doc.dom.labels ts = _ ∧ (∀ n ∈ ns, n ∉ (W.mount hyd body).doc.dom.kids 1) ∧ _
  refine ⟨headNodes (W.mounted body).1, domsL (W.mounted body).1 ++ [W.doc.dom.next], hs.map Slot.num, ?_, ?_, ?_, ?_, ?_, fun e => by simp [e7 e]⟩
  · rw [e6, im.2.1]
  · rw [e8, im.2.2]
  · rw [labels_congr fun n hx => mount_lab W hyd body (hnew n (headNodes_ids hx))]; exact m.head
  · have hr : (W.mounted body).2.lab W.doc.dom.next = none := by
      rw [m.lab _ (Nat.lt_succ_self _)]; simp [Dom.append]
    rw [labels_append, labels_congr fun n hx => mount_lab W hyd body (hnew n (domsL_ids _ n hx)), m.here,
      labels_none (by rw [mount_lab W hyd body (by omega)]; exact hr), List.append_nil]
  · intro n hx hx1
    obtain ⟨a, l, hb, hl⟩ := mem_headNodes.1 hx
    have hb' : (Slot.seg a, l) ∈ boxesL (step W (.mount hyd body)).roots := by
      show _ ∈ boxesL (W.mount hyd body).roots
      rw [e2, boxesL_append]; simp [boxesL, boxes, hb]
    exact (head_only (.step h (.mount hyd body)) hb' hl).2.1 hx1

/-! ## The order of the content -/

/-- **`document.head` is the sequence of what was put into it, each with its present content at its place**
    (svelte-head.client.order, svelte-head.client.insert). `hist 0` lists what was put there, in the order of `document.head`; each is there once. An
    operation leaves this list and adds to its end the `svelte:head` elements that it instantiates (`new`), so their content comes after every node that `document.head`
    has, and the content of the others changes at its place. (Only an insertion by another program at the start adds something before it.) -/
theorem head_order {W : World} (h : Reach W) (o : Op) :
    ∃ pre new, (step W o).doc.dom.hist 0 = pre ++ W.doc.dom.hist 0 ++ new ∧ ((∀ lab, o ≠ .host true lab) → pre = []) ∧
      W.doc.dom.kids 0 = (W.doc.dom.hist 0).flatMap (look W.roots) ∧
      (step W o).doc.dom.kids 0 = pre.flatMap (look (step W o).roots) ++ (W.doc.dom.hist 0).flatMap (look (step W o).roots) ++
        new.flatMap (look (step W o).roots) ∧
      ((step W o).doc.dom.hist 0).Nodup := by
  have i := (reach_ok h).inv
  have i' := (reach_ok (.step h o)).inv
  have key : ∃ pre new, (step W o).doc.dom.hist 0 = pre ++ W.doc.dom.hist 0 ++ new ∧ ((∀ lab, o ≠ .host true lab) → pre = []) := by
    cases o with
    | set x v => exact ⟨[], [], by simp [step], fun _ => rfl⟩
    | last a => exact ⟨[], [], by simp [step], fun _ => rfl⟩
    | unmount a => exact ⟨[], [], by simp [step, World.unmount, Dom.remove], fun _ => rfl⟩
    | host first lab =>
      cases first with
      | true => exact ⟨[.host W.doc.dom.next], [], by simp [step, Dom.prepend], fun e => absurd rfl (e lab)⟩
      | false => exact ⟨[], [.host W.doc.dom.next], by simp [step, Dom.append], fun _ => rfl⟩
    | flush =>
      obtain ⟨_, _, _, _, _, _, ⟨hs, e, _⟩, _⟩ := flush_eq i
      obtain ⟨⟨new, e', _⟩, _⟩ := (trav_ok i).1.hist
      exact ⟨[], new ++ hs, by show W.flush.doc.dom.hist 0 = _; rw [e, e']; simp, fun _ => rfl⟩
    | mount hyd body =>
      obtain ⟨_, _, _, _, _, hs, e, _⟩ := mount_eq i hyd body
      have e' := (mounted_mk i body).hist 0
      exact ⟨[], segSlots (W.mounted body).1 ++ hs, by show (W.mount hyd body).doc.dom.hist 0 = _; rw [e, e']; simp [Dom.append], fun _ => rfl⟩
  obtain ⟨pre, new, h1, h2⟩ := key
  refine ⟨pre, new, h1, h2, i.hist 0 (by decide), ?_, List.Pairwise.of_map Slot.num (fun a b h e => h (e ▸ rfl)) (i'.once 0 (by decide))⟩
  rw [i'.hist 0 (by decide), h1]; simp

/-- The `svelte:head` elements are in `document.head` in the order in which they were instantiated: each instantiation takes a greater number
    (svelte-head.client.order, sec-instantiatehead). -/
theorem head_sorted {W : World} (h : Reach W) : ((W.doc.dom.hist 0).filterMap Slot.segNum).Pairwise (· < ·) := (reach_ok h).inv.sorted

/-- **The content of each `svelte:head` comes after that of those instantiated before it** (svelte-head.client.order): in every
    state that operations produce, so also after updates of both, the content of a `svelte:head` element with a smaller number is, as a whole, before the content of the
    other. -/
theorem head_before {W : World} (h : Reach W) {a b : Nat} {l m : List Nat} (ha : (Slot.seg a, l) ∈ boxesL W.roots)
    (hb : (Slot.seg b, m) ∈ boxesL W.roots) (hab : a < b) : ∃ x y z, W.doc.dom.kids 0 = x ++ l ++ y ++ m ++ z := by
  have i := (reach_ok h).inv
  obtain ⟨X, Y, e⟩ := List.append_of_mem (i.segs a l ha)
  have hs := i.sorted
  have hm := i.segs b m hb
  rw [e] at hs hm
  have hY : Slot.seg b ∈ Y := by
    rcases List.mem_append.1 hm with hm | hm
    · have := (List.pairwise_append.1 (by simpa [List.filterMap_append] using hs)).2.2 b
        (List.mem_filterMap.2 ⟨_, hm, rfl⟩) a (by simp [Slot.segNum])
      omega
    · rcases List.mem_cons.1 hm with hm | hm
      · cases hm; omega
      · exact hm
  obtain ⟨Y1, Y2, e'⟩ := List.append_of_mem hY
  refine ⟨X.flatMap (look W.roots), Y1.flatMap (look W.roots), Y2.flatMap (look W.roots), ?_⟩
  rw [i.hist 0 (by decide), e, e']
  simp [look_mem i.nd ha, look_mem i.nd hb]

/-! ## Destruction -/

theorem without_filter (X l : List Nat) : without X l = l.filter fun n => !decide (n ∈ X) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [without_cons, ih, List.filter_cons]; by_cases h : x ∈ X <;> simp [h]

/-- **Unmounting removes from `document.head` the nodes that the instance inserted, and no other** (svelte-head.client.destroy, sec-unmount): these are the
    contents of all `svelte:head` elements in it, with their anchors. The other nodes stay in their order. -/
theorem unmount_head {W : World} (h : Reach W) (a : Nat) :
    (step W (.unmount a)).doc.dom.kids 0 =
      (W.doc.dom.kids 0).filter fun n => !decide (n ∈ headNodes (W.roots.filter (·.isRoot a))) := by
  have i := (reach_ok h).inv
  show without _ (W.doc.dom.kids 0) = _
  rw [without_filter]
  refine List.filter_congr fun n hn => ?_
  congr 1
  rw [decide_eq_decide]
  constructor
  · intro hm
    obtain ⟨⟨s, l⟩, hb, hl⟩ := List.mem_flatMap.1 hm
    obtain ⟨x, hx, hbx⟩ := mem_boxesL.1 hb
    have hbT : (s, l) ∈ boxesL W.roots := mem_boxesL.2 ⟨x, (List.mem_filter.1 hx).1, hbx⟩
    rcases kids_mem i (by decide) hn with hs | ⟨t, l', ht, hl', hn'⟩
    · exact absurd ((boxesL_ids _ _ hbT).2 n hl) ((i.num 0 (by decide) _ hs).2 n rfl)
    · cases box_disjoint i.nd hbT hl' hl hn'
      rcases i.head _ ht with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact absurd hbT (boxL_host _ r l)
      · exact mem_headNodes.2 ⟨r, l, hb, hl⟩
  · intro hm
    obtain ⟨r, l, hb, hl⟩ := mem_headNodes.1 hm
    exact List.mem_flatMap.2 ⟨_, hb, hl⟩

theorem owned_mount {T : List Inst} {o : Nat × Nat} (ho : o ∈ ownedL T) {T' : List Inst} (h : ∀ i ∈ T, i ∈ T') : o ∈ ownedL T' := by
  obtain ⟨i, hi, ho⟩ := mem_ownedL.1 ho; exact mem_ownedL.2 ⟨i, h i hi, ho⟩

/-- **A component instance that an update destroys takes its nodes out of `document.head`** (svelte-head.client.destroy): if a block destroys the component
    instance `c` in a flush, no node `n` that was in it, in its `svelte:head` or in that of a component in it, is in `document.head` afterwards, or in the target. -/
theorem flush_destroy {W : World} (h : Reach W) {c n : Nat} (ho : (c, n) ∈ ownedL W.roots) (hc : c ∉ idsL W.flush.roots) :
    n ∉ W.flush.doc.dom.kids 0 ∧ n ∉ W.flush.doc.dom.kids 1 := by
  have i := (reach_ok h).inv
  obtain ⟨t, _, _⟩ := trav_ok i
  obtain ⟨_, e2, i', _, _, _, ⟨hs, e3, e4, _⟩, _⟩ := flush_eq i
  have hroots : idsL W.flush.roots = idsL W.trav.1 := by rw [e2, (markL_eq _ _).2.1]
  have hgone : n ∉ idsL W.trav.1 := fun hn => hc (hroots ▸ (ownedL_ids _ _ (t.own _ ho hn)).1)
  have hn := (ownedL_ids _ _ ho).2
  have hbox : ∀ s l, (s, l) ∈ boxesL W.flush.roots → n ∉ l := fun s l hl hn => hgone (hroots ▸ (boxesL_ids _ _ hl).2 n hn)
  constructor
  · intro hk
    rcases kids_mem i' (by decide) hk with hs' | ⟨s, l, _, hl, hn'⟩
    · obtain ⟨⟨new, e5, e6⟩, _⟩ := t.hist
      rw [e3, e5, List.mem_append, List.mem_append] at hs'
      rcases hs' with (hs' | hs') | hs'
      · exact (i.num 0 (by decide) _ hs').2 n rfl hn
      · obtain ⟨a, e⟩ := e6 _ hs'; cases e
      · obtain ⟨m, e, hm⟩ := e4 _ hs'
        cases e
        have h1 := (i.lt n hn).2; have h2 := t.next
        have h3 : W.trav.2.1.next ≤ n := hm
        omega
    · exact hbox s l hl hn'
  · intro hk
    rcases kids_mem i' (by decide) hk with hs' | ⟨s, l, _, hl, hn'⟩
    · obtain ⟨r, e⟩ := i'.tgt _ hs'; cases e
    · exact hbox s l hl hn'

/-! ## The title text -/

theorem titleText_append (vals : Nat → Val) : ∀ P Q : List Part, titleText vals (P ++ Q) = titleText vals P ++ titleText vals Q
  | [], Q => by simp [titleText]
  | p :: P, Q => by simp [titleText, titleText_append vals P Q, String.append_assoc]

/-- An expression tag whose value is undefined or null contributes nothing (svelte-head.title.nullish). -/
theorem titleText_nullish {vals : Nat → Val} (P Q : List Part) (m : Bool) {e : Rd Val} (h : (e.eval vals).nullish = true) :
    titleText vals (P ++ .tag m e :: Q) = titleText vals P ++ titleText vals Q := by
  rw [titleText_append]; simp [titleText, Part.text, Val.orEmpty, h, Val.toStr]

/-- Another value contributes its String (sec-svelte-head-title). -/
theorem titleText_value {vals : Nat → Val} (P Q : List Part) (m : Bool) {e : Rd Val} (h : (e.eval vals).nullish = false) :
    titleText vals (P ++ .tag m e :: Q) = titleText vals P ++ (e.eval vals).toStr ++ titleText vals Q := by
  rw [titleText_append]; simp [titleText, Part.text, Val.orEmpty, h, String.append_assoc]

/-! ## Assignments of `document.title` -/

/-- The title elements after a flush: those that the traversal finds, with the records of their runs. -/
theorem flush_titles {W : World} (i : Inv W.roots W.doc.dom) {x : Nat × List Part × Option Rec} :
    x ∈ titlesL W.flush.roots ↔ ∃ y ∈ titlesL W.trav.1, x = markT W.env y := by
  rw [(flush_eq i).2.1, (markL_eq W.env _).2.2.2.2.2.2, List.mem_map]
  exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩⟩

/-- **After a flush, each title element has assigned its present title text** (svelte-head.title.client): for every title element that is in the
    page, the last assignment by its effect is the title text that the variables give now. -/
theorem title_current {W : World} (h : Reach W) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL W.flush.roots) :
    lastRun W.flush.doc.log x.1 = some (titleText W.env.vals x.2.1) := by
  have ok := reach_ok h
  have hr := (flush_ok ok).recs x hx
  obtain ⟨y, hy, rfl⟩ := (flush_titles ok.inv).1 hx
  rw [(flush_eq ok.inv).1] at hr
  unfold RecOk at hr
  simp only [markT] at hr ⊢
  cases hn : needsRun W.env y.2.1 y.2.2 with
  | true =>
    have := lastRun_one (runs_nodup ok.inv) ((mem_runs ok.inv).2 ⟨y, hy, hn, rfl⟩)
    simp only at this
    rw [(flush_eq ok.inv).2.2.2.2.1, lastRun_append, this]; rfl
  | false =>
    cases hr0 : y.2.2 with
    | none => rw [hr0] at hn; cases hn
    | some r =>
      rw [hr0] at hn hr
      simp only [hn] at hr
      obtain ⟨F, hF, rfl, hl⟩ := hr
      rw [hl, clean_text hF hn]

/-- **A title element sets `document.title` whenever its title text changes** (svelte-head.title.client): if the text that its effect assigned last, if any, is
    not its title text now, the next flush runs its effect, which assigns the text now. -/
theorem title_updated {W : World} (h : Reach W) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL W.flush.roots)
    (hc : lastRun W.doc.log x.1 ≠ some (titleText W.env.vals x.2.1)) :
    (x.1, titleText W.env.vals x.2.1) ∈ W.runs ∧ W.flush.doc.log = W.doc.log ++ W.runs := by
  have ok := reach_ok h
  have hl := title_current h hx
  have e := (flush_eq ok.inv).2.2.2.2.1
  refine ⟨?_, e⟩
  obtain ⟨y, hy, rfl⟩ := (flush_titles ok.inv).1 hx
  refine (mem_runs ok.inv).2 ⟨y, hy, ?_, rfl⟩
  cases hn : needsRun W.env y.2.1 y.2.2 with
  | true => rfl
  | false =>
    have hno : lastRun W.runs y.1 = none := lastRun_none fun l hl e => by
      obtain ⟨z, hz, hnz, rfl⟩ := (mem_runs ok.inv).1 hl
      rw [title_unique (trav_ok ok.inv).1.inv.nd hz hy e, hn] at hnz; cases hnz
    rw [e, lastRun_append] at hl
    simp only [markT] at hl hc
    rw [hno, Option.none_or] at hl
    exact absurd hl hc

/-- **`document.title` is the title text of the title element whose effect ran last** (svelte-head.title.client-several, svelte-head.title.client): when a flush runs
    effects of title elements, `document.title` is after it the present title text of the one that ran last, which is still in the page; otherwise `document.title` stays. -/
theorem title_shown {W : World} (h : Reach W) :
    (W.runs = [] ∧ W.flush.doc.title = W.doc.title) ∨
    ∃ x ∈ titlesL W.flush.roots, W.runs.getLast? = some (x.1, titleText W.env.vals x.2.1) ∧
      W.flush.doc.title = titleText W.env.vals x.2.1 := by
  have ok := reach_ok h
  have e := (flush_eq ok.inv).2.2.2.2.2.1
  cases hr : W.runs.getLast? with
  | none => rw [hr] at e; exact .inl ⟨List.getLast?_eq_none_iff.1 hr, e⟩
  | some l =>
    obtain ⟨y, hy, _, rfl⟩ := (mem_runs ok.inv).1 (List.mem_of_getLast? hr)
    rw [hr] at e
    exact .inr ⟨markT W.env y, (flush_titles ok.inv).2 ⟨y, hy, rfl⟩, rfl, e⟩

/-- With one title element in the page, `document.title` is its title text after each flush in which the text is new
    (svelte-head.title.client). -/
theorem title_alone {W : World} (h : Reach W) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL W.flush.roots)
    (h1 : ∀ y ∈ titlesL W.flush.roots, y.1 = x.1) (hc : lastRun W.doc.log x.1 ≠ some (titleText W.env.vals x.2.1)) :
    W.flush.doc.title = titleText W.env.vals x.2.1 := by
  rcases title_shown h with ⟨h2, _⟩ | ⟨y, hy, _, h2⟩
  · have := (title_updated h hx hc).1; rw [h2] at this; cases this
  · rw [h2, title_unique (flush_ok (reach_ok h)).inv.nd hy hx (h1 y hy)]

/-! ## Several title elements -/

/-- The runs of the effects of title elements of the page, for a list of them. -/
theorem runsOf_map (E : Env) {T : List Inst} (hn : (idsL T).Nodup) : ∀ {L : List (Nat × List Part × Option Rec)}, (∀ x ∈ L, x ∈ titlesL T) →
    runsOf E T (L.map (·.1)) = L.map fun x => (x.1, titleText E.vals x.2.1)
  | [], _ => rfl
  | x :: L, hL => by
    have ih := runsOf_map E hn fun y hy => hL y (.tail _ hy)
    have hx := hL x (.head _)
    have hf : (titlesL T).find? (fun y => y.1 = x.1) = some x := by
      cases hf : (titlesL T).find? fun y => y.1 = x.1 with
      | none => have := List.find?_eq_none.1 hf x hx; simp at this
      | some y =>
        have h1 := List.find?_some hf
        simp only [decide_eq_true_eq] at h1
        rw [title_unique hn (List.mem_of_find?_eq_some hf) hx h1]
    simp only [runsOf, List.map_cons, List.filterMap_cons, hf, Option.map_some] at ih ⊢
    rw [ih]

/-- **After a mount or a hydration and the flush that follows, `document.title` is the title of the server output** (svelte-head.title.client-several,
    svelte-head.title.client, svelte-head.title.server). The flush runs first what the instances that were there have to run (`A`), then the effects of the title elements of the new
    instance (`B`), whose effect tree it traverses last (`title_mount_clean` is about the other orders): all of them, in the order in which they were instantiated (each has a greater number than the one before), which is the order in which
    server rendering renders them (`outN`); so `document.title` is the title text of the one instantiated last, which is the one that server rendering outputs. -/
theorem title_mount {W : World} (h : Reach W) (hyd : Bool) (body : List Node) :
    ∃ A B, (step W (.mount hyd body)).runs = A ++ B ∧ B.map (·.2) = (outN W.env (.comp body)).titles ∧
      (B.map (·.1)).Pairwise (· < ·) ∧ (∀ b ∈ B, W.doc.dom.next ≤ b.1) ∧ (∀ a ∈ A, ∀ b ∈ B, a.1 ≠ b.1) ∧
      ∀ s, serverTitle W.env (.comp body) = some s → (step W (.mount hyd body)).flush.doc.title = s := by
  have i := (reach_ok h).inv
  have m := mounted_mk i body
  obtain ⟨e1, e2, i', _⟩ := mount_eq i hyd body
  have iV : Inv (step W (.mount hyd body)).roots (step W (.mount hyd body)).doc.dom := i'
  have hV : (step W (.mount hyd body)).env = W.env := e1
  have hR : (step W (.mount hyd body)).roots = W.roots ++ [.mk (.root W.doc.dom.next) (W.mounted body).1] := e2
  generalize step W (.mount hyd body) = V at iV hV hR
  generalize hX : [Inst.mk (.root W.doc.dom.next) (W.mounted body).1] = X at hR
  have hst : staleL V.env X = 0 := by subst hX; rw [hV]; simp [staleL, stale, Kind.stale, m.clean]
  have htX : titlesL X = titlesL (W.mounted body).1 := by subst hX; simp [titlesL, titles]
  obtain ⟨A1, D1, q1, hl, hq⟩ := loop_append hst (staleL V.env V.roots) W.roots V.doc.dom [] (hR ▸ iV) (by simp)
  have htr : V.trav = (A1 ++ X, D1, q1 ++ dueL V.env X) := by unfold World.trav; rw [hR] at hl ⊢; exact hl
  obtain ⟨t, _, _⟩ := trav_ok iV
  have hnT : (idsL (A1 ++ X)).Nodup := by have := t.inv.nd; rw [htr] at this; exact this
  have hdue : dueL V.env X = (titlesL X).map (·.1) := by
    have : (titlesL X).filter (fun x => needsRun V.env x.2.1 x.2.2) = titlesL X := by
      rw [List.filter_eq_self]; intro x hx; rw [m.unrun x (htX ▸ hx)]; rfl
    simp only [dueL, this]
  have hruns : V.runs = runsOf V.env (A1 ++ X) q1 ++ (titlesL X).map fun x => (x.1, titleText V.env.vals x.2.1) := by
    have h1 : V.runs = runsOf V.env (A1 ++ X) (q1 ++ dueL V.env X) := by unfold World.runs; rw [htr]
    have h2 := runsOf_map V.env hnT (L := titlesL X) (fun x hx => by rw [titlesL_append]; exact List.mem_append.2 (.inr hx))
    rw [h1, ← h2, hdue]; simp [runsOf]
  have htit : ((titlesL X).map fun x => (x.1, titleText V.env.vals x.2.1)).map (·.2) = (outN W.env (.comp body)).titles := by
    rw [htX, hV, List.map_map]; exact m.tits
  have hids : ∀ x ∈ titlesL X, x.1 ∈ idsL (W.mounted body).1 := fun x hx => titlesL_ids _ x (htX ▸ hx)
  refine ⟨_, _, hruns, htit, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, htX]; exact m.incr.sublist (titlesL_sub _)
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := (m.new _ (hids x hx)).1
    exact Nat.le_of_succ_le this
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have ha' : a.1 ∈ q1 := (runs_sub _ _ _).subset (List.mem_map_of_mem ha)
    exact hq a.1 ha' (e ▸ titlesL_ids X x hx)
  · intro s hs
    rw [(flush_eq iV).2.2.2.2.2.1, hruns]
    have hlast : (((titlesL X).map fun x => (x.1, titleText V.env.vals x.2.1)).getLast?).map (·.2) = some s := by
      rw [← List.getLast?_map, htit]; exact hs
    rw [List.getLast?_append]
    cases hg : ((titlesL X).map fun x => (x.1, titleText V.env.vals x.2.1)).getLast? with
    | none => rw [hg] at hlast; cases hlast
    | some l => rw [hg] at hlast; simp only [Option.map_some, Option.some.injEq] at hlast; simp [hlast]

/-- After a flush, the effect of every title element in the page has run. -/
theorem flush_has_run {W : World} (h : Reach W) : ∀ x ∈ titlesL W.flush.roots, x.2.2 ≠ none := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (flush_titles (reach_ok h).inv).1 hx
  simp only [markT]
  cases hy : y.2.2 with
  | none => simp [needsRun]
  | some r => split <;> simp

/-- **The effects of title elements first run in the order of instantiation, also in later updates** (svelte-head.title.client-several): in a flush of a page
    whose title elements have all run (`flush_has_run`), the title elements whose effects run for the first time, which the flush itself instantiates in blocks, run
    in the order of their numbers, so in the order in which they were instantiated. -/
theorem first_runs {W : World} (h : Reach W) (hr : ∀ x ∈ titlesL W.roots, x.2.2 ≠ none) :
    ((W.runs.filter fun l => (lastRun W.doc.log l.1).isNone).map (·.1)).Pairwise (· < ·) := by
  have ok := reach_ok h
  obtain ⟨t, _, _⟩ := trav_ok ok.inv
  have hs : ((W.runs.filter fun l => (lastRun W.doc.log l.1).isNone).map (·.1)).Sublist W.trav.2.2 :=
    (List.filter_sublist.map _).trans (runs_sub _ _ _)
  have hge : ((W.runs.filter fun l => (lastRun W.doc.log l.1).isNone).map (·.1)).filter (fun id => W.doc.dom.next ≤ id) =
      (W.runs.filter fun l => (lastRun W.doc.log l.1).isNone).map (·.1) := by
    rw [List.filter_eq_self]
    intro id hid
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hid
    simp only [List.mem_filter, Option.isNone_iff_eq_none] at hl
    obtain ⟨x, hx, _, rfl⟩ := (mem_runs ok.inv).1 hl.1
    rcases t.tits x hx with hx' | hx'
    · have := ok.recs x hx'
      unfold RecOk at this
      split at this
      · rename_i e; exact absurd e (hr x hx')
      · obtain ⟨_, _, _, e⟩ := this
        have h2 := hl.2
        simp only at h2
        rw [h2] at e; cases e
    · simpa using hx'.2
  rw [← hge]
  exact t.new.sublist (hs.filter _)

/-! ## No other runs -/

/-- No operation of `os`, performed from `W`, gives a variable of `xs` another value. -/
def Quiet (xs : List Nat) : World → List Op → Prop
  | _, [] => True
  | W, o :: os => (∀ y v, o = .set y v → y ∈ xs → W.env.vals y = v) ∧ Quiet xs (step W o) os

/-- The assignments by the effect of the title element `id`. -/
def assignsOf (W : World) (id : Nat) : List (Nat × String) := W.doc.log.filter fun l => l.1 = id

theorem set_same {E : Env} {x : Nat} {v : Val} {xs : List Nat} (h : x ∈ xs → E.vals x = v) {y : Nat} (hy : y ∈ xs) :
    (E.set x v).vals y = E.vals y ∧ (E.set x v).vers y = E.vers y := by
  unfold Env.set
  split
  · exact ⟨rfl, rfl⟩
  · rename_i hne
    have : y ≠ x := fun e => hne (h (e ▸ hy))
    simp [this]

/-- An operation that is not a flush runs no effect of a title element (svelte-head.title.client-unchanged). -/
theorem step_log {W : World} (h : Reach W) (o : Op) (ho : o ≠ .flush) : (step W o).doc.log = W.doc.log := by
  cases o with
  | set x v => rfl
  | last a => rfl
  | unmount a => rfl
  | flush => exact absurd rfl ho
  | host first lab => rfl
  | mount hyd body => exact (mount_eq (reach_ok h).inv hyd body).2.2.2.2.1

/-- An operation instantiates only title elements with new numbers, and changes the record of another one only by a run of its effect. -/
theorem step_titles {W : World} (h : Reach W) (o : Op) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL (step W o).roots) :
    x ∈ titlesL W.roots ∨ W.doc.dom.next ≤ x.1 ∨ (o = .flush ∧ ∃ y ∈ titlesL W.roots, x = markT W.env y) := by
  have i := (reach_ok h).inv
  cases o with
  | set y v => exact .inl hx
  | last a =>
    obtain ⟨j, hj, hx⟩ := mem_titlesL.1 hx
    exact .inl (mem_titlesL.2 ⟨j, (last_perm W a).mem_iff.1 hj, hx⟩)
  | host first lab => exact .inl hx
  | unmount a =>
    obtain ⟨j, hj, hx⟩ := mem_titlesL.1 hx
    exact .inl (mem_titlesL.2 ⟨j, (List.mem_filter.1 hj).1, hx⟩)
  | mount hyd body =>
    have hx : x ∈ titlesL (W.mount hyd body).roots := hx
    rw [(mount_eq i hyd body).2.1, titlesL_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inl hx
    · have hx : x ∈ titlesL (W.mounted body).1 := by simpa [titlesL, titles] using hx
      exact .inr (.inl (Nat.le_of_succ_le ((mounted_mk i body).new _ (titlesL_ids _ x hx)).1))
  | flush =>
    obtain ⟨y, hy, rfl⟩ := (flush_titles i).1 hx
    rcases (trav_ok i).1.tits y hy with hy | hy
    · exact .inr (.inr ⟨rfl, y, hy, rfl⟩)
    · exact .inr (.inl hy.2)

theorem step_next {W : World} (h : Reach W) (o : Op) : W.doc.dom.next ≤ (step W o).doc.dom.next := by
  have i := (reach_ok h).inv
  cases o with
  | set x v => exact Nat.le_refl _
  | last a => exact Nat.le_refl _
  | unmount a => exact Nat.le_refl _
  | host first lab => cases first <;> exact Nat.le_succ _
  | mount hyd body =>
    have h1 := (mount_eq i hyd body).2.2.2.1
    have h2 : W.doc.dom.next + 1 ≤ _ := (mounted_mk i body).next
    show _ ≤ (W.mount hyd body).doc.dom.next
    omega
  | flush =>
    have h1 := (flush_eq i).2.2.2.1
    have h2 := (trav_ok i).1.next
    show _ ≤ W.flush.doc.dom.next
    omega

/-- A title element whose number is not in the page any more, or has never been, never assigns `document.title` again: its number is not taken again. -/
theorem destroyed_silent {W : World} (h : Reach W) {id : Nat} (hl : id < W.doc.dom.next) (hd : ∀ x ∈ titlesL W.roots, x.1 ≠ id) :
    ∀ os : List Op, assignsOf (steps W os) id = assignsOf W id := by
  intro os
  induction os generalizing W with
  | nil => rfl
  | cons o os ih =>
    have hd' : ∀ x ∈ titlesL (step W o).roots, x.1 ≠ id := by
      intro x hx e
      rcases step_titles h o hx with hx | hx | ⟨_, y, hy, rfl⟩
      · exact hd x hx e
      · omega
      · exact hd y hy e
    have h1 := ih (.step h o) (Nat.lt_of_lt_of_le hl (step_next h o)) hd'
    show assignsOf (steps (step W o) os) id = _
    rw [h1]
    by_cases ho : o = .flush
    · subst ho
      have i := (reach_ok h).inv
      show W.flush.doc.log.filter _ = _
      rw [(flush_eq i).2.2.2.2.1, List.filter_append]
      have : W.runs.filter (fun l => l.1 = id) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl' e
        obtain ⟨x, hx, _, rfl⟩ := (mem_runs i).1 hl'
        have e : x.1 = id := by simpa using e
        rcases (trav_ok i).1.tits x hx with hx | hx
        · exact hd x hx e
        · have := hx.2; omega
      rw [this, List.append_nil]; rfl
    · unfold assignsOf; rw [step_log h o ho]

/-- What a run reads directly depends only on the values of what it reads directly. -/
theorem title_direct {f g : Nat → Val} : ∀ {t : List Part}, (∀ x ∈ directReads f t, g x = f x) → directReads g t = directReads f t
  | [], _ => rfl
  | p :: t, h => by
    simp only [directReads, List.flatMap_cons, List.mem_append] at h ⊢
    have ih := title_direct (t := t) fun x hx => h x (.inr hx)
    simp only [directReads] at ih
    rw [ih]
    congr 1
    cases p with
    | txt s => rfl
    | tag m e => cases m with
      | false => exact (eval_congr (e := e) fun x hx => h x (.inl hx)).2
      | true => rfl

/-- **The effect of a title element does not run when no state that its title text reads changes** (svelte-head.title.client-unchanged): let `x` be a title element in the page
    after a flush, and `os` any operations (assignments, mounts, destructions, flushes) none of which gives another value to a variable that an evaluation of its title text reads. Then its effect
    does not run in them: it makes no assignment. This holds whichever expressions the effect reads directly and whichever through a derived. -/
theorem title_unchanged {W : World} (h : Reach W) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL W.flush.roots) (os : List Op)
    (hq : Quiet (titleReads W.env.vals x.2.1) W.flush os) : assignsOf (steps W.flush os) x.1 = assignsOf W.flush x.1 := by
  have ok := reach_ok h
  -- the record is that of a run with a state of the variables that agrees with the present one on what the text reads
  have start : ∃ F, x.2.2 = some (record F x.2.1) ∧ Later F W.env ∧ needsRun W.env x.2.1 (some (record F x.2.1)) = false := by
    have hr := (flush_ok ok).recs x hx
    have hhas := flush_has_run h x hx
    obtain ⟨y, hy, rfl⟩ := (flush_titles ok.inv).1 hx
    rw [(flush_eq ok.inv).1] at hr
    cases hn : needsRun W.env y.2.1 y.2.2 with
    | true => exact ⟨W.env, by simp [markT, hn], Later.refl _, by simp only [markT]; exact needsRun_record _ _⟩
    | false =>
      unfold RecOk at hr
      split at hr
      · rename_i e; exact absurd e hhas
      · rename_i r e
        obtain ⟨F, hF, rfl, _⟩ := hr
        refine ⟨F, e, hF, ?_⟩
        simp only [markT, hn] at e ⊢
        rw [← e]; exact hn
  obtain ⟨F, hF, _, hclean⟩ := start
  have hlt : x.1 < W.flush.doc.dom.next := ((flush_ok ok).inv.lt _ (titlesL_ids _ x hx)).2
  -- the property that all operations keep
  have main : ∀ (os : List Op) (V : World), Reach V → x.1 < V.doc.dom.next → (∀ y ∈ titlesL V.roots, y.1 = x.1 → y = x) →
      (∀ y ∈ titleReads W.env.vals x.2.1, V.env.vals y = W.env.vals y ∧ V.env.vers y = W.env.vers y) →
      Quiet (titleReads W.env.vals x.2.1) V os → assignsOf (steps V os) x.1 = assignsOf V x.1 := by
    intro os
    induction os with
    | nil => intros; rfl
    | cons o os ih =>
      intro V hV hl ht he hq
      have hc : needsRun V.env x.2.1 x.2.2 = false := by
        have hcg := title_congr (f := W.env.vals) (g := V.env.vals) (t := x.2.1) fun y hy => (he y hy).1
        rw [hF]
        simp only [needsRun, record, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hclean ⊢
        refine ⟨?_, by rw [hcg.2.1]; exact hclean.2⟩
        have hW := dirty_false hclean.1
        have hreads : ∀ y ∈ directReads F.vals x.2.1, y ∈ titleReads W.env.vals x.2.1 := by
          -- the versions on what the run read are the same, so the values are, and the present evaluation reads the same
          intro y hy
          have hl := (‹Later F W.env›)
          have := (title_direct (t := x.2.1) (f := F.vals) (g := W.env.vals) fun z hz => ((hl z).2 (hW z hz).symm).symm)
          exact direct_sub (this ▸ hy)
        simp only [dirtyD, stampR, List.any_map, List.any_eq_false, Function.comp_apply, bne_iff_ne, ne_eq, Decidable.not_not]
        intro y hy
        rw [(he y (hreads y hy)).2, hW y hy]
      have ht' : ∀ y ∈ titlesL (step V o).roots, y.1 = x.1 → y = x := by
        intro y hy e
        rcases step_titles hV o hy with hy | hy | ⟨_, z, hz, rfl⟩
        · exact ht y hy e
        · omega
        · have := ht z hz e
          subst this
          simp [markT, hc]
      have he' : ∀ y ∈ titleReads W.env.vals x.2.1, (step V o).env.vals y = W.env.vals y ∧ (step V o).env.vers y = W.env.vers y := by
        intro y hy
        have h0 := he y hy
        cases o with
        | set z v =>
          have := set_same (E := V.env) (x := z) (v := v) (fun hz => hq.1 z v rfl hz) hy
          exact ⟨this.1.trans h0.1, this.2.trans h0.2⟩
        | mount hyd body => show (V.mount hyd body).env.vals y = _ ∧ _; rw [(mount_eq (reach_ok hV).inv hyd body).1]; exact h0
        | _ => exact h0
      have h1 := ih (step V o) (.step hV o) (Nat.lt_of_lt_of_le hl (step_next hV o)) ht' he' hq.2
      show assignsOf (steps (step V o) os) x.1 = _
      rw [h1]
      by_cases ho : o = .flush
      · subst ho
        have i := (reach_ok hV).inv
        show V.flush.doc.log.filter _ = _
        rw [(flush_eq i).2.2.2.2.1, List.filter_append]
        have : V.runs.filter (fun l => l.1 = x.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro l hl' e
          obtain ⟨y, hy, hn, rfl⟩ := (mem_runs i).1 hl'
          have e : y.1 = x.1 := by simpa using e
          rcases (trav_ok i).1.tits y hy with hy | hy
          · rw [ht y hy e, hc] at hn; cases hn
          · have := hy.2; omega
        rw [this, List.append_nil]; rfl
      · unfold assignsOf; rw [step_log hV o ho]
  refine main os W.flush (.step h .flush) hlt (fun y hy e => title_unique (flush_ok ok).inv.nd hy hx e) (fun y _ => ?_) hq
  rw [(flush_eq ok.inv).1]; exact ⟨rfl, rfl⟩

/-- **An expression tag whose value is undefined or null contributes nothing to `document.title`** (svelte-head.title.nullish): after a flush, the text that the effect of the title
    element has assigned last is the text of the other parts, for every position of the tag, whether the effect reads it directly or through a derived. -/
theorem title_nullish {W : World} (h : Reach W) {x : Nat × List Part × Option Rec} (hx : x ∈ titlesL W.flush.roots) {P Q : List Part} {m : Bool} {e : Rd Val}
    (ht : x.2.1 = P ++ .tag m e :: Q) (hn : (e.eval W.env.vals).nullish = true) :
    lastRun W.flush.doc.log x.1 = some (titleText W.env.vals P ++ titleText W.env.vals Q) := by
  rw [title_current h hx, ht, titleText_nullish P Q m hn]

/-! ## Destruction and `document.title` -/

theorem mark_stale (E : Env) : ∀ is : List Inst, staleL E (markL E is) = staleL E is
  | [] => rfl
  | c :: cs => by simp only [markL, staleL, mark_stale E cs, mark_stale1 E c]
where
  /-- `mark_stale` for an instance. -/
  mark_stale1 (E : Env) : ∀ i : Inst, stale E (markN E i) = stale E i
    | .mk k cs => by cases k <;> simp only [markN, stale, Kind.stale, mark_stale E cs]

/-- **Unmounting an instance with title elements does not change `document.title`** (svelte-head.title.no-reset, sec-unmount), nor does the flush that follows: no effect runs. -/
theorem unmount_title {W : World} (h : Reach W) (a : Nat) :
    (step W.flush (.unmount a)).doc.title = W.flush.doc.title ∧ (step W.flush (.unmount a)).runs = [] ∧
      (steps W.flush [.unmount a, .flush]).doc.title = W.flush.doc.title := by
  have hr1 : Reach W.flush := .step h .flush
  have i := (reach_ok (.step hr1 (.unmount a))).inv
  have ok := reach_ok h
  have he := (flush_eq ok.inv).1
  have hrun : (step W.flush (.unmount a)).runs = [] := by
    cases hr : (step W.flush (.unmount a)).runs with
    | nil => rfl
    | cons l L =>
      exfalso
      obtain ⟨x, hx, hn, _⟩ := (mem_runs i).1 (by rw [hr]; exact List.mem_cons_self)
      have hs : staleL (step W.flush (.unmount a)).env (step W.flush (.unmount a)).roots = 0 := by
        show staleL W.flush.env (W.flush.roots.filter _) = 0
        have h1 := staleL_filter W.flush.env (fun i => !i.isRoot a) W.flush.roots
        have h2 : staleL W.flush.env W.flush.roots = 0 := by
          rw [he, (flush_eq ok.inv).2.1, mark_stale]; exact (trav_ok ok.inv).2.1
        omega
      have ht : (step W.flush (.unmount a)).trav.1 = (step W.flush (.unmount a)).roots := by
        unfold World.trav; rw [hs]; rfl
      rw [ht] at hx
      have hx' : x ∈ titlesL W.flush.roots := by
        obtain ⟨j, hj, hx⟩ := mem_titlesL.1 hx
        exact mem_titlesL.2 ⟨j, (List.mem_filter.1 hj).1, hx⟩
      have hn : needsRun W.env x.2.1 x.2.2 = true := by
        have : (step W.flush (.unmount a)).env = W.env := he
        rwa [this] at hn
      obtain ⟨y, _, rfl⟩ := (flush_titles ok.inv).1 hx'
      simp only [markT] at hn
      split at hn
      · rw [needsRun_record] at hn; cases hn
      · rename_i hny; exact hny hn
  refine ⟨rfl, hrun, ?_⟩
  show (step W.flush (.unmount a)).flush.doc.title = _
  rw [(flush_eq i).2.2.2.2.2.1, hrun]; rfl

/-- **An update that destroys instances with title elements does not change `document.title`** (svelte-head.title.no-reset): a flush in which every title element that is left was there and does
    not have to run assigns nothing, whatever it destroys. -/
theorem flush_title_kept {W : World} (h : Reach W) (hs : ∀ x ∈ titlesL W.flush.roots, x ∈ titlesL W.roots ∧ needsRun W.env x.2.1 x.2.2 = false) :
    W.flush.doc.title = W.doc.title ∧ W.flush.doc.log = W.doc.log := by
  have ok := reach_ok h
  have hrun : W.runs = [] := by
    cases hr : W.runs with
    | nil => rfl
    | cons l L =>
      exfalso
      obtain ⟨y, hy, hn, _⟩ := (mem_runs ok.inv).1 (by rw [hr]; exact List.mem_cons_self)
      have hm := hs (markT W.env y) ((flush_titles ok.inv).2 ⟨y, hy, rfl⟩)
      rcases (trav_ok ok.inv).1.tits y hy with hy' | hy'
      · have := title_unique ok.inv.nd hm.1 hy' rfl
        rw [← this, hm.2] at hn; cases hn
      · have := (ok.inv.lt _ (titlesL_ids _ _ hm.1)).2
        have := hy'.2
        simp only [markT] at *; omega
  exact ⟨by rw [(flush_eq ok.inv).2.2.2.2.2.1, hrun]; rfl, by rw [(flush_eq ok.inv).2.2.2.2.1, hrun, List.append_nil]⟩

end SvelteRender.Pkg16SpecialElements06
