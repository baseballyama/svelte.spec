/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: the requirements of sec-bind-this about the element, the time of
  the assignments, function bindings, each items, nullish objects and destruction, on the pages that `mount` and
  `Page.step` compute.
-/
import SvelteRender.Pkg11Bindings08State
import SvelteRender.Pkg11Bindings08Run

namespace SvelteRender.Pkg11Bindings08

/-! ## Pages that a run reaches -/

/-- Every directive of a template satisfies `D`. -/
def Tm.all (D : Dir → Prop) : Tm → Prop
  | .nil => True
  | .bind d r => D d ∧ Tm.all D r
  | .comp _ k r => Tm.all D k ∧ Tm.all D r
  | .block _ k r => Tm.all D k ∧ Tm.all D r

/-- Every directive of content, and of the templates that it can still instantiate, satisfies `D`. -/
def Live.all (D : Dir → Prop) : Live → Prop
  | .nil => True
  | .bind b r => D b.dir ∧ Live.all D r
  | .comp _ _ k r => Live.all D k ∧ Live.all D r
  | .block _ tm k r => tm.all D ∧ Live.all D k ∧ Live.all D r
  | .node _ _ _ k r => Live.all D k ∧ Live.all D r

theorem forest_all {D : Dir → Prop} {its : List Item} (h : ∀ it ∈ its, it.out.live.all D) : (forest its).all D := by
  induction its with
  | nil => trivial
  | cons it its ih => exact ⟨h it List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem create_all {c : Ctl} {D : Dir → Prop} (tm : Tm) (h : tm.all D) : ∀ (owners : List Nat) (env : List Part) (n : Nat),
    (create c tm owners env n).live.all D := by
  induction tm with
  | nil => intro _ _ _; trivial
  | bind d r ih => intro _ _ _; exact ⟨h.1, ih h.2 _ _ _⟩
  | comp s k r ihk ihr => intro _ _ _; exact ⟨ihk h.1 _ _ _, ihr h.2 _ _ _⟩
  | block src k r ihk ihr =>
    intro _ _ _
    exact ⟨h.1, forest_all (assemble_mem _ (fun it => it.out.live.all D) (by simp) (fun _ _ _ => ihk h.1 _ _ _) _ _), ihr h.2 _ _ _⟩

theorem update_all {c : Ctl} {D : Dir → Prop} (l : Live) (h : l.all D) :
    ∀ (ents : List Entry) (owners : List Nat) (env : List Part) (n : Nat),
      (update c l ents owners env n).1.live.all D ∧ ∀ it ∈ (update c l ents owners env n).2, it.out.live.all D := by
  induction l with
  | nil => intro _ _ _ _; exact ⟨trivial, by simp [update]⟩
  | bind b r ih => intro _ _ _ _; exact ⟨⟨h.1, (ih h.2 _ _ _ _).1⟩, (ih h.2 _ _ _ _).2⟩
  | comp i s k r ihk ihr => intro _ _ _ _; exact ⟨⟨(ihk h.1 _ _ _ _).1, (ihr h.2 _ _ _ _).1⟩, (ihr h.2 _ _ _ _).2⟩
  | block src tm k r ihk ihr =>
    intro _ _ _ _
    exact ⟨⟨h.1, forest_all (assemble_mem _ (fun it => it.out.live.all D) (ihk h.2.1 _ _ _ _).2
      (fun _ _ _ => create_all tm h.1 _ _ _) _ _), (ihr h.2.2 _ _ _ _).1⟩, (ihr h.2.2 _ _ _ _).2⟩
  | node key p nid k r ihk ihr =>
    intro ents _ _ _
    simp only [update]
    split
    · refine ⟨(ihr h.2 _ _ _ _).1, fun it hit => ?_⟩
      rcases List.mem_cons.1 hit with rfl | hit
      · exact (ihk h.1 _ _ _ _).1
      · exact (ihr h.2 _ _ _ _).2 it hit
    · exact ihr h.2 _ _ _ _

theorem Live.all_units {D : Dir → Prop} {l : Live} (h : l.all D) : ∀ b, .b b ∈ units l → D b.dir := by
  induction l with
  | nil => simp [units]
  | bind x r ih =>
    intro b hb
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb; exact h.1
    · exact ih h.2 b hb
  | comp i s k r ihk ihr =>
    intro b hb
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb
    · exact (List.mem_append.1 hb).elim (ihk h.1 b) (ihr h.2 b)
  | block src tm k r ihk ihr => intro b hb; exact (List.mem_append.1 hb).elim (ihk h.2.1 b) (ihr h.2.2 b)
  | node key p nid k r ihk ihr => intro b hb; exact (List.mem_append.1 hb).elim (ihk h.1 b) (ihr h.2 b)

/-- The state when that flush starts: the program made the assignments `ws`. -/
def Page.start (raw : Cell → Bool) (p : Page) (ws : List (Cell × Val)) : World :=
  { p.w with cur := puts p.w.cur ws, view := puts p.w.view (ws.filter (fun x => raw x.1)) }

/-- The pages that a run reaches, with the current values of the blocks. The assumptions: the lists of the blocks have
    different keys; the program does not assign the places of the page or the objects on the way to them, and they hold no
    reference at the start; and no two live BindThis effects denote one place. (sec-bind-this) -/
inductive Reach (P : Plan) (raw : Cell → Bool) : Ctl → Page → Prop where
  | mount (s : Script) (tm : Tm) (c : Ctl) (rd : Reader) (hc : c.ok) (htm : tm.all P.D) (hF : ∀ y, P.F y → rd y = P.r0 y)
      (h0 : ∀ x, P.Rg x → ∀ t, refersTo (rd x) t = false) (hd : P.Distinct (units (mount raw s tm c rd).live)) :
      Reach P raw c (mount raw s tm c rd)
  | step {c : Ctl} {p : Page} (h : Reach P raw c p) (ws : List (Cell × Val)) (c' : Ctl) (hc : c'.ok)
      (hw : ∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) (hd : P.Distinct (units (p.step raw ws c').live)) :
      Reach P raw c' (p.step raw ws c')

/-- These pages are pages of a run (`Run`), which has no such assumptions. -/
theorem Reach.run {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) : Run raw c p := by
  induction h with
  | mount s tm c rd hc => exact .mount s tm c rd hc
  | step _ ws c' hc _ _ ih => exact ih.step ws c' hc

/-- What holds of every page between flushes. -/
structure Page.Ok (P : Plan) (c : Ctl) (p : Page) : Prop where
  pos : 0 < p.n
  top : noNodes p.live
  wf : WF p.live
  sync : Sync c [] p.live
  fresh : Fresh (units p.live) p.n
  dirs : p.live.all P.D
  distinct : P.Distinct (units p.live)
  rest : P.Rest (units p.live) p.w

theorem puts_other (rd : Reader) (ws : List (Cell × Val)) {y : Cell} (h : ∀ x ∈ ws, x.1 ≠ y) : puts rd ws y = rd y := by
  induction ws generalizing rd with
  | nil => rfl
  | cons x ws ih =>
    exact (ih (put rd x) (fun z hz => h z (List.mem_cons_of_mem _ hz))).trans
      (by simp only [put]; exact ite_eq_right_of_eq_false _ _ (eq_false (fun e => h x List.mem_cons_self e.symm)))

theorem start_rest {P : Plan} {B : List Un} {p : Page} (raw : Cell → Bool) (h : P.Rest B p.w) (ws : List (Cell × Val))
    (hw : ∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) (hB : P.Dirs B) : P.Rest B (p.start raw ws) := by
  have e1 : ∀ y, P.F y ∨ P.Rg y → (p.start raw ws).cur y = p.w.cur y ∧ (p.start raw ws).view y = p.w.view y := by
    intro y hy
    have aux : ∀ x ∈ ws, x.1 ≠ y := by
      rintro x hx rfl
      exact hy.elim (hw x hx).1 (hw x hx).2
    exact ⟨puts_other _ _ aux, puts_other _ _ (fun x hx => aux x (List.mem_filter.1 hx).1)⟩
  refine ⟨fun y hy => ?_, fun x hx => ?_, fun b hb => ?_, fun x hx t ht => ?_⟩
  · rw [(e1 y (.inl hy)).1, (e1 y (.inl hy)).2]; exact h.fr y hy
  · rw [(e1 x (.inr hx)).1, (e1 x (.inr hx)).2]; exact h.same x hx
  · rw [(e1 _ (.inr (P.rg_at (hB b hb)))).1]; exact h.has b hb
  · rw [(e1 x (.inr hx)).1] at ht; exact h.only x hx t ht

theorem Page.Ok.upd {P : Plan} {c : Ctl} {p : Page} (h : p.Ok P c) {c' : Ctl} (hc : c'.ok) :
    Upd (units p.live) (units (p.out c').live) (p.out c').now (p.out c').mid (p.out c').later p.n (p.out c').n :=
  ((update_upd hc p.live [] [] [] p.n h.wf h.fresh).1 h.top).2

theorem empty_rest {P : Plan} {rd : Reader} (hF : ∀ y, P.F y → rd y = P.r0 y)
    (h0 : ∀ x, P.Rg x → ∀ t, refersTo (rd x) t = false) : P.Rest [] ⟨rd, rd, [], false⟩ :=
  ⟨fun y hy => ⟨hF y hy, hF y hy⟩, fun _ _ => rfl, by simp, fun x hx t ht => by rw [h0 x hx t] at ht; cases ht⟩

theorem Reach.ok {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) : c.ok ∧ p.Ok P c := by
  induction h with
  | mount s tm c rd hc htm hF h0 hd =>
    have hu := mount_upd hc s tm
    have hs := create_shape hc (.comp s tm .nil) [] [] 1
    have ha : (mountOut s tm c).live.all P.D := create_all (.comp s tm .nil) ⟨htm, trivial⟩ [] [] 1
    refine ⟨hc, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.le, hs.1, hs.2.1, hs.2.2, hu.fresh ⟨by simp, by simp⟩, ha, hd, ?_⟩
    exact (P.flush_rest hu ⟨by simp, by simp⟩ (fun _ h => by cases h) (Live.all_units ha) hd raw (empty_rest hF h0)).1
  | step h ws c' hc hw hd ih =>
    rename_i c p
    have hp := ih.2
    have hu := hp.upd hc
    have hs := (update_shape hc p.live [] [] [] p.n hp.wf).1 hp.top
    have ha : (p.out c').live.all P.D := (update_all p.live hp.dirs [] [] [] p.n).1
    refine ⟨hc, Nat.lt_of_lt_of_le hp.pos hu.le, hs.1, hs.2.1, hs.2.2, hu.fresh hp.fresh, ha, hd, ?_⟩
    exact (P.flush_rest hu hp.fresh (Live.all_units hp.dirs) (Live.all_units ha) hd raw
      (start_rest raw hp.rest ws hw (Live.all_units hp.dirs))).1

/-! ## The element (bind.this.element) and each items (bind.this.each) -/

/-- **The element is assigned** (bind.this.element, bind.this.each): after the first render and after each flush, the place
    that a `bind:this` directive denotes for the variables of its own item holds a reference to its element (`Sync` says what
    these variables are: the value and the index of the item in the current list), and no other place of the page holds a
    reference to an element. -/
theorem place_holds {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) :
    Sync c [] p.live ∧ (∀ b, .b b ∈ units p.live → refersTo (p.w.cur (P.at b)) b.tgt = true) ∧
      ∀ x, P.Rg x → ∀ t, refersTo (p.w.cur x) t = true → ∃ b, .b b ∈ units p.live ∧ b.tgt = t ∧ P.at b = x :=
  ⟨h.ok.2.sync, h.ok.2.rest.has, h.ok.2.rest.only⟩

/-- **A place that is left** (bind.this.each): when a flush destroys an item, or the variables of a binding expression change
    for it, the place that its directive denoted before holds null afterwards, unless another element has been assigned
    there. -/
theorem left_null {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) {ws : List (Cell × Val)} {c' : Ctl}
    (hc : c'.ok) (hw : ∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) (hd : P.Distinct (units (p.step raw ws c').live)) {b : BI}
    (hb : .b b ∈ units p.live) :
    (∃ a, .b a ∈ units (p.step raw ws c').live ∧ P.at a = P.at b ∧
        refersTo ((p.step raw ws c').w.cur (P.at b)) a.tgt = true) ∨
      ((∀ a, .b a ∈ units (p.step raw ws c').live → P.at a ≠ P.at b) ∧ (p.step raw ws c').w.cur (P.at b) = .null) := by
  have hp := h.ok.2
  have ha : (p.out c').live.all P.D := (update_all p.live hp.dirs [] [] [] p.n).1
  have hr := P.flush_rest (hp.upd hc) hp.fresh (Live.all_units hp.dirs) (Live.all_units ha) hd raw
      (start_rest raw hp.rest ws hw (Live.all_units hp.dirs))
  by_cases he : ∃ a, .b a ∈ units (p.step raw ws c').live ∧ P.at a = P.at b
  · obtain ⟨a, h1, h2⟩ := he
    exact .inl ⟨a, h1, h2, by rw [← h2]; exact hr.1.has a h1⟩
  · have he' : ∀ a, .b a ∈ units (p.step raw ws c').live → P.at a ≠ P.at b := fun a h1 h2 => he ⟨a, h1, h2⟩
    exact .inr ⟨he', hr.2 b hb he'⟩

/-- When the variables change but still denote the same place (bind.this.each): nothing happens if the place holds the element.
    If the program has assigned another value there since, BindThis assigns the element, and null is not assigned, because the
    previous place, which is this one, is read before the assignment (sec-bindthis step 2.a.iii.1.a). -/
theorem rerun_same_place {P : Plan} {b : BI} (h : P.D b.dir) {old : List Nat} (he : P.cell b.dir old = P.at b)
    (raw : Cell → Bool) {w : World} (hw : P.Fr w) :
    (refersTo (w.cur (P.at b)) b.tgt = true → exec raw w (.rerun b old) = w) ∧
      (refersTo (w.cur (P.at b)) b.tgt = false → refersTo ((exec raw w (.rerun b old)).cur (P.at b)) b.tgt = true) := by
  have hc : ∀ y, P.F y → w.cur y = P.r0 y := fun y hy => (hw y hy).1
  have h0 : holds w.cur b b.parts = refersTo (w.cur (P.at b)) b.tgt := P.holds_eq h b.parts hc
  refine ⟨fun ht => by simp only [exec, bindRun, h0, ht, ite_true], fun hf => ?_⟩
  obtain ⟨v, hv, _, h1, _⟩ := P.assign_eq h b.parts raw false hc (.ref b.tgt) w
  have h2 : holds w.cur b old = false := by rw [P.holds_eq h old hc, he, hf]
  simp only [exec, bindRun, h0, hf, Bool.false_eq_true, ite_false, h2]
  rw [h1, Plan.at, put_same, hv]; simp [refersTo]

/-- **What becomes of an element in a flush** (bind.this.each, bind.this.element): the teardown of its BindThis runs, once,
    exactly when its content is gone, and otherwise it stays, with the parts that the variables have now, and its render effect
    has run if they changed; an element that was not there is a new one, with a first run. For any accessors. -/
theorem flush_elements {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Run raw c p) {c' : Ctl} (hc : c'.ok) :
    (∀ b, .b b ∈ units p.live → (.drop b ∈ (p.out c').now ↔ ∀ ps, .b (b.at ps) ∉ units (p.out c').live) ∧
      ∀ ps, .b (b.at ps) ∈ units (p.out c').live → ps ≠ b.parts → .rerun (b.at ps) b.parts ∈ (p.out c').mid) ∧
    ((p.out c').now.filterMap Op.dropId).Nodup ∧
    ∀ a, .b a ∈ units (p.out c').live → (∃ old, .b (a.at old) ∈ units p.live) ∨ (p.n ≤ a.tgt.id ∧ .init a ∈ (p.out c').later) := by
  have hp := h.fit
  have hu := hp.upd hc
  refine ⟨fun b hb => ⟨⟨fun hd ps hps => ?_, fun hn => ?_⟩, fun ps hps hne => ?_⟩, hu.once, fun a ha => ?_⟩
  · rcases hu.now_ _ hd with h | ⟨x, _, e, h⟩
    · exact h
    · cases e; exact h _ hps rfl
  · rcases hu.keep b hb with h | ⟨ps, h, _⟩
    · exact h
    · exact absurd h (hn ps)
  · rcases hu.keep b hb with h | ⟨ps', h, h'⟩
    · rcases hu.now_ _ h with h | ⟨x, _, e, h⟩
      · exact h.elim
      · cases e; exact absurd rfl (h _ hps)
    · have := units_inj hu.nod h hps rfl
      simp only [Un.b.injEq, BI.at, BI.mk.injEq, true_and] at this
      subst this
      exact h'.resolve_left hne
  · rcases hu.org _ ha with h | h
    · exact .inr ⟨h.1, hu.new a ha h.1⟩
    · exact .inl h

/-- **A new tag is a new element** (bind.this.element): wherever a `svelte:element` is on a page (`owners`, `env`, `r`), if its
    tag is another one after an update, the branch is created anew, so its element and everything in it has a number that was
    not used before; the old one is destroyed. With `place_holds`, the new element is what is assigned. -/
theorem retag {c : Ctl} (hc : c.ok) {v s : Nat} {tm : Tm} {k r : Live} {ents : List Entry} {owners : List Nat}
    {env : List Part} {n : Nat} (hw : WF (.block (.sel v) tm k r)) (hf : Fresh (units k) n) (hs : c.sel v = some s)
    (hne : ∀ e ∈ nodesOf k, e.key ≠ s) :
    ∃ m r', n ≤ m ∧ (update c (.block (.sel v) tm k r) ents owners env n).1.live =
        .block (.sel v) tm (.node s none m (create c tm owners env (m + 1)).live .nil) r' ∧
      (∀ u ∈ units (create c tm owners env (m + 1)).live, n < u.id) ∧
      ∀ b, .b b ∈ units k → .drop b ∈ (update c (.block (.sel v) tm k r) ents owners env n).1.now := by
  have he : Src.entries c (.sel v) = [⟨s, none⟩] := by simp only [Src.entries, hs]
  obtain ⟨_, h1, h2, h3⟩ := (update_upd hc k (Src.entries c (.sel v)) owners env n hw.2.2.1 hf).2 hw.1
  have h0 : (update c k (Src.entries c (.sel v)) owners env n).2 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro it hit
    have e1 := h3 it hit
    rw [he, List.map_cons, List.map_nil, List.mem_singleton] at e1
    obtain ⟨e, he', e2⟩ := List.mem_map.1 (h2.subset (List.mem_map_of_mem hit))
    exact hne e he' (by rw [e2, e1])
  have hl := h1.le
  obtain ⟨r', hr'⟩ : ∃ r', (update c (.block (.sel v) tm k r) ents owners env n).1.live = .block (.sel v) tm
      (.node s none (update c k (Src.entries c (.sel v)) owners env n).1.n
        (create c tm owners env ((update c k (Src.entries c (.sel v)) owners env n).1.n + 1)).live .nil) r' := by
    simp only [update, h0]
    simp only [he, assemble, List.find?_nil, forest, push, Option.toList, List.nil_append]
    exact ⟨_, rfl⟩
  refine ⟨(update c k (Src.entries c (.sel v)) owners env n).1.n, r', hl, hr', ?_, ?_⟩
  · intro u hu
    have hl' := h1.le
    rcases ((create_upd hc tm owners env _).org u hu).old with h | ⟨_, h, _⟩
    · omega
    · cases h
  · intro b hb
    simp only [update, nowOps, List.mem_append]
    rcases h1.keep b hb with h | ⟨ps, h, _⟩
    · rw [h0] at h
      exact .inl (.inl (.inr (by simpa using h)))
    · rw [h0] at h; cases h

/-! ## When the assignment is made (bind.this.timing) -/

/-- **The scripts and the first `$effect.pre` runs come before every assignment** (bind.this.timing): while the content of
    the first render is created, which includes all scripts and first runs of `$effect.pre` callbacks, no place changes: they
    read the initial values. All assignments of the elements come after the content is in the document. -/
theorem script_reads_initial {c : Ctl} (hc : c.ok) (s : Script) (tm : Tm) (raw : Cell → Bool) (w : World)
    {X Y : List Op} (h : (mountOut s tm c).now = X ++ Y) :
    (execs raw X w).cur = w.cur ∧
      (∀ b, .b b ∈ units (mountOut s tm c).live → .init b ∈ (mountOut s tm c).later) ∧
      ∀ ph d l, .say ph d l ∈ (mountOut s tm c).ops → ph ≠ .effect → .say ph d l ∈ (mountOut s tm c).now := by
  have hu := mount_upd hc s tm
  have hq : ∀ o ∈ X, o.passive := by
    intro o ho
    rcases hu.now_ o (by rw [h]; exact List.mem_append_left _ ho) with h | ⟨_, h, _⟩
    · exact h
    · cases h
  refine ⟨?_, fun b hb => ?_, fun ph d l hl hne => ?_⟩
  · clear h
    induction X generalizing w with
    | nil => rfl
    | cons o X ih =>
      exact (ih (exec raw w o) (fun x hx => hq x (List.mem_cons_of_mem _ hx))).trans
        (exec_passive raw w (hq o List.mem_cons_self)).1
  · rcases hu.org _ hb with h | ⟨_, h⟩
    · exact hu.new b hb h.1
    · cases h
  · simp only [Out.ops, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hl
    rcases hl with (hl | hl) | hl
    · exact hl
    · obtain ⟨_, _, h, _⟩ := hu.mid_ _ hl; cases h
    · rcases hu.later_ _ hl with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · cases h; exact absurd rfl hne
      · cases h

/-- The same for content that a later flush creates: when a script or an `$effect.pre` callback reads the state, no place of the
    page has a reference to an element that this flush creates. (bind.this.timing) -/
theorem script_reads_no_new {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) {ws : List (Cell × Val)}
    {c' : Ctl} (hc : c'.ok) (hw : ∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) {X Y : List Op} (hx : (p.out c').now = X ++ Y) {b : BI}
    (hn : p.n ≤ b.tgt.id) {x : Cell} (hr : P.Rg x) :
    refersTo ((execs raw X (p.start raw ws)).cur x) b.tgt = false := by
  have hp := h.ok.2
  have hu := hp.upd hc
  have hD := Live.all_units hp.dirs
  have hs := start_rest raw hp.rest ws hw hD
  have hi := P.now_all hs hp.fresh.1 hD raw X _ _ (hs.start hD) (fun o ho =>
    (hu.now_ o (by rw [hx]; exact List.mem_append_left _ ho)).imp_right (fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩))
  refine Bool.eq_false_iff.2 (fun ht => ?_)
  have e : (execs raw X (p.start raw ws)).cur x = (p.start raw ws).cur x := by
    refine hi.rest x ?_
    rintro a ha hda rfl
    rw [(hi.gone a ha hda).1] at ht; cases ht
  rw [e] at ht
  obtain ⟨a, ha, h1, _⟩ := hs.only x hr _ ht
  have := hp.fresh.2 _ ha
  simp only [Un.id, h1] at this
  omega

/-- And they read what the places had when the flush began, at every place that no element of the page was bound to before it:
    so at the places of a component that the flush creates. The operations of the traversal are all the script and
    `$effect.pre` reads of the flush, and each new element is assigned later, after the content is in the document.
    (bind.this.timing) -/
theorem script_reads_start {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) {ws : List (Cell × Val)}
    {c' : Ctl} (hc : c'.ok) (hw : ∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) {X Y : List Op} (hx : (p.out c').now = X ++ Y) :
    (∀ x, (∀ b, .b b ∈ units p.live → P.at b ≠ x) → (execs raw X (p.start raw ws)).cur x = (p.start raw ws).cur x) ∧
      (∀ ph d l, .say ph d l ∈ (p.out c').ops → ph ≠ .effect → .say ph d l ∈ (p.out c').now) ∧
      ∀ b, .init b ∈ (p.out c').ops → .init b ∉ (p.out c').now ++ [.shown] ++ (p.out c').mid := by
  have hp := h.ok.2
  have hu := hp.upd hc
  have hD := Live.all_units hp.dirs
  have hs := start_rest raw hp.rest ws hw hD
  have hi := P.now_all hs hp.fresh.1 hD raw X _ _ (hs.start hD) (fun o ho =>
    (hu.now_ o (by rw [hx]; exact List.mem_append_left _ ho)).imp_right (fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩))
  refine ⟨fun x hn => hi.rest x (fun b hb _ => hn b hb), fun ph d l hl hne => ?_, fun b _ hb => ?_⟩
  · simp only [Out.ops, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hl
    rcases hl with (hl | hl) | hl
    · exact hl
    · obtain ⟨_, _, _, _, h⟩ := hu.mid_ _ hl; cases h
    · rcases hu.later_ _ hl with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · cases h; exact absurd rfl hne
      · cases h
  · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hb
    rcases hb with hb | hb
    · rcases hu.now_ _ hb with h | ⟨_, _, h, _⟩
      · exact h
      · cases h
    · obtain ⟨_, _, _, _, h⟩ := hu.mid_ _ hb; cases h

/-- The order of the user effects of a flush. -/
theorem Page.Ok.ord {P : Plan} {c : Ctl} {p : Page} (h : p.Ok P c) {c' : Ctl} (hc : c'.ok) : (p.out c').later.Pairwise Before :=
  ((update_ord hc h.pos p.live [] [] [] p.n h.wf h.fresh (Nat.le_refl _) h.fresh.2 (by simp)).1 h.top).pw

/-- **The first run of each `$effect` comes after the assignment** (bind.this.timing), in every flush and for any accessors:
    among the user effects, the first run of the BindThis of each directive that a component contains comes before the `$effect`
    callbacks of the component. -/
theorem effect_after_init {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Run raw c p) {c' : Ctl} (hc : c'.ok) :
    (p.out c').later.Pairwise Before ∧
      ∀ (s : Script) (tm : Tm), (mountOut s tm c').later.Pairwise Before :=
  ⟨h.fit.ord hc, fun s tm => (create_ord hc Nat.zero_lt_one (.comp s tm .nil) [] [] 1 (Nat.le_refl _) (by simp)).pw⟩

theorem effect_sees_aux {P : Plan} {B A : List Un} {now mid later : List Op} {n m : Nat} (hu : Upd B A now mid later n m)
    (hB : Fresh B n) (hDB : P.Dirs B) (hD : P.Dirs A) (hd : P.Distinct A) (raw : Cell → Bool) {w : World} (hr : P.Rest B w)
    (ho : later.Pairwise Before) {X Y : List Op} {d : Nat} {l : Look} (hx : later = X ++ .say .effect d l :: Y) {b : BI}
    (hb : .b b ∈ A) (hbo : b.owner = d) :
    refersTo ((execs raw (now ++ [.shown] ++ mid ++ X) w).cur (P.at b)) b.tgt = true := by
  have h := P.flush_later hu hB hDB hD hd raw hr
  rw [hx] at h
  have h := P.later_all hu.nod hD hd raw X _ _ h (by
    intro o ho'
    rcases hu.later_ o (by rw [hx]; exact List.mem_append_left _ ho') with ⟨c, l, rfl, _⟩ | ⟨x, h1, _, h2⟩
    · exact .inl trivial
    · exact .inr ⟨x, h1, h2⟩)
  rw [← execs_append] at h
  rcases h.has b hb with h | h
  · exact h
  · rcases List.mem_cons.1 h with h | h
    · cases h
    · rw [hx, List.pairwise_append, List.pairwise_cons] at ho
      exact absurd hbo (ho.2.1.1 _ h d l b rfl rfl)

/-- **The first run of each `$effect` sees the element** (bind.this.timing): on the first render, and in every later flush
    that creates a component, when an `$effect` callback of a component runs for the first time, the place of each
    `bind:this` directive that the component contains holds a reference to its element. -/
theorem effect_sees_element {P : Plan} {raw : Cell → Bool} :
    (∀ (s : Script) (tm : Tm) (c : Ctl) (rd : Reader), c.ok → tm.all P.D → (∀ y, P.F y → rd y = P.r0 y) →
      (∀ x, P.Rg x → ∀ t, refersTo (rd x) t = false) → P.Distinct (units (mountOut s tm c).live) →
      ∀ (X Y : List Op) (d : Nat) (l : Look) (b : BI), (mountOut s tm c).later = X ++ .say .effect d l :: Y →
        .b b ∈ units (mountOut s tm c).live → b.owner = d →
        refersTo ((execs raw ((mountOut s tm c).now ++ [.shown] ++ (mountOut s tm c).mid ++ X) ⟨rd, rd, [], false⟩).cur (P.at b))
          b.tgt = true) ∧
    ∀ (c : Ctl) (p : Page), Reach P raw c p → ∀ (ws : List (Cell × Val)) (c' : Ctl), c'.ok →
      (∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) → P.Distinct (units (p.out c').live) →
      ∀ (X Y : List Op) (d : Nat) (l : Look) (b : BI), (p.out c').later = X ++ .say .effect d l :: Y →
        .b b ∈ units (p.out c').live → b.owner = d →
        refersTo ((execs raw ((p.out c').now ++ [.shown] ++ (p.out c').mid ++ X) (p.start raw ws)).cur (P.at b)) b.tgt = true := by
  constructor
  · intro s tm c rd hc htm hF h0 hd X Y d l b hx hb hbo
    have ha : (mountOut s tm c).live.all P.D := create_all (.comp s tm .nil) ⟨htm, trivial⟩ [] [] 1
    exact effect_sees_aux (mount_upd hc s tm) ⟨by simp, by simp⟩ (fun _ h => by cases h) (Live.all_units ha) hd raw
      (empty_rest hF h0) (create_ord hc Nat.zero_lt_one (.comp s tm .nil) [] [] 1 (Nat.le_refl _) (by simp)).pw hx hb hbo
  · intro c p h ws c' hc hw hd X Y d l b hx hb hbo
    have hp := h.ok.2
    have ha : (p.out c').live.all P.D := (update_all p.live hp.dirs [] [] [] p.n).1
    exact effect_sees_aux (hp.upd hc) hp.fresh (Live.all_units hp.dirs) (Live.all_units ha) hd raw
      (start_rest raw hp.rest ws hw (Live.all_units hp.dirs)) (hp.ord hc) hx hb hbo

/-! ## The calls of the accessors (bind.this.function) -/

/-- The calls of the setter of a function binding, and the logged reads, that an operation makes in a state. -/
def evs (_raw : Cell → Bool) (w : World) : Op → List Ev
  | .say ph _ l => [.read ph l.label (l.read (if ph = .tear then w.view else w.cur))]
  | .shown | .own _ => []
  | .init b => if holds w.cur b b.parts then [] else [.call b (.ref b.tgt)]
  | .rerun b old =>
    if holds w.cur b b.parts then []
    else .call b (.ref b.tgt) :: if holds w.cur b old then [.call b .null] else []
  | .drop b => if holds w.view b b.parts then [.call b .null] else []

theorem assign_log (raw : Cell → Bool) (all : Bool) (rd : Reader) (b : BI) (ps : List Nat) (v : Val) (w : World) :
    (assign raw all rd b ps v w).log = w.log ++ [.call b v] := by
  rw [assign]; split <;> rfl

theorem exec_log (raw : Cell → Bool) (w : World) (o : Op) : (exec raw w o).log = w.log ++ evs raw w o := by
  cases o with
  | say ph c l => rfl
  | shown => exact (List.append_nil _).symm
  | own _ => exact (List.append_nil _).symm
  | init b =>
    simp only [exec, bindRun, evs]
    split
    · exact (List.append_nil _).symm
    · exact assign_log ..
  | rerun b old =>
    simp only [exec, bindRun, evs]
    split
    · exact (List.append_nil _).symm
    · split
      · rw [assign_log, assign_log, List.append_assoc]; rfl
      · exact assign_log ..
  | drop b =>
    simp only [exec, bindDrop, evs]
    split
    · exact assign_log ..
    · exact (List.append_nil _).symm

/-- **When the setter is called** (bind.this.function): for any accessors, thus also for the two functions of a function
    binding. The operations of a page run in order, and each appends to the log what `evs` says for the state in which it
    runs. The first run of a BindThis calls the setter with the element exactly when the getter does not return a reference
    to it (the element itself or a state proxy of it), and its teardown calls the setter with null exactly when the getter still
    returns one; otherwise nothing is called and nothing changes. -/
theorem setter_calls (raw : Cell → Bool) (w : World) (X Y : List Op) (o : Op) :
    (execs raw (X ++ o :: Y) w).log =
        (execs raw X w).log ++ evs raw (execs raw X w) o ++ (execs raw Y (exec raw (execs raw X w) o)).log.drop
          (exec raw (execs raw X w) o).log.length ∧
      (∀ b, o = .init b →
        (holds (execs raw X w).cur b b.parts = true → evs raw (execs raw X w) o = [] ∧ exec raw (execs raw X w) o = execs raw X w) ∧
        (holds (execs raw X w).cur b b.parts = false → evs raw (execs raw X w) o = [.call b (.ref b.tgt)])) ∧
      ∀ b, o = .drop b →
        (holds (execs raw X w).view b b.parts = true → evs raw (execs raw X w) o = [.call b .null]) ∧
        (holds (execs raw X w).view b b.parts = false → evs raw (execs raw X w) o = [] ∧ exec raw (execs raw X w) o = execs raw X w) := by
  have hpre : ∀ (Y : List Op) (w : World), ∃ L, (execs raw Y w).log = w.log ++ L := by
    intro Y
    induction Y with
    | nil => exact fun w => ⟨[], (List.append_nil _).symm⟩
    | cons o Y ih =>
      intro w
      obtain ⟨L, h⟩ := ih (exec raw w o)
      exact ⟨evs raw w o ++ L, by rw [← List.append_assoc, ← exec_log]; exact h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [execs_append]
    change (execs raw Y (exec raw (execs raw X w) o)).log = _
    obtain ⟨L, h⟩ := hpre Y (exec raw (execs raw X w) o)
    rw [← exec_log, h, List.drop_left]
  · rintro b rfl
    exact ⟨fun h => by simp [evs, exec, bindRun, h], fun h => by simp [evs, h]⟩
  · rintro b rfl
    exact ⟨fun h => by simp [evs, h], fun h => by simp [evs, exec, bindDrop, h]⟩

/-- Every directive has these operations (bind.this.function): on the first render, each `bind:this` of the page has its first
    run, after the content is in the document; when a branch is destroyed, each `bind:this` in it has its teardown, once, and
    no other one has. No assumption is made about the accessors. -/
theorem setter_ops {c : Ctl} (hc : c.ok) (s : Script) (tm : Tm) :
    (∀ b, .b b ∈ units (mountOut s tm c).live → ∃ X Y, (mountOut s tm c).ops = X ++ .init b :: Y ∧ .shown ∈ X) ∧
      ∀ (nid : Nat) (k : Live) (b : BI), (.drop b ∈ destroyTop nid k ↔ .b b ∈ units k) ∧
        (((units k).map Un.id).Nodup → ((destroyTop nid k).filterMap Op.dropId).Nodup) := by
  have hu := mount_upd hc s tm
  refine ⟨fun b hb => ?_, fun nid k b => ⟨destroyTop_drop nid k b, destroyTop_once nid⟩⟩
  have hi : .init b ∈ (mountOut s tm c).later := by
    rcases hu.org _ hb with h | ⟨_, h⟩
    · exact hu.new b hb h.1
    · cases h
  obtain ⟨X, Y, h⟩ := List.append_of_mem hi
  exact ⟨(mountOut s tm c).now ++ [.shown] ++ (mountOut s tm c).mid ++ X, Y,
    by simp only [Out.ops, h, List.append_assoc], by simp⟩

/-! ## Nullish objects (bind.this.nullish-object) -/

/-- An object of the member chain `root.steps` is `undefined` or `null` in the view `rd`: the value of a proper prefix of the
    chain. (bind.this.nullish-object) -/
def NullishOn (rd : Reader) (ps : List Nat) (root : Nat) (steps : List Step) : Prop :=
  ∃ pre post, steps = pre ++ post ∧ post ≠ [] ∧ (readChain rd ps (.obj root) pre).nullish = true

theorem readChain_append (rd : Reader) (ps : List Nat) (post : List Step) (hp : post ≠ []) (pre : List Step) : ∀ v,
    (readChain rd ps v pre).nullish = true → readChain rd ps v (pre ++ post) = .undef := by
  induction pre with
  | nil =>
    intro v h
    obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hp
    cases v <;> simp_all [readChain, Val.nullish]
  | cons k ks ih =>
    intro v h
    cases v with
    | obj n => exact ih _ h
    | _ => rfl

/-- **A nullish object on the way gives `undefined`** (bind.this.nullish-object): the read of an assignment binding made by
    BindThis does not throw; it gives `undefined`, which is not a reference. So the teardown of the BindThis assigns nothing,
    calls nothing and raises no error, whatever the state is; and when the parts change and an object on the way to the previous
    place is nullish, nothing is done but the assignment of the element at the new place. -/
theorem nullish_object {b : BI} {deep : Bool} {root : Nat} {init : List Step} {last : Step}
    (hb : b.dir.acc = chainAcc deep root init last) :
    (∀ rd ps, NullishOn rd ps root (init ++ [last]) → b.dir.acc.get rd ps = .undef ∧ holds rd b ps = false) ∧
      (∀ raw w, NullishOn w.view b.parts root (init ++ [last]) → exec raw w (.drop b) = w) ∧
      ∀ raw w old, NullishOn w.cur old root (init ++ [last]) →
        exec raw w (.rerun b old) =
          if holds w.cur b b.parts then w else assign raw false w.cur b b.parts (.ref b.tgt) w := by
  have h1 : ∀ rd ps, NullishOn rd ps root (init ++ [last]) → b.dir.acc.get rd ps = .undef ∧ holds rd b ps = false := by
    rintro rd ps ⟨pre, post, e, hne, h⟩
    have : b.dir.acc.get rd ps = .undef := by
      rw [hb]
      simp only [chainAcc, e]
      exact readChain_append rd ps post hne pre _ h
    exact ⟨this, by rw [holds, this]; rfl⟩
  refine ⟨h1, fun raw w h => ?_, fun raw w old h => ?_⟩
  · simp [exec, bindDrop, (h1 _ _ h).2]
  · by_cases hh : holds w.cur b b.parts = true
    · simp [exec, bindRun, hh]
    · simp [exec, bindRun, hh, (h1 _ _ h).2]

/-- The assignment itself is an ordinary one: when the object that holds the place is nullish, it throws. So the first run of a
    BindThis (step 2.a.iii.1.b) throws when the object is nullish then; bind.this.nullish-object says nothing is thrown only
    of the read and of the steps that assign null. (sec-bind-this) -/
theorem nullish_assign_throws {b : BI} {deep : Bool} {root : Nat} {init : List Step} {last : Step}
    (hb : b.dir.acc = chainAcc deep root init last) (raw : Cell → Bool) (w : World)
    (h : (readChain w.cur b.parts (.obj root) init).nullish = true) : (exec raw w (.init b)).thrown = true := by
  have h1 := ((nullish_object hb).1 w.cur b.parts ⟨init, [last], rfl, by simp, h⟩).2
  have h2 : b.dir.acc.set w.cur (.ref b.tgt) b.parts = none := by
    rw [hb]
    simp only [chainAcc, chainCell]
    split
    · rename_i n e; rw [e] at h; cases h
    · rfl
  simp [exec, bindRun, h1, assign, h2]

/-- The objects of the member chain from the value `v` along `steps` are found at places of the frame, and the last one is
    `n`. -/
def Along (F : Cell → Prop) (r0 : Reader) (ps : List Nat) : Val → List Step → Nat → Prop
  | .obj m, [], n => m = n
  | .obj m, k :: ks, n => F (m, k.key ps) ∧ Along F r0 ps (r0 (m, k.key ps)) ks n
  | _, _, _ => False

theorem along_read {F : Cell → Prop} {r0 rd : Reader} {ps : List Nat} (hr : ∀ y, F y → rd y = r0 y) (steps : List Step) :
    ∀ {v : Val} {n : Nat}, Along F r0 ps v steps n → ∀ post, readChain rd ps v (steps ++ post) = readChain rd ps (.obj n) post := by
  induction steps with
  | nil =>
    intro v n h post
    cases v <;> first | exact h.elim | (cases h; rfl)
  | cons k ks ih =>
    intro v n h post
    cases v <;> first | exact h.elim | skip
    simp only [List.cons_append, readChain, hr _ h.1]
    exact ih h.2 post

/-- The member chains of assignment bindings satisfy the assumptions of `Plan`: the place of `root.init….last` is the property
    `last` of the object that the chain leads to, as long as the objects on the way stay. (sec-bindingaccessors) -/
theorem chain_plain {F : Cell → Prop} {r0 : Reader} (deep : Bool) {root n : Nat} {init : List Step} {last : Step}
    {ps : List Nat} (h : Along F r0 ps (.obj root) init n) (hF : ¬ F (n, last.key ps)) :
    Plain F r0 (chainAcc deep root init last) ps (n, last.key ps) := by
  refine ⟨hF, fun rd hr => ⟨?_, fun v => ⟨stored deep v, ?_, fun t => ?_, ?_⟩⟩⟩
  · simp only [chainAcc, along_read hr init h, readChain]
  · have := along_read hr init h []
    rw [List.append_nil] at this
    simp only [chainAcc, chainCell, this, readChain, Option.map_some]
  · cases v <;> simp only [stored]
    split <;> rfl
  · rintro rfl; rfl

/-! ## When null is assigned (bind.this.destroy-timing) -/

/-- **When null is assigned** (bind.this.destroy-timing), in every flush and when the page is unmounted, for any accessors:
    each null belongs to the destruction of a branch effect `(nid, k)` that is an outermost destroyed one (`Gone`; the root
    effect 0 when the page is unmounted), and is assigned in the teardown of `host`, that effect or the effect of the component
    that contains the directive if this is further inside; there it comes after the operations that destroy the descendants of
    `host` (which are all their teardowns, `destroyF_teardowns`) and before its other teardown steps. -/
theorem null_timing (p : Page) (c' : Ctl) :
    Placed (Gone c' p.live []) (p.out c').now ∧ Placed (· = (0, p.live)) (destroyTop 0 p.live) ∧
      ∀ l : Live, (destroyF l).1.filter Op.notDrop = teardowns l :=
  ⟨(update_placed p.live [] [] [] p.n).1, .top 0 p.live rfl, destroyF_teardowns⟩

/-- The `bind:this` directives of content, in the order in which DestroyEffectChildren destroys their BindThis effects,
    which is the order of the content (sec-destroyeffect). -/
def binds : Live → List BI
  | .nil => []
  | .bind b r => b :: binds r
  | .comp _ _ k r | .block _ _ k r | .node _ _ _ k r => binds k ++ binds r

theorem destroyF_order : ∀ l : Live, (destroyF l).2.reverse.Sublist (binds l)
  | .nil => .slnil
  | .bind b r => by
    simp only [destroyF, binds, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    exact (destroyF_order r).cons_cons b
  | .comp _ _ k r | .block _ _ k r => by
    simp only [destroyF, binds, List.reverse_append]
    exact (destroyF_order k).append (destroyF_order r)
  | .node _ _ _ k r => by
    simp only [destroyF, binds, List.reverse_append, ← List.filter_reverse]
    exact ((List.filter_sublist).trans (destroyF_order k)).append (destroyF_order r)

/-- **The order of several nulls in one teardown** (bind.this.destroy-timing: "the one whose BindThis effect is destroyed
    last assigns first"): the nulls that the teardown of a branch effect assigns stand together, after the operations of its
    descendants and before its other teardown steps, and read backwards they are in the order in which the BindThis effects
    are destroyed (`binds`); for the outermost destroyed effect, and for the effect of a component inside it. -/
theorem null_order :
    (∀ (nid : Nat) (k : Live), ∃ G : List BI, destroyTop nid k = (destroyF k).1 ++ G.map .drop ++ [.own nid] ∧
      G.reverse.Sublist (binds k)) ∧
    ∀ a b (nid : Nat) (k r : Live), ∃ G : List BI,
      (destroyF (.node a b nid k r)).1 = (destroyF k).1 ++ G.map .drop ++ [.own nid] ++ (destroyF r).1 ∧
        G.reverse.Sublist (binds k) := by
  refine ⟨fun nid k => ⟨_, rfl, destroyF_order k⟩, fun a b nid k r => ⟨_, rfl, ?_⟩⟩
  rw [← List.filter_reverse]
  exact List.filter_sublist.trans (destroyF_order k)

/-- **The component still sees the element** (bind.this.destroy-timing): when a flush destroys content, or the page is
    unmounted, each `onDestroy` callback and `$effect` teardown of a component runs while the place of every `bind:this`
    directive that the component contains still holds a reference to the element, in the teardown view that the callback
    reads. `X` are the operations of the flush, or of the unmount, before the callback. -/
theorem teardown_sees_element {P : Plan} {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Reach P raw c p) :
    (∀ (X Y : List Op) (l : Look) (b : BI), .b b ∈ units p.live → destroyTop 0 p.live = X ++ .say .tear b.owner l :: Y →
      refersTo ((execs raw X (settle p.w)).view (P.at b)) b.tgt = true) ∧
    ∀ (ws : List (Cell × Val)) (c' : Ctl), c'.ok → (∀ x ∈ ws, ¬ P.F x.1 ∧ ¬ P.Rg x.1) →
      ∀ (X Y : List Op) (l : Look) (b : BI), .b b ∈ units p.live → (p.out c').now = X ++ .say .tear b.owner l :: Y →
        refersTo ((execs raw X (p.start raw ws)).view (P.at b)) b.tgt = true := by
  have hp := h.ok.2
  have hD := Live.all_units hp.dirs
  have before : ∀ {ops X Y : List Op} {l : Look} {b : BI}, ops.Pairwise NullLast → ops = X ++ .say .tear b.owner l :: Y →
      .drop b ∉ X := by
    intro ops X Y l b hn e hb
    rw [e, List.pairwise_append] at hn
    exact hn.2.2 _ hb _ List.mem_cons_self b l rfl rfl
  constructor
  · intro X Y l b hb hx
    have hr : P.Rest (units p.live) (settle p.w) :=
      ⟨fun y hy => ⟨(hp.rest.fr y hy).1, (hp.rest.fr y hy).1⟩, fun _ _ => rfl, hp.rest.has, hp.rest.only⟩
    have h1 := P.now_all hr hp.fresh.1 hD raw X _ _ (hr.start hD) (fun o ho =>
      destroyTop_only 0 p.live o (by rw [hx]; exact List.mem_append_left _ ho))
    exact (h1.here b hb (fun h' => h'.elim id (before (destroyTop_nullLast 0 p.live hp.fresh.1) hx))).2
  · intro ws c' hc hw X Y l b hb hx
    have hs := start_rest raw hp.rest ws hw hD
    have h1 := P.now_all hs hp.fresh.1 hD raw X _ _ (hs.start hD) (fun o ho =>
      ((hp.upd hc).now_ o (by rw [hx]; exact List.mem_append_left _ ho)).imp_right (fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩))
    exact (h1.here b hb (fun h' => h'.elim id (before (flush_nullLast h.run hc).1 hx))).2

end SvelteRender.Pkg11Bindings08
