/-
  Annex D.6 (SvelteRender), package 15-components-08: the events of a page. In every page that events can
  reach, the tree, the document and the state fit together (`World.Ok`); `Mono` says what a sequence of events
  cannot undo: what has been created and logged stays, and a node that has left the tree never comes back,
  nor are its callbacks called again.
-/
import SvelteRender.Pkg15Components08Pass

namespace SvelteRender.Pkg15Components08

/-- The nodes in the mounted trees, with whether they are in the document. See sec-destroyeffect. -/
def World.items (w : World) : List (Nat × Bool) := nodesSL true w.roots

/-- Whether the nodes of the branch have been inserted. See sec-createbranchslot. -/
def Sub.shown : Sub → Bool
  | .mk _ sh _ _ _ _ => sh

/-- What holds of every page. See sec-reactivity-effect-records. -/
structure World.Ok (w : World) : Prop where
  ti : TI w.items w.s
  wf : wfSL w.s.made w.roots
  shown : ∀ x ∈ w.roots, x.shown = true
  fit : fitSL w.s.made [] w.roots

/-- What later pages keep of an earlier one. See sec-component-mount. -/
structure Mono (w w' : World) : Prop where
  made : ∃ ms, w'.s.made = w.s.made ++ ms
  log : ∃ es, w'.s.log = w.s.log ++ es ∧ ∀ k, k.n < w.s.made.length → k.n ∉ ids w.items →
    ∀ c, Ev.run k c ∉ es ∧ Ev.clean k c ∉ es
  new : New w.s.made.length w.items w'.items

theorem Mono.refl (w : World) : Mono w w := ⟨⟨[], by simp⟩, ⟨[], by simp, by simp⟩, New.refl _ _⟩

theorem Mono.le {w w' : World} (h : Mono w w') : w.s.made.length ≤ w'.s.made.length := by
  obtain ⟨ms, h1⟩ := h.made; rw [h1]; simp

theorem Mono.gone {w w' : World} (h : Mono w w') {n : Nat} (h1 : n < w.s.made.length) (h2 : n ∉ ids w.items) :
    n ∉ ids w'.items := by
  intro hc
  obtain ⟨b, hb⟩ := mem_ids.mp hc
  rcases h.new _ hb with h3 | h3 | ⟨_, h3⟩
  · exact absurd h1 (by simp only at h3; omega)
  · exact h2 (mem_ids.mpr ⟨_, h3⟩)
  · exact h2 (mem_ids.mpr ⟨_, h3⟩)

theorem Mono.trans {a b c : World} (h : Mono a b) (g : Mono b c) : Mono a c := by
  obtain ⟨ms, h1⟩ := h.made
  obtain ⟨es, h2, h3⟩ := h.log
  obtain ⟨ms', g1⟩ := g.made
  obtain ⟨es', g2, g3⟩ := g.log
  refine ⟨⟨ms ++ ms', by rw [g1, h1, List.append_assoc]⟩, ⟨es ++ es', by rw [g2, h2, List.append_assoc], fun k k1 k2 c => ?_⟩,
    h.new.trans g.new h.le⟩
  have := h3 k k1 k2 c
  have := g3 k (Nat.lt_of_lt_of_le k1 h.le) (h.gone k1 k2) c
  simp_all

theorem PassOk.world {m : Mode} {w w' : World} (h : PassOk m [] [] w.items w'.items w.s w'.s)
    (hw : wfSL w'.s.made w'.roots) (hs : ∀ x ∈ w'.roots, x.shown = true)
    (hf : fitSL w'.s.made [] w'.roots) : w'.Ok ∧ Mono w w' := by
  obtain ⟨es, l1, l2, l3⟩ := h.step.log
  refine ⟨⟨by have := h.ti; simpa using this, hw, hs, hf⟩, ⟨h.step.made, ⟨es, l1, fun k _ k2 c => ⟨fun hc => ?_, fun hc => k2 (l3 k c hc)⟩⟩, h.new⟩⟩
  have := l2 _ hc; simp [Ev.isRun] at this

/-! ## The passes over the page -/

theorem passR_spec (m : Mode) : ∀ (xs : List Sub) (A B : List (Nat × Bool)) (s : St),
    TI (A ++ nodesSL true xs ++ B) s → wfSL s.made xs → (∀ x ∈ xs, x.shown = true) → fitSL s.made [] xs →
    Sep s.made (A ++ B) (nodesSL true xs) →
    PassOk m A B (nodesSL true xs) (nodesSL true (passR m xs s).1) s (passR m xs s).2 ∧
      wfSL (passR m xs s).2.made (passR m xs s).1 ∧ (∀ x ∈ (passR m xs s).1, x.shown = true) ∧
      (m = .flush → settledSL none (passR m xs s).1) ∧ fitSL (passR m xs s).2.made [] (passR m xs s).1
  | [], A, B, s, h, hw, _, _, _ => ⟨PassOk.same h, trivial, by simp [passR], fun _ => trivial, trivial⟩
  | .mk k sh inert fade ns kids :: xs, A, B, s, h, hw, hs, hf, hsp => by
    have hsh : sh = true := hs _ (List.mem_cons_self ..)
    subst hsh
    have hsl : ∀ x : Sub, nodesSL true [x] = nodesS true x := fun x => by simp [nodesSL]
    have h0 : TI (A ++ nodesS true (.mk k true inert fade ns kids) ++ (nodesSL true xs ++ B)) s := by
      simpa [nodesSL, List.append_assoc] using h
    have hsx : Sep s.made (A ++ (nodesSL true xs ++ B)) (nodesS true (.mk k true inert fade ns kids)) :=
      sep_next (anc := []) h0.nd (fitSL_owner true xs hf.2) (by simp) (by simp only [nodesSL] at hsp; exact hsp.left)
    simp only [passR]
    have first : ∀ y : List Sub × St, (y = if inert then
          if m = .finish then ([], destroy (.mk k true inert fade ns kids) s) else ([.mk k true inert fade ns kids], s)
        else ([.mk k true inert fade ns (passEL m kids s).1], (passEL m kids s).2)) →
        PassOk m A (nodesSL true xs ++ B) (nodesS true (.mk k true inert fade ns kids)) (nodesSL true y.1) s y.2 ∧
          wfSL y.2.made y.1 ∧ (∀ x ∈ y.1, x.shown = true) ∧ (m = .flush → settledSL none y.1) ∧ fitSL y.2.made [] y.1 := by
      intro y hy
      split at hy
      · rename_i hi
        split at hy
        · rename_i hf
          subst hy
          exact ⟨destroy_spec (by rw [hf]; decide) h0 hw.1 hsx, trivial, by simp, fun _ => trivial, trivial⟩
        · subst hy
          exact ⟨by rw [hsl]; exact PassOk.same h0, ⟨hw.1, trivial⟩, by simp [Sub.shown], fun _ => ⟨.inl hi, trivial⟩, hf.1, trivial⟩
      · subst hy
        obtain ⟨sk, hk⟩ := sep_kids h0.nd hf.1 (by simp) hsx
        obtain ⟨p1, p2, p3, p4⟩ := passEL_spec m true (fun _ => rfl) kids (A ++ ns.map (·, true)) (nodesSL true xs ++ B) s (ns ++ [])
          (by simpa [nodesS, List.append_assoc] using h0) hw.1.2.2 hf.1.2.2 hk sk
        refine ⟨?_, ⟨wfS_kids hw.1 p1.step.made (fun u => passEL_users m u kids s) p2, trivial⟩, by simp [Sub.shown],
          fun hf => ⟨.inr ⟨fun _ hc => (by cases hc), rfl, p3 hf⟩, trivial⟩,
          fitS_kids hf.1 p1.step.made (fun n hn => p1.step.apart (hw.1.1 n hn)) p4, trivial⟩
        rw [hsl]; exact passOk_ns p1
    generalize hy : (if inert then
          if m = .finish then ([], destroy (.mk k true inert fade ns kids) s) else ([.mk k true inert fade ns kids], s)
        else ([.mk k true inert fade ns (passEL m kids s).1], (passEL m kids s).2) : List Sub × St) = y
    obtain ⟨p1, p2, p3, p4, p5⟩ := first y hy.symm
    have h1 : TI (A ++ nodesSL true y.1 ++ nodesSL true xs ++ B) y.2 := by have := p1.ti; simpa [List.append_assoc] using this
    obtain ⟨q1, q2, q3, q4, q5⟩ := passR_spec m xs (A ++ nodesSL true y.1) B y.2 h1
      (p1.step.wfSL hw.2) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (p1.step.fitSL true hf.2 fun n hn => h0.lt n (by simp only [ids_append, List.mem_append]; exact .inr (.inl hn)))
      (sep_prev (anc := []) h1.nd (fitSL_owner true y.1 p5) (by simp)
        (p1.step.sep (by simp only [nodesSL] at hsp; exact hsp.right) (lt_around h)))
    refine ⟨?_, by rw [wfSL_app]; exact ⟨q1.step.wfSL p2, q2⟩, fun x hx => ?_, fun hf => by rw [settledSL_app]; exact ⟨p4 hf, q4 hf⟩, by
      rw [fitSL_app]
      exact ⟨q1.step.fitSL true p5 fun n hn => h1.lt n (by simp only [ids_append, List.mem_append]; exact .inl (.inl (.inr hn))), q5⟩⟩
    · have := p1.seq q1
      rw [nodesSL_app]; exact this
    · rcases List.mem_append.mp hx with hx | hx
      · exact p3 x hx
      · exact q3 x hx

theorem World.pass_spec {w : World} (h : w.Ok) (m : Mode) : (w.pass m).Ok ∧ Mono w (w.pass m) ∧
    (m = .flush → settledSL none (w.pass m).roots) ∧ (m = .eager → (w.pass m).s.doc = w.s.doc) ∧
    ∃ es, (w.pass m).s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := passR_spec m w.roots [] [] w.s (by have := h.ti; simpa [World.items] using this) h.wf h.shown
    h.fit (by intro i hi; simp [ids] at hi)
  obtain ⟨es, l1, l2, _⟩ := p1.step.log
  obtain ⟨a, b⟩ := PassOk.world (w := w) (w' := w.pass m) p1 p2 p3 p5
  exact ⟨a, b, p4, p1.doc, es, l1, l2⟩

theorem unmountR_spec (k : Nat) (o : Bool) : ∀ (xs : List Sub) (A B : List (Nat × Bool)) (s : St),
    TI (A ++ nodesSL true xs ++ B) s → wfSL s.made xs → (∀ x ∈ xs, x.shown = true) → fitSL s.made [] xs →
    Sep s.made (A ++ B) (nodesSL true xs) →
    PassOk .finish A B (nodesSL true xs) (nodesSL true (unmountR k o xs s).1) s (unmountR k o xs s).2 ∧
      wfSL (unmountR k o xs s).2.made (unmountR k o xs s).1 ∧ (∀ x ∈ (unmountR k o xs s).1, x.shown = true) ∧
      fitSL (unmountR k o xs s).2.made [] (unmountR k o xs s).1
  | [], A, B, s, h, hw, _, _, _ => ⟨PassOk.same h, trivial, by simp [unmountR], trivial⟩
  | .mk k' sh inert fade ns kids :: xs, A, B, s, h, hw, hs, hf, hsp => by
    have hsh : sh = true := hs _ (List.mem_cons_self ..)
    subst hsh
    have hsl : ∀ x : Sub, nodesSL true [x] = nodesS true x := fun x => by simp [nodesSL]
    have h0 : TI (A ++ nodesS true (.mk k' true inert fade ns kids) ++ (nodesSL true xs ++ B)) s := by
      simpa [nodesSL, List.append_assoc] using h
    have hsx : Sep s.made (A ++ (nodesSL true xs ++ B)) (nodesS true (.mk k' true inert fade ns kids)) :=
      sep_next (anc := []) h0.nd (fitSL_owner true xs hf.2) (by simp) (by simp only [nodesSL] at hsp; exact hsp.left)
    simp only [unmountR]
    generalize hy : (if inert || k' != k then ([.mk k' true inert fade ns kids], s)
      else if o && fade then ([.mk k' true true fade ns kids], s)
      else ([], destroy (.mk k' true inert fade ns kids) s) : List Sub × St) = y
    have first : PassOk .finish A (nodesSL true xs ++ B) (nodesS true (.mk k' true inert fade ns kids)) (nodesSL true y.1) s y.2 ∧
          wfSL y.2.made y.1 ∧ (∀ x ∈ y.1, x.shown = true) ∧ fitSL y.2.made [] y.1 := by
      split at hy
      · subst hy; exact ⟨by rw [hsl]; exact PassOk.same h0, ⟨hw.1, trivial⟩, by simp [Sub.shown], hf.1, trivial⟩
      · split at hy
        · subst hy; exact ⟨by rw [hsl]; exact PassOk.same h0, ⟨hw.1, trivial⟩, by simp [Sub.shown], hf.1, trivial⟩
        · subst hy; exact ⟨destroy_spec (by decide) h0 hw.1 hsx, trivial, by simp, trivial⟩
    obtain ⟨p1, p2, p3, p5⟩ := first
    have h1 : TI (A ++ nodesSL true y.1 ++ nodesSL true xs ++ B) y.2 := by have := p1.ti; simpa [List.append_assoc] using this
    obtain ⟨q1, q2, q3, q5⟩ := unmountR_spec k o xs (A ++ nodesSL true y.1) B y.2 h1
      (p1.step.wfSL hw.2) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (p1.step.fitSL true hf.2 fun n hn => h0.lt n (by simp only [ids_append, List.mem_append]; exact .inr (.inl hn)))
      (sep_prev (anc := []) h1.nd (fitSL_owner true y.1 p5) (by simp)
        (p1.step.sep (by simp only [nodesSL] at hsp; exact hsp.right) (lt_around h)))
    refine ⟨?_, by rw [wfSL_app]; exact ⟨q1.step.wfSL p2, q2⟩, fun x hx => ?_, by
      rw [fitSL_app]
      exact ⟨q1.step.fitSL true p5 fun n hn => h1.lt n (by simp only [ids_append, List.mem_append]; exact .inl (.inl (.inr hn))), q5⟩⟩
    · have := p1.seq q1
      rw [nodesSL_app]; exact this
    · rcases List.mem_append.mp hx with hx | hx
      · exact p3 x hx
      · exact q3 x hx

/-! ## The events -/

/-- `mount` (sec-mount): the content is created and in the document, and no callback has been called. -/
theorem mount_spec {w : World} (h : w.Ok) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) :
    (mount w ps ss b).Ok ∧ Mono w (mount w ps ss b) ∧
      (∃ es, (mount w ps ss b).s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false ∧ x.isClean = false) ∧
      (∃ l, ShowsE [w.count] (.comp ps ss b) l ∧
        ((mount w ps ss b).s.made.drop w.s.made.length).map (fun m => (m.path, m.what)) = l) ∧
      ∀ n, w.s.made.length ≤ n → n < (mount w ps ss b).s.made.length → n ∈ (mount w ps ss b).s.doc := by
  obtain ⟨i1, i2, l, i3, i4⟩ := instE_spec ⟨0, []⟩ [w.count] (.comp ps ss b) w.s h.ti.inv (.inl ⟨ps, ss, b, rfl⟩)
  have ld := comp_laid ⟨0, []⟩ [w.count] ps ss b w.s h.ti.inv
  unfold mount
  generalize instE ⟨0, []⟩ [w.count] (.comp ps ss b) w.s = y at i1 i2 i4 ld
  have hfar : ∀ n, n < w.s.made.length → ∀ i, w.s.made.length ≤ i → direct y.2.made n i = false := by
    intro n hn i hi
    cases hd : direct y.2.made n i with
    | false => rfl
    | true => have := ld.far i hi n (direct_owns hd); omega
  dsimp only
  have hids : ids (nodesS true (.mk w.count true false (fadesL b) y.1.ns y.1.effs)) = y.1.ns ++ (nodesEL true y.1.effs).map (·.1) := by
    simp only [nodesS, ids, List.map_append, List.map_map, Function.comp_def, List.map_id', nodesEL_fst (true && true) y.1.effs]
  have hall : ∀ x ∈ nodesS true (.mk w.count true false (fadesL b) y.1.ns y.1.effs), x.2 = true := by
    intro x hx
    simp only [nodesS, Bool.and_self, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩ | hx
    · rfl
    · rw [i4.vis true, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx; rfl
  have c := create_spec (m := .flush) (A := w.items) (B := []) (J := nodesS true (.mk w.count true false (fadesL b) y.1.ns y.1.effs))
    (by simpa using h.ti) i1 i2 i4.ready (by rw [hids]; exact i4.nd) (fun n => by rw [hids]; exact i4.ids n) hfar rfl (fun hc => by cases hc)
  obtain ⟨es, l1, l2⟩ := i2.log
  have hitems : ∀ s : St, World.items ⟨s, w.roots ++ [.mk w.count true false (fadesL b) y.1.ns y.1.effs], w.count + 1⟩ =
      w.items ++ nodesS true (.mk w.count true false (fadesL b) y.1.ns y.1.effs) := by
    intro s; simp [World.items, nodesSL_app, nodesSL]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨i2.made, ⟨es, l1, fun k _ _ c => ⟨fun hc => ?_, fun hc => ?_⟩⟩, ?_⟩, ⟨es, l1, l2⟩, ⟨l, i3, i4.what⟩, fun n h1 h2 => ?_⟩
  · rw [hitems]; have := c.ti; simpa using this
  · obtain ⟨ms, hms⟩ := i2.made
    rw [wfSL_app]
    exact ⟨by rw [hms]; exact wfSL_append _ h.wf,
      ⟨fun n hn => ((i4.ids n).mp (List.mem_append_left _ hn)).2, i4.user, i4.wf⟩, trivial⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.shown x hx
    · simp only [List.mem_singleton] at hx; subst hx; rfl
  · rw [fitSL_app]
    refine ⟨?_, ⟨fun i hi n hn => .inl (ld.owner i hi n hn), ld.dir, fitEL_mono (fun n hn => List.mem_append_left _ hn) _ ld.kids⟩, trivial⟩
    obtain ⟨ms, hms⟩ := i2.made
    have ap : ∀ n ∈ ids w.items, Apart w.s.made y.2.made n := fun n hn => ⟨h.ti.lt n hn, hfar n (h.ti.lt n hn)⟩
    rw [hms] at ap ⊢
    exact fitSL_append true _ h.fit ap
  · have := (l2 _ hc).1; simp [Ev.isRun] at this
  · have := (l2 _ hc).2; simp [Ev.isClean] at this
  · rw [hitems]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr (.inl hx)
    · rcases c.new x hx with h1 | h1 | h1
      · exact .inl h1
      · simp at h1
      · simp at h1
  · rw [List.mem_append, mem_visible]
    right
    obtain ⟨b', hb⟩ := mem_ids.mp (show n ∈ ids (nodesS true (.mk w.count true false (fadesL b) y.1.ns y.1.effs)) by
      rw [hids]; exact (i4.ids n).mpr ⟨h1, h2⟩)
    have hbt : b' = true := hall _ hb
    subst hbt; exact hb

theorem unmount_spec {w : World} (h : w.Ok) (k : Nat) (o : Bool) : (unmount w k o).Ok ∧ Mono w (unmount w k o) ∧
    ∃ es, (unmount w k o).s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false := by
  obtain ⟨p1, p2, p3, p4⟩ := unmountR_spec k o w.roots [] [] w.s (by have := h.ti; simpa [World.items] using this) h.wf h.shown
    h.fit (by intro i hi; simp [ids] at hi)
  obtain ⟨es, l1, l2, _⟩ := p1.step.log
  obtain ⟨a, b⟩ := PassOk.world (w := w) (w' := unmount w k o) p1 p2 p3 p4
  exact ⟨a, b, es, l1, l2⟩

/-- An event handler of an instance. -/
theorem act_spec {w : World} (h : w.Ok) (n : Nat) (ops : List Op) : (act w n ops).Ok ∧ Mono w (act w n ops) ∧
    ∃ es, (act w n ops).s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false := by
  have same : w.Ok ∧ Mono w w ∧ ∃ es, w.s.log = w.s.log ++ es ∧ ∀ x ∈ es, x.isRun = false := ⟨h, Mono.refl w, [], by simp, by simp⟩
  unfold act
  split
  · rename_i m hm
    split
    · have he := h.ti.inv.owner n m hm
      have hi := runOps_inv h.ti.inv he ops
      obtain ⟨_, _, o⟩ := runOps_spec (e := m.env) (E := InstEnv w.s.made) he ops h.ti.inv.vars h.ti.inv.log
      obtain ⟨es, l1, l2, l3, l4, _⟩ := ops_counts o
      generalize runOps m.env ops w.s = s' at hi o l1
      refine ⟨⟨⟨hi, h.ti.nd, fun n hn => by rw [o.made]; exact h.ti.lt n hn, fun n => by rw [o.doc]; exact h.ti.doc n,
        fun n hn r d hd hd' => ?_, fun n hn r => by rw [o.dyn]; exact h.ti.gone n hn r, fun n hn => ?_,
        fun n r hr => h.ti.shown n r (by rw [← o.dyn]; exact hr)⟩, by rw [o.made]; exact h.wf, h.shown, by rw [o.made]; exact h.fit⟩,
        ⟨⟨[], by simp [o.made]⟩, ⟨es, l1, fun k _ _ c => ⟨fun hc => ?_, fun hc => ?_⟩⟩, New.refl _ _⟩, es, l1, fun x hx => (l2 x hx).1⟩
      · rw [o.made] at hd
        rw [l1, cleans_append, l4, h.ti.alive n hn r d hd hd']
      · rw [o.made] at hn; rw [l1]; exact List.mem_append_left _ (h.ti.ready n hn)
      · have := (l2 _ hc).1; simp [Ev.isRun] at this
      · have := (l2 _ hc).2; simp [Ev.isClean] at this
    · exact same
  · exact same

/-! ## Flushes -/

/-- When the marker of an instance is in the document, all elements of its template that are in no block are
    (lifecycle.onmount.timing). -/
theorem whole_of_doc {w : World} (h : w.Ok) {n : Nat} (hn : n ∈ w.s.doc) : w.s.whole n = true := by
  simp only [St.whole, St.has, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨hn, fun i _ => ?_⟩
  cases hd : direct w.s.made n i with
  | false => exact .inl rfl
  | true => exact .inr ((h.ti.doc i).mpr (fitSL_direct true w.roots h.fit n true ((h.ti.doc n).mp hn) i hd))

theorem runOne_spec {w : World} (h : w.Ok) {u : User} (hu : IsUser w.s.made u) (hn : u.key.n ∈ w.s.doc) :
    (runOne w u).Ok ∧ Mono w (runOne w u) ∧ (runOne w u).s.doc = w.s.doc := by
  unfold runOne
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨t, r⟩ := run_ti h.ti hu hc.2 hn (whole_of_doc h hn)
    have ok : World.Ok { w with s := runUser u w.s } := ⟨t, by rw [r.made]; exact h.wf, h.shown, by rw [r.made]; exact h.fit⟩
    have mono : Mono w { w with s := runUser u w.s } := by
      obtain ⟨es, l1, l2, _⟩ := r.log
      refine ⟨⟨[], by simp [r.made]⟩, ⟨es, l1, fun k _ k2 c => l2 k c ?_⟩, New.refl _ _⟩
      rintro rfl
      exact k2 (mem_ids.mpr ⟨_, (h.ti.doc _).mp hn⟩)
    obtain ⟨p1, p2, _, p4, _⟩ := World.pass_spec ok .eager
    exact ⟨p1, mono.trans p2, (p4 rfl).trans r.doc⟩
  · exact ⟨h, Mono.refl w, rfl⟩

theorem runAll_spec : ∀ (us : List User) {w : World}, w.Ok → (∀ u ∈ us, IsUser w.s.made u ∧ u.key.n ∈ w.s.doc) →
    (us.foldl runOne w).Ok ∧ Mono w (us.foldl runOne w)
  | [], w, h, _ => ⟨h, Mono.refl w⟩
  | u :: us, w, h, hu => by
    obtain ⟨u1, u2⟩ := hu u (List.mem_cons_self ..)
    obtain ⟨a, b, c⟩ := runOne_spec h u1 u2
    obtain ⟨d, e⟩ := runAll_spec us a fun u' hu' => by
      obtain ⟨u3, u4⟩ := hu u' (List.mem_cons_of_mem _ hu')
      obtain ⟨ms, hms⟩ := b.made
      exact ⟨by rw [hms]; exact (isUser_append (isUser_lt u3)).mpr u3, by rw [c]; exact u4⟩
    exact ⟨d, b.trans e⟩

theorem user_mem_active : ∀ (es : List Eff) (u : User), Eff.user u ∈ es → u ∈ activeEL es
  | [], u, h => by simp at h
  | e :: es, u, h => by
    simp only [activeEL, List.mem_append]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact .inl (by simp [activeE])
    · exact .inr (user_mem_active es u h)

mutual
theorem activeE_ok {M : List Made} : ∀ (e : Eff), wfE M e → settledE e → ∀ u ∈ activeE e,
    e = .user u ∨ ((u.key.n, true) ∈ nodesE true e ∧ IsUser M u)
  | .user u', _, _, u, hu => by simp only [activeE, List.mem_singleton] at hu; subst hu; exact .inl rfl
  | .block _ key subs, h, hs, u, hu => .inr (activeSL_ok (some key) subs h.2 hs u hu)

theorem activeEL_ok {M : List Made} : ∀ (es : List Eff), wfEL M es → settledEL es → ∀ u ∈ activeEL es,
    Eff.user u ∈ es ∨ ((u.key.n, true) ∈ nodesEL true es ∧ IsUser M u)
  | [], _, _, u, hu => by simp [activeEL] at hu
  | e :: es, h, hs, u, hu => by
    simp only [activeEL, List.mem_append] at hu
    simp only [nodesEL, List.mem_append, List.mem_cons]
    rcases hu with hu | hu
    · rcases activeE_ok e h.1 hs.1 u hu with h1 | ⟨h1, h2⟩
      · exact .inl (.inl h1.symm)
      · exact .inr ⟨.inl h1, h2⟩
    · rcases activeEL_ok es h.2 hs.2 u hu with h1 | ⟨h1, h2⟩
      · exact .inl (.inr h1)
      · exact .inr ⟨.inr h1, h2⟩

/-- When all blocks show the branches that they have selected, the user effects that a traversal collects have
    their nodes in the document. -/
theorem activeS_ok {M : List Made} (key : Option Nat) : ∀ (x : Sub), wfS M x → settledS key x → ∀ u ∈ activeS key x,
    (u.key.n, true) ∈ nodesS true x ∧ IsUser M u
  | .mk k sh inert _ ns kids, ⟨_, h2, h3⟩, hs, u, hu => by
    simp only [activeS] at hu
    split at hu
    · simp at hu
    · rename_i hc
      simp only [Bool.or_eq_true, not_or] at hc
      rcases hs with hs | ⟨_, hs1, hs2⟩
      · exact absurd hs hc.1
      · subst hs1
        simp only [nodesS, Bool.and_self, List.mem_append]
        rcases activeEL_ok kids h3 hs2 u hu with h | ⟨h4, h5⟩
        · obtain ⟨a, b⟩ := (h2 u).mp h
          exact ⟨.inl (List.mem_map.mpr ⟨_, a, rfl⟩), b⟩
        · exact ⟨.inr h4, h5⟩

theorem activeSL_ok {M : List Made} (key : Option Nat) : ∀ (xs : List Sub), wfSL M xs → settledSL key xs → ∀ u ∈ activeSL key xs,
    (u.key.n, true) ∈ nodesSL true xs ∧ IsUser M u
  | [], _, _, u, hu => by simp [activeSL] at hu
  | x :: xs, h, hs, u, hu => by
    simp only [activeSL, List.mem_append] at hu
    simp only [nodesSL, List.mem_append]
    rcases hu with hu | hu
    · obtain ⟨a, b⟩ := activeS_ok key x h.1 hs.1 u hu; exact ⟨.inl a, b⟩
    · obtain ⟨a, b⟩ := activeSL_ok key xs h.2 hs.2 u hu; exact ⟨.inr a, b⟩
end

mutual
theorem activeE_all {M : List Made} : ∀ (e : Eff), wfE M e → settledE e → ∀ n, (n, true) ∈ nodesE true e →
    n ∈ leavingE e ∨ ∀ r d, want M ⟨n, r⟩ = some d → ∃ u ∈ activeE e, u.key = ⟨n, r⟩
  | .user _, _, _, n, hn => by simp [nodesE] at hn
  | .block _ key subs, h, hs, n, hn => activeSL_all (some key) subs h.2 hs n hn

theorem activeEL_all {M : List Made} : ∀ (es : List Eff), wfEL M es → settledEL es → ∀ n, (n, true) ∈ nodesEL true es →
    n ∈ leavingEL es ∨ ∀ r d, want M ⟨n, r⟩ = some d → ∃ u ∈ activeEL es, u.key = ⟨n, r⟩
  | [], _, _, n, hn => by simp [nodesEL] at hn
  | e :: es, h, hs, n, hn => by
    simp only [nodesEL, List.mem_append] at hn
    simp only [leavingEL, activeEL, List.mem_append]
    rcases hn with hn | hn
    · rcases activeE_all e h.1 hs.1 n hn with g | g
      · exact .inl (.inl g)
      · exact .inr fun r d hd => by obtain ⟨u, a, b⟩ := g r d hd; exact ⟨u, .inl a, b⟩
    · rcases activeEL_all es h.2 hs.2 n hn with g | g
      · exact .inl (.inr g)
      · exact .inr fun r d hd => by obtain ⟨u, a, b⟩ := g r d hd; exact ⟨u, .inr a, b⟩

/-- When all blocks show the branches that they have selected, a node in the document is in a branch that plays
    its outro, or a traversal collects the user effects of all of its statements and directives. -/
theorem activeS_all {M : List Made} (key : Option Nat) : ∀ (x : Sub), wfS M x → settledS key x → ∀ n, (n, true) ∈ nodesS true x →
    n ∈ leavingS x ∨ ∀ r d, want M ⟨n, r⟩ = some d → ∃ u ∈ activeS key x, u.key = ⟨n, r⟩
  | .mk k sh inert _ ns kids, ⟨_, h2, h3⟩, hs, n, hn => by
    cases inert with
    | true => exact .inl (List.mem_map.mpr ⟨_, hn, rfl⟩)
    | false =>
      rcases hs with hs | ⟨hs0, hs1, hs2⟩
      · cases hs
      · subst hs1
        have hact : activeS key (.mk k true false ‹_› ns kids) = activeEL kids := by
          simp only [activeS, Bool.false_or]
          cases key with
          | none => rfl
          | some k' => simp [hs0 k' rfl]
        rw [hact]
        simp only [nodesS, Bool.and_self, List.mem_append, List.mem_map, Prod.mk.injEq, and_true, exists_eq_right] at hn
        rcases hn with hn | hn
        · refine .inr fun r d hd => ?_
          obtain ⟨e, hu⟩ := want_user hd
          exact ⟨_, user_mem_active kids _ ((h2 _).mpr ⟨hn, hu⟩), rfl⟩
        · simpa [leavingS] using activeEL_all kids h3 hs2 n hn

theorem activeSL_all {M : List Made} (key : Option Nat) : ∀ (xs : List Sub), wfSL M xs → settledSL key xs → ∀ n, (n, true) ∈ nodesSL true xs →
    n ∈ leavingSL xs ∨ ∀ r d, want M ⟨n, r⟩ = some d → ∃ u ∈ activeSL key xs, u.key = ⟨n, r⟩
  | [], _, _, n, hn => by simp [nodesSL] at hn
  | x :: xs, h, hs, n, hn => by
    simp only [nodesSL, List.mem_append] at hn
    simp only [leavingSL, activeSL, List.mem_append]
    rcases hn with hn | hn
    · rcases activeS_all key x h.1 hs.1 n hn with g | g
      · exact .inl (.inl g)
      · exact .inr fun r d hd => by obtain ⟨u, a, b⟩ := g r d hd; exact ⟨u, .inl a, b⟩
    · rcases activeSL_all key xs h.2 hs.2 n hn with g | g
      · exact .inl (.inr g)
      · exact .inr fun r d hd => by obtain ⟨u, a, b⟩ := g r d hd; exact ⟨u, .inr a, b⟩
end

/-- One batch. When the flush ends, every user effect that a traversal collects has run. -/
theorem round_spec {w : World} (h : w.Ok) : (round w).1.Ok ∧ Mono w (round w).1 ∧
    ((round w).2 = true → settledSL none (round w).1.roots ∧ ∀ u ∈ (round w).1.active, ((round w).1.s.dyn u.key).ran = true) := by
  obtain ⟨p1, p2, p3, _⟩ := World.pass_spec h .flush
  unfold round
  dsimp only
  split
  · rename_i he
    refine ⟨p1, p2, fun _ => ⟨p3 rfl, fun u hu => ?_⟩⟩
    rw [List.isEmpty_iff, List.filter_eq_nil_iff] at he
    have := he u hu
    simp only [dirty, Bool.or_eq_true, Bool.not_eq_true', not_or] at this
    simpa using this.1
  · have hu : ∀ u ∈ (w.pass .flush).active.filter (dirty (w.pass .flush).s),
        IsUser (w.pass .flush).s.made u ∧ u.key.n ∈ (w.pass .flush).s.doc := by
      intro u hu
      obtain ⟨a, b⟩ := activeSL_ok none _ p1.wf (p3 rfl) u (List.mem_filter.mp hu).1
      exact ⟨b, (p1.ti.doc _).mpr a⟩
    obtain ⟨a, b⟩ := runAll_spec _ p1 hu
    exact ⟨a, p2.trans b, fun hc => by cases hc⟩

theorem flush_spec : ∀ (limit : Nat) {w w' : World}, w.Ok → flush limit w = some w' → w'.Ok ∧ Mono w w' ∧
    settledSL none w'.roots ∧ ∀ u ∈ w'.active, (w'.s.dyn u.key).ran = true
  | 0, w, w', _, hf => by simp [flush] at hf
  | n + 1, w, w', h, hf => by
    obtain ⟨a, b, c⟩ := round_spec h
    simp only [flush] at hf
    split at hf
    · rename_i hr
      injection hf with hf
      subst hf
      exact ⟨a, b, c hr⟩
    · obtain ⟨d, e, f⟩ := flush_spec n a hf
      exact ⟨d, b.trans e, f⟩

/-! ## Sequences of events -/

theorem step_spec {limit : Nat} {w w' : World} (h : w.Ok) (ev : Event) (hs : stepW limit w ev = some w') :
    w'.Ok ∧ Mono w w' := by
  cases ev with
  | mount ps ss b => injection hs with hs; subst hs; exact ⟨(mount_spec h ps ss b).1, (mount_spec h ps ss b).2.1⟩
  | unmount k o => injection hs with hs; subst hs; exact ⟨(unmount_spec h k o).1, (unmount_spec h k o).2.1⟩
  | act n ops => injection hs with hs; subst hs; exact ⟨(act_spec h n ops).1, (act_spec h n ops).2.1⟩
  | flush => obtain ⟨a, b, _⟩ := flush_spec limit h hs; exact ⟨a, b⟩
  | finish => injection hs with hs; subst hs; exact ⟨(World.pass_spec h .finish).1, (World.pass_spec h .finish).2.1⟩

theorem later_spec {limit : Nat} {w w' : World} (h : w.Ok) (hl : Later limit w w') : w'.Ok ∧ Mono w w' := by
  induction hl with
  | refl => exact ⟨h, Mono.refl w⟩
  | step ev _ hs ih =>
    obtain ⟨a, b⟩ := step_spec ih.1 ev hs
    exact ⟨a, ih.2.trans b⟩

theorem empty_ok : World.Ok {} := by
  refine ⟨⟨⟨⟨fun e he => ?_, fun e e' he => ?_, fun e e' he => ?_⟩, fun l1 e l2 hl => ?_, fun k => ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩,
    fun k c hk => by simp at hk, fun n m hm => by simp at hm, fun n m _ _ hm => by simp at hm, fun _ _ _ => rfl, fun _ _ hd => by cases hd⟩,
    by simp [World.items, nodesSL, ids], fun n hn => by simp [World.items, nodesSL, ids] at hn, fun n => by simp [World.items, nodesSL],
    fun n hn => by simp [World.items, nodesSL, ids] at hn, fun _ _ _ => rfl, fun n hn => by simp at hn, fun _ _ h => by cases h⟩, trivial, by simp, trivial⟩
  · obtain ⟨m, hm, _⟩ := he; simp at hm
  · obtain ⟨m, hm, _⟩ := he; simp at hm
  · obtain ⟨m, hm, _⟩ := he; simp at hm
  · simp at hl

theorem reach_ok {limit : Nat} {w : World} (h : Reach limit w) : w.Ok := (later_spec empty_ok h).1

end SvelteRender.Pkg15Components08
