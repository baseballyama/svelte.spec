/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: the injection of style sheets at any time in the history of a page
  (css.injected.client, css.injected.shadow-root, css.injected.detached, css.injected.other-document,
  css.injected.per-component).

  The theorems of Pkg17Styling10Inject.lean about one mount start from a page without effects that wait. Here instances are
  created on a page in any state that operations lead to: with first effects of other instances that wait, and with
  elements that move, instances that are created and other mounts that are destroyed before the effects run. `Good` is
  what a DOM has (every node has a root), and every operation keeps it.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10Inject

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07 SvelteStyle.Pkg17Styling08

variable {ns xs : List DN} {i a r t u v h : Nat} {cs : List Compiled} {s : St} {comps : List Comp}

/-- The nodes are a DOM (DOM, "tree"): every node has a root, that is, no node is its own ancestor and every parent exists;
    and a shadow root has no parent. -/
structure Dom (ns : List DN) : Prop where
  rooted : ∀ i < ns.length, ∃ r, RootIs ns i r
  shadow : ∀ d ∈ ns, ∀ host, d.kind = .shadow host → d.parent = none

/-- A page: a DOM, and effects that wait for instances at nodes of it. -/
structure Good (s : St) : Prop where
  dom : Dom s.nodes
  pend : ∀ q ∈ s.pend, q.anchor < s.nodes.length

/-- The operation names nodes among the first `n`. -/
def Op.ok (n : Nat) : Op → Prop
  | .mount t _ _ | .hydrate t _ _ => t < n
  | .move _ p => p < n
  | _ => True

/-- Each of the operations names nodes of the page at its time. -/
def Valid (cs : List Compiled) : St → List Op → Prop
  | _, [] => True
  | s, op :: ops => op.ok s.nodes.length ∧ Valid cs (step cs s op) ops

/-! ## Operations keep the DOM -/

theorem dom_child (h : Dom ns) {d : DN} {p : Nat} (hp : p < ns.length) (hd : d.parent = some p)
    (hk : ∀ host, d.kind ≠ .shadow host) : Dom (ns ++ [d]) where
  rooted := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hl : i < ns.length
    · obtain ⟨r, hr⟩ := h.rooted i hl; exact ⟨r, root_append _ hr⟩
    · obtain ⟨r, hr⟩ := h.rooted p hp
      rw [show i = ns.length by omega]
      exact ⟨r, root_child hr hd⟩
  shadow := fun e he host hs => by
    rcases List.mem_append.mp he with he | he
    · exact h.shadow e he host hs
    · simp only [List.mem_singleton] at he; subst he; exact absurd hs (hk host)

mutual

theorem put_dom (cs : List Compiled) (m : Option Nat) : ∀ (y : Out) (c p : Nat) (x : List DN × List Pend), Dom x.1 → p < x.1.length →
    Dom (put cs m c p y x).1
  | .el tag attrs e kids, c, p, x, h, hp => by
    simp only [put]
    exact putL_dom cs m kids c _ _ (dom_child h hp rfl (by simp)) (by simp)
  | .inst c' body, c, p, x, h, hp => by
    simp only [put]
    exact putL_dom cs m body c' p _ (dom_child h hp rfl (by simp)) (by simp; omega)
  | .snip c' body, c, p, x, h, hp => by
    simp only [put]; exact putL_dom cs m body c' p x h hp

theorem putL_dom (cs : List Compiled) (m : Option Nat) : ∀ (l : List Out) (c p : Nat) (x : List DN × List Pend), Dom x.1 → p < x.1.length →
    Dom (putL cs m c p l x).1
  | [], _, _, _, h, _ => by simpa [putL] using h
  | y :: ys, c, p, x, h, hp => by
    rw [putL]
    refine putL_dom cs m ys c p _ (put_dom cs m y c p x h hp) ?_
    obtain ⟨xs, h1, _⟩ := put_nodes cs m y c p x
    rw [h1, List.length_append]; omega

end

/-- The parents and the kinds of the nodes decide whether they are a DOM. -/
theorem dom_same {f : Nat → DN → DN} (h : Dom ns) (hf : ∀ i d, (f i d).parent = d.parent ∧ (f i d).kind = d.kind) : Dom (ns.mapIdx f) where
  rooted := fun i hi => by
    rw [List.length_mapIdx] at hi
    obtain ⟨r, n, hn⟩ := h.rooted i hi
    refine ⟨r, n, ?_⟩
    clear hi
    induction n generalizing i with
    | zero => obtain ⟨h1, d, h2, h3⟩ := hn; exact ⟨h1, f r d, by simp [← h1, h2], by rw [(hf r d).1, h3]⟩
    | succ n ih => obtain ⟨d, p, h1, h2, h3⟩ := hn; exact ⟨f i d, p, by simp [h1], by rw [(hf i d).1, h2], ih p h3⟩
  shadow := fun e he host hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
    rw [(hf _ _).2] at hs; rw [(hf _ _).1]
    exact h.shadow _ (List.getElem_mem hi) host hs

/-- Cutting nodes off leaves a DOM. -/
theorem dom_cut {f : Nat → DN → Bool} (h : Dom ns) : Dom (reparent f none ns) where
  rooted := fun i hi => by
    rw [reparent, List.length_mapIdx] at hi
    obtain ⟨r, n, hn⟩ := h.rooted i hi
    clear hi
    induction n generalizing i with
    | zero =>
      obtain ⟨h1, d, h2, h3⟩ := hn
      subst h1
      exact ⟨i, 0, rfl, if f i d then { d with parent := none } else d, by simp [reparent, h2], by split <;> simp [h3]⟩
    | succ n ih =>
      obtain ⟨d, p, h1, h2, h3⟩ := hn
      cases hc : f i d with
      | true => exact ⟨i, 0, rfl, { d with parent := none }, by simp [reparent, h1, hc], rfl⟩
      | false =>
        obtain ⟨r', m, hm⟩ := ih p h3
        exact ⟨r', m + 1, d, p, by simp [reparent, h1, hc], h2, hm⟩
  shadow := fun e he host hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
    split
    · rfl
    · rename_i hc
      rw [ite_eq_right hc] at hs
      exact h.shadow _ (List.getElem_mem hi) host hs

/-- A node that is not in the tree below `i` has a way to its root that does not meet `i`, so it stays when `i` moves. -/
theorem steps_move (h : Dom ns) {p : Nat} : ∀ {n fuel x}, Steps ns n x r → n < fuel → under ns i fuel x = false →
    Steps (reparent (fun j d => j == i && movable d) (some p) ns) n x r
  | 0, fuel + 1, x, ⟨h1, d, h2, h3⟩, _, hu => by
    subst h1
    simp only [under, Bool.or_eq_false_iff] at hu
    have hx := hu.1
    exact ⟨rfl, d, by simp only [reparent, List.getElem?_mapIdx, h2, Option.map_some, hx, Bool.false_and]; rfl, h3⟩
  | n + 1, fuel + 1, x, ⟨d, q, h1, h2, h3⟩, hn, hu => by
    simp only [under, h1, Bool.or_eq_false_iff] at hu
    have hx := hu.1
    refine ⟨d, q, by simp only [reparent, List.getElem?_mapIdx, h1, Option.map_some, hx, Bool.false_and]; rfl, h2, steps_move (fuel := fuel) h h3 (Nat.lt_of_succ_lt_succ hn) ?_⟩
    have hu := hu.2
    split at hu
    · rename_i hk
      rw [h.shadow d (List.mem_of_getElem? h1) _ hk] at h2; cases h2
    · rename_i hp _; rw [h2] at hp; cases hp; exact hu
    · rename_i hp _; rw [h2] at hp; cases hp

theorem dom_move (h : Dom ns) {p : Nat} (hp : p < ns.length) (hu : under ns i (ns.length + 1) p = false) :
    Dom (reparent (fun j d => j == i && movable d) (some p) ns) where
  rooted := fun j hj => by
    rw [reparent, List.length_mapIdx] at hj
    obtain ⟨r, n, hn⟩ := h.rooted j hj
    obtain ⟨rp, m, hm⟩ := h.rooted p hp
    have hm' := steps_move (p := p) h hm (Nat.lt_succ_of_lt (steps_short hm)) hu
    clear hj
    induction n generalizing j with
    | zero =>
      obtain ⟨h1, d, h2, h3⟩ := hn
      subst h1
      cases hc : (j == i && movable d) with
      | true => exact ⟨rp, m + 1, { d with parent := some p }, p, by simp only [reparent, List.getElem?_mapIdx, h2, Option.map_some, hc]; rfl, rfl, hm'⟩
      | false => exact ⟨j, 0, rfl, d, by simp only [reparent, List.getElem?_mapIdx, h2, Option.map_some, hc]; rfl, h3⟩
    | succ n ih =>
      obtain ⟨d, q, h1, h2, h3⟩ := hn
      cases hc : (j == i && movable d) with
      | true => exact ⟨rp, m + 1, { d with parent := some p }, p, by simp only [reparent, List.getElem?_mapIdx, h1, Option.map_some, hc]; rfl, rfl, hm'⟩
      | false =>
        obtain ⟨r', k, hk⟩ := ih q h3
        exact ⟨r', k + 1, d, q, by simp only [reparent, List.getElem?_mapIdx, h1, Option.map_some, hc]; rfl, h2, hk⟩
  shadow := fun e he host hs => by
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp he
    split at hs
    · rename_i hc
      dsimp only at hs hc
      simp [movable, hs] at hc
    · rename_i hc
      rw [ite_eq_right hc]
      exact h.shadow _ (List.getElem_mem hk) host hs

theorem target_lt (h : RootIs ns a r) (hv : targetOf ns a = some v) : v < ns.length := by
  have lt : ∀ {i : Nat} {d : DN}, ns[i]? = some d → i < ns.length := fun h => (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨d, hd, _⟩ := root_node h
  unfold targetOf at hv
  rw [rootOf_eq h, hd] at hv
  dsimp only at hv
  split at hv
  · cases hv; exact lt hd
  · obtain ⟨_, h1, _⟩ := headOf_node hv; exact lt h1
  · obtain ⟨_, h1, _⟩ := headOf_node hv; exact lt h1

theorem appendTo_dom (h : Dom ns) (ha : a < ns.length) (c : Nat) : Dom (appendTo cs ns a c) := by
  unfold appendTo
  split
  · rename_i v k hv _
    split
    · exact h
    · obtain ⟨r, hr⟩ := h.rooted a ha
      exact dom_child h (target_lt hr hv) rfl (by simp)
  · exact h

theorem flush_dom : ∀ (ps : List Pend) (ns : List DN), Dom ns → (∀ q ∈ ps, q.anchor < ns.length) →
    Dom (ps.foldl (fun ns q => appendTo cs ns q.anchor q.comp) ns)
  | [], _, h, _ => h
  | q :: ps, ns, h, hp => by
    refine flush_dom ps _ (appendTo_dom h (hp q (by simp)) q.comp) fun q' hq' => ?_
    obtain ⟨ys, h1, _⟩ := appendTo_ext cs ns q.anchor q.comp
    dsimp only
    rw [h1, List.length_append]
    exact Nat.lt_of_lt_of_le (hp q' (by simp [hq'])) (Nat.le_add_right ..)

/-- No operation takes a node away. -/
theorem step_length (cs : List Compiled) (s : St) (op : Op) : s.nodes.length ≤ (step cs s op).nodes.length := by
  cases op with
  | mount t c body =>
    obtain ⟨xs, h1, _⟩ := put_nodes cs (some s.mounts) (.inst c body) c t (s.nodes, s.pend)
    simp only [step, h1, List.length_append]; omega
  | hydrate t c body => simp [step, claim]
  | destroy m => simp [step, reparent]
  | move i p => simp only [step]; split <;> simp [reparent, adopt]
  | remove i => simp [step, reparent]
  | flush =>
    simp only [step]
    generalize s.nodes = ns
    induction s.pend generalizing ns with
    | nil => exact Nat.le_refl _
    | cons q ps ih =>
      obtain ⟨ys, h1, _⟩ := appendTo_ext cs ns q.anchor q.comp
      refine Nat.le_trans ?_ (ih _)
      dsimp only
      rw [h1, List.length_append]; omega

/-- Operations that name nodes which the page has from the start are valid. -/
theorem valid_first {n : Nat} : ∀ (ops : List Op) (s : St), (∀ op ∈ ops, op.ok n) → n ≤ s.nodes.length → Valid cs s ops
  | [], _, _, _ => trivial
  | op :: ops, s, h, hn => by
    refine ⟨?_, valid_first ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho)) (Nat.le_trans hn (step_length cs s op))⟩
    have := h op (List.mem_cons_self ..)
    cases op <;> simp only [Op.ok] at this ⊢ <;> omega

/-- **Every operation keeps a page a page.** -/
theorem good_step (h : Good s) (op : Op) (ho : op.ok s.nodes.length) : Good (step cs s op) := by
  have hlen := step_length cs s op
  cases op with
  | mount t c body =>
    obtain ⟨r, hr⟩ := h.dom.rooted t ho
    obtain ⟨ps, h1, _, h3⟩ := put_pend cs s.mounts (.inst c body) c t (s.nodes, s.pend) hr
    refine ⟨put_dom cs _ _ c t _ h.dom ho, fun q hq => ?_⟩
    simp only [step, h1, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Nat.lt_of_lt_of_le (h.pend q hq) hlen
    · exact root_lt (h3 q hq).2
  | hydrate t c body =>
    refine ⟨dom_same h.dom fun i d => by split <;> exact ⟨rfl, rfl⟩, fun q hq => Nat.lt_of_lt_of_le ?_ hlen⟩
    simp only [step, List.mem_append, List.mem_map] at hq
    rcases hq with hq | ⟨_, _, rfl⟩
    · exact h.pend q hq
    · exact ho
  | destroy m =>
    exact ⟨dom_cut h.dom, fun q hq => Nat.lt_of_lt_of_le (h.pend q ((List.mem_filter.mp hq).1)) hlen⟩
  | move i p =>
    refine ⟨?_, fun q hq => Nat.lt_of_lt_of_le (h.pend q ?_) hlen⟩
    · simp only [step]
      split
      · exact h.dom
      · rename_i hu
        exact dom_same (dom_move h.dom ho (by simpa using hu)) fun j d => by split <;> exact ⟨rfl, rfl⟩
    · simp only [step] at hq; split at hq <;> exact hq
  | remove i => exact ⟨dom_cut h.dom, fun q hq => Nat.lt_of_lt_of_le (h.pend q hq) hlen⟩
  | flush => exact ⟨flush_dom _ _ h.dom h.pend, fun q hq => by simp [step] at hq⟩

theorem good_run : ∀ (ops : List Op) {s : St}, Good s → Valid cs s ops → Good (run cs s ops)
  | [], _, h, _ => h
  | op :: ops, _, h, hv => good_run ops (good_step h op hv.1) hv.2

/-! ## First effects that wait -/

/-- Operations that neither run the effects nor destroy the mount `m`. -/
def Waits (m : Nat) (ops : List Op) : Prop := ∀ op ∈ ops, op ≠ .flush ∧ op ≠ .destroy m

theorem pend_run {q : Pend} : ∀ (ops : List Op) (s : St), Waits q.mount ops → q ∈ s.pend → q ∈ (run cs s ops).pend
  | [], _, _, h => h
  | op :: ops, s, hw, h => by
    refine pend_run ops (step cs s op) (fun o ho => hw o (List.mem_cons_of_mem _ ho)) ?_
    have hop := hw op (List.mem_cons_self ..)
    cases op with
    | mount t c body =>
      obtain ⟨ps, h1, _⟩ := put_comps cs s.mounts (.inst c body) c t (s.nodes, s.pend)
      simp only [step, h1]; exact List.mem_append_left _ h
    | hydrate t c body => exact List.mem_append_left _ h
    | destroy m =>
      refine List.mem_filter.mpr ⟨h, ?_⟩
      simp only [bne_iff_ne]
      exact fun he => hop.2 (by rw [he])
    | move i p => simp only [step]; split <;> exact h
    | remove i => exact h
    | flush => exact absurd rfl hop.1

/-- What running the effects does on any page, for all effects that wait: every node has its style elements before, and the style sheets
    of the components of those instances for which it is the target, each once. -/
theorem flush_exact (h : Good s) (u : Nat) :
    stylesIn (step cs s .flush).nodes u = adds (stylesIn s.nodes u) (due cs s.nodes s.pend u) :=
  flush_styles s.pend s.nodes (fun q hq => h.dom.rooted _ (h.pend q hq)) u

/-- **css.injected.client, css.injected.shadow-root, css.injected.detached, css.injected.other-document, css.injected.per-component,
    at any time.** On a page in any state, with any effects that wait, an instance of the component `c` that creates `body` is
    mounted at `t`. Then anything happens but the destruction of this mount and the run of the effects. When the
    effects run, each instance in the mount (`c'`) whose component has an injected style sheet has the node at which it was
    inserted (`a`, in the tree of `t` at the time of the mount) in some tree with the root `r`, and the target for `r` has a style element
    with the effective style sheet of the component: `r` itself if it is a ShadowRoot, the head of `r` if it is a Document, and otherwise the head of the
    node document of `r`. -/
theorem injected_history (h : Good s) (t c : Nat) (body : List Out) (ops : List Op) (hv : Valid (comps.map compile) s (.mount t c body :: ops))
    (hw : Waits s.mounts ops) {c' : Nat} {k : Comp} (hc : c' ∈ c :: instsL body) (hk : comps[c']? = some k)
    (hi : k.injected = true ∨ k.customElement = true) :
    let s1 := step (comps.map compile) s (.mount t c body)
    let s2 := run (comps.map compile) s1 ops
    let ns' := (step (comps.map compile) s2 .flush).nodes
    ∃ a r d, (∀ r0, RootIs s.nodes t r0 → RootIs s1.nodes a r0) ∧ RootIs s2.nodes a r ∧ s2.nodes[r]? = some d ∧
      ((∃ host, d.kind = .shadow host) → HasStyle ns' r k.content) ∧
      (d.kind = .doc → ∀ h, headOf s2.nodes r = some h → HasStyle ns' h k.content) ∧
      (d.kind ≠ .doc → (∀ host, d.kind ≠ .shadow host) → ∀ h, headOf s2.nodes d.doc = some h → HasStyle ns' h k.content) := by
  intro s1 s2 ns'
  obtain ⟨r1, hr1⟩ := h.dom.rooted t hv.1
  obtain ⟨ps, h1, h2, h3⟩ := put_pend (comps.map compile) s.mounts (.inst c body) c t (s.nodes, s.pend) hr1
  have hmem : c' ∈ ps.map (·.comp) := by
    rw [h2]
    exact List.mem_filter.mpr ⟨hc, by simpa [injects, hk, compile, Compiled.injects] using hi⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
  have hq1 : q ∈ s1.pend := by simp only [s1, step, h1]; exact List.mem_append_right _ hq
  have hg1 : Good s1 := good_step h _ hv.1
  have hg2 : Good s2 := good_run ops hg1 hv.2
  have hq2 : q ∈ s2.pend := pend_run ops s1 (by rw [(h3 q hq).1]; exact hw) hq1
  obtain ⟨r, hr⟩ := hg2.dom.rooted _ (hg2.pend q hq2)
  obtain ⟨d, hd, _⟩ := root_node hr
  have hfl := (injected_at_flush (comps := comps) (s := s2) fun q hq => hg2.dom.rooted _ (hg2.pend q hq)).1 q hq2
  refine ⟨q.anchor, r, d, fun r0 h0 => ?_, hr, hd, ?_, fun hd' h hh => ?_, fun h1 h2 h hh => ?_⟩
  · rw [root_unique h0 hr1]; exact (h3 q hq).2
  · rintro ⟨host, hs⟩; exact hfl r k (target_shadow hr hd hs) hk
  · exact hfl h k ((target_doc hr hd hd').trans hh) hk
  · exact hfl h k ((target_other hr hd h1 h2).trans hh) hk

/-- The case without operations between the mount and the effects: whatever waits on the page, the target of `t` gets the style sheet of
    each instance with an injected one, and a node for which no effect waits, other than this target, gets none. -/
theorem injected_any_state (h : Good s) (ht : t < s.nodes.length) (hv : targetOf s.nodes t = some v) (c : Nat) (body : List Out) :
    (∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true →
      HasStyle (run (comps.map compile) s [.mount t c body, .flush]).nodes v k.content) ∧
    ∀ u, u ≠ v → (∀ q ∈ s.pend, targetOf s.nodes q.anchor ≠ some u) →
      stylesIn (run (comps.map compile) s [.mount t c body, .flush]).nodes u = stylesIn s.nodes u := by
  obtain ⟨r, hr⟩ := h.dom.rooted t ht
  obtain ⟨ps, h1, h2, h3⟩ := put_pend (comps.map compile) s.mounts (.inst c body) c t (s.nodes, s.pend) hr
  obtain ⟨xs, h4, h5⟩ := put_nodes (comps.map compile) (some s.mounts) (.inst c body) c t (s.nodes, s.pend)
  have hg : Good (step (comps.map compile) s (.mount t c body)) := good_step h _ ht
  have hfl := injected_at_flush (comps := comps) fun q hq => hg.dom.rooted _ (hg.pend q hq)
  have hnew : ∀ q ∈ ps, targetOf (step (comps.map compile) s (.mount t c body)).nodes q.anchor = some v := by
    intro q hq
    have hq' := (h3 q hq).2
    simp only [step]
    rw [h4] at hq' ⊢
    rw [target_root hq' (root_append xs hr), target_append hr (movable_noHead h5), hv]
  refine ⟨fun c' k hc hk hi => ?_, fun u hu hp => ?_⟩
  · have hmem : c' ∈ ps.map (·.comp) := by
      rw [h2]; exact List.mem_filter.mpr ⟨hc, by simpa [injects, hk, compile, Compiled.injects] using hi⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact hfl.1 q (by simp only [step, h1]; exact List.mem_append_right _ hq) v k (hnew q hq) hk
  · refine (hfl.2 u fun q hq => ?_).trans (by simp only [step, h4, stylesIn_append, movable_styles h5, List.append_nil])
    simp only [step, h1, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨rq, hrq⟩ := h.dom.rooted _ (h.pend q hq)
      simp only [step]
      rw [h4, target_append hrq (movable_noHead h5)]
      exact hp q hq
    · rw [hnew q hq]; simpa using Ne.symm hu

end SvelteStyle.Pkg17Styling10
