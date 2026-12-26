/-
  Annex D.6 (SvelteRender), package 15-components-09: every event keeps the invariant of the page, and the
  association of exports objects with roots (`Page.mounted`) is what the text of sec-unmount step 1 says.
-/
import SvelteRender.Pkg15Components09Inv
import SvelteRender.Pkg15Components08Reqs

namespace SvelteRender.Pkg15Components09

open SvelteRender.Comp (Path)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made Reach User)

/-! ## Flushes -/

/-- The state at the end of a flush of a root with at most `n` more batches. See sec-flushbatch. -/
def ends (n : Nat) (x : Run) : Option World := if x.2.2 then some x.2.1 else Pkg15Components08.flush n x.2.1

theorem ends_step (n : Nat) (x : Run) : ends (n + 1) x =
    if (traverse x).2.2 then some (traverse x).2.1 else ends n (runEffects (traverse x)) := by
  obtain ⟨r, w, b⟩ := x
  cases b with
  | true => simp [ends, traverse]
  | false =>
    simp only [ends, traverse, runEffects, Bool.false_eq_true, ite_false, Pkg15Components08.flush, Pkg15Components08.round]
    split
    · simp
    · simp

theorem traverse_fst (x : Run) : (traverse x).1 = x.1 := by unfold traverse; split <;> rfl
theorem runEffects_fst (x : Run) : (runEffects x).1 = x.1 := by unfold runEffects; split <;> rfl

theorem runEffects_done {x : Run} (h : x.2.2 = true) : runEffects x = x := by simp [runEffects, h]

/-- A flush of the page is a flush of each of its roots. -/
theorem batches_ends : ∀ (n : Nat) (l l' : List Run) (out out' : List Out), batches n l out = some (l', out') →
    l.map (fun x => (x.1, ends n x)) = l'.map fun x => (x.1, some x.2.1)
  | 0, _, _, _, _, h => by simp [batches] at h
  | n + 1, l, l', out, out', h => by
    simp only [batches] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have := List.all_eq_true.mp ha _ (List.mem_map_of_mem hx)
      simp only [Function.comp_def, traverse_fst, ends_step, this, ite_true]
    · have ih := batches_ends n _ _ _ _ h
      rw [← ih, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_def, runEffects_fst, traverse_fst, ends_step]
      split
      · rename_i hd; rw [runEffects_done hd]; simp [ends, hd]
      · rfl

/-- A flush of the page ends if the flush of each of its roots does. -/
theorem batches_some : ∀ (n : Nat) (l : List Run) (out : List Out), 0 < n → (∀ x ∈ l, (ends n x).isSome = true) →
    ∃ l' out', batches n l out = some (l', out')
  | 0, _, _, h, _ => by omega
  | n + 1, l, out, _, h => by
    simp only [batches]
    split
    · exact ⟨_, _, rfl⟩
    · rename_i ha
      have hx : ∃ x ∈ l, (traverse x).2.2 = false := by
        simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Classical.not_forall] at ha
        obtain ⟨x, h1, h2⟩ := ha
        exact ⟨x, h1, by simpa using h2⟩
      obtain ⟨x, h1, h2⟩ := hx
      have hn : 0 < n := by
        have := h x h1
        rw [ends_step, h2] at this
        cases n with
        | zero => simp [ends, runEffects, h2, Pkg15Components08.flush] at this
        | succ n => omega
      refine batches_some n _ _ hn fun y hy => ?_
      simp only [List.mem_map] at hy
      obtain ⟨z, ⟨u, h3, rfl⟩, rfl⟩ := hy
      have := h u h3
      rw [ends_step] at this
      split at this
      · rename_i hd; rw [runEffects_done hd]; simp [ends, hd]
      · exact this

theorem flush_eq {limit : Nat} {p q : Page} (h : p.flush limit = some q) : ∃ l out,
    batches limit (p.roots.map fun r => (r, r.w, false)) p.log = some (l, out) ∧
    q = { p.commit (l.map fun x => (x.1, x.2.1)) with log := out } ∧
    p.roots.map (fun r => (r, Pkg15Components08.flush limit r.w)) = l.map fun x => (x.1, some x.2.1) := by
  unfold Page.flush at h
  split at h
  · rename_i l out hb
    refine ⟨l, out, hb, (Option.some.inj h).symm, ?_⟩
    have := batches_ends _ _ _ _ _ hb
    rw [← this, List.map_map]; rfl
  · cases h

theorem flush_next {limit : Nat} {p : Page} (hc : Core limit p) {l : List Run}
    (h : p.roots.map (fun r => (r, Pkg15Components08.flush limit r.w)) = l.map fun x => (x.1, some x.2.1)) :
    Nexts limit p (l.map fun x => (x.1, x.2.1)) := by
  constructor
  · have := congrArg (List.map (·.1)) h
    simp only [List.map_map, Function.comp_def, List.map_id'] at this ⊢
    exact this.symm
  · intro m hm
    obtain ⟨x, h1, rfl⟩ := List.mem_map.mp hm
    have : (x.1, some x.2.1) ∈ p.roots.map (fun r => (r, Pkg15Components08.flush limit r.w)) := by
      rw [h]; exact List.mem_map_of_mem h1
    obtain ⟨r, h2, h3⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, h3⟩ := h3
    exact next_flush (hc.reach _ h2) h3

/-! ## A new root -/

theorem mount_first (ps : List Nat) (ss : List Stmt) (b : List Tmpl) :
    ∃ m, (Pkg15Components08.mount {} ps ss b).s.made[0]? = some m ∧ m.path = [0] ∧ m.what = .inst ps ss := by
  obtain ⟨⟨l, h1, h2⟩, _⟩ := Pkg15Components08.mount_defers (limit := 0) (w := {}) .refl ps ss b
  cases h1 with
  | comp hb =>
    simp only [List.length_nil, List.drop_zero] at h2
    cases hm : (Pkg15Components08.mount {} ps ss b).s.made with
    | nil => rw [hm] at h2; simp at h2
    | cons m ms =>
      rw [hm] at h2
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2
      exact ⟨m, rfl, h2.1.1, h2.1.2⟩

theorem newObjs_first {r : Root} {w : World} {m : Made} (h : w.s.made[0]? = some m) (hi : m.isInst = true) :
    ∃ os, newObjs r 0 w = .exports r.key 0 (r.exports.at m.path) :: os := by
  have := Pkg15Components08.getElem?_lt h
  obtain ⟨n, hn⟩ : ∃ n, w.s.made.length - 0 = n + 1 := ⟨w.s.made.length - 1, by omega⟩
  unfold newObjs
  rw [hn, List.range'_succ, List.filterMap_cons]
  simp only [objOf, h, Option.bind_some, hi, ite_true]
  exact ⟨_, rfl⟩

theorem start_core {limit : Nat} {p : Page} (h : Core limit p) {k t : Nat} {tail : Bool} {ps : List Nat} {ss : List Stmt}
    {b : List Tmpl} {x : Exports} {g : List Nd → List Nd} (hk : ∀ r ∈ p.roots, r.key ≠ k)
    (hg : ∀ L : List Nd, (∀ y ∈ L, y.content k = true) → ∀ y,
      (y.of k = true → (y ∈ g L ↔ y ∈ L ∨ (tail = true ∧ y = .aux k))) ∧
      (∀ k', k' ≠ k → y.of k' = true → (y ∈ g L ↔ y ∈ p.kids t))) :
    Core limit (p.start k t tail ps ss b x g) := by
  obtain ⟨m, m1, m2, m3⟩ := mount_first ps ss b
  have mi : m.isInst = true := by simp [Made.isInst, m3]
  have fresh : ∀ t y, y ∈ p.kids t → y.of k = false := by
    intro t y hy
    cases hc : y.of k with
    | false => rfl
    | true => obtain ⟨r, h1, h2⟩ := h.known t y k hy hc; exact absurd h2 (hk r h1)
  let r : Root := ⟨k, t, .comp ps ss b, x, tail, Pkg15Components08.mount {} ps ss b⟩
  have hgr := hg (r.lay r.w) (layTrees_content _ _ _)
  have hne : r.w.roots ≠ [] := by simp [r, Pkg15Components08.mount]
  obtain ⟨os, hos⟩ := newObjs_first (r := r) (w := r.w) m1 mi
  have roots : (p.start k t tail ps ss b x g).roots = p.roots ++ [r] := rfl
  have kids : (p.start k t tail ps ss b x g).kids = fun t' => if t' = t then g (r.lay r.w) else p.kids t' := rfl
  have heap : (p.start k t tail ps ss b x g).heap = p.heap ++ newObjs r 0 r.w := rfl
  have rets : (p.start k t tail ps ss b x g).rets = (k, p.heap.length) :: p.rets := rfl
  refine ⟨fun r' hr => ?_, ?_, fun r' hr t' y hy => ?_, fun t' y k' hy hk' => ?_, fun r' hr n => ?_, fun k' n names hm => ?_,
    fun r' hr => ?_, fun r' hr => ?_, fun k' hk' => ?_, fun i j hi => ?_⟩
  · rw [roots] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.reach r' hr
    · simp only [List.mem_singleton] at hr; subst hr; exact mount_reach limit ps ss b
  · rw [roots, List.map_append, List.nodup_append]
    refine ⟨h.keys, by simp, fun a ha c hc => ?_⟩
    obtain ⟨r', h1, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc; exact hk r' h1
  · rw [roots] at hr
    rw [kids]
    dsimp only
    rcases List.mem_append.mp hr with hr1 | hr
    · rw [← h.mem r' hr1 t' y hy]
      split
      · rename_i ht; rw [ht]; exact (hgr y).2 r'.key (hk r' hr1) hy
      · rfl
    · simp only [List.mem_singleton] at hr
      subst hr
      split
      · rename_i ht
        subst ht
        rw [(hgr y).1 hy]
        have : r.w.roots.isEmpty = false := by simpa using hne
        simp only [Root.nodes, List.mem_append, this, Bool.not_false, Bool.and_true, true_and, r]
        cases tail <;> simp
      · rename_i ht
        constructor
        · intro hc; rw [fresh t' y hc] at hy; cases hy
        · rintro ⟨hc, _⟩; exact absurd hc ht
  · rw [kids] at hy
    dsimp only at hy
    rw [roots]
    by_cases hkk : k' = k
    · exact ⟨r, by simp, hkk.symm⟩
    · have : y ∈ p.kids t' := by
        split at hy
        · rename_i ht; subst ht; exact ((hgr y).2 k' hkk hk').mp hy
        · exact hy
      obtain ⟨r', h1, h2⟩ := h.known t' y k' this hk'
      exact ⟨r', by simp [h1], h2⟩
  · rw [roots] at hr
    rw [heap, List.filter_append, newObjs_filter _ _ _ _ _ (Nat.zero_le _)]
    rcases List.mem_append.mp hr with hr | hr
    · rw [h.objs r' hr n, ite_eq_right (fun hc => hk r' hr hc.1.symm), List.append_nil]
    · simp only [List.mem_singleton] at hr
      subst hr
      rw [ite_eq_left ⟨rfl, Nat.zero_le _⟩, List.filter_eq_nil_iff.mpr, List.nil_append]
      intro o ho
      cases o with
      | plain => simp [Obj.is]
      | exports k' n' names =>
        obtain ⟨r', h1, h2⟩ := h.made k' n' names ho
        have := hk r' h1
        simp only [Obj.is, Bool.and_eq_true, beq_iff_eq, not_and]
        intro hc; exact absurd (h2.trans hc) this
  · rw [heap] at hm
    rw [roots]
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r', h1, h2⟩ := h.made k' n names hm
      exact ⟨r', by simp [h1], h2⟩
    · obtain ⟨i, _, h5⟩ := List.mem_filterMap.mp hm
      have := objOf_is h5 k' n
      simp only [Obj.is, BEq.rfl, Bool.and_self, Bool.true_eq, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨r, by simp, this.1⟩
  · rw [roots] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.first r' hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨m, m1, m2, ps, ss, b, rfl, m3⟩
  · rw [roots] at hr
    rw [rets, heap]
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, h1, h2⟩ := h.rets r' hr
      refine ⟨i, ?_, by rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt h2)]; exact h2⟩
      rw [List.lookup_cons, show (r'.key == k) = false by simpa using hk r' hr]; exact h1
    · simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨p.heap.length, by simp [r], ?_⟩
      rw [hos, List.getElem?_append_right (Nat.le_refl _), m2]; simp
  · rw [roots] at hk'
    rw [rets, List.lookup_cons, show (k' == k) = false by simpa using Ne.symm (hk' r (by simp))]
    exact h.noRet k' fun r' hr => hk' r' (by simp [hr])
  · have := h.plain i j hi
    rw [heap, List.getElem?_append_left (Pkg15Components08.getElem?_lt this)]; exact this

/-! ## The exports objects and the mounted roots -/

/-- The object of an instance is found: exactly one object of the heap is its exports object
    (component.instance.exports-object). -/
theorem Core.object {limit : Nat} {p : Page} (h : Core limit p) {r : Root} (hr : r ∈ p.roots) {n : Nat} {o : Obj}
    (ho : objOf r r.w n = some o) : ∃ i, p.ref (.inst r.key n) = some i ∧ p.heap[i]? = some o ∧
      ∀ j b, p.heap[j]? = some b → b.is r.key n = true → j = i := by
  have := h.objs r hr n
  rw [ho] at this
  exact filter_single this

theorem Core.root_obj {limit : Nat} {p : Page} (h : Core limit p) {r : Root} (hr : r ∈ p.roots) :
    objOf r r.w 0 = some (.exports r.key 0 (r.exports.at [0])) := by
  obtain ⟨m, h1, h2, ps, ss, b, _, h3⟩ := h.first r hr
  simp [objOf, h1, Made.isInst, h3, h2]

/-- What holds of the association of exports objects with roots after the events `es`.
    See sec-mount step 3, sec-unmount step 2. -/
structure Mtd (es : List Event) (p : Page) : Prop where
  obj : ∀ i k, (i, k) ∈ p.mounted → ∃ names, p.heap[i]? = some (.exports k 0 names)
  iff : ∀ k, (∃ i, (i, k) ∈ p.mounted) ↔ isMounted k es = true
  play : ∀ i k, (i, k) ∈ p.mounted → ∀ r ∈ p.roots, r.key = k → Playing r.w

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (a', b') :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i ha
      rw [beq_iff_eq] at ha
      injection h with h; subst ha; subst h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem mem_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, (a, b) ∈ l → ∃ b', l.lookup a = some b'
  | [], h => by simp at h
  | (a', b') :: l, h => by
    rw [List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · rename_i ha
      rcases List.mem_cons.mp h with h | h
      · injection h with h1 h2; subst h1; simp at ha
      · exact mem_lookup h

/-- **component.unmount.not-mounted**: the lookup of `unmount` finds the root `k` exactly if the value is the
    exports object of the root instance of `k` and `k` is mounted. -/
theorem hit_iff {limit : Nat} {es : List Event} {p : Page} (h : Core limit p) (hm : Mtd es p) (v : Arg) (k : Nat) :
    p.hit v = some k ↔ v.root k = true ∧ isMounted k es = true := by
  have find : ∀ {k n i : Nat}, p.ref (.inst k n) = some i → ∃ o, p.heap[i]? = some o ∧ o.is k n = true := by
    intro k n i hi
    obtain ⟨hl, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    exact ⟨p.heap[i], List.getElem?_eq_getElem hl, h2⟩
  constructor
  · intro hh
    unfold Page.hit at hh
    cases hr : p.ref v with
    | none => simp [hr] at hh
    | some i =>
      simp only [hr, Option.bind_some] at hh
      have hmem := lookup_mem hh
      obtain ⟨names, ho⟩ := hm.obj i k hmem
      refine ⟨?_, (hm.iff k).mp ⟨i, hmem⟩⟩
      cases v with
      | prim => simp [Page.ref] at hr
      | plain j => have := h.plain j i hr; rw [ho] at this; cases this
      | inst k' n =>
        obtain ⟨o, h1, h2⟩ := find hr
        rw [ho] at h1; injection h1 with h1; subst h1
        simp only [Obj.is, Bool.and_eq_true, beq_iff_eq] at h2
        simp [Arg.root, h2.1, h2.2]
      | ret k' =>
        have hk : ∃ r ∈ p.roots, r.key = k' := by
          cases hc : p.roots.any (·.key == k') with
          | true => obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp hc; exact ⟨r, h1, by simpa using h2⟩
          | false =>
            have := h.noRet k' (by simpa using hc)
            simp only [Page.ref] at hr; rw [this] at hr; cases hr
        obtain ⟨r, h1, rfl⟩ := hk
        obtain ⟨j, h2, h3⟩ := h.rets r h1
        simp only [Page.ref] at hr
        rw [h2] at hr; injection hr with hr; subst hr
        rw [ho] at h3; injection h3 with h3; injection h3 with h3
        simp [Arg.root, h3]
  · rintro ⟨hv, hi⟩
    obtain ⟨i, hmem⟩ := (hm.iff k).mpr hi
    obtain ⟨names, ho⟩ := hm.obj i k hmem
    obtain ⟨r, hr, rfl⟩ := h.made k 0 names (List.mem_of_getElem? ho)
    obtain ⟨i', h1, h2, h3⟩ := h.object hr (h.root_obj hr)
    have hii := h3 i _ ho (by simp [Obj.is])
    subst hii
    have href : p.ref v = some i := by
      cases v with
      | prim => simp [Arg.root] at hv
      | plain j => simp [Arg.root] at hv
      | inst k' n =>
        simp only [Arg.root, Bool.and_eq_true, beq_iff_eq] at hv
        rw [hv.1, hv.2]; exact h1
      | ret k' =>
        simp only [Arg.root, beq_iff_eq] at hv
        subst hv
        obtain ⟨j, h4, h5⟩ := h.rets r hr
        rw [h3 j _ h5 (by simp [Obj.is])] at h4
        exact h4
    obtain ⟨k', hk'⟩ := mem_lookup hmem
    obtain ⟨names', ho'⟩ := hm.obj i k' (lookup_mem hk')
    rw [ho] at ho'; injection ho' with ho'; injection ho' with ho'
    subst ho'
    simp [Page.hit, href, hk']

/-! ## The events -/

theorem isMounted_snoc (k : Nat) (es : List Event) (e : Event) : isMounted k (es ++ [e]) = match e with
    | .mount k' .. | .hydrate k' .. => isMounted k es || k' == k
    | .unmount v _ => isMounted k es && !v.root k
    | _ => isMounted k es := by
  unfold isMounted
  rw [List.foldl_append]; rfl

/-- Events that keep the association and the roots, or give the roots new states. -/
theorem mtd_keep {es : List Event} {p q : Page} {e : Event} (h : Mtd es p) (h1 : q.mounted = p.mounted)
    (h2 : ∃ os, q.heap = p.heap ++ os) (h3 : ∀ k, isMounted k (es ++ [e]) = isMounted k es)
    (h4 : ∀ r' ∈ q.roots, ∃ r ∈ p.roots, r.key = r'.key ∧ (Playing r.w → Playing r'.w)) : Mtd (es ++ [e]) q := by
  obtain ⟨os, h2⟩ := h2
  refine ⟨fun i k hm => ?_, fun k => by rw [h1, h3]; exact h.iff k, fun i k hm r' hr' hk => ?_⟩
  · rw [h1] at hm
    obtain ⟨names, ho⟩ := h.obj i k hm
    exact ⟨names, by rw [h2, List.getElem?_append_left (Pkg15Components08.getElem?_lt ho)]; exact ho⟩
  · rw [h1] at hm
    obtain ⟨r, a, b, c⟩ := h4 r' hr'
    exact c (h.play i k hm r a (b.trans hk))

theorem commit_roots {p : Page} {ms : List (Root × World)} {r' : Root} (h : r' ∈ (p.commit ms).roots) :
    ∃ m ∈ ms, r' = { m.1 with w := m.2 } := by
  obtain ⟨m, h1, h2⟩ := List.mem_map.mp h; exact ⟨m, h1, h2.symm⟩

theorem only_nexts {limit : Nat} {p : Page} (h : Core limit p) {k : Nat} {f : World → World}
    (hf : ∀ w, Reach limit w → Next limit w (f w)) :
    Nexts limit p (p.roots.map fun r => (r, if r.key = k then f r.w else r.w)) := by
  constructor
  · simp [Function.comp_def]
  · intro m hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    dsimp only
    split
    · exact hf _ (h.reach r hr)
    · exact next_refl (h.reach r hr)

theorem finish_nexts {limit : Nat} {p : Page} (h : Core limit p) :
    Nexts limit p (p.roots.map fun r => (r, r.w.pass .finish)) := by
  constructor
  · simp [Function.comp_def]
  · intro m hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact next_finish (h.reach r hr)

/-- The log, the promises and the association do not matter to the invariant. -/
theorem core_congr {limit : Nat} {p q : Page} (h : Core limit p) (h1 : q.kids = p.kids) (h2 : q.roots = p.roots)
    (h3 : q.heap = p.heap) (h4 : q.rets = p.rets) (h5 : q.plains = p.plains) : Core limit q := by
  constructor
  · rw [h2]; exact h.reach
  · rw [h2]; exact h.keys
  · rw [h1, h2]; exact h.mem
  · rw [h1, h2]; exact h.known
  · rw [h3, h2]; exact h.objs
  · rw [h3, h2]; exact h.made
  · rw [h2]; exact h.first
  · rw [h2, h3, h4]; exact h.rets
  · rw [h2, h4]; exact h.noRet
  · rw [h3, h5]; exact h.plain

/-- The page changes a node of its own. -/
theorem core_kids {limit : Nat} {p : Page} (h : Core limit p) (g : Nat → List Nd)
    (hg : ∀ t y k, y.of k = true → (y ∈ g t ↔ y ∈ p.kids t)) : Core limit { p with kids := g } :=
  ⟨h.reach, h.keys, fun r hr t y hy => by rw [← h.mem r hr t y hy]; exact hg t y _ hy,
    fun t y k hy hk => h.known t y k ((hg t y k hk).mp hy) hk, h.objs, h.made, h.first, h.rets, h.noRet, h.plain⟩

theorem mem_adopt {L : List Nd} {y : Nd} (hy : y.isSrv = false) : ∀ {c : List Nd}, c.any Nd.isSrv = true →
    (y ∈ adopt L c ↔ y ∈ L ∨ y ∈ c)
  | [], h => by simp at h
  | z :: zs, h => by
    unfold adopt
    split
    · rename_i hz
      have : y ≠ z := by rintro rfl; rw [hy] at hz; cases hz
      simp [this]
    · rename_i hz
      simp only [List.any_cons, Bool.or_eq_true] at h
      rw [List.mem_cons, mem_adopt hy (h.resolve_left hz), List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1)
        · exact .inr (.inl h1)
        · exact .inl h1
        · exact .inr (.inr h1)
      · rintro (h1 | h1 | h1)
        · exact .inr (.inl h1)
        · exact .inl h1
        · exact .inr (.inr h1)

theorem Nd.of_srv {k : Nat} {y : Nd} (h : y.of k = true) : y.isSrv = false := by cases y <;> simp_all [Nd.of, Nd.isSrv]
theorem Nd.of_foreign {k : Nat} {y : Nd} (h : y.of k = true) : y.foreign = false := by cases y <;> simp_all [Nd.of, Nd.foreign]

theorem start_mtd {limit : Nat} {es : List Event} {p : Page} (hc : Core limit p) (h : Mtd es p) {k t : Nat} {tail : Bool} {ps : List Nat} {ss : List Stmt}
    {b : List Tmpl} {x : Exports} {g : List Nd → List Nd} (hk : ∀ r ∈ p.roots, r.key ≠ k) {e : Event}
    (he : ∀ k', isMounted k' (es ++ [e]) = (isMounted k' es || k == k')) : Mtd (es ++ [e]) (p.start k t tail ps ss b x g) := by
  obtain ⟨m, m1, m2, m3⟩ := mount_first ps ss b
  let r : Root := ⟨k, t, .comp ps ss b, x, tail, Pkg15Components08.mount {} ps ss b⟩
  obtain ⟨os, hos⟩ := newObjs_first (r := r) (w := r.w) m1 (by simp [Made.isInst, m3])
  have heap : (p.start k t tail ps ss b x g).heap = p.heap ++ newObjs r 0 r.w := rfl
  have mounted : (p.start k t tail ps ss b x g).mounted = (p.heap.length, k) :: p.mounted := rfl
  have old : ∀ i k', (i, k') ∈ p.mounted → k' ≠ k := by
    rintro i k' hm rfl
    obtain ⟨names, ho⟩ := h.obj i k' hm
    obtain ⟨r, h1, h2⟩ := hc.made k' 0 names (List.mem_of_getElem? ho)
    exact hk r h1 h2
  refine ⟨fun i k' hm => ?_, fun k' => ?_, fun i k' hm r' hr' hk' => ?_⟩
  · rw [mounted] at hm
    rw [heap]
    rcases List.mem_cons.mp hm with hm | hm
    · injection hm with h1 h2; subst h1; subst h2
      exact ⟨r.exports.at m.path, by rw [hos, List.getElem?_append_right (Nat.le_refl _)]; simp [r]⟩
    · obtain ⟨names, ho⟩ := h.obj i k' hm
      exact ⟨names, by rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt ho)]; exact ho⟩
  · rw [he, mounted, Bool.or_eq_true, ← h.iff k', beq_iff_eq]
    constructor
    · rintro ⟨i, hi⟩
      rcases List.mem_cons.mp hi with hi | hi
      · injection hi with _ hi; exact .inr hi.symm
      · exact .inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨i, List.mem_cons_of_mem _ hi⟩
      · exact ⟨_, List.mem_cons_self ..⟩
  · have hr : r' ∈ p.roots ++ [r] := hr'
    rw [mounted] at hm
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hm with hm | hm
      · injection hm with _ h2; exact absurd (hk'.trans h2) (hk r' hr)
      · exact h.play i k' hm r' hr hk'
    · simp only [List.mem_singleton] at hr; subst hr; exact mount_playing ps ss b

/-- The mounted roots after the call of `unmount`, and the state of the content of `k`. -/
theorem unmount_eq (dev : Bool) (p : Page) (v : Arg) (o : Bool) {k : Nat} (h : p.hit v = some k) :
    let q := p.unmount dev v o
    let c := p.commit (p.roots.map fun r => (r, if r.key = k then Pkg15Components08.unmount r.w 0 o else r.w))
    q.kids = c.kids ∧ q.roots = c.roots ∧ q.heap = c.heap ∧ q.rets = p.rets ∧ q.plains = p.plains ∧
      q.mounted = p.mounted.filter (·.2 != k) ∧
      q.log = p.log ++ p.roots.flatMap (fun r => if r.key = k then diff k r.w (Pkg15Components08.unmount r.w 0 o) else []) ∧
      q.proms = p.proms ++ [c.roots.all fun r => r.key != k || r.w.roots.isEmpty] := by
  unfold Page.unmount
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_ok {dev : Bool} {limit : Nat} {es : List Event} {p q : Page} (h : Core limit p) (hm : Mtd es p) {e : Event}
    (hs : step dev limit p e = some q) : Core limit q ∧ Mtd (es ++ [e]) q := by
  cases e with
  | put t x b =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      simp only [Bool.and_eq_true] at hc
      have ne : ∀ y k, y.of k = true → y ≠ x := by
        rintro y k hy rfl; rw [Nd.of_foreign hy] at hc; simp at hc
      refine ⟨core_kids h _ fun t' y k hy => ?_, mtd_keep hm rfl ⟨[], by simp⟩ (fun k => isMounted_snoc ..) fun r hr => ⟨r, hr, rfl, id⟩⟩
      split
      · rename_i ht; subst ht
        cases b with
        | none => simp [ne y k hy]
        | some b => simp only [mem_insertBefore, ne y k hy, false_or]
      · rfl
    · cases hs
  | take t x =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      refine ⟨core_kids h _ fun t' y k hy => ?_, mtd_keep hm rfl ⟨[], by simp⟩ (fun k => isMounted_snoc ..) fun r hr => ⟨r, hr, rfl, id⟩⟩
      have ne : y ≠ x := by rintro rfl; rw [Nd.of_foreign hy] at hc; cases hc
      split
      · rename_i ht; subst ht; simp [List.mem_filter, ne]
      · rfl
    · cases hs
  | mount k t a ps ss b x =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hc
      refine ⟨start_core h hc.1 fun L hL y => ?_, start_mtd h hm hc.1 fun k' => isMounted_snoc ..⟩
      have fresh : ∀ y ∈ p.kids t, y.of k = false := fun y hy => by
        cases hcy : y.of k with
        | false => rfl
        | true => obtain ⟨r, h1, h2⟩ := h.known t y k hy hcy; exact absurd h2 (hc.1 r h1)
      have out : ∀ k', k' ≠ k → y.of k' = true → y ∉ L ∧ y ≠ .aux k := by
        intro k' hk hy
        refine ⟨fun hl => hk (Nd.of_unique hy (Nd.content_of (hL y hl))), ?_⟩
        rintro rfl; simp only [Nd.of, beq_iff_eq] at hy; exact hk hy.symm
      cases a with
      | none =>
        refine ⟨fun hy => ?_, fun k' hk hy => ?_⟩
        · have : y ∉ p.kids t := fun hc => by rw [fresh y hc] at hy; cases hy
          simp [mountAt, mem_insertAll, this]
        · obtain ⟨h1, h2⟩ := out k' hk hy
          simp [mountAt, mem_insertAll, h1, h2]
      | some a =>
        refine ⟨fun hy => ?_, fun k' hk hy => ?_⟩
        · have : y ∉ p.kids t := fun hc => by rw [fresh y hc] at hy; cases hy
          simp [mountAt, mem_insertAll, this]
        · obtain ⟨h1, h2⟩ := out k' hk hy
          simp [mountAt, mem_insertAll, h1]
    · cases hs
  | hydrate k t ps ss b x =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      simp only [Bool.and_eq_true] at hc
      have hk : ∀ r ∈ p.roots, r.key ≠ k := by simpa using hc.1
      refine ⟨start_core h hk fun L hL y => ⟨fun hy => ?_, fun k' hk hy => ?_⟩, start_mtd h hm hk fun k' => isMounted_snoc ..⟩
      · have : y ∉ p.kids t := fun hc => by
          obtain ⟨r, h1, h2⟩ := h.known t y k hc hy; exact hk r h1 h2
        rw [mem_adopt (Nd.of_srv hy) hc.2]; simp [this]
      · rw [mem_adopt (Nd.of_srv hy) hc.2]
        have h1 : y ∉ L := fun hl => hk (Nd.of_unique hy (Nd.content_of (hL y hl)))
        have h2 : y ≠ .aux k := by rintro rfl; simp only [Nd.of, beq_iff_eq] at hy; exact hk hy.symm
        simp [h1, h2]
    · cases hs
  | plain i =>
    injection hs with hs; subst hs
    refine ⟨⟨h.reach, h.keys, h.mem, h.known, fun r hr n => ?_, fun k n names hk => ?_, h.first, fun r hr => ?_, h.noRet, fun i' j hi => ?_⟩,
      mtd_keep hm rfl ⟨[.plain], rfl⟩ (fun k => isMounted_snoc ..) fun r hr => ⟨r, hr, rfl, id⟩⟩
    · dsimp only
      rw [List.filter_append, h.objs r hr n]; simp [Obj.is]
    · exact h.made k n names (by simpa using hk)
    · obtain ⟨i, h1, h2⟩ := h.rets r hr
      exact ⟨i, h1, by rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt h2)]; exact h2⟩
    · dsimp only at hi ⊢
      rw [List.lookup_cons] at hi
      split at hi
      · injection hi with hi; subst hi; simp
      · have := h.plain i' j hi
        rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt this)]; exact this
  | unmount v o =>
    injection hs with hs
    cases hh : p.hit v with
    | none =>
      simp only [Page.unmount, hh] at hs
      subst hs
      refine ⟨core_congr h rfl rfl rfl rfl rfl, ⟨hm.obj, fun k => ?_, hm.play⟩⟩
      rw [isMounted_snoc, hm.iff k]
      dsimp only
      cases h1 : isMounted k es with
      | false => simp
      | true =>
        cases h2 : v.root k with
        | false => simp
        | true => have := (hit_iff h hm v k).mpr ⟨h2, h1⟩; rw [hh] at this; cases this
    | some k =>
      obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := unmount_eq dev p v o hh
      rw [hs] at h1 h2 h3 h4 h5 h6
      have hv := (hit_iff h hm v k).mp hh
      refine ⟨core_congr (commit_core h (only_nexts h fun w hw => next_unmount hw o)) h1 h2 h3 h4 h5,
        ⟨fun i k' hk => ?_, fun k' => ?_, fun i k' hk r' hr' hrk => ?_⟩⟩
      · rw [h6] at hk
        obtain ⟨names, ho⟩ := hm.obj i k' (List.mem_filter.mp hk).1
        exact ⟨names, by
          rw [h3]; show (p.heap ++ _)[i]? = _
          rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt ho)]; exact ho⟩
      · rw [isMounted_snoc, h6]
        dsimp only
        have hu : v.root k' = true ↔ k' = k := by
          constructor
          · intro hc
            have := hv.1
            cases v <;> simp_all [Arg.root]
          · rintro rfl; exact hv.1
        simp only [List.mem_filter, bne_iff_ne, ne_eq, exists_and_right, hm.iff k', Bool.and_eq_true, Bool.not_eq_true',
          ← Bool.not_eq_true, hu]
      · rw [h6] at hk
        obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
        rw [h2] at hr'
        obtain ⟨m, h7, rfl⟩ := commit_roots hr'
        obtain ⟨r, h8, rfl⟩ := List.mem_map.mp h7
        have : r.key ≠ k := by rw [show r.key = k' from hrk]; simpa using hk2
        show Playing (if r.key = k then _ else r.w)
        rw [ite_eq_right this]
        exact hm.play i k' hk1 r h8 hrk
  | call v name =>
    simp only [step, Page.call] at hs
    split at hs
    · rename_i k n names ho
      split at hs
      · injection hs with hs; subst hs
        exact ⟨core_congr h rfl rfl rfl rfl rfl, mtd_keep hm rfl ⟨[], by simp⟩ (fun k => isMounted_snoc ..) fun r hr => ⟨r, hr, rfl, id⟩⟩
      · rename_i ops _
        injection hs with hs; subst hs
        have hn := only_nexts (k := k) h (f := fun w => Pkg15Components08.act w n ops) fun w hw => next_act hw n ops
        refine ⟨core_congr (commit_core h hn) rfl rfl rfl rfl rfl, mtd_keep hm rfl ⟨_, rfl⟩ (fun k => isMounted_snoc ..) fun r' hr' => ?_⟩
        obtain ⟨m, h7, rfl⟩ := commit_roots (p := p) hr'
        obtain ⟨r, h8, rfl⟩ := List.mem_map.mp h7
        refine ⟨r, h8, rfl, ?_⟩
        rintro ⟨sh, f, ns, kids, hp⟩
        refine ⟨sh, f, ns, kids, ?_⟩
        show (if r.key = k then _ else r.w).roots = _
        split
        · rw [act_roots]; exact hp
        · exact hp
      · cases hs
    · cases hs
  | flush =>
    obtain ⟨l, out, _, rfl, h3⟩ := flush_eq hs
    refine ⟨core_congr (commit_core h (flush_next h h3)) rfl rfl rfl rfl rfl,
      mtd_keep hm rfl ⟨_, rfl⟩ (fun k => isMounted_snoc ..) fun r' hr' => ?_⟩
    obtain ⟨m, h7, rfl⟩ := commit_roots (p := p) hr'
    obtain ⟨x, h8, rfl⟩ := List.mem_map.mp h7
    have : (x.1, some x.2.1) ∈ p.roots.map (fun r => (r, Pkg15Components08.flush limit r.w)) := by
      rw [h3]; exact List.mem_map_of_mem h8
    obtain ⟨r, h9, h10⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at h10
    obtain ⟨rfl, h10⟩ := h10
    exact ⟨_, h9, rfl, fun hp => flush_playing limit hp h10⟩
  | finish =>
    injection hs with hs; subst hs
    refine ⟨core_congr (commit_core h (finish_nexts h)) rfl rfl rfl rfl rfl,
      mtd_keep hm rfl ⟨_, rfl⟩ (fun k => isMounted_snoc ..) fun r' hr' => ?_⟩
    obtain ⟨m, h7, rfl⟩ := commit_roots (p := p) hr'
    obtain ⟨r, h8, rfl⟩ := List.mem_map.mp h7
    exact ⟨r, h8, rfl, fun hp => pass_playing hp _⟩

theorem run_ok {dev : Bool} {limit : Nat} : ∀ (es : List Event) {es0 : List Event} {p q : Page}, Core limit p → Mtd es0 p →
    run dev limit es p = some q → Core limit q ∧ Mtd (es0 ++ es) q
  | [], es0, p, q, h, hm, hr => by
    simp only [run, Option.some.injEq] at hr; subst hr; exact ⟨h, by simpa using hm⟩
  | e :: es, es0, p, q, h, hm, hr => by
    simp only [run] at hr
    cases hs : step dev limit p e with
    | none => simp [hs] at hr
    | some p1 =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨h1, h2⟩ := step_ok h hm hs
      have := run_ok es h1 h2 hr
      simpa using this

/-- The pages that events reach from the empty page. See sec-mount-functions. -/
theorem reached {dev : Bool} {limit : Nat} {es : List Event} {p : Page} (h : run dev limit es {} = some p) :
    Core limit p ∧ Mtd es p := by
  have := run_ok es (empty_core limit) (es0 := []) ⟨by simp, by simp [isMounted], by simp⟩ h
  simpa using this

end SvelteRender.Pkg15Components09
