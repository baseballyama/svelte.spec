/-
  Annex D.6 (SvelteRender), package 15-components-09: the requirements on `mount` and `unmount`.

  A page is any page that a sequence of events reaches from the empty page (`run dev limit es {} = some p`):
  `mount` and `hydrate` calls of any programs on any targets, `unmount` calls with any values, uses of the exports
  of any instances, flushes, the end of outros, and insertions and removals of nodes of the page itself.
-/
import SvelteRender.Pkg15Components09Content

namespace SvelteRender.Pkg15Components09

open SvelteRender.Comp (Path)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made Key Decl want runs cleans IsOnDestroy)

section
variable {dev : Bool} {limit : Nat} {es : List Event} {p q : Page}

/-! ## component.mount.target and component.mount.anchor -/

/-- `L` is the content of a new root `k` of the component with the script `ss` and the template `b`: nodes of `k` only,
    which show the instances and elements of the template in document order. See sec-instantiatecomponent. -/
def NewContent (k : Nat) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (r : Root) (L : List Nd) : Prop :=
  r.key = k ∧ r.comp = .comp ps ss b ∧ L = r.lay r.w ∧ (∀ y ∈ L, y.content k = true) ∧
    Pkg15Components08.ShowsE [0] (.comp ps ss b) (shown r.w.s.made L)

theorem step_mount {k t : Nat} {a : Option Nd} {ps : List Nat} {ss : List Stmt} {b : List Tmpl} {x : Exports}
    (hs : step dev limit p (.mount k t a ps ss b x) = some q) :
    (∀ r ∈ p.roots, r.key ≠ k) ∧ (∀ c, a = some c → c ∈ p.kids t) ∧
    q = p.start k t a.isNone ps ss b x (mountAt k a (p.kids t)) := by
  simp only [step] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hc
    refine ⟨hc.1, ?_, (Option.some.inj hs).symm⟩
    rintro c rfl
    have := hc.2
    simpa using this
  · cases hs

theorem fresh_node (h : Core limit p) {k : Nat} (hk : ∀ r ∈ p.roots, r.key ≠ k) {t : Nat} {y : Nd} (hy : y ∈ p.kids t) :
    y.of k = false := by
  cases hc : y.of k with
  | false => rfl
  | true => obtain ⟨r, h1, h2⟩ := h.known t y k hy hc; exact absurd h2 (hk r h1)

/-- **component.mount.target**: `mount` without an anchor puts the content of the instance, the instances and
    elements of its template in document order, after all child nodes that the target had, which stay in
    their order. After the content there is only the empty Text node of `mount`. No other target changes. -/
theorem mount_target (h : run dev limit es {} = some p) {k t : Nat} {ps : List Nat} {ss : List Stmt} {b : List Tmpl} {x : Exports}
    (hs : step dev limit p (.mount k t none ps ss b x) = some q) :
    ∃ r ∈ q.roots, ∃ L, NewContent k ps ss b r L ∧ q.kids t = p.kids t ++ L ++ [.aux k] ∧ ∀ t', t' ≠ t → q.kids t' = p.kids t' := by
  obtain ⟨hk, _, rfl⟩ := step_mount hs
  let r : Root := ⟨k, t, .comp ps ss b, x, true, Pkg15Components08.mount {} ps ss b⟩
  have hL : ∀ y ∈ r.lay r.w, y.content k = true := layTrees_content _ _ _
  refine ⟨r, by simp [Page.start, r], r.lay r.w, ⟨rfl, rfl, rfl, hL, mount_content k t true ps ss b x⟩, ?_, fun t' ht => ?_⟩
  · show (if t = t then insertAll (r.lay r.w) (.aux k) (p.kids t ++ [.aux k]) else p.kids t) = _
    rw [ite_eq_left rfl]
    refine insertAll_at _ [] (fun hc => ?_) fun hc => Nd.content_ne (hL _ hc) rfl
    have := fresh_node (reached h).1 hk hc
    simp [Nd.of] at this
  · show (if t' = t then _ else p.kids t') = _
    rw [ite_eq_right ht]

/-- **component.mount.anchor**: `mount` with an anchor puts the content immediately before the anchor, whatever
    node of the target it is: one of the page, or one in the content of another root. All other nodes stay in
    their order, and nothing else is added. -/
theorem mount_anchor (h : run dev limit es {} = some p) {k t : Nat} {a : Nd} {ps : List Nat} {ss : List Stmt} {b : List Tmpl}
    {x : Exports} (hs : step dev limit p (.mount k t (some a) ps ss b x) = some q) :
    ∃ r ∈ q.roots, ∃ L, NewContent k ps ss b r L ∧
      (∃ pre post, p.kids t = pre ++ a :: post ∧ a ∉ pre ∧ q.kids t = pre ++ L ++ a :: post) ∧
      ∀ t', t' ≠ t → q.kids t' = p.kids t' := by
  obtain ⟨hk, ha, rfl⟩ := step_mount hs
  have ha := ha a rfl
  let r : Root := ⟨k, t, .comp ps ss b, x, false, Pkg15Components08.mount {} ps ss b⟩
  have hL : ∀ y ∈ r.lay r.w, y.content k = true := layTrees_content _ _ _
  refine ⟨r, by simp [Page.start, r], r.lay r.w, ⟨rfl, rfl, rfl, hL, mount_content k t false ps ss b x⟩, ?_, fun t' ht => ?_⟩
  · obtain ⟨pre, post, h1, h2⟩ := split_first ha
    refine ⟨pre, post, h1, h2, ?_⟩
    show (if t = t then insertAll (r.lay r.w) a (p.kids t) else p.kids t) = _
    rw [ite_eq_left rfl, h1]
    refine insertAll_at _ post h2 fun hc => ?_
    have := fresh_node (reached h).1 hk ha
    rw [Nd.content_of (hL _ hc)] at this; cases this
  · show (if t' = t then _ else p.kids t') = _
    rw [ite_eq_right ht]

/-- In every page, the nodes of the instances of a root that are in its target are those that are in the document in the
    model of package 15-components-08, on which the lifecycle callbacks depend (sec-lifecycle-functions). -/
theorem shown_doc (h : run dev limit es {} = some p) {r : Root} (hr : r ∈ p.roots) (n : Nat) :
    Nd.own r.key n ∈ p.kids r.target ↔ n ∈ r.w.s.doc := by
  have hc := (reached h).1
  rw [hc.mem r hr _ _ (by simp [Nd.of]), (Pkg15Components08.reach_ok (hc.reach r hr)).ti.doc n]
  simp only [true_and, Root.nodes, List.mem_append, Root.lay, layTrees_own, Pkg15Components08.World.items]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · split at h1 <;> simp at h1
  · exact .inl

/-! ## component.unmount -/

theorem flatMap_key {α : Type} {f : Root → List α} {k : Nat} : ∀ {l : List Root}, (l.map (·.key)).Nodup → ∀ {r : Root}, r ∈ l → r.key = k →
    (l.flatMap fun r => if r.key = k then f r else []) = f r
  | [], _, r, hr, _ => by simp at hr
  | x :: l, hn, r, hr, hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    have none : (∀ r ∈ l, r.key ≠ k) → (l.flatMap fun r => if r.key = k then f r else []) = [] := by
      intro h
      rw [List.flatMap_eq_nil_iff]
      intro r hr; rw [ite_eq_right (h r hr)]
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [ite_eq_left hk, none fun r' hr' hc => hn.1 r' hr' (hc.trans hk.symm)]; simp
    · rw [ite_eq_right (fun hc => hn.1 r hr (hk.trans hc.symm)), flatMap_key hn.2 hr hk]; rfl

theorem mounted_root (h : run dev limit es {} = some p) {k : Nat} (hk : isMounted k es = true) :
    ∃ r ∈ p.roots, r.key = k ∧ Playing r.w := by
  obtain ⟨hc, hm⟩ := reached h
  obtain ⟨i, hi⟩ := (hm.iff k).mpr hk
  obtain ⟨names, ho⟩ := hm.obj i k hi
  obtain ⟨r, h1, h2⟩ := hc.made k 0 names (List.mem_of_getElem? ho)
  exact ⟨r, h1, h2, hm.play i k hi r h1 h2⟩

/-- What the content of a root logs when `unmount` destroys it (sec-destroyeffect): `log` is what it logged before, `es` what
    `unmount` adds, `M` the created nodes and `doc` those in the document. No callback runs. For every callback that returns a
    function, and every `onDestroy` call, there has then been one teardown for each run of its effect; so an
    effect that has not run has none (lifecycle.ondestroy). For `onDestroy` and `onMount` calls and actions of the
    nodes that were in the document, `unmount` itself runs this teardown: none was run before. -/
def TornDown (M : List Made) (doc : List Nat) (log es : List Ev) : Prop :=
  (∀ key c, Ev.run key c ∉ es) ∧
  (∀ key d, want M key = some d → d.ret.callable = true → cleans (log ++ es) key = runs log key) ∧
  ∀ key d, want M key = some d → d.ret.callable = true → d.kind.tracked = false → key.n ∈ doc →
    cleans log key = 0 ∧ cleans es key = runs log key

theorem unmount_tears {w : World} (h : Pkg15Components08.Reach limit w) (hp : Playing w) :
    let w' := Pkg15Components08.unmount w 0 false
    w'.roots = [] ∧ w'.s.doc = [] ∧ w'.s.made = w.s.made ∧
      ∃ es, w'.s.log = w.s.log ++ es ∧ TornDown w.s.made w.s.doc w.s.log es := by
  intro w'
  have ok := Pkg15Components08.reach_ok h
  have h' : Pkg15Components08.Reach limit w' := .step (.unmount 0 false) h rfl
  have ok' := Pkg15Components08.reach_ok h'
  have hr : w'.roots = [] := unmount_gone hp
  have hd : w'.s.doc = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro n hn
    have := (ok'.ti.doc n).mp hn
    simp [Pkg15Components08.World.items, hr, Pkg15Components08.nodesSL] at this
  have hm : w'.s.made = w.s.made := by
    obtain ⟨sh, f, ns, kids, hp⟩ := hp
    simp only [w', Pkg15Components08.unmount, hp, Pkg15Components08.unmountR, Pkg15Components08.destroy]
    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false, Bool.false_and]
    generalize Pkg15Components08.usersS _ = us
    generalize hs : ({ w.s with doc := _ } : St) = s
    have : s.made = w.s.made := by rw [← hs]
    rw [← this]
    clear hs this
    induction us generalizing s with
    | nil => rfl
    | cons u us ih => rw [List.foldl_cons, ih, (Pkg15Components08.teardown_torn s u).made]
  obtain ⟨es, l1, l2⟩ := Pkg15Components08.only_flush_runs h (ev := .unmount 0 false) (w' := w') rfl (by simp)
  have hruns : ∀ key, runs w'.s.log key = runs w.s.log key := by
    intro key; rw [l1, Pkg15Components08.runs_append, Pkg15Components08.runs_zero (l2 key)]; rfl
  have all : ∀ key d, want w.s.made key = some d → d.ret.callable = true → cleans w'.s.log key = runs w.s.log key := by
    intro key d hw hc
    have hk := ok'.ti.inv.dyn key
    rw [← hruns]
    cases hx : (w'.s.dyn key).ran with
    | false => rw [(hk.1 hx).1, (hk.1 hx).2.1]
    | true =>
      obtain ⟨c, c1, _, _, c4, _⟩ := hk.2 hx
      rw [hm, hw] at c1
      have := c4 (by rw [← Option.some.inj c1]; exact hc)
      rw [ok'.ti.gone key.n (by simp [Pkg15Components08.World.items, hr, Pkg15Components08.nodesSL, Pkg15Components08.ids]) key.r] at this
      simpa using this
  refine ⟨hr, hd, hm, es, l1, l2, fun key d hw hc => by rw [← l1]; exact all key d hw hc, fun key d hw hc ht hn => ?_⟩
  have h0 : cleans w.s.log key = 0 := by
    rw [Pkg15Components08.cleans_eq h hw ht, ite_eq_left hn]
  have := all key d hw hc
  rw [l1, Pkg15Components08.cleans_append, h0, Nat.zero_add] at this
  exact ⟨h0, this⟩

/-- The state of the page after `unmount` of a mounted root, without `outro`: its content, its log and the other roots. -/
theorem unmount_page (h : run dev limit es {} = some p) {v : Arg} {k : Nat} (hv : v.root k = true) (hk : isMounted k es = true)
    (hs : step dev limit p (.unmount v false) = some q) :
    (∀ t, q.kids t = (p.kids t).filter fun y => !y.of k) ∧
    ∃ r ∈ p.roots, r.key = k ∧ { r with w := Pkg15Components08.unmount r.w 0 false } ∈ q.roots ∧
      (∀ r' ∈ q.roots, r'.key = k → r' = { r with w := Pkg15Components08.unmount r.w 0 false }) ∧
      (∀ r' ∈ p.roots, r'.key ≠ k → r' ∈ q.roots) ∧
      q.log = p.log ++ diff k r.w (Pkg15Components08.unmount r.w 0 false) ∧ Playing r.w ∧
      q.proms = p.proms ++ [true] := by
  obtain ⟨hc, hm⟩ := reached h
  have hh := (hit_iff hc hm v k).mpr ⟨hv, hk⟩
  obtain ⟨r, hr, hrk, hp⟩ := mounted_root h hk
  injection hs with hs
  obtain ⟨u1, u2, _, _, _, _, u7, u8⟩ := unmount_eq dev p v false hh
  have hcq := (step_ok hc hm (e := .unmount v false) (by simp only [step]; rw [hs])).1
  rw [hs] at u1 u2 u7 u8
  let ms := p.roots.map fun r => (r, if r.key = k then Pkg15Components08.unmount r.w 0 false else r.w)
  have hroots : q.roots = p.roots.map fun r => { r with w := if r.key = k then Pkg15Components08.unmount r.w 0 false else r.w } := by
    rw [u2]; simp [Page.commit, Function.comp_def]
  have hin : ({ r with w := Pkg15Components08.unmount r.w 0 false } : Root) ∈ q.roots := by
    rw [hroots]; exact List.mem_map.mpr ⟨r, hr, by rw [ite_eq_left hrk]⟩
  have huniq : ∀ r' ∈ q.roots, r'.key = k → r' = { r with w := Pkg15Components08.unmount r.w 0 false } :=
    fun r' h1 h2 => hcq.uniq h1 hin (h2.trans hrk.symm)
  refine ⟨fun t => ?_, r, hr, hrk, hin, huniq, fun r' h1 h2 => ?_, ?_, hp, ?_⟩
  · have h1 : (q.kids t).filter (fun y => !y.of k) = q.kids t := by
      rw [List.filter_eq_self]
      intro y hy
      cases hyk : y.of k with
      | false => rfl
      | true =>
        have := (hcq.mem _ hin t y (by rw [show ({ r with w := Pkg15Components08.unmount r.w 0 false } : Root).key = k from hrk]; exact hyk)).mp hy
        rw [nodes_nil (unmount_gone hp)] at this; simp at this
    have h2 : q.kids t = moves ms p.kids t := by rw [u1]; rfl
    rw [← h1, h2, moves_without k ms p.kids t]
    refine congrFun (moves_same _ _ (fun m hm' t y hy => ?_) fun m hm' => ?_) t
    · obtain ⟨h3, h4⟩ := List.mem_filter.mp hm'
      obtain ⟨r', h5, rfl⟩ := List.mem_map.mp h3
      dsimp only at hy h4 ⊢
      rw [← hc.mem r' h5 t y hy, List.mem_filter]
      have : y.of k = false := by
        cases hyk : y.of k with
        | false => rfl
        | true => exact absurd (Nd.of_unique hy hyk) (by simpa using h4)
      simp [this]
    · obtain ⟨h3, h4⟩ := List.mem_filter.mp hm'
      obtain ⟨r', h5, rfl⟩ := List.mem_map.mp h3
      dsimp only at h4 ⊢
      rw [ite_eq_right (by simpa using h4)]
  · rw [hroots]; exact List.mem_map.mpr ⟨r', h1, by rw [ite_eq_right h2]⟩
  · rw [u7, flatMap_key hc.keys hr hrk]
  · rw [u8]
    congr 2
    rw [← u2, List.all_eq_true]
    intro r' h1
    by_cases h2 : r'.key = k
    · rw [huniq r' h1 h2]; simp [unmount_gone hp]
    · simp [h2]

/-- **component.unmount**: `unmount` without `outro` of a mounted root, after any events. When it returns:
    every node of the root is removed from its target, and in every target all other nodes are kept, in their order;
    the tree of the root is destroyed, and what the root has logged in the call are exactly the teardowns that
    `TornDown` says: those of all instances below the root, for each effect that has run and none for
    the others. The states of the other roots are the same. -/
theorem unmount_destroys (h : run dev limit es {} = some p) {v : Arg} {k : Nat} (hv : v.root k = true)
    (hk : isMounted k es = true) : ∃ q, step dev limit p (.unmount v false) = some q ∧
    (∀ t, q.kids t = (p.kids t).filter fun y => !y.of k) ∧
    ∃ r ∈ p.roots, ∃ r' ∈ q.roots, r.key = k ∧ r'.key = k ∧ r'.w.roots = [] ∧ r'.w.s.doc = [] ∧
      (∃ ls, q.log = p.log ++ ls.map (.ev k) ∧ r'.w.s.log = r.w.s.log ++ ls ∧ TornDown r.w.s.made r.w.s.doc r.w.s.log ls) ∧
      ∀ r2 ∈ p.roots, r2.key ≠ k → r2 ∈ q.roots := by
  refine ⟨p.unmount dev v false, rfl, ?_⟩
  obtain ⟨h1, r, hr, hrk, h2, _, h3, h4, hp, _⟩ := unmount_page h hv hk (q := p.unmount dev v false) rfl
  obtain ⟨u1, u2, _, ls, u3, u4⟩ := unmount_tears ((reached h).1.reach r hr) hp
  refine ⟨h1, r, hr, _, h2, hrk, hrk, u1, u2, ⟨ls, ?_, u3, u4⟩, h3⟩
  rw [h4]; simp [diff, u3]

/-- **component.unmount**, for `onDestroy`: when a flush has run the effects of the instances, `unmount` calls each `onDestroy`
    callback of the instances in the target exactly once, and none was called before. (An instance in a branch
    whose outro played already during that flush can have an effect that never ran: `World.leaving`.) -/
theorem unmount_onDestroy (h : run dev limit (es ++ [.flush]) {} = some p) {v : Arg} {k : Nat} (hv : v.root k = true)
    (hk : isMounted k es = true) (hs : step dev limit p (.unmount v false) = some q) :
    ∃ r ∈ p.roots, r.key = k ∧ ∃ ls, q.log = p.log ++ ls.map (.ev k) ∧
      ∀ key, IsOnDestroy r.w key → Nd.own k key.n ∈ p.kids r.target → key.n ∉ r.w.leaving →
        cleans r.w.s.log key = 0 ∧ cleans ls key = 1 := by
  have hk' : isMounted k (es ++ [.flush]) = true := by rw [isMounted_snoc]; exact hk
  obtain ⟨q', hq, _, r, hr, _, _, hrk, _, _, _, ⟨ls, l1, _, l3⟩, _⟩ := unmount_destroys h hv hk'
  rw [hs] at hq; injection hq with hq; subst hq
  refine ⟨r, hr, hrk, ls, l1, fun key hd hn hl => ?_⟩
  have hdoc : key.n ∈ r.w.s.doc := (shown_doc h hr key.n).mp (by rw [hrk]; exact hn)
  obtain ⟨a, b⟩ := l3.2.2 key _ hd.want rfl rfl hdoc
  refine ⟨a, ?_⟩
  have hreach := (reached h).1.reach r hr
  have h1 : runs r.w.s.log key ≤ 1 := Pkg15Components08.runs_le_one hreach hd.want rfl
  -- the page before the flush
  have hb : ∃ p0, run dev limit es {} = some p0 ∧ step dev limit p0 .flush = some p := by
    have : ∀ (es : List Event) (p0 : Page), run dev limit (es ++ [.flush]) p0 = some p →
        ∃ p1, run dev limit es p0 = some p1 ∧ step dev limit p1 .flush = some p := by
      intro es
      induction es with
      | nil =>
        intro p0 h
        refine ⟨p0, rfl, ?_⟩
        simp only [List.nil_append, run] at h
        cases hx : step dev limit p0 .flush with
        | none => simp [hx] at h
        | some p1 => simpa [hx, run] using h
      | cons e es ih =>
        intro p0 h
        simp only [List.cons_append, run] at h ⊢
        cases hx : step dev limit p0 e with
        | none => simp [hx] at h
        | some p1 => simp only [hx, Option.bind_some] at h ⊢; exact ih p1 h
    exact this es {} h
  obtain ⟨p0, h2, h3⟩ := hb
  obtain ⟨l, out, _, rfl, h5⟩ := flush_eq h3
  obtain ⟨m, hm, rfl⟩ := commit_roots (p := p0) hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have : (x.1, some x.2.1) ∈ p0.roots.map (fun r => (r, Pkg15Components08.flush limit r.w)) := by
    rw [h5]; exact List.mem_map_of_mem hx
  obtain ⟨r0, h6, h7⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at h7
  have := Pkg15Components08.flush_runs ((reached h2).1.reach r0 h6) (w' := x.2.1) h7.2 hd.want hdoc hl
  dsimp only at this h1 b
  omega

/-! ## component.unmount.promise -/

/-- **component.unmount.promise**: `unmount` returns a new promise, the last of the page, whatever its argument is,
    and without `outro` it is resolved in the page in which the call returns. -/
theorem unmount_promise (h : run dev limit es {} = some p) (v : Arg) :
    ∃ q, step dev limit p (.unmount v false) = some q ∧ q.proms = p.proms ++ [true] := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hc, hm⟩ := reached h
  cases hh : p.hit v with
  | none => simp only [Page.unmount, hh]
  | some k =>
    obtain ⟨h1, h2⟩ := (hit_iff hc hm v k).mp hh
    exact (unmount_page h h1 h2 (q := p.unmount dev v false) rfl).2.choose_spec.2.2.2.2.2.2.2

/-- **component.unmount.promise**, the converse for `outro`: the promise of a call that leaves the content in the
    target is not resolved when the call returns. -/
theorem unmount_pending (h : run dev limit es {} = some p) {v : Arg} {k : Nat} (hv : v.root k = true) (hk : isMounted k es = true)
    (o : Bool) (hs : step dev limit p (.unmount v o) = some q) {r : Root} (hr : r ∈ q.roots) (hrk : r.key = k)
    (hc : r.w.roots ≠ []) : q.proms = p.proms ++ [false] := by
  obtain ⟨h1, h2⟩ := reached h
  injection hs with hs
  obtain ⟨_, u2, _, _, _, _, _, u8⟩ := unmount_eq dev p v o ((hit_iff h1 h2 v k).mpr ⟨hv, hk⟩)
  rw [hs] at u2 u8
  rw [u8, ← u2]
  congr 2
  rw [List.all_eq_false]
  exact ⟨r, hr, by simp [hrk, hc]⟩

/-! ## component.unmount.not-mounted -/

/-- **component.unmount.not-mounted**: `unmount` of a value that is not the exports object of a root that is mounted, by the
    events so far (`isMounted`): a second call for the same root (also while the outro of the first plays), the exports
    object of a child instance, an object of the page, or no object. Whatever the options are, the call changes
    nothing: the page after it differs only in the log, which has the warning in development mode and nothing
    in production mode, and in the new promise, which is resolved. -/
theorem unmount_not_mounted (h : run dev limit es {} = some p) (v : Arg) (o : Bool)
    (hv : ∀ k, v.root k = true → isMounted k es = false) :
    step dev limit p (.unmount v o) =
      some { p with log := p.log ++ (if dev then [.warn] else []), proms := p.proms ++ [true] } := by
  obtain ⟨hc, hm⟩ := reached h
  have hh : p.hit v = none := by
    cases hh : p.hit v with
    | none => rfl
    | some k =>
      obtain ⟨h1, h2⟩ := (hit_iff hc hm v k).mp hh
      rw [hv k h1] at h2; cases h2
  simp only [step, Page.unmount, hh]

/-- **component.unmount.not-mounted**, the other direction: a call for a mounted root emits no warning. -/
theorem unmount_no_warning (h : run dev limit es {} = some p) {v : Arg} {k : Nat} (hv : v.root k = true) (hk : isMounted k es = true)
    (o : Bool) (hs : step dev limit p (.unmount v o) = some q) : ∃ ls, q.log = p.log ++ ls ∧ Out.warn ∉ ls := by
  obtain ⟨hc, hm⟩ := reached h
  injection hs with hs
  obtain ⟨_, _, _, _, _, _, u7, _⟩ := unmount_eq dev p v o ((hit_iff hc hm v k).mpr ⟨hv, hk⟩)
  rw [hs] at u7
  refine ⟨_, u7, fun hw => ?_⟩
  obtain ⟨r, _, h2⟩ := List.mem_flatMap.mp hw
  split at h2
  · obtain ⟨_, _, h3⟩ := List.mem_map.mp h2; cases h3
  · simp at h2

/-! ## component.instance.exports-object -/

/-- **component.instance.exports-object**: in every page, for every instance of every root, whether its component exports something
    or not (`names` is then empty) and whether it is still shown or not, there is an object that is its exports object, with
    the names that its component exports. It is the only one, and it is what `bind:this` gives. -/
theorem exports_object (h : run dev limit es {} = some p) {r : Root} (hr : r ∈ p.roots) {n : Nat} {m : Made}
    (hm : r.w.s.made[n]? = some m) (hi : m.isInst = true) :
    ∃ i, p.ref (.inst r.key n) = some i ∧ p.heap[i]? = some (.exports r.key n (r.exports.at m.path)) ∧
      ∀ j o, p.heap[j]? = some o → o.is r.key n = true → j = i :=
  (reached h).1.object hr (by simp [objOf, hm, hi])

/-- **component.instance.exports-object**: two instances, of the same component or not, in the same root or not, have different
    objects. -/
theorem exports_distinct {k n k' n' i : Nat} (h1 : p.ref (.inst k n) = some i) (h2 : p.ref (.inst k' n') = some i) :
    k = k' ∧ n = n' := by
  obtain ⟨_, a, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h1
  obtain ⟨_, b, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h2
  cases ho : p.heap[i] with
  | plain => rw [ho] at a; simp [Obj.is] at a
  | exports k0 n0 names =>
    rw [ho] at a b
    simp only [Obj.is, Bool.and_eq_true, beq_iff_eq] at a b
    exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-! ## component.mount.returns -/

/-- Later events keep the objects, and the values that `mount` and `hydrate` returned. -/
theorem step_keeps (hc : Core limit p) {e : Event} (hs : step dev limit p e = some q) :
    (∃ os, q.heap = p.heap ++ os) ∧ (∀ k i, p.rets.lookup k = some i → q.rets.lookup k = some i) ∧
      ∀ r ∈ p.roots, ∃ r' ∈ q.roots, r'.key = r.key := by
  have start : ∀ {k t tail ps ss b x g}, (∀ r ∈ p.roots, r.key ≠ k) → q = p.start k t tail ps ss b x g →
      (∃ os, q.heap = p.heap ++ os) ∧ (∀ k i, p.rets.lookup k = some i → q.rets.lookup k = some i) ∧
      ∀ r ∈ p.roots, ∃ r' ∈ q.roots, r'.key = r.key := by
    rintro k t tail ps ss b x g hk rfl
    refine ⟨⟨_, rfl⟩, fun k' i hi => ?_, fun r hr => ⟨r, List.mem_append_left _ hr, rfl⟩⟩
    show ((k, p.heap.length) :: p.rets).lookup k' = _
    rw [List.lookup_cons]
    split
    · rename_i hc
      rw [beq_iff_eq] at hc; subst hc
      rw [‹Core limit p›.noRet k' hk] at hi; cases hi
    · exact hi
  have commit : ∀ {ms : List (Root × World)}, ms.map (·.1) = p.roots → ∀ r ∈ p.roots, ∃ r' ∈ (p.commit ms).roots, r'.key = r.key := by
    intro ms hms r hr
    rw [← hms] at hr
    obtain ⟨m, h1, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_map_of_mem h1, rfl⟩
  cases e with
  | put t x b =>
    simp only [step] at hs; split at hs
    · injection hs with hs; subst hs; exact ⟨⟨[], by simp⟩, fun _ _ h => h, fun r hr => ⟨r, hr, rfl⟩⟩
    · cases hs
  | take t x =>
    simp only [step] at hs; split at hs
    · injection hs with hs; subst hs; exact ⟨⟨[], by simp⟩, fun _ _ h => h, fun r hr => ⟨r, hr, rfl⟩⟩
    · cases hs
  | mount k t a ps ss b x => obtain ⟨h1, _, h2⟩ := step_mount hs; exact start h1 h2
  | hydrate k t ps ss b x =>
    simp only [step] at hs; split at hs
    · rename_i hk
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hk
      exact start hk.1 (Option.some.inj hs).symm
    · cases hs
  | plain i => injection hs with hs; subst hs; exact ⟨⟨_, rfl⟩, fun _ _ h => h, fun r hr => ⟨r, hr, rfl⟩⟩
  | unmount v o =>
    injection hs with hs
    cases hh : p.hit v with
    | none => simp only [Page.unmount, hh] at hs; subst hs; exact ⟨⟨[], by simp⟩, fun _ _ h => h, fun r hr => ⟨r, hr, rfl⟩⟩
    | some k =>
      obtain ⟨_, u2, u3, u4, _⟩ := unmount_eq dev p v o hh
      rw [hs] at u2 u3 u4
      exact ⟨⟨_, u3⟩, fun _ _ h => by rw [u4]; exact h, by rw [u2]; exact commit (by simp [Function.comp_def])⟩
  | call v name =>
    simp only [step, Page.call] at hs
    split at hs
    · split at hs
      · injection hs with hs; subst hs; exact ⟨⟨[], by simp⟩, fun _ _ h => h, fun r hr => ⟨r, hr, rfl⟩⟩
      · injection hs with hs; subst hs; exact ⟨⟨_, rfl⟩, fun _ _ h => h, commit (by simp [Function.comp_def])⟩
      · cases hs
    · cases hs
  | flush =>
    obtain ⟨l, out, _, rfl, h3⟩ := flush_eq hs
    exact ⟨⟨_, rfl⟩, fun _ _ h => h, commit (flush_next hc h3).roots⟩
  | finish => injection hs with hs; subst hs; exact ⟨⟨_, rfl⟩, fun _ _ h => h, commit (by simp [Function.comp_def])⟩

/-- `mount` and `hydrate` return the object `i`: it is the exports object of the root instance, the instance 0 of `k`, that the
    call has created from the component. See sec-mount step 4. -/
def Returns (q : Page) (k : Nat) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (x : Exports) (i : Nat) : Prop :=
  q.ref (.ret k) = some i ∧ q.ref (.inst k 0) = some i ∧ q.heap[i]? = some (.exports k 0 (x.at [0])) ∧
    ∃ r ∈ q.roots, r.key = k ∧ r.comp = .comp ps ss b ∧ ∃ m, r.w.s.made[0]? = some m ∧ m.path = [0] ∧ m.what = .inst ps ss

theorem start_returns {k t : Nat} {tail : Bool} {ps : List Nat} {ss : List Stmt} {b : List Tmpl} {x : Exports}
    {g : List Nd → List Nd} (hc : Core limit (p.start k t tail ps ss b x g)) :
    ∃ i, Returns (p.start k t tail ps ss b x g) k ps ss b x i := by
  let r : Root := ⟨k, t, .comp ps ss b, x, tail, Pkg15Components08.mount {} ps ss b⟩
  have hr : r ∈ (p.start k t tail ps ss b x g).roots := by simp [Page.start, r]
  obtain ⟨i, h1, h2⟩ := hc.rets r hr
  obtain ⟨j, h3, _, h5⟩ := hc.object hr (hc.root_obj hr)
  have := h5 i _ h2 (by simp [Obj.is])
  subst this
  exact ⟨i, h1, h3, h2, r, hr, rfl, rfl, mount_first ps ss b⟩

/-- **component.mount.returns**: `mount` returns the exports object of the root instance that it has created: the object that
    also `bind:this` would give for this instance, with the names that the component exports. -/
theorem mount_returns (h : run dev limit es {} = some p) {k t : Nat} {a : Option Nd} {ps : List Nat} {ss : List Stmt} {b : List Tmpl}
    {x : Exports} (hs : step dev limit p (.mount k t a ps ss b x) = some q) : ∃ i, Returns q k ps ss b x i := by
  obtain ⟨hc, hm⟩ := reached h
  have := (step_ok hc hm hs).1
  obtain ⟨_, _, rfl⟩ := step_mount hs
  exact start_returns this

/-- **component.mount.returns**, for `hydrate`. -/
theorem hydrate_returns (h : run dev limit es {} = some p) {k t : Nat} {ps : List Nat} {ss : List Stmt} {b : List Tmpl}
    {x : Exports} (hs : step dev limit p (.hydrate k t ps ss b x) = some q) : ∃ i, Returns q k ps ss b x i := by
  obtain ⟨hc, hm⟩ := reached h
  have := (step_ok hc hm hs).1
  simp only [step] at hs
  split at hs
  · injection hs with hs; subst hs; exact start_returns this
  · cases hs

/-- **component.mount.returns**: the returned object stays the exports object of this instance, whatever happens to the page. -/
theorem returned_stays : ∀ (es' : List Event) {es : List Event} {p q : Page}, run dev limit es {} = some p →
    run dev limit es' p = some q → ∀ {k i : Nat} {names : Names}, p.ref (.ret k) = some i → p.heap[i]? = some (.exports k 0 names) →
    q.ref (.ret k) = some i ∧ q.heap[i]? = some (.exports k 0 names) := by
  intro es' es p q h hr
  obtain ⟨hc, hm⟩ := reached h
  clear h
  induction es' generalizing es p with
  | nil => simp only [run, Option.some.injEq] at hr; subst hr; intro k i names h1 h2; exact ⟨h1, h2⟩
  | cons e es' ih =>
    simp only [run] at hr
    cases hs : step dev limit p e with
    | none => simp [hs] at hr
    | some p1 =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨c1, m1⟩ := step_ok hc hm hs
      obtain ⟨⟨os, k1⟩, k2, _⟩ := step_keeps hc hs
      intro k i names h1 h2
      exact ih hr c1 m1 (k2 k i h1) (by rw [k1, List.getElem?_append_left (Pkg15Components08.getElem?_lt h2)]; exact h2)

/-- **component.mount.returns**, **component.instance.exports-object**: a call of an exported function through an exports object, at any time, runs its code in the scope of
    the instance that the object belongs to: the state of that instance changes, the other roots and the log of
    their instances do not, and the targets change only with the next flush. -/
theorem call_acts (h : run dev limit es {} = some p) {v : Arg} {k n : Nat} {names : Names} (hv : p.obj v = some (.exports k n names))
    {name : String} {ops : List Op} (hn : names.lookup name = some (.fn ops)) :
    ∃ q, step dev limit p (.call v name) = some q ∧ ∃ r ∈ p.roots, r.key = k ∧ ∃ m, r.w.s.made[n]? = some m ∧
      m.isInst = true ∧ names = r.exports.at m.path ∧
      { r with w := { r.w with s := Pkg15Components08.runOps m.env ops r.w.s } } ∈ q.roots ∧
      (∀ r' ∈ p.roots, r'.key ≠ k → r' ∈ q.roots) ∧ q.kids = p.kids := by
  obtain ⟨hc, _⟩ := reached h
  refine ⟨p.only k fun w => Pkg15Components08.act w n ops, by simp only [step, Page.call, hv, hn], ?_⟩
  have hmem : Obj.exports k n names ∈ p.heap := by
    unfold Page.obj at hv
    cases hr : p.ref v with
    | none => simp [hr] at hv
    | some i => simp only [hr, Option.bind_some] at hv; exact List.mem_of_getElem? hv
  obtain ⟨r, hr, hrk⟩ := hc.made k n names hmem
  have ho : Obj.exports k n names ∈ (objOf r r.w n).toList := by
    rw [← hc.objs r hr n]; exact List.mem_filter.mpr ⟨hmem, by simp [Obj.is, hrk]⟩
  simp only [Option.mem_toList, objOf, Option.bind_eq_some_iff] at ho
  obtain ⟨m, hm, ho⟩ := ho
  split at ho
  · rename_i hi
    injection ho with ho; injection ho with _ _ ho
    refine ⟨r, hr, hrk, m, hm, hi, ho.symm, ?_, fun r' h1 h2 => ?_, ?_⟩
    · refine List.mem_map.mpr ⟨_, List.mem_map_of_mem hr, ?_⟩
      simp [hrk, Pkg15Components08.act, hm, hi]
    · refine List.mem_map.mpr ⟨_, List.mem_map_of_mem h1, ?_⟩
      simp [h2]
    · refine moves_same _ _ (fun m' hm' => ?_) fun m' hm' => ?_
      · obtain ⟨r', h1, rfl⟩ := List.mem_map.mp hm'; exact hc.mem r' h1
      · obtain ⟨r', h1, rfl⟩ := List.mem_map.mp hm'
        dsimp only; split
        · exact act_roots ..
        · rfl
  · cases ho

/-- **component.instance.exports-object**: the exports object of an instance, of the root or of any other, stays the same object
    with the same names in every later page. -/
theorem object_stays : ∀ (es' : List Event) {es : List Event} {p q : Page}, run dev limit es {} = some p →
    run dev limit es' p = some q → ∀ {k n i : Nat} {o : Obj}, p.ref (.inst k n) = some i → p.heap[i]? = some o →
    q.ref (.inst k n) = some i ∧ q.heap[i]? = some o := by
  intro es' es p q h hr
  obtain ⟨hc, hm⟩ := reached h
  clear h
  induction es' generalizing es p with
  | nil => simp only [run, Option.some.injEq] at hr; subst hr; intro k n i o h1 h2; exact ⟨h1, h2⟩
  | cons e es' ih =>
    simp only [run] at hr
    cases hs : step dev limit p e with
    | none => simp [hs] at hr
    | some p1 =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨c1, m1⟩ := step_ok hc hm hs
      obtain ⟨⟨os, k1⟩, _, _⟩ := step_keeps hc hs
      intro k n i o h1 h2
      refine ih hr c1 m1 ?_ (by rw [k1, List.getElem?_append_left (Pkg15Components08.getElem?_lt h2)]; exact h2)
      simp only [Page.ref] at h1 ⊢
      rw [k1, List.findIdx?_append, h1]; rfl

/-! ## The calls are possible -/

/-- `mount` with a new name, and with no anchor or with a child node of the target as the anchor, gives a page in every page: the
    hypotheses of `mount_target`, `mount_anchor` and `mount_returns` exclude no such call. -/
theorem mount_possible (p : Page) {k t : Nat} {a : Option Nd} (hk : ∀ r ∈ p.roots, r.key ≠ k) (ha : ∀ c, a = some c → c ∈ p.kids t)
    (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (x : Exports) : ∃ q, step dev limit p (.mount k t a ps ss b x) = some q := by
  refine ⟨p.start k t a.isNone ps ss b x (mountAt k a (p.kids t)), ?_⟩
  have h1 : (p.roots.all fun r => r.key != k) = true := by simpa using hk
  have h2 : a.all (p.kids t).contains = true := by
    cases a with
    | none => rfl
    | some c => simpa using ha c rfl
  simp only [step, h1, h2, Bool.and_self, ite_true]

/-- **component.unmount.promise**, for every value of `outro` and every argument: `unmount` returns exactly one new promise and
    changes the state of no other. -/
theorem unmount_returns (p : Page) (v : Arg) (o : Bool) :
    ∃ q b, step dev limit p (.unmount v o) = some q ∧ q.proms = p.proms ++ [b] := by
  refine ⟨p.unmount dev v o, ?_⟩
  cases hh : p.hit v with
  | none => exact ⟨true, rfl, by simp only [Page.unmount, hh]⟩
  | some k => exact ⟨_, rfl, (unmount_eq dev p v o hh).2.2.2.2.2.2.2⟩

end

end SvelteRender.Pkg15Components09
