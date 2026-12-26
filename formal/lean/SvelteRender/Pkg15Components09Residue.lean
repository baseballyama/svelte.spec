/-
  Annex D.6 (SvelteRender), package 15-components-09: component.unmount.no-residue. A sequence of events is compared
  with the same sequence without the call of `mount` for the root `k`, and without the `unmount` calls and the
  uses of exports with its objects, which would not exist.
-/
import SvelteRender.Pkg15Components09Reqs

namespace SvelteRender.Pkg15Components09

open SvelteRender.Pkg15Components08 (Op Stmt Tmpl World)

/-- `q` is the page `p` without the root `k` and its nodes. See component.unmount.no-residue. -/
structure Without (k : Nat) (p q : Page) : Prop where
  roots : q.roots = p.roots.filter fun r => r.key != k
  kids : q.kids = fun t => (p.kids t).filter fun y => !y.of k

theorem Arg.root_about {k : Nat} {v : Arg} (h : v.root k = true) : v.about k = true := by
  cases v <;> simp_all [Arg.root, Arg.about]

theorem Arg.about_unique {k k' : Nat} {v : Arg} (h : v.about k = true) (h' : v.about k' = true) : k = k' := by
  cases v <;> simp_all [Arg.about]

/-- Whether another root is mounted does not depend on the events of the root `k`. -/
theorem isMounted_without {k k' : Nat} (hk : k' ≠ k) (es : List Event) :
    isMounted k' (es.filter fun e => !e.about k) = isMounted k' es := by
  unfold isMounted
  generalize false = b
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    cases ha : e.about k with
    | false => rw [List.filter_cons_of_pos (by simp [ha]), List.foldl_cons, List.foldl_cons, ih]
    | true =>
      rw [List.filter_cons_of_neg (by simp [ha]), List.foldl_cons, ih]
      congr 1
      cases e with
      | mount k0 t a ps ss c x =>
        have : k0 = k := by simpa [Event.about] using ha
        simp [this, Ne.symm hk]
      | hydrate k0 t ps ss c x =>
        have : k0 = k := by simpa [Event.about] using ha
        simp [this, Ne.symm hk]
      | unmount v o =>
        have : v.root k' = false := by
          cases hr : v.root k' with
          | false => rfl
          | true => exact absurd (Arg.about_unique (Arg.root_about hr) ha) hk
        simp [this]
      | _ => rfl

section
variable {dev : Bool} {limit : Nat} {k : Nat} {p q : Page}

theorem commit_without (h : Without k p q) (ms : List (Root × World)) :
    Without k (p.commit ms) (q.commit (ms.filter fun m => m.1.key != k)) := by
  constructor
  · show (ms.filter _).map _ = (ms.map _).filter _
    rw [List.filter_map]; rfl
  · funext t
    show moves (ms.filter _) q.kids t = (moves ms p.kids t).filter _
    rw [moves_without, h.kids]

theorem congr_without {p' q' : Page} (h : Without k p q) (h1 : p'.roots = p.roots) (h2 : p'.kids = p.kids) (h3 : q'.roots = q.roots)
    (h4 : q'.kids = q.kids) : Without k p' q' := ⟨by rw [h1, h3]; exact h.roots, by rw [h2, h4]; exact h.kids⟩

/-- The events of the root `k` change nothing else. -/
theorem only_about (hq : Core limit q) (h : Without k p q) (f : World → World) : Without k (p.only k f) q := by
  have h1 := commit_without h (p.roots.map fun r => (r, if r.key = k then f r.w else r.w))
  refine congr_without (p' := p.only k f) h1 rfl rfl ?_ ?_
  · show q.roots = (List.filter _ (List.map _ _)).map _
    rw [List.filter_map, List.map_map]
    show q.roots = (p.roots.filter fun r => r.key != k).map _
    rw [← h.roots]
    refine (List.map_id q.roots).symm.trans (List.map_congr_left fun r hr => ?_)
    rw [h.roots] at hr
    have : r.key ≠ k := by simpa using (List.mem_filter.mp hr).2
    simp [this]
  · refine (moves_same _ _ (fun m hm => ?_) fun m hm => ?_).symm
    · obtain ⟨h2, h3⟩ := List.mem_filter.mp hm
      obtain ⟨r, h4, rfl⟩ := List.mem_map.mp h2
      exact hq.mem r (by rw [h.roots]; exact List.mem_filter.mpr ⟨h4, h3⟩)
    · obtain ⟨h2, h3⟩ := List.mem_filter.mp hm
      obtain ⟨r, h4, rfl⟩ := List.mem_map.mp h2
      have : r.key ≠ k := by simpa using h3
      simp [this]

/-- The events of another root change it in the same way. -/
theorem only_other (h : Without k p q) (k' : Nat) (f : World → World) : Without k (p.only k' f) (q.only k' f) := by
  have h1 := commit_without h (p.roots.map fun r => (r, if r.key = k' then f r.w else r.w))
  refine congr_without (p' := p.only k' f) h1 rfl rfl ?_ ?_
  · rw [List.filter_map]
    show _ = (q.commit ((p.roots.filter fun r => r.key != k).map _)).roots
    rw [← h.roots]; rfl
  · rw [List.filter_map]
    show _ = (q.commit ((p.roots.filter fun r => r.key != k).map _)).kids
    rw [← h.roots]; rfl

theorem obj_exports (h : Core limit p) (v : Arg) (k' n : Nat) (names : Names) : p.obj v = some (Obj.exports k' n names) ↔
    (v = .inst k' n ∨ v = .ret k' ∧ n = 0) ∧ ∃ r ∈ p.roots, r.key = k' ∧ objOf r r.w n = some (Obj.exports k' n names) := by
  have back : ∀ {i : Nat}, p.heap[i]? = some (Obj.exports k' n names) → ∃ r ∈ p.roots, r.key = k' ∧ objOf r r.w n = some (Obj.exports k' n names) := by
    intro i hi
    obtain ⟨r, h1, h2⟩ := h.made k' n names (List.mem_of_getElem? hi)
    refine ⟨r, h1, h2, ?_⟩
    have : Obj.exports k' n names ∈ p.heap.filter (Obj.is r.key n) :=
      List.mem_filter.mpr ⟨List.mem_of_getElem? hi, by simp [Obj.is, h2]⟩
    rw [h.objs r h1 n] at this
    simpa using this
  constructor
  · intro ho
    unfold Page.obj at ho
    cases hr : p.ref v with
    | none => simp [hr] at ho
    | some i =>
      simp only [hr, Option.bind_some] at ho
      refine ⟨?_, back ho⟩
      cases v with
      | prim => simp [Page.ref] at hr
      | plain j => rw [h.plain j i hr] at ho; cases ho
      | inst k0 n0 =>
        obtain ⟨hl, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hr
        rw [List.getElem?_eq_getElem hl] at ho
        injection ho with ho
        rw [ho] at h2
        simp only [Obj.is, Bool.and_eq_true, beq_iff_eq] at h2
        rw [h2.1, h2.2]; exact .inl rfl
      | ret k0 =>
        have hk : ∃ r ∈ p.roots, r.key = k0 := by
          cases hc : p.roots.any (·.key == k0) with
          | true => obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp hc; exact ⟨r, h1, by simpa using h2⟩
          | false =>
            have := h.noRet k0 (by simpa using hc)
            simp only [Page.ref] at hr; rw [this] at hr; cases hr
        obtain ⟨r, h1, rfl⟩ := hk
        obtain ⟨j, h2, h3⟩ := h.rets r h1
        simp only [Page.ref] at hr
        rw [h2] at hr; injection hr with hr; subst hr
        rw [ho] at h3; injection h3 with h3; injection h3 with h4 h5
        exact .inr ⟨by rw [h4], h5⟩
  · rintro ⟨hv, r, hr, rfl, ho⟩
    rcases hv with rfl | ⟨rfl, rfl⟩
    · obtain ⟨i, h1, h2, _⟩ := h.object hr ho
      simp [Page.obj, h1, h2]
    · obtain ⟨i, h1, h2⟩ := h.rets r hr
      have h3 : p.ref (.ret r.key) = some i := h1
      rw [h.root_obj hr] at ho
      rw [Page.obj, h3, Option.bind_some, h2]; exact ho

theorem filter_adopt {f : Nd → Bool} (hf : ∀ y, y.isSrv = true → f y = true) {L : List Nd} (hL : ∀ y ∈ L, f y = true) :
    ∀ c : List Nd, (adopt L c).filter f = adopt L (c.filter f)
  | [] => rfl
  | y :: ys => by
    have ih := filter_adopt hf hL ys
    by_cases hy : y.isSrv = true
    · simp [adopt, hy, hf y hy, List.filter_eq_self.mpr hL]
    · cases hfy : f y <;> simp [adopt, hy, hfy, ih]

theorem start_without (h : Without k p q) {k' t : Nat} (hk : k' ≠ k) {tail : Bool} {ps : List Nat} {ss : List Stmt} {b : List Tmpl}
    {x : Exports} {g g' : List Nd → List Nd}
    (hg : ∀ L : List Nd, (∀ y ∈ L, y.content k' = true) → (g L).filter (fun y => !y.of k) = g' L) :
    Without k (p.start k' t tail ps ss b x g) (q.start k' t tail ps ss b x g') := by
  constructor
  · show q.roots ++ _ = (p.roots ++ _).filter _
    rw [h.roots, List.filter_append]; simp [hk]
  · funext t'
    simp only [Page.start, h.kids]
    split
    · exact (hg _ (layTrees_content _ _ _)).symm
    · rfl

theorem other_of {k' : Nat} (hk : k' ≠ k) {y : Nd} (hy : y.of k' = true) : (!y.of k) = true := by
  cases h : y.of k with
  | false => rfl
  | true => exact absurd (Nd.of_unique hy h) hk

/-- One event, on the page with the root `k` and on the page without it. -/
theorem step_without {es es' : List Event} {p' : Page} (hp : Core limit p) (mp : Mtd es p) (hq : Core limit q) (mq : Mtd es' q)
    (hm : ∀ k', k' ≠ k → isMounted k' es' = isMounted k' es) (h : Without k p q) {e : Event}
    (h1 : e.about k = false → e.near k = false) (h2 : e.hydrates k = false) (hs : step dev limit p e = some p') :
    if e.about k then Without k p' q else ∃ q', step dev limit q e = some q' ∧ Without k p' q' := by
  have hmem : ∀ {t y}, y.of k = false → ((q.kids t).contains y = (p.kids t).contains y) := by
    intro t y hy
    rw [h.kids, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
    simp [hy]
  have hkeys : ∀ {k'}, (p.roots.all fun r => r.key != k') = true → (q.roots.all fun r => r.key != k') = true := by
    intro k' hk
    rw [List.all_eq_true] at hk ⊢
    intro r hr; rw [h.roots] at hr; exact hk r (List.mem_filter.mp hr).1
  cases e with
  | put t x b =>
    have hb : b.any (Nd.of k) = false := h1 rfl
    show ∃ q', _
    simp only [step] at hs ⊢
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      simp only [Bool.and_eq_true] at hc
      have hx : x.of k = false := by cases hx : x.of k with
        | false => rfl
        | true => rw [Nd.of_foreign hx] at hc; simp at hc
      have hb' : b.all (q.kids t).contains = true := by
        cases b with
        | none => rfl
        | some b => simp only [Option.any_some, Option.all_some] at hb hc ⊢; rw [hmem hb]; exact hc.2
      rw [ite_eq_left (by rw [hmem hx, hb']; simpa using hc.1)]
      refine ⟨_, rfl, h.roots, ?_⟩
      funext t'
      dsimp only
      rw [h.kids]
      split
      · cases b with
        | none => simp [hx]
        | some b =>
          simp only [Option.any_some] at hb
          exact (filter_insertBefore_in (by simp [hx]) (by simp [hb]) _).symm
      · rfl
    · cases hs
  | take t x =>
    show ∃ q', _
    simp only [step] at hs ⊢
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      rw [ite_eq_left hc]
      refine ⟨_, rfl, h.roots, ?_⟩
      funext t'
      dsimp only
      rw [h.kids]
      split
      · rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun y _ => Bool.and_comm ..
      · rfl
    · cases hs
  | mount k' t a ps ss b x =>
    obtain ⟨f1, f2, rfl⟩ := step_mount hs
    by_cases hk : k' = k
    · subst hk
      rw [ite_eq_left (by simp [Event.about])]
      constructor
      · show q.roots = (p.roots ++ _).filter _
        rw [List.filter_append, h.roots]; simp
      · funext t'
        rw [h.kids]
        simp only [Page.start]
        split
        · rename_i ht; subst ht
          have hL := layTrees_content k' [.comp ps ss b] (Pkg15Components08.mount {} ps ss b).roots
          cases a with
          | none =>
            simp only [mountAt]
            rw [filter_insertAll_out _ _ fun y hy => by simp [Nd.content_of (hL y hy)]]
            simp [Nd.of]
          | some a =>
            simp only [mountAt]
            rw [filter_insertAll_out _ _ fun y hy => by simp [Nd.content_of (hL y hy)]]
        · rfl
    · have ha : (Event.mount k' t a ps ss b x).about k = false := by simpa [Event.about] using hk
      have hn : a.any (Nd.of k) = false := h1 ha
      rw [ite_eq_right (by simp [ha])]
      simp only [step]
      have hka : (p.roots.all fun r => r.key != k') = true := by simpa using f1
      have hb' : a.all (q.kids t).contains = true := by
        cases a with
        | none => rfl
        | some a =>
          simp only [Option.any_some, Option.all_some] at hn ⊢
          rw [hmem hn, List.contains_iff_mem]; exact f2 a rfl
      rw [ite_eq_left (by rw [hkeys hka, hb']; rfl)]
      refine ⟨_, rfl, start_without h hk fun L hL => ?_⟩
      have hL' : ∀ y ∈ L, (!y.of k) = true := fun y hy => other_of hk (Nd.content_of (hL y hy))
      rw [h.kids]
      cases a with
      | none =>
        simp only [mountAt]
        rw [filter_insertAll_in (other_of hk (by simp [Nd.of])) _ _ hL', List.filter_append]
        simp [Nd.of, hk]
      | some a =>
        simp only [Option.any_some] at hn
        simp only [mountAt]
        exact filter_insertAll_in (by simp [hn]) _ _ hL'
  | hydrate k' t ps ss b x =>
    have hk : k' ≠ k := by simpa [Event.hydrates] using h2
    rw [ite_eq_right (by simpa [Event.about] using hk)]
    simp only [step] at hs ⊢
    split at hs
    · rename_i hc
      injection hs with hs; subst hs
      simp only [Bool.and_eq_true] at hc
      have hf : ∀ y : Nd, y.isSrv = true → (!y.of k) = true := by intro y hy; cases y <;> simp_all [Nd.isSrv, Nd.of]
      have hsrv : (q.kids t).any Nd.isSrv = true := by
        obtain ⟨y, h3, h4⟩ := List.any_eq_true.mp hc.2
        rw [h.kids]
        exact List.any_eq_true.mpr ⟨y, List.mem_filter.mpr ⟨h3, hf y h4⟩, h4⟩
      rw [ite_eq_left (by rw [hkeys hc.1, hsrv]; rfl)]
      refine ⟨_, rfl, start_without h hk fun L hL => ?_⟩
      rw [h.kids]
      refine filter_adopt hf (fun y hy => ?_) _
      rcases List.mem_append.mp hy with hy | hy
      · exact other_of hk (Nd.content_of (hL y hy))
      · simp only [List.mem_singleton] at hy; subst hy; exact other_of hk (by simp [Nd.of])
    · cases hs
  | plain i =>
    injection hs with hs; subst hs
    exact ⟨_, rfl, h.roots, h.kids⟩
  | unmount v o =>
    injection hs with hs
    cases ha : v.about k with
    | true =>
      rw [ite_eq_left (by exact ha)]
      cases hh : p.hit v with
      | none => simp only [Page.unmount, hh] at hs; subst hs; exact ⟨h.roots, h.kids⟩
      | some k' =>
        have := Arg.about_unique (Arg.root_about ((hit_iff hp mp v k').mp hh).1) ha
        subst this
        simp only [Page.unmount, hh] at hs; subst hs
        exact congr_without (only_about hq h fun w => Pkg15Components08.unmount w 0 o) rfl rfl rfl rfl
    | false =>
      rw [ite_eq_right (by simp only [Event.about, ha]; simp)]
      have hh : q.hit v = p.hit v := by
        refine Option.ext fun k' => ?_
        rw [hit_iff hq mq, hit_iff hp mp]
        by_cases hk : k' = k
        · subst hk
          have : v.root k' = false := by
            cases hr : v.root k' with
            | false => rfl
            | true => rw [Arg.root_about hr] at ha; cases ha
          simp [this]
        · rw [hm k' hk]
      refine ⟨_, rfl, ?_⟩
      cases hh' : p.hit v with
      | none =>
        rw [hh'] at hh
        simp only [Page.unmount, hh'] at hs; subst hs
        simp only [Page.unmount, hh]; exact ⟨h.roots, h.kids⟩
      | some k' =>
        rw [hh'] at hh
        simp only [Page.unmount, hh'] at hs; subst hs
        simp only [Page.unmount, hh]
        exact congr_without (only_other h k' fun w => Pkg15Components08.unmount w 0 o) rfl rfl rfl rfl
  | call v name =>
    simp only [step, Page.call] at hs
    split at hs
    · rename_i k' n names ho
      obtain ⟨hv, r, hr, hrk, hro⟩ := (obj_exports hp v k' n names).mp ho
      cases ha : v.about k with
      | true =>
        have hkk : k' = k := by
          rcases hv with rfl | ⟨rfl, _⟩ <;> simpa [Arg.about] using ha
        subst hkk
        rw [ite_eq_left (by exact ha)]
        split at hs
        · injection hs with hs; subst hs; exact ⟨h.roots, h.kids⟩
        · injection hs with hs; subst hs; exact only_about hq h _
        · cases hs
      | false =>
        have hkk : k' ≠ k := by
          rintro rfl
          rcases hv with rfl | ⟨rfl, _⟩ <;> simp [Arg.about] at ha
        rw [ite_eq_right (by simp only [Event.about, ha]; simp)]
        have ho' : q.obj v = some (.exports k' n names) := (obj_exports hq v k' n names).mpr
          ⟨hv, r, by rw [h.roots]; exact List.mem_filter.mpr ⟨hr, by rw [hrk]; simpa using hkk⟩, hrk, hro⟩
        split at hs
        · rename_i c hn
          injection hs with hs; subst hs
          exact ⟨{ q with log := q.log ++ [.got c] }, by simp only [step, Page.call, ho', hn], h.roots, h.kids⟩
        · rename_i hn
          injection hs with hs; subst hs
          exact ⟨_, by simp only [step, Page.call, ho', hn], only_other h k' _⟩
        · cases hs
    · cases hs
  | flush =>
    show ∃ q', _
    obtain ⟨l, out, hb, rfl, h3⟩ := flush_eq hs
    have hpos : 0 < limit := by
      cases limit with
      | zero => simp [batches] at hb
      | succ n => omega
    have hroot : (q.roots.map fun r => (r, Pkg15Components08.flush limit r.w)) =
        (l.filter fun x => x.1.key != k).map fun x => (x.1, some x.2.1) := by
      have := congrArg (List.filter fun x => x.1.key != k) h3
      rw [List.filter_map, List.filter_map] at this
      rw [h.roots]; exact this
    have hends : ∀ x ∈ q.roots.map (fun r => (r, r.w, false)), (ends limit x).isSome = true := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have : (r, Pkg15Components08.flush limit r.w) ∈ q.roots.map fun r => (r, Pkg15Components08.flush limit r.w) := List.mem_map_of_mem hr
      rw [hroot] at this
      obtain ⟨y, _, hy⟩ := List.mem_map.mp this
      simp only [Prod.mk.injEq] at hy
      simp [ends, ← hy.2]
    obtain ⟨l', out', hb'⟩ := batches_some limit _ q.log hpos hends
    have hs' : step dev limit q .flush = some { q.commit (l'.map fun x => (x.1, x.2.1)) with log := out' } := by
      simp only [step, Page.flush, hb']
    obtain ⟨l2, out2, hb2, _, h4⟩ := flush_eq (p := q) hs'
    rw [hb'] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    have heq : (l'.map fun x => (x.1, x.2.1)) = (l.map fun x => (x.1, x.2.1)).filter fun m => m.1.key != k := by
      rw [h4] at hroot
      have := congrArg (List.map fun x : Root × Option World => (x.1, x.2.getD {})) hroot
      rw [List.map_map, List.map_map] at this
      rw [List.filter_map]; exact this
    refine ⟨_, hs', ?_⟩
    rw [heq]
    exact congr_without (commit_without h _) rfl rfl rfl rfl
  | finish =>
    injection hs with hs; subst hs
    refine ⟨_, rfl, ?_⟩
    have h3 := commit_without h (p.roots.map fun r => (r, r.w.pass .finish))
    rw [List.filter_map] at h3
    have h4 : (p.roots.filter ((fun m : Root × World => m.1.key != k) ∘ fun r => (r, r.w.pass .finish))) = q.roots := h.roots.symm
    rw [h4] at h3
    exact congr_without h3 rfl rfl rfl rfl

theorem run_without {es : List Event} (hn : ∀ e ∈ es, e.about k = false → e.near k = false) (hh : ∀ e ∈ es, e.hydrates k = false) :
    ∀ {es0 : List Event} {p q p' : Page}, Core limit p → Mtd es0 p → Core limit q → Mtd (es0.filter fun e => !e.about k) q →
      Without k p q → run dev limit es p = some p' →
      ∃ q', run dev limit (es.filter fun e => !e.about k) q = some q' ∧ Without k p' q' := by
  induction es with
  | nil =>
    intro es0 p q p' _ _ _ _ h hr
    simp only [run, Option.some.injEq] at hr; subst hr
    exact ⟨q, rfl, h⟩
  | cons e es ih =>
    intro es0 p q p' hp mp hq mq h hr
    replace ih := @ih (fun e he => hn e (List.mem_cons_of_mem _ he)) (fun e he => hh e (List.mem_cons_of_mem _ he))
    simp only [run] at hr
    cases hs : step dev limit p e with
    | none => simp [hs] at hr
    | some p1 =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨hp1, mp1⟩ := step_ok hp mp hs
      have h1 := step_without hp mp hq mq (fun k' hk => isMounted_without hk es0) h (hn e (List.mem_cons_self ..))
        (hh e (List.mem_cons_self ..)) hs
      cases ha : e.about k with
      | true =>
        rw [ite_eq_left ha] at h1
        rw [List.filter_cons_of_neg (by simp [ha])]
        exact ih hp1 mp1 hq (by rw [List.filter_append, List.filter_cons_of_neg (by simp [ha])]; simpa using mq) h1 hr
      | false =>
        rw [ite_eq_right (by simp [ha])] at h1
        obtain ⟨q1, h2, h3⟩ := h1
        obtain ⟨hq1, mq1⟩ := step_ok hq mq h2
        rw [List.filter_cons_of_pos (by simp [ha])]
        simp only [run, h2, Option.bind_some]
        exact ih hp1 mp1 hq1 (by rw [List.filter_append, List.filter_cons_of_pos (by simp [ha])]; simpa using mq1) h3 hr

end

/-- **component.unmount.no-residue**: take any sequence of events with a root `k` whose content has been removed at the end, by
    `unmount` without `outro` or by the end of its outro. The same sequence without the call of `mount` for `k`
    (and without the uses of its objects) is possible too, and gives every target exactly the same child
    nodes in the same order: the auxiliary nodes and the anchors of blocks are gone, whatever happened to the
    content before (updates of its blocks, flushes, other roots mounted, updated and unmounted in the same
    target, before a node of the page or at the end).
    The other events must not name a node of `k` as an anchor (`near`), which they could not do without the
    root; and `k` is a root of `mount`, since `hydrate` adopts nodes that were in the target before. -/
theorem no_residue {dev : Bool} {limit : Nat} {es : List Event} {p : Page} (h : run dev limit es {} = some p) (k : Nat)
    (hn : ∀ e ∈ es, e.about k = false → e.near k = false) (hh : ∀ e ∈ es, e.hydrates k = false)
    (hgone : ∀ r ∈ p.roots, r.key = k → r.w.roots = []) :
    ∃ q, run dev limit (es.filter fun e => !e.about k) {} = some q ∧ q.kids = p.kids := by
  have m0 : Mtd [] ({} : Page) := ⟨by simp, by simp [isMounted], by simp⟩
  obtain ⟨q, h1, h2⟩ := run_without hn hh (es0 := []) (empty_core limit) m0 (empty_core limit) m0 ⟨rfl, rfl⟩ h
  refine ⟨q, h1, ?_⟩
  rw [h2.kids]
  funext t
  rw [List.filter_eq_self]
  intro y hy
  cases hyk : y.of k with
  | false => rfl
  | true =>
    have hc := (reached h).1
    obtain ⟨r, hr, hrk⟩ := hc.known t y k hy hyk
    have := (hc.mem r hr t y (by rw [hrk]; exact hyk)).mp hy
    rw [nodes_nil (hgone r hr hrk)] at this
    simp at this

/-- **component.unmount.no-residue**, for every root, also one of `hydrate`, and whatever the anchors of the other events are: when
    the content of the root has been removed, no target has a node that belongs to it, neither a node of an instance
    nor the anchor of a block nor the auxiliary node of `mount`. -/
theorem gone_clean {dev : Bool} {limit : Nat} {es : List Event} {p : Page} (h : run dev limit es {} = some p) {r : Root}
    (hr : r ∈ p.roots) (hgone : r.w.roots = []) (t : Nat) : ∀ y ∈ p.kids t, y.of r.key = false := by
  intro y hy
  cases hyk : y.of r.key with
  | false => rfl
  | true =>
    have := ((reached h).1.mem r hr t y hyk).mp hy
    rw [nodes_nil hgone] at this
    simp at this

/-- **component.unmount.no-residue**, directly after `unmount` without `outro` of a mounted root. -/
theorem unmount_no_residue {dev : Bool} {limit : Nat} {es : List Event} {p : Page} (h : run dev limit es {} = some p) {k : Nat}
    {v : Arg} (hv : v.root k = true) (hk : isMounted k es = true)
    (hn : ∀ e ∈ es, e.about k = false → e.near k = false) (hh : ∀ e ∈ es, e.hydrates k = false) :
    ∃ p' q, step dev limit p (.unmount v false) = some p' ∧
      run dev limit (es.filter fun e => !e.about k) {} = some q ∧ p'.kids = q.kids := by
  obtain ⟨p', hs, _⟩ := unmount_destroys h hv hk
  have hr : run dev limit (es ++ [.unmount v false]) {} = some p' := by
    have : ∀ (es : List Event) (p0 : Page), run dev limit es p0 = some p → run dev limit (es ++ [.unmount v false]) p0 = some p' := by
      intro es
      induction es with
      | nil => intro p0 h; simp only [run, Option.some.injEq] at h; subst h; simp only [List.nil_append, run, hs]; rfl
      | cons e es ih =>
        intro p0 h
        simp only [List.cons_append, run] at h ⊢
        cases hx : step dev limit p0 e with
        | none => simp [hx] at h
        | some p1 => simp only [hx, Option.bind_some] at h ⊢; exact ih p1 h
    exact this es {} h
  obtain ⟨_, r, hr0, hrk, _, huniq, _, _, hp, _⟩ := unmount_page h hv hk hs
  obtain ⟨q, h1, h2⟩ := no_residue hr k
    (fun e he ha => by
      rcases List.mem_append.mp he with he | he
      · exact hn e he ha
      · simp only [List.mem_singleton] at he; subst he; rfl)
    (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hh e he
      · simp only [List.mem_singleton] at he; subst he; rfl)
    (fun r' h3 h4 => by rw [huniq r' h3 h4]; exact unmount_gone hp)
  refine ⟨p', q, hs, ?_, h2.symm⟩
  rw [List.filter_append, List.filter_cons_of_neg (by simpa [Event.about] using Arg.root_about hv)] at h1
  simpa using h1

end SvelteRender.Pkg15Components09
