/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": mounts and updates (`mount_ok`, `show_ok`),
  and the requirements of sec-renderer-crossings and sec-custom-renderer-snippets, as theorems about the runs
  of the command `elements-pkg-22-custom-renderers-06`.
-/
import SvelteElements.Pkg22CustomRenderers06Facts

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false

/-! ## Mounts -/

/-- **What `mount` does** (sec-custom-renderer-mount), for a target with the children `K` in the store of the
    renderer `r` of the mount: the content `L` of the component is at the end of the target, before a marker; no
    other node changed, in any store; the exception of the content is the exception of `mount`, and then nothing of
    the content is in the target; the renderer that was current is current again. -/
theorem mount_ok (P : Prog) (n : Nat) (r : Rd) (c : String) (props : List (String × Val)) (target : Nat) (w : World)
    (hw : w.WF) {kt : Kind Unit} {K : List Nat} {pp : Option Nat} (ht : w.st r target = some ⟨kt, K, pp⟩)
    (htn : target < w.next) (hK : ∀ x ∈ K, x < w.next)
    (hm : ∀ m, (mount P n r c props target w).2 ≠ some (.model m)) :
    ∃ C ts L, P.comp c = some C ∧ Sem P r (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) ts (mount P n r c props target w).2 ∧
      LogE w (mount P n r c props target w).1 (traceL ts) ∧
      (mount P n r c props target w).1.cur = w.cur ∧ (mount P n r c props target w).1.WF ∧
      (mount P n r c props target w).1.st r target = some ⟨kt, K ++ L ++ [w.next], pp⟩ ∧
      (∀ q m, m < w.next → ¬(q = r ∧ m = target) → (mount P n r c props target w).1.st q m = w.st q m) ∧
      ((mount P n r c props target w).2 = none →
        showL (mount P n r c props target w).1.st (mount P n r c props target w).1.reg w.next
          (mount P n r c props target w).1.next r ts L) ∧
      ((mount P n r c props target w).2 ≠ none → L = []) := by
  unfold mount at hm ⊢
  cases hC : P.comp c with
  | none => simp only [hC] at hm; exact absurd rfl (hm _)
  | some C =>
    simp only [hC] at hm ⊢
    obtain ⟨a1, n1, b1, z1, f1⟩ := end_at (w := { w with cur := r }) (fun q m => hw q m) (b := target) (K := K) ht htn hK cm
    have n1 : ((({ w with cur := r } : World).new cm).app target w.next).next = w.next + 1 := n1
    have a1 : At ((({ w with cur := r } : World).new cm).app target w.next) target w.next K [] := a1
    have b1 : ((({ w with cur := r } : World).new cm).app target w.next).st r target = some ⟨kt, K ++ [w.next], pp⟩ := b1
    have f1 : ∀ q m, m < w.next → ¬(q = r ∧ m = target) → ((({ w with cur := r } : World).new cm).app target w.next).st q m = w.st q m := f1
    generalize hw1 : (({ w with cur := r } : World).new cm).app target w.next = w1 at a1 n1 b1 f1 hm ⊢
    have hl1 : w1.log = w.log := by rw [← hw1]; rfl
    have hl2 : w1.calls = w.calls := by rw [← hw1]; rfl
    have hl3 : w1.cur = r := by rw [← hw1]; rfl
    have ok := run_ok P n [] (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) w.next w1 _ _ _ a1
    generalize run P n [] (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) w.next w1 = res at ok hm ⊢
    obtain ⟨w2, err⟩ := res
    cases err with
    | none =>
      dsimp only at hm ok ⊢
      obtain ⟨ts, L, d⟩ := ok hm
      have hle := d.geo.grow.le
      have hs := d.sem
      have hk := d.geo.grow.kids kt pp (by rw [hl3]; exact b1)
      have hsh := d.geo.shows rfl
      have hfr := d.geo.grow.frame
      rw [hl3] at hs hk hsh hfr
      refine ⟨C, ts, L, rfl, hs, (d.log.left (v := w) hl1.symm hl2.symm).right rfl rfl, rfl, d.geo.grow.wf, hk, ?_, ?_, fun h => absurd rfl h⟩
      · intro q m hq hne
        exact (hfr q m (by omega) hne).trans (f1 q m hq hne)
      · intro _
        exact showL_mono (by omega) (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ h => h) _ _ _ hsh
    | some e =>
      dsimp only at hm ok ⊢
      obtain ⟨ts, L, d⟩ := ok hm
      have hle := d.geo.grow.le
      have hs := d.sem
      have hk := d.geo.grow.kids kt pp (by rw [hl3]; exact b1)
      have hnew := d.geo.grow.new
      have hfr := d.geo.grow.frame
      have hnd := d.geo.grow.nodup
      have hwf := d.geo.grow.wf
      rw [hl3] at hs hk hfr hnew
      have hX : ((({ w2 with cur := r, pend := w.pend } : World).kids target).drop
          (({ w with cur := r } : World).kids target).length).takeWhile (· != w.next) = L := by
        have e1 : ({ w2 with cur := r, pend := w.pend } : World).kids target = K ++ (L ++ [w.next]) := by
          show ((w2.st r target).map _).getD [] = _
          rw [hk]; simp
        have e2 : ({ w with cur := r } : World).kids target = K := by
          show ((w.st r target).map _).getD [] = _
          rw [ht]; rfl
        rw [e1, e2, List.drop_left, List.takeWhile_append_of_pos]
        · simp
        · intro x hx
          have := (hnew x hx).1
          simp only [bne_iff_ne, ne_eq]; omega
      rw [hX]
      obtain ⟨i1, _, i3, _, i5, i6, _, i8⟩ := drop_st (p := target) (pre := K) (rest := [w.next]) (kp := kt) (pp := pp) r L
        { w2 with cur := r, pend := w.pend } rfl (by show w2.st r target = _; rw [hk]; simp) (fun x hx => by
          obtain ⟨h1, _, h3⟩ := hnew x hx
          exact ⟨by omega, fun hm => by have := hK x hm; omega, h3⟩) hnd
      have i3 : (({ w2 with cur := r, pend := w.pend } : World).drop L).next = w2.next := i3
      refine ⟨C, ts, [], rfl, hs, (d.log.left (v := w) hl1.symm hl2.symm).right i5 i6, rfl, ?_, ?_, ?_, fun h => (by cases h), fun _ => rfl⟩
      · intro q m hm'
        have hm' : w2.next ≤ m := by
          have : (({ w2 with cur := r, pend := w.pend } : World).drop L).next ≤ m := hm'
          omega
        refine (i8 q m ?_).trans (hwf q m hm')
        exact .inr ⟨fun hx => by have := (hnew m hx).2.1; omega, by omega⟩
      · rw [List.append_nil]; exact i1
      · intro q m hq hne
        refine (i8 q m ?_).trans ((hfr q m (by omega) hne).trans (f1 q m hq hne))
        by_cases hr : q = r
        · exact .inr ⟨fun hx => by have := (hnew m hx).1; omega, fun e => hne ⟨hr, e⟩⟩
        · exact .inl hr

/-! ## Updates -/

theorem split_at {a : Nat} : ∀ {l : List Nat}, a ∈ l → ∃ post, l = l.takeWhile (· != a) ++ a :: post
  | x :: xs, h => by
    by_cases hx : x = a
    · subst hx; exact ⟨xs, by simp⟩
    · obtain ⟨post, e⟩ := split_at (l := xs) ((List.mem_cons.mp h).resolve_left (Ne.symm hx))
      refine ⟨post, ?_⟩
      rw [List.takeWhile_cons, ite_eq_left (by simpa using hx), List.cons_append, ← e]

theorem takeWhile_ne {a x : Nat} : ∀ {l : List Nat}, x ∈ l.takeWhile (· != a) → x ≠ a
  | y :: ys, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp h with rfl | h
      · simpa using hy
      · exact takeWhile_ne h
    · cases h

theorem kids_some {w : World} {p : Nat} (h : w.kids p ≠ []) : ∃ k pp, w.st w.cur p = some ⟨k, w.kids p, pp⟩ := by
  unfold World.kids at h ⊢
  cases e : w.st w.cur p with
  | none => rw [e] at h; exact absurd rfl h
  | some r => exact ⟨r.kind, r.parent, rfl⟩

theorem parent_some {st : S} {a p : Nat} (h : (st a).bind (·.parent) = some p) : ∃ k ks, st a = some ⟨k, ks, some p⟩ := by
  cases e : st a with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    obtain ⟨k, ks, q⟩ := r
    exact ⟨k, ks, by simp only [Option.bind_some] at h; rw [h]⟩

/-- A marker that `placed` accepts is an anchor. -/
theorem placed_at {w : World} (hw : w.WF) {a : Nat} (h : w.placed a = true) :
    ∃ p pre post, At w p a pre post ∧ w.kids p = pre ++ a :: post := by
  unfold World.placed at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_decide_eq_true h
  obtain ⟨post, e⟩ := split_at h2
  obtain ⟨k, pp, e'⟩ := kids_some (w := w) (p := w.parent a) (fun e => by rw [e] at h2; cases h2)
  exact ⟨_, _, post, ⟨hw, parent_some h1, ⟨k, pp, by rw [← e]; exact e'⟩, h4, h5, h3, fun x hx => ⟨h6 x hx, takeWhile_ne hx⟩⟩, e⟩

/-- **The content of a boundary is removed**: of the children of the parent of its markers only those between
    the markers are gone, and no other node changes. -/
theorem bounded_cut {w : World} (hw : w.WF) {h : H} (hb : w.bounded h = true) :
    ∃ p pre X post, ({ w with cur := h.rd } : World).kids p = pre ++ h.s :: (X ++ h.m :: post) ∧
      At (w.cut h) p h.m (pre ++ [h.s]) post ∧ LogE w (w.cut h) [] ∧
      (∀ r n, ¬(r = h.rd ∧ (n ∈ X ∨ n = p)) → (w.cut h).st r n = w.st r n) := by
  unfold World.bounded at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := of_decide_eq_true hb
  let w1 : World := { w with cur := h.rd, pend := w.pend.filter fun q => !(q.hs.any (·.m == h.m)) }
  let p := w1.parent h.m
  let pre := (w1.kids p).takeWhile (· != h.s)
  let X := between h.s h.m (w1.kids p)
  let post := ((w1.kids p).dropWhile (· != h.m)).drop 1
  have h2 : w1.kids p = pre ++ h.s :: (X ++ h.m :: post) := h2
  obtain ⟨kp, pp, ep⟩ := kids_some (w := w1) (p := p) (by rw [h2]; simp)
  rw [h2] at ep
  obtain ⟨km, ksm, em⟩ := parent_some h1
  have hcut : w.cut h = w1.drop X := rfl
  obtain ⟨i1, i2, i3, _, i5, i6, _, i8⟩ := drop_st (p := p) (pre := pre ++ [h.s]) (rest := h.m :: post) (kp := kp)
    (pp := pp) h.rd X w1 rfl (ep.trans (by simp)) (fun x hx => by
      obtain ⟨g1, g2, g3, g4⟩ := h12 x hx
      exact ⟨g1, fun hm => (List.mem_append.mp hm).elim g2 (fun hm => g3 (List.mem_singleton.mp hm)), parent_some g4⟩) h10
  rw [← hcut] at i1 i2 i3 i5 i6 i8
  have hnx : (w.cut h).next = w.next := i3
  refine ⟨p, pre, X, post, h2, ⟨?_, ⟨km, ksm, ?_⟩, ⟨kp, pp, ?_⟩, by rw [hnx]; exact h4, by rw [hnx]; exact h5, h3, ?_⟩, LogE.refl i5 i6, ?_⟩
  · intro r n hn
    rw [hnx] at hn
    have hp : p < w.next := h4
    rw [i8 r n (by
      by_cases hr : r = h.rd
      · refine .inr ⟨fun hm => ?_, by omega⟩
        obtain ⟨_, _, e⟩ := parent_some (h12 n hm).2.2.2
        have := hw h.rd n hn
        have e : w.st h.rd n = _ := e
        rw [this] at e; cases e
      · exact .inl hr)]
    exact hw r n hn
  · rw [i2, i8 h.rd h.m (.inr ⟨h9, Ne.symm h3⟩)]; exact em
  · rw [i2, i1]
  · intro x hx
    rw [hnx]
    rcases List.mem_append.mp hx with hx | hx
    · exact h11 x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ⟨h6, h7⟩
  · intro r n hn
    refine i8 r n ?_
    by_cases hr : r = h.rd
    · exact .inr ⟨fun hm => hn ⟨hr, .inl hm⟩, fun hm => hn ⟨hr, .inr hm⟩⟩
    · exact .inl hr

/-- **How the boundaries around a position handle an exception of an update** (sec-svelte-boundary), the
    nearest first: a boundary that has neither `onerror` nor a truthy `failed` passes it on, and nothing changes;
    one that has removes its content, calls `onerror` with the exception, and shows the `failed` snippet, if there
    is one, between its markers, in the renderer of the boundary; an exception of that snippet goes to the next
    boundary; without a boundary the exception leaves the update. -/
inductive Handled (P : Prog) : List H → Err → World → World → Option Err → Prop where
  | top (e : Err) (w : World) : Handled P [] e w w (some e)
  | pass (h : H) (hs : List H) (e : Err) (w w' : World) (r : Option Err) :
      able h.on h.failed = false → Handled P hs e w w' r → Handled P (h :: hs) e w w' r
  | here (h : H) (hs : List H) (e : Err) (w w' : World) (p : Nat) (pre X post L : List Nat) (ts : List XT) :
      able h.on h.failed = true → ({ w with cur := h.rd } : World).kids p = pre ++ h.s :: (X ++ h.m :: post) →
      At (w.take h e) p h.m (pre ++ [h.s]) post → (w.take h e).log = w.log ++ onEv h.on e →
      Done P (.value none h.failed) (w.take h e) w' p h.m (pre ++ [h.s]) post ts none L → Handled P (h :: hs) e w w' none
  | again (h : H) (hs : List H) (e e' : Err) (w w1 w' : World) (r : Option Err) (p : Nat) (pre X post L : List Nat)
      (ts : List XT) :
      able h.on h.failed = true → ({ w with cur := h.rd } : World).kids p = pre ++ h.s :: (X ++ h.m :: post) →
      At (w.take h e) p h.m (pre ++ [h.s]) post → (w.take h e).log = w.log ++ onEv h.on e →
      Done P (.value none h.failed) (w.take h e) w1 p h.m (pre ++ [h.s]) post ts (some e') L →
      Handled P hs e' w1 w' r → Handled P (h :: hs) e w w' r

theorem handle_ok (P : Prog) (n : Nat) : ∀ (hs : List H) (e : Err) (w : World), w.WF →
    (∀ m, (handle P n hs e w).2 ≠ some (.model m)) →
    Handled P hs e w (handle P n hs e w).1 (handle P n hs e w).2 ∧ (handle P n hs e w).1.WF
  | [], e, w, hw, _ => ⟨.top _ _, hw⟩
  | h :: hs, e, w, hw, hm => by
    unfold handle at hm ⊢
    split at hm
    · rename_i he
      cases e with
      | model m => exact absurd rfl (hm m)
      | _ => cases he
    · rename_i he
      rw [ite_eq_right he] at ⊢
      split at hm
      · rename_i hb
        rw [ite_eq_left hb]
        obtain ⟨p, pre, X, post, h1, h2, hl, _⟩ := bounded_cut hw hb
        have h2 := take_at h2 e
        have hl : (w.take h e).log = w.log ++ onEv h.on e := by simpa using (hl.trans (take_log w h e)).log
        cases hf : able h.on h.failed with
        | false =>
          simp only [recover_not hf] at hm ⊢
          obtain ⟨i1, i2⟩ := handle_ok P n hs e w hw hm
          exact ⟨.pass _ _ _ _ _ _ hf i1, i2⟩
        | true =>
          simp only [recover_able hf] at hm ⊢
          cases hr : (run P n hs (.value none h.failed) h.m (w.take h e)).2 with
          | none =>
            simp only [hr] at hm ⊢
            obtain ⟨ts, L, d⟩ := run_ok P n hs (.value none h.failed) _ _ _ _ _ h2 (fun m e => by rw [hr] at e; cases e)
            rw [hr] at d
            exact ⟨.here _ _ _ _ _ _ _ _ _ _ _ hf h1 h2 hl d, d.geo.grow.wf⟩
          | some e' =>
            simp only [hr] at hm ⊢
            have hne : ∀ m, e' ≠ .model m := by
              rintro m rfl
              cases hs with
              | nil => exact hm m rfl
              | cons h' hs' => simp only [handle, Err.isModel, ite_true] at hm; exact hm m rfl
            obtain ⟨ts, L, d⟩ := run_ok P n hs (.value none h.failed) _ _ _ _ _ h2
              (fun m e => by rw [hr] at e; cases e; exact hne m rfl)
            rw [hr] at d
            obtain ⟨i1, i2⟩ := handle_ok P n hs e' _ d.geo.grow.wf hm
            exact ⟨.again _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf h1 h2 hl d i1, i2⟩
      · exact absurd rfl (hm _)

/-- **What an update does** that shows an if block: its content is rendered before its marker `q.anchor`, in
    the renderer `q.rd` that is current in the block, whatever renderer was current outside; an exception goes to
    the boundaries around the block; afterwards the renderer is the one that was current before. -/
theorem show_ok (P : Prog) (n : Nat) (id : String) (w : World) (hw : w.WF)
    (hm : ∀ m, (show_ P n id w).2 ≠ some (.model m)) :
    ∃ q ∈ w.pend, q.id = id ∧ ∃ p pre post ts L w1 err,
      At { w with cur := q.rd, pend := w.pend.filter (·.id != id) } p q.anchor pre post ∧
      Done P (.frag q.env q.kids) { w with cur := q.rd, pend := w.pend.filter (·.id != id) } w1 p q.anchor pre post ts err L ∧
      (err = none → (show_ P n id w).2 = none ∧ (show_ P n id w).1 = { w1 with cur := w.cur }) ∧
      (∀ e, err = some e → ∃ w2, Handled P q.hs e w1 w2 (show_ P n id w).2 ∧ (show_ P n id w).1 = { w2 with cur := w.cur }) ∧
      (show_ P n id w).1.WF := by
  unfold show_ at hm ⊢
  cases hq : w.pend.find? (·.id == id) with
  | none => simp only [hq] at hm; exact absurd rfl (hm _)
  | some q =>
    simp only [hq] at hm ⊢
    split at hm
    · rename_i hp
      rw [ite_eq_left hp]
      obtain ⟨p, pre, post, h1, _⟩ := placed_at (w := { w with cur := q.rd, pend := w.pend.filter (·.id != id) }) hw hp
      refine ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, p, pre, post, ?_⟩
      cases hr : (run P n q.hs (.frag q.env q.kids) q.anchor { w with cur := q.rd, pend := w.pend.filter (·.id != id) }).2 with
      | none =>
        simp only [hr] at hm ⊢
        obtain ⟨ts, L, d⟩ := run_ok P n q.hs (.frag q.env q.kids) _ _ _ _ _ h1 (fun m e => by rw [hr] at e; cases e)
        rw [hr] at d
        exact ⟨ts, L, _, none, h1, d, fun _ => ⟨trivial, rfl⟩, fun e he => (by cases he), d.geo.grow.wf⟩
      | some e =>
        simp only [hr] at hm ⊢
        have hne : ∀ m, e ≠ .model m := by
          rintro m rfl
          cases hs : q.hs with
          | nil => rw [hs] at hm; exact hm m rfl
          | cons h' hs' => rw [hs] at hm; simp only [handle, Err.isModel, ite_true] at hm; exact hm m rfl
        obtain ⟨ts, L, d⟩ := run_ok P n q.hs (.frag q.env q.kids) _ _ _ _ _ h1
          (fun m e' => by rw [hr] at e'; cases e'; exact hne m rfl)
        obtain ⟨i1, i2⟩ := handle_ok P n q.hs e _ d.geo.grow.wf hm
        rw [hr] at d
        refine ⟨ts, L, _, some e, h1, d, fun he => (by cases he), fun e' he => ?_, i2⟩
        cases he
        exact ⟨_, i1, rfl⟩
    · exact absurd rfl (hm _)

/-! ## The requirements: crossings -/

variable {P : Prog} {n : Nat} {hs : List H} {w : World} {p a : Nat} {pre post : List Nat}

/-- **renderer.cross.when, renderer.snippet.cross**: in every run, before any anchor and in any world, so for
    mounts (`mount_ok`) and updates (`show_ok`): an instance of a component or a snippet is rendered in place
    exactly when its renderer is the current one; when it is another one, there is a call of `embed` or `host`
    for it, or neither renderer has the method; the current renderer is the same after the run, also when it
    throws. `placesL` gives each instance the renderer that is current where it is rendered: that of the content
    of the innermost instance around it. -/
theorem cross_when {G : Goal} (h : At w p a pre post) (hm : ∀ m, (run P n hs G a w).2 ≠ some (.model m)) :
    ∃ ts L, Done P G w (run P n hs G a w).1 p a pre post ts (run P n hs G a w).2 L ∧
      (∀ i ∈ placesL w.cur ts, (i.how = .inPlace ↔ i.g = i.cur) ∧
        (i.g ≠ i.cur ↔ (∃ c, i.how.call? = some c) ∨ i.how = .impossible)) ∧
      (run P n hs G a w).1.cur = w.cur := by
  obtain ⟨ts, L, d⟩ := run_ok P n hs G a w p pre post h hm
  refine ⟨ts, L, d, fun i hi => ?_, d.geo.grow.cur⟩
  have := sem_places d.sem i hi
  unfold HowOk at this
  cases hh : i.how <;> rw [hh] at this <;> simp_all [How.call?]

/-- **renderer.cross.embed**: when the guest is a custom renderer with `embed`, an instance across a crossing
    has a call of it, with the guest as this value and an argument whose only properties are `host` (the current
    renderer, null for the DOM), `parent` and `anchor`; the host's `host` is not called for it. The calls in the
    log are exactly those of the instances (`calls_of_instances`). -/
theorem cross_embed {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) {i : Inst}
    (hi : i ∈ placesL cur ts) (hne : i.g ≠ i.cur) (he : i.g.embed? = true) :
    ∃ c q b, i.how.call? = some c ∧ c.method = .embed ∧ c.this = i.g ∧
      c.args = [("host", .rd i.cur), ("parent", .node (some q)), ("anchor", .node (some b))] ∧ b ∈ c.around := by
  have := sem_places h i hi
  unfold HowOk at this
  cases hh : i.how <;> rw [hh] at this <;> simp only at this
  · exact absurd this hne
  · obtain ⟨_, ⟨q, b, h1, ⟨h2, h3, h4, h5⟩ | ⟨h2, _⟩⟩, _⟩ := this
    · exact ⟨_, q, b, rfl, h3, h4, h5, h1⟩
    · rw [he] at h2; cases h2
  · obtain ⟨_, ⟨q, b, h1, ⟨h2, h3, h4, h5⟩ | ⟨h2, _⟩⟩, _⟩ := this
    · exact ⟨_, q, b, rfl, h3, h4, h5, h1⟩
    · rw [he] at h2; cases h2
  · rw [he] at this; cases this.2.1

/-- **renderer.cross.host**: otherwise, when the host is a custom renderer with `host`, the call is one of
    `host`, with the host as this value and an argument whose only properties are `guest` (null for the DOM),
    `parent` and `anchor`. -/
theorem cross_host {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) {i : Inst}
    (hi : i ∈ placesL cur ts) (hne : i.g ≠ i.cur) (he : i.g.embed? = false) (hh' : i.cur.host? = true) :
    ∃ c q b, i.how.call? = some c ∧ c.method = .host ∧ c.this = i.cur ∧
      c.args = [("guest", .rd i.g), ("parent", .node (some q)), ("anchor", .node (some b))] ∧ b ∈ c.around := by
  have := sem_places h i hi
  unfold HowOk at this
  cases hh : i.how <;> rw [hh] at this <;> simp only at this
  · exact absurd this hne
  · obtain ⟨_, ⟨q, b, h1, ⟨h2, _⟩ | ⟨_, _, h3, h4, h5⟩⟩, _⟩ := this
    · rw [he] at h2; cases h2
    · exact ⟨_, q, b, rfl, h3, h4, h5, h1⟩
  · obtain ⟨_, ⟨q, b, h1, ⟨h2, _⟩ | ⟨_, _, h3, h4, h5⟩⟩, _⟩ := this
    · rw [he] at h2; cases h2
    · exact ⟨_, q, b, rfl, h3, h4, h5, h1⟩
  · rw [hh'] at this; cases this.2.2

/-- **renderer.cross.per-instance, renderer.snippet.cross**: the calls of `embed` and `host` that a run adds
    to the log are those of its instances, one for each instance that crosses and in the order of the instances;
    each is a call of its own (`nth` numbers them); in the log it comes right before the start of the content
    (`traceL`), so it is made while the instance is rendered. -/
theorem calls_of_instances {G : Goal} (h : At w p a pre post) (hm : ∀ m, (run P n hs G a w).2 ≠ some (.model m)) :
    ∃ ts L, Done P G w (run P n hs G a w).1 p a pre post ts (run P n hs G a w).2 L ∧
      (run P n hs G a w).1.log = w.log ++ traceL ts ∧
      callsOf (run P n hs G a w).1.log = callsOf w.log ++ (placesL w.cur ts).filterMap (·.how.call?) ∧
      (((placesL w.cur ts).filterMap (·.how.call?)).map (·.nth)).Nodup := by
  obtain ⟨ts, L, d⟩ := run_ok P n hs G a w p pre post h hm
  refine ⟨ts, L, d, d.log.log, ?_, ?_⟩
  · rw [d.log.log, callsOf_append, callsL_places w.cur ts]
  · rw [← callsL_places w.cur ts, d.log.nth]; exact List.nodup_range'

/-- **renderer.cross.per-instance**: an each block over `k` items that renders a component of another renderer
    calls `embed` or `host` once for each item, and again for the crossings inside the content of each. -/
theorem each_own_crossing {env : Env} {k : Nat} {c : String} {ps : List (String × Ex)} {kids : List Tm} {C : Comp}
    (hC : P.comp c = some C) (hne : C.rd ≠ w.cur) (h : At w p a pre post)
    (he : (run P n hs (.reps env k [.comp c ps kids]) a w).2 = none) :
    ∃ (l : List (Call × Conn × List XT)) (L : List Nat), l.length = k ∧
      Done P (.reps env k [.comp c ps kids]) w (run P n hs (.reps env k [.comp c ps kids]) a w).1 p a pre post
        (l.map fun x => .blk [.place (.comp c) C.rd (.across x.1 x.2.1) x.2.2, .mark]) none L ∧
      (∀ x ∈ l, CallOk w.cur C.rd x.1 ∧ P.conn x.1 = .ok x.2.1) := by
  obtain ⟨ts, L, d⟩ := run_ok P n hs _ a w p pre post h (fun m e => by rw [he] at e; cases e)
  rw [he] at d
  obtain ⟨l, e1, e2, e3⟩ := sem_reps d.sem
  have item : ∀ x, Sem P w.cur (.frag env [.comp c ps kids]) x none → ∃ q : Call × Conn × List XT,
      x = [.blk [.place (.comp c) C.rd (.across q.1 q.2.1) q.2.2, .mark]] ∧ CallOk w.cur C.rd q.1 ∧ P.conn q.1 = .ok q.2.1 := by
    intro x hx
    generalize hcr : w.cur = cr at hx ⊢
    cases hx with
    | frag _ _ _ _ _ hx =>
      generalize he : (none : Option Err) = err at hx
      cases hx with
      | stop => cases he
      | cons _ _ _ _ a b _ h1 h2 =>
        subst he
        cases h2
        generalize he : (none : Option Err) = err at h1
        cases h1 with
        | comp _ _ _ _ _ C' a _ hC' h1 =>
          subst he
          rw [hC] at hC'; cases hC'
          generalize he : (none : Option Err) = err at h1
          generalize hg : C.rd = g at h1
          cases h1 with
          | inPlace => exact absurd (hg.trans hcr.symm) hne
          | across _ _ _ _ _ cl kn us _ _ h2 h3 => subst hg; exact ⟨(cl, kn, us), by simp [fin, ← he], h2, h3⟩
          | refused => cases he
          | impossible => cases he
  have all : ∀ l : List (List XT), (∀ x ∈ l, Sem P w.cur (.frag env [.comp c ps kids]) x none) →
      ∃ m : List (Call × Conn × List XT), m.length = l.length ∧
        l.flatten = (m.map fun x => .blk [.place (.comp c) C.rd (.across x.1 x.2.1) x.2.2, .mark]) ∧
        ∀ x ∈ m, CallOk w.cur C.rd x.1 ∧ P.conn x.1 = .ok x.2.1 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, rfl, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨m, m1, m2, m3⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨q, q1, q2⟩ := item x (hl x List.mem_cons_self)
      refine ⟨q :: m, by simp [m1], by simp [q1, m2], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact q2
      · exact m3 y hy
  obtain ⟨m, m1, m2, m3⟩ := all l e3
  rw [e2, m2] at d
  exact ⟨m, L, by rw [m1, e1], d, m3⟩

/-- **renderer.cross.error**: the runtime error `renderer_cannot_cross` is thrown for an instance exactly when
    its renderer is not the current one, has no `embed`, and the current one has no `host`; and it is handled
    like any other exception: the exception that leaves a run is the first one that no boundary in the content
    handled, and a boundary handles the one that its content threw (`boundary_cases` says what it shows, and
    `show_ok` what happens to an exception of an update). -/
theorem cross_error {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) :
    (∀ i ∈ placesL cur ts, i.how = .impossible ↔ i.g ≠ i.cur ∧ i.g.embed? = false ∧ i.cur.host? = false) ∧
      thrownL ts = err ∧ ∀ us e on, (us, e, on) ∈ caughtL ts → thrownL us = some e := by
  refine ⟨fun i hi => ?_, sem_thrown h, sem_caught h⟩
  have := sem_places h i hi
  unfold HowOk at this
  constructor
  · intro e; rw [e] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    cases hh : i.how <;> rw [hh] at this <;> simp only at this
    · exact absurd this h1
    · obtain ⟨_, ⟨q, b, _, ⟨h4, _⟩ | ⟨_, h4, _⟩⟩, _⟩ := this
      · rw [h2] at h4; cases h4
      · rw [h3] at h4; cases h4
    · obtain ⟨_, ⟨q, b, _, ⟨h4, _⟩ | ⟨_, h4, _⟩⟩, _⟩ := this
      · rw [h2] at h4; cases h4
      · rw [h3] at h4; cases h4

/-- **renderer.cross.error** at the instance itself: it throws and changes nothing. -/
theorem cannot_cross (who : Who) {g : Rd} (env : Env) (ts : List Tm) (h1 : g ≠ w.cur) (h2 : g.embed? = false)
    (h3 : w.cur.host? = false) : run P (n + 1) hs (.content who g env ts) a w = (w, some (.code "renderer_cannot_cross")) := by
  simp only [run, (place_cannotCross_iff w.cur g).mpr ⟨h1, h2, h3⟩]

/-- **renderer.cross.error, renderer.cross.connection-error** ("handled by the nearest `<svelte:boundary>`
    around the position of the content"): a boundary shows its content when that throws nothing; when it has neither
    `onerror` nor a truthy `failed` it passes the exception on; and otherwise it handles it: `onerror` is called with
    this exception, after the calls of the content and before those of the snippet (`traceL`), and it shows the
    `failed` snippet, or nothing when there is none, and nothing of the content that threw: a run shows for `caught`
    only the nodes of its last part (`showT`), the markers and the snippet. -/
theorem boundary_cases {cur : Rd} {env : Env} {f : Ex} {on : Option String} {kids : List Tm} {ts : List XT}
    {err : Option Err} (h : Sem P cur (.node env (.boundary f on kids)) ts err) :
    (∃ us, ts = .mark :: us ++ [.mark] ∧ err = none ∧ Sem P cur (.frag env kids) us none ∧ thrownL us = none) ∨
      (∃ us e, err = some e ∧ able on (eval env f) = false ∧ thrownL us = some e ∧ Sem P cur (.frag env kids) us (some e)) ∨
      ∃ us vs e, ts = [.caught us e on (.mark :: vs ++ fin err)] ∧ able on (eval env f) = true ∧ thrownL us = some e ∧
        Sem P cur (.frag env kids) us (some e) ∧ Sem P cur (.value none (eval env f)) vs err ∧
        traceL ts = traceL us ++ onEv on e ++ traceL vs ∧ ((eval env f).truthy = false → vs = [] ∧ err = none) := by
  cases h with
  | boundary _ _ _ _ _ us h1 => exact .inl ⟨us, rfl, rfl, h1, sem_thrown h1⟩
  | rethrow _ _ _ _ _ us e h1 h2 => exact .inr (.inl ⟨us, e, rfl, h2, sem_thrown h1, h1⟩)
  | caught _ _ _ _ _ us vs e _ h1 h2 h3 =>
    refine .inr (.inr ⟨us, vs, e, rfl, h2, sem_thrown h1, h1, h3, ?_, fun ht => ?_⟩)
    · simp [traceL, traceT, traceL_append, traceL_fin]
    · cases hv : eval env f with
      | nul =>
        rw [hv] at h3
        cases h3 with
        | nullish => exact ⟨rfl, rfl⟩
        | mismatch _ _ _ hf => cases hf
      | other b =>
        rw [hv] at h3 ht
        cases (show b = false from ht)
        cases h3 with
        | mismatch _ _ _ hf => cases hf
        | falsy => exact ⟨rfl, rfl⟩
      | raw | fn | snip => rw [hv] at ht; cases ht

/-- The call that a crossing makes at the anchor `a`: `embed` of the guest if it has it, otherwise `host` of the
    host. -/
def theCall (w : World) (g : Rd) (a : Nat) : Call := if g.embed? then embedCall w g a else hostCall w g a

theorem content_cross (who : Who) {g : Rd} (env : Env) (ts : List Tm) (h1 : g ≠ w.cur)
    (h2 : g.embed? = true ∨ w.cur.host? = true) : run P (n + 1) hs (.content who g env ts) a w =
      cross P (run P n hs (.frag env ts)) who g (theCall w g a) a w := by
  unfold theCall
  by_cases he : g.embed? = true
  · simp only [run, place_embed w.cur g h1 he, he, ite_true]
  · have he : g.embed? = false := by simpa using he
    simp only [run, place_host w.cur g h1 he (h2.resolve_left (by simp [he])), he, Bool.false_eq_true, ite_false]

/-- **renderer.cross.connection-error**: when `embed` or `host` throws, rendering the content throws that
    exception (`sem_thrown`: up to the nearest boundary, `boundary_cases`, or out of `mount`, `mount_ok`), and
    nothing is inserted: no store has changed, and no node was created. -/
theorem connection_error (who : Who) {g : Rd} (env : Env) (ts : List Tm) (h1 : g ≠ w.cur)
    (h2 : g.embed? = true ∨ w.cur.host? = true) {e : String} (h3 : P.conn (theCall w g a) = .error e) :
    let r := run P (n + 1) hs (.content who g env ts) a w
    r.2 = some (.user e) ∧ r.1.st = w.st ∧ r.1.next = w.next ∧ r.1.reg = w.reg ∧ r.1.cur = w.cur ∧
      r.1.log = w.log ++ [.connect (theCall w g a)] := by
  simp only [content_cross who env ts h1 h2, cross, h3]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- **A crossing** (sec-crossrenderers): the content of another renderer before the anchor `a`, when the renderer
    answers with a connection: one node of the host is inserted before the anchor, and the content of the guest is
    rendered in the container. -/
theorem crossing (who : Who) {g : Rd} (env : Env) (ts : List Tm) (h : At w p a pre post) (h1 : g ≠ w.cur)
    (h2 : g.embed? = true ∨ w.cur.host? = true) {k : Conn} (h3 : P.conn (theCall w g a) = .ok k)
    (he : (run P (n + 1) hs (.content who g env ts) a w).2 = none) :
    ∃ ks m, Done P (.content who g env ts) w (run P (n + 1) hs (.content who g env ts) a w).1 p a pre post
        [.place who g (.across (theCall w g a) k) ks] none [m] ∧ Sem P g (.frag env ts) ks none ∧
      kc (run P (n + 1) hs (.content who g env ts) a w).1.st w.cur m = some ((k.node.getD (markerKind w.cur)).kind, []) := by
  have hc : CallOk w.cur g (theCall w g a) ∧ ("parent", Arg.node (some p)) ∈ (theCall w g a).args ∧
      (theCall w g a).nth = w.calls := by
    unfold theCall
    by_cases he : g.embed? = true
    · simp only [he, ite_true]
      exact ⟨(embed_ok h he).1, (embed_ok h he).2, rfl⟩
    · have he : g.embed? = false := by simpa using he
      simp only [he, Bool.false_eq_true, ite_false]
      have hh := h2.resolve_left (by simp [he])
      exact ⟨(host_ok h he hh).1, (host_ok h he hh).2, rfl⟩
  rw [content_cross who env ts h1 h2] at he ⊢
  obtain ⟨how, ks, L, e1, d⟩ := cross_ok (who := who) (run_ok P n hs (.frag env ts)) h h1 hc.1 hc.2.1 hc.2.2
    (fun m e => by rw [he] at e; cases e)
  rw [he] at d
  have hsm := d.sem
  have hsh := showL_one.mp (d.geo.shows rfl)
  generalize hr : (none : Option Err) = err at hsm
  generalize hcr : w.cur = cr at hsm
  cases hsm with
  | inPlace => cases e1
  | across _ _ _ _ _ c k' _ _ g1 g2 g3 g4 =>
    subst hr; subst hcr
    cases e1
    rw [h3] at g3; cases g3
    simp only [showT] at hsh
    obtain ⟨m, b, s, z, K, a1, a2, a3, a4, _⟩ := hsh
    subst a1
    exact ⟨ks, m, d, g4, a4⟩
  | refused => cases hr
  | impossible => cases hr

/-- **renderer.cross.parent**: a crossing at the anchor `a` passes `a` and the parent `p` of `a` in the tree of
    the host when it is made (the element when the content is directly inside one: `cross_parent_element`; it may
    be a fragment that is not inserted yet, as with `Prog.buf`), and `a` is a child of `p` at the position of the
    content. -/
theorem cross_parent (g : Rd) (h : At w p a pre post) :
    ("parent", Arg.node (some p)) ∈ (theCall w g a).args ∧ ("anchor", Arg.node (some a)) ∈ (theCall w g a).args ∧
      (theCall w g a).around = pre ++ a :: post ∧ w.kids p = pre ++ a :: post ∧
      ∃ k ks, w.st w.cur a = some ⟨k, ks, some p⟩ := by
  refine ⟨?_, ?_, ?_, h.kidsEq, h.par⟩
  · unfold theCall; split <;> simp [embedCall, hostCall, h.parent]
  · unfold theCall; split <;> simp [embedCall, hostCall]
  · unfold theCall; split <;> simp [embedCall, hostCall, h.parent, h.kidsEq]

/-- **renderer.cross.parent**: in every content that a run renders, also when it throws, a crossing that is
    directly inside an element has this element as `parent`: `n` is the node of the element in the store of the
    host (`showT`). -/
theorem cross_parent_element {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err)
    {n : Nat} {ks kk : List XT} (hn : (n, ks) ∈ elemsL ts) {who : Who} {g : Rd} {how : How} {c : Call}
    (hk : .place who g how kk ∈ ks) (hc : how.call? = some c) : ("parent", Arg.node (some n)) ∈ c.args :=
  sem_elems h n ks hn who g how kk hk c hc

/-- **renderer.cross.no-node**: when the connection has no node, the node inserted before the anchor, right after
    the content `pre` that was there, is a new node of the host: an empty text node when the host is the DOM, and a
    comment when it is a custom renderer. -/
theorem cross_no_node (who : Who) {g : Rd} (env : Env) (ts : List Tm) (h : At w p a pre post) (h1 : g ≠ w.cur)
    (h2 : g.embed? = true ∨ w.cur.host? = true) {box : NewKind} (h3 : P.conn (theCall w g a) = .ok ⟨none, box⟩)
    (he : (run P (n + 1) hs (.content who g env ts) a w).2 = none) :
    ∃ m, w.next ≤ m ∧ (run P (n + 1) hs (.content who g env ts) a w).1.kids p = pre ++ m :: a :: post ∧
      (w.cur = .dom → kc (run P (n + 1) hs (.content who g env ts) a w).1.st w.cur m = some (.text "", [])) ∧
      (w.cur ≠ .dom → kc (run P (n + 1) hs (.content who g env ts) a w).1.st w.cur m = some (.comment "", [])) := by
  obtain ⟨ks, m, d, _, hk⟩ := crossing who env ts h h1 h2 h3 he
  refine ⟨m, (d.geo.grow.new m List.mem_cons_self).1, ?_, ?_, ?_⟩
  · simpa using (d.geo.grow.at h).kidsEq
  · intro e; rw [hk, e]; rfl
  · intro e
    rw [hk]
    cases hc : w.cur with
    | dom => exact absurd hc e
    | custom _ _ _ => rfl

/-- **renderer.cross.custom-in-custom**: content of a custom renderer in content of another custom renderer
    crosses, through `embed` of the guest with the other custom renderer as `host`, or through `host` of the host
    with the guest as `guest`: the node is in the store of the host, and the container with the content between two
    comments in the store of the guest. -/
theorem custom_in_custom (who : Who) {i j : Nat} {e1 h1 e2 h2 : Bool} (env : Env) (ts : List Tm)
    (hcur : w.cur = .custom i e1 h1) (h : At w p a pre post) (hne : Rd.custom j e2 h2 ≠ .custom i e1 h1)
    (hor : e2 = true ∨ h1 = true) {k : Conn} (h3 : P.conn (theCall w (.custom j e2 h2) a) = .ok k)
    (he : (run P (n + 1) hs (.content who (.custom j e2 h2) env ts) a w).2 = none) :
    let c := theCall w (.custom j e2 h2) a
    let st := (run P (n + 1) hs (.content who (.custom j e2 h2) env ts) a w).1.st
    ((e2 = true ∧ c.method = .embed ∧ c.this = .custom j e2 h2 ∧ ("host", Arg.rd (.custom i e1 h1)) ∈ c.args) ∨
      (e2 = false ∧ c.method = .host ∧ c.this = .custom i e1 h1 ∧ ("guest", Arg.rd (.custom j e2 h2)) ∈ c.args)) ∧
    ∃ ks m b s z K, Sem P (.custom j e2 h2) (.frag env ts) ks none ∧
      (run P (n + 1) hs (.content who (.custom j e2 h2) env ts) a w).1.kids p = pre ++ m :: a :: post ∧
      kc st (.custom i e1 h1) m = some ((k.node.getD (.comment "")).kind, []) ∧
      kc st (.custom j e2 h2) b = some (k.box.kind, s :: K ++ [z]) ∧
      kc st (.custom j e2 h2) s = some (.comment "", []) ∧ kc st (.custom j e2 h2) z = some (.comment "", []) ∧
      showL st (run P (n + 1) hs (.content who (.custom j e2 h2) env ts) a w).1.reg w.next
        (run P (n + 1) hs (.content who (.custom j e2 h2) env ts) a w).1.next (.custom j e2 h2) ks K := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold theCall
    cases e2
    · right; simp [Rd.embed?, hostCall, hcur]
    · left; simp [Rd.embed?, embedCall, hcur]
  · obtain ⟨ks, m, d, sm, _⟩ := crossing who env ts h (by rw [hcur]; exact hne) (by rw [hcur]; exact hor) h3 he
    have hsh := showL_one.mp (d.geo.shows rfl)
    simp only [showT] at hsh
    obtain ⟨m', b, s, z, K, a1, _, _, a4, _, _, a7, ⟨_, _, a10⟩, ⟨_, _, a13⟩, _, a15⟩ := hsh
    cases a1
    rw [hcur] at a4
    exact ⟨ks, m, b, s, z, K, sm, by simpa using (d.geo.grow.at h).kidsEq, a4, a7, a10, a13, a15⟩

/-- **renderer.construct.components**: a component whose renderer is the current one is rendered in place: its
    nodes `K`, and then its marker, are children of the parent `p` of the position, right before the anchor and in
    the store of the current renderer; no node of a connection and no container belongs to it; and the calls of
    `embed` and `host` in the log are only those of the content of its template. -/
theorem component_in_place {env : Env} {c : String} {ps : List (String × Ex)} {kids : List Tm} {C : Comp}
    (hC : P.comp c = some C) (hcur : C.rd = w.cur) (h : At w p a pre post)
    (he : (run P n hs (.node env (.comp c ps kids)) a w).2 = none) :
    ∃ ks K m, Sem P w.cur (.frag ⟨c, C.rd, propVals env ps kids⟩ C.body) ks none ∧
      (run P n hs (.node env (.comp c ps kids)) a w).1.kids p = pre ++ K ++ m :: a :: post ∧
      showL (run P n hs (.node env (.comp c ps kids)) a w).1.st (run P n hs (.node env (.comp c ps kids)) a w).1.reg w.next
        (run P n hs (.node env (.comp c ps kids)) a w).1.next w.cur ks K ∧
      (∀ x ∈ K, ∃ k l, (run P n hs (.node env (.comp c ps kids)) a w).1.st w.cur x = some ⟨k, l, some p⟩) ∧
      kc (run P n hs (.node env (.comp c ps kids)) a w).1.st w.cur m = some (.comment "", []) ∧
      (run P n hs (.node env (.comp c ps kids)) a w).1.log = w.log ++ .enter (.comp c) w.cur :: traceL ks := by
  obtain ⟨ts, L, d⟩ := run_ok P n hs _ a w p pre post h (fun m e => by rw [he] at e; cases e)
  rw [he] at d
  obtain ⟨geo, sm, lg⟩ := d
  have hsh := geo.shows rfl
  generalize hr : (none : Option Err) = err at sm
  generalize hcr : w.cur = cr at sm
  cases sm with
  | comp _ _ _ _ _ C' us _ hC' h1 =>
    subst hr
    rw [hC] at hC'; cases hC'
    generalize hr : (none : Option Err) = err at h1
    generalize hg : C.rd = g at h1
    cases h1 with
    | inPlace _ _ _ _ ks _ h2 =>
      subst hr; subst hcr
      simp only [fin, List.cons_append, List.nil_append, showL, showT] at hsh
      obtain ⟨A, B, rfl, h3, A', B', rfl, ⟨m, rfl, _, _, h4⟩, rfl⟩ := hsh
      refine ⟨ks, A, m, hg ▸ h2, ?_, h3, ?_, h4, ?_⟩
      · simpa using (geo.grow.at h).kidsEq
      · intro x hx; exact (geo.grow.new x (List.mem_append_left _ hx)).2.2
      · rw [lg.log]; simp [traceL, traceT, How.trace, fin]
    | across _ _ _ _ _ _ _ _ _ h2 => exact absurd (hg.symm.trans (hcur.trans hcr)) h2
    | refused => cases hr
    | impossible => cases hr

/-! ## The requirements: snippets -/

/-- **renderer.snippet.owner**, for a mount: every instance of a snippet in the content, wherever it is
    rendered, is one that the template of a component `d` of the program declares (with a snippet block, or as
    the content of a component element), and its renderer is that of `d`; and the nodes of its content are in
    the store of this renderer (`mount_ok`: the content is shown, and `showT` puts the content of an instance in
    the store of its renderer). The if blocks that are shown later have the same property (`show_owner`). -/
theorem mount_owner (P : Prog) (n : Nat) (r : Rd) (c : String) (props : List (String × Val)) (target : Nat) (w : World)
    (hp : ∀ v ∈ props, ValOk P v.2) (hw : PendOk P w) :
    (∀ C ts err, P.comp c = some C → Sem P r (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) ts err →
      ∀ i ∈ placesL r ts, WhoOk P i.who i.g) ∧ PendOk P (mount P n r c props target w).1 := by
  constructor
  · intro C ts err hC h
    exact sem_owner h ⟨⟨C, hC, rfl⟩, C, hC, rfl, .refl, hp⟩
  · unfold mount
    split
    · exact hw
    · rename_i C hC
      have h1 := run_pend P n [] (.content (.comp c) C.rd ⟨c, C.rd, props⟩ C.body) w.next
        ((({ w with cur := r } : World).new cm).app target w.next) (by intro _ h; cases h) ⟨⟨C, hC, rfl⟩, C, hC, rfl, .refl, hp⟩ hw
      dsimp only
      split
      · exact h1
      · intro q hq
        exact hw q (by
          have hq : q ∈ (World.drop _ _).pend := hq
          rw [drop_pend] at hq; exact hq)

/-- **renderer.snippet.owner**, for an update: also what an update renders, and what a boundary shows after an
    exception of an update, belongs to the component whose template it is written in; and the property holds for
    the next update again. -/
theorem show_owner (P : Prog) (n : Nat) (id : String) (w : World) (hw : PendOk P w) :
    (∀ q ∈ w.pend, (∀ ts err, Sem P q.rd (.frag q.env q.kids) ts err → ∀ i ∈ placesL q.rd ts, WhoOk P i.who i.g) ∧
      ∀ h ∈ q.hs, ∀ ts err, Sem P h.rd (.value none h.failed) ts err → ∀ i ∈ placesL h.rd ts, WhoOk P i.who i.g) ∧
      PendOk P (show_ P n id w).1 := by
  refine ⟨fun q hq => ⟨fun ts err h => sem_owner h (hw q hq).1, fun h hh ts err hs => sem_owner hs ((hw q hq).2 h hh)⟩, ?_⟩
  have hd : ∀ (hs : List H) (e : Err) (v : World), HsOk P hs → PendOk P v → PendOk P (handle P n hs e v).1 := by
    intro hs
    induction hs with
    | nil => intro e v _ hv; exact hv
    | cons h hs ih =>
      intro e v hh hv
      have h1 : HsOk P hs := fun x hx => hh x (List.mem_cons_of_mem _ hx)
      have hr : PendOk P (recover (run P n hs) h e v).1 := by
        cases hf : able h.on h.failed with
        | false => rw [recover_not hf]; exact hv
        | true =>
          rw [recover_able hf]
          exact run_pend P n hs _ _ _ h1 (hh h List.mem_cons_self) (fun q hq => hv q (cut_pend v h q hq))
      unfold handle
      split
      · exact hv
      · split
        · dsimp only
          split
          · exact hr
          · exact ih _ _ h1 hr
        · exact hv
  unfold show_
  split
  · exact hw
  · rename_i q hq
    have hq := hw q (List.mem_of_find?_eq_some hq)
    dsimp only
    split
    · have h1 : PendOk P { w with cur := q.rd, pend := w.pend.filter (·.id != id) } :=
        fun x hx => hw x (List.mem_filter.mp hx).1
      have h2 := run_pend P n q.hs (.frag q.env q.kids) q.anchor _ hq.2 hq.1 h1
      split
      · exact h2
      · exact hd _ _ _ hq.2 h2
    · exact hw

/-- **renderer.snippet.cross**: a snippet value is rendered exactly as the content of a component with the
    renderer that the value records: by a render tag of any component and by a boundary, it is the same run, so
    that `cross_when`, `cross_embed`, `cross_host`, `cross_error` and `calls_of_instances`, which are about both
    kinds of instances, say when and how it crosses, and that each render has its own crossing. -/
theorem snippet_as_component (tag : Option (Rd × Bool)) (d name : String) (g : Rd) (vars : List (String × Val))
    (body : List Tm) : run P (n + 1) hs (.value tag (.snip d name g vars body)) a w =
      run P n hs (.content (.snip d name) g ⟨d, g, vars⟩ body) a w ∧
    (g ≠ w.cur → (g.embed? = true ∨ w.cur.host? = true) → run P (n + 2) hs (.value tag (.snip d name g vars body)) a w =
      cross P (run P n hs (.frag ⟨d, g, vars⟩ body)) (.snip d name) g (theCall w g a) a w) :=
  ⟨by simp only [run], fun h1 h2 => by
    rw [show run P (n + 2) hs (.value tag (.snip d name g vars body)) a w =
      run P (n + 1) hs (.content (.snip d name) g ⟨d, g, vars⟩ body) a w by simp only [run]]
    exact content_cross _ _ _ h1 h2⟩

/-- **renderer.snippet.mismatch**: a render tag in a component of a custom renderer, whatever the expression is
    (a prop, a name of the scope, a value computed at runtime or a function of the component): when the value is
    neither nullish nor a snippet that records a renderer (a raw snippet, another function, or a value that is no
    function, also a falsy one), it throws `snippet_renderer_mismatch`, and only the
    marker of the tag was inserted; when it is nullish and the tag has optional chaining, it renders nothing and
    throws nothing. -/
theorem render_mismatch {env : Env} {i : Nat} {e h : Bool} (hc : env.rd = .custom i e h) (x : Ex) (opt : Bool) :
    (eval env x ≠ .nul → (∀ d nm r vs b, eval env x ≠ .snip d nm r vs b) →
      run P (n + 2) hs (.node env (.render x opt)) a w = (w.add cm a, some (.code "snippet_renderer_mismatch"))) ∧
    (eval env x = .nul → opt = true → run P (n + 2) hs (.node env (.render x opt)) a w = (w.add cm a, none)) := by
  have hf : foreign (some (env.rd, opt)) = true := by rw [hc]; rfl
  constructor
  · intro h1 h2
    cases hv : eval env x with
    | nul => exact absurd hv h1
    | snip => exact absurd hv (h2 _ _ _ _ _)
    | _ => simp only [run, hv, hf, ite_true]
  · rintro hv rfl; simp only [run, hv]

/-- **renderer.snippet.mismatch** ("Render tags in DOM components do not perform this check"): in a DOM component
    a value that is no snippet of a component does not throw this error: a function renders what it renders
    (nothing here), and a raw snippet its element, which is a node of the DOM before the marker of the tag. -/
theorem render_no_check {env : Env} (hc : env.rd = .dom) (hd : w.cur = .dom) (h : At w p a pre post) (x : Ex)
    (opt : Bool) (hv : ∀ d nm r vs b, eval env x ≠ .snip d nm r vs b) :
    (run P (n + 2) hs (.node env (.render x opt)) a w).2 ≠ some (.code "snippet_renderer_mismatch") ∧
      (eval env x = .fn → (run P (n + 2) hs (.node env (.render x opt)) a w).2 = none) ∧
      ∀ t s, eval env x = .raw t s → (run P (n + 2) hs (.node env (.render x opt)) a w).2 = none ∧ ∃ m b k, (run P (n + 2) hs (.node env (.render x opt)) a w).1.kids p = pre ++ m :: b :: a :: post ∧
        kc (run P (n + 2) hs (.node env (.render x opt)) a w).1.st .dom m = some (.element t [], [k]) ∧
        kc (run P (n + 2) hs (.node env (.render x opt)) a w).1.st .dom k = some (.text s, []) := by
  have hf : foreign (some (env.rd, opt)) = false := by rw [hc]; rfl
  have hcur : (w.add cm a).cur = .dom := hd
  refine ⟨?_, fun hv => by simp only [run, hv, hf, Bool.false_eq_true, ite_false], fun t s ht => ?_⟩
  · cases hx : eval env x with
    | nul => cases opt <;> simp [run, hx]
    | snip => exact absurd hx (hv _ _ _ _ _)
    | fn => simp [run, hx, hf]
    | raw => simp [run, hx, hf, hcur]
    | other b => cases b <;> simp [run, hx, hf]
  have hn : (run P (n + 2) hs (.node env (.render x opt)) a w).2 = none := by
    simp only [run, ht, hf, Bool.false_eq_true, ite_false, hcur, ite_true]
  refine ⟨hn, ?_⟩
  obtain ⟨ts, L, d⟩ := run_ok P (n + 2) hs (.node env (.render x opt)) a w p pre post h (fun m e => by rw [hn] at e; cases e)
  rw [hn] at d
  obtain ⟨geo, sm, _⟩ := d
  have hsh := geo.shows rfl
  generalize hr : (none : Option Err) = err at sm
  rw [hd] at sm hsh
  generalize hcr : Rd.dom = cr at sm
  cases sm with
  | render _ _ _ _ us _ h1 =>
    subst hr; subst hcr
    rw [ht] at h1
    generalize hr : (none : Option Err) = err at h1
    cases h1 with
    | mismatch => cases hr
    | rawCustom => cases hr
    | raw _ m _ _ _ =>
      simp only [fin, List.cons_append, List.nil_append, showL, showT] at hsh
      obtain ⟨A, B, rfl, ⟨rfl, _, _, K, k1, A1, B1, rfl, ⟨k, rfl, _, _, k2⟩, rfl⟩, A', B', rfl, ⟨b, rfl, _, _, _⟩, rfl⟩ := hsh
      exact ⟨m, b, k, by simpa using (geo.grow.at h).kidsEq, by simpa using k1, k2⟩

/-- **renderer.snippet.raw**: a raw snippet that is rendered while a custom renderer is current, by other means
    than a render tag of a custom renderer component, throws `invalid_snippet_in_custom_renderer` and changes
    nothing. -/
theorem raw_invalid {tag : Option (Rd × Bool)} (ht : foreign tag = false) (hc : w.cur ≠ .dom) (t s : String) :
    run P (n + 1) hs (.value tag (.raw t s)) a w = (w, some (.code "invalid_snippet_in_custom_renderer")) := by
  simp only [run, ht, Bool.false_eq_true, ite_false, hc]

theorem cut_cur (w : World) (h : H) : (w.cut h).cur = h.rd := by
  have : ∀ (X : List Nat) (v : World), (v.drop X).cur = v.cur := by
    intro X
    induction X with
    | nil => intro v; rfl
    | cons x X ih => intro v; exact ih (v.on (·.remove x))
  unfold World.cut
  simp only [this]

/-- **renderer.snippet.raw**: as the `failed` snippet of a boundary in custom renderer content: when the content
    of the boundary throws, whatever it throws, the exception of the boundary is
    `invalid_snippet_in_custom_renderer`. -/
theorem raw_failed (hc : w.cur ≠ .dom) {env : Env} {f : Ex} {on : Option String} {kids : List Tm} {t s : String} (hf : eval env f = .raw t s)
    {e : Err} (he : (run P (n + 1) (⟨w.cur, w.next, w.next + 1, .raw t s, on⟩ :: hs) (.frag env kids) (w.next + 1)
      ((w.add cm a).add cm a)).2 = some e) (hn : e.isModel = false) :
    (run P (n + 2) hs (.node env (.boundary f on kids)) a w).2 = some (.code "invalid_snippet_in_custom_renderer") := by
  rw [run]
  simp only [hf, he, hn, Bool.false_eq_true, ite_false]
  rw [recover_able (by simp [able, Val.truthy]), raw_invalid rfl (by show (World.cut _ _).cur ≠ _; rw [cut_cur]; exact hc)]

/-- **renderer.snippet.raw**: the same for a boundary around an update that throws: it takes the exception, and the
    exception that goes on to the next boundaries is `invalid_snippet_in_custom_renderer`. -/
theorem raw_failed_update {h : H} (hc : h.rd ≠ .dom) {t s : String} (hf : h.failed = .raw t s) (e : Err)
    (he : e.isModel = false) (hb : w.bounded h = true) :
    handle P (n + 1) (h :: hs) e w =
      handle P (n + 1) hs (.code "invalid_snippet_in_custom_renderer") (w.take h e) := by
  rw [handle]
  simp only [he, Bool.false_eq_true, ite_false, hb, ite_true]
  rw [recover_able (by rw [hf]; simp [able, Val.truthy]), hf,
    raw_invalid rfl (by show (World.cut _ _).cur ≠ _; rw [cut_cur]; exact hc)]

/-- **renderer.snippet.raw** ("Such a snippet MAY be passed through custom renderer components"): a value that
    components pass on as a prop, whatever their renderers are, is the same value at the end, so a DOM component
    renders a raw snippet that comes through custom renderer components (`render_no_check`). -/
theorem prop_passes (env : Env) (x : String) (e : Ex) (ps : List (String × Ex)) (kids : List Tm) (d : String) (r : Rd) :
    eval ⟨d, r, propVals env ((x, e) :: ps) kids⟩ (.var x) = eval env e := by
  simp [eval, propVals]

end SvelteElements.Pkg22CustomRenderers06
