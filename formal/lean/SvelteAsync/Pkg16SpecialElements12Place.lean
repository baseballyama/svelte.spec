/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: the place of a boundary in the document, for every run (`Reach`), also
  one in which the program calls a reset function while a boundary task of the same boundary is in progress. The content that was there
  when the boundary took the exception is gone from the document for ever (`content_removed`); what a reset function put there since
  is newer than the exception (`place_fresh`), and the failed snippet is rendered after it. The theorems about `Safe` runs
  (Pkg16SpecialElements12Theorems.lean) say that nothing is there if no reset function is called in the meantime.
-/
import SvelteAsync.Pkg16SpecialElements12Timing

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-! ## The nodes of a document -/

/-- The numbers of the nodes of a document. A node keeps its number as long as it exists. -/
def DN.ids : DN V X → List Nat
  | .lit i _ | .val i _ | .err i _ => [i]
  | .elem i _ k => i :: go k
where
  go : List (DN V X) → List Nat
    | [] => []
    | n :: l => n.ids ++ go l

theorem ids_append : ∀ (l1 l2 : List (DN V X)), DN.ids.go (l1 ++ l2) = DN.ids.go l1 ++ DN.ids.go l2
  | [], _ => rfl
  | n :: l, l2 => by simp only [List.cons_append, DN.ids.go, ids_append l l2, List.append_assoc]

/-- A node of the document of an instance is a node of the instance, inside some boundaries. -/
theorem ids_at : ∀ {i : F σ V X} {S : List Nat} {m : Nat}, m ∈ DN.ids.go i.dom → ∃ T, At i S false m T ∧ ∀ b ∈ S, b ∈ T
  | .nil, _, _, h => by simp [F.dom, DN.ids.go] at h
  | .lit _ _ nx, S, _, h | .err _ _ nx, S, _, h | .text _ _ _ _ nx, S, _, h => by
    simp only [F.dom, DN.ids.go, DN.ids, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨S, .inl ⟨rfl, rfl, rfl⟩, fun _ hb => hb⟩
    · obtain ⟨T, h1, h2⟩ := ids_at (i := nx) (S := S) h
      exact ⟨T, .inr h1, h2⟩
  | .eff _ _ none nx, _, _, h => ids_at (i := nx) h
  | .eff _ _ (some (_, _, _)) nx, S, _, h => by
    obtain ⟨T, h1, h2⟩ := ids_at (i := nx) (S := S) h
    exact ⟨T, .inr h1, h2⟩
  | .elem _ _ k nx, S, _, h => by
    simp only [F.dom, DN.ids.go, DN.ids, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨S, .inl ⟨rfl, rfl, rfl⟩, fun _ hb => hb⟩
    · obtain ⟨T, h1, h2⟩ := ids_at (i := k) (S := S) h
      exact ⟨T, .inr (.inl h1), h2⟩
    · obtain ⟨T, h1, h2⟩ := ids_at (i := nx) (S := S) h
      exact ⟨T, .inr (.inr h1), h2⟩
  | .ife _ _ _ _ k nx, S, _, h => by
    simp only [F.dom, ids_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨T, h1, h2⟩ := ids_at (i := k) (S := S) h
      exact ⟨T, .inl h1, h2⟩
    · obtain ⟨T, h1, h2⟩ := ids_at (i := nx) (S := S) h
      exact ⟨T, .inr h1, h2⟩
  | .bnd c _ _ _ _ _ k nx, S, _, h => by
    simp only [F.dom, ids_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨T, h1, h2⟩ := ids_at (i := k) (S := c :: S) h
      exact ⟨T, .inl h1, fun b hb => h2 b (List.mem_cons_of_mem _ hb)⟩
    · obtain ⟨T, h1, h2⟩ := ids_at (i := nx) (S := S) h
      exact ⟨T, .inr h1, h2⟩

/-- What is in a boundary of an instance is in the instance. -/
theorem at_look {b : Nat} {q : Bool} {m : Nat} {T : List Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d →
    At d.k (b :: d.S) q m T → At i S q m T
  | .nil, _, _, h, _ => by simp [look] at h
  | .lit _ _ nx, _, _, h, ha | .err _ _ nx, _, _, h, ha | .text _ _ _ _ nx, _, _, h, ha | .eff _ _ (some (_, _, _)) nx, _, _, h, ha =>
    .inr (at_look (i := nx) h ha)
  | .eff _ _ none nx, _, _, h, ha => at_look (i := nx) h ha
  | .elem _ _ k nx, _, _, h, ha => by
    simp only [look, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact .inr (.inl (at_look h ha))
    · exact .inr (.inr (at_look h ha))
  | .ife _ _ _ _ k nx, _, _, h, ha => by
    simp only [look, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact .inl (at_look h ha)
    · exact .inr (at_look h ha)
  | .bnd c _ _ _ _ _ k nx, _, _, h, ha => by
    simp only [look] at h
    split at h
    · next hc => cases h; subst hc; exact .inl ha
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · exact .inl (at_look h ha)
      · exact .inr (at_look h ha)

theorem dom_app : ∀ (i j : F σ V X), (i.app j).dom = i.dom ++ j.dom
  | .nil, _ => rfl
  | .lit _ _ nx, _ | .err _ _ nx, _ | .text _ _ _ _ nx, _ | .eff _ _ _ nx, _ | .elem _ _ _ nx, _ | .ife _ _ _ _ _ nx, _
  | .bnd _ _ _ _ _ _ _ nx, _ => by simp [F.app, F.dom, dom_app nx]

variable [DecidableEq V]

/-! ## The content of a boundary that took an exception -/

/-- Every node in the place of a boundary was created after every exception that the boundary took: `t.n` was the next number when the boundary
    took the exception of `t`. -/
theorem place_fresh {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) {t : Task X} (ht : .took t ∈ p.st.log) {d : Nd σ V X}
    (hd : look t.b p.root [] = some d) : ∀ m ∈ DN.ids.go d.k.dom, t.n ≤ m := fun m hm => by
  obtain ⟨T, h1, h2⟩ := ids_at (S := t.b :: d.S) hm
  exact (reach_wf h).inv.fresh t ht false m T (at_look hd h1) (h2 _ (List.mem_cons_self ..))

/-- `svelte-boundary.remove-content`, the document, for every run: if a boundary takes an exception in a step (the task `t` is new in the log), then
    no node that was in the place of the boundary before the step (its content, or its failed snippet) is anywhere in the document after the
    step, or later, whatever steps follow. -/
theorem content_removed {cfg : Cfg σ X} {p : Page σ V X} (h : Reach cfg p) (s : Step σ X) {t : Task X} (h1 : .took t ∈ (p.step cfg s).st.log)
    (h2 : .took t ∉ p.st.log) {d : Nd σ V X} (hd : look t.b p.root [] = some d) (l : List (Step σ X)) :
    ∀ m ∈ DN.ids.go d.k.dom, m ∉ DN.ids.go ((p.step cfg s).run cfg l).root.dom := fun m hm hq => by
  have hw := reach_wf h
  obtain ⟨l1, h3, h4⟩ := step_log cfg hw s
  have h5 : p.st.n ≤ t.n := by
    rw [h3] at h1
    exact (List.mem_append.1 h1).elim (fun h => absurd h h2) (h4 t)
  obtain ⟨T, a1, a2⟩ := ids_at (S := t.b :: d.S) hm
  have a3 := at_look hd a1
  have w : p.WFo (fun m T => p.st.n ≤ m ∨ At p.root [] false m T) :=
    ⟨⟨hw.inv.led, hw.inv.clean, hw.inv.fresh, hw.inv.lt, hw.inv.tlt, hw.inv.uniq, fun _ _ => .inr, fun _ _ => .inl⟩, hw.nodup, hw.lt⟩
  have w' := (run_ok cfg (s :: l) w).wf
  have hr : p.run cfg (s :: l) = (p.step cfg s).run cfg l := rfl
  rw [hr] at w'
  obtain ⟨T', b1, _⟩ := ids_at (S := []) hq
  obtain ⟨l2, h6⟩ := run_log cfg l (step_ok cfg hw s).wf
  have lt := (hw.inv.lt _ _ _ a3).1
  rcases w'.inv.org m T' b1 with h7 | h7
  · omega
  · have h8 := hw.inv.uniq m T T' a3 h7
    subst h8
    have := w'.inv.fresh t (by rw [h6]; exact List.mem_append_left _ h1) false m T b1 (a2 _ (List.mem_cons_self ..))
    omega

/-! ## The steps of a task in every run -/

section
variable {cfg : Cfg σ X} {p p' : Page σ V X} {t : Task X} {s : Step σ X} {v : X} {d : Nd σ V X}

theorem pending_took (h : Reach cfg p) (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) : .took t ∈ p.st.log := by
  rcases ht with ht | ht
  · exact mem_of_word ((reach_story h).queued t ht) (List.mem_singleton_self _)
  · exact mem_of_word ((reach_story h).waiting t ht).1 (List.mem_cons_self ..)

/-- `svelte-boundary.onerror`, `svelte-boundary.remove-content`, for every run and every function `g`, also one that throws or unmounts the component: when a step gives the
    task `t` its transformed exception `v` and `onerror` is a function, the first thing that the task does is the call with `v` and a new reset function
    of the boundary; then it goes on with the failed snippet and the same two arguments, or with the exception that `g` threw. In the document at the time of the call,
    every node in the place of the content is newer than the exception. -/
theorem onerror_called_any (h : Reach cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) {hn : String} {g : X → σ → σ × Bool × Option X}
    (ho : d.p.onerror p'.env = .fn hn g) {env : σ} {u : Bool} {e : Option X} (hg : g v p'.env = (env, u, e)) :
    (p.step cfg s = match e with
      | none => ((p'.calling t v hn).called (env, u)).show cfg t (v, p.st.n)
      | some y => ((p'.calling t v hn).called (env, u)).raise t y) ∧
      (p.st.n, t.b) ∈ ((p'.calling t v hn).called (env, u)).resets ∧
      (∃ l, (p.step cfg s).st.log = p'.st.log ++ .onerror t.n t.b hn v p.st.n (fill t.b d.k.dom p.root) :: l) ∧
      ∀ m ∈ DN.ids.go d.k.dom, t.n ≤ m := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.step h
  have hd' : look t.b p'.root [] = some d := h3 ▸ hd
  have hdom : p'.root.dom = fill t.b d.k.dom p.root := by rw [h3]; exact dom_look (reach_wf h).nodup hd
  have w : ((p'.calling t v hn).called (env, u)).WF := (called_ok (emit_ok (newReset_ok h2 t.b).wf rfl).wf (env, u)).wf
  have hr : (p'.st.n, t.b) ∈ ((p'.calling t v hn).called (env, u)).resets := by cases u <;> exact List.mem_cons_self ..
  have hl : ∃ l, ((p'.calling t v hn).called (env, u)).st.log = p'.st.log ++ .onerror t.n t.b hn v p'.st.n p'.root.dom :: l := by
    cases u
    · exact ⟨[], rfl⟩
    · exact ⟨_, List.append_assoc ..⟩
  rw [hdom, h4] at hl
  obtain ⟨l0, hl⟩ := hl
  refine ⟨?_, h4 ▸ hr, ?_, place_fresh h (pending_took h hm.mem) hd⟩
  · rw [h1]
    cases e with
    | none => rw [fail_fn hd' ho hg, h4]
    | some y => exact fail_fn_throws hd' ho hg
  · rw [h1]
    cases e with
    | none =>
      rw [fail_fn hd' ho hg]
      obtain ⟨w', _, h5⟩ := show_word cfg _ w t (v, p'.st.n) hr
      obtain ⟨l, h6, _⟩ := h5.log
      exact ⟨l0 ++ l, by rw [h6, hl]; simp⟩
    | some y =>
      rw [fail_fn_throws hd' ho hg]
      obtain ⟨l, h6, _⟩ := (raise_word _ w t y).log
      exact ⟨l0 ++ l, by rw [h6, hl]; simp⟩

/-- `svelte-boundary.failed`, for every run: the nodes of the new instance of the snippet are put in the place of the content; whatever else is there is newer than
    the exception (a reset function created it while the task was in progress), and everything in the snippet that shows the parameters shows the arguments. -/
theorem failed_rendered_any {p1 : Page σ V X} (h : Reach cfg p) (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) (hd : look t.b p.root [] = some d) (h1 : p1.root = p.root)
    (hw : p1.WF) {j : Nat} (hj : t.f = .snip j) {a : Args X} {s1 : St V X} {k' : F σ V X} (hk : mk p1.env (d.sn j) (t.b :: d.S) (some a) p1.st = (s1, k', none)) :
    (p1.show cfg t a).root.dom = fill t.b (d.k.dom ++ k'.dom) p.root ∧ (p1.show cfg t a).st.log = s1.log ++ [.shown t.n t.b a j] ∧
      (∀ c ∈ DN.args.go k'.dom, c = a) ∧ ∀ m ∈ DN.ids.go d.k.dom, t.n ≤ m := by
  have hd' : look t.b p1.root [] = some d := h1 ▸ hd
  have h2 : p1.show cfg t a = p1.at t.b (.show t.n a j) := by simp only [Page.show, props_of_look hd', hj]
  have h3 := mk_args p1.env a (d.sn j) (t.b :: d.S) p1.st
  rw [hk] at h3
  rw [h2, at_some hw _ hd']
  simp only [doAct, hk, atRes]
  refine ⟨?_, rfl, h3, place_fresh h (pending_took h ht) hd⟩
  show (put t.b (.failed a) (d.k.app k') p1.root).dom = _
  rw [dom_put, dom_app, h1]

/-- `svelte-boundary.failed-falsy`, `svelte-boundary.onerror-only`, for every run: if `failed` was falsy, the page stays as it is, and whatever is in the place of the content is newer
    than the exception. -/
theorem nothing_rendered_any {p1 : Page σ V X} (h : Reach cfg p) (ht : t ∈ p.st.queue ∨ t ∈ p.waiting) (hd : look t.b p.root [] = some d) (h1 : p1.root = p.root)
    (hf : t.f = .falsy) (a : Args X) :
    p1.show cfg t a = p1.emit (.empty t.n) ∧ (p1.show cfg t a).root.dom = fill t.b d.k.dom p.root ∧ ∀ m ∈ DN.ids.go d.k.dom, t.n ≤ m := by
  have h2 := show_falsy (cfg := cfg) (h1 ▸ hd : look t.b p1.root [] = some d) hf a
  refine ⟨h2, ?_, place_fresh h (pending_took h ht) hd⟩
  rw [h2]
  show p1.root.dom = _
  rw [h1]
  exact dom_look (reach_wf h).nodup hd

/-- `svelte-boundary.failed-throws`, a truthy `failed` that is no function: the TypeError of its call goes to the boundaries around the boundary, and no snippet is rendered. -/
theorem failed_junk {p1 : Page σ V X} (h : Reach cfg p) {a : Args X} (hs : p.step cfg s = p1.show cfg t a) (hw : p1.WF) (hd : look t.b p1.root [] = some d)
    (hj : t.f = .junk) : Passed p1 (p.step cfg s) d.E t cfg.te ∧ ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  have h1 : p1.show cfg t a = p1.raise t cfg.te := by simp only [Page.show, props_of_look hd, hj]
  have h2 : Passed p1 (p.step cfg s) d.E t cfg.te := by rw [hs, h1]; exact raise_passed hw t _ hd
  exact ⟨h2, fun l => raised_not_shown (h.step s) h2.raised l⟩

/-- `svelte-boundary.destroyed-before-handled` and `svelte-boundary.onerror-throws` together: `onerror` unmounts the component and throws `y`. The boundary, and all around it, is destroyed, so step 1 of
    sec-invokeerrorboundary discards `y`: no boundary takes it, it does not leave the operation, and the failed snippet is never rendered. -/
theorem onerror_unmounts_throws (h : Reach cfg p) (hm : Mid cfg p t s v p') (hd : look t.b p.root [] = some d) {hn : String} {g : X → σ → σ × Bool × Option X}
    (ho : d.p.onerror p'.env = .fn hn g) {env : σ} {y : X} (hg : g v p'.env = (env, true, some y)) :
    p.step cfg s = ((p'.calling t v hn).called (env, true)).emit (.raised t.n y) ∧ (p.step cfg s).root = .nil ∧
      ∀ l b a k, .shown t.n b a k ∉ ((p.step cfg s).run cfg l).st.log := by
  obtain ⟨h1, _, h3, _⟩ := hm.step h
  have h5 : p.step cfg s = ((p'.calling t v hn).called (env, true)).emit (.raised t.n y) := by
    rw [h1, fail_fn_throws (h3 ▸ hd) ho hg]
    exact at_none _ _ (by simp [Page.emit, Page.called, Page.unmount, F.bids])
  exact ⟨h5, by rw [h5]; rfl, fun l => raised_not_shown (h.step s) (y := y) (by rw [h5]; simp [Page.emit, St.emit]) l⟩

end

end SvelteAsync.Pkg16SpecialElements12
