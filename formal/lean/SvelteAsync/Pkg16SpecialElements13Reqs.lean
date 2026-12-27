/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: the requirements about the reset function of a boundary
  (sec-svelte-boundary-client, sec-svelte-boundary-hydration). All theorems are about every program (`Prg`, template, state), every run
  (`Reach`) and every reset function of it, on the definitions that `svelte-model pkg-16-special-elements-13` runs.
-/
import SvelteAsync.Pkg16SpecialElements13Inv

namespace SvelteAsync.Pkg16SpecialElements13

open Pkg16SpecialElements12 hiding Task mount Reach

variable {α σ V X : Type} {Old : Nat → List Nat → Prop}

/-! ## The log of a creation -/

/-- From `s` to `s'` the log only grows, and no exception left an operation. -/
def Quiet (s s' : St V X) : Prop := ∃ l, s'.log = s.log ++ l ∧ ∀ e ∈ l, esc e = none

theorem Quiet.refl (s : St V X) : Quiet s s := ⟨[], by simp, by simp⟩

theorem Quiet.trans {s1 s2 s3 : St V X} : Quiet s1 s2 → Quiet s2 s3 → Quiet s1 s3 := by
  rintro ⟨l1, e1, h1⟩ ⟨l2, e2, h2⟩
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩

theorem quiet_kill (s : St V X) (i : F σ V X) : Quiet s (s.kill i) :=
  ⟨_, rfl, fun e he => by obtain ⟨q, _, rfl⟩ := List.mem_map.1 he; rfl⟩

theorem quiet_take (s : St V X) (b : Nat) (x : X) (f : PV) : Quiet s (s.take b x f) := ⟨_, rfl, by simp [esc]⟩

theorem mk_quiet (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X), Quiet s (mk env t S ev s).1 := by
  have nxt : ∀ s : St V X, Quiet s s.next := fun s => ⟨[], by simp [St.next], by simp⟩
  have run : ∀ (s : St V X) v S, Quiet s (s.run v S) := fun s v S => ⟨_, rfl, by simp [esc]⟩
  intro t
  induction t with
  | nil => intro S ev s; exact .refl s
  | lit _ nx ih => intro S ev s; exact (nxt s).trans (ih S ev _)
  | err nx ih =>
    intro S ev s
    cases ev with
    | none => exact ih S none s
    | some a => exact (nxt s).trans (ih S _ _)
  | text f nx ih =>
    intro S ev s
    simp only [mk]
    split
    · exact .refl s
    · exact (nxt s).trans (ih S ev _)
  | eff pre f nx ih =>
    intro S ev s
    simp only [mk]
    split
    · exact ih S ev s
    · split
      · exact .refl s
      · exact (run s _ S).trans (ih S ev _)
  | elem tag k nx ihk ih =>
    intro S ev s
    have h := (nxt s).trans (ihk S ev s.next)
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h
    · exact h
    · exact h.trans (ih S ev _)
  | ife c k nx ihk ih =>
    intro S ev s
    simp only [mk]
    split
    · exact .refl s
    · exact ih S ev s
    · have h := ihk S ev s
      split <;> rename_i he <;> rw [he] at h
      · exact h.trans (quiet_kill _ _)
      · exact h.trans (ih S ev _)
  | bnd p sn k nx _ ihk ih =>
    intro S ev s
    have h := (nxt s).trans (ihk (s.n :: S) ev s.next)
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h
    · exact h.trans (ih S ev _)
    · split
      · exact ((h.trans (quiet_kill _ _)).trans (quiet_take _ _ _ _)).trans (ih S ev _)
      · exact h.trans (quiet_kill _ _)

theorem Quiet.esc {s s' : St V X} (h : Quiet s s') : (s'.log.drop s.log.length).findSome? esc = none := by
  obtain ⟨l, h1, h2⟩ := h
  rw [h1, List.drop_left]
  exact List.findSome?_eq_none_iff.2 h2

variable [DecidableEq V]

omit [DecidableEq V] in
theorem settled_pg (P : Pg σ V X) : P.settled.pg = P.pg ∧ P.settled.calls = P.calls ∧ P.settled.busy = P.busy ∧ P.settled.here = P.here ∧
    P.settled.hyds = P.hyds := by
  simp only [Pg.settled]; split <;> simp

omit [DecidableEq V] in
/-- The record of a call that no teardown function made. -/
theorem note_none {P : Pg σ V X} (h : P.here = none) (r : Nat) (o : Out X) : (P.note r o).calls = P.calls ++ [⟨r, P.pg.st.log.length, false, o⟩] := by
  simp [Pg.note, h]

/-! ## Each kind of call -/

omit [DecidableEq V] in
/-- `svelte-boundary.reset-destroyed`, step 1: the boundary has been destroyed or is being destroyed: nothing but the record of the call. -/
theorem reset_ignored (cfg : Prg σ V X) {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∉ P.pg.root.bids) :
    P.reset cfg r = (P.note r .ignored, none) := by
  simp only [Pg.reset, lookup_mem h hr]
  split
  · rfl
  · rfl
  · next ha => exact absurd ((life_alive h).1 ha) hb

omit [DecidableEq V] in
/-- `svelte-boundary.reset-noop`, step 2. -/
theorem reset_warned (cfg : Prg σ V X) {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids)
    (hu : r ∈ P.pg.used) : P.reset cfg r = (P.note r .warned, none) := by
  simp only [Pg.reset, lookup_mem h hr, (life_alive h).2 hb, ite_eq_left hu]

omit [DecidableEq V] in
/-- `svelte-boundary.reset-onerror`, steps 3 and 4: the call throws, and all that it changes is that the function counts as called. -/
theorem reset_threw (cfg : Prg σ V X) {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids)
    (hu : r ∉ P.pg.used) (hy : r ∈ P.busy) : P.reset cfg r = ((P.use r).note r .threw, some cfg.re) := by
  simp only [Pg.reset, lookup_mem h hr, (life_alive h).2 hb, ite_eq_right hu, ite_eq_left hy]

omit [DecidableEq V] in
/-- Steps 3, 5 and 6. -/
theorem reset_created (cfg : Prg σ V X) {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids)
    (hu : r ∉ P.pg.used) (hy : r ∉ P.busy) :
    let q := (P.use r).put ((P.use r).renew b)
    let y := (q.pg.st.log.drop P.pg.st.log.length).findSome? esc
    P.reset cfg r = (q.note r (.created y), y) := by
  simp only [Pg.reset, lookup_mem h hr, (life_alive h).2 hb, ite_eq_right hu, ite_eq_right hy]

/-! ## What a reset function removes -/

/-- What `Pg.split` finds, in every page of a run: the two parts are all that the boundary shows. When it shows its content, the part to remove is empty; when it shows nothing yet,
    nothing stays; and when it shows a failed snippet, the part to remove has the items of a snippet of this boundary, all of them and no other. -/
theorem split_parts {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {b : Nat} {d : Nd σ V X} (hd : look b P.pg.root [] = some d) :
    (P.split d.m d.k).1.app (P.split d.m d.k).2 = d.k ∧ (d.m = .content → P.split d.m d.k = (d.k, .nil)) ∧ (d.m = .hold → P.split d.m d.k = (.nil, d.k)) ∧
      ∀ a, d.m = .failed a → (∃ j, (P.split d.m d.k).2.skel = (d.sn j).skel) ∨ d.k = .nil := by
  obtain ⟨t0, g, _, _⟩ := reach_good h
  refine ⟨split_app P d.m d.k, fun hm => by rw [hm]; rfl, fun hm => by rw [hm]; rfl, fun a ha => ?_⟩
  obtain ⟨n, h1, h2⟩ := (shown_look g.shown hd).1 a ha
  refine h2.imp (fun ⟨j, h2⟩ => ⟨j, ?_⟩) id
  rw [ha]
  simp only [Pg.split, h1, Option.getD_some, cut_skel]
  exact h2

/-- When the failed snippet `j` is rendered as `k'`, the part that its reset function removes is `k'`, and the part that stays is what the boundary showed before: nothing, if
    no reset function created content since it took the exception. -/
theorem display_split {cfg : Prg σ V X} {t0 : T σ V X} {P : Pg σ V X} (h : Good Old t0 P) {t : Task X} {a : Args X} (hr : P.keep.lookup a.2 = none) {d : Nd σ V X}
    (hd : look t.b P.pg.root [] = some d) {j : Nat} (hf : t.f = .snip j) {s' : St V X} {k' : F σ V X}
    (hk : mk P.pg.env (d.sn j) (t.b :: d.S) (some a) P.pg.st = (s', k', none)) :
    look t.b (P.display cfg t a).pg.root [] = some { d with m := .failed a, k := d.k.app k' } ∧
      (P.display cfg t a).split (.failed a) (d.k.app k') = (d.k, k') := by
  have h1 : (P.display cfg t a).pg.root = put t.b (.failed a) (d.k.app k') P.pg.root := by
    show (P.pg.show cfg.toCfg t a).root = _
    have hp : P.pg.root.props t.b = some d.p := by rw [props_look (S := []), hd]; rfl
    simp only [Page.show, hp, hf]
    show (walk P.pg.env (.at t.b (.show t.n a j)) P.pg.root [] P.pg.st).2.1 = _
    rw [walk_at P.pg.env _ h.wf.nodup hd]
    simp only [doAct, hk, atRes]
  refine ⟨by rw [h1]; exact look_put h.wf.nodup hd, ?_⟩
  simp only [Pg.split, Pg.display, List.lookup_append, hr, hd]
  simp [cut_len]

/-! ## Creation of the content -/

/-- What a call that creates the content does to the page `P`: `Q` is the page after it, `d` the boundary before it, `m` its state after it, `a` what stays in it, `z` what is removed, `k'` what is
    created, and `y` what the call throws. -/
structure Anew (P Q : Pg σ V X) (r b : Nat) (d : Nd σ V X) (m : Mode X) (a z k' : F σ V X) (y : Option X) : Prop where
  /-- the boundary is the same one, with the same place, and shows `a` and then `k'` -/
  bnd : look b Q.pg.root [] = some { d with m := m, k := a.app k' }
  /-- the document has the nodes of `a` and `k'` in the place of what the boundary showed, and nothing else changes -/
  dom : Q.pg.root.dom = fill b (a.dom ++ k'.dom) P.pg.root
  /-- no node of what is removed is anywhere in the document -/
  gone : ∀ i ∈ DN.ids.go z.dom, i ∉ DN.ids.go a.dom → i ∉ DN.ids.go Q.pg.root.dom
  /-- the nodes of `k'` are new -/
  new : ∀ i ∈ DN.ids.go k'.dom, P.pg.st.n ≤ i
  env : Q.pg.env = P.pg.env
  used : Q.pg.used = r :: P.pg.used
  /-- first the teardown functions of all effects in the failed snippet are called -/
  log : ∃ l, Q.pg.st.log = P.pg.st.log ++ ((P.split d.m d.k).2.live.map fun q => .td q.1 q.2) ++ l
  /-- the teardown functions of all effects in `z` are called -/
  td : ∀ q ∈ z.live, .td q.1 q.2 ∈ Q.pg.st.log
  /-- one call is recorded; it did not only warn -/
  calls : ∃ n, Q.calls = P.calls ++ [⟨r, n, false, .created y⟩]

omit [DecidableEq V] in
theorem ids_app (i j : F σ V X) : DN.ids.go (i.app j).dom = DN.ids.go i.dom ++ DN.ids.go j.dom := by rw [dom_app, ids_append]

theorem anew_core {cfg : Prg σ V X} {t0 : T σ V X} {P : Pg σ V X} (h : Good AnyOld t0 P) (hy : P.busy = []) (hh : P.here = none) {r b : Nat} (hr : (r, b) ∈ P.pg.resets)
    (hu : r ∉ P.pg.used) {d : Nd σ V X} (hd : look b P.pg.root [] = some d) {s : St V X} {m : Mode X} {a z k' : F σ V X} {o : Option X}
    (ha : (P.use r).renew b = { P.pg with root := put b m (a.app k') P.pg.root, st := s, used := r :: P.pg.used }) (hn : ∀ i ∈ DN.ids.go k'.dom, P.pg.st.n ≤ i)
    (hz : ∀ i ∈ DN.ids.go z.dom, i ∈ DN.ids.go d.k.dom) (hl : ∃ l, s.log = P.pg.st.log ++ ((P.split d.m d.k).2.live.map fun q => .td q.1 q.2) ++ l)
    (ht : ∀ q ∈ z.live, .td q.1 q.2 ∈ s.log) (he : (s.log.drop P.pg.st.log.length).findSome? esc = o) :
    Anew P (P.step cfg (.call r)) r b d m a z k' o ∧ (P.step cfg (.call r)).pg.st = s := by
  have hb := look_mem hd
  have h1 := reset_created cfg h hr hb hu (by simp [hy])
  simp only [ha] at h1
  have h3 : (P.step cfg (.call r)).pg = { P.pg with root := put b m (a.app k') P.pg.root, st := s, used := r :: P.pg.used } := by
    rw [Pg.step, (settled_pg _).1, Pg.act, h1]
    rfl
  have h4 : (P.step cfg (.call r)).calls = P.calls ++ [⟨r, s.log.length, false, .created o⟩] := by
    rw [Pg.step, (settled_pg _).2.1, Pg.act, h1, note_none (by exact hh)]
    simp only [Pg.put, he]
    rfl
  have h5 : (P.step cfg (.call r)).pg.root.dom = fill b (a.dom ++ k'.dom) P.pg.root := by rw [h3, ← dom_app]; exact dom_put
  refine ⟨⟨?_, h5, fun i hi hq0 hq => ?_, hn, by rw [h3], by rw [h3], by rw [h3]; exact hl, by rw [h3]; exact ht, _, h4⟩, by rw [h3]⟩
  · rw [h3]; exact look_put h.wf.nodup hd
  · obtain ⟨T, a1, a2⟩ := ids_at (S := b :: d.S) (hz i hi)
    have a3 := at_look hd a1
    rw [h5] at hq
    rcases ids_fill h.wf.nodup (S := []) (by simp) hq with h6 | ⟨T', h6, h7⟩
    · rw [ids_append] at h6
      rcases List.mem_append.1 h6 with h6 | h6
      · exact hq0 h6
      · have := hn i h6
        have := (h.wf.inv.lt _ _ _ a3).1
        omega
    · have := h.wf.inv.uniq i T T' a3 h6
      subst this
      exact h7 (a2 _ (List.mem_cons_self ..))

omit [DecidableEq V] in
theorem kill_mk_log (env : σ) (s : St V X) (k : F σ V X) (t : T σ V X) (S : List Nat) (ev : Option (Args X)) :
    ∃ l, (mk env t S ev (s.kill k)).1.log = s.log ++ (k.live.map fun q => .td q.1 q.2) ++ l := by
  obtain ⟨l, h, _⟩ := mk_quiet env t S ev (s.kill k)
  exact ⟨l, h⟩

omit [DecidableEq V] in
theorem renew_some {P : Pg σ V X} {b r : Nat} {d : Nd σ V X} (hd : look b P.pg.root [] = some d) :
    (P.use r).renew b = match mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill (P.split d.m d.k).2) with
      | (s, k, none) => { P.pg with root := put b .content ((P.split d.m d.k).1.app k) P.pg.root, st := s, used := r :: P.pg.used }
      | (s, k, some y) =>
        if d.p.able P.pg.env then { P.pg with root := put b .hold .nil P.pg.root, st := ((s.kill k).kill (P.split d.m d.k).1).take b y (d.p.failed P.pg.env), used := r :: P.pg.used }
        else { P.pg with root := put b (match (P.split d.m d.k).1 with | .nil => .hold | _ => .content) (P.split d.m d.k).1 P.pg.root, st := (s.kill k).emit (.escaped y), used := r :: P.pg.used } := by
  have hd' : look b (P.use r).pg.root [] = some d := hd
  simp only [Pg.renew, hd']
  rfl

omit [DecidableEq V] in
theorem split_ids (P : Pg σ V X) (d : Nd σ V X) : ∀ i ∈ DN.ids.go (P.split d.m d.k).2.dom, i ∈ DN.ids.go d.k.dom := fun i hi => by
  have := ids_app (P.split d.m d.k).1 (P.split d.m d.k).2
  rw [split_app] at this
  rw [this]
  exact List.mem_append_right _ hi

omit [DecidableEq V] in
theorem mem_of_log {l1 l2 l3 l : List (Ev V X)} (h : l = l1 ++ l2 ++ l3) {e : Ev V X} (he : e ∈ l2) : e ∈ l := by
  rw [h]; exact List.mem_append_left _ (List.mem_append_right _ he)

omit [DecidableEq V] in
theorem live_app : ∀ (i j : F σ V X), (i.app j).live = i.live ++ j.live
  | .nil, _ => rfl
  | .lit _ _ nx, j | .err _ _ nx, j | .text _ _ _ _ nx, j | .eff _ _ none nx, j => live_app nx j
  | .eff _ _ (some (_, _, _)) nx, j => by simp only [F.app, F.live, live_app nx j, List.cons_append]
  | .elem _ _ _ nx, j | .ife _ _ _ _ _ nx, j | .bnd _ _ _ _ _ _ _ nx, j => by simp only [F.app, F.live, live_app nx j, List.append_assoc]

/-- **`svelte-boundary.reset`.** In every page of a program, a call of a reset function `r` whose boundary `b` exists and that has not been called before
    destroys the failed snippet (`(P.split d.m d.k).2`, see `split_parts`: its teardown functions run and none of its nodes is in the document again)
    and creates the content anew in its place (`Anew`), if this creation does not throw. The new content `k'` is what the
    creation of this content gives at any place and time in this state (`S`, `s`), up to the numbers of nodes, boundaries and runs: "as when
    the boundary was first created".

    `(P.split d.m d.k).1` is what else the boundary shows, before the failed snippet. It stays, by the steps of the reset function. It is empty, unless the program called a second reset
    function of the same boundary: then it is the content that this one created while a boundary task was in progress, or that is there when no failed snippet is. -/
theorem reset_creates {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hu : r ∉ P.pg.used) {d : Nd σ V X}
    (hd : look b P.pg.root [] = some d) {s' : St V X} {k' : F σ V X} (hk : mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill (P.split d.m d.k).2) = (s', k', none)) :
    Anew P (P.step cfg (.call r)) r b d .content (P.split d.m d.k).1 (P.split d.m d.k).2 k' none ∧
      ∀ S s, (mk P.pg.env d.t S d.ev s).2.1.bare = k'.bare ∧ (mk P.pg.env d.t S d.ev s).2.2 = none := by
  obtain ⟨t0, g, hy, hh⟩ := reach_good h
  have h0 := renew_some (P := P) (r := r) hd
  generalize hz : (P.split d.m d.k).2 = z at hk h0 ⊢
  have h1 := mk_ids P.pg.env d.ev d.t (b :: d.S) (P.pg.st.kill z)
  have h2 := kill_mk_log P.pg.env P.pg.st z d.t (b :: d.S) d.ev
  have h3 := (quiet_kill P.pg.st z).trans (mk_quiet P.pg.env d.t (b :: d.S) d.ev _)
  rw [hk] at h1 h2 h3
  simp only [hk] at h0
  refine ⟨(anew_core g hy hh hr hu hd h0 h1 (by rw [← hz]; exact split_ids P d) (by rw [hz]; exact h2)
    (fun q hq => by obtain ⟨l, h2⟩ := h2; exact mem_of_log h2 (List.mem_map.2 ⟨q, hq, rfl⟩)) h3.esc).1, fun S s => ?_⟩
  have := mk_bare P.pg.env d.ev d.t S (b :: d.S) s (P.pg.st.kill z)
  rw [hk] at this
  exact this

/-- The content that a reset function creates is that of a boundary of the component: its template is one that the component has, with its
    properties and snippets. -/
theorem content_of_component {cfg : Prg σ V X} {P : Pg σ V X} {env : σ} {t : T σ V X} {l : List (Stp σ X)}
    (h : P = (mount env t).run cfg l ∨ ∃ srv, P = (hydrate srv env t).run cfg l) {b : Nat} {d : Nd σ V X} (hd : look b P.pg.root [] = some d) :
    t.has (d.p, d.sn, d.t) := by
  rcases h with rfl | ⟨srv, rfl⟩
  · exact from_look (run_fine cfg l (mount_good env t)).good.frm hd
  · exact from_look (run_fine cfg l (hydrate_good srv env t)).good.frm hd

/-- **`svelte-boundary.reset-again`.** If the content that the call creates throws `y`, the boundary, which is able to handle errors, takes `y` as it takes an exception of
    its first creation (`create_takes` of Pkg16SpecialElements12Theorems.lean): what was created, and all else that it shows, is destroyed, the boundary shows nothing, and one new boundary
    task has `y` and the value that `failed` has now. The call itself does not throw. That the content throws `y` does not depend on the place or the
    time (`S`, `s`): the first creation in this state throws it too. -/
theorem reset_again {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hu : r ∉ P.pg.used) {d : Nd σ V X}
    (hd : look b P.pg.root [] = some d) {s' : St V X} {k' : F σ V X} {y : X} (hk : mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill (P.split d.m d.k).2) = (s', k', some y))
    (ha : d.p.able P.pg.env = true) :
    Anew P (P.step cfg (.call r)) r b d .hold .nil d.k .nil none ∧ (P.step cfg (.call r)).pg.root.dom = fill b [] P.pg.root ∧
      (P.step cfg (.call r)).pg.st.queue = s'.queue ++ [⟨s'.n, b, y, d.p.failed P.pg.env⟩] ∧
      ∀ S s, (mk P.pg.env d.t S d.ev s).2.2 = some y := by
  obtain ⟨t0, g, hy, hh⟩ := reach_good h
  have h0 := renew_some (P := P) (r := r) hd
  have hs := split_app P d.m d.k
  generalize hz : (P.split d.m d.k).2 = z at hk h0 hs
  generalize (P.split d.m d.k).1 = a at h0 hs
  have h2 := kill_mk_log P.pg.env P.pg.st z d.t (b :: d.S) d.ev
  have h3 := (quiet_kill P.pg.st z).trans (mk_quiet P.pg.env d.t (b :: d.S) d.ev _)
  rw [hk] at h2 h3
  simp only [hk, ha, ite_true] at h0
  have h4 := ((h3.trans (quiet_kill s' k')).trans (quiet_kill _ a)).trans (quiet_take _ b y (d.p.failed P.pg.env))
  have hl : ∃ l, (((s'.kill k').kill a).take b y (d.p.failed P.pg.env)).log = P.pg.st.log ++ (z.live.map fun q => .td q.1 q.2) ++ l := by
    obtain ⟨l, h2⟩ := h2
    simp only at h2
    exact ⟨l ++ _ ++ _ ++ _, by simp only [St.take, St.kill, h2, List.append_assoc]; rfl⟩
  obtain ⟨h5, h6⟩ := anew_core (cfg := cfg) g hy hh hr hu hd (m := .hold) (a := .nil) (z := d.k) (k' := .nil) (o := none) h0 (by simp [F.dom, DN.ids.go]) (fun _ h => h) (by rw [hz]; exact hl)
    (fun q hq => by
      have hq' : q ∈ a.live ++ z.live := by rw [← live_app, hs]; exact hq
      rcases List.mem_append.1 hq' with hq' | hq'
      · simp only [St.take, St.kill]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq', rfl⟩))
      · obtain ⟨l, hl⟩ := hl
        exact mem_of_log hl (List.mem_map.2 ⟨q, hq', rfl⟩)) h4.esc
  refine ⟨h5, h5.dom, by rw [h6]; rfl, fun S s => ?_⟩
  have := (mk_bare P.pg.env d.ev d.t S (b :: d.S) s (P.pg.st.kill z)).2
  rw [hk] at this
  exact this

/-- The same if the boundary is no longer able to handle errors, because its properties have changed: the exception leaves the call. The failed snippet is removed. -/
theorem reset_unable {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hu : r ∉ P.pg.used) {d : Nd σ V X}
    (hd : look b P.pg.root [] = some d) {s' : St V X} {k' : F σ V X} {y : X} (hk : mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill (P.split d.m d.k).2) = (s', k', some y))
    (ha : d.p.able P.pg.env = false) : ∃ m, Anew P (P.step cfg (.call r)) r b d m (P.split d.m d.k).1 (P.split d.m d.k).2 .nil (some y) := by
  obtain ⟨t0, g, hy, hh⟩ := reach_good h
  have h0 := renew_some (P := P) (r := r) hd
  generalize hz : (P.split d.m d.k).2 = z at hk h0 ⊢
  have h2 := kill_mk_log P.pg.env P.pg.st z d.t (b :: d.S) d.ev
  have h3 := (quiet_kill P.pg.st z).trans (mk_quiet P.pg.env d.t (b :: d.S) d.ev _)
  rw [hk] at h2 h3
  simp only [hk, ha, Bool.false_eq_true, ite_false] at h0
  obtain ⟨l0, h4, h4'⟩ := h3.trans (quiet_kill s' k')
  have hl : ∃ l, ((s'.kill k').emit (.escaped y)).log = P.pg.st.log ++ (z.live.map fun q => .td q.1 q.2) ++ l := by
    obtain ⟨l, h2⟩ := h2
    simp only at h2
    exact ⟨l ++ _ ++ _, by simp only [St.emit, St.kill, h2, List.append_assoc]; rfl⟩
  refine ⟨_, (anew_core g hy hh hr hu hd (k' := .nil) (by rw [app_nil]; exact h0) (by simp [F.dom, DN.ids.go]) (by rw [← hz]; exact split_ids P d) (by rw [hz]; exact hl)
    (fun q hq => by obtain ⟨l, hl⟩ := hl; exact mem_of_log hl (List.mem_map.2 ⟨q, hq, rfl⟩)) ?_).1⟩
  simp only [St.emit, h4, List.append_assoc, List.drop_left, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 h4']
  rfl

/-- **`svelte-boundary.reset`, `svelte-boundary.reset-after-onerror-throws`**, whether the content throws or not: in every page between two steps of a run, a call of a reset function that was not called
    before, of a boundary that exists, creates the content (`reset_creates`, `reset_again` and `reset_unable` say how); it does not warn, does not do nothing, and does not throw
    `svelte_boundary_reset_onerror`. What the `onerror` call did that received the function makes no difference. -/
theorem call_creates {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) (hu : r ∉ P.pg.used) :
    ∃ n z, (P.step cfg (.call r)).calls = P.calls ++ [⟨r, n, false, .created z⟩] := by
  obtain ⟨t0, g, hy, hh⟩ := reach_good h
  have h1 := reset_created cfg g hr hb hu (by rw [hy]; simp)
  apply Exists.intro
  apply Exists.intro
  rw [Pg.step, (settled_pg _).2.1, Pg.act, h1, note_none (by exact hh)]
  rfl

/-! ## Boundary tasks -/

/-- The step `s` of the page `P` gives the task `t` its transformed exception `v`, in the page `P1`, and goes on with BoundaryFail: the task is the first of the queue and `transformError`
    returned `v` (or is not given), or the thenable that it returned is fulfilled with `v`. -/
inductive Fails (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) : Stp σ X → X → Pg σ V X → Prop
  | task {q : List (Task X)} {env : σ} {v : X} : P.pg.st.queue = t :: q → t.b ∈ P.pg.root.bids → cfg.tf t.x P.pg.env = (env, .val v) →
      Fails cfg P t .task v { P with pg := P.pg.popped t q env }
  | settle {n : Nat} {v : X} : P.pg.waiting.find? (·.n == n) = some t →
      Fails cfg P t (.settle n (.ok v)) v { P with pg := { P.pg.emit (.settled t.n (.ok v)) with waiting := P.pg.waiting.filter (·.n != n) } }

theorem Fails.step {cfg : Prg σ V X} {P P1 : Pg σ V X} {t : Task X} {s : Stp σ X} {v : X} (hf : Fails cfg P t s v P1) {t0 : T σ V X} (h : Good Old t0 P) :
    P.step cfg s = (P1.fail cfg t v).settled ∧ Fine Old t0 P P1 ∧ P1.pg.root = P.pg.root ∧ P1.pg.st.n = P.pg.st.n ∧ P1.pg.resets = P.pg.resets ∧ P1.pg.used = P.pg.used ∧
      P1.calls = P.calls ∧ P1.busy = P.busy ∧ P1.here = P.here ∧ P1.keep = P.keep := by
  cases hf with
  | @task q env v hq hb ht =>
    obtain ⟨d, hd⟩ := look_some [] hb
    refine ⟨?_, same_fine h ⟨⟨⟨(emit_ok (pop_wf h.wf q) (e := .trans t.n t.x) rfl).wf.same rfl rfl, .refl h.wf.nodup⟩, id, rfl, rfl⟩, fun _ => id⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hp : P.pg.root.props t.b = some d.p := props_of_look hd
    simp only [Pg.step, Pg.act, Pg.task, hq, Pg.start, hp, ht]
    rfl
  | @settle n v hw =>
    refine ⟨?_, same_fine h ⟨⟨(emit_ok h.wf (e := .settled t.n (.ok v)) rfl).same rfl rfl, id, rfl, rfl⟩, fun _ => id⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Pg.step, Pg.act, Pg.settle, hw]

/-- The page in which `onerror` is called by the task `t`, `v` the transformed exception and `hn` the name of the function: its reset function has the number `P1.pg.st.n`. -/
def Pg.calling (P1 : Pg σ V X) (t : Task X) (v : X) (hn : String) : Pg σ V X :=
  { P1 with pg := (P1.pg.newReset t.b).emit (.onerror t.n t.b hn v P1.pg.st.n P1.pg.root.dom) }

/-- What the task does after the call of `onerror`, which left the page `c.1` and threw `c.2`: BoundaryFail steps 4b to 6. -/
def afterCall (cfg : Prg σ V X) (t : Task X) (a : Args X) (c : Pg σ V X × Option X) : Pg σ V X :=
  match c.2 with
  | some y => c.1.put (c.1.pg.raise t y)
  | none => c.1.display cfg t a

section
variable {cfg : Prg σ V X} {P P1 : Pg σ V X} {t : Task X} {s : Stp σ X} {d : Nd σ V X} {v : X} {hn : String} {g : X → σ → σ × Bool × Option X}

/-- **`svelte-boundary.reset-again`, "with a new reset function".** Whatever exception the task `t` is for, one of the first creation or of the content that a reset
    function created, and also if a thenable of `transformError` was in between, its step calls `onerror` with the transformed exception and a reset function that no function of the program has got before
    and that has not been called, and goes on with the failed snippet and the same arguments. Without `onerror`, the failed snippet gets such a function. -/
theorem task_calls (h : Reach cfg P) (hf : Fails cfg P t s v P1) (hd : look t.b P.pg.root [] = some d) :
    (∀ hn g, d.p.onerror P1.pg.env = .fn hn g →
      P.step cfg s = (afterCall cfg t (v, P.pg.st.n) ((P1.calling t v hn).during cfg P.pg.st.n (cfg.body hn v P.pg.st.n))).settled) ∧
    (d.p.onerror P1.pg.env = .nullish → P.step cfg s = (Pg.display cfg { P1 with pg := P1.pg.newReset t.b } t (v, P.pg.st.n)).settled) ∧
      (∀ e ∈ P.pg.resets, e.1 ≠ P.pg.st.n) ∧ P.pg.st.n ∉ P.pg.used ∧ (P.pg.st.n, t.b) ∈ (P1.pg.newReset t.b).resets := by
  obtain ⟨t0, k, _, _⟩ := reach_good h
  obtain ⟨h1, _, h2, h3, _⟩ := hf.step k
  have new : ∀ e ∈ P.pg.resets, e.1 ≠ P.pg.st.n := fun e he => Nat.ne_of_lt (k.key e he).1
  have hp : P1.pg.root.props t.b = some d.p := by rw [h2]; exact props_of_look hd
  refine ⟨fun hn g ho => ?_, fun ho => ?_, new, fun hu => ?_, by rw [← h3]; exact List.mem_cons_self ..⟩
  · have hf : ∀ c : Pg σ V X × Option X, (let q : Pg σ V X × Bool := (match c.2 with
        | some y => (c.1.put (c.1.pg.raise t y), false)
        | none => (c.1, true)); if q.2 then q.1.display cfg t (v, P.pg.st.n) else q.1) = afterCall cfg t (v, P.pg.st.n) c := by
      rintro ⟨c, _ | y⟩ <;> rfl
    rw [← hf, h1]
    have ho' : d.p.onerror (P1.pg.newReset t.b).env = .fn hn g := ho
    simp only [Pg.fail, hp, Pg.notify, show (P1.pg.newReset t.b).root = P1.pg.root from rfl, ho', Pg.calling, h3]
    rfl
  · have ho' : d.p.onerror (P1.pg.newReset t.b).env = .nullish := ho
    rw [h1]
    simp only [Pg.fail, hp, Pg.notify, show (P1.pg.newReset t.b).root = P1.pg.root from rfl, ho', h3]
    rfl
  · obtain ⟨b, hb⟩ := k.used _ hu
    exact new _ hb rfl

omit [DecidableEq V] in
theorem calling_kp {t0 : T σ V X} (h : Good Old t0 P1) (hd : look t.b P1.pg.root [] = some d) : Fine Old t0 P1 (P1.calling t v hn) := by
  have h2 := newReset_fine h (b := t.b) (look_mem hd)
  exact h2.trans (same_fine h2.good (emit_kp h2.good.wf (e := .onerror t.n t.b hn v P1.pg.st.n P1.pg.root.dom) rfl))

/-! ## `onerror` calls its reset function -/

omit [DecidableEq V] in
/-- **`svelte-boundary.reset-onerror`**, the call: in any page in which reset function `r` is in its onerror call, whatever the program did before, a call of `r`, the first
    one, throws `svelte_boundary_reset_onerror` into the function that made it: the function goes on with `k (some cfg.re)`, which can catch it or
    throw it. The page is the same: the content is not created, and no state, node or event changes. -/
theorem onerror_reset {t0 : T σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) (hu : r ∉ P.pg.used) (hy : r ∈ P.busy)
    (k : Option X → Prog α σ X) :
    exec cfg (.reset r k) P = exec cfg (k (some cfg.re)) ((P.use r).note r .threw) ∧
      ((P.use r).note r .threw).pg = { P.pg with used := r :: P.pg.used } := by
  refine ⟨?_, rfl⟩
  simp only [exec, reset_threw cfg h hr hb hu hy]

omit [DecidableEq V] in
theorem outs_append (r : Nat) (l1 l2 : List (Call X)) : outs r (l1 ++ l2) = outs r l1 ++ outs r l2 := by simp [outs]

omit [DecidableEq V] in
/-- All calls `l` during the call of a function `c` as the `onerror` that got `r`: none of `r` creates the content; and if `r` was not called before and its boundary `b` still exists at the end,
    the first call of `r` threw `svelte_boundary_reset_onerror` and the others only warned. -/
theorem during_calls {t0 : T σ V X} (h : Good Old t0 P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (c : Prog Unit σ X) :
    ∃ l, (P.during cfg r c).1.calls = P.calls ++ l ∧ (∀ y, .created y ∉ outs r l) ∧
      (r ∉ P.pg.used → b ∈ (P.during cfg r c).1.pg.root.bids → outs r l = [] ∨ ∃ i, outs r l = .threw :: List.replicate i .warned) := by
  obtain ⟨h2, l, h3, h4⟩ := during_fine cfg h r c
  have h6 : ∀ y, .created y ∉ outs r l := fun y hm => by
    obtain ⟨e, he, h7, h8⟩ := mem_outs.1 hm
    exact (h4 e he).2 (by rw [h7]; exact List.mem_cons_self ..) y h8
  refine ⟨l, h3, h6, fun hu hb => ?_⟩
  have hb0 : b ∈ P.pg.root.bids := Decidable.byContradiction fun hc => h2.to.gone h hr hc hb
  have h5 : outs r P.calls = [] := by
    have hw := h.word r
    have hn := no_ignored h hr hb0
    simp only [hu, decide_false] at hw
    generalize outs r P.calls = w at hw hn
    cases hw with
    | unused j =>
      cases j with
      | zero => rfl
      | succ j => exact absurd (by simp [List.replicate_succ]) hn
  have hn := no_ignored h2.good (h2.to.resets _ hr) hb
  have hw := h2.good.word r
  rw [h3, outs_append, h5, List.nil_append] at hn hw
  generalize decide (r ∈ (P.during cfg r c).1.pg.used) = u at hw
  generalize outs r l = w at h6 hw hn
  cases hw with
  | unused j =>
    cases j with
    | zero => exact .inl rfl
    | succ j => exact absurd (by simp [List.replicate_succ]) hn
  | used hf i j =>
    cases j with
    | succ j => exact absurd (by simp [List.replicate_succ]) hn
    | zero =>
      cases hf with
      | created y => exact absurd (List.mem_cons_self ..) (h6 y)
      | threw => exact .inr ⟨i, by simp⟩

/-- **`svelte-boundary.reset-onerror`**, all calls during the call of `onerror`: whatever the function does, before and after, in any number of calls, no call of its own reset
    function creates the content; and if the boundary still exists when it ends, the first of them threw `svelte_boundary_reset_onerror` and the others
    only warned. -/
theorem onerror_calls (h : Reach cfg P) (hf : Fails cfg P t s v P1) (hd : look t.b P.pg.root [] = some d) :
    let c := (P1.calling t v hn).during cfg P.pg.st.n (cfg.body hn v P.pg.st.n)
    ∃ l, c.1.calls = P.calls ++ l ∧ (∀ y, .created y ∉ outs P.pg.st.n l) ∧
      (t.b ∈ c.1.pg.root.bids → outs P.pg.st.n l = [] ∨ ∃ i, outs P.pg.st.n l = .threw :: List.replicate i .warned) := by
  intro c
  obtain ⟨t0, k, _, _⟩ := reach_good h
  obtain ⟨_, _, _, hu, hr⟩ := task_calls h hf hd
  obtain ⟨_, f1, e1, _, _, e4, e5, _⟩ := hf.step k
  obtain ⟨l, h1, h2, h3⟩ := during_calls (cfg := cfg) (calling_kp (v := v) (hn := hn) f1.good (e1 ▸ hd)).good hr (cfg.body hn v P.pg.st.n)
  exact ⟨l, by rw [← e5]; exact h1, h2, h3 (by show P.pg.st.n ∉ P1.pg.used; rw [e4]; exact hu)⟩

/-- An `onerror` call that throws `y`, `svelte_boundary_reset_onerror` or another exception, while its boundary exists: `y` goes to the next enclosing boundary that
    is able to handle errors, or leaves the operation if there is none (`Passed` of Pkg16SpecialElements12Handle.lean), and the boundary creates and renders nothing. -/
theorem onerror_threw (h : Reach cfg P) (hf : Fails cfg P t s v P1) (hd : look t.b P.pg.root [] = some d) (ho : d.p.onerror P1.pg.env = .fn hn g) {C : Pg σ V X} {y : X}
    (hc : (P1.calling t v hn).during cfg P.pg.st.n (cfg.body hn v P.pg.st.n) = (C, some y)) {d' : Nd σ V X} (hd' : look t.b C.pg.root [] = some d') :
    Passed C.pg (P.step cfg s).pg d'.E t y ∧ (P.step cfg s).pg.resets = C.pg.resets ∧ (P.step cfg s).pg.used = C.pg.used ∧
      (P.step cfg s).calls = C.calls := by
  obtain ⟨t0, k, _, _⟩ := reach_good h
  have h1 := (task_calls h hf hd).1 hn g ho
  obtain ⟨_, f1, e1, _⟩ := hf.step k
  have h2 := (during_fine cfg (calling_kp (v := v) (hn := hn) f1.good (e1 ▸ hd)).good P.pg.st.n (cfg.body hn v P.pg.st.n)).1.good
  rw [hc] at h1 h2
  have h3 := settled_pg (afterCall cfg t (v, P.pg.st.n) (C, some y))
  rw [← h1] at h3
  have h4 : (P.step cfg s).pg = C.pg.raise t y := h3.1
  have h5 := raise_kp (t0 := t0) h2.wf t y
  exact ⟨by rw [h4]; exact raise_passed h2.wf t y hd', by rw [h4]; exact h5.resets, by rw [h4]; exact h5.used, h3.2.1⟩

/-- **`svelte-boundary.reset-onerror`**, the whole step: `onerror` calls the reset function that it received, and does not catch the exception. The step ends as for any
    exception of `onerror`: `svelte_boundary_reset_onerror` goes to the next enclosing boundary or leaves the operation. In the second case the page
    shows what it showed: the content is not created. -/
theorem onerror_reset_uncaught (h : Reach cfg P) (hf : Fails cfg P t s v P1) (hd : look t.b P.pg.root [] = some d)
    (ho : d.p.onerror P1.pg.env = .fn hn g) {k : Option X → Prog Unit σ X} (hb : cfg.body hn v P.pg.st.n = .reset P.pg.st.n k) (hk : k (some cfg.re) = .throw () cfg.re) :
    ∃ C : Pg σ V X, C.pg.root = P.pg.root ∧ C.pg.env = P1.pg.env ∧ Passed C.pg (P.step cfg s).pg d.E t cfg.re ∧
      (firstAble P1.pg.env d.E = none → (P.step cfg s).pg.root = P.pg.root) ∧
      ∃ n, (P.step cfg s).calls = P.calls ++ [⟨P.pg.st.n, n, false, .threw⟩] := by
  obtain ⟨t0, gd, _, hh⟩ := reach_good h
  obtain ⟨_, _, _, hu, hr⟩ := task_calls h hf hd
  obtain ⟨_, f1, e1, _, _, e4, e5, _, e7, _⟩ := hf.step gd
  have hd1 : look t.b P1.pg.root [] = some d := e1 ▸ hd
  have h1 := (calling_kp (v := v) (hn := hn) f1.good hd1).good
  have h2 : Good AnyOld t0 { P1.calling t v hn with busy := P.pg.st.n :: P1.busy } := busy_good h1 rfl rfl rfl rfl
  have h3 := (onerror_reset (cfg := cfg) h2 (r := P.pg.st.n) (b := t.b) hr (look_mem hd1) (by show P.pg.st.n ∉ P1.pg.used; rw [e4]; exact hu) (List.mem_cons_self ..) k).1
  rw [hk] at h3
  have hc : (P1.calling t v hn).during cfg P.pg.st.n (cfg.body hn v P.pg.st.n) =
      (((P1.calling t v hn).use P.pg.st.n).note P.pg.st.n .threw, some cfg.re) := by
    have h4 : exec cfg (.reset P.pg.st.n k) { P1.calling t v hn with busy := P.pg.st.n :: (P1.calling t v hn).busy } = _ := h3
    simp only [Pg.during, hb]
    rw [h4]
    rfl
  obtain ⟨h4, _, _, h7⟩ := onerror_threw h hf hd ho hc (d' := d) hd1
  refine ⟨((P1.calling t v hn).use P.pg.st.n).note P.pg.st.n .threw, e1, rfl, h4, fun hf => (h4.escaped hf).1.trans e1, ?_⟩
  apply Exists.intro
  rw [h7, note_none (by exact e7.trans hh)]
  show P1.calls ++ _ = _
  rw [e5]

/-! ## After an `onerror` call -/

/-- **`svelte-boundary.reset-after-onerror-throws`.** `onerror` threw `y`, and had not called the reset function that it received. After any further steps `l`, if the boundary exists and
    the function has still not been called, a call creates the content: it does not throw `svelte_boundary_reset_onerror`. `reset_creates` and `reset_again` say what the
    creation gives. -/
theorem after_onerror_threw (h : Reach cfg P) (hf : Fails cfg P t s v P1) (hd : look t.b P.pg.root [] = some d)
    (ho : d.p.onerror P1.pg.env = .fn hn g) {C : Pg σ V X} {y : X} (hc : (P1.calling t v hn).during cfg P.pg.st.n (cfg.body hn v P.pg.st.n) = (C, some y))
    (l : List (Stp σ X)) :
    let Q := (P.step cfg s).run cfg l
    (P.pg.st.n, t.b) ∈ Q.pg.resets ∧ (P.pg.st.n ∉ Q.pg.used → t.b ∈ Q.pg.root.bids →
      ∃ n z, (Q.step cfg (.call P.pg.st.n)).calls = Q.calls ++ [⟨P.pg.st.n, n, false, .created z⟩]) := by
  intro Q
  obtain ⟨t0, k, _, _⟩ := reach_good h
  obtain ⟨h1, _, _, _, hr⟩ := task_calls h hf hd
  obtain ⟨_, f1, e1, _⟩ := hf.step k
  have h2 := (during_fine cfg (calling_kp (v := v) (hn := hn) f1.good (e1 ▸ hd)).good P.pg.st.n (cfg.body hn v P.pg.st.n)).1
  replace h1 := h1 hn g ho
  rw [hc] at h1 h2
  have h3 := h2.trans (settled_fine (put_fine h2.good (raise_kp h2.good.wf t y)))
  have h4 : P.step cfg s = (C.put (C.pg.raise t y)).settled := h1
  rw [← h4] at h3
  have hr' : (P.pg.st.n, t.b) ∈ Q.pg.resets := (h3.trans (run_fine cfg l h3.good)).to.resets _ hr
  exact ⟨hr', fun hu hb => call_creates ((h.step s).run l) hr' hb hu⟩

/-! ## The `onerror` call of a hydrated boundary -/

/-- The page in which the microtask of the hydrated boundary `b` calls `onerror`, the function `hn`, with `v` and the reset function `r`; `l0` are the boundaries whose microtasks come later. -/
def Pg.waking (P : Pg σ V X) (l0 : List (Nat × Args X)) (b r : Nat) (v : X) (hn : String) : Pg σ V X :=
  { P with hyds := l0, pg := P.pg.emit (.onerror r b hn v r P.pg.root.dom) }

/-- **`svelte-boundary.reset-onerror`, `svelte-boundary.reset-after-onerror-throws`**, for a boundary `b` that was hydrated with its failed snippet: the microtask calls `onerror` with the reset function `r` of the snippet
    (that `r` is one of `b`: `hydrate_failed_reset`). No call of `r` during this call creates the content; if `r` was not called before and `b` exists at the end, the first one throws `svelte_boundary_reset_onerror` and the others warn. An exception `y`
    that the function throws goes to the next enclosing boundary, or leaves the microtask, and nothing is created or rendered. After it, and any steps `l`, a first call of `r` creates the content. -/
theorem hyd_calls (h : Reach cfg P) {b r : Nat} {l0 : List (Nat × Args X)} (hh : P.hyds = (b, v, r) :: l0) (hr : (r, b) ∈ P.pg.resets) (hd : look b P.pg.root [] = some d)
    (ho : d.p.onerror P.pg.env = .fn hn g) :
    ∃ C e l, (P.waking l0 b r v hn).during cfg r (cfg.body hn v r) = (C, e) ∧ C.calls = P.calls ++ l ∧
      (∀ y, .created y ∉ outs r l) ∧ (r ∉ P.pg.used → b ∈ C.pg.root.bids → outs r l = [] ∨ ∃ i, outs r l = .threw :: List.replicate i .warned) ∧
      (P.step cfg .hyd).calls = C.calls ∧ (e = none → (P.step cfg .hyd).pg = C.pg) ∧
      (∀ y, e = some y → ∀ d', look b C.pg.root [] = some d' → Passed C.pg (P.step cfg .hyd).pg d'.E ⟨r, b, v, .falsy⟩ y) ∧
      ∀ l', let Q := (P.step cfg .hyd).run cfg l'
        r ∉ Q.pg.used → b ∈ Q.pg.root.bids → ∃ n z, (Q.step cfg (.call r)).calls = Q.calls ++ [⟨r, n, false, .created z⟩] := by
  obtain ⟨t0, k, _, _⟩ := reach_good h
  have f0 : Fine AnyOld t0 P { P with hyds := l0 } := ⟨busy_good k rfl rfl rfl rfl, busy_to (.refl k) rfl rfl rfl rfl rfl⟩
  have f1 : Fine AnyOld t0 _ (P.waking l0 b r v hn) := same_fine f0.good (emit_kp f0.good.wf (e := .onerror r b hn v r P.pg.root.dom) rfl)
  obtain ⟨l, h1, h2, h3⟩ := during_calls (cfg := cfg) f1.good hr (cfg.body hn v r)
  have f2 := (during_fine cfg f1.good r (cfg.body hn v r)).1
  have hs : P.step cfg .hyd = (match (P.waking l0 b r v hn).during cfg r (cfg.body hn v r) with
      | (c, some y) => c.put (c.pg.raise ⟨r, b, v, .falsy⟩ y)
      | (c, none) => c).settled := by
    have hp : P.pg.root.props b = some d.p := props_of_look hd
    simp only [Pg.step, Pg.act, Pg.hyd, hh, Pg.notify, hp, ho, Pg.waking]
    generalize Pg.during cfg _ r (cfg.body hn v r) = c
    obtain ⟨c, _ | y⟩ := c <;> rfl
  have last : ∀ l', let Q := (P.step cfg .hyd).run cfg l'
      r ∉ Q.pg.used → b ∈ Q.pg.root.bids → ∃ n z, (Q.step cfg (.call r)).calls = Q.calls ++ [⟨r, n, false, .created z⟩] := fun l' hu hb =>
    call_creates ((h.step .hyd).run l') (((step_fine cfg k .hyd).trans (run_fine cfg l' (step_fine cfg k .hyd).good)).to.resets _ hr) hb hu
  generalize (P.waking l0 b r v hn).during cfg r (cfg.body hn v r) = c at h1 h2 h3 f2 hs ⊢
  obtain ⟨C, e⟩ := c
  refine ⟨C, e, l, rfl, h1, h2, h3, ?_, ?_, ?_, last⟩
  · rw [hs, (settled_pg _).2.1]
    cases e <;> rfl
  · rintro rfl
    rw [hs, (settled_pg _).1]
  · rintro y rfl d' hd'
    rw [hs, (settled_pg _).1]
    exact raise_passed f2.good.wf ⟨r, b, v, .falsy⟩ y hd'

end

/-- **`svelte-boundary.reset-after-onerror-throws`, `svelte-boundary.reset-onerror`**, for every page between two steps: no call of a reset function throws
    `svelte_boundary_reset_onerror`: only one during the onerror call does. -/
theorem never_threw {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) (r : Nat) :
    ∃ l, (P.step cfg (.call r)).calls = P.calls ++ l ∧ ∀ c ∈ l, c.out ≠ .threw := by
  obtain ⟨t0, k, hy, _⟩ := reach_good h
  obtain ⟨_, l, h1, h2⟩ := reset_fine cfg k r
  refine ⟨l, by rw [Pg.step, (settled_pg _).2.1]; exact h1, fun c hc e => ?_⟩
  have := (h2 c hc).1 e
  rw [hy] at this
  cases this

/-! ## Later calls -/

/-- **`svelte-boundary.reset-noop`.** A call of a reset function that has been called before, while its boundary exists, changes nothing on the page: not the instance, the state,
    the log or the queue; it only emits the warning, once (`Out.warned`). -/
theorem reset_noop {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) (hu : r ∈ P.pg.used) :
    (P.step cfg (.call r)).pg = P.pg ∧ (P.step cfg (.call r)).calls = P.calls ++ [⟨r, P.pg.st.log.length, false, .warned⟩] := by
  obtain ⟨t0, k, _, hh⟩ := reach_good h
  have h1 := reset_warned cfg k hr hb hu
  rw [Pg.step, (settled_pg _).1, (settled_pg _).2.1, Pg.act, h1, note_none hh]
  exact ⟨rfl, rfl⟩

/-- **`svelte-boundary.reset-noop`, `svelte-boundary.reset-destroyed`**, all calls of a reset function in a run, whoever makes them: event handlers, `onerror` functions, or teardown functions.
    In order, one call at most creates the content or throws; every later one only warns, until the boundary is destroyed; from then on every call does nothing, without the
    warning. The first word is that of a function that was never called while its boundary existed. -/
theorem calls_word {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) (r : Nat) :
    (∃ j, outs r P.calls = List.replicate j .ignored) ∨
      ∃ f i j, First f ∧ outs r P.calls = f :: (List.replicate i .warned ++ List.replicate j .ignored) := by
  obtain ⟨t0, k, _, _⟩ := reach_good h
  have := k.word r
  generalize decide (r ∈ P.pg.used) = u at this
  generalize outs r P.calls = w at this
  cases this with
  | unused j => exact .inl ⟨j, rfl⟩
  | used hf i j => exact .inr ⟨_, i, j, hf, rfl⟩

/-- After a call that found its boundary, whether it created the content or threw, the reset function counts as called. -/
theorem called_used {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : b ∈ P.pg.root.bids) (l : List (Stp σ X)) :
    r ∈ ((P.step cfg (.call r)).run cfg l).pg.used := by
  obtain ⟨t0, k, hy, _⟩ := reach_good h
  refine (run_fine cfg l (step_fine cfg k (.call r)).good).to.used _ ?_
  rw [Pg.step, (settled_pg _).1, Pg.act]
  by_cases hu : r ∈ P.pg.used
  · rw [reset_warned cfg k hr hb hu]; exact hu
  · rw [reset_created cfg k hr hb hu (by rw [hy]; simp)]
    show r ∈ ((P.use r).renew b).used
    rw [(renew_kp (t0 := t0) (P := P.use r) (k.wf.same rfl rfl) b).used]
    exact List.mem_cons_self ..

/-! ## Destroyed boundaries -/

/-- **`svelte-boundary.reset-destroyed`**, a call from outside: when the boundary has been destroyed or is being destroyed, now or before any further steps `l`, the
    call changes nothing on the page and does not warn. -/
theorem reset_destroyed {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : P.life b ≠ .alive) (l : List (Stp σ X)) :
    let Q := P.run cfg l
    (Q.step cfg (.call r)).pg = Q.pg ∧ (Q.step cfg (.call r)).calls = Q.calls ++ [⟨r, Q.pg.st.log.length, false, .ignored⟩] := by
  intro Q
  obtain ⟨t0, k, _, _⟩ := reach_good h
  have h1 := run_fine cfg l k
  have hb' : b ∉ P.pg.root.bids := fun hc => hb ((life_alive k).2 hc)
  obtain ⟨t1, k1, _, hh⟩ := reach_good (h.run l)
  have h2 := reset_ignored cfg k1 (h1.to.resets _ hr) (h1.to.gone k hr hb')
  rw [Pg.step, (settled_pg _).1, (settled_pg _).2.1, Pg.act, h2, note_none hh]
  exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
theorem settled_life {R : Pg σ V X} {b : Nat} (h1 : b ∈ R.dying) (h2 : b ∉ R.pg.root.bids) :
    if R.settled.pending.isSome then R.settled.life b = .dying else R.settled.life b = .dead := by
  cases hp : R.pending with
  | some q =>
    have h3 : R.settled = R := by simp [Pg.settled, hp]
    simp [h3, hp, Pg.life, h1]
  | none =>
    have h3 : R.settled = { R with dying := [], seen := R.pg.st.log.length } := by simp [Pg.settled, hp]
    have h4 : R.settled.pending = none := by rw [h3]; simp [Pg.pending, nextTd]
    rw [h4]
    simp [h3, Pg.life, h2]

/-- The boundaries that a write, a traversal, a commit or `unmount` destroys are being destroyed (`Life.dying`) as long as a teardown function has not returned; if there is none
    that has not run, they are destroyed. -/
theorem step_destroys {cfg : Prg σ V X} {P : Pg σ V X} {s : Step σ X} (hs : plain s = true) {b : Nat} (hb : b ∈ P.pg.root.bids)
    (hq : b ∉ (P.step cfg (.base s)).pg.root.bids) :
    if (P.step cfg (.base s)).pending.isSome then (P.step cfg (.base s)).life b = .dying else (P.step cfg (.base s)).life b = .dead := by
  have h1 : P.step cfg (.base s) = (P.put (P.pg.step cfg.toCfg s)).settled := by simp only [Pg.step, Pg.act, hs, ite_true]
  rw [h1] at hq ⊢
  have hq' : b ∉ (P.pg.step cfg.toCfg s).root.bids := by rw [(settled_pg _).1] at hq; exact hq
  exact settled_life (by simp [Pg.put, hb, hq']) hq'

omit [DecidableEq V] in
/-- **`svelte-boundary.reset-destroyed`**, a call in a teardown function: `cfg.tear v` is the next teardown function of a step that destroyed effects, and `b` is being destroyed or has been. When
    it calls the reset function, it goes on as if the call had not been there (`k none`), and only the record of the call is new: `Q'` is the page in which the function runs.
    It also holds for any call that the function makes later (`Q'` is any good page). -/
theorem teardown_reset {cfg : Prg σ V X} {t0 : T σ V X} {Q' : Pg σ V X} (h : Good Old t0 Q') {r b : Nat} (hr : (r, b) ∈ Q'.pg.resets) (hb : Q'.life b ≠ .alive)
    (k : Option X → Prog α σ X) : exec cfg (.reset r k) Q' = exec cfg (k none) (Q'.note r .ignored) ∧ (Q'.note r .ignored).pg = Q'.pg := by
  refine ⟨?_, rfl⟩
  simp only [exec, reset_ignored cfg h hr fun hc => hb ((life_alive h).2 hc)]

/-- **`svelte-boundary.reset-destroyed`**, all calls during and after the destruction of a boundary: from a page `P` in which it is being destroyed or has been, whatever the program does in the steps `l`,
    the teardown functions that are pending in `P` included, every call of the reset function does nothing: it creates no content, does not throw, and does not warn. -/
theorem destroyed_calls {cfg : Prg σ V X} {P : Pg σ V X} (h : Reach cfg P) {r b : Nat} (hr : (r, b) ∈ P.pg.resets) (hb : P.life b ≠ .alive) (l : List (Stp σ X)) :
    ∃ l', (P.run cfg l).calls = P.calls ++ l' ∧ ∀ c ∈ l', c.r = r → c.out = .ignored := by
  obtain ⟨t0, k, _, _⟩ := reach_good h
  have h1 := run_fine cfg l k
  have hb' : b ∉ P.pg.root.bids := fun hc => hb ((life_alive k).2 hc)
  obtain ⟨l', h2, h3⟩ := h1.to.calls
  refine ⟨l', h2, fun c hc e => ?_⟩
  cases ho : c.out with
  | ignored => rfl
  | _ =>
    obtain ⟨b', h4, h5⟩ := h3 c hc (by rw [ho]; simp)
    rw [e] at h4
    have := pair_unique h1.good h4 (h1.to.resets _ hr)
    subst this
    rcases h5 with h5 | h5
    · exact absurd h5 hb'
    · have := (k.key _ hr).2
      simp only at this
      omega

/-! ## Hydration -/

omit [DecidableEq V] in
/-- Every boundary of the instance for which the server rendered the failed snippet with `v` shows it, with `v` and the reset function with the number after its own. -/
def Marked (srv : Nat → Option X) : F σ V X → Prop
  | .nil => True
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => Marked srv nx
  | .elem _ _ k nx | .ife _ _ _ _ k nx => Marked srv k ∧ Marked srv nx
  | .bnd b _ _ _ _ m k nx => (∀ v, srv b = some v → m = .failed (v, b + 1)) ∧ Marked srv k ∧ Marked srv nx

omit [DecidableEq V] in
theorem hy_marked (srv : Nat → Option X) (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X), Marked srv (hy srv env t S ev s).2.1 := by
  intro t
  induction t with
  | nil => intro S ev s; trivial
  | lit _ nx ih => intro S ev s; exact ih S ev _
  | err nx ih =>
    intro S ev s
    cases ev with
    | none => exact ih S _ _
    | some a => exact ih S _ _
  | text f nx ih =>
    intro S ev s
    simp only [hy]
    split
    · trivial
    · exact ih S ev _
  | eff pre f nx ih =>
    intro S ev s
    simp only [hy]
    split
    · exact ih S ev _
    · split
      · trivial
      · exact ih S ev _
  | elem tag k nx ihk ih =>
    intro S ev s
    have h1 := ihk S ev s.next
    simp only [hy]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, trivial⟩
    · exact ⟨h1, ih S ev _⟩
  | ife c k nx ihk ih =>
    intro S ev s
    have h1 := ihk S ev s
    simp only [hy]
    split
    · trivial
    · exact ⟨trivial, ih S ev _⟩
    · split <;> rename_i he <;> rw [he] at h1
      · trivial
      · exact ⟨h1, ih S ev _⟩
  | bnd p sn k nx ihs ihk ih =>
    intro S ev s
    simp only [hy]
    split
    · next v hv =>
      split
      · trivial
      · next s' k' he =>
        refine ⟨fun w hw => by rw [hv] at hw; cases hw; rfl, ?_, ih S ev _⟩
        split at he
        · next j _ =>
          have := ihs j (s.n :: S) (some (v, s.n + 1)) s.next.next
          rw [he] at this
          exact this
        · cases he; trivial
    · next hv =>
      have h1 := ihk (s.n :: S) ev s.next
      split <;> rename_i he <;> rw [he] at h1
      · exact ⟨fun w hw => (by rw [hv] at hw; cases hw), h1, ih S ev _⟩
      · split
        · exact ⟨fun w hw => (by rw [hv] at hw; cases hw), trivial, ih S ev _⟩
        · trivial

omit [DecidableEq V] in
theorem marked_look {srv : Nat → Option X} {b : Nat} {v : X} (hv : srv b = some v) : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, Marked srv i → look b i S = some d →
    d.m = .failed (v, b + 1) ∧ (b, v, b + 1) ∈ fails i
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hm, h | .err _ _ nx, _, _, hm, h | .text _ _ _ _ nx, _, _, hm, h | .eff _ _ _ nx, _, _, hm, h => marked_look hv (i := nx) hm h
  | .elem _ _ k nx, S, d, hm, h | .ife _ _ _ _ k nx, S, d, hm, h => by
    simp only [look, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact ⟨(marked_look hv hm.1 h).1, List.mem_append_left _ (marked_look hv hm.1 h).2⟩
    · exact ⟨(marked_look hv hm.2 h).1, List.mem_append_right _ (marked_look hv hm.2 h).2⟩
  | .bnd c p sn t ev m k nx, S, d, hm, h => by
    simp only [look] at h
    split at h
    · next hc =>
      cases h; subst hc
      have := hm.1 v hv
      exact ⟨this, by simp [fails, this]⟩
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · have := marked_look hv hm.2.1 h
        exact ⟨this.1, List.mem_append_right _ (List.mem_append_left _ this.2)⟩
      · have := marked_look hv hm.2.2 h
        exact ⟨this.1, List.mem_append_right _ (List.mem_append_right _ this.2)⟩

omit [DecidableEq V] in
theorem hydrate_keep {srv : Nat → Option X} {env : σ} {t : T σ V X} {b r : Nat} {v : X} (h : (b, v, r) ∈ (hydrate srv env t).hyds) : (hydrate srv env t).keep.lookup r = some 0 := by
  simp only [hydrate] at h ⊢
  split at h
  · exact lookup_zero h
  · cases h

/-- **`svelte-boundary.hydrate.failed-reset`.** `b` is a boundary for which the server rendered the failed snippet with the value `v`; `d0` is this boundary after the hydration. It shows the nodes of
    the server, with the arguments `v` and the reset function `b + 1`, and the same function goes to `onerror` in a microtask. After any further steps `l`, if the
    boundary exists and the function has not been called, a call of it creates the content as `reset_creates` says, if the content does not throw (else see `reset_again`); and if the boundary still shows this failed snippet,
    all that it shows is removed, and none of the nodes of the server that the snippet had is in the document. -/
theorem hydrate_failed_reset {cfg : Prg σ V X} {srv : Nat → Option X} {env : σ} {t : T σ V X} {b : Nat} {v : X} (hv : srv b = some v) {d0 : Nd σ V X}
    (h0 : look b (hydrate srv env t).pg.root [] = some d0) :
    d0.m = .failed (v, b + 1) ∧ (b + 1, b) ∈ (hydrate srv env t).pg.resets ∧ (b, v, b + 1) ∈ (hydrate srv env t).hyds ∧
      ∀ l, let P := (hydrate srv env t).run cfg l
        b + 1 ∉ P.pg.used → ∀ d, look b P.pg.root [] = some d → ∀ s' k', mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill (P.split d.m d.k).2) = (s', k', none) →
          Anew P (P.step cfg (.call (b + 1))) (b + 1) b d .content (P.split d.m d.k).1 (P.split d.m d.k).2 k' none ∧
          (∀ S s, (mk P.pg.env d.t S d.ev s).2.1.bare = k'.bare) ∧ t.has (d.p, d.sn, d.t) ∧
          (d.m = .failed (v, b + 1) → P.split d.m d.k = (.nil, d.k) ∧
            ∀ i ∈ DN.ids.go d0.k.dom, i ∉ DN.ids.go (P.step cfg (.call (b + 1))).pg.root.dom) := by
  have hm := hy_marked srv env t [] none ⟨0, [], []⟩
  have key : d0.m = .failed (v, b + 1) ∧ (b + 1, b) ∈ (hydrate srv env t).pg.resets ∧ (b, v, b + 1) ∈ (hydrate srv env t).hyds := by
    simp only [hydrate] at h0 ⊢
    split at h0 <;> rename_i he <;> rw [he] at hm
    · obtain ⟨h1, h2⟩ := marked_look hv hm h0
      exact ⟨h1, List.mem_map.2 ⟨_, h2, rfl⟩, h2⟩
    · simp [look] at h0
  refine ⟨key.1, key.2.1, key.2.2, fun l => ?_⟩
  intro P hu d hd s' k' hk
  have g0 := hydrate_good srv env t
  have hP : Reach cfg P := ⟨env, t, l, .inr ⟨srv, rfl⟩⟩
  have g1 := run_fine cfg l (good_old g0)
  have hr : (b + 1, b) ∈ P.pg.resets := g1.to.resets _ key.2.1
  obtain ⟨h1, h2⟩ := reset_creates hP hr hu hd hk
  refine ⟨h1, fun S s => (h2 S s).1, content_of_component (cfg := cfg) (l := l) (.inr ⟨srv, rfl⟩) hd, fun hm' => ?_⟩
  have hsp : P.split d.m d.k = (.nil, d.k) := by
    obtain ⟨l1, hl1⟩ := g1.to.keep
    have hl2 : P.keep.lookup (b + 1) = some 0 := by
      show ((hydrate srv env t).run cfg l).keep.lookup (b + 1) = some 0
      rw [hl1, List.lookup_append, hydrate_keep key.2.2]
      rfl
    rw [hm']
    simp only [Pg.split, hl2, Option.getD_some, cut_zero]
  refine ⟨hsp, fun i hi hq => ?_⟩
  rw [hsp] at h1
  have g2 := (step_fine cfg g1.good (.call (b + 1))).good
  obtain ⟨T, a1, a2⟩ := ids_at (S := b :: d0.S) hi
  have a3 := at_look h0 a1
  have a4 := (g0.wf.inv.lt _ _ _ a3).1
  obtain ⟨T', b1, _⟩ := ids_at (S := []) hq
  have h3 : T' = T := by
    rcases g2.wf.inv.org i T' b1 with h | h
    · omega
    · exact (g0.wf.inv.uniq i T T' a3 h).symm
  subst h3
  rw [h1.dom] at hq
  rcases ids_fill g1.good.wf.nodup (S := []) (by simp) hq with h | ⟨T2, h, h'⟩
  · have := h1.new i (by simpa [F.dom] using h)
    have : (hydrate srv env t).pg.st.n ≤ P.pg.st.n := g1.to.grow.le
    omega
  · have h4 : T2 = T' := by
      rcases g1.good.wf.inv.org i T2 h with h5 | h5
      · omega
      · exact (g0.wf.inv.uniq i T' T2 a3 h5).symm
    subst h4
    exact h' (a2 _ (List.mem_cons_self ..))

end SvelteAsync.Pkg16SpecialElements13
