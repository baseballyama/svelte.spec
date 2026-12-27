/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: the invariant of `Pkg11Bindings11Inv.lean` holds for every page that `run` gives (`run_inv`).
-/
import SvelteRender.Pkg11Bindings11Inv

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {S : Sys P}

/-! ## The first task of the list -/

/-- When a task runs, what must have run before it has run. -/
theorem Inv.before {t : Task} {ts : List Task} {g : G P} (h : Inv S (t :: ts) g) (hd : g.dead = false) (hn : S.need t ≤ g.done) :
    ∀ p ∈ S.before t, Met g.log p := by
  intro p hp
  have hr := (Rdy.append.1 (h.ready hd)).2
  rcases hr.1 p hp with h1 | h1
  · exact h1
  · have hw := h.waits p (by simpa using h1)
    have := need_before hp
    omega

/-- A task that has run leaves the list. -/
theorem Inv.drop {t : Task} {ts : List Task} {g : G P} (h : Inv S (t :: ts) g) (hr : g.dead = false → Ran g t) : Inv S ts g := by
  have hm : g.dead = false → Met g.log t := fun hd => by
    have := hr hd; cases t <;> first | exact this | trivial
  have sub : ∀ x, x ∈ g.wait ++ ts → x ∈ g.wait ++ t :: ts := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  refine ⟨h.els, fun hd x hx => ?_, h.ord, h.steps, fun x hx => h.valid x (sub x hx), h.waits, fun hd => (h.ready hd).remove (fun _ h => h) (hm hd), ?_,
    fun e i hx => h.fresh e i (sub _ hx), h.lisB, h.lisOn, h.lisOrd, h.lisHas, h.effB, h.effC, h.warned, h.prev, h.lisKind, h.lisNodup⟩
  · rcases h.all hd x hx with h1 | h1
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact .inl (List.mem_append_left _ h1)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inr (hr hd)
        · exact .inl (List.mem_append_right _ h1)
    · exact .inr h1
  · exact h.nodup.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self t ts))

/-- A task that has to wait. -/
theorem Inv.wait {t : Task} {ts : List Task} {g : G P} (h : Inv S (t :: ts) g) (hn : ¬ S.need t ≤ g.done) :
    Inv S ts { g with wait := g.wait ++ [t] } := by
  have e : (g.wait ++ [t]) ++ ts = g.wait ++ t :: ts := by simp
  refine ⟨h.els, by rw [e]; exact h.all, h.ord, h.steps, by rw [e]; exact h.valid, ?_, by rw [e]; exact h.ready, by rw [e]; exact h.nodup, by rw [e]; exact h.fresh,
    h.lisB, h.lisOn, h.lisOrd, h.lisHas, h.effB, h.effC, h.warned, h.prev, h.lisKind, h.lisNodup⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.waits x hx
  · rw [List.mem_singleton.1 hx]; exact Nat.lt_of_not_le hn

theorem fset_at {α : Type} (f : Nat → α) (e : Nat) (x : α) : fset f e x e = x := by simp [fset]

theorem fset_ne {α : Type} (f : Nat → α) {e e' : Nat} (x : α) (h : e' ≠ e) : fset f e x e' = f e' := by simp [fset, h]

theorem checkDeps_pl_of {g : G P} {id : EId} {q : Bool × St P}
    (h : (if g.ran id = true then checkDeps (upd S.graph) (g.deps id) g.st else (true, g.st)) = q) : PL g.st q.2 := by
  rw [← h]; split
  · exact checkDeps_pl (upd_pl _) _ _
  · exact .refl _

/-! ## The setup of a binding -/

theorem started_log (e i : Nat) (b : Bind P) (g : G P) : (started e i b g).log = g.log ++ [.setup e i] := by
  unfold started; split <;> rfl

theorem started_rest (e i : Nat) (b : Bind P) (g : G P) : (started e i b g).wait = g.wait ∧ (started e i b g).done = g.done ∧ (started e i b g).dead = g.dead ∧
    (started e i b g).effs = g.effs ∧ (started e i b g).warned = g.warned ∧ (started e i b g).st = g.st ∧ (started e i b g).prev = g.prev := by
  unfold started; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem started_lis (e i : Nat) (b : Bind P) (g : G P) (e' : Nat) :
    (started e i b g).lis e' = g.lis e' ++ (if e' = e then (match b.kind.event with | some t => [(t, Lis.bind i)] | none => []) else []) := by
  unfold started
  split
  · rename_i t ht
    show fset g.lis e _ e' = _
    by_cases h : e' = e
    · subst h; simp [fset, G.note, ht]
    · simp [fset_ne _ _ h, h, G.note]
  · rename_i ht
    show g.lis e' = _
    simp [ht]

theorem mem_started {e i : Nat} {b : Bind P} {g : G P} {e' : Nat} {x : String × Lis} (h : x ∈ (started e i b g).lis e') :
    x ∈ g.lis e' ∨ (e' = e ∧ ∃ t, x = (t, .bind i)) := by
  rw [started_lis] at h
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · by_cases he : e' = e
    · rw [ite_eq_left he] at h
      cases hk : b.kind.event with
      | none => simp [hk] at h
      | some t => simp only [hk, List.mem_singleton] at h; exact .inr ⟨he, t, h⟩
    · simp [he] at h

/-- The setup starts: the attributes are applied, and the steps have completed; no event attribute has a listener yet. -/
theorem started_inv {e i : Nat} {b : Bind P} {ts : List Task} {g : G P} (h : Inv S (.bind e i :: ts) g) (hd : g.dead = false)
    (hn : S.need (.bind e i) ≤ g.done) (hb : S.bindAt e i = some b) : Inv S ts (started e i b g) := by
  have hlog := started_log e i b g
  obtain ⟨hw, hdn, hdd, hef, hwa, hst, hpr⟩ := started_rest e i b g
  have hl := started_lis e i b g
  have hfresh : Ev.setup e i ∉ g.log := h.fresh e i (List.mem_append_right _ List.mem_cons_self)
  have sub : ∀ x, x ∈ g.log → x ∈ g.log ++ [Ev.setup e i] := fun x hx => List.mem_append_left _ hx
  have met : ∀ p, Met g.log p → Met (g.log ++ [Ev.setup e i]) p := by
    intro p hp; cases p <;> first | exact sub _ hp | trivial
  have back : ∀ e' i', Ev.setup e' i' ∈ g.log ++ [Ev.setup e i] → Ev.setup e' i' ∈ g.log ∨ (e' = e ∧ i' = i) := by
    intro e' i' hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl hx
    · simp only [List.mem_singleton, Ev.setup.injEq] at hx; exact .inr hx
  -- no event attribute of `e` has a listener
  have noOn : ∀ t k, (t, Lis.on k) ∉ g.lis e := by
    intro t k hm
    obtain ⟨el, he, hi, _⟩ := mem_binds hb
    exact hfresh (h.lisOn e t k hm (.bind e i) (by simp only [Sys.before, he, Option.map_some, Option.getD_some]; exact List.mem_map_of_mem hi))
  have subT : ∀ x, x ∈ g.wait ++ ts → x ∈ g.wait ++ .bind e i :: ts := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have nd := h.nodup
  constructor
  · rw [hst]; exact h.els
  · intro _ t ht
    rw [hw]
    rcases h.all hd t ht with h1 | h1
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact .inl (List.mem_append_left _ h1)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · refine .inr ?_
          show Ev.setup e i ∈ (started e i b g).log
          rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
        · exact .inl (List.mem_append_right _ h1)
    · refine .inr ?_
      cases t with
      | check => simp only [Ran, hef]; exact h1
      | attrs => simp only [Ran, hlog]; exact sub _ h1
      | bind => simp only [Ran, hlog]; exact sub _ h1
      | on e' k => obtain ⟨t', h2⟩ := h1; exact ⟨t', by rw [hl]; exact List.mem_append_left _ h2⟩
  · rw [hlog]
    refine h.ord.append fun pre x post hx => ?_
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hx
      obtain ⟨rfl, _⟩ := hx
      rw [List.append_nil]
      exact ⟨h.before hd hn (.attrs e) (by simp [Sys.before]), fun k hk => h.steps k (Nat.lt_of_lt_of_le hk hn)⟩
    | cons _ pre => simp at hx
  · intro k hk; rw [hlog]; rw [hdn] at hk; exact sub _ (h.steps k hk)
  · intro t ht; rw [hw] at ht; exact h.valid t (subT t ht)
  · rw [hw, hdn]; exact h.waits
  · intro _
    rw [hlog, hw]
    exact (h.ready hd).remove met (List.mem_append_right _ List.mem_cons_self)
  · rw [hw]; exact nd.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ ts))
  · intro e' i' hm hs
    rw [hlog] at hs; rw [hw] at hm
    rcases back e' i' hs with hs | ⟨rfl, rfl⟩
    · exact h.fresh e' i' (subT _ hm) hs
    · rw [List.nodup_append] at nd
      rcases List.mem_append.1 hm with hm | hm
      · exact nd.2.2 _ hm _ List.mem_cons_self rfl
      · exact (List.nodup_cons.1 nd.2.1).1 hm
  · intro e' t i' hm
    rw [hlog]
    rcases mem_started hm with hm | ⟨rfl, t', hx⟩
    · exact sub _ (h.lisB e' t i' hm)
    · simp only [Prod.mk.injEq, Lis.bind.injEq] at hx
      rw [hx.2]; exact List.mem_append_right _ List.mem_cons_self
  · intro e' t k hm p hp
    rw [hlog]
    rcases mem_started hm with hm | ⟨rfl, t', hx⟩
    · exact met p (h.lisOn e' t k hm p hp)
    · simp at hx
  · intro e' a t k c hx t' i' hm
    by_cases he : e' = e
    · subst he
      have hm : (t, Lis.on k) ∈ (started e' i b g).lis e' := by rw [hx]; simp
      rcases mem_started hm with hm | ⟨_, t', hx⟩
      · exact noOn t k hm
      · simp at hx
    · rw [hl, ite_eq_right he, List.append_nil] at hx
      exact h.lisOrd e' a t k c hx t' i' hm
  · intro e' i' b' t hs hb' ht
    rw [hlog] at hs; rw [hl]
    rcases back e' i' hs with hs | ⟨rfl, rfl⟩
    · exact List.mem_append_left _ (h.lisHas e' i' b' t hs hb' ht)
    · rw [hb] at hb'; cases hb'
      rw [ite_eq_left rfl, ht]; exact List.mem_append_right _ List.mem_cons_self
  · intro e' i' hm; rw [hef] at hm; rw [hlog]; exact sub _ (h.effB e' i' hm)
  · intro e' i' hm; rw [hef] at hm; exact h.effC e' i' hm
  · intro e' i' hm
    rw [hlog] at hm; rw [hwa]
    exact h.warned e' i' (by simpa using hm)
  · intro e'; rw [hpr, hlog]; exact (h.prev e').imp id (sub _)
  · intro e' t i' hm
    rw [hl] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact h.lisKind e' t i' hm
    · by_cases he : e' = e
      · rw [ite_eq_left he] at hm
        cases hk : b.kind.event with
        | none => simp [hk] at hm
        | some t' =>
          simp only [hk, List.mem_singleton, Prod.mk.injEq, Lis.bind.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨b, he ▸ hb, hk⟩
      · simp [he] at hm
  · intro e'
    rw [hl]
    by_cases he : e' = e
    · rw [ite_eq_left he]
      subst he
      cases hk : b.kind.event with
      | none => simpa using h.lisNodup e'
      | some t' =>
        unfold bindsOf
        rw [List.filterMap_append, List.nodup_append]
        refine ⟨h.lisNodup e', by simp, ?_⟩
        intro x hx y hy hxy
        simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hy
        obtain ⟨⟨t1, l1⟩, h1, h2⟩ := List.mem_filterMap.1 hx
        cases l1 with
        | on => simp at h2
        | bind j =>
          simp only [Option.some.injEq] at h2
          exact hfresh (h.lisB e' t1 i (by rw [← hy, ← hxy, ← h2]; exact h1))
    · simpa [he] using h.lisNodup e'

section
variable {call : Call P → G P → G P × Cmp P} (hc : CallOK call) {ts : List Task}
include hc

omit hc in
theorem elGet_elPut {e : Nat} {p q : String} {v : JV P} {g : G P} {ps : List (String × JV P)} (h : g.st.heap[e]? = some (.plain ps)) :
    elGet (elPut S e p v g) e q = if q = p then S.conv p v else elGet g e q := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  unfold elPut elGet
  simp only [h, List.getElem?_set_self hlt, lookup_putProp]
  split <;> rfl

omit hc in
theorem write_shows (k : Kind) (e : Nat) (v : JV P) {g : G P} {ps : List (String × JV P)} (h : g.st.heap[e]? = some (.plain ps)) :
    Shown S k v (elGet (k.write S e v g) e k.property) (elGet (k.write S e v g) e "type") := by
  unfold Kind.write
  cases k with
  | value =>
    simp only
    split
    · rename_i hn; exact .inr (.inr hn)
    · split
      · rename_i hv; exact .inr (.inl hv.symm)
      · refine .inl ?_
        rw [show Kind.value.property = "value" from rfl, elGet_elPut h, ite_eq_left rfl]
  | this => trivial
  | prop p ev t => simp only [Shown]; rw [elGet_elPut h, ite_eq_left rfl]
  | checked => simp only [Shown]; rw [elGet_elPut h, ite_eq_left rfl]

omit hc in
theorem write_log (k : Kind) (e : Nat) (v : JV P) (g : G P) : (k.write S e v g).log = g.log := by
  have : ∀ p, (elPut S e p v g).log = g.log := fun p => by unfold elPut; split <;> rfl
  unfold Kind.write
  split
  · split
    · rfl
    · split
      · rfl
      · exact this _
  · rfl
  · exact this _

/-- A binding effect that does not throw leaves the element showing what [[Get]] gave. (sec-bind-runtime-two-way) -/
theorem newEffect_shows {e i : Nat} {b : Bind P} {g : G P} (h : Inv S ts g) (hs : .setup e i ∈ g.log) (hb : S.bindAt e i = some b)
    (hd : (newEffect S call (.bind e i) g).dead = false) :
    ∃ a got, (newEffect S call (.bind e i) g).log = a ++ [.get e i (.ok got)] ∧
      Shown S b.kind got (elGet (newEffect S call (.bind e i) g) e b.kind.property) (elGet (newEffect S call (.bind e i) g) e "type") := by
  obtain ⟨el, he, _⟩ := mem_binds hb
  have h0 : Inv S ts ({ ({ g with effs := g.effs ++ [.bind e i] } : G P) with active := S.mode (.bind e i), run := {} } : G P) :=
    (effs_step hc h (id := .bind e i) hs).same (PL.refl _) rfl rfl rfl rfl rfl id rfl
  have h1 := bGet_step (S := S) hc b h0 hs
  obtain ⟨ps, hps⟩ := h1.inv.els e el he
  have key : ∀ q : G P × Cmp P, q = body S call (.bind e i) { ({ g with effs := g.effs ++ [.bind e i] } : G P) with active := S.mode (.bind e i), run := {} } →
      (newEffect S call (.bind e i) g).st = q.1.st ∧ (newEffect S call (.bind e i) g).log = q.1.log ∧ ∃ v, q.2 = .ok v := by
    rintro q rfl
    unfold newEffect runE at hd ⊢
    simp only at hd ⊢
    split at hd
    · rename_i v hv; exact ⟨rfl, rfl, v, hv⟩
    · simp at hd
  obtain ⟨k1, k2, v, k3⟩ := key _ rfl
  have hel : ∀ p, elGet (newEffect S call (.bind e i) g) e p = _ := fun p => by unfold elGet; rw [k1]
  rw [hel, hel, k2]
  simp only [body, hb, bindBody] at k3 ⊢
  split at k3
  · cases k3
  · rename_i got hgot
    refine ⟨(exec S call (S.getC b) { ({ g with effs := g.effs ++ [.bind e i] } : G P) with active := S.mode (.bind e i), run := {} }).1.log, got, ?_, write_shows b.kind e got hps⟩
    rw [write_log, ← hgot]; rfl

/-- What the setup does after it has started. -/
theorem setup_step {e i : Nat} {b : Bind P} {g : G P} (h : Inv S ts (started e i b g)) (hb : S.bindAt e i = some b) : Step' S ts (started e i b g) (setup S call e i b g) := by
  have hs : Ev.setup e i ∈ (started e i b g).log := by rw [started_log]; exact List.mem_append_right _ List.mem_cons_self
  have h1 := initial_step (S := S) hc (e := e) (i := i) b h hs
  unfold setup
  generalize hg1 : initial S call e i b (started e i b g) = g1 at h1 ⊢
  unfold finish
  simp only
  by_cases ht : (b.kind.twoWay && !g1.dead) = true
  · rw [ite_eq_left ht]
    have h2 := (newEffect_step (S := S) hc (id := .bind e i) h1.inv (h1.log _ hs)).1
    split
    · exact h1.weak.trans h2
    · rename_i hd
      refine h1.weak.trans (h2.trans (bound_step h2.inv ⟨h2.log _ (h1.log _ hs), fun b' hb' _ => ?_⟩).weak)
      rw [hb] at hb'; cases hb'
      exact newEffect_shows hc h1.inv (h1.log _ hs) hb (by simpa using hd)
  · rw [ite_eq_right ht]
    split
    · exact h1.weak
    · rename_i hd
      refine (h1.trans (bound_step h1.inv ⟨h1.log _ hs, fun b' hb' h2 => ?_⟩)).weak
      rw [hb] at hb'; cases hb'
      exact absurd (by simp [h2, hd]) ht

/-- What a task does. -/
structure Did (S : Sys P) (ts : List Task) (g g' : G P) : Prop where
  inv : Inv S ts g'
  log : ∀ x ∈ g.log, x ∈ g'.log
  done : g'.done = g.done

theorem runTask_step {t : Task} {g : G P} (h : Inv S (t :: ts) g) (hn : S.need t ≤ g.done) : Did S ts g (runTask S call t g) := by
  unfold runTask
  by_cases hd : g.dead = true
  · rw [ite_eq_left hd]; exact ⟨h.drop (by simp [hd]), fun _ h => h, rfl⟩
  · rw [ite_eq_right hd]
    have hd' : g.dead = false := by simpa using hd
    cases t with
    | check e i =>
      have h2 := newEffect_step (S := S) hc (id := .check e i) h (h.valid _ (List.mem_append_right _ List.mem_cons_self))
      exact ⟨h2.1.inv.drop (fun _ => h2.2.2), h2.1.log, h2.1.done⟩
    | attrs e =>
      have h2 := (newEffect_step (S := S) hc (id := .attrs e) h trivial).1
      refine ⟨h2.inv.drop fun hd2 => ?_, h2.log, h2.done⟩
      obtain ⟨el, he⟩ := h.valid (.attrs e) (List.mem_append_right _ List.mem_cons_self)
      have hb := (attrsBody_step (S := S) hc e el (g := { ({ g with effs := g.effs ++ [.attrs e] } : G P) with active := S.mode (.attrs e), run := {} })
        ((effs_step hc h (id := .attrs e) trivial).same (PL.refl _) rfl rfl rfl rfl rfl id rfl)).2
      show Ev.attrs e ∈ _
      simp only [newEffect, runE, body, he] at hd2 ⊢
      split at hd2
      · rename_i v hv; exact hb v hv
      · simp at hd2
    | bind e i =>
      obtain ⟨b, hb⟩ := h.valid (.bind e i) (List.mem_append_right _ List.mem_cons_self)
      simp only [hb]
      have h1 := started_inv h hd' hn hb
      have h2 := setup_step (S := S) hc h1 hb
      exact ⟨h2.inv, fun x hx => h2.log x (by rw [started_log]; exact List.mem_append_left _ hx), h2.done.trans (started_rest e i b g).2.1⟩
    | on e k =>
      have hm := h.before hd' hn
      obtain ⟨el, t, c, he, hit⟩ := h.valid (.on e k) (List.mem_append_right _ List.mem_cons_self)
      simp only [he, hit, Option.bind_some]
      suffices Inv S (.on e k :: ts) (g.listen e t (.on k)) from
        ⟨this.drop fun _ => ⟨t, by show _ ∈ fset g.lis e _ e; rw [fset_at]; exact List.mem_append_right _ List.mem_cons_self⟩, fun _ h => h, rfl⟩
      have h1 := h
      · skip
        have hl : ∀ e', (g.listen e t (.on k)).lis e' = g.lis e' ++ (if e' = e then [(t, Lis.on k)] else []) := by
          intro e'
          show fset g.lis e _ e' = _
          by_cases he : e' = e
          · subst he; simp [fset]
          · simp [fset_ne _ _ he, he]
        refine ⟨h1.els, fun hd t ht => (h1.all hd t ht).imp id fun hr => ?_, h1.ord, h1.steps, h1.valid, h1.waits, h1.ready, h1.nodup, h1.fresh, ?_, ?_, ?_, ?_, h1.effB, h1.effC, h1.warned, h1.prev, ?_, ?_⟩
        · cases t with
          | on e' k' => obtain ⟨t', h2⟩ := hr; exact ⟨t', by rw [hl]; exact List.mem_append_left _ h2⟩
          | _ => exact hr
        · intro e' t' i' hx
          rw [hl] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h1.lisB e' t' i' hx
          · split at hx <;> simp at hx
        · intro e' t' k' hx p hp
          rw [hl] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h1.lisOn e' t' k' hx p hp
          · split at hx
            · rename_i he
              simp only [List.mem_singleton, Prod.mk.injEq, Lis.on.injEq] at hx
              subst he; exact hm p hp
            · cases hx
        · intro e' a t' k' c' hx t2 i2 hmem
          rw [hl] at hx
          split at hx
          · obtain ⟨c2, y, rfl⟩ : ∃ c2 y, c' = c2 ++ [y] := by
              rcases List.eq_nil_or_concat c' with rfl | ⟨c2, y, rfl⟩
              · cases hmem
              · exact ⟨c2, y, by simp⟩
            have hx' : g.lis e' ++ [(t, Lis.on k)] = (a ++ (t', Lis.on k') :: c2) ++ [y] := by rw [hx]; simp
            obtain ⟨h3, h4⟩ := List.append_inj' hx' rfl
            rcases List.mem_append.1 hmem with hmem | hmem
            · exact h1.lisOrd e' a t' k' c2 h3 t2 i2 hmem
            · rw [← h4] at hmem; simp at hmem
          · rw [List.append_nil] at hx; exact h1.lisOrd e' a t' k' c' hx t2 i2 hmem
        · intro e' i' b t' hs hb ht
          rw [hl]; exact List.mem_append_left _ (h1.lisHas e' i' b t' hs hb ht)
        · intro e' t' i' hx
          rw [hl] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h1.lisKind e' t' i' hx
          · split at hx <;> simp at hx
        · intro e'
          have : bindsOf ((g.listen e t (.on k)).lis e') = bindsOf (g.lis e') := by
            rw [hl]; unfold bindsOf; rw [List.filterMap_append]; split <;> simp
          rw [this]; exact h1.lisNodup e'

theorem tryTask_step {t : Task} {g : G P} (h : Inv S (t :: ts) g) : Did S ts g (tryTask S call g t) := by
  unfold tryTask
  split
  · rename_i hn; exact runTask_step hc h hn
  · rename_i hn; exact ⟨h.wait hn, fun _ h => h, rfl⟩

omit hc in
theorem Did.trans {ts ts' : List Task} {a b c : G P} (h : Did S ts a b) (k : Did S ts' b c) : Did S ts' a c :=
  ⟨k.inv, fun x hx => k.log x (h.log x hx), k.done.trans h.done⟩

theorem tasks_step : ∀ (ts : List Task) {g : G P}, Inv S ts g → Did S [] g (ts.foldl (tryTask S call) g)
  | [], _, h => ⟨h, fun _ h => h, rfl⟩
  | t :: ts, _, h => by
    have h1 := tryTask_step (S := S) hc h
    exact h1.trans (tasks_step ts h1.inv)

/-! ## Flushes and operations -/

theorem visit_step {g : G P} (h : Inv S [] g) {id : EId} (hi : id ∈ g.effs) : Step S [] g (visit S call g id) := by
  have fits : ∀ st, EId.Fits S { g with st := st } id := by
    intro st; cases id with
    | check e i => exact h.effC e i hi
    | bind e i => exact h.effB e i hi
    | attrs | prog => trivial
  unfold visit
  simp only
  generalize hq : (if g.ran id = true then checkDeps (upd S.graph) (g.deps id) g.st else (true, g.st)) = q
  have h0 : Step S [] g { g with st := q.2 } := .same h (checkDeps_pl_of hq) rfl rfl rfl rfl rfl (fun h => h) rfl
  split
  · exact h0.trans (runE_step hc h0.inv (fits _))
  · exact h0

theorem visits_step : ∀ (ids : List EId) {g : G P}, Inv S [] g → (∀ id ∈ ids, id ∈ g.effs) → Step S [] g (ids.foldl (visit S call) g)
  | [], _, h, _ => .refl h
  | id :: ids, g, h, hi => by
    have h1 := visit_step (S := S) hc h (hi id List.mem_cons_self)
    exact h1.trans (visits_step ids h1.inv fun x hx => by rw [h1.effs]; exact hi x (List.mem_cons_of_mem _ hx))

theorem flush_step : ∀ (n : Nat) {g : G P}, Inv S [] g → Step S [] g (flush S call n g)
  | 0, _, h => .refl h
  | n + 1, g, h => by
    have h1 : Step S [] g (round S call g) := visits_step hc _ h fun id hid => by
      rcases List.mem_append.1 hid with hid | hid <;> exact (List.mem_filter.1 hid).1
    unfold flush
    simp only
    split
    · exact h1
    · exact h1.trans (flush_step n h1.inv)

theorem puts_step (e : Nat) : ∀ (ps : List (String × JV P)) {g : G P}, Inv S [] g → Step S [] g (ps.foldl (fun g x => elPut S e x.1 x.2 g) g)
  | [], _, h => .refl h
  | x :: ps, _, h => by
    have h1 := elPut_step (S := S) hc e x.1 x.2 h
    exact h1.trans (puts_step e ps h1.inv)

/-- Step `g.done` completes: its entry is added, and the tasks that wait have to be tried again. -/
theorem complete_inv {g : G P} (h : Inv S [] g) : Inv S g.wait { ({ g with done := g.done + 1 } : G P).note (.step g.done) with wait := [] } := by
  have sub : ∀ x, x ∈ g.log → x ∈ g.log ++ [Ev.step g.done] := fun x hx => List.mem_append_left _ hx
  have back : ∀ e' i', Ev.setup e' i' ∈ g.log ++ [Ev.step g.done] → Ev.setup e' i' ∈ g.log := fun e' i' hx => by simpa using hx
  have met : ∀ p, Met g.log p → Met (g.log ++ [Ev.step g.done]) p := by
    intro p hp; cases p <;> first | exact sub _ hp | trivial
  have ew : g.wait ++ [] = g.wait := List.append_nil _
  refine ⟨h.els, fun hd t ht => ?_, ?_, ?_, fun t ht => h.valid t (by rw [ew]; exact ht), by simp, fun hd => ?_, by have := h.nodup; rw [ew] at this; exact this,
    fun e i hm hs => h.fresh e i (by rw [ew]; exact hm) (back _ _ hs), fun e t i hm => sub _ (h.lisB e t i hm), fun e t k hm p hp => met p (h.lisOn e t k hm p hp),
    h.lisOrd, fun e i b t hs => h.lisHas e i b t (back _ _ hs), fun e i hm => sub _ (h.effB e i hm), h.effC, fun e i hm => h.warned e i (by simpa [G.note] using hm), fun e => (h.prev e).imp id (sub _), h.lisKind, h.lisNodup⟩
  · rcases h.all hd t ht with h1 | h1
    · rw [ew] at h1; exact .inl h1
    · refine .inr ?_
      cases t <;> first | exact sub _ h1 | exact h1
  · refine h.ord.append fun pre x post hx => ?_
    cases pre with
    | nil => simp only [List.nil_append, List.cons.injEq] at hx; obtain ⟨rfl, _⟩ := hx; trivial
    | cons _ pre => simp at hx
  · intro k hk
    have hk' : k < g.done + 1 := hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk | rfl
    · exact sub _ (h.steps k hk)
    · exact List.mem_append_right _ List.mem_cons_self
  · have := (h.ready hd).mono (S := S) met (d' := []) (by simp)
    rw [ew] at this; exact this

theorem step_inv {g : G P} (h : Inv S [] g) (o : Op P) : Inv S [] (g.step S call o) := by
  cases o with
  | code c => exact (exec_step hc c h).inv
  | user e ps t =>
    have h1 := puts_step (S := S) hc e ps h
    obtain ⟨l, hl⟩ := hc.fr (.fire e t) (ps.foldl (fun g x => elPut S e x.1 x.2 g) g)
    exact h1.inv.fr hl
  | flush => exact (flush_step hc 20 h).inv
  | settle =>
    simp only [G.step]
    split
    · rename_i x _
      split
      · exact h
      · have h1 := orDie_step (S := S) (exec_step hc x.2 h)
        unfold settle
        simp only
        split
        · exact h1.inv
        · exact (tasks_step hc _ (complete_inv hc h1.inv)).inv
    · exact h

end

/-! ## The plan of the template -/

theorem Rdy.flatten {log : List (Ev P)} : ∀ (ls : List (List Task)) (d : List Task), (∀ l ∈ ls, Rdy S log [] l) → Rdy S log d ls.flatten
  | [], _, _ => trivial
  | l :: ls, d, h => by
    rw [List.flatten_cons, Rdy.append]
    exact ⟨(h l List.mem_cons_self).mono (fun _ h => h) (by simp), Rdy.flatten ls _ fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem Rdy.of_before {log : List (Ev P)} : ∀ (l d : List Task), (∀ t ∈ l, ∀ p ∈ S.before t, p ∈ d) → Rdy S log d l
  | [], _, _ => trivial
  | t :: l, _, h => ⟨fun p hp => .inr (h t List.mem_cons_self p hp),
      Rdy.of_before l _ fun x hx p hp => List.mem_cons_of_mem _ (h x (List.mem_cons_of_mem _ hx) p hp)⟩

/-- The element of a task. -/
def Task.el : Task → Nat
  | .check e _ | .attrs e | .bind e _ | .on e _ => e

theorem planEl_el {e : Nat} {el : Elem P} {t : Task} (h : t ∈ S.planEl e el) : t.el = e := by
  unfold Sys.planEl at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
  · split at h
    · cases h
    · rcases List.mem_cons.1 h with rfl | h
      · rfl
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 h <;> rfl

theorem planEl_ready {log : List (Ev P)} {e : Nat} {el : Elem P} (he : S.els[e]? = some el) : Rdy S log [] (S.planEl e el) := by
  unfold Sys.planEl
  rw [Rdy.append]
  refine ⟨Rdy.of_before _ _ ?_, ?_⟩
  · intro t ht p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht; cases hp
  · split
    · trivial
    · refine ⟨by simp [Sys.before], ?_⟩
      rw [Rdy.append]
      refine ⟨Rdy.of_before _ _ ?_, Rdy.of_before _ _ ?_⟩
      · intro t ht p hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht
        simp only [Sys.before, List.mem_singleton] at hp; subst hp; exact List.mem_cons_self
      · intro t ht p hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht
        simp only [Sys.before, he, Option.map_some, Option.getD_some] at hp
        exact List.mem_append_left _ (List.mem_reverse.2 hp)

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp fun hne he => hne (hf _ _ he)

theorem binds_nodup (el : Elem P) : el.binds.Nodup := List.nodup_range.sublist List.filter_sublist

theorem planEl_nodup (e : Nat) (el : Elem P) : (S.planEl e el).Nodup := by
  unfold Sys.planEl
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (by simp) ((binds_nodup el).sublist List.filter_sublist), ?_, ?_⟩
  · split
    · exact List.nodup_nil
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨by simp, nodup_map_inj (by simp) (binds_nodup el), nodup_map_inj (by simp) (List.nodup_range.sublist List.filter_sublist), ?_⟩
      intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      simp
  · intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    split at hb
    · cases hb
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb <;> simp

theorem flatten_nodup : ∀ (l : List (Elem P)) (n : Nat), ((l.zipIdx n).map (fun x => S.planEl x.2 x.1)).flatten.Nodup ∧
    ∀ t ∈ ((l.zipIdx n).map (fun x => S.planEl x.2 x.1)).flatten, n ≤ t.el
  | [], _ => ⟨by simp, by simp⟩
  | el :: l, n => by
    obtain ⟨h1, h2⟩ := flatten_nodup l (n + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons]
    refine ⟨List.nodup_append.2 ⟨planEl_nodup n el, h1, ?_⟩, ?_⟩
    · intro a ha b hb he
      have := planEl_el ha; have h3 := h2 b hb; subst he; omega
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · rw [planEl_el ht]; exact Nat.le_refl _
      · have := h2 t ht; omega

theorem planEl_valid {e : Nat} {el : Elem P} (he : S.els[e]? = some el) : ∀ t ∈ S.planEl e el, S.Valid t := by
  intro t ht
  unfold Sys.planEl at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have := (List.mem_filter.1 hi).2
    cases hb : el.bindAt i with
    | none => simp [hb] at this
    | some b => exact ⟨el, b, he, hb, by simpa [hb] using this⟩
  · split at ht
    · cases ht
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨el, he⟩
      · rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
          obtain ⟨b, hb, _⟩ := bindAt_mem he hi
          exact ⟨b, hb⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
          have := (List.mem_filter.1 hi).2
          split at this
          · rename_i t h hit; exact ⟨el, t, h, he, hit⟩
          · cases this

theorem mem_plan {t : Task} (h : t ∈ S.plan) : ∃ e el, S.els[e]? = some el ∧ t ∈ S.planEl e el := by
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.1 h
  obtain ⟨⟨el, e⟩, hm, rfl⟩ := List.mem_map.1 hl
  exact ⟨e, el, List.mem_zipIdx_iff_getElem?.1 hm, ht⟩

theorem blank_inv : Inv S S.plan S.blank := by
  refine ⟨?_, fun _ t ht => .inl (by simpa [Sys.blank] using ht), ?_, by simp [Sys.blank], ?_, by simp [Sys.blank], fun _ => ?_, (flatten_nodup S.els 0).1, by simp [Sys.blank], by simp [Sys.blank], by simp [Sys.blank], ?_, by simp [Sys.blank],
    by simp [Sys.blank], by simp [Sys.blank], by simp [Sys.blank], fun _ => .inl rfl, by simp [Sys.blank], by simp [Sys.blank, bindsOf]⟩
  · intro e el he
    refine ⟨el.init, ?_⟩
    have hlt := (List.getElem?_eq_some_iff.1 he).1
    show (S.els.map (fun el => Obj.plain el.init) ++ _)[e]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, he]; rfl
  · intro pre x post h; simp [Sys.blank] at h
  · intro t ht
    obtain ⟨e, el, he, ht⟩ := mem_plan (S := S) (by simpa [Sys.blank] using ht)
    exact planEl_valid he t ht
  · refine Rdy.flatten _ _ fun l hl => ?_
    obtain ⟨⟨el, e⟩, hm, rfl⟩ := List.mem_map.1 hl
    exact planEl_ready (List.mem_zipIdx_iff_getElem?.1 hm)
  · intro e a t k b h; simp [Sys.blank] at h

theorem mount_inv {call : Call P → G P → G P × Cmp P} (hc : CallOK call) : Inv S [] (mount S call) := by
  have h := (tasks_step hc S.plan (orDie_step (exec_step hc S.script blank_inv)).inv).inv
  unfold mount
  refine ⟨h.els, fun hd t ht => (h.all hd t ht).imp id fun hr => ?_, h.ord, h.steps, h.valid, h.waits, h.ready, h.nodup, h.fresh, h.lisB, h.lisOn, h.lisOrd,
    h.lisHas, ?_, ?_, h.warned, h.prev, h.lisKind, h.lisNodup⟩
  · cases t <;> first | exact List.mem_append_left _ hr | exact hr
  all_goals
    intro e i hm
    rcases List.mem_append.1 hm with hm | hm
    · first | exact h.effB e i hm | exact h.effC e i hm
    · obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he

/-- Every page that `run` gives satisfies the invariant. -/
theorem run_inv (S : Sys P) (n : Nat) (ops : List (Op P)) : Inv S [] (run S n ops) := by
  unfold run
  suffices ∀ (ops : List (Op P)) (g : G P), Inv S [] g → Inv S [] (ops.foldl (G.step S (callN S n)) g) from this _ _ (mount_inv (callN_ok n))
  intro ops
  induction ops with
  | nil => intro _ h; exact h
  | cons o ops ih => intro g h; exact ih _ (step_inv (callN_ok n) h o)

end SvelteRender.Pkg11Bindings11
