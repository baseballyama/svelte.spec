/-
  Annex D.1, package 07-reactivity-07: the order in which a traversal collects user effects (`trav_coll`).

  Clause references: sec-createeffect, sec-traverseeffecttree.
-/
import SvelteReactivity.Pkg07Reactivity07Deps

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-- From `s` to `t`, the user effects `l` have been created and appended to CollectedEffects, in tree order, below the
  position `p` and there below a child with a key that satisfies `K`. -/
structure NewU (s t : St V X) (p : List Nat) (K : Nat → Prop) (l : List Nat) : Prop where
  coll : t.coll = s.coll.map (· ++ l)
  ord : l.Pairwise (fun a b => Prec (t.effs a).path (t.effs b).path)
  mem : ∀ u ∈ l, s.next ≤ u ∧ u < t.next ∧ (t.effs u).kind = .user ∧ ∃ j q, (t.effs u).path = p ++ j :: q ∧ K j

theorem NewU.nil {s t : St V X} {p : List Nat} {K : Nat → Prop} (h : t.coll = s.coll) : NewU s t p K [] :=
  ⟨by rw [h]; cases s.coll <;> simp, List.Pairwise.nil, fun _ h => nomatch h⟩

theorem NewU.weaken {s t : St V X} {p : List Nat} {K K' : Nat → Prop} {l : List Nat} (h : NewU s t p K l) (hk : ∀ j, K j → K' j) :
    NewU s t p K' l :=
  ⟨h.coll, h.ord, fun u hu => let ⟨a, b, c, j, q, d, e⟩ := h.mem u hu; ⟨a, b, c, j, q, d, hk j e⟩⟩

/-- Below a child. -/
theorem NewU.down {s t : St V X} {p : List Nat} {k : Nat} {K : Nat → Prop} {l : List Nat} (h : NewU s t (p ++ [k]) K l) :
    NewU s t p (· = k) l :=
  ⟨h.coll, h.ord, fun u hu => let ⟨a, b, c, j, q, d, _⟩ := h.mem u hu; ⟨a, b, c, k, j :: q, by rw [d, List.append_assoc]; rfl, rfl⟩⟩

theorem NewU.trans {E F : Nat → Prop} {a b c : St V X} {p : List Nat} {K K' : Nat → Prop} {l l' : List Nat} (h1 : NewU a b p K l)
    (f1 : Fr g E a b) (h2 : NewU b c p K' l') (f2 : Fr g F b c) (hk : ∀ j j', K j → K' j' → j < j') :
    NewU a c p (fun j => K j ∨ K' j) (l ++ l') := by
  have hp : ∀ u ∈ l, (c.effs u).path = (b.effs u).path := fun u hu => (f2.stat u (h1.mem u hu).2.1).path
  refine ⟨by rw [h2.coll, h1.coll]; cases a.coll <;> simp, List.pairwise_append.mpr ⟨?_, h2.ord, fun u hu v hv => ?_⟩, fun u hu => ?_⟩
  · refine (List.Pairwise.and_mem.mp h1.ord).imp (fun {u v} h => ?_)
    rw [hp u h.1, hp v h.2.1]; exact h.2.2
  · obtain ⟨_, _, _, j, q, e1, k1⟩ := h1.mem u hu
    obtain ⟨_, _, _, j', q', e2, k2⟩ := h2.mem v hv
    rw [hp u hu, e1, e2]; exact (Left.sib p q q' (hk j j' k1 k2)).prec
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨x, y, z, j, q, e1, k1⟩ := h1.mem u hu
      exact ⟨x, Nat.lt_of_lt_of_le y f2.next, (f2.stat u y).kind.trans z, j, q, (hp u hu).trans e1, Or.inl k1⟩
    · obtain ⟨x, y, z, j, q, e1, k1⟩ := h2.mem u hu
      exact ⟨Nat.le_trans f1.next x, y, z, j, q, e1, Or.inr k1⟩

/-- A step that collects nothing, before. -/
theorem NewU.pre {E : Nat → Prop} {a b c : St V X} {p : List Nat} {K : Nat → Prop} {l : List Nat} (f1 : Fr g E a b) (hc : b.coll = a.coll)
    (h2 : NewU b c p K l) : NewU a c p K l :=
  ⟨by rw [h2.coll, hc], h2.ord, fun u hu => let ⟨x, y⟩ := h2.mem u hu; ⟨Nat.le_trans f1.next x, y⟩⟩

/-- A step that collects nothing, after. -/
theorem NewU.post {F : Nat → Prop} {a b c : St V X} {p : List Nat} {K : Nat → Prop} {l : List Nat} (h1 : NewU a b p K l) (f2 : Fr g F b c)
    (hc : c.coll = b.coll) : NewU a c p K l := by
  have hp : ∀ u ∈ l, SameS (b.effs u) (c.effs u) := fun u hu => f2.stat u (h1.mem u hu).2.1
  refine ⟨by rw [hc, h1.coll], ?_, fun u hu => ?_⟩
  · refine (List.Pairwise.and_mem.mp h1.ord).imp (fun {u v} h => ?_)
    rw [(hp u h.1).path, (hp v h.2.1).path]; exact h.2.2
  · obtain ⟨x, y, z, j, q, e1, k1⟩ := h1.mem u hu
    exact ⟨x, Nat.lt_of_lt_of_le y f2.next, (hp u hu).kind.trans z, j, q, (hp u hu).path.trans e1, k1⟩

theorem finish_coll (e : Nat) (r : Run V X) (s : St V X) : (finish e r s).coll = s.coll := by
  have h1 : ∀ t : St V X, (recheck e t).coll = t.coll := by
    intro t; unfold recheck; dsimp only; split <;> rfl
  have h2 : ∀ (r' : Run V X) (t : St V X), (selfInval e r' t).coll = t.coll := by
    intro r' t; unfold selfInval; dsimp only
    repeat' split
    all_goals rfl
  have h3 : ∀ (r' : Run V X) (t : St V X), (weaken e r' t).coll = t.coll := by
    intro r' t; unfold weaken; split <;> rfl
  unfold finish
  dsimp only
  exact ((h1 _).trans (h2 _ _)).trans (h3 _ _)

theorem write_coll (act : Option Nat) (i : Nat) (v : V) (s : St V X) : (write g act i v s).coll = s.coll := by
  unfold write; split
  · rfl
  · unfold mark; dsimp only
    split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem select_coll (e : Nat) (ks : List Nat) (s : St V X) : (select g e ks s).coll = s.coll := by
  have h0 : ∀ cs : List Nat, (revalid cs s).coll = s.coll := by
    intro cs; unfold revalid; dsimp only; split <;> rfl
  unfold select
  dsimp only
  split
  · split
    · rfl
    · exact h0 _
  · split
    · rfl
    · exact h0 _

theorem sortKeys_sorted (ks : List Nat) : (sortKeys ks).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- **The user effects that a function creates are collected in tree order.** -/
theorem exec_coll (hg : g.Acyclic) : ∀ (f : Fn V X) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e →
    ∃ l, NewU s (exec g f e r s).1 (s.effs e).path (fun j => (s.effs e).kind = .block ∨ (s.effs e).cnt ≤ j) l := by
  have ch : ∀ {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X}, (∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e →
      ∃ l, NewU s (exec g body e r s).1 (s.effs e).path (fun j => (s.effs e).kind = .block ∨ (s.effs e).cnt ≤ j) l) → kd ≠ .user → WF s → Live s e →
      (∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) → ((s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) →
      ∃ l, NewU s (child g kd nm body e k s).1 (s.effs e).path (· = k) l := by
    intro body kd nm e k s ih hu w he hk hc
    have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
    have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    obtain ⟨l, h⟩ := ih s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
    have hp : ((begin s.next (create kd nm body e k s)).effs s.next).path = (s.effs e).path ++ [k] := by
      rw [begin_self, create_new he.1]
    rw [hp] at h
    have g2 := exec_go hg body s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
    have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e k s))
      (begin s.next (create kd nm body e k s))).2 rfl (g2.live hl).1).go g2.2
    exact ⟨l, ((h.down.pre h1.1 rfl).post g3.1 (finish_coll _ _ _))⟩
  intro f
  induction f with
  | ret td => intro e r s _ _; exact ⟨[], NewU.nil rfl⟩
  | read sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    obtain ⟨l, h⟩ := ih (XM.get g sg s.ds).2 e
      (if (s.effs e).kind = .branch then r else { r with acc := recordX r.acc sg ((XM.get g sg s.ds).1.curVer sg) (XM.get g sg s.ds).2 }) _ h1.2 (h1.live he)
    exact ⟨l, h.pre h1.1 rfl⟩
  | readU sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    obtain ⟨l, h⟩ := ih (XM.get g sg s.ds).2 e r _ h1.2 (h1.live he)
    exact ⟨l, h.pre h1.1 rfl⟩
  | write i v next ih =>
    intro e r s w he
    have h0 := soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)
    have h1 := h0.go w
    obtain ⟨l, h⟩ := ih e (if g.srcEquals i v (s.ds.sval i) = false ∧ (s.effs e).kind ≠ .branch ∧
      ((write g (some e) i v s).effs e).status = .clean then { r with ws := r.ws ++ [i] } else r) _ h1.2 (h1.live he)
    rw [(h0.same e).path, (h0.same e).kind, (h0.same e).cnt] at h
    exact ⟨l, h.pre h1.1 (write_coll _ _ _ _)⟩
  | say l0 next ih =>
    intro e r s w he
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l0]).go w
    obtain ⟨l, h⟩ := ih e r _ h1.2 (h1.live he)
    exact ⟨l, h.pre h1.1 rfl⟩
  | look n k ih => intro e r s w he; exact ih _ e r s w he
  | elem n v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, n, v⟩])).go w
    obtain ⟨l, h⟩ := ih e r _ h1.2 (h1.live he)
    exact ⟨l, h.pre h1.1 rfl⟩
  | text n v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = n then { x with txt := v } else x))).go w
    obtain ⟨l, h⟩ := ih e r _ h1.2 (h1.live he)
    exact ⟨l, h.pre h1.1 rfl⟩
  | spawn kd nm body next ihb ihn =>
    intro e r s w he
    rw [exec_spawn]
    split
    · exact ihn e r s w he
    · rename_i hk
      -- the rest is below children with greater keys
      have rest : ∀ (t : St V X) (r' : Run V X) (l : List Nat), Go g (· = e) s t → NewU s t (s.effs e).path (· = (s.effs e).cnt) l →
          (t.effs s.next).parent = some e → (t.effs s.next).key = (s.effs e).cnt → Live t s.next →
          ∃ l, NewU s (exec g next e r' t).1 (s.effs e).path (fun j => (s.effs e).kind = .block ∨ (s.effs e).cnt ≤ j) l := by
        intro t r' l h1 hn hp hky hl
        have st := h1.1.stat e he.1
        obtain ⟨l', h⟩ := ihn e r' t h1.2 (h1.live he)
        rw [st.path, st.kind] at h
        have hc : (s.effs e).cnt < (t.effs e).cnt := by
          have := ((h1.2.par s.next hl.1 e hp).2.2 hl.2).2
          have := h1.2.cnt e (h1.live he).1 (by rw [st.kind]; exact hk) _ this
          rwa [hky] at this
        refine ⟨l ++ l', (hn.trans h1.1 h (exec_go hg next e r' t h1.2 (h1.live he)).1 (fun j j' a b => ?_)).weaken (fun j h => Or.inr ?_)⟩
        · rcases b with b | b
          · exact absurd b hk
          · omega
        · rcases h with h | h | h
          · omega
          · exact absurd h hk
          · omega
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have e1 : (enlist s.next (create .user nm body e (s.effs e).cnt s)).effs = (create .user nm body e (s.effs e).cnt s).effs ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).next = s.next + 1 ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).coll = s.coll.map (· ++ [s.next]) := by
          have hcc : (create .user nm body e (s.effs e).cnt s).coll = s.coll := rfl
          unfold enlist; split
          · rename_i l hl
            rw [hcc] at hl; rw [hl]; exact ⟨rfl, rfl, rfl⟩
          · rename_i hl
            rw [hcc] at hl; rw [hl]
            split <;> exact ⟨rfl, rfl, hl⟩
        refine rest _ r [s.next] h1 ⟨e1.2.2, List.pairwise_singleton _ _, fun u hu => ?_⟩ ?_ ?_ ⟨?_, ?_⟩
        · rw [List.mem_singleton] at hu; subst hu
          rw [e1.1, e1.2.1, create_new he.1]
          exact ⟨Nat.le_refl _, Nat.lt_succ_self _, rfl, (s.effs e).cnt, [], rfl, rfl⟩
        · rw [e1.1, create_new he.1]
        · rw [e1.1, create_new he.1]
        · rw [e1.2.1]; exact Nat.lt_succ_self _
        · rw [e1.1, create_new he.1]
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) (exec_go hg body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        obtain ⟨l, h2⟩ := ch (kd := kd) (nm := nm) ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        -- the child is live and keeps its place
        have g1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have hl : Live (begin s.next (create kd nm body e (s.effs e).cnt s)) s.next := by
          refine ⟨Nat.lt_succ_self _, ?_⟩
          rw [begin_self]; exact (create_live he.1).2
        have g2 := exec_go hg body s.next (Run.new (create kd nm body e (s.effs e).cnt s)) _ g1.2 hl
        have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e (s.effs e).cnt s))
          (begin s.next (create kd nm body e (s.effs e).cnt s))).2 rfl (g2.live hl).1).go g2.2
        have g4 := g2.seq g1.2 g3 hl
        have st := g4.1.stat s.next hl.1
        refine rest _ _ l h1 h2 ?_ ?_ (g4.live hl)
        · refine st.parent.trans ?_; rw [begin_self, create_new he.1]
        · refine st.key.trans ?_; rw [begin_self, create_new he.1]
  | pick ks content ih =>
    intro e r s w he
    rw [exec_pick]
    split
    · rename_i hk
      have : ∀ (l : List Nat) (s : St V X), l.Pairwise (· < ·) → WF s → Live s e → (s.effs e).kind = .block →
          ∃ m, NewU s (l.foldl (pickStep g content e) s) (s.effs e).path (· ∈ l) m := by
        intro l
        induction l with
        | nil => exact fun s _ _ _ _ => ⟨[], NewU.nil rfl⟩
        | cons k l ihl =>
          intro s hs w he hk
          rw [List.foldl_cons]
          have hs := List.pairwise_cons.mp hs
          have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
          have hk1 := (h1.1.stat e he.1).kind.trans hk
          have g2 := picks_go (fun k => exec_go hg (content k)) l h1.2 (h1.live he) hk1
          obtain ⟨m, h2⟩ := ihl _ hs.2 h1.2 (h1.live he) hk1
          rw [(h1.1.stat e he.1).path] at h2
          have : ∃ m, NewU s (pickStep g content e s k) (s.effs e).path (· = k) m := by
            unfold pickStep
            split
            · exact ⟨[], NewU.nil rfl⟩
            · rename_i hh
              exact ch (ih k) (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h)
          obtain ⟨m', h3⟩ := this
          exact ⟨m' ++ m, (h3.trans h1.1 h2 g2.1 (fun j j' a b => by rw [a]; exact hs.1 j' b)).weaken
            (fun j h => h.elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _))⟩
      obtain ⟨m, h⟩ := this (sortKeys ks) s (sortKeys_sorted ks) w he hk
      have g1 := picks_go (fun k => exec_go hg (content k)) (sortKeys ks) w he hk
      have g2 := select_go (g := g) e ks g1.2 (g1.live he)
      exact ⟨m, (h.post g2.1 (select_coll _ _ _)).weaken (fun _ _ => Or.inl hk)⟩
    · exact ⟨[], NewU.nil rfl⟩

theorem prep_same (e : Nat) (s : St V X) : (prep g e s).coll = s.coll ∧ (prep g e s).next = s.next := by
  unfold prep; dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- The user effects that a re-run creates are collected in tree order. -/
theorem rerun_coll (hg : g.Acyclic) (e : Nat) {s : St V X} (w : WF s) (he : Live s e) :
    ∃ l, NewU s (rerun g e s) (s.effs e).path (fun _ => True) l := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
  have h4 := (soft_finish (g := g) (E := (· = e)) (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).1 e
    (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2 rfl (h3.live (h2.live (h1.live he))).1).go h3.2
  have h12 := h1.seq w h2 he
  obtain ⟨l, h⟩ := exec_coll hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
  rw [(h12.1.stat e he.1).path] at h
  exact ⟨l, ((h.pre h12.1 (prep_same (g := g) e s).1).post h4.1 (finish_coll _ _ _)).weaken (fun _ _ => trivial)⟩

/-- A re-run of an effect that is not a block destroys the effects that were below it. -/
theorem rerun_drops (hg : g.Acyclic) {e : Nat} {s : St V X} (w : WF s) (he : Live s e) (hk : (s.effs e).kind ≠ .block) {c : Nat}
    (hc : c ∈ (s.effs e).kids) : ((rerun g e s).effs c).dead = true := by
  have hcs := (w.kid e he.1 c hc).1
  have h1 := prep_go (g := g) e w he
  have hd : ((prep g e s).effs c).dead = true := by
    have hce : c ≠ e := by have := (w.kidLt he.1 hc).1; omega
    unfold prep
    dsimp only
    rw [ite_eq_right hk, up_other _ hce]
    show ((destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))).effs c).dead = true
    unfold destroyAll
    dsimp only
    rw [ite_eq_left]
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨c, hc, desc_self _ _⟩)
  rw [rerun_eq]
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
  have h4 := (soft_finish (g := g) (E := (· = e)) (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).1 e
    (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2 rfl (h3.live (h2.live (h1.live he))).1).go h3.2
  have h5 := h2.seq h1.2 (h3.seq h2.2 h4 (h2.live (h1.live he))) (h1.live he)
  exact h5.1.dead c (Nat.lt_of_lt_of_le hcs h1.1.next) hd

/-! ### The order of CollectedEffects -/

/-- The state after the re-run of `e` in its visit. -/
def aft (g : XGraph V X Unit) (e : Nat) (s : St V X) : St V X := rerun g e (isDirty g e s).2

/-- What follows a visit. -/
theorem trace_fwd (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s → ∀ e sv, (e, sv) ∈ trace g n (w, s) →
    ∃ ks t w' m, TI (e :: w') sv ∧ Vis g e sv ks t ∧ TI (ks ++ w') t ∧ (trav g n (w, s)).2 = (trav g m (ks ++ w', t)).2 ∧
      Go g (Vd g m (ks ++ w', t)) t (trav g n (w, s)).2 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => nomatch h
  | succ n ih =>
    intro w s i e sv hm
    cases w with
    | nil => exact nomatch hm
    | cons a w =>
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf (i.lt a List.mem_cons_self)
      rw [trace_cons, heq] at hm
      rw [trav_cons, heq]
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact ⟨ks, t, w, n, i, h, h.ti i, rfl, trav_go hg n _ _ (h.ti i)⟩
      · exact ih _ t (h.ti i) e sv hm

/-- A new effect is below the effect that runs. -/
theorem Fr.new_anc {e : Nat} {s t : St V X} (h : Fr g (· = e) s t) (w : WF t) : ∀ (v : Nat), s.next ≤ v → v < t.next → Anc t e v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro h1 h2
    obtain ⟨_, p, hp, hh⟩ := h.new v h1 h2
    rcases hh with hh | hh
    · exact .step hp (by rw [show p = e from hh]; exact .refl)
    · have := (w.par v h2 p hp).1
      exact .step hp (ih p this hh (by omega))

/-- After the visit of `e`, everything that is visited is below `e` or right of it. -/
theorem trace_side (hg : g.Acyclic) {e : Nat} {p : List Nat} {n : Nat} {w : List Nat} {s : St V X} (i : TI w s)
    (h : ∀ x ∈ w, Anc s e x ∨ Left p (s.effs x).path) : ∀ x sx, (x, sx) ∈ trace g n (w, s) → Anc sx e x ∨ Left p (sx.effs x).path := by
  have := (trav_ind hg (P := fun w s => ∀ x ∈ w, Anc s e x ∨ Left p (s.effs x).path) (Q := fun x sx => Anc sx e x ∨ Left p (sx.effs x).path)
    (fun a w s1 ks t hi hp hv x hx => ?_) (fun a w s1 _ hp => hp a List.mem_cons_self) n w s i h).2.2
  · exact fun x sx hx => (this x sx hx).1
  · have fr := hv.go.1
    have ha := hi.lt a List.mem_cons_self
    have par : ∀ v < s1.next, (t.effs v).parent = (s1.effs v).parent := fun v hv => (fr.stat v hv).parent
    rcases List.mem_append.mp hx with hx | hx
    · rcases hv.ks with ⟨hks, _⟩ | ⟨hks, _⟩
      · rw [hks] at hx
        have hat := Nat.lt_of_lt_of_le ha fr.next
        obtain ⟨x1, x2, _⟩ := hv.go.2.kid a hat x hx
        rcases hp a List.mem_cons_self with h | h
        · exact Or.inl (.step x2 ((Anc.congr hi.wf par ha).mpr h))
        · right
          rw [(hv.go.2.par x x1 a x2).2.1, (fr.stat a ha).path]
          have := h.app [] [(t.effs x).key]
          rwa [List.append_nil] at this
      · rw [hks] at hx; exact nomatch hx
    · have hxl := hi.lt x (List.mem_cons_of_mem _ hx)
      rcases hp x (List.mem_cons_of_mem _ hx) with h | h
      · exact Or.inl ((Anc.congr hi.wf par hxl).mpr h)
      · right; rw [(fr.stat x hxl).path]; exact h

/-- How a user effect gets into CollectedEffects: the traversal visits it, or a visit creates it. -/
def Src (g : XGraph V X Unit) (tr : List (Nat × St V X)) (t : St V X) (u : Nat) : Prop :=
  (∃ su, (u, su) ∈ tr ∧ (su.effs u).dead = false) ∨
  ∃ b sb, (b, sb) ∈ tr ∧ Runs g b sb ∧ sb.next ≤ u ∧ u < (aft g b sb).next ∧ Anc t b u

/-- **The order of collected user effects.** `u` before `w` is tree order, except when `u` was created by the visit of an
  effect `b`, `w` is also below `b`, and either `b` is a block effect and `w` existed before its re-run, or `w` was
  created later in the traversal, by the visit of another effect below `b`. -/
def Ord (g : XGraph V X Unit) (tr : List (Nat × St V X)) (t : St V X) (u w : Nat) : Prop :=
  Prec (t.effs u).path (t.effs w).path ∨
  ∃ b sb, (b, sb) ∈ tr ∧ Runs g b sb ∧ sb.next ≤ u ∧ u < (aft g b sb).next ∧ Anc t b u ∧ Anc t b w ∧
    (((sb.effs b).kind = .block ∧ w < sb.next) ∨ (aft g b sb).next ≤ w)

theorem trav_coll (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s → ∀ L0, s.coll = some L0 → (∀ u ∈ L0, u < s.next) →
    ∃ L, (trav g n (w, s)).2.coll = some (L0 ++ L) ∧
      (∀ u ∈ L, u ∉ L0 ∧ u < (trav g n (w, s)).2.next ∧ ((trav g n (w, s)).2.effs u).kind = .user ∧
        Src g (trace g n (w, s)) (trav g n (w, s)).2 u) ∧
      L.Pairwise (Ord g (trace g n (w, s)) (trav g n (w, s)).2) := by
  intro n
  induction n with
  | zero => exact fun w s _ L0 h _ => ⟨[], by rw [List.append_nil]; exact h, (fun _ h => nomatch h), List.Pairwise.nil⟩
  | succ n ih =>
    intro w s i L0 h0 hL0
    cases w with
    | nil => exact ⟨[], by rw [List.append_nil]; exact h0, (fun _ h => nomatch h), List.Pairwise.nil⟩
    | cons e w =>
      have he := i.lt e List.mem_cons_self
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf he
      rw [trav_cons, trace_cons, heq]
      have it := h.ti i
      have fr := h.go.1
      have fin := trav_go hg n _ _ it
      generalize hT : (trav g n (ks ++ w, t)).2 = T at fin ⊢
      -- what this visit collects
      have now : ∃ L1, t.coll = some (L0 ++ L1) ∧ (∀ u ∈ L1, u ∉ L0 ∧ u < t.next ∧ (t.effs u).kind = .user ∧
          ((u = e ∧ (s.effs e).dead = false ∧ (s.effs e).kind = .user) ∨ (Runs g e s ∧ s.next ≤ u ∧ u < (aft g e s).next ∧ Anc t e u))) ∧
          L1.Pairwise (fun a b => Prec (t.effs a).path (t.effs b).path) := by
        by_cases hr : Runs g e s
        · have hrt := h.run hr
          have w1 := (isDirty_soft hg e s).go i.wf
          have hl : Live (isDirty g e s).2 e := w1.live ⟨he, hr.1⟩
          obtain ⟨l, hn⟩ := rerun_coll hg e w1.2 hl
          have hg1 := rerun_go (g := g) hg e w1.2 hl
          rw [← hrt] at hn hg1
          have hsn := (isDirty_same (g := g) e s).1
          refine ⟨l, by rw [hn.coll, (isDirty_same (g := g) e s).2.2.2, h0]; rfl, fun u hu => ?_, hn.ord⟩
          obtain ⟨a, b, c, _⟩ := hn.mem u hu
          refine ⟨fun h' => ?_, b, c, Or.inr ⟨hr, by rw [← hsn]; exact a, ?_, hg1.1.new_anc hg1.2 u a b⟩⟩
          · have := hL0 u h'; omega
          · show u < (rerun g e (isDirty g e s).2).next; rw [← hrt]; exact b
        · by_cases hu : (s.effs e).dead = false ∧ (s.effs e).kind = .user
          · have hc := h.user hu.1 hu.2
            rw [h0] at hc
            by_cases hce : L0.contains e = true
            · refine ⟨[], ?_, (fun _ h => nomatch h), List.Pairwise.nil⟩
              rw [hc, List.append_nil, Option.map_some, ite_eq_left hce]
            · refine ⟨[e], ?_, fun u hm => ?_, List.pairwise_singleton _ _⟩
              · rw [hc, Option.map_some, ite_eq_right hce]
              · rw [List.mem_singleton] at hm; subst hm
                exact ⟨fun h => hce (List.contains_iff_mem.mpr h), Nat.lt_of_lt_of_le he fr.next, (fr.stat u he).kind.trans hu.2, Or.inl ⟨rfl, hu⟩⟩
          · refine ⟨[], ?_, (fun _ h => nomatch h), List.Pairwise.nil⟩
            rw [List.append_nil]
            by_cases hk : (s.effs e).kind = .user
            · have hd : ¬ (s.effs e).dead = false := fun h => hu ⟨h, hk⟩
              rcases h.ks with ⟨_, h', _⟩ | ⟨_, hts, _⟩
              · exact absurd h' hd
              · rw [hts]; exact h0
            · rw [h.cl hk hr]; exact h0
      obtain ⟨L1, c1, m1, o1⟩ := now
      have hL1 : ∀ u ∈ L0 ++ L1, u < t.next := fun u hu => (List.mem_append.mp hu).elim
        (fun h => Nat.lt_of_lt_of_le (hL0 u h) fr.next) (fun h => (m1 u h).2.1)
      obtain ⟨L2, c2, m2, o2⟩ := ih (ks ++ w) t it (L0 ++ L1) c1 hL1
      rw [hT] at c2 m2 o2
      have parT : ∀ v < t.next, (T.effs v).parent = (t.effs v).parent := fun v hv => (fin.1.stat v hv).parent
      refine ⟨L1 ++ L2, by rw [c2, List.append_assoc], fun u hu => ?_, ?_⟩
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨a, b, c, d⟩ := m1 u hu
          refine ⟨a, Nat.lt_of_lt_of_le b fin.1.next, (fin.1.stat u b).kind.trans c, ?_⟩
          rcases d with ⟨rfl, d, _⟩ | ⟨d1, d2, d3, d4⟩
          · exact Or.inl ⟨s, List.mem_cons_self, d⟩
          · exact Or.inr ⟨e, s, List.mem_cons_self, d1, d2, d3, (Anc.congr it.wf parT b).mpr d4⟩
        · obtain ⟨a, b, c, d⟩ := m2 u hu
          refine ⟨fun h => a (List.mem_append_left _ h), b, c, ?_⟩
          rcases d with ⟨su, d, d'⟩ | ⟨b', sb, d, d'⟩
          · exact Or.inl ⟨su, List.mem_cons_of_mem _ d, d'⟩
          · exact Or.inr ⟨b', sb, List.mem_cons_of_mem _ d, d'⟩
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, fun u hu x hx => ?_⟩
        · refine (List.Pairwise.and_mem.mp o1).imp (fun {a b} hh => Or.inl ?_)
          rw [(fin.1.stat a (m1 a hh.1).2.1).path, (fin.1.stat b (m1 b hh.2.1).2.1).path]; exact hh.2.2
        · refine o2.imp (fun {a b} hh => hh.imp id (fun ⟨b', sb, d, d'⟩ => ⟨b', sb, List.mem_cons_of_mem _ d, d'⟩))
        · -- `u` is collected by this visit, `x` later
          obtain ⟨a1, a2, a3, a4⟩ := m1 u hu
          obtain ⟨b1, b2, b3, b4⟩ := m2 x hx
          have pu := (fin.1.stat u a2).path
          -- the positions of the later visits
          have side : ∀ y sy, (y, sy) ∈ trace g n (ks ++ w, t) → Anc sy e y ∨ Left (s.effs e).path (sy.effs y).path := by
            refine trace_side hg it (fun y hy => ?_)
            rcases List.mem_append.mp hy with hy | hy
            · left
              rcases h.ks with ⟨hks, _⟩ | ⟨hks, _⟩
              · rw [hks] at hy
                exact .step (h.go.2.kid e (Nat.lt_of_lt_of_le he fr.next) y hy).2.1 .refl
              · rw [hks] at hy; exact nomatch hy
            · right; rw [(fr.stat y (i.lt y (List.mem_cons_of_mem _ hy))).path]
              exact (List.pairwise_cons.mp i.ord).1 y hy
          -- a later visit whose effect is `x` or created it
          have lat : ∃ y sy, (y, sy) ∈ trace g n (ks ++ w, t) ∧ Anc T y x ∧ ((y = x ∧ (sy.effs x).dead = false) ∨ t.next ≤ x) := by
            rcases b4 with ⟨sx, d, d'⟩ | ⟨b', sb, d, _, d1, _, d2⟩
            · exact ⟨x, sx, d, .refl, Or.inl ⟨rfl, d'⟩⟩
            · exact ⟨b', sb, d, d2, Or.inr (Nat.le_trans (trace_stat hg it d).2.2.1 d1)⟩
          obtain ⟨y, sy, hy, hyx, hlat⟩ := lat
          obtain ⟨wy, hylt, hyn, hyst⟩ := trace_stat hg it hy
          -- from the visit of `y` to the end
          obtain ⟨_, t', _, _, _, vy, ty, _, fy⟩ := trace_fwd hg n _ _ it y sy hy
          rw [hT] at fy
          have styT : ∀ v < sy.next, SameS (sy.effs v) (T.effs v) := fun v hv =>
            (vy.go.1.stat v hv).trans (fy.1.stat v (Nat.lt_of_lt_of_le hv vy.go.1.next))
          have pyT : (T.effs y).path = (sy.effs y).path := (styT y hylt).path
          obtain ⟨q, hq, _⟩ := hyx.path fin.2 b2
          rw [pyT] at hq
          -- the position of `u`
          have hu' : ∃ r, (T.effs u).path = (s.effs e).path ++ r := by
            rcases a4 with ⟨rfl, _⟩ | ⟨_, _, _, d4⟩
            · exact ⟨[], by rw [pu, (fr.stat u he).path, List.append_nil]⟩
            · obtain ⟨r, hr, _⟩ := d4.path h.go.2 a2
              exact ⟨r, by rw [pu, hr, (fr.stat e he).path]⟩
          obtain ⟨r, hr⟩ := hu'
          rcases side y sy hy with hs | hs
          · -- `x` is below `e`
            have hexT : Anc T e x := by
              have : Anc T e y := (Anc.congr wy (fun v hv => (styT v hv).parent) hylt).mpr hs
              exact this.trans hyx
            rcases a4 with ⟨rfl, _, hk⟩ | ⟨d1, d2, d3, d4⟩
            · left
              refine hexT.prec fin.2 b2 (fun h' => ?_)
              subst h'; exact b1 (List.mem_append_right _ hu)
            · right
              refine ⟨e, s, List.mem_cons_self, d1, d2, d3, (Anc.congr it.wf parT a2).mpr d4, hexT, ?_⟩
              have hat : (aft g e s).next = t.next := by rw [h.run d1]; rfl
              rw [hat]
              by_cases hxt : t.next ≤ x
              · exact Or.inr hxt
              · left
                have hxt : x < t.next := by omega
                obtain ⟨rfl, hyd⟩ := hlat.resolve_right (by omega)
                -- a new user effect would have been collected already
                have hxs : y < s.next := by
                  refine Classical.byContradiction (fun hn => ?_)
                  have hky : (t.effs y).kind = .user := (fin.1.stat y hxt).kind.symm.trans b3
                  have := (fr.fresh y (by omega) hxt hky).2
                  unfold Listed at this; rw [c1] at this
                  exact b1 this
                refine ⟨Classical.byContradiction (fun hk => ?_), hxs⟩
                rcases hs.child with hh | ⟨c, hc1, hc2⟩
                · subst hh
                  have hky : (s.effs e).kind = .user := (fr.stat e he).kind.symm.trans ((fin.1.stat e hxt).kind.symm.trans b3)
                  exact d1.2.2.1 hky
                · have hcl := hc2.live wy ⟨hylt, hyd⟩
                  have hcs : c < s.next := Nat.lt_of_le_of_lt (hc2.le wy hylt) hxs
                  have hct : c < t.next := Nat.lt_of_lt_of_le hcs fr.next
                  have hcdt : (t.effs c).dead = false := by
                    cases hd : (t.effs c).dead with
                    | false => rfl
                    | true => exact absurd (((hyst c hct).2 hd).symm.trans hcl.2) (by decide)
                  have hcds : (s.effs c).dead = false := (live_mono fr hcs ⟨hct, hcdt⟩).2
                  have hcp : (s.effs c).parent = some e :=
                    (fr.stat c hcs).parent.symm.trans ((hyst c hct).1.parent.symm.trans hc1)
                  have hck := ((i.wf.par c hcs e hcp).2.2 hcds).2
                  have w1 := (isDirty_soft hg e s).go i.wf
                  have hsm := (isDirty_soft hg e s).same e
                  have := rerun_drops hg w1.2 (w1.live ⟨he, d1.1⟩) (by rw [hsm.kind]; exact hk) (c := c) (by rw [hsm.kids]; exact hck)
                  rw [← h.run d1, hcdt] at this
                  exact absurd this (by decide)
          · left
            rw [hr, hq]; exact (hs.app r q).prec

end SvelteReactivity.Pkg07Reactivity07
