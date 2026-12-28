/-
  Annex D.7 (SvelteSSR), work package 00-front-26: a visit of the traversal changes no `$state` variable of an instance that
  exists (conformance.runtime.client).

  An `{#await}` and a boundary keep their state in `$state` variables of an instance (`awaitScript`, `bndScript`). So no visit
  of an effect, and no re-run of a block, changes which clause an `{#await}` shows or which mode a boundary has: only the
  machine does that where the document says so (`takes`, `hear`, `arrive`, `reveal`, `reset`, `task`), and writes of the program.

  * `inst_gets`: new content writes only variables of instances at or below its place.
  * `good_places`: the instances of a tree are at or below its place.
  * `stp_new`: a visit writes only variables of instances that it creates, at places where the tree has none.
  * `visit_keeps`: the values. `Pkg00Front26Examples.lean` checks for a component that the variables of its `{#await}` and of its
    boundary are at the place of an instance of the tree.
-/
import SvelteSSR.Pkg00Front26Run

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

mutual
/-- The places of the component instances of a tree. -/
def insts : Nd → List Path
  | .text _ => []
  | .el _ _ _ kids => instsL kids
  | .blk _ _ _ _ _ _ items => instsL items
  | .item _ _ _ _ kids => instsL kids
  | .inst L _ _ tpl _ => L :: instsL tpl

/-- `insts` of a list. -/
def instsL : List Nd → List Path
  | [] => []
  | n :: ns => insts n ++ instsL ns
end

/-- The place `P` is at `L` or below. -/
def Pre (L P : Path) : Prop := ∃ q, P = L ++ q

/-- The place `P` is in the fragment at `L` from position `i` on. -/
def PreF (L : Path) (i : Nat) (P : Path) : Prop := ∃ j q, i ≤ j ∧ P = L ++ j :: q

theorem PreF.pre {L P : Path} {i : Nat} (h : PreF L i P) : Pre L P := by obtain ⟨j, q, _, h⟩ := h; exact ⟨_, h⟩

theorem Pre.frag {L P : Path} {i : Nat} (h : Pre (L ++ [i]) P) : PreF L i P := by
  obtain ⟨q, h⟩ := h; exact ⟨i, q, Nat.le_refl _, by simpa using h⟩

theorem PreF.next {L P : Path} {i : Nat} (h : PreF L (i + 1) P) : PreF L i P := by
  obtain ⟨j, q, a, h⟩ := h; exact ⟨j, q, by omega, h⟩

theorem Pre.up {L P : Path} {k : Nat} (h : Pre (L ++ [k]) P) : Pre L P := by obtain ⟨q, h⟩ := h; exact ⟨k :: q, by simpa using h⟩

theorem pre_keys {L P : Path} {k k' : Nat} (h : Pre (L ++ [k]) P) (h' : Pre (L ++ [k']) P) : k = k' := by
  obtain ⟨q, rfl⟩ := h; obtain ⟨q', h'⟩ := h'; simp at h'; exact h'.1

theorem pre_sib {L P : Path} {i : Nat} (h : Pre (L ++ [i]) P) (h' : PreF L (i + 1) P) : False := by
  obtain ⟨q, rfl⟩ := h; obtain ⟨j, q', a, h'⟩ := h'; simp at h'; omega

theorem not_self {L : Path} {i : Nat} (h : PreF L i L) : False := by
  obtain ⟨j, q, _, h⟩ := h
  have := congrArg List.length h
  simp at this

/-! ## New content -/

theorem runSc_gets {L : Path} {s : Src} : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto), CE.get s ∈ (Pkg00Front22.runSc L j env ss S).ws → s.1 = L
  | [], _, _, _, h => by simp [Pkg00Front22.runSc] at h
  | .state e :: ss, j, env, S, h => by
    simp only [Pkg00Front22.runSc] at h
    rcases List.mem_cons.mp h with h | h
    · cases h; rfl
    · exact runSc_gets ss _ _ _ h
  | .derived e :: ss, j, env, S, h => runSc_gets ss (j + 1) _ S (by simpa only [Pkg00Front22.runSc] using h)
  | .log l e :: ss, j, env, S, h => runSc_gets ss (j + 1) _ _ (by simpa only [Pkg00Front22.runSc] using h)
  | .eff k l fn td :: ss, j, env, S, h => by
    cases k <;> exact runSc_gets ss (j + 1) _ _ (by simpa only [Pkg00Front22.runSc] using h)

theorem mkKeys_gets {L : Path} {s : Src} {f : Nat → Sto → Pkg00Front22.Made Nd} (hf : ∀ k S, CE.get s ∈ (f k S).ws → Pre (L ++ [k]) s.1) :
    ∀ (ks : List Nat) (S : Sto), CE.get s ∈ (Pkg00Front22.mkKeys f ks S).ws → ∃ k ∈ ks, Pre (L ++ [k]) s.1
  | [], _, h => by simp [Pkg00Front22.mkKeys] at h
  | k :: ks, S, h => by
    simp only [Pkg00Front22.mkKeys] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨k, List.mem_cons_self, hf k S h⟩
    · obtain ⟨j, hj, h⟩ := mkKeys_gets hf ks _ h; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩

theorem putVar_gets {b : Blk} {L : Path} {e : CE} {k : Nat} {v : V} {S : Sto} {s : Src} : CE.get s ∉ (putVar (b.var L e k) v k S).2 := by
  intro h
  cases hv : b.var L e k with
  | none => rw [hv] at h; simp [putVar] at h
  | some c =>
    rw [hv] at h
    obtain ⟨_, e', rfl⟩ := var_src hv
    simp [putVar] at h

mutual
/-- **New content writes only its own `$state` variables** (sec-instantiatefragment): those of instances at or below its place. -/
theorem inst_gets {s : Src} : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), CE.get s ∈ (Pkg00Front22.inst t L env S).ws → Pre L s.1
  | .text e, L, env, S, h => by simp [Pkg00Front22.inst] at h
  | .el tag as click kids, L, env, S, h => (inst_getsL kids L 0 env _ (by simpa only [Pkg00Front22.inst] using h)).pre
  | .ifb c a b, L, env, S, h => by
    simp only [Pkg00Front22.inst] at h
    split at h
    · exact (inst_getsL a _ 0 env _ h).pre.up
    · exact (inst_getsL b _ 0 env _ h).pre.up
  | .each keyed c body, L, env, S, h => by
    simp only [Pkg00Front22.inst] at h
    obtain ⟨k, _, h⟩ := mkKeys_gets (L := L) (fun k S h => by
      rcases List.mem_append.mp h with h | h
      · exact absurd h putVar_gets
      · exact (inst_getsL body (L ++ [k]) 0 _ _ h).pre) _ _ h
    exact h.up
  | .comp props script body, L, env, S, h => by
    simp only [Pkg00Front22.inst] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨[], by rw [runSc_gets script 0 _ _ h]; simp⟩
    · exact (inst_getsL body L 0 _ _ h).pre

theorem inst_getsL {s : Src} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), CE.get s ∈ (Pkg00Front22.instL ts L i env S).ws → PreF L i s.1
  | [], _, _, _, _, h => by simp [Pkg00Front22.instL] at h
  | t :: ts, L, i, env, S, h => by
    simp only [Pkg00Front22.instL] at h
    rcases List.mem_append.mp h with h | h
    · exact (inst_gets t _ env S h).frag
    · exact (inst_getsL ts L (i + 1) env _ h).next
end

/-! ## The places of a good tree -/

theorem mem_instsL {P : Path} : ∀ {ns : List Nd}, P ∈ instsL ns ↔ ∃ n ∈ ns, P ∈ insts n
  | [] => by simp [instsL]
  | n :: ns => by simp [instsL, mem_instsL (ns := ns)]

mutual
/-- The instances of a tree that represents the template node at `L` are at `L` or below. -/
theorem good_places {u : Bool} {S : Sto} {P : Path} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → P ∈ insts n → Pre L P
  | .text e, L, env, n, h, hp => by obtain ⟨r, rfl, _⟩ := h; simp [insts] at hp
  | .el tag as click kids, L, env, n, h, hp => by
    obtain ⟨rs, ns, rfl, _, h⟩ := h; exact (good_placesL kids L 0 env ns h hp).pre
  | .ifb c a b, L, env, n, h, hp => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨n0, hn0, hp⟩ := mem_instsL.mp hp
    obtain ⟨k, bo, s, h0, kids, rfl, hk⟩ := h.each n0 hn0
    split at hk
    · exact (good_placesL a _ 0 env kids hk hp).pre.up
    · exact (good_placesL b _ 0 env kids hk hp).pre.up
  | .each keyed c body, L, env, n, h, hp => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨n0, hn0, hp⟩ := mem_instsL.mp hp
    obtain ⟨k, bo, s, h0, kids, rfl, hk⟩ := h.each n0 hn0
    exact (good_placesL body _ 0 _ kids hk hp).pre.up
  | .comp props script body, L, env, n, h, hp => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨[], by simp⟩
    · exact (good_placesL body L 0 _ ns h hp).pre

theorem good_placesL {u : Bool} {S : Sto} {P : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd),
    GoodL u S ts L i env ns → P ∈ instsL ns → PreF L i P
  | [], _, _, _, ns, h, hp => by subst h; simp [instsL] at hp
  | t :: ts, L, i, env, ns, h, hp => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    rcases List.mem_append.mp hp with hp | hp
    · exact (good_places t _ env n h1 hp).frag
    · exact (good_placesL ts L (i + 1) env ns' h2 hp).next
end

/-! ## A visit -/

theorem setVars_gets {b : Blk} {L : Path} {e : CE} {v : V} {s : Src} : ∀ (ks : List Nat) (S : Sto), CE.get s ∉ (setVars b L e v ks S).2
  | [], S, h => by simp [setVars] at h
  | k :: ks, S, h => by
    simp only [setVars] at h
    rcases List.mem_append.mp h with h | h
    · cases hv : b.var L e k with
      | none => rw [hv] at h; cases h
      | some c =>
        rw [hv] at h
        obtain ⟨_, e', rfl⟩ := var_src hv
        have := set_ws h
        cases this
    · exact setVars_gets ks _ h

/-- What the lemmas need of the contents of a block. -/
def Below (L : Path) (items : List Nd) : Prop := ∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ ∀ P ∈ instsL kids, Pre (L ++ [k]) P

/-- A run of a block creates instances only in branches that were not there. -/
theorem runB_new {eager : Bool} {ea : Option Nat} {b : Blk} {L : Path} {env : Env} {born : Nat} {r : Rec} {items : List Nd} {S : Sto} {s : Src}
    (hi : Below L items) (h : CE.get s ∈ (runB eager ea b L env born r items S).ws) : Pre L s.1 ∧ s.1 ∉ instsL items := by
  simp only [runB] at h
  rcases List.mem_append.mp h with h | h
  · exact absurd h (setVars_gets _ _)
  · obtain ⟨k, hk, h⟩ := mkKeys_gets (L := L) (fun k S h => by
      simp only [mkItem] at h
      rcases List.mem_append.mp h with h | h
      · exact absurd h putVar_gets
      · exact (inst_getsL _ (L ++ [k]) 0 _ _ h).pre) _ _ h
    refine ⟨h.up, fun hm => ?_⟩
    obtain ⟨n, hn, hm⟩ := mem_instsL.mp hm
    obtain ⟨k', bo, sh, h0, kids, rfl, hp⟩ := hi n hn
    have := pre_keys h (hp _ hm)
    subst this
    have := (List.mem_filter.mp hk).2
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at this
    exact this _ hn rfl

/-- A visit in a branch. -/
theorem stpI_new {g : Option BName} {L : Path} {S : Sto} {s : Src} : ∀ (items : List Nd) (q : Res (List Nd)), Below L items → (items.map Nd.key).Nodup →
    (∀ n ∈ items, ∀ k born sh h kids, n = .item k born sh h kids → ∀ q, stpL g S kids = some q → CE.get s ∈ q.ws → Pre (L ++ [k]) s.1 ∧ s.1 ∉ instsL kids) →
    stpL g S items = some q → CE.get s ∈ q.ws → (∃ k ∈ items.map Nd.key, Pre (L ++ [k]) s.1) ∧ s.1 ∉ instsL items
  | [], q, _, _, _, h, _ => by cases h
  | n :: ns, q, hi, hn, ih, h, hs => by
    obtain ⟨k, born, sh, h0, kids, rfl, hk⟩ := hi n List.mem_cons_self
    obtain ⟨hk1, hn⟩ := List.nodup_cons.mp hn
    simp only [stpL] at h
    split at h
    · rename_i q1 h1
      cases h
      simp only [stp] at h1
      split at h1
      · cases h1
      · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨g1, g2⟩ := ih _ List.mem_cons_self k born sh h0 kids rfl q0 h2 hs
        refine ⟨⟨k, List.mem_cons_self, g1⟩, fun hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact g2 hm
        · obtain ⟨m, hm0, hm⟩ := mem_instsL.mp hm
          obtain ⟨k', b', s', h', kids', rfl, hp⟩ := hi m (List.mem_cons_of_mem _ hm0)
          have := pre_keys g1 (hp _ hm)
          subst this
          exact hk1 (List.mem_map.mpr ⟨_, hm0, rfl⟩)
    · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨j, hj, g1⟩, g2⟩ := stpI_new ns q0 (fun n hn => hi n (List.mem_cons_of_mem _ hn)) hn
        (fun n hn => ih n (List.mem_cons_of_mem _ hn)) h2 hs
      refine ⟨⟨j, List.mem_cons_of_mem _ hj, g1⟩, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · have := pre_keys g1 (hk _ hm)
        subst this
        exact hk1 hj
      · exact g2 hm

/-- A visit of a block or in it. -/
theorem stpB_new {g : Option BName} {b : Blk} {L : Path} {env : Env} {S : Sto} {s : Src} {born : Nat} {p : Bool} {r : Rec} {items : List Nd} {q : Res Nd}
    (hi : Below L items) (hn : (items.map Nd.key).Nodup)
    (ih : ∀ n ∈ items, ∀ k born sh h kids, n = .item k born sh h kids → ∀ q, stpL g S kids = some q → CE.get s ∈ q.ws → Pre (L ++ [k]) s.1 ∧ s.1 ∉ instsL kids)
    (hs : stp g S (.blk b L env born p r items) = some q) (h : CE.get s ∈ q.ws) : Pre L s.1 ∧ s.1 ∉ instsL items := by
  simp only [stp] at hs
  split at hs
  · cases hs; exact runB_new hi h
  · split at hs
    · split at hs
      · cases hs; exact runB_new hi h
      · cases hs; cases h
    · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨⟨k, _, g1⟩, g2⟩ := stpI_new items q0 hi hn ih h2 h
      exact ⟨g1.up, g2⟩

mutual
/-- **A visit writes `$state` variables only of instances that it creates** (sec-traverseeffecttree, sec-runeagerblocks): their places
    are at or below the place of the tree, and the tree has no instance there. -/
theorem stp_new {u : Bool} {g : Option BName} {S : Sto} {s : Src} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (q : Res Nd),
    Good u S t L env n → stp g S n = some q → CE.get s ∈ q.ws → Pre L s.1 ∧ s.1 ∉ insts n
  | .text e, L, env, n, q, h, hs, hw => by
    obtain ⟨r, rfl, _⟩ := h
    simp only [stp] at hs
    split at hs
    · cases hs; cases hw
    · cases hs
  | .el tag as click kids, L, env, n, q, h, hs, hw => by
    obtain ⟨rs, ns, rfl, _, h⟩ := h
    simp only [stp] at hs
    split at hs
    · cases hs; cases hw
    · obtain ⟨q0, h3, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨g1, g2⟩ := stp_newL kids L 0 env ns q0 h h3 hw
      exact ⟨g1.pre, g2⟩
  | .ifb c a b, L, env, n, q, h, hs, hw => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine stpB_new (fun n hn => ?_) (by rw [← keys_hd]; exact h.sel.nodup) (fun n hn k born sh h0 kids he q0 hq hw => ?_) hs hw
    · obtain ⟨k, bo, s, h0, kids, rfl, hk⟩ := h.each n hn
      refine ⟨k, bo, s, h0, kids, rfl, fun P hP => ?_⟩
      split at hk
      · exact (good_placesL a _ 0 env kids hk hP).pre
      · exact (good_placesL b _ 0 env kids hk hP).pre
    · obtain ⟨k', _, _, _, _, he', hk⟩ := h.each n hn
      rw [he] at he'
      cases he'
      split at hk
      · obtain ⟨g1, g2⟩ := stp_newL a _ 0 env kids q0 hk hq hw; exact ⟨g1.pre, g2⟩
      · obtain ⟨g1, g2⟩ := stp_newL b _ 0 env kids q0 hk hq hw; exact ⟨g1.pre, g2⟩
  | .each keyed c body, L, env, n, q, h, hs, hw => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine stpB_new (fun n hn => ?_) (by rw [← keys_hd]; exact h.sel.nodup) (fun n hn k born sh h0 kids he q0 hq hw => ?_) hs hw
    · obtain ⟨k, bo, s, h0, kids, rfl, hk⟩ := h.each n hn
      exact ⟨k, bo, s, h0, kids, rfl, fun P hP => (good_placesL body _ 0 _ kids hk hP).pre⟩
    · obtain ⟨k', _, _, _, _, he', hk⟩ := h.each n hn
      rw [he] at he'
      cases he'
      obtain ⟨g1, g2⟩ := stp_newL body _ 0 _ kids q0 hk hq hw
      exact ⟨g1.pre, g2⟩
  | .comp props script body, L, env, n, q, h, hs, hw => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h⟩ := h
    simp only [stp] at hs
    split at hs
    · cases hs; cases hw
    · split at hs
      · rename_i q0 h6
        cases hs
        obtain ⟨g1, g2⟩ := stp_newL body L 0 _ ns q0 h h6 hw
        refine ⟨g1.pre, fun hm => ?_⟩
        rcases List.mem_cons.mp hm with hm | hm
        · rw [hm] at g1; exact not_self g1
        · exact g2 hm
      · split at hs
        · cases hs; cases hw
        · cases hs

theorem stp_newL {u : Bool} {g : Option BName} {S : Sto} {s : Src} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (q : Res (List Nd)),
    GoodL u S ts L i env ns → stpL g S ns = some q → CE.get s ∈ q.ws → PreF L i s.1 ∧ s.1 ∉ instsL ns
  | [], _, _, _, ns, q, h, hs, _ => by subst h; cases hs
  | t :: ts, L, i, env, ns, q, h, hs, hw => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h3
      cases hs
      obtain ⟨g1, g2⟩ := stp_new t _ env n q0 h1 h3 hw
      refine ⟨g1.frag, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact g2 hm
      · exact pre_sib g1 (good_placesL ts L (i + 1) env ns' h2 hm)
    · obtain ⟨q0, h3, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨g1, g2⟩ := stp_newL ts L (i + 1) env ns' q0 h2 h3 hw
      refine ⟨g1.next, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact pre_sib (good_places t _ env n h1 hm) g1
      · exact g2 hm
end

/-- **A visit changes no `$state` variable of an instance that exists** (sec-traverseeffecttree, sec-runeagerblocks). -/
theorem visit_keeps {u : Bool} {t : Tm} {m : M} {g : Option BName} {q : Res Nd} (h : Inv u t m) (hs : stp g m.S m.t = some q) {s : Src}
    (hi : s.1 ∈ insts m.t) : q.S.val (CE.get s) = m.S.val (CE.get s) := by
  obtain ⟨g1, _, _⟩ := stp_ok h.wf t [] [] m.t q h.good hs
  exact src_kept g1 rfl fun hm => (stp_new t [] [] m.t q h.good hs hm).2 hi

end SvelteSSR.Pkg00Front26
