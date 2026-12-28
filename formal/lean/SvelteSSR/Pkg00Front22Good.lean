/-
  Annex D.7 (SvelteSSR), work package 00-front-22: when a tree of the machine represents a component
  (conformance.runtime.client).

  `Good u S t L env n`: the node `n` has the shape of the template node `t` at `L` in the scope `env`, and each effect of it
  is one that the machine makes: what it read (`Hist`), and that it read nothing that changed since if nothing marks it
  (`Quiet`). `u` says whether a mark for the next batch counts, too: it does while user effects run and between batches.
  `good_map`: a change of the records keeps this if it does for each record; `good_move` is the case of the marks of a
  write. `inst_ok`: what the machine creates is good.
-/
import SvelteSSR.Pkg00Front22

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11

set_option autoImplicit false

/-! ## Records -/

/-- Nothing marks the effect: not in this batch and, with `u`, not for the next one. -/
def Quiet (u : Bool) (x : Eff) : Prop := x.st = .clean ∧ (u = true → x.nx.getD .clean = .clean)

/-- The record of a template effect or a block effect with the expression `e`: what it read at its last run, that `v` is the
    value of the expression unless one of them has a new version, and that they are up to date if nothing marks it. -/
structure RI (u : Bool) (S : Sto) (e : CE) (r : Rec) : Prop where
  same : r.e = e
  hist : Hist S r.x.deps e (· = r.v)
  held : Quiet u r.x → Held S r.x.deps

/-- The dependencies of a run of the effect that starts in the state `S`: `onMount`, `onDestroy` and actions have none. -/
def depsOf (s : Spec) (S : Sto) : Deps :=
  if s.k = .pre then (runFn (some s.t) false s.fn S).deps else if s.k = .user then (runFn (some s.t) true s.fn S).deps else []

/-- The record of another effect. If it has run, its dependencies are those of a run in an earlier state. -/
structure EI (u pre : Bool) (S : Sto) (x : ENd) : Prop where
  kind : (x.spec.k = .pre) ↔ pre = true
  known : ∀ d ∈ x.x.deps, Known x.e d.1
  ran : x.x.st ≠ .dirty → x.ran = true
  held : Quiet u x.x → Held S x.x.deps
  last : x.ran = true → ∃ S0, Wf S0 ∧ Grow S0 S ∧ x.x.deps = depsOf x.spec S0

theorem Held.nil (S : Sto) : Held S [] := fun _ h => by cases h

theorem Hist.of_held {S : Sto} {e : CE} {r : Sto × V × Deps} {S0 : Sto} (h : EvOk e S0 r) (hS : S = r.1) : Hist S r.2.2 e (· = r.2.1) := by
  subst hS
  exact ⟨fun d hd => Nat.le_of_eq (h.held d hd).1.symm, h.known, fun _ => ⟨h.sigs, h.val⟩⟩

theorem newRec_ok {S : Sto} (hw : Wf S) (u : Bool) (nm : String) (e : CE) : Step [] S (newRec nm e S).1 ∧
    RI u (newRec nm e S).1 e (newRec nm e S).2 ∧ (newRec nm e S).2.name = nm := by
  have h := run_ok (e := e) hw
  refine ⟨h.step, ⟨rfl, ?_, fun _ => h.held⟩, rfl⟩
  exact Hist.of_held h rfl

/-! ## Marks -/

theorem up_clean {s o : Stat} (h : s.up o = .clean) : s = .clean ∧ o = .clean := by
  unfold Stat.up at h; split at h
  · rename_i ho; rw [h] at ho; exact ⟨by simpa using ho, h⟩
  · rename_i ho; exact absurd (.inr h) ho

theorem mark_deps (p : Phase) (b : Bool) (S : Sto) (ws : List CE) (e : CE) (x : Eff) : (x.mark p b S ws e).deps = x.deps := by
  unfold Eff.mark; split
  · cases p <;> simp only <;> split <;> rfl
  · rfl

theorem mark_dirty {p : Phase} {b : Bool} {S : Sto} {ws : List CE} {e : CE} {x : Eff} (h : (x.mark p b S ws e).st ≠ .dirty) :
    x.st ≠ .dirty := by
  intro hd
  apply h
  unfold Eff.mark
  split
  · cases p <;> simp [hd, Stat.up]
  · exact hd

theorem mark_quiet {u : Bool} {p : Phase} {b : Bool} {S : Sto} {ws : List CE} {e : CE} {x : Eff} (hp : p = .user → u = true)
    (h : Quiet u (x.mark p b S ws e)) : hits S ws e x.deps = false ∧ Quiet u x := by
  unfold Eff.mark at h
  split at h
  · exfalso
    obtain ⟨h1, h2⟩ := h
    have hs : ∀ c : Prop, ∀ _ : Decidable c, (if c then Stat.dirty else Stat.maybe) ≠ .clean := by intro c _; split <;> simp
    cases p with
    | out => exact absurd (up_clean h1).1 (by simp)
    | trav => exact hs _ _ (up_clean h1).1
    | user =>
      simp only at h1 h2
      split at h1
      · rename_i hd; rw [hd] at h1; cases h1
      · rename_i hd; rw [ite_eq_right hd] at h2
        exact absurd (up_clean (h2 (hp rfl))).1 (by simp)
  · rename_i hh; exact ⟨by simpa using hh, h⟩

theorem ri_mark {u : Bool} {p : Phase} {S S' : Sto} {ws : List CE} {e : CE} {r : Rec} (hp : p = .user → u = true) (hw : Wf S)
    (k : Step ws S S') (h : RI u S e r) (b : Bool) : RI u S' e { r with x := r.x.mark p b S ws r.e } := by
  obtain ⟨he, h1, h2⟩ := h
  refine ⟨he, by simpa only [mark_deps] using h1.grow k.grow, fun hq => ?_⟩
  obtain ⟨q1, q2⟩ := mark_quiet hp hq
  simp only [mark_deps]
  exact hits_ok hw (he ▸ h1.known) q1 k (h2 q2)

theorem ei_mark {u pre : Bool} {p : Phase} {S S' : Sto} {ws : List CE} {x : ENd} (hp : p = .user → u = true) (hw : Wf S)
    (k : Step ws S S') (h : EI u pre S x) : EI u pre S' ((markM p S ws).e x) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, fun d hd => h1 d (by simpa only [markM, mark_deps] using hd), fun hd => h2 (mark_dirty hd), fun hq => ?_, fun hr => ?_⟩
  · obtain ⟨q1, q2⟩ := mark_quiet hp hq
    simp only [markM, mark_deps]
    exact hits_ok hw h1 q1 k (h3 q2)
  · obtain ⟨S0, a, b, c⟩ := h4 hr
    exact ⟨S0, a, b.trans k.grow, by simp only [markM, mark_deps]; exact c⟩

/-! ## Places -/

/-- An item variable of a block at `L` or below it. -/
def At (L : Path) (c : CE) : Prop := ∃ (s : Src) (e : CE) (a : Nat) (q : Path), c = .memo s e ∧ s.1 = L ++ a :: q

/-- An item variable of a block in the fragment at `L` from position `i` on. -/
def AtF (L : Path) (i : Nat) (c : CE) : Prop :=
  ∃ (s : Src) (e : CE) (j a : Nat) (q : Path), c = .memo s e ∧ i ≤ j ∧ s.1 = L ++ j :: a :: q

/-- A `$state` variable. -/
def IsGet (c : CE) : Prop := ∃ s, c = .get s

theorem AtF.at {L : Path} {i : Nat} {c : CE} (h : AtF L i c) : At L c := by
  obtain ⟨s, e, j, a, q, h1, _, h2⟩ := h; exact ⟨s, e, j, a :: q, h1, h2⟩

theorem At.frag {L : Path} {i : Nat} {c : CE} (h : At (L ++ [i]) c) : AtF L i c := by
  obtain ⟨s, e, a, q, h1, h2⟩ := h; exact ⟨s, e, i, a, q, h1, Nat.le_refl _, by simpa using h2⟩

theorem AtF.next {L : Path} {i : Nat} {c : CE} (h : AtF L (i + 1) c) : AtF L i c := by
  obtain ⟨s, e, j, a, q, h1, hj, h2⟩ := h; exact ⟨s, e, j, a, q, h1, by omega, h2⟩

theorem at_sib {L : Path} {i : Nat} {c : CE} (h : At (L ++ [i]) c) (h' : AtF L (i + 1) c) : False := by
  obtain ⟨s, e, a, q, rfl, h2⟩ := h
  obtain ⟨s', e', j, a', q', h1', hj, h2'⟩ := h'
  cases h1'
  rw [h2] at h2'
  simp at h2'
  omega

theorem at_keys {L : Path} {k k' : Nat} {c : CE} (h : At (L ++ [k]) c) (h' : At (L ++ [k']) c) : k = k' := by
  obtain ⟨s, e, a, q, rfl, h2⟩ := h
  obtain ⟨s', e', a', q', h1', h2'⟩ := h'
  cases h1'
  rw [h2] at h2'
  simp at h2'
  exact h2'.1

/-- What an operation in the item `k` of the block at `L` writes: `$state` variables, its variable, and those below. -/
def WK (L : Path) (k : Nat) (c : CE) : Prop := IsGet c ∨ (∃ e, c = .memo (L ++ [k], 0) e) ∨ At (L ++ [k]) c

theorem WK.at {L : Path} {k : Nat} {c : CE} (h : WK L k c) : IsGet c ∨ At L c := by
  rcases h with h | ⟨e, rfl⟩ | ⟨s, e, a, q, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨_, e, k, [], rfl, rfl⟩
  · exact .inr ⟨s, e, k, a :: q, h1, by simpa using h2⟩

theorem wk_at {L : Path} {k k' : Nat} {c : CE} (h : WK L k c) (h' : At (L ++ [k']) c) : k = k' := by
  rcases h with ⟨s, rfl⟩ | ⟨e, rfl⟩ | h
  · obtain ⟨_, _, _, _, h, _⟩ := h'; cases h
  · obtain ⟨s, e', a, q, h1, h2⟩ := h'; cases h1; simp at h2
  · exact at_keys h h'

theorem wk_var {L : Path} {k k' : Nat} {e : CE} (h : WK L k (.memo (L ++ [k'], 0) e)) : k = k' := by
  rcases h with ⟨s, h⟩ | ⟨e, h⟩ | ⟨s, e, a, q, h1, h2⟩
  · cases h
  · have := (CE.memo.injEq .. ▸ h).1; simpa using this.symm
  · cases h1; simp at h2

theorem src_kept {ws : List CE} {S S' : Sto} (h : Step ws S S') {c : CE} (hc : isSrc c = true) (hn : c ∉ ws) :
    S'.val c = S.val c := by
  refine h.grow.val c (h.keep c (.src hc) fun ⟨w, hw, hr⟩ => ?_).1
  cases hr with
  | self => exact hn hw
  | der hs _ _ _ => rw [hc] at hs; cases hs

theorem var_src {b : Blk} {L : Path} {e : CE} {k : Nat} {c : CE} (h : b.var L e k = some c) :
    isSrc c = true ∧ ∃ e, c = .memo (L ++ [k], 0) e := by
  cases b with
  | ifb _ _ => cases h
  | each keyed body =>
    cases keyed
    · cases h; exact ⟨rfl, _, rfl⟩
    · cases h

/-! ## Good trees -/

/-- What the document shows of a branch: its key, whether it is in the document, whether it is skipped. -/
def Nd.hd : Nd → Nat × Bool × Bool
  | .item k _ s h _ => (k, s, h)
  | _ => (0, false, false)

/-- The branches of a block that selected the keys `ks`: they are there, the others are skipped, and if the document does not
    wait for the commit, exactly the selected ones are in it, in their order. -/
structure Sel (ks : List Nat) (p : Bool) (hs : List (Nat × Bool × Bool)) : Prop where
  nodup : (hs.map (·.1)).Nodup
  has : ∀ k ∈ ks, k ∈ hs.map (·.1)
  skip : ∀ h ∈ hs, h.2.2 = !ks.contains h.1
  done : p = false → hs = ks.map fun k => (k, true, false)

/-- The block effect with its branches; `G` says what the content of a branch is. -/
structure BI (u : Bool) (S : Sto) (b : Blk) (L : Path) (e : CE) (G : Nat → List Nd → Prop) (p : Bool) (r : Rec)
    (items : List Nd) : Prop where
  own : RI u S e r
  each : ∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids
  sel : Sel (b.keys r.v.v) p (items.map Nd.hd)
  var : ∀ k ∈ b.keys r.v.v, ∀ c, b.var L e k = some c → (S.val c).v = r.v.v.nth k

/-- An attribute. -/
def AI (u : Bool) (S : Sto) (env : Env) (a : String × Exp) (r : Rec) : Prop := r.name = a.1 ∧ RI u S (a.2.close env) r

mutual
/-- The node represents the template node. -/
def Good (u : Bool) (S : Sto) : Tm → Path → Env → Nd → Prop
  | .text e, _, env, n => ∃ r, n = .text r ∧ RI u S (e.close env) r
  | .el tag as click kids, L, env, n => ∃ rs ns, n = .el (tag.name env) rs (closeOn env click) ns ∧
      All2 (AI u S env) as rs ∧ GoodL u S kids L 0 env ns
  | .ifb c a b, L, env, n => ∃ born p r items, n = .blk (.ifb a b) L env born p r items ∧
      BI u S (.ifb a b) L (c.close env) (fun k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns
        else GoodL u S b (L ++ [k]) 0 env ns) p r items
  | .each keyed c body, L, env, n => ∃ born p r items, n = .blk (.each keyed body) L env born p r items ∧
      BI u S (.each keyed body) L (c.close env)
        (fun k ns => GoodL u S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) ns) p r items
  | .comp props script body, L, env, n => ∃ born pres ns lates, n = .inst L born pres ns lates ∧
      pres.map (·.spec) = scriptEffs true L 0 (propEnv env props) script ∧
      lates.map (·.spec) = scriptEffs false L 0 (propEnv env props) script ∧
      (∀ x ∈ pres, EI u true S x) ∧ (∀ x ∈ lates, EI u false S x) ∧
      GoodL u S body L 0 (scriptEnv L (propEnv env props) script) ns

/-- `Good` for a fragment. -/
def GoodL (u : Bool) (S : Sto) : List Tm → Path → Nat → Env → List Nd → Prop
  | [], _, _, _, ns => ns = []
  | t :: ts, L, i, env, ns => ∃ n ns', ns = n :: ns' ∧ Good u S t (L ++ [i]) env n ∧ GoodL u S ts L (i + 1) env ns'
end

/-! ## A change of the records -/

theorem mapL_map (m : Mk) : ∀ ns : List Nd, mapL m ns = ns.map (Nd.map m)
  | [] => rfl
  | n :: ns => by rw [mapL, mapL_map m ns]; rfl

theorem hd_map (m : Mk) (n : Nd) : (n.map m).hd = n.hd := by cases n <;> rfl

theorem hd_mapL (m : Mk) (ns : List Nd) : (mapL m ns).map Nd.hd = ns.map Nd.hd := by
  rw [mapL_map, List.map_map]; exact List.map_congr_left fun n _ => hd_map m n

/-- The change keeps what is known about each record, for new signals. -/
structure MkOk (u u' : Bool) (S S' : Sto) (m : Mk) : Prop where
  r : ∀ e r, RI u S e r → RI u' S' e (m.r r) ∧ (m.r r).v = r.v ∧ (m.r r).name = r.name
  b : ∀ e r, RI u S e r → RI u' S' e (m.b r) ∧ (m.b r).v = r.v
  e : ∀ pre x, EI u pre S x → EI u' pre S' (m.e x) ∧ (m.e x).spec = x.spec

/-- The item variables with the property keep their values. -/
def Keep (S S' : Sto) (P : CE → Prop) : Prop := ∀ c, P c → isSrc c = true → (S'.val c).v = (S.val c).v

theorem Keep.sub {S S' : Sto} {P Q : CE → Prop} (h : Keep S S' P) (hq : ∀ c, Q c → P c) : Keep S S' Q := fun c hc => h c (hq c hc)

theorem all2_map {α β : Type} {R Q : α → β → Prop} {f : β → β} {as : List α} {bs : List β} (h : All2 R as bs)
    (hf : ∀ a b, R a b → Q a (f b)) : All2 Q as (bs.map f) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf _ _ h) ih

theorem bi_map {u u' : Bool} {S S' : Sto} {m : Mk} (hm : MkOk u u' S S' m) {b : Blk} {L : Path} {e : CE} {G G' : Nat → List Nd → Prop}
    {p : Bool} {r : Rec} {items : List Nd} (hv : Keep S S' (At L)) (h : BI u S b L e G p r items)
    (hG : ∀ k ns, G k ns → G' k (mapL m ns)) : BI u' S' b L e G' p (m.b r) (mapL m items) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a, av⟩ := hm.b e r h1
  refine ⟨a, fun n hn => ?_, by rw [hd_mapL, av]; exact h3, fun k hk c hc => ?_⟩
  · rw [mapL_map] at hn
    obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
    obtain ⟨k, born, s, h, kids, rfl, hg⟩ := h2 n0 hn0
    exact ⟨k, born, s, h, _, rfl, hG k kids hg⟩
  · rw [av] at hk ⊢
    obtain ⟨hs, e', rfl⟩ := var_src hc
    rw [hv _ ⟨_, e', k, [], rfl, rfl⟩ hs]
    exact h4 k hk _ hc

mutual
/-- **A change of the records keeps the tree good** if it keeps each record so. -/
theorem good_map {u u' : Bool} {S S' : Sto} {m : Mk} (hm : MkOk u u' S S' m) : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd),
    Keep S S' (At L) → Good u S t L env n → Good u' S' t L env (n.map m)
  | .text e, L, env, n, _, h => by
    obtain ⟨r, rfl, h⟩ := h; exact ⟨_, rfl, (hm.r _ _ h).1⟩
  | .el tag as click kids, L, env, n, hv, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, all2_map h1 fun a r h => ⟨(hm.r _ _ h.2).2.2.trans h.1, (hm.r _ _ h.2).1⟩,
      good_mapL hm kids L 0 env ns (hv.sub fun _ => AtF.at) h2⟩
  | .ifb c a b, L, env, n, hv, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ⟨born, p, _, _, rfl, bi_map hm hv h fun k ns hk => ?_⟩
    have hv' : Keep S S' (AtF (L ++ [k]) 0) := hv.sub fun c hc => by
      obtain ⟨s, e, a, q, h1, h2⟩ := hc.at; exact ⟨s, e, k, a :: q, h1, by simpa using h2⟩
    split at hk
    · rename_i h0; rw [ite_eq_left h0]; exact good_mapL hm a _ 0 env ns hv' hk
    · rename_i h0; rw [ite_eq_right h0]; exact good_mapL hm b _ 0 env ns hv' hk
  | .each keyed c body, L, env, n, hv, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ⟨born, p, _, _, rfl, bi_map hm hv h fun k ns hk => good_mapL hm body _ 0 _ ns (hv.sub fun c hc => ?_) hk⟩
    obtain ⟨s, e, a, q, h1, h2⟩ := hc.at; exact ⟨s, e, k, a :: q, h1, by simpa using h2⟩
  | .comp props script body, L, env, n, hv, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    refine ⟨born, _, _, _, rfl, ?_, ?_, ?_, ?_, good_mapL hm body L 0 _ ns (hv.sub fun _ => AtF.at) h5⟩
    · rw [← h1, List.map_map]; exact List.map_congr_left fun x hx => (hm.e _ x (h3 x hx)).2
    · rw [← h2, List.map_map]; exact List.map_congr_left fun x hx => (hm.e _ x (h4 x hx)).2
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hm.e _ y (h3 y hy)).1
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hm.e _ y (h4 y hy)).1

theorem good_mapL {u u' : Bool} {S S' : Sto} {m : Mk} (hm : MkOk u u' S S' m) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env)
    (ns : List Nd), Keep S S' (AtF L i) → GoodL u S ts L i env ns → GoodL u' S' ts L i env (mapL m ns)
  | [], _, _, _, ns, _, h => by subst h; rfl
  | t :: ts, L, i, env, ns, hv, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, good_map hm t _ env n (hv.sub fun _ => At.frag) h1,
      good_mapL hm ts L (i + 1) env ns' (hv.sub fun _ => AtF.next) h2⟩
end

theorem mark_ok {u : Bool} {p : Phase} {S S' : Sto} {ws : List CE} (hp : p = .user → u = true) (hw : Wf S) (k : Step ws S S') :
    MkOk u u S S' (markM p S ws) :=
  ⟨fun _ _ h => ⟨ri_mark hp hw k h _, rfl, rfl⟩, fun _ _ h => ⟨ri_mark hp hw k h _, rfl⟩, fun _ _ h => ⟨ei_mark hp hw k h, rfl⟩⟩

theorem step_keep {ws : List CE} {S S' : Sto} (k : Step ws S S') {P : CE → Prop} (h : ∀ c ∈ ws, ¬ P c) : Keep S S' P :=
  fun c hc hs => by rw [src_kept k hs fun hm => h c hm hc]

/-- **The marks of a write keep the tree good** (sec-markreactions): an effect that depends on what was written is marked. -/
theorem good_move {u : Bool} {p : Phase} {S S' : Sto} {ws : List CE} (hp : p = .user → u = true) (hw : Wf S) (k : Step ws S S')
    {t : Tm} {L : Path} {env : Env} {n : Nd} (hn : ∀ c ∈ ws, ¬ At L c) (h : Good u S t L env n) :
    Good u S' t L env (n.map (markM p S ws)) := good_map (mark_ok hp hw k) t L env n (step_keep k hn) h

theorem good_moveL {u : Bool} {p : Phase} {S S' : Sto} {ws : List CE} (hp : p = .user → u = true) (hw : Wf S) (k : Step ws S S')
    {ts : List Tm} {L : Path} {i : Nat} {env : Env} {ns : List Nd} (hn : ∀ c ∈ ws, ¬ AtF L i c) (h : GoodL u S ts L i env ns) :
    GoodL u S' ts L i env (mapL (markM p S ws) ns) := good_mapL (mark_ok hp hw k) ts L i env ns (step_keep k hn) h

theorem not_at_get {L : Path} {c : CE} (h : IsGet c) : ¬ At L c := by
  obtain ⟨s, rfl⟩ := h; rintro ⟨_, _, _, _, h, _⟩; cases h

/-! ## Functions -/

/-- What a function does. -/
structure FnOk (S : Sto) (e : CE) (w : Bool) (r : FOut) : Prop where
  step : Step r.ws S r.S
  known : ∀ d ∈ r.deps, Known e d.1
  gets : ∀ c ∈ r.ws, IsGet c
  held : w = false → r.ws = [] ∧ Held r.S r.deps

theorem runFn_ok (t : Option Tag) (w : Bool) : ∀ (as : List CAct) (S : Sto), Wf S → FnOk S (fnExp as) w (runFn t w as S)
  | [], S, _ => ⟨.refl S, by simp [runFn], by simp [runFn], fun _ => ⟨rfl, .nil _⟩⟩
  | .log l e :: as, S, hw => by
    have h := run_ok (e := e) hw
    obtain ⟨g1, g2, g3, g4⟩ := runFn_ok t w as _ (h.step.wf hw)
    refine ⟨h.step.trans g1, fun d hd => ?_, g3, fun h0 => ?_⟩
    · rcases List.mem_append.mp hd with hd | hd
      · exact (h.known d hd).sub (by simp [fnExp, memos]; exact fun _ => .inl)
      · exact (g2 d hd).sub (by simp [fnExp, memos]; exact fun _ => .inr)
    · obtain ⟨a, b⟩ := g4 h0
      exact ⟨a, (h.held.step (a ▸ g1)).append b⟩
  | .set s e :: as, S, hw => by
    simp only [runFn]
    split
    · rename_i ht
      have h := run_ok (e := e) hw
      have k := set_step (c := .get s) rfl (run e S).2.1 (h.step.wf hw)
      obtain ⟨g1, g2, g3, _⟩ := runFn_ok t w as _ (k.wf (h.step.wf hw))
      refine ⟨(h.step.trans k).trans g1, fun d hd => (g2 d hd).sub (by simp [fnExp, memos]; exact fun _ => .inr), fun c hc => ?_,
        fun h0 => by rw [h0] at ht; cases ht⟩
      rcases List.mem_append.mp hc with hc | hc
      · unfold Sto.set at hc
        split at hc
        · cases hc
        · cases List.mem_singleton.mp hc; exact ⟨s, rfl⟩
      · exact g3 c hc
    · obtain ⟨g1, g2, g3, g4⟩ := runFn_ok t w as _ hw
      exact ⟨g1, fun d hd => (g2 d hd).sub (by simp [fnExp, memos]; exact fun _ => .inr), g3, g4⟩
  | .skip :: as, S, hw => runFn_ok t w as S hw

theorem runP_ok {u : Bool} {s : Spec} (hs : s.k = .pre) {S : Sto} (hw : Wf S) : Step [] S (runP s S).1 ∧
    EI u true (runP s S).1 (runP s S).2.2 ∧ (runP s S).2.2.spec = s := by
  obtain ⟨g1, g2, _, g4⟩ := runFn_ok (some s.t) false s.fn S hw
  obtain ⟨a, b⟩ := g4 rfl
  exact ⟨a ▸ g1, ⟨by simp [runP, hs], g2, fun _ => rfl, fun _ => b, fun _ => ⟨S, hw, g1.grow, by simp [runP, depsOf, hs]⟩⟩, rfl⟩

/-! ## Creation -/

theorem ri_step {u : Bool} {S S' : Sto} {e : CE} {r : Rec} (k : Step [] S S') (h : RI u S e r) : RI u S' e r :=
  ⟨h.same, h.hist.grow k.grow, fun q => (h.held q).step k⟩

theorem newAs_ok {u : Bool} {env : Env} : ∀ (as : List (String × Exp)) (S : Sto), Wf S →
    Step [] S (newAs env as S).1 ∧ All2 (AI u (newAs env as S).1 env) as (newAs env as S).2
  | [], S, _ => ⟨.refl S, .nil⟩
  | a :: as, S, hw => by
    obtain ⟨h1, h2, h3⟩ := newRec_ok hw u a.1 (a.2.close env)
    obtain ⟨g1, g2⟩ := newAs_ok (u := u) (env := env) as _ (h1.wf hw)
    exact ⟨h1.then g1, .cons ⟨h3, ri_step g1 h2⟩ g2⟩

/-- What a script makes. -/
structure ScOk (u : Bool) (L : Path) (j : Nat) (env : Env) (ss : List Stmt) (S : Sto) (r : Made Effs) : Prop where
  step : Step r.ws S r.S
  gets : ∀ c ∈ r.ws, IsGet c
  pre : r.n.1.map (·.spec) = scriptEffs true L j env ss
  late : r.n.2.map (·.spec) = scriptEffs false L j env ss
  preI : ∀ x ∈ r.n.1, EI u true r.S x
  lateI : ∀ x ∈ r.n.2, EI u false r.S x

theorem runSc_ok {u : Bool} {L : Path} : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto), Wf S →
    ScOk u L j env ss S (runSc L j env ss S)
  | [], _, _, S, _ => ⟨.refl S, by simp [runSc], rfl, rfl, by simp [runSc], by simp [runSc]⟩
  | .state e :: ss, j, env, S, hw => by
    have h := run_ok (e := e.close env) hw
    have hw1 := h.step.wf hw
    have k := put_step (c := .get (L, env.length)) rfl (run (e.close env) S).2.1 hw1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := runSc_ok (u := u) (L := L) ss (j + 1) ((Stmt.state e).bind L env) _ (k.wf hw1)
    refine ⟨(h.step.trans k).trans g1, fun c hc => ?_, by simpa [scriptEffs, runSc] using g3, by simpa [scriptEffs, runSc] using g4, g5, g6⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, rfl⟩
    · exact g2 c hc
  | .derived e :: ss, j, env, S, hw => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := runSc_ok (u := u) (L := L) ss (j + 1) ((Stmt.derived e).bind L env) _ hw
    exact ⟨g1, g2, by simpa [scriptEffs, runSc] using g3, by simpa [scriptEffs, runSc] using g4, g5, g6⟩
  | .log l e :: ss, j, env, S, hw => by
    have h := run_ok (e := e.close env) hw
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := runSc_ok (u := u) (L := L) ss (j + 1) ((Stmt.log l e).bind L env) _ (h.step.wf hw)
    exact ⟨h.step.trans g1, g2, by simpa [scriptEffs, runSc] using g3, by simpa [scriptEffs, runSc] using g4, g5, g6⟩
  | .eff k l fn td :: ss, j, env, S, hw => by
    by_cases hk : k = .pre
    · subst hk
      obtain ⟨h1, h2, h3⟩ := runP_ok (u := u) (s := specOf L j env .pre l fn td) rfl hw
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := runSc_ok (u := u) (L := L) ss (j + 1) env _ (h1.wf hw)
      refine ⟨h1.trans g1, g2, ?_, by simpa [scriptEffs, runSc, Stmt.bind] using g4, fun x hx => ?_, g6⟩
      · simp only [runSc, Stmt.bind, List.map_cons, scriptEffs, g3]; simp [markM, h3]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ei_mark (by simp) (h1.wf hw) g1 h2
        · exact g5 x hx
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := runSc_ok (u := u) (L := L) ss (j + 1) env _ hw
      have he : runSc L j env (.eff k l fn td :: ss) S =
          { runSc L (j + 1) env ss S with n := ((runSc L (j + 1) env ss S).n.1,
            ⟨specOf L j env k l fn td, false, ⟨.dirty, none, [], false, none⟩⟩ :: (runSc L (j + 1) env ss S).n.2) } := by
        cases k <;> first | exact absurd rfl hk | rfl
      rw [he]
      refine ⟨g1, g2, by simpa [scriptEffs, Stmt.bind, hk] using g3, ?_, g5, fun x hx => ?_⟩
      · simp [scriptEffs, Stmt.bind, hk, g4]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by simp [specOf, hk], by simp, by simp, fun q => (by cases q.1), by simp⟩
        · exact g6 x hx

/-- What the creation of the branches with the keys `ks` of a block makes. -/
structure KeysOk (L : Path) (G : Sto → Nat → List Nd → Prop) (var : Nat → Option CE) (v : V) (sh : Bool) (ks : List Nat) (S : Sto)
    (r : Made (List Nd)) : Prop where
  step : Step r.ws S r.S
  writes : ∀ c ∈ r.ws, ∃ k ∈ ks, WK L k c
  hd : r.n.map Nd.hd = ks.map fun k => (k, sh, false)
  items : ∀ n ∈ r.n, ∃ k born s h kids, n = .item k born s h kids ∧ G r.S k kids
  var : ∀ k ∈ ks, ∀ c, var k = some c → (r.S.val c).v = v.v.nth k

theorem mkKeys_ok {L : Path} {G : Sto → Nat → List Nd → Prop} {var : Nat → Option CE} {v : V} {sh : Bool} {f : Nat → Sto → Made Nd}
    (hvar : ∀ k c, var k = some c → isSrc c = true ∧ ∃ e, c = .memo (L ++ [k], 0) e)
    (hG : ∀ {ws S S'} k ns, Wf S → Step ws S S' → (∀ c ∈ ws, ¬ At (L ++ [k]) c) → G S k ns → G S' k (mapL (markM .trav S ws) ns))
    (hf : ∀ k S, Wf S → KeysOk L G var v sh [k] S ⟨(f k S).S, (f k S).evs, [(f k S).n], (f k S).ws⟩) :
    ∀ (ks : List Nat) (S : Sto), ks.Nodup → Wf S → KeysOk L G var v sh ks S (mkKeys f ks S)
  | [], S, _, _ => ⟨.refl S, by simp [mkKeys], rfl, by simp [mkKeys], by simp⟩
  | k :: ks, S, hn, hw => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf k S hw
    dsimp only at h1 h2 h3 h4 h5
    have hw1 := h1.wf hw
    obtain ⟨g1, g2, g3, g4, g5⟩ := mkKeys_ok hvar hG hf ks (f k S).S hn hw1
    refine ⟨h1.trans g1, fun c hc => ?_, ?_, fun n hx => ?_, fun j hj c hc => ?_⟩
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j, hj, h⟩ := h2 c hc; exact ⟨j, by simp at hj; simp [hj], h⟩
      · obtain ⟨j, hj, h⟩ := g2 c hc; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
    · simp only [mkKeys, List.map_cons, hd_map, g3]
      have := h3; simp at this; rw [this]
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨j, born, s, h, kids, he, hg⟩ := h4 _ (List.mem_singleton_self _)
        have hj : j = k := by have := h3; rw [he] at this; simp [Nd.hd] at this; exact this.1
        subst hj
        rw [he]
        refine ⟨j, born, s, h, _, rfl, hG j kids hw1 g1 (fun c hc ha => ?_) hg⟩
        obtain ⟨i, hi, hc⟩ := g2 c hc
        exact hk (wk_at hc ha ▸ hi)
      · exact g4 n hx
    · rcases List.mem_cons.mp hj with rfl | hj
      · obtain ⟨hs, e, rfl⟩ := hvar j c hc
        have := h5 j (List.mem_singleton_self _) _ hc
        show ((mkKeys f ks (f j S).S).S.val _).v = _
        rw [← this, src_kept g1 hs fun hm => by
          obtain ⟨i, hi, hc⟩ := g2 _ hm
          exact hk (wk_var hc ▸ hi)]
      · exact g5 j hj c hc

/-- What creation makes: the writes are `$state` variables and item variables with `P`. -/
structure MadeOk {α : Type} (P : CE → Prop) (Q : Sto → α → Prop) (S : Sto) (r : Made α) : Prop where
  step : Step r.ws S r.S
  writes : ∀ c ∈ r.ws, IsGet c ∨ P c
  good : Q r.S r.n

/-- The first write of an item variable. -/
theorem putVar_ok {o : Option CE} (ho : ∀ c, o = some c → isSrc c = true) (v : V) (k : Nat) {S : Sto} (hw : Wf S) :
    Step (putVar o v k S).2 S (putVar o v k S).1 ∧ (∀ c ∈ (putVar o v k S).2, o = some c) ∧
      ∀ c, o = some c → ((putVar o v k S).1.val c).v = v.v.nth k := by
  cases o with
  | none => exact ⟨.refl S, by simp [putVar], by simp⟩
  | some c =>
    refine ⟨put_step (ho c rfl) _ hw, by simp [putVar], fun c' hc => ?_⟩
    cases hc
    simp [putVar, Sto.put, named_v]

/-- The item of a key, from its content. -/
theorem item_ok {L : Path} {G : Sto → Nat → List Nd → Prop} {o : Option CE} {v : V} {sh : Bool} {k : Nat} {born : Nat}
    {f : Sto → Made (List Nd)} (ho : ∀ c, o = some c → isSrc c = true ∧ ∃ e, c = .memo (L ++ [k], 0) e)
    (hf : ∀ S, Wf S → MadeOk (AtF (L ++ [k]) 0) (fun S ns => G S k ns) S (f S)) {S : Sto} (hw : Wf S) {var : Nat → Option CE}
    (hv : var k = o) : KeysOk L G var v sh [k] S
      ⟨(f (putVar o v k S).1).S, (f (putVar o v k S).1).evs, [.item k born sh false (f (putVar o v k S).1).n],
        (putVar o v k S).2 ++ (f (putVar o v k S).1).ws⟩ := by
  obtain ⟨h1, h2, h3⟩ := putVar_ok (fun c hc => (ho c hc).1) v k hw
  obtain ⟨g1, g2, g3⟩ := hf _ (h1.wf hw)
  refine ⟨h1.trans g1, fun c hc => ⟨k, List.mem_singleton_self _, ?_⟩, rfl, fun n hn => ?_, fun j hj c hc => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact .inr (.inl (ho c (h2 c hc)).2)
    · exact (g2 c hc).imp id fun h => .inr h.at
  · cases List.mem_singleton.mp hn; exact ⟨k, born, sh, false, _, rfl, g3⟩
  · cases List.mem_singleton.mp hj
    rw [hv] at hc
    obtain ⟨hs, e, rfl⟩ := ho c hc
    rw [← h3 _ hc, src_kept g1 hs fun hm => ?_]
    rcases g2 _ hm with ⟨s, h⟩ | h
    · cases h
    · obtain ⟨s, e, a, q, h1, h2⟩ := h.at; cases h1; simp at h2

theorem keys_nodup (b : Blk) (v : Val) : (b.keys v).Nodup := by
  cases b with
  | ifb _ _ => simp [Blk.keys]
  | each keyed _ => exact keysOf_nodup _ _

/-- A new block. -/
theorem blk_ok {u : Bool} {b : Blk} {L : Path} {e : CE} {G : Sto → Nat → List Nd → Prop} {S0 : Sto} (hw : Wf S0)
    {r : Made (List Nd)} (h : KeysOk L G (b.var L e) (newRec "" e S0).2.v true (b.keys (newRec "" e S0).2.v.v) (newRec "" e S0).1 r) :
    Step r.ws S0 r.S ∧ (∀ c ∈ r.ws, IsGet c ∨ At L c) ∧
      BI u r.S b L e (G r.S) false ((markM .trav (newRec "" e S0).1 r.ws).b (newRec "" e S0).2) r.n := by
  obtain ⟨h1, h2, _⟩ := newRec_ok hw u "" e
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨h1.trans g1, fun c hc => by obtain ⟨k, _, h⟩ := g2 c hc; exact h.at, ri_mark (by simp) (h1.wf hw) g1 h2 _, g4, ?_, g5⟩
  have hn := keys_nodup b (newRec "" e S0).2.v.v
  rw [g3]
  refine ⟨by simpa [Function.comp_def] using hn, by simp [markM], fun h hh => ?_, fun _ => rfl⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
  simpa [markM] using hk

mutual
/-- **What the machine creates is good** (sec-instantiatefragment). -/
theorem inst_ok {u : Bool} : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), Wf S →
    MadeOk (At L) (fun S n => Good u S t L env n) S (inst t L env S)
  | .text e, L, env, S, hw => by
    obtain ⟨h1, h2, _⟩ := newRec_ok hw u "" (e.close env)
    exact ⟨h1, by simp [inst], _, rfl, h2⟩
  | .el tag as click kids, L, env, S, hw => by
    obtain ⟨h1, h2⟩ := newAs_ok (u := u) (env := env) as S hw
    obtain ⟨g1, g2, g3⟩ := inst_okL (u := u) kids L 0 env _ (h1.wf hw)
    exact ⟨h1.trans g1, fun c hc => (g2 c hc).imp id AtF.at, _, _, rfl,
      all2_map h2 fun a r h => ⟨h.1, ri_mark (by simp) (h1.wf hw) g1 h.2 _⟩, g3⟩
  | .ifb c a b, L, env, S, hw => by
    have key := blk_ok (u := u) (b := .ifb a b) (L := L) (e := c.close env) (S0 := S) hw
      (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
      (r := ⟨(inst (.ifb c a b) L env S).S, (inst (.ifb c a b) L env S).evs,
        [.item (if (newRec "" (c.close env) S).2.v.v.truthy then 0 else 1) S.now true false
          (if (newRec "" (c.close env) S).2.v.v.truthy then instL a (L ++ [0]) 0 env (newRec "" (c.close env) S).1
            else instL b (L ++ [1]) 0 env (newRec "" (c.close env) S).1).n], (inst (.ifb c a b) L env S).ws⟩)
      (by
        have hw1 := (newRec_ok hw u "" (c.close env)).1.wf hw
        simp only [Blk.keys, inst]
        split
        · have := item_ok (L := L) (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
            (o := none) (v := (newRec "" (c.close env) S).2.v) (sh := true) (k := 0) (born := S.now)
            (f := instL a (L ++ [0]) 0 env) (var := (Blk.ifb a b).var L (c.close env)) (by simp) (fun S hw => by
              obtain ⟨g1, g2, g3⟩ := inst_okL (u := u) a (L ++ [0]) 0 env S hw; exact ⟨g1, g2, by simpa using g3⟩) hw1 rfl
          simpa [putVar] using this
        · have := item_ok (L := L) (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
            (o := none) (v := (newRec "" (c.close env) S).2.v) (sh := true) (k := 1) (born := S.now)
            (f := instL b (L ++ [1]) 0 env) (var := (Blk.ifb a b).var L (c.close env)) (by simp) (fun S hw => by
              obtain ⟨g1, g2, g3⟩ := inst_okL (u := u) b (L ++ [1]) 0 env S hw; exact ⟨g1, g2, by simpa using g3⟩) hw1 rfl
          simpa [putVar] using this)
    obtain ⟨h1, h2, h3⟩ := key
    exact ⟨h1, h2, _, _, _, _, rfl, h3⟩
  | .each keyed c body, L, env, S, hw => by
    let v0 := (newRec "" (c.close env) S).2.v
    have key := blk_ok (u := u) (b := .each keyed body) (L := L) (e := c.close env) (S0 := S) hw
      (mkKeys_ok (L := L) (sh := true) (var := (Blk.each keyed body).var L (c.close env)) (v := (newRec "" (c.close env) S).2.v)
        (G := fun S k ns => GoodL u S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) ns)
        (f := fun k S =>
          let p := putVar ((Blk.each keyed body).var L (c.close env) k) v0 k S
          let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
          ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩)
        (fun k c hc => var_src hc)
        (fun k ns hw hk hn h => good_moveL (by simp) hw hk (fun c hc ha => hn c hc ha.at) h)
        (fun k S hw => item_ok (fun c hc => var_src hc) (fun S hw => inst_okL body (L ++ [k]) 0 _ S hw) hw rfl)
        _ _ (keysOf_nodup _ _) ((newRec_ok hw u "" (c.close env)).1.wf hw))
    obtain ⟨h1, h2, h3⟩ := key
    exact ⟨h1, h2, _, _, _, _, rfl, h3⟩
  | .comp props script body, L, env, S, hw => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runSc_ok (u := u) (L := L) script 0 (propEnv env props) S hw
    obtain ⟨g1, g2, g3⟩ := inst_okL (u := u) body L 0 (scriptEnv L (propEnv env props) script) _ (h1.wf hw)
    refine ⟨h1.trans g1, fun c hc => ?_, _, _, _, _, rfl, ?_, ?_, ?_, ?_, g3⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inl (h2 c hc)
      · exact (g2 c hc).imp id AtF.at
    · rw [List.map_map]; exact h3
    · rw [List.map_map]; exact h4
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_mark (by simp) (h1.wf hw) g1 (h5 y hy)
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_mark (by simp) (h1.wf hw) g1 (h6 y hy)

theorem inst_okL {u : Bool} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), Wf S →
    MadeOk (AtF L i) (fun S ns => GoodL u S ts L i env ns) S (instL ts L i env S)
  | [], _, _, _, S, _ => ⟨.refl S, by simp [instL], rfl⟩
  | t :: ts, L, i, env, S, hw => by
    obtain ⟨h1, h2, h3⟩ := inst_ok (u := u) t (L ++ [i]) env S hw
    obtain ⟨g1, g2, g3⟩ := inst_okL (u := u) ts L (i + 1) env _ (h1.wf hw)
    refine ⟨h1.trans g1, fun c hc => ?_, _, _, rfl, good_move (by simp) (h1.wf hw) g1 (fun c hc ha => ?_) h3, g3⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact (h2 c hc).imp id At.frag
      · exact (g2 c hc).imp id AtF.next
    · rcases g2 c hc with h | h
      · exact not_at_get h ha
      · exact at_sib ha h
end

end SvelteSSR.Pkg00Front22
