/-
  Annex D.7 (SvelteSSR), work package 00-front-26: whole runs with promises and exceptions on the client (conformance.runtime.client).
-/
import SvelteSSR.Pkg00Front22Hydrate
import SvelteSSR.Pkg00Front22Mount
import SvelteSSR.Pkg00Front26

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Every step keeps the tree good -/

/-- A change of the marks of the traversal and of EagerBlocks alone. -/
theorem mk_ok (u : Bool) (S : Sto) {g : Eff → Eff} (h1 : ∀ x, (g x).st = x.st) (h2 : ∀ x, (g x).nx = x.nx) (h3 : ∀ x, (g x).deps = x.deps) :
    MkOk u u S S ⟨fun r => { r with x := g r.x }, fun r => { r with x := g r.x }, fun x => { x with x := g x.x }⟩ := by
  have q : ∀ x, Pkg00Front22.Quiet u (g x) → Pkg00Front22.Quiet u x := fun x h => by unfold Pkg00Front22.Quiet at h ⊢; rw [h1, h2] at h; exact h
  refine ⟨fun e r h => ⟨⟨h.same, ?_, fun k => ?_⟩, rfl, rfl⟩, fun e r h => ⟨⟨h.same, ?_, fun k => ?_⟩, rfl⟩,
    fun p x h => ⟨⟨h.kind, ?_, fun k => h.ran ?_, fun k => ?_, fun k => ?_⟩, rfl⟩⟩
  · simp only [h3]; exact h.hist
  · simp only [h3]; exact h.held (q _ k)
  · simp only [h3]; exact h.hist
  · simp only [h3]; exact h.held (q _ k)
  · simp only [h3]; exact h.known
  · simpa only [h1] using k
  · simp only [h3]; exact h.held (q _ k)
  · simp only [h3]; exact h.last k

theorem stash_ok (u : Bool) (S : Sto) : MkOk u u S S stashM := mk_ok u S (g := fun x => { x with todo := false, eag := if x.todo then some 2 else x.eag })
  (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem unstash_ok (u : Bool) (S : Sto) : MkOk u u S S unstashM :=
  mk_ok u S (g := fun x => { x with todo := x.eag == some 2, eag := if x.eag = some 2 then none else x.eag }) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem todo_ok (u : Bool) (S : Sto) {m : Mk} (hr : ∀ r, ∃ b, m.r r = { r with x := { r.x with todo := b } })
    (hb : ∀ r, ∃ b, m.b r = { r with x := { r.x with todo := b } }) (he : ∀ x, ∃ b, m.e x = { x with x := { x.x with todo := b } }) :
    MkOk u u S S m := by
  refine ⟨fun e r h => ?_, fun e r h => ?_, fun p x h => ?_⟩
  · obtain ⟨b, hb⟩ := hr r; rw [hb]; exact ⟨⟨h.same, h.hist, h.held⟩, rfl, rfl⟩
  · obtain ⟨b, hb⟩ := hb r; rw [hb]; exact ⟨⟨h.same, h.hist, h.held⟩, rfl⟩
  · obtain ⟨b, hb⟩ := he x; rw [hb]; exact ⟨⟨h.kind, h.known, h.ran, h.held, h.last⟩, rfl⟩

theorem aim_ok (u : Bool) (S : Sto) (s : Src) : MkOk u u S S (aimM s) :=
  todo_ok u S (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩

theorem wake_ok (S : Sto) (s : Spec) : MkOk true true S S (wakeM s) := by
  have h0 := todo_ok true S (m := todoM false) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
  refine ⟨h0.r, h0.b, fun pre x h => ?_⟩
  simp only [wakeM]
  split
  · refine ⟨⟨h.kind, ?_, fun hd => h.ran (open_st hd), fun q => ?_, fun hr => ?_⟩, rfl⟩
    · simp only [open_deps]; exact h.known
    · simp only [open_deps]; exact h.held (open_quiet ⟨q.1, by simp⟩)
    · obtain ⟨S0, a, b, c⟩ := h.last hr
      exact ⟨S0, a, b, by simp only [open_deps]; exact c⟩
  · exact h0.e pre x h

variable {t : Tm} {u : Bool}

theorem wr_ok {p : Phase} (hp : p = .user → u = true) (s : Src) (v : Val) {m : M} (h : Inv u t m) : Inv u t (wr p s v m) := by
  have g := set_step (c := .get s) rfl ⟨v, none⟩ h.wf
  exact inv_map h (g.wf h.wf) (mark_ok hp h.wf g) (keep_gets g fun c hc => by cases set_ws hc; exact ⟨s, rfl⟩)

theorem go_ok {p : Phase} (hp : p = .user → u = true) : ∀ (n : Nat) {m : M}, Inv u t m → Inv u t (go p n m).1
  | 0, _, h => h
  | n + 1, m, h => by
    simp only [go]
    split
    · exact h
    · rename_i q hq; exact go_ok hp n (step_inv h hq hp)

theorem switch0_ok {p : Phase} (hp : p = .user → u = true) (ws : List (Src × Val)) (s : Src) {m : M} (h : Inv u t m) :
    Inv u t (switch0 p ws s m).1 := by
  have h1 : Inv u t (ws.foldl (fun m x => wr p x.1 x.2 m) m) := by
    clear s
    induction ws generalizing m with
    | nil => exact h
    | cons x xs ih => exact ih (wr_ok hp x.1 x.2 h)
  exact go_ok hp _ (inv_map h1 h1.wf (aim_ok u _ s) fun _ _ _ => rfl)

theorem switch_ok {p : Phase} (hp : p = .user → u = true) (ws : List (Src × Val)) (s : Src) {m : M} (h : Inv u t m) : Inv u t (switch p ws s m).1 := by
  unfold switch
  split
  · exact inv_map (switch0_ok hp ws s (inv_map h h.wf (stash_ok u m.S) fun _ _ _ => rfl)) (switch0_ok hp ws s (inv_map h h.wf (stash_ok u m.S) fun _ _ _ => rfl)).wf
      (unstash_ok u _) fun _ _ _ => rfl
  · exact switch0_ok hp ws s h

theorem enterM_ok (u : Bool) (S : Sto) (ps : List Scope) : MkOk u u S S (enterM ps) := by
  refine todo_ok u S (fun r => ⟨r.x.todo, rfl⟩) (fun r => ⟨r.x.todo, rfl⟩) fun x => ?_
  simp only [enterM]; split
  · exact ⟨_, rfl⟩
  · exact ⟨x.x.todo, rfl⟩

/-! ### The marks of a traversal, and the names of what is created -/

theorem resEL_items {on rest : Bool} {G : Nat → List Nd → Prop} (hG : ∀ k ns on, G k ns → G k (resEL on false ns)) : ∀ (items : List Nd),
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → (resEL on rest items).map Nd.hd = items.map Nd.hd ∧
      ∀ n ∈ resEL on rest items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids
  | [], _ => ⟨rfl, by simp [resEL]⟩
  | n :: ns, h => by
    obtain ⟨g1, g2⟩ := resEL_items (on := on) (rest := rest) hG ns fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨k, born, s, h0, kids, rfl, hk⟩ := h n List.mem_cons_self
    refine ⟨by simp only [resEL, List.map_cons, g1]; rfl, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨k, born, s, h0, _, rfl, hG k kids _ hk⟩
    · exact g2 m hm

mutual
/-- ResolveRoots changes only marks. -/
theorem resE_good {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (on rest : Bool), Good u S t L env n → Good u S t L env (resE on rest n)
  | .text e, L, env, n, on, _, h => by obtain ⟨r, rfl, h⟩ := h; exact ⟨_, rfl, ri_todo on h⟩
  | .el tag as click kids, L, env, n, on, _, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, all2_map h1 fun _ _ h => ⟨h.1, ri_todo on h.2⟩, resE_goodL kids L 0 env ns on false h2⟩
  | .ifb c a b, L, env, n, on, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := resEL_items (on := on) (rest := isRest r.e) (G := GIf u a b L env S) (fun k ns on hk => by
      by_cases h0 : k = 0
      · simp only [GIf, h0, ite_true] at hk ⊢; exact resE_goodL a _ 0 env ns on false hk
      · simp only [GIf, h0, ite_false] at hk ⊢; exact resE_goodL b _ 0 env ns on false hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h (ri_todo on h.own) rfl g1 g2⟩
  | .each keyed c body, L, env, n, on, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := resEL_items (on := on) (rest := isRest r.e) (G := GEach u keyed (c.close env) body L env S)
      (fun k ns on hk => resE_goodL body _ 0 _ ns on false hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h (ri_todo on h.own) rfl g1 g2⟩
  | .comp props script body, L, env, n, on, _, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    refine ⟨_, _, _, _, rfl, by rw [List.map_map]; exact h1, by rw [List.map_map]; exact h2, ?_, ?_, resE_goodL body L 0 _ ns on false h5⟩
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_todo on (h3 y hy)
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_todo on (h4 y hy)

theorem resE_goodL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (on rest : Bool),
    GoodL u S ts L i env ns → GoodL u S ts L i env (resEL on rest ns)
  | [], _, _, _, ns, _, _, h => by subst h; rfl
  | t :: ts, L, i, env, ns, on, rest, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, resE_good t _ env n on rest h1, resE_goodL ts L (i + 1) env ns' on rest h2⟩
end

theorem enter_ok {w : W} (h : Inv u t w.m) : Inv u t ⟨w.S, enter w.t⟩ :=
  have h0 : Inv u t ⟨w.S, resE (w.t.any fun _ x => x.busy) false w.t⟩ := ⟨h.wf, resE_good t [] [] w.t _ _ h.good⟩
  inv_map h0 h0.wf (enterM_ok u _ _) fun _ _ _ => rfl

theorem reborn_items {k b : Nat} {G : Nat → List Nd → Prop} (hG : ∀ i ns, G i ns → G i (rebornL k b ns)) : ∀ (items : List Nd),
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → (rebornL k b items).map Nd.hd = items.map Nd.hd ∧
      ∀ n ∈ rebornL k b items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids
  | [], _ => ⟨rfl, by simp [rebornL]⟩
  | n :: ns, h => by
    obtain ⟨g1, g2⟩ := reborn_items (k := k) (b := b) hG ns fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨i, born, s, h0, kids, rfl, hk⟩ := h n List.mem_cons_self
    refine ⟨by simp only [rebornL, List.map_cons, g1]; rfl, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨i, _, s, h0, _, rfl, hG i kids hk⟩
    · exact g2 m hm

mutual
/-- The versions of the branches and instances are only names. -/
theorem reborn_good {u : Bool} {S : Sto} (k b : Nat) : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → Good u S t L env (reborn k b n)
  | .text e, L, env, n, h => by obtain ⟨r, rfl, h⟩ := h; exact ⟨_, rfl, h⟩
  | .el tag as click kids, L, env, n, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, h1, reborn_goodL k b kids L 0 env ns h2⟩
  | .ifb c x y, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := reborn_items (k := k) (b := b) (G := GIf u x y L env S) (fun i ns hk => by
      by_cases h0 : i = 0
      · simp only [GIf, h0, ite_true] at hk ⊢; exact reborn_goodL k b x _ 0 env ns hk
      · simp only [GIf, h0, ite_false] at hk ⊢; exact reborn_goodL k b y _ 0 env ns hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h h.own rfl g1 g2⟩
  | .each keyed c body, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := reborn_items (k := k) (b := b) (G := GEach u keyed (c.close env) body L env S)
      (fun i ns hk => reborn_goodL k b body _ 0 _ ns hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h h.own rfl g1 g2⟩
  | .comp props script body, L, env, n, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    exact ⟨_, _, _, _, rfl, h1, h2, h3, h4, reborn_goodL k b body L 0 _ ns h5⟩

theorem reborn_goodL {u : Bool} {S : Sto} (k b : Nat) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd),
    GoodL u S ts L i env ns → GoodL u S ts L i env (rebornL k b ns)
  | [], _, _, _, ns, h => by subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, reborn_good k b t _ env n h1, reborn_goodL k b ts L (i + 1) env ns' h2⟩
end

theorem later_ok (S : Sto) (L : Path) : MkOk true true S S (laterM L) := by
  refine ⟨fun _ _ h => ⟨h, rfl, rfl⟩, fun _ _ h => ⟨h, rfl⟩, fun pre x h => ?_⟩
  simp only [laterM]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨⟨h.kind, h.known, h.ran, fun q => (by have q : x.x.st = .clean := q.1; rw [hc.2] at q; cases q), h.last⟩, rfl⟩
  · exact ⟨h, rfl⟩

/-- The new record of the effect with the specification `s`, of any kind. -/
theorem with_any {u : Bool} {S S' : Sto} {m : Mk} (hm : MkOk u u S S' m) {s : Spec} {ran : Bool} {x : Eff}
    (hx : ∀ pre, (s.k = .pre ↔ pre = true) → EI u pre S' ⟨s, ran, x⟩) : MkOk u u S S' (withE m s ran x) := by
  refine ⟨hm.r, hm.b, fun pre y h => ?_⟩
  simp only [withE]
  split
  · rename_i he; exact ⟨hx pre (he ▸ h.kind), he.symm⟩
  · exact hm.e pre y h

/-- **What every step keeps**: the signals are consistent and the tree is good (`Inv` of package 00-front-22). -/
abbrev WOk (u : Bool) (t : Tm) (w : W) : Prop := Inv u t w.m

@[simp] theorem shows_m (w : W) (b : Bnd) : (w.shows b).m = w.m := rfl
@[simp] theorem push_m (w : W) (x : Task) : (w.push x).m = w.m := rfl
@[simp] theorem add_m (w : W) (x : List Ev) : (w.add x).m = w.m := rfl
@[simp] theorem at_m (w : W) (m : M) : (w.at m).m = ⟨m.S.sync m.t, m.t⟩ := rfl
@[simp] theorem put_m (w : W) (m : M) : (w.put m).m = m := rfl
@[simp] theorem ensure_m (w : W) : w.ensure.m = w.m := by unfold W.ensure; split; · rfl
                                                          · dsimp only; split <;> rfl
@[simp] theorem listen_m (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).m = w.m := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

/-- The lists of [[Reactions]] do not matter for `Inv`. -/
theorem at_ok {m : M} (h : Inv u t m) : Inv u t ⟨m.S.sync m.t, m.t⟩ := inv_sync h

theorem takes_ok {p : Phase} (hp : p = .user → u = true) (b : Bnd) (v : Val) {w : W} (h : WOk u t w) : WOk u t (takes p b v w) :=
  at_ok (switch_ok hp _ _ h)

theorem ens_ok {w : W} (h : WOk u t w) : WOk u t w.ensure := by show Inv u t _; rw [ensure_m]; exact h

/-- What follows from side effects keeps the state good. -/
def Keeps (u : Bool) (t : Tm) (f : Nd → List Ev → W → W) : Prop := ∀ o evs w, WOk u t w → WOk u t (f o evs w)

theorem catches_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) {w : W}
    (h : WOk u t w) : WOk u t (catches f p o ex P b v w) := by
  unfold catches
  split
  · exact h
  · split
    · exact h
    · have h1 : WOk u t { f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying } with dying := w.dying } := hf o _ { w with dying := b.L :: w.dying } h
      dsimp only
      split
      · exact h1
      · exact takes_ok hp _ _ h1

theorem raise_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w : W}
    (h : WOk u t w) : WOk u t (raise f p o no ex P v w) := by
  unfold raise; split
  · exact catches_ok hp hf _ _ _ _ _ h
  · exact catches_ok hp hf _ _ _ _ _ h
  · exact h

theorem refuse_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (P : Path) (y : Path × Val) {w : W}
    (h : WOk u t w) : WOk u t (refuse f p P y w) := by
  unfold refuse; split
  · exact catches_ok hp hf _ _ _ _ _ h
  · exact h

theorem fold_ok {α : Type} {f : W → α → W} (hf : ∀ w x, WOk u t w → WOk u t (f w x)) : ∀ (xs : List α) {w : W}, WOk u t w → WOk u t (xs.foldl f w)
  | [], _, h => h
  | x :: xs, w, h => fold_ok hf xs (hf w x h)

theorem hear_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : ∀ o evs w, WOk u t w → WOk u t (f o evs w))
    (hy : Bool) {w : W} (x : Path × Val) (h : WOk u t w) : WOk u t (hear f hy p w x) := by
  unfold hear
  split
  · split
    · show Inv u t (W.listen _ _ _ _).m
      rw [listen_m]; exact h
    · dsimp only
      split
      · exact h
      · split
        · exact wr_ok hp _ _ (wr_ok hp _ _ (m := ⟨w.S, w.t⟩) h)
        · exact hf _ _ _ (at_ok (switch_ok hp _ _ (m := ⟨w.S, w.t⟩) h))
  · exact h

theorem idle_u {m : M} {S' : Sto} (h : Inv u t m) (k : Step [] m.S S') : Inv u t ⟨S', m.t⟩ := by
  have := inv_map h (k.wf h.wf) (idle_ok k) (keep_gets k (by simp))
  rwa [map_id] at this

theorem idle_at {m : M} {S' : Sto} (h : Inv true t m) (k : Step [] m.S S') : Inv true t ⟨S', m.t⟩ := idle_u h k

theorem show1_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, WOk u t w → WOk u t (f o no evs w))
    (no : Option Path) (b : Bnd) (i : Nat) {w : W} (h : WOk u t w) : WOk u t (show1 f p no b i w) := hf _ _ _ _ (at_ok (switch_ok hp _ _ h))

theorem reset1_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, WOk u t w → WOk u t (f o no evs w))
    (b : Bnd) {w : W} (h : WOk u t w) : WOk u t (reset1 f p b w) := by
  unfold reset1; split
  · have h1 := hf w.t none (switch p [(b.mode, gone)] b.mode w.m).2 (w.at (switch p [(b.mode, gone)] b.mode w.m).1) (at_ok (switch_ok hp _ _ h))
    dsimp only
    split
    · exact ens_ok h1
    · exact show1_ok hp hf _ _ _ h1
  · exact h

@[simp] theorem saw_m (S : Sto) : ∀ (ws : List CE) (w : W), (w.saw S ws).m = w.m
  | [], _ => rfl
  | _ :: ws, _ => saw_m S ws _

theorem look_ok (w : W) (td : Bool) (e : CE) (h : WOk u t w) : WOk u t (w.look td e).1 := by
  unfold W.look; split
  · exact h
  · exact idle_u h (run_ok (e := e) h.wf).step

/-- An assignment of any value. -/
theorem put_ok {p : Phase} (hp : p = .user → u = true) (s : Src) (x : V) {m : M} (h : Inv u t m) :
    Inv u t ⟨(m.S.set (.get s) x).1, m.t.map (markM p m.S (m.S.set (.get s) x).2)⟩ := by
  have g := set_step (c := .get s) rfl x h.wf
  exact inv_map h (g.wf h.wf) (mark_ok hp h.wf g) (keep_gets g fun c hc => by cases set_ws hc; exact ⟨s, rfl⟩)

theorem assign_ok {p : Phase} (hp : p = .user → u = true) (td : Bool) (s : Src) (x : V) {w : W} (h : WOk u t w) : WOk u t (w.assign p td s x) := by
  have h1 : WOk u t (if p = .out then w.ensure else w) := by 
      split
      · exact ens_ok h
      · exact h
  unfold W.assign; dsimp only; split <;> exact put_ok hp s x h1

theorem caught_w {a : PS} (h : WOk u t a.w) : WOk u t a.caught.w := by unfold PS.caught; split <;> exact h

theorem execP_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (td : Bool) (P : Prg) :
    ∀ (as : List CAct) (k i : Nat) (a : PS), WOk u t a.w → WOk u t (execP f p td P k i as a).w
  | [], k, i, a, h => by cases k <;> simpa only [execP] using h
  | c :: as, k + 1, i, a, h => by simp only [execP]; exact execP_ok hp hf td P as _ _ a h
  | .skip :: as, 0, i, a, h => by simp only [execP]; exact execP_ok hp hf td P as _ _ a h
  | .set s e :: as, 0, i, a, h => by
    simp only [execP]
    split
    · exact h
    · split
      · refine execP_ok hp hf td P as _ _ _ (caught_w (hf _ _ _ (at_ok ?_)))
        have h1 := switch_ok hp [(s, .num 1)] s h
        split
        · rename_i hu
          cases hp hu
          exact inv_map h1 h1.wf (later_ok _ _) fun _ _ _ => rfl
        · exact h1
      · split
        · exact execP_ok hp hf td P as _ _ _ (caught_w (reset1_ok hp (fun o _ evs w h => hf o evs w h) _ h))
        · exact execP_ok hp hf td P as _ _ _ (assign_ok hp td s _ (look_ok a.w td e h))
  | .log l e :: as, 0, i, a, h => by
    have h1 := look_ok a.w td e h
    simp only [execP]
    split
    · exact h
    · split
      · split
        · exact execP_ok hp hf td P as _ _ _ h1
        · split
          · exact execP_ok hp hf td P as _ _ _ (catches_ok hp hf _ _ _ _ _ h1)
          · split
            · exact execP_ok hp hf td P as _ _ _ h1
            · exact h1
      · split
        · exact execP_ok hp hf td P as _ _ _ h1
        · exact h1
        · exact execP_ok hp hf td P as _ _ _ h1
        · exact execP_ok hp hf td P as _ _ _ h1
        · exact execP_ok hp hf td P as _ _ _ h1

theorem runTd_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (w : W) (P : Prg) (h : WOk u t w) :
    WOk u t (runTd f p w P) := by
  unfold runTd; split
  · have h1 := execP_ok hp hf true P P.td 0 0 { w := w.put (wr p (P.cell 1) .undef w.m) } (wr_ok hp _ _ h)
    dsimp only
    split
    · exact h1
    · exact raise_ok hp hf _ _ _ _ _ h1
  · exact h

theorem cells_ok {p : Phase} (hp : p = .user → u = true) (ss : List Src) (v : Val) {w : W} (h : WOk u t w) : WOk u t (w.cells p ss v) :=
  fold_ok (f := fun w s => w.put (wr p s v w.m)) (fun _ s h => wr_ok hp s v h) ss h

/-- **The effect that stands for a `prog`**: after `W.track` its dependencies are those of a run in this state, and it is marked if one of them has changed. -/
theorem track_ok {p : Phase} (hp : p = .user → u = true) (s : Spec) (nx own : Option Stat) {w : W} (h : WOk u t w) : WOk u t (w.track p s nx own) := by
  obtain ⟨f1, f2, f3, _⟩ := runFn_ok (some s.t) (s.k != .pre) s.fn w.S h.wf
  unfold W.track
  split
  · rename_i hd
    dsimp only
    refine at_ok (inv_map h (f1.wf h.wf) (with_any (mark_ok hp h.wf f1) fun pre hk => ?_) (keep_gets f1 f3))
    have hdeps : (runFn (some s.t) (s.k != .pre) s.fn w.S).deps = depsOf s w.S := by
      rcases hd with hd | hd
      · rw [show (s.k != .pre) = false by rw [hd]; rfl]; simp only [depsOf, hd, ite_true]
      · rw [show (s.k != .pre) = true by rw [hd]; rfl]; simp [depsOf, hd]
    split
    · exact ⟨hk, f2, fun _ => rfl, fun q => self_ok (keep_clean (keep_clean (q.2 (hp ‹_›)))), fun _ => ⟨_, h.wf, f1.grow, hdeps⟩⟩
    · exact ⟨hk, f2, fun _ => rfl, fun q => self_ok (keep_clean q.1), fun _ => ⟨_, h.wf, f1.grow, hdeps⟩⟩
  · exact h

theorem settle_ok (P : Prg) {w : W} (h : WOk u t w) : WOk u t (w.settle P) := by
  unfold W.settle; split
  · rename_i s hs
    have hk : s.k = .destroy := by have := List.find?_some hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
    exact inv_map h h.wf (with_any (idle_ok (.refl _)) fun pre hp => ⟨hp, by simp, fun _ => rfl, fun _ => .nil _, fun _ => ⟨_, h.wf, .refl _, by simp [depsOf, hk]⟩⟩) fun _ _ _ => rfl
  · exact h

theorem before_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (P : Prg) (s : Spec) (nx : Option Stat) {w : W} (h : WOk u t w) :
    WOk u t (before f p P s nx w) := by
  refine runTd_ok hp hf _ P (fold_ok (fun w i hw => ?_) _ (track_ok hp s _ _ (cells_ok hp _ _ h)))
  split
  · exact hf _ _ _ (at_ok (switch_ok hp _ _ hw))
  · exact hw

theorem commitP_ok {p : Phase} (hp : p = .user → u = true) (P : Prg) (s : Spec) (nx : Option Stat) (on : Bool) {a : PS} (h : WOk u t a.w) : WOk u t (commitP p P s nx on a) := by
  unfold commitP; split
  · exact track_ok hp s _ _ (cells_ok hp _ _ h)
  · exact h

theorem finish_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (P : Prg) (s : Spec) (on : Bool) (err : Option Val) {w : W} (h : WOk u t w) :
    WOk u t (finish f p P s on err w) := by
  unfold finish; split
  · split
    · exact h
    · exact raise_ok hp hf _ _ _ _ _ h
  · split
    · exact h
    · split
      · exact settle_ok P (wr_ok hp _ _ h)
      · exact runTd_ok hp hf _ P (wr_ok hp _ _ h)

theorem create_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (P : Prg) {w : W} (h : WOk u t w) : WOk u t (w.create f p P) := by
  have key : ∀ {w : W}, WOk u t w → WOk u t (f w.t (switch p [(P.stage, .num 1)] P.stage w.m).2 (w.at ⟨(switch p [(P.stage, .num 1)] P.stage w.m).1.S,
      reborn w.S.now ((bornN P.L w.t).getD 0) (switch p [(P.stage, .num 1)] P.stage w.m).1.t⟩)) := fun {w} h =>
    have h1 := switch_ok hp [(P.stage, .num 1)] P.stage h
    hf _ _ _ (at_ok ⟨h1.wf, reborn_good _ _ _ _ _ _ h1.good⟩)
  unfold W.create; split
  · exact h
  · dsimp only
    split
    · exact key (w := w.at _) (at_ok (switch_ok hp _ _ h))
    · exact key h

theorem runPrg_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (P : Prg) (s : Spec) {w : W} (h : WOk u t w) :
    WOk u t (runPrg f p P s w).1 := by
  have h2 := before_ok hp hf P s ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx)) h
  unfold runPrg
  dsimp only
  split
  · exact h2
  · have h3 := fun on err => finish_ok hp hf P s on err (commitP_ok hp P s ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx)) on (execP_ok hp hf false P P.code 0 0 { w := _ } h2))
    split
    · exact create_ok hp hf P (h3 _ _)
    · exact h3 _ _

theorem runTds_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (Ps : List Prg) {w : W} (h : WOk u t w) :
    WOk u t (Ps.foldl (runTd f p) w) := fold_ok (fun w P => runTd_ok hp hf w P) Ps h

theorem latch_ok {p : Phase} (hp : p = .user → u = true) (g : Tag) (v : Val) {w : W} (h : WOk u t w) : WOk u t (latch p w g v) := by
  unfold latch; split
  · split
    · exact wr_ok hp _ _ h
    · exact h
  · exact h

theorem asks_ok (g : Tag) (v : Val) {w : W} (h : WOk u t w) : WOk u t (w.asks g v) := by unfold W.asks; split <;> exact h

theorem deed_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f)
    (hy : Bool) (o : Nd) (news : List Bnd) {w : W} (e : Ev) (h : WOk u t w) : WOk u t (deed f hy p o news w e) := by
  unfold deed
  split
  · dsimp only
    split
    · split
      · exact runPrg_ok hp hf _ _ (w := { w with ahead := w.ahead.filter _ }) h
      · exact h
    · exact h
  · split
    · split
      · exact runTd_ok hp hf _ _ h
      · exact h
    · exact h
  · split
    · split
      · exact catches_ok hp hf _ _ _ _ _ (w := { w with ahead := _ :: w.ahead }.add _) h
      · exact h
    · split
      · exact hear_ok hp hf hy _ h
      · split
        · exact latch_ok hp _ _ h
        · split
          · exact asks_ok _ _ h
          · split
            · split
              · exact catches_ok hp hf _ _ _ _ _ h
              · exact h
            · exact h
  · exact h

theorem deeds_ok {g : W → Ev → W} (hg : ∀ w e, WOk u t w → WOk u t (g w e)) (o : Nd) : ∀ (es : List Ev) (x : Option Tag) {w : W}, WOk u t w → WOk u t (deeds g o x es w)
  | [], x, w, h => by unfold deeds; split <;> exact h
  | e :: es, x, w, h => by
    unfold deeds
    split
    · exact h
    · split
      · exact deeds_ok hg o es _ (hg _ _ h)
      · dsimp only
        split
        · exact deeds_ok hg o es _ (w := w.add _) h
        · exact deeds_ok hg o es _ (hg (w.add _) _ h)

theorem fall_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : Keeps u t f) (o : Nd) (no : Option Path) (ex : List Tag) (w0 : W) (x : Tag × Val) {w : W}
    (h : WOk u t w) : WOk u t (fall f p o no ex w0 x w) := by
  unfold fall; dsimp only
  split
  · exact raise_ok hp hf _ _ _ _ _ (w := { w with ahead := _ }) h
  · have h1 : WOk u t (w0.back (f w.t (W.newStops { w with ahead := x.1 :: w.ahead } o x.1.1) { w with ahead := x.1 :: w.ahead })) := hf _ _ { w with ahead := _ } h
    split
    · exact h1
    · exact raise_ok hp hf _ _ _ _ _ h1

theorem close_ok {f : Nd → List Ev → W → W} (hf : Keeps u t f) (o : Nd) (w0 : W) {w : W} (h : WOk u t w) : WOk u t (close f o w0 w) := by
  unfold close; split
  · exact h
  · split
    · exact hf _ _ { w with halt := none } h
    · exact h

theorem absorb_ok (hy : Bool) {p : Phase} (hp : p = .user → u = true) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) {w : W},
    WOk u t w → WOk u t (absorb hy p k o no evs w)
  | 0, _, _, _, _, h => h
  | k + 1, o, no, evs, w, h => by
    have hf : Keeps u t (fun o evs w => absorb hy p k o none evs w) := fun o evs w hw => absorb_ok hy hp k o none evs hw
    simp only [absorb]
    generalize (if hy = true then w.early evs else evs) = evs
    split
    · exact h
    · have h1 := fun news es => deeds_ok (g := deed (fun o evs w => absorb hy p k o none evs w) hy p o news) (fun w e hw => deed_ok hp hf hy o _ e hw) w.t es none (w := w.start o evs) h
      refine close_ok hf o w ?_
      split
      · exact fall_ok hp hf _ _ _ _ _ (h1 _ _)
      · exact h1 _ _

theorem after_ok (hy : Bool) {p : Phase} (hp : p = .user → u = true) : Keeps u t (after hy p) := fun o evs _ h => absorb_ok hy hp _ o none evs h

theorem visitsE_ok : ∀ (n : Nat) (w : W) (c : List Spec) (a : Bool), WOk false t w → WOk false t (visitsE n w c a).1
  | 0, _, _, _, h => h
  | n + 1, w, c, a, h => by
    simp only [visitsE]
    split
    · exact h
    · rename_i q hq
      have h1 : WOk false t (w.at ⟨q.S, q.n (markM .trav w.S q.ws)⟩) := at_ok (step_inv (p := .trav) h hq (by simp))
      have hf : Keeps false t (fun o evs w => absorb false .trav deepest o none evs w) := fun o evs w hw => absorb_ok false (by simp) _ _ _ _ hw
      split
      · have h2 := fun P y => refuse_ok (p := .trav) (by simp) hf P y h1
        split
        · exact h2 _ _
        · exact visitsE_ok n _ _ _ (h2 _ _)
      · split
        · have h2 := absorb_ok false (p := .trav) (by simp) deepest w.t none q.evs h1
          split
          · exact h2
          · exact visitsE_ok n _ _ _ h2
        · exact visitsE_ok n _ _ _ h1

/-- The rounds: if they end without an exception, nothing in the tree waits outside of the branches that are skipped, unless the function of an effect has written a variable during the last
    traversal. -/
theorem roundsE_ok : ∀ (n : Nat) {w : W}, WOk false t w → WOk false t (roundsE n w).1 ∧
    ((roundsE n w).1.halt = none → (roundsE n w).1.wrote = false → (roundsE n w).1.t.waitT = false)
  | 0, w, h => ⟨h, by simp [roundsE]⟩
  | n + 1, w, h => by
    have h1 : WOk false t (visitsE w.t.size { w with t := enter w.t, more := false, wrote := false } [] false).1 :=
      visitsE_ok _ _ _ _ (enter_ok h)
    simp only [roundsE]
    split
    · rename_i hh; exact ⟨h1, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact roundsE_ok n h1
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.and_eq_false_iff, Bool.not_eq_false'] at hc
        refine ⟨h1, fun _ hw => ?_⟩
        rcases hc.2 with g | g
        · rw [hw] at g; cases g
        · exact g

/-- A function that throws nothing runs to its end. -/
theorem cutFn_all (h : Val → Bool) : ∀ (as : List CAct) (S : Sto), (cutFn h as S).2 = none → (cutFn h as S).1 = as
  | [], _, _ => rfl
  | .log l e :: as, S, hn => by
    simp only [cutFn] at hn ⊢
    split at hn
    · cases hn
    · exact congrArg _ (cutFn_all h as _ hn)
  | .set s e :: as, S, hn => by simp only [cutFn] at hn ⊢; exact congrArg _ (cutFn_all h as _ hn)
  | .skip :: as, S, hn => by simp only [cutFn] at hn ⊢; exact congrArg _ (cutFn_all h as _ hn)

theorem renew_ok (k : BName) {w : W} (h : WOk true t w) : WOk true t (renew k w) := by
  unfold renew; split
  · split
    · exact wr_ok (fun _ => rfl) _ _ h
    · exact h
  · exact h

theorem eagerE_ok : ∀ (n : Nat) (o : List BName) {w : W}, WOk true t w → WOk true t (eagerE n o w)
  | 0, _, _, h => h
  | n + 1, o, w, h => by
    simp only [eagerE]
    split
    · exact h
    · split
      · exact eagerE_ok n _ (raise_ok (fun _ => rfl) (after_ok false fun _ => rfl) _ _ _ _ _ h)
      split
      · rename_i s _
        exact eagerE_ok n _ (absorb_ok false (fun _ => rfl) _ _ _ _ (at_ok (go_ok (fun _ => rfl) 1
          (inv_map h h.wf (wake_ok w.S s) fun _ _ _ => rfl))))
      · split
        · exact h
        · rename_i k ks _
          have h1 := renew_ok (outer w.t k) h
          split
          · exact h1
          · rename_i q hq
            exact eagerE_ok n _ (absorb_ok false (fun _ => rfl) _ _ _ _ (at_ok (step_inv (p := .user) h1 hq fun _ => rfl)))

theorem tell_ok {f : Nd → List Ev → W → W} (hf : Keeps true t f) (s : Spec) (rs : List (Nat × Bnd)) : ∀ (es : List Ev) (i : Nat) {w : W}, WOk true t w →
    WOk true t (tell f .user s i rs es w) := by
  have h0 : ∀ (i : Nat) {w : W}, WOk true t w → WOk true t ((rs.filter fun x => x.1 = i).foldl (fun w x => if w.halt.isSome then w else
      reset1 (fun o _ evs w => f o (evs.filter fun e => match e with | .stop t _ => t != s.t | _ => true) w) .user x.2 w) w) := fun i w h =>
    fold_ok (fun w x h => by
      split
      · exact h
      · exact reset1_ok (fun _ => rfl) (fun o _ evs w h => hf o _ w h) _ h) _ h
  intro es
  induction es with
  | nil =>
    intro i w h
    unfold tell; dsimp only
    split <;> exact h0 i h
  | cons e es ih =>
    intro i w h
    unfold tell; dsimp only
    split
    · exact h0 i h
    · refine ih _ ?_
      split
      · exact h0 i h
      · split
        · exact catches_ok (fun _ => rfl) hf _ _ _ _ _ (h0 i h)
        · exact h0 i h

theorem turnE_ok (s : Spec) {w : W} (h : WOk true t w) : WOk true t (turnE w s) := by
  have hf : Keeps true t (after false .user) := after_ok false fun _ => rfl
  unfold turnE
  split
  · exact h
  split
  · exact h
  rename_i x hx
  obtain ⟨hx, hs⟩ := find_mem s t [] [] w.t x h.good hx
  have hw : Wf w.S := h.wf
  obtain ⟨d0, _, _⟩ : Step [] w.S (dec x.e x.x w.S).1 ∧ _ := dec_ok hw hx.known
  have d1 := d0.then (sync_step (dec x.e x.x w.S).1 w.t)
  have hw1 := d1.wf hw
  split
  · exact h
  dsimp only
  split
  · exact at_ok (turn_ok h s).1
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hc
  have h1 : WOk true t { w with S := (dec x.e x.x w.S).1.sync w.t } := idle_u h d1
  have key : ∀ o w', WOk true t w' → WOk true t { eagerE (eagers w') o w' with t := (eagerE (eagers w') o w').t.map calmM } := fun o w' h' =>
    have e := eagerE_ok (eagers w') o h'
    inv_map e e.wf (calm_ok _) fun _ _ _ => rfl
  split
  · exact refuse_ok (fun _ => rfl) hf _ _ h1
  split
  · rename_i P _
    have h2 := runPrg_ok (p := .user) (fun _ => rfl) hf P s (w := ({ w with S := (dec x.e x.x w.S).1.sync w.t } : W).add [.run s.t s.l w.t.dom]) h1
    split
    · exact inv_map h2 h2.wf (calm_ok _) fun _ _ _ => rfl
    · exact key _ _ h2
  have hk : s.k ≠ .pre := fun hk => by have := hx.kind.mp (hs ▸ hk); cases this
  have f0 := runFn_ok (some s.t) true (cutFn (fun v => (w.owned w.t s.t.1 v).isNone) s.fn ((dec x.e x.x w.S).1.sync w.t)).1 _ hw1
  obtain ⟨f1, f2, f3, _⟩ := f0
  refine key _ _ ?_
  split
  · rename_i hn
    have he : x.e = fnExp s.fn := by rw [← hs]; rfl
    rw [cutFn_all _ _ _ hn] at f1 f2 f3 ⊢
    refine tell_ok hf _ _ _ _ (at_ok (m := ⟨_, _⟩) ?_)
    refine inv_map h (f1.wf hw1) (with_ok (mark_after hw1 d1 f1) hk ?_) fun c ha hc => ?_
    · refine ⟨by simp [hk], fun d hd => ?_, fun _ => rfl, fun q => self_ok (keep_clean (q.2 rfl)), fun _ => ⟨_, hw1, f1.grow, by simp only [depsOf, hk, ite_false]⟩⟩
      by_cases hu : s.k = .user
      · exact f2 d (by simpa only [hu, ite_true] using hd)
      · simp only [hu, ite_false] at hd; cases hd
    · exact (keep_gets f1 f3 c ha hc).trans (by rw [src_kept d1 hc (by simp)])
  · have h2 : ∀ (w' : W) rs es, WOk true t (tell (after false .user) .user { s with td := false } 0 rs es (w'.at
        ⟨(runFn (some s.t) true (cutFn (fun v => (w.owned w.t s.t.1 v).isNone) s.fn ((dec x.e x.x w.S).1.sync w.t)).1 ((dec x.e x.x w.S).1.sync w.t)).S,
          w.t.map (markM .user ((dec x.e x.x w.S).1.sync w.t) (runFn (some s.t) true (cutFn (fun v => (w.owned w.t s.t.1 v).isNone) s.fn ((dec x.e x.x w.S).1.sync w.t)).1
            ((dec x.e x.x w.S).1.sync w.t)).ws)⟩)) := fun w' rs es => tell_ok hf _ _ _ _ (at_ok (m := ⟨_, _⟩)
      (inv_map h (f1.wf hw1) (mark_after hw1 d1 f1) fun c ha hc => (keep_gets f1 f3 c ha hc).trans (by rw [src_kept d1 hc (by simp)])))
    split
    · exact h2 _ _ _
    · exact raise_ok (fun _ => rfl) hf _ _ _ _ _ (h2 _ _ _)

theorem done_ok {o : W} (h1 : WOk false t o) (evs : List Ev) : WOk true t (after false .out o.t evs ({ o with cq := [] }.at ⟨o.S, (comN o.t).2⟩)) :=
  after_ok false (by simp) _ _ _ (at_ok (inv_true (m := ⟨_, _⟩) ⟨h1.wf, com_good t [] [] _ h1.good⟩))

theorem open_inv {w : W} (h : WOk true t w) : WOk false t { w with t := w.t.map openM, seen := some w.prev } := inv_map h h.wf (open_ok _) fun _ _ _ => rfl

theorem batchE_ok (k : Nat) {w : W} (h : WOk true t w) : WOk true t (batchE k w) := by
  have h1 := (roundsE_ok k (open_inv h)).1
  simp only [batchE]
  split
  · exact inv_true h1
  · exact fold_ok (fun w s => turnE_ok s) _ (done_ok h1 _)

/-- **A flush** (sec-flushbatch): when it ends without an exception, there is no batch and nothing waits. -/
theorem flushE_ok (r : Nat) : ∀ (k : Nat) {w : W}, WOk true t w → WOk true t (flushE r k w) ∧
    ((flushE r k w).halt = none → (flushE r k w).batch = false ∧ (flushE r k w).t.waits = false)
  | 0, w, h => by
    simp only [flushE]; split
    · exact ⟨h, by simp⟩
    · rename_i hw; exact ⟨h, fun _ => ⟨rfl, by simpa using hw⟩⟩
  | k + 1, w, h => by
    simp only [flushE]; split
    · rename_i hh; exact ⟨h, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact flushE_ok r k (batchE_ok r h)
      · rename_i hw; exact ⟨h, fun _ => ⟨rfl, by simpa using hw⟩⟩

theorem callE_ok (fn : List CAct) {w : W} (h : WOk true t w) : WOk true t (callE fn w).1 := by
  obtain ⟨g1, _, g3, _⟩ := runFn_ok none true (cutFn ends1 fn w.S).1 w.S h.wf
  simp only [callE]
  split
  · rename_i he
    rw [List.isEmpty_iff.mp he] at g1
    exact idle_at h g1
  · exact inv_map h (g1.wf h.wf) (mark_ok (by simp) h.wf g1) (keep_gets g1 g3)

theorem reveal_ok (no : Option Path) (b : Bnd) (i : Nat) {w : W} (h : WOk true t w) : WOk true t (reveal no b i w) :=
  show1_ok (by simp) (fun _ _ _ _ h => absorb_ok false (by simp) _ _ _ _ h) no b i h

theorem task_ok {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (k : Nat) (x : Task) {w : W} (h : WOk true t w) : WOk true t (task f k w x) := by
  unfold task
  split
  · exact h
  split
  · split
    · exact (flushE_ok k k h).1
    · exact h
  · split
    · split
      · exact hf _ (absorb_ok false (by simp) _ _ _ _ (at_ok (switch_ok (by simp) _ _ h)))
      · exact h
    · exact h
  · unfold W.give; dsimp only; split <;> exact h
  · split
    · exact reveal_ok _ _ _ h
    · exact h
  · split
    · exact h
    · rename_i v _ b _
      have h1 : WOk true t (w.ensure.at (wr .out b.err v w.m)) := at_ok (wr_ok (by simp) _ _ h)
      cases b.onerror with
      | none =>
        dsimp only
        split
        · exact reveal_ok _ _ _ h1
        · exact h1
      | some fn =>
        dsimp only
        have h2 := callE_ok (fn.takeWhile fun a => match a with | .set s _ => decide (s ≠ b.req) | _ => true) h1
        split
        · exact raise_ok (by simp) (after_ok false (by simp)) _ _ _ _ _ h2
        · split
          · exact reveal_ok _ _ _ h2
          · exact h2

theorem drain_ok {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (k : Nat) {w : W} (h : WOk true t w) : WOk true t (drain f k w) := fold_ok (fun _ x => task_ok hf k x) _ h

/-- **What `flushSync()` leaves**: no task and no batch, unless an exception left it. -/
theorem syncE_ok (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → WOk true t (syncE k n w) ∧
    ((syncE k n w).halt = none → (syncE k n w).tasks = [] ∧ (syncE k n w).batch = false)
  | 0, w, h => by
    simp only [syncE]; split
    · rename_i hc; simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc; exact ⟨h, fun _ => hc⟩
    · exact ⟨h, by simp⟩
  | n + 1, w, h => by
    simp only [syncE]; split
    · rename_i hh; exact ⟨h, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact syncE_ok k n (drain_ok (f := id) (fun _ h => h) k h)
      · rename_i ht
        split
        · exact syncE_ok k n (flushE_ok k k h).1
        · rename_i hb; exact ⟨h, fun _ => ⟨by simpa using ht, by simpa using hb⟩⟩

theorem flushSync_ok (k : Nat) {w : W} (h : WOk true t w) : WOk true t (flushSync k w) ∧
    ((flushSync k w).halt = none → (flushSync k w).tasks = [] ∧ (flushSync k w).batch = false) := syncE_ok k k (w := { w with sync := true }) h

theorem gone1_ok (a : Awt) (ok : Bool) (v : Val) {w : W} (h : WOk true t w) : WOk true t (gone1 a ok v w) := by
  unfold gone1; split
  · exact at_ok (switch_ok (by simp) _ _ h)
  · split
    · exact h
    · exact raise_ok (by simp) (after_ok false (by simp)) _ _ _ _ _ h

theorem arrive_ok (a : Awt) (ok : Bool) (v : Val) {w : W} (h : WOk true t w) : WOk true t (arrive a ok v w) := by
  have h1 := absorb_ok false (p := .out) (by simp) deepest w.t none (switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m).2
    (w := w.ensure.at (switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m).1) (at_ok (switch_ok (by simp) _ _ h))
  exact gone1_ok _ _ _ h1

theorem settledE_ok (k n : Nat) (L : Path) (i : Nat) {w : W} (h : WOk true t w) : WOk true t (settled k n L i w) := by
  unfold settled
  split
  · split
    · exact h
    · rename_i a _ ok v _ _ _ _
      exact (flushSync_ok k (w := { arrive a ok v (w.finish L) with halt := none }) (arrive_ok a ok v (w := w.finish L) h)).1
  · exact h

theorem microE_ok (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → WOk true t (microE k n w)
  | 0, w, h => by simp only [microE]; split <;> exact h
  | n + 1, w, h => by
    simp only [microE]; split
    · exact h
    · split
      · exact h
      · exact microE_ok k n (settledE_ok _ _ _ _ h)
      · rename_i q _; exact microE_ok k n (flushSync_ok k (w := { w with queue := q }) h).1
      · split
        · exact microE_ok k n (drain_ok (f := flushSync k) (fun _ h => (flushSync_ok k h).1) k h)
        · exact microE_ok k n h

theorem reset_ok (b : Bnd) {w : W} (h : WOk true t w) : WOk true t (reset b w) := reset1_ok (by simp) (fun _ _ _ _ h => absorb_ok false (by simp) _ _ _ _ h) b h

theorem handler_ok : ∀ (as : List CAct) {w : W}, WOk true t w → WOk true t (handler as w)
  | [], _, h => h
  | a :: as, w, h => by
    simp only [handler]; split
    · exact h
    · split
      · split
        · exact handler_ok as (reset_ok _ h)
        · exact handler_ok as (callE_ok _ h)
      · exact handler_ok as (callE_ok _ h)

/-- **Every operation keeps the state good**, also one that ends with an exception. -/
theorem op_okE (o : OpE) {w : W} (h : WOk true t w) : WOk true t (o.run w) := by
  unfold OpE.run
  split
  · exact h
  split
  · exact (flushSync_ok _ h).1
  · exact microE_ok _ _ h
  · split <;> exact h
  · split
    · exact h
    · exact after_ok false (by simp) _ _ { w with dead := true } h
  · split
    · exact h
    · exact wr_ok (by simp) _ _ h
  · split
    · exact handler_ok _ h
    · exact h

theorem runE_ok : ∀ (os : List OpE) {w : W}, WOk true t w → WOk true t (runE os w).1
  | [], _, h => h
  | o :: os, w, h => runE_ok os (op_okE o (w := { w with evs := [] }) h)

theorem begin_ok (hy : Bool) (h : Src) {S : Sto} {n : Nd} (evs : List Ev) (g : Inv true t ⟨S, n⟩) : WOk true t (begin hy h S n evs) := by
  have h1 : WOk true t (absorb hy .out deepest bare none evs ({ S := S, t := n : W }).ensure) := absorb_ok hy (by simp) _ _ _ _ (ens_ok g)
  simp only [begin]
  split
  · exact fold_ok (fun w b hw => by split <;> exact hw) _ (at_ok (wr_ok (by simp) _ _ h1))
  · exact h1

theorem mountE_ok (hy thr : Bool) (p : AppY) : WOk true (p.lower hy thr).lower.tm (mountE hy thr p) := by
  obtain ⟨h1, _, h3⟩ := inst_ok (u := true) (p.lower hy thr).lower.tm [] [] .empty wf_empty
  exact begin_ok hy _ _ (inv_sync ⟨h1.wf wf_empty, h3⟩)

/-! ## A change always has a batch -/

/-- If no exception has left an operation, then either there is a batch, which a microtask or `flushSync()` flushes, or nothing
    in the tree waits. -/
def Live (w : W) : Prop := w.halt = none → w.dead = false → w.batch = true ∨ w.t.waits = false

@[simp] theorem shows_b (w : W) (b : Bnd) : (w.shows b).batch = w.batch := rfl
@[simp] theorem push_b (w : W) (x : Task) : (w.push x).batch = w.batch := rfl
@[simp] theorem add_b (w : W) (x : List Ev) : (w.add x).batch = w.batch := rfl
@[simp] theorem at_b (w : W) (m : M) : (w.at m).batch = w.batch := rfl
@[simp] theorem put_b (w : W) (m : M) : (w.put m).batch = w.batch := rfl
@[simp] theorem ensure_b (w : W) : w.ensure.batch = true := by
  unfold W.ensure; split
  · assumption
  · dsimp only; split <;> rfl
@[simp] theorem listen_b (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).batch = w.batch := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

theorem takes_b (p : Phase) (b : Bnd) (v : Val) (w : W) : (takes p b v w).batch = w.batch := rfl

/-- What follows from side effects does not end the batch. -/
def Stays (f : Nd → List Ev → W → W) : Prop := ∀ o evs w, w.batch = true → (f o evs w).batch = true

theorem fold_b {α : Type} {f : W → α → W} (hf : ∀ w x, w.batch = true → (f w x).batch = true) : ∀ (xs : List α) {w : W}, w.batch = true → (xs.foldl f w).batch = true
  | [], _, h => h
  | x :: xs, w, h => fold_b hf xs (hf w x h)

theorem catches_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) {w : W} (h : w.batch = true) :
    (catches f p o ex P b v w).batch = true := by
  unfold catches
  split
  · exact h
  · split
    · exact h
    · have h1 : ({ f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying } with dying := w.dying } : W).batch = true := hf o _ { w with dying := b.L :: w.dying } h
      dsimp only
      split <;> exact h1

theorem raise_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w : W} (h : w.batch = true) :
    (raise f p o no ex P v w).batch = true := by
  unfold raise; split
  · exact catches_b hf _ _ _ _ _ _ h
  · exact catches_b hf _ _ _ _ _ _ h
  · exact h

theorem hear_b {f : Nd → List Ev → W → W} (hf : Stays f) (hy : Bool) (p : Phase) {w : W} (x : Path × Val) (h : w.batch = true) : (hear f hy p w x).batch = true := by
  unfold hear
  split
  · split
    · rw [listen_b]; exact h
    · dsimp only
      split
      · exact h
      · split
        · exact h
        · exact hf _ _ _ h
  · exact h

theorem show1_b {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, w.batch = true → (f o no evs w).batch = true) (p : Phase) (no : Option Path) (b : Bnd) (i : Nat) (w : W) :
    (show1 f p no b i w).batch = true := hf _ _ _ _ (by simp)

theorem reset1_b {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, w.batch = true → (f o no evs w).batch = true) (p : Phase) (b : Bnd) {w : W} (h : w.batch = true) :
    (reset1 f p b w).batch = true := by
  unfold reset1; split
  · dsimp only
    split
    · exact ensure_b _
    · exact show1_b hf _ _ _ _ _
  · exact h

theorem saw_b (S : Sto) : ∀ (ws : List CE) (w : W), (w.saw S ws).batch = w.batch
  | [], _ => rfl
  | _ :: ws, _ => saw_b S ws _

theorem look_b (w : W) (td : Bool) (e : CE) : (w.look td e).1.batch = w.batch := by unfold W.look; split <;> rfl

theorem assign_b (p : Phase) (td : Bool) (s : Src) (x : V) {w : W} (h : w.batch = true) : (w.assign p td s x).batch = true := by
  have h1 : (if p = .out then w.ensure else w).batch = true := by split <;> simp [h]
  unfold W.assign; dsimp only; split
  · exact h1
  · show (W.saw _ _ _).batch = true; rw [saw_b]; exact h1

theorem caught_b {a : PS} (h : a.w.batch = true) : a.caught.w.batch = true := by unfold PS.caught; split <;> exact h

theorem execP_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (td : Bool) (P : Prg) :
    ∀ (as : List CAct) (k i : Nat) (a : PS), a.w.batch = true → (execP f p td P k i as a).w.batch = true
  | [], k, i, a, h => by cases k <;> simpa only [execP] using h
  | c :: as, k + 1, i, a, h => by simp only [execP]; exact execP_b hf p td P as _ _ a h
  | .skip :: as, 0, i, a, h => by simp only [execP]; exact execP_b hf p td P as _ _ a h
  | .set s e :: as, 0, i, a, h => by
    simp only [execP]
    split
    · exact h
    · split
      · exact execP_b hf p td P as _ _ _ (caught_b (hf _ _ _ h))
      · split
        · exact execP_b hf p td P as _ _ _ (caught_b (reset1_b (fun o _ evs w h => hf o evs w h) _ _ h))
        · exact execP_b hf p td P as _ _ _ (assign_b _ _ _ _ (by rw [look_b]; exact h))
  | .log l e :: as, 0, i, a, h => by
    have h1 : (a.w.look td e).1.batch = true := by rw [look_b]; exact h
    simp only [execP]
    split
    · exact h
    · split
      · split
        · exact execP_b hf p td P as _ _ _ h1
        · split
          · exact execP_b hf p td P as _ _ _ (catches_b hf _ _ _ _ _ _ h1)
          · split
            · exact execP_b hf p td P as _ _ _ h1
            · exact h1
      · split
        · exact execP_b hf p td P as _ _ _ h1
        · exact h1
        · exact execP_b hf p td P as _ _ _ h1
        · exact execP_b hf p td P as _ _ _ h1
        · exact execP_b hf p td P as _ _ _ h1

theorem runTd_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (w : W) (P : Prg) (h : w.batch = true) : (runTd f p w P).batch = true := by
  unfold runTd; split
  · have h1 := execP_b hf p true P P.td 0 0 { w := w.put (wr p (P.cell 1) .undef w.m) } h
    dsimp only
    split
    · exact h1
    · exact raise_b hf _ _ _ _ _ _ h1
  · exact h

theorem cells_b (p : Phase) (ss : List Src) (v : Val) {w : W} (h : w.batch = true) : (w.cells p ss v).batch = true :=
  fold_b (f := fun w s => w.put (wr p s v w.m)) (fun _ _ h => h) ss h

theorem track_b (p : Phase) (s : Spec) (nx own : Option Stat) (w : W) : (w.track p s nx own).batch = w.batch := by unfold W.track; split <;> rfl

theorem settle_b (P : Prg) (w : W) : (w.settle P).batch = w.batch := by unfold W.settle; split <;> rfl

theorem create_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (P : Prg) {w : W} (h : w.batch = true) : (w.create f p P).batch = true := by
  unfold W.create; split
  · exact h
  · dsimp only
    split <;> exact hf _ _ _ h

theorem runPrg_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (P : Prg) (s : Spec) {w : W} (h : w.batch = true) : (runPrg f p P s w).1.batch = true := by
  have h2 : ∀ nx, (before f p P s nx w).batch = true := fun nx => by
    refine runTd_b hf _ _ P (fold_b (fun w i hw => ?_) _ (by rw [track_b]; exact cells_b _ _ _ h))
    split
    · exact hf _ _ _ hw
    · exact hw
  have h3 : ∀ on nx (a : PS), a.w.batch = true → (commitP p P s nx on a).batch = true := fun on nx a h => by
    unfold commitP; split
    · rw [track_b]; exact cells_b _ _ _ h
    · exact h
  have h4 : ∀ on err (w : W), w.batch = true → (finish f p P s on err w).batch = true := fun on err w h => by
    unfold finish; split
    · split
      · exact h
      · exact raise_b hf _ _ _ _ _ _ h
    · split
      · exact h
      · split
        · rw [settle_b]; exact h
        · exact runTd_b hf _ _ P h
  unfold runPrg
  dsimp only
  split
  · exact h2 _
  · have h5 := fun on err nx => h4 on err _ (h3 on nx _ (execP_b hf p false P P.code 0 0 { w := _ } (h2 nx)))
    split
    · exact create_b hf p P (h5 _ _ _)
    · exact h5 _ _ _

theorem deed_b {f : Nd → List Ev → W → W} (hf : Stays f) (hy : Bool) (p : Phase) (o : Nd) (news : List Bnd) (w : W) (e : Ev) (h : w.batch = true) :
    (deed f hy p o news w e).batch = true := by
  unfold deed
  split
  · dsimp only
    split
    · split
      · exact runPrg_b hf _ _ _ (w := { w with ahead := w.ahead.filter _ }) h
      · exact h
    · exact h
  · split
    · split
      · exact runTd_b hf _ _ _ h
      · exact h
    · exact h
  · split
    · split
      · exact catches_b hf _ _ _ _ _ _ (w := { w with ahead := _ :: w.ahead }.add _) h
      · exact h
    · split
      · exact hear_b hf hy p _ h
      · split
        · unfold latch; split
          · split <;> exact h
          · exact h
        · split
          · unfold W.asks; split <;> exact h
          · split
            · split
              · exact catches_b hf _ _ _ _ _ _ h
              · exact h
            · exact h
  · exact h

theorem deeds_b {g : W → Ev → W} (hg : ∀ w e, w.batch = true → (g w e).batch = true) (o : Nd) : ∀ (es : List Ev) (x : Option Tag) {w : W}, w.batch = true →
    (deeds g o x es w).batch = true
  | [], x, w, h => by unfold deeds; split <;> exact h
  | e :: es, x, w, h => by
    unfold deeds
    split
    · exact h
    · split
      · exact deeds_b hg o es _ (hg _ _ h)
      · dsimp only
        split
        · exact deeds_b hg o es _ (w := w.add _) h
        · exact deeds_b hg o es _ (hg (w.add _) _ h)

theorem fall_b {f : Nd → List Ev → W → W} (hf : Stays f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (w0 : W) (x : Tag × Val) {w : W} (h : w.batch = true) :
    (fall f p o no ex w0 x w).batch = true := by
  unfold fall; dsimp only
  split
  · exact raise_b hf _ _ _ _ _ _ (w := { w with ahead := _ }) h
  · have h1 : (w0.back (f w.t (W.newStops { w with ahead := x.1 :: w.ahead } o x.1.1) { w with ahead := x.1 :: w.ahead })).batch = true := hf _ _ { w with ahead := _ } h
    split
    · exact h1
    · exact raise_b hf _ _ _ _ _ _ h1

theorem close_b {f : Nd → List Ev → W → W} (hf : Stays f) (o : Nd) (w0 : W) {w : W} (h : w.batch = true) : (close f o w0 w).batch = true := by
  unfold close; split
  · exact h
  · split
    · exact hf _ _ { w with halt := none } h
    · exact h

theorem absorb_b (hy : Bool) (p : Phase) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) {w : W}, w.batch = true → (absorb hy p k o no evs w).batch = true
  | 0, _, _, _, _, h => h
  | k + 1, o, no, evs, w, h => by
    have hf : Stays (fun o evs w => absorb hy p k o none evs w) := fun o evs w hw => absorb_b hy p k o none evs hw
    have h1 := fun evs news es => deeds_b (g := deed (fun o evs w => absorb hy p k o none evs w) hy p o news) (fun w e hw => deed_b hf hy p o _ w e hw) w.t es none (w := w.start o evs) h
    simp only [absorb]
    generalize (if hy = true then w.early evs else evs) = evs
    split
    · exact h
    · refine close_b hf o w ?_
      split
      · exact fall_b hf p _ _ _ _ _ (h1 _ _ _)
      · exact h1 _ _ _

theorem reveal_b (no : Option Path) (b : Bnd) (i : Nat) (w : W) : (reveal no b i w).batch = true := show1_b (fun _ _ _ _ h => absorb_b _ _ _ _ _ _ h) _ _ _ _ _

theorem callE_b (fn : List CAct) (w : W) : (callE fn w).1.batch = true ∨ ((callE fn w).1.batch = w.batch ∧ (callE fn w).1.t = w.t) := by
  simp only [callE]; split
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl (by simp)

theorem task_live {f : W → W} (hl' : ∀ w, WOk true t w → Live w → Live (f w)) (k : Nat) (x : Task) {w : W} (h : WOk true t w) (hl : Live w) : Live (task f k w x) := by
  unfold task
  split
  · exact hl
  split
  · split
    · exact fun hn _ => .inr ((flushE_ok k k h).2 hn).2
    · exact hl
  · split
    · split
      · exact hl' _ (absorb_ok false (by simp) _ _ _ _ (at_ok (switch_ok (by simp) _ _ h))) fun _ _ => .inl (absorb_b _ _ _ _ _ _ (by simp))
      · exact hl
    · exact hl
  · unfold W.give; dsimp only; split <;> exact hl
  · split
    · exact fun _ _ => .inl (reveal_b ..)
    · exact hl
  · split
    · exact hl
    · rename_i v _ b _
      cases b.onerror with
      | none =>
        dsimp only
        split
        · exact fun _ _ => .inl (reveal_b ..)
        · exact fun _ _ => .inl (by simp)
      | some fn =>
        dsimp only
        have h2 : ∀ fn, (callE fn (w.ensure.at (wr .out b.err v w.m))).1.batch = true := fun fn => by
          rcases callE_b fn (w.ensure.at (wr .out b.err v w.m)) with h | h
          · exact h
          · rw [h.1]; simp
        split
        · exact fun _ _ => .inl (raise_b (fun _ _ _ h => absorb_b _ _ _ _ _ _ h) _ _ _ _ _ _ (h2 _))
        · split
          · exact fun _ _ => .inl (reveal_b ..)
          · exact fun _ _ => .inl (h2 _)

theorem drain_live {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (hl' : ∀ w, WOk true t w → Live w → Live (f w)) (k : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (drain f k w) := by
  have : ∀ (xs : List Task) {w : W}, WOk true t w → Live w → Live (xs.foldl (task f k) w) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun h hl => ih (task_ok hf k x h) (task_live hl' k x h hl)
  exact this _ (w := { w with tasks := [], gen := w.gen + 1 }) h hl

theorem syncE_live (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → Live w → Live (syncE k n w)
  | 0, w, h, hl => by
    simp only [syncE]; split
    · exact hl
    · exact fun h => by simp at h
  | n + 1, w, h, hl => by
    simp only [syncE]; split
    · exact hl
    · split
      · exact syncE_live k n (drain_ok (f := id) (fun _ h => h) k h) (drain_live (f := id) (fun _ h => h) (fun _ _ h => h) k h hl)
      · split
        · exact syncE_live k n (flushE_ok k k h).1 fun hn _ => .inr ((flushE_ok k k h).2 hn).2
        · exact hl

theorem flushSync_live (k : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (flushSync k w) :=
  syncE_live k k (w := { w with sync := true }) h hl

theorem arrive_b (a : Awt) (ok : Bool) (v : Val) (w : W) : (arrive a ok v w).batch = true := by
  have h1 := fun (g : List (Src × Val)) => absorb_b false .out deepest w.t none (switch .out g a.st w.m).2 (w := w.ensure.at (switch .out g a.st w.m).1) (by simp)
  have h2 : ∀ ok (w : W), w.batch = true → (gone1 a ok v w).batch = true := fun ok w h => by
    unfold gone1; split
    · exact h
    · split
      · exact h
      · exact raise_b (fun _ _ _ h => absorb_b _ _ _ _ _ _ h) _ _ _ _ _ _ h
  exact h2 _ _ (h1 _)

theorem settledE_live (k n : Nat) (L : Path) (i : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (settled k n L i w) := by
  unfold settled
  split
  · split
    · exact hl
    · rename_i a _ ok v _ _ _ _
      have g := flushSync_live k (w := { arrive a ok v (w.finish L) with halt := none }) (arrive_ok a ok v (w := w.finish L) h)
        (fun _ _ => .inl (arrive_b a ok v _))
      intro hn hd
      refine g ?_ hd
      cases ha : (arrive a ok v (w.finish L)).halt with
      | none => simpa [ha] using hn
      | some x => simp [ha] at hn
  · exact hl

theorem microE_live (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → Live w → Live (microE k n w)
  | 0, w, h, hl => by
    simp only [microE]; split
    · exact hl
    · exact fun h => by simp at h
  | n + 1, w, h, hl => by
    simp only [microE]; split
    · exact hl
    · split
      · exact hl
      · rename_i q _
        exact microE_live k n (settledE_ok _ _ _ _ (w := { w with queue := q }) h) (settledE_live _ _ _ _ (w := { w with queue := q }) h hl)
      · rename_i q _
        exact microE_live k n (flushSync_ok k (w := { w with queue := q }) h).1 (flushSync_live k (w := { w with queue := q }) h hl)
      · rename_i q _
        split
        · exact microE_live k n (drain_ok (f := flushSync k) (fun _ h => (flushSync_ok k h).1) k (w := { w with queue := q }) h)
            (drain_live (f := flushSync k) (fun _ h => (flushSync_ok k h).1) (fun _ h hl => flushSync_live k h hl) k (w := { w with queue := q }) h hl)
        · exact microE_live k n (w := { w with queue := q }) h hl

theorem callE_live (fn : List CAct) {w : W} (hl : Live w) : Live (callE fn w).1 := by
  rcases callE_b fn w with h | h
  · exact fun _ _ => .inl h
  · intro hn hd
    have e : (callE fn w).1.halt = w.halt ∧ (callE fn w).1.dead = w.dead := by
      simp only [callE]; split
      · exact ⟨rfl, rfl⟩
      · unfold W.ensure; split
        · exact ⟨rfl, rfl⟩
        · dsimp only; split <;> exact ⟨rfl, rfl⟩
    rw [h.1, h.2]; exact hl (e.1 ▸ hn) (e.2 ▸ hd)

theorem reset_live (b : Bnd) {w : W} (hl : Live w) : Live (reset b w) := by
  unfold reset reset1; split
  · dsimp only
    split
    · exact fun _ _ => .inl (ensure_b _)
    · exact fun _ _ => .inl (show1_b (fun _ _ _ _ h => absorb_b _ _ _ _ _ _ h) _ _ _ _ _)
  · exact hl

theorem handler_live : ∀ (as : List CAct) {w : W}, Live w → Live (handler as w)
  | [], _, h => h
  | a :: as, w, h => by
    simp only [handler]; split
    · exact h
    · split
      · split
        · exact handler_live as (reset_live _ h)
        · exact handler_live as (callE_live _ h)
      · exact handler_live as (callE_live _ h)

theorem op_live (o : OpE) {w : W} (h : WOk true t w) (hl : Live w) : Live (o.run w) := by
  unfold OpE.run
  split
  · exact hl
  split
  · exact flushSync_live _ h hl
  · exact microE_live _ _ h hl
  · split <;> exact hl
  · split
    · exact hl
    · exact fun _ hd => by simp at hd
  · split
    · exact hl
    · exact fun _ _ => .inl (by simp)
  · split
    · exact handler_live _ hl
    · exact hl

theorem begin_live (hy : Bool) (h : Src) (S : Sto) (n : Nd) (evs : List Ev) : Live (begin hy h S n evs) := by
  refine fun _ _ => .inl ?_
  simp only [begin]
  split
  · exact fold_b (fun w b h => by split <;> exact h) _ (absorb_b _ _ _ _ _ _ (by simp))
  · exact absorb_b _ _ _ _ _ _ (by simp)

theorem runE_live : ∀ (os : List OpE) {w : W}, WOk true t w → Live w → Live (runE os w).1
  | [], _, _, h => h
  | o :: os, w, h, hl => runE_live os (op_okE o (w := { w with evs := [] }) h) (op_live o (w := { w with evs := [] }) h hl)

/-- A state that a component reaches: after `mount` (or the start of `hydrate`, `hy`) and operations. -/
def ReachedE (hy thr : Bool) (p : AppY) (w : W) : Prop := ∃ os, w = (runE os (mountE hy thr p)).1

/-- **Any component on the client, after `flushSync()`** (conformance.runtime.client): a component with `{#await}` blocks, boundaries and
    expressions that throw is in some state that it reaches by any events, writes, promises that settle and microtasks. If
    `flushSync()` returns and throws nothing, then no task and no batch is left, and the component is settled: the DOM, the
    effects and the handlers are those for the current values, among which are the state of each `{#await}` and the mode of each
    boundary, and no effect has read something that changed since. -/
theorem client_finished {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) :
    (flushSync k w).tasks = [] ∧ (flushSync k w).batch = false ∧
      Settled (p.lower hy thr).lower.tm (flushSync k w).S (flushSync k w).t := by
  obtain ⟨os, rfl⟩ := h
  have h1 := runE_ok os (mountE_ok hy thr p)
  have h2 := runE_live os (mountE_ok hy thr p) (begin_live hy _ _ _ _)
  obtain ⟨g1, g2⟩ := flushSync_ok k h1
  obtain ⟨a, b⟩ := g2 hn
  refine ⟨a, b, settled_ok g1 ?_⟩
  rcases flushSync_live k h1 h2 hn hd with h | h
  · rw [b] at h; cases h
  · exact h

/-- The same for the source text: the DOM and the effects of `AppX.sem` (package 00-front-19) for the current values. -/
theorem client_dom {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) : (flushSync k w).dom = ((p.lower hy thr).sem (seeA (flushSync k w).S)).dom ∧
      (flushSync k w).t.ends.map (·.spec) = ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs := by
  obtain ⟨_, _, g⟩ := client_finished h k hd hn
  have g := settled_source g
  exact ⟨by rw [← g.1]; simp only [W.dom, hd]; rfl, g.2.2⟩

/-- **`unmount`** (conformance.runtime.client): after such a flush it empties the target and calls the teardown functions of all effects for the
    current values, each once, in the order of the effect tree. `after` runs the statements of those that have some. -/
theorem client_unmountE {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) :
    ((OpE.op .unmount).run (flushSync k w)).evs = (after false .out (flushSync k w).t (teardowns ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs) { flushSync k w with dead := true }).evs ∧
      ((OpE.op .unmount).run (flushSync k w)).dom = [] := by
  obtain ⟨_, _, g⟩ := client_finished h k hd hn
  have h3 := (settled_source g).2.2
  have e : (flushSync k w).t.stop = teardowns ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs := by
    rw [stop_ends, ran_stop _ fun x hx => (g.ran x hx).1, h3]
  have : (OpE.op .unmount).run (flushSync k w) = { after false .out (flushSync k w).t (flushSync k w).t.stop { flushSync k w with dead := true } with dead := true, batch := false } := by
    simp [OpE.run, hn, hd]
  rw [this, e]
  exact ⟨rfl, rfl⟩

/-- Side effects that start nothing are only added. -/
theorem absorb_quiet (p : Phase) (k : Nat) (o : Nd) (no : Option Path) {evs : List Ev} (h : loud evs = false) (w : W) : absorb false p (k + 1) o no evs w = w.add evs := by
  simp [absorb, h]

/-- A component in which no teardown function has statements: the teardown functions only log. -/
theorem client_unmount_logs {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) (hq : loud (teardowns ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs) = false) :
    ((OpE.op .unmount).run (flushSync k w)).evs = (flushSync k w).evs ++ teardowns ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs := by
  rw [(client_unmountE h k hd hn).1]
  exact congrArg W.evs (absorb_quiet .out 63 _ none hq _)

end SvelteSSR.Pkg00Front26
