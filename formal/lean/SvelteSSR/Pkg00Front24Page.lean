/-
  Annex D.7 (SvelteSSR), work package 00-front-24: recursive snippets and the two documents on the machine of package 00-front-22
  (conformance.runtime.client, conformance.profile.hydration).

  The meaning of a recursive snippet has a bound (`AppX.fuel`). `see_fuel`: for a state in which no effect of the component marks the end of
  the fuel, every larger bound gives the same meaning, the same DOM, effects and handlers. `settled_fuel` and `batch_fuel` give this for
  what the machine does: the tree itself says whether the fuel was enough (`Fits`), and then the state after a flush, and the DOM that the
  user effects of each batch see, are those of the component with any larger bound. The command checks `Fits` (`fitsOps`).

  `client_page` and `hydrate_page` state what the user sees in the target and in `document.head`.
-/
import SvelteSSR.Pkg00Front24Throw
import SvelteSSR.Pkg00Front23Fuel

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front23 hiding client_page hydrate_page
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Larger bounds -/

/-- Two meanings are the same if the first does not reach the end of the fuel. -/
def SameS (x y : See) : Prop := NoDeep x.effs → x = y

variable {S : Sto}

theorem sameS_cons {a b a' b' : See} (h1 : SameS a a') (h2 : SameS b b') : SameS ((seeA S).cons a b) ((seeA S).cons a' b') := by
  intro h
  obtain ⟨g1, g2⟩ := noDeep_append.mp h
  rw [h1 g1, h2 g2]

theorem sameS_el (n : EName) (as : List (String × CE)) (hs : List (Hnd (List CAct))) {r r' : See} (h : SameS r r') :
    SameS ((seeA S).el n as hs r) ((seeA S).el n as hs r') := fun g => by rw [h g]

theorem sameS_comp (L : Path) (env : Env) (ss : List Stmt) {r r' : See} (h : SameS r r') :
    SameS ((seeA S).comp L env ss r) ((seeA S).comp L env ss r') := fun g => by
  rw [h (noDeep_append.mp (noDeep_append.mp g).1).2]

theorem sameS_ifb (c : CE) {a b a' b' : See} (h1 : SameS a a') (h2 : SameS b b') : SameS ((seeA S).ifb c a b) ((seeA S).ifb c a' b') := by
  intro g
  simp only [seeA] at g ⊢
  split at g <;> rename_i h
  · simp only [h, ite_true, h1 g]
  · simp only [h, h2 g, Bool.false_eq_true, ite_false]

theorem sameS_each (keyed : Bool) (e : CE) {f f' : Nat → See} (h : ∀ k, SameS (f k) (f' k)) :
    SameS ((seeA S).each keyed e f) ((seeA S).each keyed e f') := by
  intro g
  have g := noDeep_flatMap.mp g
  have he : ∀ k ∈ keysOf keyed (pv S e).v, f k = f' k := fun k hk => h k (g k hk)
  simp only [seeA, See.mk.injEq]
  refine ⟨Pkg00Front23.flat_congr fun k hk => by rw [he k hk], Pkg00Front23.flat_congr fun k hk => by rw [he k hk], funext fun up => Pkg00Front23.flat_congr fun k hk => by rw [he k hk], ?_⟩
  exact propext ⟨fun h => ⟨h.1, fun k hk => he k hk ▸ h.2 k hk⟩, fun h => ⟨h.1, fun k hk => (he k hk).symm ▸ h.2 k hk⟩⟩

theorem sameS_deep (L : Path) (env : Env) (r y : See) : SameS ((seeA S).comp L env [deepStmt] r) y := by
  intro h
  have := (noDeep_append.mp (noDeep_append.mp h).1).1
  revert this
  simp [NoDeep, scriptEffs, deepStmt, specOf]

/-- Meanings of snippets that are the same. -/
def SameL (sm sm' : List (List CE → Path → See)) : Prop :=
  sm.length = sm'.length ∧ ∀ (i : Nat) (f g : List CE → Path → See), sm[i]? = some f → sm'[i]? = some g → ∀ args L, SameS (f args L) (g args L)

theorem SameL.snoc {sm sm' : List (List CE → Path → See)} (h : SameL sm sm') {f g : List CE → Path → See}
    (hf : ∀ args L, SameS (f args L) (g args L)) : SameL (sm ++ [f]) (sm' ++ [g]) := by
  refine ⟨by simp [h.1], fun i f' g' h1 h2 args L => ?_⟩
  by_cases hi : i < sm.length
  · rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left (h.1 ▸ hi)] at h2
    exact h.2 i f' g' h1 h2 args L
  · have hl : i = sm.length := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp at this; omega
    subst hl
    rw [h.1] at h2
    simp only [List.getElem?_concat_length, Option.some.injEq] at h1 h2
    subst h1 h2
    exact hf args L

theorem same_iter {z z' : List CE → Path → See} {f f' : (List CE → Path → See) → List CE → Path → See}
    (hz : ∀ args L y, SameS (z args L) y)
    (hf : ∀ g g' : List CE → Path → See, (∀ args L, SameS (g args L) (g' args L)) → ∀ args L, SameS (f g args L) (f' g' args L)) :
    ∀ (k n : Nat), k ≤ n → ∀ args L, SameS (iter z f k args L) (iter z' f' n args L)
  | 0, _, _, args, L => hz args L _
  | k + 1, 0, h, _, _ => absurd h (by omega)
  | k + 1, n + 1, h, args, L => hf _ _ (same_iter hz hf k n (by omega)) args L

mutual
theorem deeperS {k n : Nat} (hk : k ≤ n) : ∀ (t : Sx) (L : Path) (env : Env) (sm sm' : List (List CE → Path → See)), SameL sm sm' →
    SameS (t.sem k (seeA S) L env sm) (t.sem n (seeA S) L env sm')
  | .text _, _, _, _, _, _ | .html .., _, _, _, _, _ => fun _ => by simp only [Sx.sem]
  | .el tag as click hooks kids, L, env, sm, sm', h => by
    simp only [Sx.sem]
    split
    · exact sameS_el _ _ _ (deeperSL hk kids _ _ _ _ _ h)
    · exact sameS_comp _ _ _ (sameS_cons (sameS_el _ _ _ (deeperSL hk kids _ _ _ _ _ h)) fun _ => rfl)
  | .dyn ns e as click hooks kids, L, env, sm, sm', h => by
    simp only [Sx.sem]
    exact sameS_each _ _ fun k => sameS_cons (fun _ => rfl) (sameS_cons (sameS_el _ _ _ (deeperSL hk kids _ _ _ _ _ h)) fun _ => rfl)
  | .ifb c a b, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_ifb _ (deeperSL hk a _ _ _ _ _ h) (deeperSL hk b _ _ _ _ _ h)
  | .each keyed c body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_each _ _ fun k => deeperSL hk body _ _ _ _ _ h
  | .key e body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_each _ _ fun k => deeperSL hk body _ _ _ _ _ h
  | .const e rest, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_comp _ _ _ (deeperSL hk rest _ _ _ _ _ h)
  | .snippet n' body rest, L, env, sm, sm', h => by
    simp only [Sx.sem]
    exact sameS_comp _ _ _ (deeperSL hk rest _ _ _ _ _ (h.snoc fun args L' => sameS_comp _ _ _ (deeperSL hk body _ _ _ _ _ h)))
  | .srec n' body rest, L, env, sm, sm', h => by
    simp only [Sx.sem]
    refine sameS_comp _ _ _ (deeperSL hk rest _ _ _ _ _ (h.snoc fun args L' => ?_))
    refine same_iter (fun args L y => ?_) (fun g g' hg args L => ?_) k n hk args L'
    · exact sameS_deep _ _ _ _
    · exact sameS_comp _ _ _ (deeperSL hk body _ _ _ _ _ (h.snoc hg))
  | .render i args, L, env, sm, sm', h => by
    simp only [Sx.sem]
    cases h1 : sm[i]? with
    | none =>
      have : sm'[i]? = none := by have := h.1; rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
      rw [this]; exact fun _ => rfl
    | some f =>
      have hi := (List.getElem?_eq_some_iff.mp h1).1
      have hg : sm'[i]? = some (sm'[i]'(h.1 ▸ hi)) := List.getElem?_eq_getElem _
      rw [hg]; exact h.2 i f _ h1 hg _ _
  | .boundary kids, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_comp _ _ _ (deeperSL hk kids _ _ _ _ _ h)
  | .comp props script body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact sameS_comp _ _ _ (deeperSL hk body _ _ _ _ _ h)

theorem deeperSL {k n : Nat} (hk : k ≤ n) : ∀ (ts : List Sx) (L : Path) (i : Nat) (env : Env) (sm sm' : List (List CE → Path → See)),
    SameL sm sm' → SameS (semL k (seeA S) ts L i env sm) (semL n (seeA S) ts L i env sm')
  | [], _, _, _, _, _, _ => fun _ => by simp only [semL]
  | t :: ts, L, i, env, sm, sm', h => by
    simp only [semL]; exact sameS_cons (deeperS hk t _ _ _ _ h) (deeperSL hk ts _ _ _ _ _ h)
end

/-- **The bound of a recursive snippet does not matter where it is enough** (snippet.scope.recursion), for the values and versions of
    package 00-front-22: if no effect marks the end of the fuel for the state `S`, a component with a larger bound means the same. -/
theorem see_fuel (p : AppX) {m : Nat} (hm : p.fuel ≤ m) (S : Sto) (h : NoDeep (p.sem (seeA S)).effs) :
    AppX.sem (seeA S) { p with fuel := m } = p.sem (seeA S) := by
  have ha : SameS (p.sem (seeA S)) (AppX.sem (seeA S) { p with fuel := m }) := by
    unfold AppX.sem
    exact sameS_comp _ _ _ (deeperSL hm p.body _ _ _ _ _ ⟨rfl, by simp⟩)
  exact (ha h).symm

/-- No effect of the tree marks the end of the fuel. -/
def Fits (n : Nd) : Prop := NoDeep (n.ends.map (·.spec))

instance (n : Nd) : Decidable (Fits n) := inferInstanceAs (Decidable (NoDeep _))

/-- **A state after a flush does not depend on the bound** (conformance.runtime.client): if the tree has no mark of the end of the fuel, the
    component is settled for every larger bound. -/
theorem settled_fuel {p : AppX} {m : Nat} (hm : p.fuel ≤ m) {S : Sto} {n : Nd} (h : Settled p.lower.tm S n) (hf : Fits n) :
    Settled (AppX.lower { p with fuel := m }).tm S n := by
  have he : (seeA S).tm (AppX.lower { p with fuel := m }).tm [] [] = (seeA S).tm p.lower.tm [] [] := by
    rw [app_ok, app_ok]
    refine see_fuel p hm S ?_
    rw [← app_ok, ← h.effs]; exact hf
  exact ⟨by rw [he]; exact h.dom, by rw [he]; exact h.cur, by rw [he]; exact h.effs, by rw [he]; exact h.hands, h.ran⟩

/-! ## The batches -/

/-- The tree when the user effects of a batch run: after the rounds and the commit. -/
def ready (k : Nat) (m : M) : Nd := (comN (rounds k ⟨m.S, m.t.map openM⟩).1.m.t).2

/-- **What the user effects of a batch see** (reactivity.effect.order-update): the DOM of the component for the values that the traversal
    left, for every bound of recursive snippets that is not smaller, if the fuel was enough in the traversal. -/
theorem batch_fuel {p : AppX} {k : Nat} {m : M} (h : Inv true p.lower.tm m) (hb : (batch k m).2 = true) {f : Nat} (hf : p.fuel ≤ f)
    (hd : f = p.fuel ∨ Fits (ready k m)) : ∃ S1 : Sto, (AppX.sem (seeA S1) { p with fuel := f }).cur ∧
      (batch k m).1.1.t.dom = (AppX.sem (seeA S1) { p with fuel := f }).dom ∧ (ready k m).ends.map (·.spec) = (AppX.sem (seeA S1) { p with fuel := f }).effs ∧
      (seen (batch k m).1.2).Sublist ((rounds k ⟨m.S, m.t.map openM⟩).1.coll.map fun s => (s.t, s.l, (AppX.sem (seeA S1) { p with fuel := f }).dom)) := by
  have h0 : Inv false p.lower.tm ⟨m.S, m.t.map openM⟩ := inv_map h h.wf (open_ok _) fun _ _ _ => rfl
  obtain ⟨g1, g2, g3⟩ := rounds_ok k h0
  have hr : (rounds k ⟨m.S, m.t.map openM⟩).2 = true := by rw [← batch_rounds]; exact hb
  obtain ⟨s1, s2, _, s3⟩ := see_ok g1.wf p.lower.tm [] [] _ (env_nil _) g1.good (g3 hr)
  have h1 := inv_sync (⟨g1.wf, com_good p.lower.tm [] [] _ g1.good⟩ :
    Inv false p.lower.tm ⟨(rounds k ⟨m.S, m.t.map openM⟩).1.m.S, (comN (rounds k ⟨m.S, m.t.map openM⟩).1.m.t).2⟩)
  obtain ⟨u1, u2, u3⟩ := turns_ok (rounds k ⟨m.S, m.t.map openM⟩).1.coll (inv_true h1)
  have he : AppX.sem (seeA (rounds k ⟨m.S, m.t.map openM⟩).1.m.S) { p with fuel := f } = (seeA (rounds k ⟨m.S, m.t.map openM⟩).1.m.S).tm p.lower.tm [] [] := by
    rw [app_ok]
    rcases hd with rfl | hd
    · rfl
    · refine see_fuel p hf _ ?_
      rw [← app_ok, ← s2]; exact hd
  refine ⟨(rounds k ⟨m.S, m.t.map openM⟩).1.m.S, by rw [he]; exact s3, ?_, by rw [he]; exact s2, ?_⟩
  · rw [he, ← s1]; simp only [batch, hr, ite_true]; exact u2
  · simp only [batch, hr, ite_true, seen_append, g2, seen_com, List.nil_append, he, ← s1]
    exact u3

/-- The fuel is enough in every batch of a flush. -/
def fitsF : Nat → Nat → M → Bool
  | _, 0, _ => true
  | r, k + 1, m => if m.t.waits then decide (Fits (ready r m)) && fitsF (r - used r ⟨m.S, m.t.map openM⟩) k (batch r m).1.1 else decide (Fits m.t)

/-- The fuel is enough in every flush of the operations. The command checks it. -/
def fitsOps : List Op → StT → Bool
  | [], _ => true
  | o :: os, x =>
    (match o, x.s.tree with
      | .flush k, some n => x.idle || fitsF k k ⟨x.s.S, n⟩
      | _, _ => true) && fitsOps os (opRunT o x).x

/-- **Recursive snippets in a flush** (conformance.runtime.client, snippet.scope.recursion): if the fuel is enough on the way, a flush that
    ends is, for the component with any larger bound, a sequence of batches whose user effects see the finished DOM. So the bound is not
    visible. -/
theorem flush_fuel {p : AppX} {f : Nat} (hf : p.fuel ≤ f) {q : Nat} : ∀ {r k : Nat} {m : M}, r ≤ q → Inv true p.lower.tm m → (flush r k m).2 = true →
    fitsF r k m = true → ∃ bs, Batches q m bs (flush r k m).1.1 ∧ (flush r k m).1.2 = bs.flatMap (·.2) ∧
      ∀ b ∈ bs, ∃ S1 : Sto, (AppX.sem (seeA S1) { p with fuel := f }).cur ∧ (batch q b.1).1.1.t.dom = (AppX.sem (seeA S1) { p with fuel := f }).dom ∧
        (seen b.2).Sublist ((rounds q ⟨b.1.S, b.1.t.map openM⟩).1.coll.map fun s => (s.t, s.l, (AppX.sem (seeA S1) { p with fuel := f }).dom))
  | r, 0, m, _, _, _, _ => ⟨[], by simp only [flush]; exact .nil, by simp only [flush]; rfl, by simp⟩
  | r, k + 1, m, hr, hi, h, hs => by
    simp only [flush] at h ⊢
    simp only [fitsF] at hs
    split at h
    · rename_i hw
      simp only [hw, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      split at h
      · rename_i hb
        simp only [hb, ite_true]
        obtain ⟨bs, g1, g2, g3⟩ := flush_fuel hf (Nat.le_trans (Nat.sub_le _ _) hr) (batch_ok hi hb).1 h hs.2
        have e := batch_mono hr hb
        have er : rounds q ⟨m.S, m.t.map openM⟩ = rounds r ⟨m.S, m.t.map openM⟩ := rounds_mono hr (by rw [← batch_rounds]; exact hb)
        have hd : Fits (ready q m) := by unfold ready; rw [er]; exact hs.1
        refine ⟨_ :: bs, .cons hw (by rw [e]; exact hb) (by rw [e]; exact g1), by simp only [List.flatMap_cons, g2, e], fun b hb' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · obtain ⟨S1, a, b, _, d⟩ := batch_fuel hi (by rw [e]; exact hb) hf (.inr hd)
          exact ⟨S1, a, b, d⟩
        · exact g3 b hb'
      · rename_i hb; exact absurd h hb
    · rename_i hw
      simp only [hw]
      exact ⟨[], .nil, rfl, by simp⟩

/-! ## The target and `document.head` -/

/-- The children of the target for the state `S`. -/
def bodyAt (p : AppX) (S : Sto) : List (DNode Unit) := liveL true (p.sem (seeA S)).dom

/-- The contents of the `<svelte:head>` elements for the state `S`. -/
def headAt (p : AppX) (S : Sto) : List (List (DNode Unit)) := piecesL true (p.sem (seeA S)).dom

theorem shown_dom (s : Pkg00Front22.St) (hb : s.before = []) (ha : s.after = []) : stripList s.dom = s.shown := by
  rw [strip_dom, hb, ha]; simp [stripList]

theorem opT_around {o : Op} {x : StT} (h : x.s.before = [] ∧ x.s.after = []) : (opRunT o x).x.s.before = [] ∧ (opRunT o x).x.s.after = [] := by
  have ho : (opRun o x.s).1.1.before = [] ∧ (opRun o x.s).1.1.after = [] := by unfold opRun; split <;> split <;> exact h
  unfold opRunT; split
  · exact h
  · dsimp only; split <;> exact ho

/-- **What the user sees on the client** (conformance.runtime.client, svelte-head.client.insert, svelte-head.client.reactive): `mount` shows
    the target and `document.head` for the first values, and in every state that the component reaches, also after flushes that threw, a
    flush that has something scheduled and does not throw shows them for the current values (after a throw with the choice that `openOps`
    describes). After `unmount` nothing is left. -/
theorem client_page (p : AppX) : (∃ n, (mountApp (page p).lower).1.tree = some n ∧
      liveL true n.dom = bodyAt (page p) (mountApp (page p).lower).1.S ∧ piecesL true n.dom = headAt (page p) (mountApp (page p).lower).1.S) ∧
    ∀ x, ReachedT (page p).lower x → (∀ n, x.s.tree = some n → x.idle = false → ∀ k, (opRunT (.flush k) x).threw = false →
        let y := (opRunT (.flush k) x).x.s
        liveL true (stripList y.dom) = bodyAt (page p) y.S ∧ piecesL true (stripList y.dom) = headAt (page p) y.S) ∧
      (opRunT .unmount x).x.s.dom = [] := by
  obtain ⟨n, h1, h2, _⟩ := client_mount (page p)
  refine ⟨⟨n, h1, by rw [h2]; rfl, by rw [h2]; rfl⟩, fun x hx => ?_⟩
  have ha : x.s.before = [] ∧ x.s.after = [] := by
    obtain ⟨os, rfl⟩ := hx
    have : ∀ (os : List Op) (x : StT), x.s.before = [] ∧ x.s.after = [] → (runOpsT os x).1.s.before = [] ∧ (runOpsT os x).1.s.after = [] := by
      intro os; induction os with
      | nil => exact fun _ h => h
      | cons o os ih => exact fun x h => ih _ (opT_around h)
    exact this os _ ⟨rfl, rfl⟩
  constructor
  · intro n hn hi k ht
    obtain ⟨n', e1, e2⟩ := throw_settled hx hn hi k ht
    obtain ⟨b1, b2⟩ := opT_around (o := .flush k) ha
    have hd := (settled_source e2).1
    have hs : (opRunT (.flush k) x).x.s.shown = n'.dom := by unfold Pkg00Front22.St.shown; rw [e1]
    simp only [shown_dom _ b1 b2, hs, hd, bodyAt, headAt, and_self]
  · have hr : (opRun .unmount x.s).2 = true := by unfold opRun; cases x.s.tree <;> rfl
    have h1 : ((opRunT .unmount x).x.s).tree = none := by
      simp only [opRunT, isFlush, Bool.and_false, Bool.false_eq_true, ite_false, hr, ite_true]
      unfold opRun; cases ht : x.s.tree with
      | none => exact ht
      | some n => rfl
    obtain ⟨b1, b2⟩ := opT_around (o := .unmount) ha
    unfold Pkg00Front22.St.dom; rw [h1, b1, b2]; rfl

/-- **What the user sees after hydration** (conformance.profile.hydration, svelte-head.hydrate): if the HTML parser reads the two strings
    of `render` back, `hydrate` on them succeeds, and every operation shows in the target and in `document.head` what it shows for the mounted
    component, to which `client_page` applies. -/
theorem hydrate_page (M : Markers) (p : AppX) (h : Pkg00Front22.ReadBack M (page p)) (ops : List Op) :
    ∃ r, Pkg00Front22.hydrateOn M (page p) (Pkg00Front22.render M (page p).lower) (Pkg00Front22.renderHead M (page p).lower) ops = some r ∧
      shown (plain r.1.2) = shown (plain (Pkg00Front22.runClient (page p).lower ops).1.2) ∧ r.2 = (Pkg00Front22.runClient (page p).lower ops).2 := by
  obtain ⟨r, h1, _, _, h4, h5⟩ := Pkg00Front22.hydrate_html M (page p) h ops
  exact ⟨r, h1, by rw [h5], h4⟩

end SvelteSSR.Pkg00Front24
