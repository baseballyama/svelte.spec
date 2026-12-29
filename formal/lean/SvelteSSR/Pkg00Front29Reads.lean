/-
  Annex D.7 (SvelteSSR), work package 00-front-29: what an effect with statements depends on (conformance.runtime.client).

  An effect whose function has conditions, nested effects and exceptions depends on what its last run has read (sec-updatereaction, sec-commitdependencies): the machine keeps a cell for each
  statement, which is 1 if the run has evaluated it, and the effect in the tree reads the cells and the expressions of those statements.

  * `reads_close`: the function that stands for the effect in the tree is `readsOf` of its cells and expressions.
  * `track_deps`: `W.track` gives the effect in the tree exactly the dependencies `depsOn`: the cells, and what the expressions of the statements whose cell is set read, in their order.
    A statement whose cell is not set adds nothing (`depsOn_off`).
  * `run_deps`: the link to the run (`execP`): the cell of each statement that the run has evaluated is set, so the effect depends on everything that this statement reads; and each other
    dependency is a cell, or comes from a statement whose cell was set before.
-/
import SvelteSSR.Pkg00Front27Batch

namespace SvelteSSR.Pkg00Front29

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 SvelteSSR.Pkg00Front27

set_option autoImplicit false

/-- The function that stands for an effect with statements: for each statement its cell and its expression. -/
def readsOf (cs : List (Src × CE)) : List CAct := cs.map fun x => .log readL (.cond (.get x.1) x.2 (.lit .undef))

/-- The expressions of the logs, guards and conditions, with the cells from `(P, c)` on. -/
def sitesOf (env : Env) (P : Path) : Nat → List Act → List (Src × CE)
  | _, [] => []
  | c, .log _ e :: as => ((P, c), e.close env) :: sitesOf env P (c + 1) as
  | c, .set _ _ :: as => sitesOf env P (c + 1) as

/-- **The translation**: if the variables from `v` on are the cells of the statements, the effect in the tree is `readsOf` of them. -/
theorem reads_close (env : Env) (P : Path) : ∀ (as : List Act) (v c : Nat), (∀ i, i < as.length → env[v + i]? = some (.get (P, c + i))) →
    (prgReads v as).map (Act.close env) = readsOf (sitesOf env P c as)
  | [], _, _, _ => rfl
  | a :: as, v, c, h => by
    have ih := reads_close env P as (v + 1) (c + 1) fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      rwa [show v + 1 + i = v + (i + 1) by omega, show c + 1 + i = c + (i + 1) by omega]
    have h0 : env[v]? = some (.get (P, c)) := h 0 (by simp)
    cases a with
    | log l e =>
      simp only [prgReads, sitesOf, readsOf, List.map_cons, Act.close, Exp.close, h0, Option.getD_some]
      exact congrArg _ ih
    | set x e => exact ih

/-- What an effect with these cells depends on in the state `S`: every cell, and what the expression reads whose cell is set. -/
def depsOn (S : Sto) (cs : List (Src × CE)) : List CE := cs.flatMap fun x => .get x.1 :: if (S.val (.get x.1)).v.truthy then sigs S x.2 else []

/-- A statement that the run has not evaluated gives no dependency but its cell, which only the machine writes. -/
theorem depsOn_off (S : Sto) (cs : List (Src × CE)) (c : CE) (hc : c ∈ depsOn S cs) (hn : ∀ x ∈ cs, c ≠ .get x.1) :
    ∃ x ∈ cs, (S.val (.get x.1)).v.truthy = true ∧ c ∈ sigs S x.2 := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp h with h | h
  · exact absurd h (hn x hx)
  · split at h
    · rename_i ht; exact ⟨x, hx, ht, h⟩
    · cases h

theorem reads_deps (t : Option Tag) (w : Bool) : ∀ (cs : List (Src × CE)) {S : Sto}, Wf S →
    (runFn t w (readsOf cs) S).deps.map (·.1) = depsOn (runFn t w (readsOf cs) S).S cs ∧ (runFn t w (readsOf cs) S).ws = []
  | [], S, _ => ⟨rfl, rfl⟩
  | x :: cs, S, hw => by
    have h := run_ok (e := .cond (.get x.1) x.2 (.lit .undef)) hw
    have hw1 := h.step.wf hw
    obtain ⟨g1, g2⟩ := reads_deps t w cs hw1
    have k := (runFn_ok t w (readsOf cs) _ hw1).step
    rw [g2] at k
    refine ⟨?_, g2⟩
    simp only [readsOf, List.map_cons, runFn, List.map_append]
    have g1' := g1
    simp only [readsOf] at g1' k
    rw [g1', ← h.all, ← (h.move k).2]
    simp only [depsOn, List.flatMap_cons, sigs, pv]
    simp only [List.cons_append, List.nil_append]
    congr 2

theorem ends_map (m : Mk) : (∀ n : Nd, (n.map m).ends = n.ends.map m.e) := by
  intro n
  exact Nd.rec (motive_1 := fun n => (n.map m).ends = n.ends.map m.e) (motive_2 := fun ns => endsL (mapL m ns) = (endsL ns).map m.e)
    (fun _ => rfl) (fun _ _ _ _ ih => by simpa only [Nd.map, Nd.ends] using ih) (fun _ _ _ _ _ _ _ ih => by simpa only [Nd.map, Nd.ends] using ih)
    (fun _ _ _ _ _ ih => by simpa only [Nd.map, Nd.ends] using ih) (fun _ _ _ _ _ ih => by simp only [Nd.map, Nd.ends, List.map_append, ih])
    rfl (fun _ _ h1 h2 => by simp only [mapL, endsL, List.map_append, h1, h2]) n

/-- **An effect depends on what its last run has read** (sec-commitdependencies, conformance.runtime.client): when the machine records the reads of an effect with statements, the effect
    in the tree gets exactly the dependencies that the cells select. `run_deps` says which cells a run has set. -/
theorem track_deps (p : Phase) (s : Spec) (nx own : Option Stat) {w : W} (hw : Wf w.S) (hk : s.k = .pre ∨ s.k = .user) {cs : List (Src × CE)} (hf : s.fn = readsOf cs)
    {x : ENd} (hx : x ∈ (w.track p s nx own).t.ends) (hs : x.spec = s) :
    x.ran = true ∧ x.x.deps.map (·.1) = depsOn (runFn (some s.t) (s.k != .pre) s.fn w.S).S cs := by
  unfold W.track at hx
  rw [ite_eq_left hk] at hx
  change x ∈ (w.t.map _).ends at hx
  rw [ends_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp only [withE] at hs ⊢
  have h := (reads_deps (some s.t) (s.k != .pre) cs hw).1
  rw [← hf] at h
  split
  · refine ⟨rfl, ?_⟩
    dsimp only
    split <;> exact h
  · rename_i hy
    rw [ite_eq_right hy] at hs
    exact absurd (by simpa [markM] using hs) hy

/-! ## The cells of a run -/

/-- The statements of a function that read something, with their cells from `(P, c)` on. -/
def sitesC (P : Path) : Nat → List CAct → List (Src × CE)
  | _, [] => []
  | c, .log _ e :: as => ((P, c), e) :: sitesC P (c + 1) as
  | c, .set _ _ :: as | c, .skip :: as => sitesC P (c + 1) as

/-- The cells of `reads_close` are those of the statements that the machine runs. -/
theorem sites_close (env : Env) (P : Path) : ∀ (as : List Act) (c : Nat), sitesOf env P c as = sitesC P c (as.map (Act.close env))
  | [], _ => rfl
  | .log _ _ :: as, c => congrArg _ (sites_close env P as (c + 1))
  | .set x e :: as, c => by
    simp only [sitesOf, List.map_cons, Act.close]
    split <;> exact sites_close env P as (c + 1)

theorem sitesC_mem (P : Path) : ∀ {as : List CAct} {c i l : Nat} {e : CE}, as[i]? = some (.log l e) → ((P, c + i), e) ∈ sitesC P c as
  | [], _, _, _, _, h => by simp at h
  | a :: as, c, 0, l, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact List.mem_cons_self
  | a :: as, c, i + 1, l, e, h => by
    have := sitesC_mem P (c := c + 1) (i := i) (as := as) (by simpa using h)
    rw [show c + (i + 1) = c + 1 + i by omega]
    cases a with
    | log => exact List.mem_cons_of_mem _ this
    | set => exact this
    | skip => exact this

/-- **What a run notes as evaluated** are statements of the function that read something. -/
theorem exec_done (f : Nd → List Ev → W → W) (p : Phase) (td : Bool) (P : Prg) : ∀ (as : List CAct) (k i : Nat) (a : PS), ∀ j ∈ (execP f p td P k i as a).done,
    j ∈ a.done ∨ ∃ n l e, j = i + n ∧ as[n]? = some (.log l e)
  | [], _, _, _ => fun j hj => .inl (by simpa only [execP] using hj)
  | c :: as, k + 1, i, a => fun j hj => by
    simp only [execP] at hj
    rcases exec_done f p td P as _ _ _ j hj with h | ⟨n, l, e, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨n + 1, l, e, by omega, by simpa using h2⟩
  | .skip :: as, 0, i, a => fun j hj => by
    simp only [execP] at hj
    rcases exec_done f p td P as _ _ _ j hj with h | ⟨n, l, e, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨n + 1, l, e, by omega, by simpa using h2⟩
  | .set s e :: as, 0, i, a => fun j hj => by
    have key : ∀ b : PS, j ∈ (execP f p td P 0 (i + 1) as b).done → b.done = a.done → j ∈ a.done ∨ ∃ n l e', j = i + n ∧ (CAct.set s e :: as)[n]? = some (.log l e') := fun b hj hb => by
      rcases exec_done f p td P as _ _ _ j hj with h | ⟨n, l, e, h1, h2⟩
      · exact .inl (hb ▸ h)
      · exact .inr ⟨n + 1, l, e, by omega, by simpa using h2⟩
    have hc : ∀ b : PS, b.caught.done = b.done := fun b => by unfold PS.caught; split <;> rfl
    simp only [execP] at hj
    split at hj
    · exact .inl hj
    split at hj
    · exact key _ hj (hc _)
    split at hj
    · exact key _ hj (hc _)
    · exact key _ hj rfl
  | .log l e :: as, 0, i, a => fun j hj => by
    have here : ∀ d : List Nat, d = i :: a.done → j ∈ d → j ∈ a.done ∨ ∃ n l' e', j = i + n ∧ (CAct.log l e :: as)[n]? = some (.log l' e') := fun d hd h => by
      rw [hd] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨0, l, e, rfl, rfl⟩
      · exact .inl h
    have key : ∀ (k : Nat) (b : PS), b.done = i :: a.done → j ∈ (execP f p td P k (i + 1) as b).done → j ∈ a.done ∨ ∃ n l' e', j = i + n ∧ (CAct.log l e :: as)[n]? = some (.log l' e') :=
      fun k b hb hj => by
        rcases exec_done f p td P as _ _ _ j hj with h | ⟨n, l, e, h1, h2⟩
        · exact here _ hb h
        · exact .inr ⟨n + 1, l, e, by omega, by simpa using h2⟩
    simp only [execP] at hj
    split at hj
    · exact .inl hj
    split at hj
    · split at hj
      · exact key _ _ rfl hj
      · split at hj
        · exact key _ _ rfl hj
        · split at hj
          · exact key _ _ rfl hj
          · exact here _ rfl hj
    · split at hj
      · exact key _ _ rfl hj
      · exact here _ rfl hj
      · exact key _ _ rfl hj
      · exact key _ _ rfl hj
      · exact key _ _ rfl hj

/-- The cells `ss` have the value `v` afterwards, and no other variable has changed. -/
theorem cells_val (p : Phase) (v : Val) : ∀ (ss : List Src) {w : W}, Wf w.S → Wf (w.cells p ss v).S ∧
    ∀ y, ((w.cells p ss v).S.val (.get y)).v = if y ∈ ss then v else (w.S.val (.get y)).v
  | [], w, h => ⟨h, fun y => by simp [W.cells]⟩
  | s :: ss, w, h => by
    have h1 : Wf (w.put (wr p s v w.m)).S := (set_step (c := .get s) rfl ⟨v, none⟩ h).wf h
    obtain ⟨g1, g2⟩ := cells_val p v ss h1
    refine ⟨g1, fun y => ?_⟩
    have e : ((w.cells p (s :: ss) v).S.val (.get y)).v = (((w.put (wr p s v w.m)).cells p ss v).S.val (.get y)).v := rfl
    rw [e, g2]
    obtain ⟨a, _, c⟩ := set_val w.S s ⟨v, none⟩
    by_cases hy : y = s
    · subst hy
      have : ((w.put (wr p y v w.m)).S.val (.get y)).v = v := a
      simp [this]
    · have : (w.put (wr p s v w.m)).S.val (.get y) = w.S.val (.get y) := c y hy
      simp [this, hy]

/-- **An effect depends on everything that its run has evaluated** (sec-updatereaction, sec-commitdependencies, conformance.runtime.client). `a` is the end of a run of the function of the
    program `P`, and `s` its effect in the tree, which reads the statements by their cells (`hf`, which `reads_close` gives with `sites_close`). `S` is the state of the machine after the run.
    * the cells of the statements that the run has evaluated are set, and no variable of the component changes;
    * each statement `i` that the run has evaluated is one of the function, and what its expression reads is among the dependencies;
    * each dependency is a cell, or what the expression of a statement reads that the run has evaluated or whose cell was set before the end of the run (`before` clears all cells before the run; that nothing sets one during the run is not stated here).
    So a machine whose effect loses a dependency on a statement that ran does not satisfy it. -/
theorem run_deps (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (s : Spec) (nx : Option Stat) (w : W) (hk : s.k = .pre ∨ s.k = .user)
    (hf : s.fn = readsOf (sitesC P.c.1 (P.c.2 + (2 + P.nk)) P.code)) :
    let a := execP f p false P 0 0 P.code { w := w }
    Wf a.w.S → ∀ x ∈ (commitP p P s nx true a).t.ends, x.spec = s → 
      let S := (commitP p P s nx true a).S
      x.ran = true ∧ (∀ y, (S.val (.get y)).v = if y ∈ a.done.map P.site then .num 1 else (a.w.S.val (.get y)).v) ∧
      (∀ i ∈ a.done, ∃ l e, P.code[i]? = some (.log l e) ∧ ∀ c ∈ sigs S e, c ∈ x.x.deps.map (·.1)) ∧
      (∀ c ∈ x.x.deps.map (·.1), ∃ y ∈ sitesC P.c.1 (P.c.2 + (2 + P.nk)) P.code, c = .get y.1 ∨
        (c ∈ sigs S y.2 ∧ (y.1 ∈ a.done.map P.site ∨ (a.w.S.val (.get y.1)).v.truthy = true))) := by
  intro a hw x hx hs
  obtain ⟨g1, g2⟩ := cells_val p (.num 1) (a.done.reverse.map P.site) hw
  have hx : x ∈ ((a.w.cells p (a.done.reverse.map P.site) (.num 1)).track p s nx (selfNx a.w.S (fnExp P.code) a.rd a.ws)).t.ends := hx
  obtain ⟨h1, h2⟩ := track_deps p s nx _ g1 hk hf hx hs
  have hv : ∀ y, ((runFn (some s.t) (s.k != .pre) s.fn (a.w.cells p (a.done.reverse.map P.site) (.num 1)).S).S.val (.get y)).v =
      if y ∈ a.done.map P.site then .num 1 else (a.w.S.val (.get y)).v := fun y => by
    have k := (runFn_ok (some s.t) (s.k != .pre) s.fn _ g1).step
    have e : (runFn (some s.t) (s.k != .pre) s.fn (a.w.cells p (a.done.reverse.map P.site) (.num 1)).S).ws = [] := by rw [hf]; exact (reads_deps _ _ _ g1).2
    rw [e] at k
    rw [(k.same (.src rfl)).2.1, g2]
    simp only [List.map_reverse, List.mem_reverse]
  have hS : (commitP p P s nx true a).S.val = (runFn (some s.t) (s.k != .pre) s.fn (a.w.cells p (a.done.reverse.map P.site) (.num 1)).S).S.val ∧
      (commitP p P s nx true a).S.ver = (runFn (some s.t) (s.k != .pre) s.fn (a.w.cells p (a.done.reverse.map P.site) (.num 1)).S).S.ver := by
    simp only [commitP, ite_true, W.track]
    rw [ite_eq_left hk]
    exact ⟨rfl, rfl⟩
  have hsig : ∀ e, sigs (commitP p P s nx true a).S e = sigs (runFn (some s.t) (s.k != .pre) s.fn (a.w.cells p (a.done.reverse.map P.site) (.num 1)).S).S e := fun e =>
    (pv_congr fun c _ => ⟨congrFun hS.2 c, congrFun hS.1 c⟩).2
  refine ⟨h1, fun y => by show ((commitP p P s nx true a).S.val (.get y)).v = _; rw [hS.1]; exact hv y, ?_, ?_⟩
  · intro i hi
    rcases exec_done f p false P P.code 0 0 { w := w } i hi with h | ⟨n, l, e, h3, h4⟩
    · cases h
    · have h3 : i = n := by omega
      subst h3
      refine ⟨l, e, h4, fun c hc => ?_⟩
      rw [hsig] at hc
      rw [h2]
      refine List.mem_flatMap.mpr ⟨_, sitesC_mem P.c.1 h4, List.mem_cons_of_mem _ ?_⟩
      have hm : ((P.c.1, P.c.2 + (2 + P.nk) + i) : Src) ∈ a.done.map P.site := List.mem_map.mpr ⟨i, hi, by simp [Prg.site, Prg.cell, Nat.add_assoc]⟩
      rw [hv, ite_eq_left hm]
      exact hc
  · intro c hc
    rw [h2] at hc
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hc
    refine ⟨y, hy, ?_⟩
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · split at h
      · rename_i ht
        refine .inr ⟨by rw [hsig]; exact h, ?_⟩
        rw [hv] at ht
        split at ht
        · exact .inl ‹_›
        · exact .inr ht
      · cases h

end SvelteSSR.Pkg00Front29
