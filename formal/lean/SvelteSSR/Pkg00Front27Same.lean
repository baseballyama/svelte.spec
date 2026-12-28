/-
  Annex D.7 (SvelteSSR), work package 00-front-27: a hydrated component and one that `mount` created
  (conformance.profile.hydration).

  `hydrate_html_z` compares `hydrate` with the start of the same program, `AppZ.mount true`, in which `{#await}` blocks and boundaries start
  with their pending content, as the server rendered it. The clause compares it with `mount`, which is `AppZ.mount false`. Here is what
  is proved about the two:

  * `sem_hy`: what the source means for given values does not depend on how the component started, so `client_all_z` after hydration speaks
    about the same meaning as after `mount` (`hydrate_means_mount_z`);
  * `hydrate_agrees_z`: if a hydrated component and a mounted one, each after any operations of its own and a flush, give the expressions
    that the source evaluates the same values (`agree`), they have the same nodes, effects and elements with handlers.

  That the same operations lead to the same values is not proved: see the remaining work in Annex D.
-/
import SvelteSSR.Pkg00Front27Hydrate

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## A change of the meaning of the constructs -/

section
variable {R R' : Type}

/-- `h` takes the meaning `A` of the constructs to the meaning `B`. -/
structure Hom (A : Alg R) (B : Alg R') (h : R → R') : Prop where
  nil : h A.nil = B.nil
  cons : ∀ a b, h (A.cons a b) = B.cons (h a) (h b)
  text : ∀ e, h (A.text e) = B.text e
  el : ∀ n as hs r, h (A.el n as hs r) = B.el n as hs (h r)
  ifb : ∀ c a b, h (A.ifb c a b) = B.ifb c (h a) (h b)
  each : ∀ keyed e f, h (A.each keyed e f) = B.each keyed e fun k => h (f k)
  comp : ∀ L env ss r, h (A.comp L env ss r) = B.comp L env ss (h r)

/-- What the snippets of a scope mean, after `h`. -/
def mapSn (h : R → R') (sn : List (List CE → Path → R)) : List (List CE → Path → R') := sn.map fun f args L => h (f args L)

theorem mapSn_snoc (h : R → R') (sn : List (List CE → Path → R)) (f : List CE → Path → R) :
    mapSn h (sn ++ [f]) = mapSn h sn ++ [fun args L => h (f args L)] := by simp [mapSn]

theorem iter_hom {α β : Type} (g : α → β) {z : α} {f : α → α} {z' : β} {f' : β → β} (h0 : g z = z') (h1 : ∀ x, g (f x) = f' (g x)) :
    ∀ n, g (iter z f n) = iter z' f' n
  | 0 => h0
  | n + 1 => by simp only [iter, h1, iter_hom g h0 h1 n]

variable {A : Alg R} {B : Alg R'} {h : R → R'} (H : Hom A B h) (fuel : Nat)
include H

mutual
/-- The meaning of a node for `B` is that for `A` after `h`. -/
theorem sem_hom : ∀ (x : Sx) (L : Path) (env : Env) (sn : List (List CE → Path → R)),
    h (x.sem fuel A L env sn) = x.sem fuel B L env (mapSn h sn)
  | .text e, _, env, _ => by simp only [Sx.sem, H.text]
  | .el tag as click hooks kids, L, env, sn => by
    simp only [Sx.sem]; split
    · rw [H.el, semL_hom]
    · rw [H.comp, H.cons, H.el, semL_hom, H.nil]
  | .html ns e, _, env, _ => by simp only [Sx.sem, H.text]
  | .dyn ns e as click hooks kids, L, env, sn => by
    simp only [Sx.sem, H.each, H.cons, H.comp, H.el, H.nil, semL_hom]
  | .ifb c a b, L, env, sn => by simp only [Sx.sem, H.ifb, semL_hom]
  | .each keyed c body, L, env, sn => by simp only [Sx.sem, H.each, semL_hom]
  | .key e body, L, env, sn => by simp only [Sx.sem, H.each, semL_hom]
  | .const e rest, L, env, sn => by simp only [Sx.sem, H.comp, semL_hom]
  | .snippet n body rest, L, env, sn => by simp only [Sx.sem, H.comp, semL_hom, mapSn_snoc]
  | .srec n body rest, L, env, sn => by
    simp only [Sx.sem, H.comp, semL_hom, mapSn_snoc]
    rw [iter_hom (fun (f : List CE → Path → R) args L' => h (f args L')) (by funext args L'; rw [H.comp, H.nil])
      (f' := fun g args L' => B.comp L' (env ++ paramEnv n args) [] (semL fuel B body L' 0 (env ++ paramEnv n args) (mapSn h sn ++ [g])))
      (fun g => by funext args L'; rw [H.comp, semL_hom, mapSn_snoc])]
  | .render i args, L, env, sn => by
    simp only [Sx.sem, mapSn, List.getElem?_map]
    cases sn[i]? <;> simp only [Option.map, H.comp, H.nil]
  | .boundary kids, L, env, sn => by simp only [Sx.sem, H.comp, semL_hom]
  | .comp props script body, L, env, sn => by simp only [Sx.sem, H.comp, semL_hom]

theorem semL_hom : ∀ (xs : List Sx) (L : Path) (i : Nat) (env : Env) (sn : List (List CE → Path → R)),
    h (semL fuel A xs L i env sn) = semL fuel B xs L i env (mapSn h sn)
  | [], _, _, _, _ => by simp only [semL, H.nil]
  | t :: ts, L, i, env, sn => by simp only [semL, H.cons, sem_hom t, semL_hom ts]
end

/-- The same for a whole component. -/
theorem app_hom (p : AppX) : h (p.sem A) = p.sem B := by
  simp only [AppX.sem, H.comp, semL_hom H]; rfl
end

/-! ## The start of the component is not part of its meaning -/

/-- **What the source means does not depend on how the component started** (conformance.profile.hydration): for given values it is the same for the
    program of `hydrate` and for that of `mount`. -/
theorem sem_hy (hy thr : Bool) (p : AppZ) (S : Sto) : (p.prog hy thr).sem (seeA S) = (p.prog false thr).sem (seeA S) := rfl

/-- **A hydrated component shows what a mounted one means** (conformance.profile.hydration): `client_all_z` after hydration and any operations, with the program of
    `mount` in place of that of `hydrate`. -/
theorem hydrate_means_mount_z (M : Markers) (thr : Bool) (p : AppZ) (h : ReadBackZ M thr p) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops : List OpZ) :
    ∃ r, runHydrateZ M thr p s.1 s.2 ops = some r ∧
      ∀ k, (opZ (.flush k) r.1).1.w.dead = false → (opZ (.flush k) r.1).1.w.halt = none →
        let z' := (opZ (.flush k) r.1).1
        let m := (p.prog false thr).sem (seeA z'.w.S)
        z'.w.tasks = [] ∧ m.cur ∧ z'.y.body = Pkg00Front25.cliL (Pkg00Front25.stampL z'.y.ovsAt 0 (liveL true m.dom)) ∧
          z'.y.props = Pkg00Front25.propsL (Pkg00Front25.stampL z'.y.ovsAt 0 (liveL true m.dom)) ∧
          z'.w.t.ends.map (·.spec) = m.effs ∧ z'.y.rows.map Pkg00Front25.bare = m.hands [] := by
  obtain ⟨r, h1, h2, _⟩ := hydrate_settled_z M thr p h hs ops
  refine ⟨r, h1, fun k hd hn => ?_⟩
  obtain ⟨⟨a, _, b⟩, c, d, ⟨e, _⟩, f⟩ := client_all_z h2 k hd hn
  exact ⟨a, b, c, d, e, f⟩

/-! ## Two components with the same values -/

/-- What a template means for two states, and whether the expressions that this meaning evaluates have the same values in both. -/
structure Both where
  a : See
  b : See
  ok : Bool
  same : ok = true → a.dom = b.dom ∧ a.effs = b.effs ∧ a.hands = b.hands

/-- The values of an expression are the same. -/
def sameV (S T : Sto) (e : CE) : Bool := decide ((pv S e).v = (pv T e).v)

theorem sameV_eq {S T : Sto} {e : CE} (h : sameV S T e = true) : (pv S e).v = (pv T e).v := of_decide_eq_true h

/-- The meaning of the constructs for the states `S` and `T`. -/
def bothA (S T : Sto) : Alg Both where
  nil := ⟨(seeA S).nil, (seeA T).nil, true, fun _ => ⟨rfl, rfl, rfl⟩⟩
  cons x y := ⟨(seeA S).cons x.a y.a, (seeA T).cons x.b y.b, x.ok && y.ok, fun h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := And.intro (x.same h.1) (y.same h.2)
    simp only [seeA, a1, a2, a3, b1, b2, b3, and_self]⟩
  text e := ⟨(seeA S).text e, (seeA T).text e, sameV S T e, fun h => by simp only [seeA, sameV_eq h, and_self]⟩
  el n as hs r := ⟨(seeA S).el n as hs r.a, (seeA T).el n as hs r.b, (as.all fun a => sameV S T a.2) && r.ok, fun h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := r.same h.2
    have : (as.map fun a => (a.1, (pv S a.2).v)) = as.map fun a => (a.1, (pv T a.2).v) :=
      List.map_congr_left fun a ha => by rw [sameV_eq (List.all_eq_true.mp h.1 a ha)]
    simp only [seeA, a1, a2, a3, this, and_self]⟩
  ifb c x y := ⟨(seeA S).ifb c x.a y.a, (seeA T).ifb c x.b y.b, sameV S T c && (if (pv S c).v.truthy then x.ok else y.ok), fun h => by
    rw [Bool.and_eq_true] at h
    have h2 := h.2
    simp only [seeA, ← sameV_eq h.1]
    split at h2 <;> rename_i hc <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false]
    · exact x.same h2
    · exact y.same h2⟩
  each keyed e f := ⟨(seeA S).each keyed e fun k => (f k).a, (seeA T).each keyed e fun k => (f k).b,
    sameV S T e && (keysOf keyed (pv S e).v).all fun k => (f k).ok, fun h => by
      rw [Bool.and_eq_true] at h
      have hk := fun k hk => (f k).same (List.all_eq_true.mp h.2 k hk)
      simp only [seeA, ← sameV_eq h.1]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.flatMap]; rw [List.map_congr_left fun k h => (hk k h).1]
      · simp only [List.flatMap]; rw [List.map_congr_left fun k h => (hk k h).2.1]
      · funext up; simp only [List.flatMap]; rw [List.map_congr_left fun k h => congrFun (hk k h).2.2 up]⟩
  comp L env ss r := ⟨(seeA S).comp L env ss r.a, (seeA T).comp L env ss r.b, r.ok, fun h => by
    obtain ⟨a1, a2, a3⟩ := r.same h
    simp only [seeA, a1, a2, a3, and_self]⟩

theorem hom_fst (S T : Sto) : Hom (bothA S T) (seeA S) Both.a := ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem hom_snd (S T : Sto) : Hom (bothA S T) (seeA T) Both.b := ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The expressions of the source have the same values in both states**: those of the texts, attributes and blocks that are shown. The states of an
    `{#await}` and of a boundary are among them. -/
def agree (thr : Bool) (p : AppZ) (S T : Sto) : Bool := ((p.prog false thr).sem (bothA S T)).ok

/-- States that agree mean the same. -/
theorem agree_same {thr : Bool} {p : AppZ} {S T : Sto} (h : agree thr p S T = true) :
    ((p.prog false thr).sem (seeA S)).dom = ((p.prog false thr).sem (seeA T)).dom ∧
      ((p.prog false thr).sem (seeA S)).effs = ((p.prog false thr).sem (seeA T)).effs ∧
      ((p.prog false thr).sem (seeA S)).hands = ((p.prog false thr).sem (seeA T)).hands := by
  rw [← app_hom (hom_fst S T), ← app_hom (hom_snd S T)]
  exact Both.same _ h

/-- **A hydrated component and a mounted one** (conformance.profile.hydration): `hydrate` runs on the output of `render`, and `mount` creates the same component elsewhere.
    Any operations follow, on each its own ones, and then a `flushSync()` that returns and throws nothing. If the
    expressions of the source now have the same values in both, both have the same nodes, the same effects in the same order, and the same elements with
    the same handlers below the same ancestors. Nothing of the hydration is left. -/
theorem hydrate_agrees_z (M : Markers) (thr : Bool) (p : AppZ) (h : ReadBackZ M thr p) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops ops' : List OpZ) :
    ∃ r, runHydrateZ M thr p s.1 s.2 ops = some r ∧ ∀ k k',
      let z := (opZ (.flush k) r.1).1
      let y := (opZ (.flush k') (runZ false thr p ops').1).1
      z.w.dead = false → z.w.halt = none → y.w.dead = false → y.w.halt = none → agree thr p z.w.S y.w.S = true →
        z.y.raw = y.y.raw ∧ z.w.t.ends.map (·.spec) = y.w.t.ends.map (·.spec) ∧ z.y.rows.map Pkg00Front25.bare = y.y.rows.map Pkg00Front25.bare ∧
          z.w.tasks = [] ∧ y.w.tasks = [] := by
  obtain ⟨r, h1, h2, _⟩ := hydrate_settled_z M thr p h hs ops
  refine ⟨r, h1, ?_⟩
  intro k k' z y hz hz' hy hy' ha
  have h3 : ReachedZ false thr p (runZ false thr p ops').1 := reachedZ_ops ops' .start
  obtain ⟨a1, a2, a3⟩ := agree_same ha
  obtain ⟨⟨b1, _⟩, _, _, ⟨b2, _⟩, b3⟩ := client_all_z h2 k hz hz'
  obtain ⟨⟨c1, _⟩, _, _, ⟨c2, _⟩, c3⟩ := client_all_z h3 k' hy hy'
  have g1 := (settled_source (settled_z h2 k hz hz').2.2.1).1
  have g2 := (settled_source (settled_z h3 k' hy hy').2.2.1).1
  refine ⟨?_, b2.trans (a2.trans c2.symm), b3.trans ((congrFun a3 []).trans c3.symm), b1, c1⟩
  rw [raw_of hz g1, raw_of hy g2]
  exact congrArg (liveL true) a1

end SvelteSSR.Pkg00Front27
