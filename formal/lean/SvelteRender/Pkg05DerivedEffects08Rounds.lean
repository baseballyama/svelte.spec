/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the rounds of a flush after the first one. A change
  that a `$effect` makes during a flush is seen by the `$effect.pre`s, the template and the `$effect`s in the
  next round (effect.pre.timing, effect.timing.update), and the flush does not end before (`flush_settles`). The
  `$effect`s that new content creates in a function of `$effect.root` or `$effect.pre` run in the round that
  creates it (effect.timing.mount, effect.order.component).
-/
import SvelteRender.Pkg05DerivedEffects08Reqs

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## New content -/

mutual
/-- After the traversal, the `$effect`s that a new component created at once wait in the tree. -/
theorem travN_nested (S : Store) (p : Path) {q : Path} {sc g : List Stmt} (hg : AtOnce g sc) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) g) : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n →
    ShownN S q sc L t → q ∉ instsN n →
    .eff ⟨q, .early⟩ false l fn false false [] [] ∈ topsN (travN S n).2
  | .text _, _, _, _, h, _ => h.elim
  | .comp script body, L, .inst q' a b c, h, hs, hn => by
    simp only [instsN, List.mem_cons, not_or] at hn
    simp only [travN, topsN, List.mem_append]
    rcases hs with ⟨rfl, rfl⟩ | hs
    · exact (hn.1 h.1.symm).elim
    · exact .inl (.inr (travL_nested S L hg hr body L 0 b h.2.2.1 hs hn.2))
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h, hs, hn => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [ShownN] at hs
    simp only [instsN] at hn
    simp only [travN]
    split
    · rename_i hc
      have ho : on = sel S f' := hc.elim (fun e => h7 e.symm) Eq.symm
      simp only [topsN]
      split at hs
      · rename_i o; exact travL_nested S p' hg hr a' _ 0 kids (h8 (ho.trans o)) hs hn
      · rename_i o; exact travL_nested S p' hg hr b' _ 0 kids (h9 (ho.trans (by simpa using o))) hs hn
    · simp only [topsN, instB]
      split at hs
      · rename_i o; rw [ite_eq_left o]; exact instL_nested S p' hg hr a' _ 0 hs
      · rename_i o; rw [ite_eq_right o]; exact instL_nested S p' hg hr b' _ 0 hs
  | .comp .., _, .eff .., h, _, _ | .comp .., _, .root _, h, _, _ | .comp .., _, .text .., h, _, _
  | .comp .., _, .block .., h, _, _ => h.elim
  | .ifb .., _, .eff .., h, _, _ | .ifb .., _, .root _, h, _, _ | .ifb .., _, .text .., h, _, _
  | .ifb .., _, .inst .., h, _, _ => h.elim

theorem travL_nested (S : Store) (p : Path) {q : Path} {sc g : List Stmt} (hg : AtOnce g sc) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) g) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → ShownL S q sc L i ts → q ∉ instsL ns →
    .eff ⟨q, .early⟩ false l fn false false [] [] ∈ topsL (travL S ns).2
  | [], _, _, _, _, h, _ => h.elim
  | t :: ts, L, i, n :: ns, h, hs, hn => by
    simp only [instsL, List.mem_append, not_or] at hn
    simp only [travL, topsL, List.mem_append]
    rcases hs with hs | hs
    · exact .inl (travN_nested S p hg hr t _ n h.1 hs hn.1)
    · exact .inr (travL_nested S p hg hr ts L (i + 1) ns h.2 hs hn.2)
  | _ :: _, _, _, [], h, _, _ => h.elim
end

/-- A user effect that is due after the traversal runs in the round, and the document is then the rendering of
    the template with the sources of the round. -/
theorem due_run {S : Store} {script : List Stmt} {body : List Tm} {n : Node} (hm : Mounted S script body n)
    {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node}
    (hd : ran = false ∨ stale S deps = true) (h : .eff t false l fn ran mark deps kids ∈ topsN (travN S n).2) :
    .user t l (renderL S body) ∈ (roundN S n).1.user := by
  have hdoc : docN (joinN (travN S n).2) = renderL S body := (roundN_ok hm).2.2.1
  have := userN_runs S (docN (joinN (travN S n).2)) hd (joinN (travN S n).2) S (by rw [topsN_join]; exact h)
  rw [hdoc] at this
  simp only [roundN, hdoc]
  exact this

/-- **The other effects of content that a flush creates run in the same flush** (effect.timing.mount,
    effect.order.component): `created_runs` for the `$effect`s that the script of a new component creates in a
    function of `$effect.root` or `$effect.pre`. `order_component` gives their place in the round. -/
theorem created_nested {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) :
    ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1 ∧
      ∀ q sc g, ShownN r.S q sc [] (.comp script body) → q ∉ instsN m → AtOnce g sc → ∀ l fn,
        Runs (.eff false l fn) g → .user ⟨q, .early⟩ l (renderL r.S body) ∈ r.user := by
  obtain ⟨_, m, hm, e⟩ := run_rounds h k hr
  refine ⟨m, hm, e, fun q sc g hq hn hg l fn hf => ?_⟩
  have := due_run hm (.inl rfl) (travN_nested _ [] hg hf _ _ _ hm hq hn)
  rwa [← e] at this

/-! ## The next round -/

/-- **A flush goes on until no effect is dirty** (sec-flushbatch, effect.order.rounds): if it did not use all
    its rounds (effect.update-depth), then nothing in the tree is dirty at the end. -/
theorem flush_settles : ∀ (k : Nat) (S : Store) (n : Node), (flushN k S n).1.length < k →
    dirtyN (flushN k S n).2.1 (flushN k S n).2.2 = false
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, S, n, h => by
    simp only [flushN] at h ⊢
    split at h
    · rename_i hd
      rw [ite_eq_left hd]
      exact flush_settles k _ _ (by simp only [List.length_cons] at h; omega)
    · rename_i hd
      rw [ite_eq_right hd]
      simpa using hd

/-- What one round leaves is what the next round starts with, and there is a next round if an effect is dirty and
    the flush has rounds left. -/
theorem flush_next : ∀ (k : Nat) {S : Store} {script : List Stmt} {body : List Tm} {n : Node},
    Mounted S script body n → ∀ (xs : List Round) (r : Round) (ys : List Round), (flushN k S n).1 = xs ++ r :: ys →
    ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1 ∧
      Mounted (roundN r.S m).2.1 script body (roundN r.S m).2.2 ∧ Ext r.S (roundN r.S m).2.1 ∧
      (xs.length + 1 < k → dirtyN (roundN r.S m).2.1 (roundN r.S m).2.2 = true →
        ∃ zs, ys = (roundN (roundN r.S m).2.1 (roundN r.S m).2.2).1 :: zs)
  | 0, _, _, _, _, _, xs, _, _, e => by cases xs <;> simp [flushN] at e
  | k + 1, S, _, _, n, h, xs, r, ys, e => by
    have h1 := roundN_ok h
    simp only [flushN] at e
    split at e
    · cases xs with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        refine ⟨n, h, rfl, h1.1, h1.2.1, fun hk hd => ?_⟩
        cases k with
        | zero => simp at hk
        | succ k => exact flush_first (k := k) hd
      | cons x xs =>
        obtain ⟨_, e⟩ := List.cons.inj e
        obtain ⟨m, a, b, c, d, f⟩ := flush_next k h1.1 xs r ys e
        exact ⟨m, a, b, c, d, fun hk => f (by simp only [List.length_cons] at hk; omega)⟩
    · cases xs <;> simp at e

/-- What the traversal of a round does to a `pre` effect with a changed dependency: it runs, no write of the
    template of its component, or of a component below, stands before it, and no `$effect` function runs in the
    traversal. -/
theorem round_pre {S : Store} {script : List Stmt} {body : List Tm} {n : Node} (hm : Mounted S script body n)
    {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node}
    (hx : .eff t true l fn ran mark deps kids ∈ metN S n) (hd : stale S deps = true) :
    dirtyN S n = true ∧ .pre t l ∈ (roundN S n).1.trav ∧ Quiet (roundN S n).1.trav ∧
      (t.z = .early → ∀ xs w q ys, (roundN S n).1.trav = xs ++ .text q w :: ys → t.p <+: q → .pre t l ∉ ys) := by
  obtain ⟨h1, h2⟩ := travN_pre hd n hx
  refine ⟨h2, h1, (round_ord hm).2.2.1, ?_⟩
  intro hz xs w q ys e hq hy
  refine (round_ord hm).1.after e hy ?_
  by_cases hpq : t.p = q
  · exact .inl ⟨hpq, by simp only [Ev.tag, hz, Zone.rank]; exact Nat.zero_lt_one⟩
  · exact .inr (.inr ⟨⟨hq, hpq⟩, hz⟩)

/-- **The changes that the `$effect`s of a round make** (effect.pre.timing, effect.timing.update,
    effect.order.rounds): in a flush of a reachable state let `r` be a round, not the last one that the flush may
    process, and let `S'` and `m'` be the sources and the tree after it. If a `pre` effect of `m'` has a changed
    dependency, then there is a next round `r'`, with the sources `S'`; the function runs in its
    traversal, before the template updates of the same component and before every `$effect` of `r'`. If a `$effect`
    of `m'` has a changed dependency or has not run, it runs in `r'`, and the document is then the rendering with
    the sources `S'`, so it shows the changes that the effects of `r` made. `metN` and `stayN` are the
    effects that no containing effect or block destroys first. -/
theorem next_round {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    (k : Nat) {xs ys : List Round} {r : Round} (e : ((Op.flush k).run st).1 = xs ++ r :: ys)
    (hk : xs.length + 1 < k) :
    ∃ m S' m', Mounted r.S script body m ∧ r = (roundN r.S m).1 ∧ (S', m') = (roundN r.S m).2 ∧ Ext r.S S' ∧
      (∀ t l fn ran mark deps kids, .eff t true l fn ran mark deps kids ∈ metN S' m' → stale S' deps = true →
        ∃ r' zs, ys = r' :: zs ∧ r'.S = S' ∧ .pre t l ∈ r'.trav ∧ Quiet r'.trav ∧
          (t.z = .early → ∀ us w q vs, r'.trav = us ++ .text q w :: vs → t.p <+: q → .pre t l ∉ vs)) ∧
      (∀ t l fn ran mark deps kids, .eff t false l fn ran mark deps kids ∈ stayN S' m' →
        (ran = false ∨ stale S' deps = true) →
        ∃ r' zs, ys = r' :: zs ∧ r'.S = S' ∧ .user t l (renderL S' body) ∈ r'.user) := by
  simp only [Op.run] at e
  split at e
  · cases xs <;> simp at e
  · rename_i n hn
    obtain ⟨m, h1, h2, h3, h4, h5⟩ := flush_next k (reach_rep h hn) xs r ys e
    refine ⟨m, _, _, h1, h2, rfl, h4, ?_, ?_⟩
    · intro t l fn ran mark deps kids hx hd
      obtain ⟨a, b, c, d⟩ := round_pre h3 hx hd
      obtain ⟨zs, hz⟩ := h5 hk a
      exact ⟨_, zs, hz, rfl, b, c, d⟩
    · intro t l fn ran mark deps kids hx hd
      obtain ⟨zs, hz⟩ := h5 hk (dirtyN_tops hd _ (stayN_tops _ hx))
      obtain ⟨kids', hx'⟩ := travN_stay _ hx
      exact ⟨_, zs, hz, rfl, due_run h3 hd hx'⟩

end SvelteRender.Pkg05DerivedEffects08
