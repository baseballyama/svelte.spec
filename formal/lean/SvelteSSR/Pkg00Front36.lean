/-
  Annex D.7 (SvelteSSR), package 00-front-36: components, functions and snippets as values of a template (conformance.runtime.client, conformance.profile.hydration).

  `<Dynamic />` for a variable, `<svelte:component this={e}>` and `{@render e(...)}` have an expression whose value says what is shown: a component or a snippet is a function
  value (snippet.value.function), and it can come from state, a prop, a Map or an object. The constructs of `AlgK` (`Pkg00Front33See.lean`) have no such expression.
  `dyn e f` is one more construct for any `Vals`, beside `AlgK` and not in it, so that no algebra of the machine changes: `f` tells for a value what it shows, and `none` is a value that
  is neither a component nor a snippet, for which the evaluation ends with an exception and no document is shown.

  * `dynK`, `dyn_shows`: what is shown in a state, and that a block effect that nothing marked shows it.
  * `dyn_means`, `dyn_congr`, `dynB`: the meaning depends only on the values that the expression has; the version for two states (`Both`).
  * `dyn_ifb`, `dyn_static`, `dyn_cond`: an if block is a special case; an expression with one value shows what the static component shows; a condition between two components.
  * `Const`, `dyn_cond_static`, `js_const`: for two static components the condition and the if block show the same.
  * `Slot`, `Slot.next`, `next_shows`, `next_keeps`: the block of the client: it keeps the content for the same value, and makes a new one for another value.

  Clause references: sec-isdynamiccomponentelement, component.dynamic.static, sec-legacy-svelte-component-runtime, render.renders, render.callee-change, render.optional, render.nullish,
  snippet.value.function, sec-isdirty, reactivity.inv.no-lost-updates.
-/
import SvelteSSR.Pkg00Front33See
import SvelteReactivity.Pkg00Front30Command

namespace SvelteSSR.Pkg00Front36

open SvelteReactivity.StateExt (Prg)
open SvelteReactivity.Pkg00Front30 (Vals Calm Says Reads Rc RcOk Wf)
open SvelteReactivity.Pkg00Front33Mean (Means means_ok)
open SvelteSSR.Pkg00Front33See

set_option autoImplicit false

variable {E H C : Type} {K : Vals C} {S T : StoK C}

/-- What a value shows, if it is a component or a snippet; for a nullish value that the tag allows (`{@render e?.()}`, `<svelte:component this={null}>`) this is `some` of nothing. -/
abbrev Tmpl (K : Vals C) (R : Type) := K.V → Option R

/-- The documents of a value: none if the value is no template. -/
def Tmpl.show (f : Tmpl K (Shown E H → Prop)) (v : K.V) (x : Shown E H) : Prop := ∃ r, f v = some r ∧ r x

/-- **The construct** (sec-isdynamiccomponentelement, render.renders): what the value of the expression shows. -/
def dynK (K : Vals C) (S : StoK C) (e : K.Code) (f : Tmpl K (Shown E H → Prop)) (x : Shown E H) : Prop := ∃ v, Means K S (K.eval e) (.ok v) ∧ f.show v x

/-- **A block effect that nothing marked shows what the expression means now** (reactivity.inv.no-lost-updates), if its content is one of its value. -/
theorem dyn_shows (hw : Wf K S) {e : K.Code} {f : Tmpl K (Shown E H → Prop)} {r : Rc (Except K.X K.V)} {v : K.V} {x : Shown E H} (h : RcOk K S (K.eval e) r) (hq : r.quiet = true)
    (hv : r.val = .ok v) (hx : f.show v x) : dynK K S e f x := ⟨v, hv ▸ means_ok hw h hq, hx⟩

/-- **Only the values that the expression has matter**: what other components and snippets show does not. -/
theorem dyn_congr {e : K.Code} {f g : Tmpl K (Shown E H → Prop)} (h : ∀ v, Means K S (K.eval e) (.ok v) → ∀ x, f.show v x → g.show v x) {x : Shown E H} (hx : dynK K S e f x) :
    dynK K S e g x := by obtain ⟨v, h1, h2⟩ := hx; exact ⟨v, h1, h v h1 x h2⟩

/-- **A value that is no template shows nothing at all**, not an empty document: the evaluation throws (render.nullish). -/
theorem dyn_none {e : K.Code} {f : Tmpl K (Shown E H → Prop)} (h : ∀ v, Means K S (K.eval e) (.ok v) → f v = none) (x : Shown E H) : ¬ dynK K S e f x := fun ⟨v, h1, r, h2, _⟩ => by
  rw [h v h1] at h2; cases h2

/-- **An expression with one value** shows what the component of that value shows: `<X />` for a variable that never changes is the static component (component.dynamic.static). -/
theorem dyn_static {e : K.Code} {f : Tmpl K (Shown E H → Prop)} {v : K.V} {r : Shown E H → Prop} (h : ∀ w, Means K S (K.eval e) (.ok w) ↔ w = v) (hf : f v = some r) (x : Shown E H) :
    dynK K S e f x ↔ r x := by
  constructor
  · rintro ⟨w, h1, q, h2, h3⟩
    cases (h w).mp h1
    rw [hf] at h2; cases h2; exact h3
  · exact fun hx => ⟨v, (h v).mpr rfl, r, hf, hx⟩

/-- **An if block is a special case**: its value selects one of two templates. -/
theorem dyn_ifb (c : K.Code) (a b : Shown E H → Prop) (x : Shown E H) : (seeK K E H S).ifb c a b x ↔ dynK K S c (fun v => some (if K.truthy v then a else b)) x := by
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, h1, _, rfl, ?_⟩
    split at h2 <;> rename_i e <;> simpa [e] using h2
  · rintro ⟨v, h1, r, h2, h3⟩
    cases h2
    refine ⟨v, h1, ?_⟩
    split <;> rename_i e <;> simpa [e] using h3

/-- The construct for an expression `c ? a : b` whose branches are components: `P` is a program with the meaning of the expression. -/
def dynP (K : Vals C) (S : StoK C) (p : Prg C (Except K.X K.V)) (f : Tmpl K (Shown E H → Prop)) (x : Shown E H) : Prop := ∃ v, Means K S p (.ok v) ∧ f.show v x

/-- **A condition between two components** shows what the `{#if}` block with the two components shows: each document of `<svelte:component this={c ? a : b}>` is one
    of the block `{#if c}<a />{:else}<b />{/if}`. For the other direction see `dyn_cond_static`. -/
theorem dyn_cond {c a b : K.Code} {f : Tmpl K (Shown E H → Prop)} {x : Shown E H} (h : dynP K S (condP K c a b) f x) : (seeK K E H S).ifb c (dynK K S a f) (dynK K S b f) x := by
  obtain ⟨v, h1, h2⟩ := h
  rcases cond_means h1 with ⟨e, -, h3⟩ | ⟨w, h3, h4⟩
  · cases h3
  · refine ⟨w, h3, ?_⟩
    split at h4 <;> rename_i e
    · simp only [e, ite_true]; exact ⟨v, h4, h2⟩
    · simp only [e, Bool.false_eq_true, ite_false]; exact ⟨v, h4, h2⟩

/-- **An expression that always has the value `v`**, such as a name that is never assigned: from every world it gives `v`, reads no signal with a dependency, and changes nothing that
    a world before it needs. -/
structure Const (K : Vals C) (e : K.Code) (v : K.V) : Prop where
  gives : ∀ (σ : Nat → C) (c : C), K.good c → ∃ rs c', Says K.At σ (K.eval e) c rs (.ok v) c' ∧ rs.tracked = [] ∧ K.grow c' c
  only : ∀ (σ : Nat → C) (c c' : C) (rs : Reads) (r : Except K.X K.V), K.good c → Says K.At σ (K.eval e) c rs r c' → r = .ok v

/-- The hypothesis of `dyn_static`. -/
theorem Const.means {e : K.Code} {v : K.V} (h : Const K e v) (hg : K.good S.world) (w : K.V) : Means K S (K.eval e) (.ok w) ↔ w = v := by
  constructor
  · rintro ⟨σ, c0, c1, rs, h1, h2, -⟩
    cases h.only _ _ _ _ _ h2 h1; rfl
  · rintro rfl
    obtain ⟨rs, c', h1, h2, h3⟩ := h.gives S.val S.world hg
    exact ⟨S.val, S.world, c', rs, h1, hg, h3, by rw [h2]; intro s hs; cases hs⟩

/-- One evaluation after another is an evaluation of the whole program. -/
theorem says_bind {α β : Type} {gr : Nat → C → C → Prop} {σ : Nat → C} {p : Prg C α} {k : α → Prg C β} {c c1 c2 : C} {rs rs' : Reads} {a : α} {b : β} (h : Says gr σ p c rs a c1)
    (h' : Says gr σ (k a) c1 rs' b c2) : Says gr σ (p.bind k) c (rs ++ rs') b c2 := by
  induction h with
  | ret _ _ => exact h'
  | get h0 hg _ ih => exact .get h0 hg (ih h')
  | look h0 hg _ ih => exact .look h0 hg (ih h')
  | world _ ih => exact .world (ih h')
  | put _ ih => exact .put (ih h')

/-- **The other direction of `dyn_cond`** for two static components: `<svelte:component this={c ? A : B}>` shows exactly what `{#if c}<A />{:else}<B />{/if}` shows. For branches that
    read state it does not follow: `Means` can take the condition and the branch from two evaluations with different values of what they read in `untrack`. -/
theorem dyn_cond_static {c a b : K.Code} {u w : K.V} (ha : Const K a u) (hb : Const K b w) (f : Tmpl K (Shown E H → Prop)) (x : Shown E H) :
    dynP K S (condP K c a b) f x ↔ (seeK K E H S).ifb c (dynK K S a f) (dynK K S b f) x := by
  refine ⟨dyn_cond, ?_⟩
  rintro ⟨v, ⟨σ, c0, c1, rs, h1, h2, h3, h4⟩, hx⟩
  obtain ⟨-, hg, -⟩ := Calm.said h1 (K.eval_calm c h2)
  -- the branch that the condition selects, evaluated after the condition
  have go : ∀ {q : K.Code} {z : K.V}, Const K q z → (if K.truthy v then K.eval a else K.eval b) = K.eval q → dynK K S q f x → dynP K S (condP K c a b) f x := by
    rintro q z hq e ⟨z', ⟨σ', d0, d1, rs', k1, k2, -⟩, hs⟩
    cases hq.only _ _ _ _ _ k2 k1
    obtain ⟨r2, c2, m1, m2, m3⟩ := hq.gives σ c1 hg
    refine ⟨_, ⟨σ, c0, c2, rs ++ r2, says_bind h1 (by simp only [e]; exact m1), h2, K.grow_trans m3 h3, ?_⟩, hs⟩
    rw [SvelteReactivity.Pkg00Front30.tracked_append, m2, List.append_nil]
    exact h4
  split at hx <;> rename_i e
  · exact go ha (by rw [ite_eq_left e]) hx
  · exact go hb (by rw [ite_eq_right e]) hx

section
open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30
open SvelteReactivity.Pkg04State06 (beginRun backTo)

/-- **A name that is never assigned** (a component that is imported, a snippet) is such an expression, for the values of ECMAScript. -/
theorem js_const {X : Cx} {hH : HostOk X} {m i : Nat} {ρ : Scope} {v : XV} (hd : X.deep = m + 1) (hv : propOf ρ (.idx i) = some v) : Const (jsVals X hH) (.var i, ρ) v := by
  have he : ∀ h : HH, evalN (X.reads h) X.deep (.var i) ρ = okJ v := fun h => by rw [hd]; simp only [evalN, hv]
  constructor
  · rintro σ _ ⟨h, rfl, hn⟩
    refine ⟨[], .mem (backTo h (beginRun .effect h)), ?_, rfl, ?_⟩
    · change Says _ σ (exprP X (.var i) ρ) _ _ _ _
      simp only [exprP, inCell, he]
      exact .world (.put (.ret _ _))
    · rintro _ e
      cases e
      exact ⟨h, rfl, (up_flags (ro := true) (n := 0) (h := backTo h (beginRun .effect h)) (h' := h) (up_flags (ro := true) (n := 0) (h' := backTo h (beginRun .effect h)) hn rfl rfl rfl rfl).2.1 rfl rfl rfl rfl).1.toLow⟩
  · rintro σ _ c' rs r ⟨h, rfl, hn⟩ hr
    change Says _ σ (exprP X (.var i) ρ) _ _ _ _ at hr
    simp only [exprP, inCell, he] at hr
    cases hr with
    | look h0 => exact absurd rfl h0
    | world hr => cases hr with
      | put hr => cases hr; rfl

/-- The block effect of a dynamic component or a render tag: the value for which its content was made, and the content. -/
structure Slot (K : Vals C) (R : Type) where
  val : K.V
  body : R

/-- **A new run of the block** with the value `v` (render.callee-change): the same value keeps the content; for another one the old content is destroyed and `mk` makes the new one. -/
def Slot.next {R : Type} (s : Slot K R) (v : K.V) (mk : K.V → R) : Slot K R := if K.keyed s.val v then s else ⟨v, mk v⟩

/-- **The bench of the tests keeps the content of a block exactly when `Slot.next` does**: `keptKey` decides it in the command `js-values`, which the generated tests compare with
    `{@render e()}`, `<X />` and `<svelte:component this={e}>` for one block of each kind. -/
theorem next_bench {X : Cx} {hH : HostOk X} {R : Type} (hs : X.safe 0 = false) (h : HH) (s : Slot (jsVals X hH) R) (v : XV) (mk : XV → R) :
    s.next v mk = if Cmd.keptKey X h s.val v then s else ⟨v, mk v⟩ := by
  simp only [Slot.next, Cmd.keptKey, hs, Bool.false_and, Bool.not_false, Bool.and_true]; rfl

end

/-! ## Two states -/

/-- **The construct in the states `S` and `T`** (`bothK`): the expression means the same, and so do the templates that it has as values. -/
def dynB (K : Vals C) (S T : StoK C) (e : K.Code) (f : Tmpl K (Both E H)) : Both E H where
  a := dynK K S e fun v => (f v).map (·.a)
  b := dynK K T e fun v => (f v).map (·.b)
  ok := SameP K S T (K.eval e) ∧ ∀ v, Means K S (K.eval e) (.ok v) → ∀ r, f v = some r → r.ok
  same := fun h x => by
    constructor
    · rintro ⟨v, h1, r, h2, h3⟩
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h2
      exact ⟨v, (h.1 _).mp h1, q.b, by simp [hq], (q.same (h.2 v h1 q hq) x).mp h3⟩
    · rintro ⟨v, h1, r, h2, h3⟩
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h2
      have h1' := (h.1 _).mpr h1
      exact ⟨v, h1', q.a, by simp [hq], (q.same (h.2 v h1' q hq) x).mpr h3⟩

/-! ## The block of the client -/

/-- **The block keeps its content, with its state, exactly for the same value.** -/
theorem next_keeps {R : Type} (s : Slot K R) (v : K.V) (mk : K.V → R) (h : K.keyed s.val v = true) : s.next v mk = s := by simp [Slot.next, h]
theorem next_makes {R : Type} (s : Slot K R) (v : K.V) (mk : K.V → R) (h : K.keyed s.val v = false) : s.next v mk = ⟨v, mk v⟩ := by simp [Slot.next, h]

/-- **After a run, the content is what the expression means**: `f` gives the same for values that are the same component, the kept content is right in the present state (its own effects
    have run), and the new content is right for its value. -/
theorem next_shows (hw : Wf K S) {e : K.Code} {f : Tmpl K (Shown E H → Prop)} {r : Rc (Except K.X K.V)} {v : K.V} {s : Slot K (Shown E H)} {mk : K.V → Shown E H}
    (hf : ∀ u w, K.keyed u w = true → f u = f w) (h : RcOk K S (K.eval e) r) (hq : r.quiet = true) (hv : r.val = .ok v)
    (hs : K.keyed s.val v = true → f.show s.val s.body) (hm : K.keyed s.val v = false → f.show v (mk v)) : dynK K S e f (s.next v mk).body := by
  refine dyn_shows hw h hq hv ?_
  cases hk : K.keyed s.val v with
  | true =>
    rw [next_keeps s v mk hk]
    obtain ⟨q, h1, h2⟩ := hs hk
    exact ⟨q, (hf _ _ hk) ▸ h1, h2⟩
  | false => rw [next_makes s v mk hk]; exact hm hk

/-- **The key of the block stays the value of the expression**, up to being the same component: so the next run compares with the right one. -/
theorem next_val {R : Type} (hr : ∀ v, K.keyed v v = true) (s : Slot K R) (v : K.V) (mk : K.V → R) : K.keyed (s.next v mk).val v = true := by
  unfold Slot.next
  split
  · assumption
  · exact hr v

end SvelteSSR.Pkg00Front36
