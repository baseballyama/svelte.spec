/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the requirements on the effects of components, for
  every program, every reachable state and every flush (effect.pre.init, effect.pre.timing,
  effect.timing.mount, effect.timing.update, effect.order.component, effect.class).
-/
import SvelteRender.Pkg05DerivedEffects08Live

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## The rounds of a flush -/

/-- Each round of a flush processes a tree that represents the template, with sources that are later than
    those at the start of the flush. -/
theorem flush_rounds : ∀ (k : Nat) {S : Store} {script : List Stmt} {body : List Tm} {n : Node},
    Mounted S script body n → ∀ r ∈ (flushN k S n).1,
      Ext S r.S ∧ ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1
  | 0, _, _, _, _, _, _, hr => by simp [flushN] at hr
  | k + 1, S, _, _, n, h, r, hr => by
    simp only [flushN] at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨.refl S, n, h, rfl⟩
      · have h1 := roundN_ok h
        obtain ⟨e, w⟩ := flush_rounds k h1.1 r hr
        exact ⟨h1.2.1.trans e, w⟩
    · cases hr

/-- A flush of a tree with a dirty effect starts with a round with the current sources. -/
theorem flush_first {k : Nat} {S : Store} {n : Node} (h : dirtyN S n = true) :
    ∃ rest, (flushN (k + 1) S n).1 = (roundN S n).1 :: rest := by
  simp only [flushN, h, ↓reduceIte]; exact ⟨_, rfl⟩

/-- The rounds of a flush of a reachable state. -/
theorem run_rounds {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) :
    Ext st.S r.S ∧ ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1 := by
  simp only [Op.run] at hr
  split at hr
  · cases hr
  · rename_i n e; exact flush_rounds k (reach_rep h e) r hr

/-- Writes from outside of the tree, one after the other. -/
def writes : List (Src × Nat) → St → St
  | [], st => st
  | w :: ws, st => writes ws ((Op.write w.1 w.2).run st).2.2

theorem writes_ok {S0 : Store} {script : List Stmt} {body : List Tm} : ∀ (ws : List (Src × Nat)) {st : St},
    Reach S0 script body st → Reach S0 script body (writes ws st) ∧ (writes ws st).tree = st.tree ∧
      Ext st.S (writes ws st).S
  | [], st, h => ⟨h, rfl, .refl _⟩
  | w :: ws, st, h => by
    obtain ⟨a, b, c⟩ := writes_ok ws (.op (.write w.1 w.2) h)
    exact ⟨a, b, (ext_set st.S w.1 w.2).trans c⟩

/-! ## effect.pre.init -/

mutual
/-- The events and the sources do not depend on whether the code is that of the instance script itself. -/
theorem execS_init (t : Tag) (i j w : Bool) : ∀ (s : Stmt) (S : Store),
    (execS ⟨t, i, w⟩ s S).evs = (execS ⟨t, j, w⟩ s S).evs ∧ (execS ⟨t, i, w⟩ s S).S = (execS ⟨t, j, w⟩ s S).S
  | .say .., _ | .write .., _ | .eff true _ _, _ | .root _, _ => by simp only [execS, and_self]
  | .eff false _ _, _ => by simp only [execS]; cases i <;> cases j <;> exact ⟨rfl, rfl⟩
  | .call fn, S => by simp only [execS]; exact evs_init t i j w fn S

theorem evs_init (t : Tag) (i j w : Bool) : ∀ (ss : List Stmt) (S : Store),
    (execL ⟨t, i, w⟩ ss S).evs = (execL ⟨t, j, w⟩ ss S).evs ∧ (execL ⟨t, i, w⟩ ss S).S = (execL ⟨t, j, w⟩ ss S).S
  | [], _ => ⟨rfl, rfl⟩
  | s :: ss, S => by
    have h1 := execS_init t i j w s S
    have h2 := evs_init t i j w ss (execS ⟨t, j, w⟩ s S).S
    simp only [execL, h1.1, h1.2, h2.1, h2.2, and_self]
end

/-- The code `g` runs when `script` runs: it is the script, or the body of a function or constructor that is
    called in such code, or the function of a `$effect.root` or `$effect.pre` in such code, which runs at once
    too. The function of a `$effect` is not among them. -/
inductive Code (g : List Stmt) : List Stmt → Prop where
  | self : Code g g
  | call {fn script : List Stmt} : .call fn ∈ script → Code g fn → Code g script
  | root {fn script : List Stmt} : .root fn ∈ script → Code g fn → Code g script
  | pre {l : Nat} {fn script : List Stmt} : .eff true l fn ∈ script → Code g fn → Code g script

/-- The events of one statement of a code are a part, in one piece, of the events of the code. -/
theorem stmt_evs {cx : Cx} (hw : cx.w = false) {s : Stmt} {script : List Stmt} (hm : s ∈ script) (S : Store) :
    ∃ xs ys, (execL cx script S).evs = xs ++ (execS cx s S).evs ++ ys := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  have hs : (execL cx a S).S = S := (execL_ok cx a S).same hw
  refine ⟨(execL cx a S).evs, (execL cx b (execS cx s S).S).evs, ?_⟩
  rw [execL_append]
  simp only [execL, hs, List.append_assoc]

/-- The events of code that a script runs at once are a part, in one piece, of the events of the script. -/
theorem code_evs {t : Tag} {g script : List Stmt} (h : Code g script) (i : Bool) (S : Store) :
    ∃ xs ys, (execL ⟨t, i, false⟩ script S).evs = xs ++ (execL ⟨t, true, false⟩ g S).evs ++ ys := by
  induction h generalizing i with
  | self => exact ⟨[], [], by simp [(evs_init t i true false g S).1]⟩
  | call hm _ ih =>
    obtain ⟨as, bs, h1⟩ := stmt_evs (cx := ⟨t, i, false⟩) rfl hm S
    obtain ⟨xs, ys, h2⟩ := ih i
    exact ⟨as ++ xs, ys ++ bs, by rw [h1]; simp only [execS, h2, List.append_assoc]⟩
  | root hm _ ih =>
    obtain ⟨as, bs, h1⟩ := stmt_evs (cx := ⟨t, i, false⟩) rfl hm S
    obtain ⟨xs, ys, h2⟩ := ih false
    exact ⟨as ++ xs, ys ++ bs, by rw [h1]; simp only [execS, h2, List.append_assoc]⟩
  | @pre l fn _ hm _ ih =>
    obtain ⟨as, bs, h1⟩ := stmt_evs (cx := ⟨t, i, false⟩) rfl hm S
    obtain ⟨xs, ys, h2⟩ := ih false
    exact ⟨as ++ .pre t l :: xs, ys ++ bs, by
      rw [h1]; simp only [execS, h2, List.append_assoc, List.cons_append]⟩

/-- **`$effect.pre` runs its function before it returns** (effect.pre.init). Whenever the component `script`,
    `body` is instantiated at `L` with sources `S`, and its script, or a function that runs at once in the
    script (a called one, or that of a `$effect.root` or of another `$effect.pre`), has the
    code `a; $effect.pre(fn); b`: the events are those of `a`, then the start of the function of the `pre`
    effect and all that the function does, then those of `b`; and all of them stand before the events of the
    creation of the template (`tpl`). -/
theorem pre_init (S : Store) (p L : Path) (script : List Stmt) (body : List Tm) {a b fn : List Stmt} {l : Nat}
    (h : Code (a ++ .eff true l fn :: b) script) :
    ∃ xs ys, (instN S p L (.comp script body)).1 =
      xs ++ ((execL ⟨⟨L, .early⟩, true, false⟩ a S).evs
        ++ (.pre ⟨L, .early⟩ l :: (execL ⟨⟨L, .early⟩, false, false⟩ fn S).evs)
        ++ (execL ⟨⟨L, .early⟩, true, false⟩ b S).evs) ++ ys ++ (instL S L L 0 body).1 := by
  obtain ⟨xs, ys, e⟩ := code_evs (t := ⟨L, .early⟩) h true S
  have hs : (execL ⟨⟨L, .early⟩, true, false⟩ a S).S = S := (execL_ok _ a S).same rfl
  refine ⟨xs, ys, ?_⟩
  simp only [instN]
  rw [e, execL_append]
  simp only [execL, execS, hs, List.append_assoc]

/-- `mount` and `hydrate` instantiate the component in this way (sec-mount, sec-hydrate). -/
theorem start_evs (hyd : Bool) (S : Store) (script : List Stmt) (body : List Tm) :
    (start hyd S script body).1 = (instN S [] [] (.comp script body)).1 := rfl

/-! ## effect.pre.timing -/

mutual
/-- The dependencies of an effect of the tree are those of its last run. -/
theorem effN_made {S S' : Store} {t : Tag} : ∀ (n : Node), EffN S t n → ∀ {t' : Tag} {pre : Bool} {l : Nat}
    {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node},
    (.eff t' pre l fn ran mark deps kids ∈ metN S' n ∨ .eff t' pre l fn ran mark deps kids ∈ topsN n) →
    Made S t' pre fn ran deps
  | .eff t0 true _ _ _ _ _ kids', h, _, _, _, _, _, _, _, _, hx => by
    simp only [metN, topsN, List.mem_cons] at hx
    rcases hx with (hx | hx) | hx
    · simp only [Node.eff.injEq] at hx
      obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl, _⟩ := hx
      exact h.1 ▸ h.2.1
    · split at hx
      · cases hx
      · exact effL_made kids' h.2.2 (.inl hx)
    · exact effL_made (S' := S') kids' h.2.2 (.inr hx)
  | .eff t0 false _ _ _ _ _ kids', h, _, _, _, _, _, _, _, _, hx => by
    simp only [metN, topsN, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · simp only [Node.eff.injEq] at hx
      obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl, _⟩ := hx
      exact h.1 ▸ h.2.1
    · exact effL_made kids' h.2.2 (.inl hx)
    · simp only [Node.eff.injEq] at hx
      obtain ⟨rfl, rfl, _, rfl, rfl, _, rfl, _⟩ := hx
      exact h.1 ▸ h.2.1
  | .root kids', h, _, _, _, _, _, _, _, _, hx => effL_made (S' := S') kids' h hx
  | .text .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .inst .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .block .., h, _, _, _, _, _, _, _, _, _ => h.elim

theorem effL_made {S S' : Store} {t : Tag} : ∀ (ns : List Node), EffL S t ns → ∀ {t' : Tag} {pre : Bool} {l : Nat}
    {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node},
    (.eff t' pre l fn ran mark deps kids ∈ metL S' ns ∨ .eff t' pre l fn ran mark deps kids ∈ topsL ns) →
    Made S t' pre fn ran deps
  | [], _, _, _, _, _, _, _, _, _, hx => by simp [metL, topsL] at hx
  | n :: ns, h, _, _, _, _, _, _, _, _, hx => by
    simp only [metL, topsL, List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact effN_made n h.1 (.inl hx)
    · exact effL_made ns h.2 (.inl hx)
    · exact effN_made (S' := S') n h.1 (.inr hx)
    · exact effL_made (S' := S') ns h.2 (.inr hx)
end

mutual
theorem repN_made {S S' : Store} {p : Path} : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n → ∀ {t' : Tag}
    {pre : Bool} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node},
    (.eff t' pre l fn ran mark deps kids ∈ metN S' n ∨ .eff t' pre l fn ran mark deps kids ∈ topsN n) →
    Made S t' pre fn ran deps
  | .text _, _, .text .., _, _, _, _, _, _, _, _, _, hx => by simp [metN, topsN] at hx
  | .comp _ body, L, .inst q a b c, h, _, _, _, _, _, _, _, _, hx => by
    simp only [metN, topsN, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | ((hx | hx) | hx)
    · exact effL_made a h.2.1 (.inl hx)
    · exact repL_made body L 0 b h.2.2.1 (.inl hx)
    · exact effL_made c h.2.2.2.1 (.inl hx)
    · exact effL_made (S' := S') a h.2.1 (.inr hx)
    · exact repL_made (S' := S') body L 0 b h.2.2.1 (.inr hx)
    · exact effL_made (S' := S') c h.2.2.2.1 (.inr hx)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids', h, t0, pre0, l0, fn0, ran0, mark0, deps0, kids0, hx => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    have hx' : .eff t0 pre0 l0 fn0 ran0 mark0 deps0 kids0 ∈ metL S' kids' ∨
        .eff t0 pre0 l0 fn0 ran0 mark0 deps0 kids0 ∈ topsL kids' := by
      simp only [metN, topsN] at hx
      split at hx
      · exact hx
      · exact .inr (hx.elim (fun h => by cases h) id)
    cases on with
    | true => exact repL_made a _ 0 kids' (h8 rfl) hx'
    | false => exact repL_made b _ 0 kids' (h9 rfl) hx'
  | .text _, _, .eff .., h, _, _, _, _, _, _, _, _, _ | .text _, _, .root _, h, _, _, _, _, _, _, _, _, _
  | .text _, _, .inst .., h, _, _, _, _, _, _, _, _, _ | .text _, _, .block .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .comp .., _, .eff .., h, _, _, _, _, _, _, _, _, _ | .comp .., _, .root _, h, _, _, _, _, _, _, _, _, _
  | .comp .., _, .text .., h, _, _, _, _, _, _, _, _, _ | .comp .., _, .block .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .ifb .., _, .eff .., h, _, _, _, _, _, _, _, _, _ | .ifb .., _, .root _, h, _, _, _, _, _, _, _, _, _
  | .ifb .., _, .text .., h, _, _, _, _, _, _, _, _, _ | .ifb .., _, .inst .., h, _, _, _, _, _, _, _, _, _ => h.elim

theorem repL_made {S S' : Store} {p : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → ∀ {t' : Tag}
    {pre : Bool} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node},
    (.eff t' pre l fn ran mark deps kids ∈ metL S' ns ∨ .eff t' pre l fn ran mark deps kids ∈ topsL ns) →
    Made S t' pre fn ran deps
  | [], _, _, [], _, _, _, _, _, _, _, _, _, hx => by simp [metL, topsL] at hx
  | t :: ts, L, i, n :: ns, h, _, _, _, _, _, _, _, _, hx => by
    simp only [metL, topsL, List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact repN_made t _ n h.1 (.inl hx)
    · exact repL_made ts L (i + 1) ns h.2 (.inl hx)
    · exact repN_made (S' := S') t _ n h.1 (.inr hx)
    · exact repL_made (S' := S') ts L (i + 1) ns h.2 (.inr hx)
  | [], _, _, _ :: _, h, _, _, _, _, _, _, _, _, _ | _ :: _, _, _, [], h, _, _, _, _, _, _, _, _, _ => h.elim
end

/-- **The dependencies of an effect of a reachable state are the sources that its function read in its last
    run** (effect.pre.timing, effect.deps), for the `pre` effects that the traversal meets and for the user
    effects. -/
theorem deps_read {S0 S' : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    {n : Node} (hn : st.tree = some n) {t : Tag} {pre : Bool} {l : Nat} {fn : List Stmt} {ran mark : Bool}
    {deps : Deps} {kids : List Node}
    (hx : .eff t pre l fn ran mark deps kids ∈ metN S' n ∨ .eff t pre l fn ran mark deps kids ∈ topsN n) :
    Made st.S t pre fn ran deps := repN_made _ _ _ (reach_rep h hn) hx

/-- Every phase of every round is in order. -/
theorem round_ord {S : Store} {script : List Stmt} {body : List Tm} {n : Node} (h : Mounted S script body n) :
    Ord (roundN S n).1.trav ∧ Ord (roundN S n).1.user ∧ Quiet (roundN S n).1.trav ∧
      ∀ e ∈ (roundN S n).1.user, UserEv (roundN S n).1.doc e :=
  ⟨(travN_good S _ _ _ (List.prefix_refl []) h).2,
    (userN_good S _ _ _ _ S (List.prefix_refl []) (joinN_rep S [] _ _ _ (travN_rep S [] _ _ _ h))).2,
    travN_quiet S n, userN_ev S _ _ S⟩

/-- **A `$effect.pre` runs before the template updates and before the `$effect`s** (effect.pre.timing). In a
    reachable state, `$effect.pre(fn)` of the instance `t.p` has read the source `s` in its last run. The
    value of `s` changes, and possibly other sources after it. If the next flush meets the effect (it is not
    destroyed by an effect or a block that contains it), then the function runs in the first round of this
    flush, in the traversal, with the changed sources; no write of the template of the same component or of a
    component below it stands before it in the round (for an effect that the script created at once,
    `t.z = early`); and no function of a `$effect` runs before it: the traversal has none, and the user
    effects of the round run after the traversal (`Round.log`). -/
theorem pre_timing {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    {n : Node} (hn : st.tree = some n) {s : Src} {v : Nat} (hv : st.S.val s ≠ v) (ws : List (Src × Nat))
    {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node}
    (hx : .eff t true l fn ran mark deps kids ∈ metN (writes ((s, v) :: ws) st).S n)
    (hs : s ∈ deps.map (·.1)) (k : Nat) :
    ∃ r rest, ((Op.flush (k + 1)).run (writes ((s, v) :: ws) st)).1 = r :: rest ∧
      r.S = (writes ((s, v) :: ws) st).S ∧ .pre t l ∈ r.trav ∧
      (t.z = .early → ∀ xs w q ys, r.trav = xs ++ .text q w :: ys → t.p <+: q → .pre t l ∉ ys) ∧
      Quiet r.trav ∧ r.log = r.trav ++ r.user := by
  obtain ⟨hr, ht, he⟩ := writes_ok ((s, v) :: ws) h
  have he' := (writes_ok ws (.op (.write s v) h)).2.2
  have hp : Past st.S deps := (deps_read h hn (.inl hx)).past
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  have hst : stale (writes ((d.1, v) :: ws) st).S deps = true :=
    stale_ext (hp.ext (ext_set st.S d.1 v)) he' (stale_set hp hd hv)
  have hm := reach_rep hr (ht.trans hn)
  obtain ⟨h1, h2⟩ := travN_pre hst n hx
  obtain ⟨rest, h3⟩ := flush_first (k := k) h2
  refine ⟨_, rest, by simp only [Op.run, ht.trans hn]; exact h3, rfl, h1, ?_, (round_ord hm).2.2.1, rfl⟩
  intro hz xs w q ys e hq hy
  refine (round_ord hm).1.after e hy ?_
  by_cases hpq : t.p = q
  · exact .inl ⟨hpq, by simp only [Ev.tag, hz, Zone.rank]; exact Nat.zero_lt_one⟩
  · exact .inr (.inr ⟨⟨hq, hpq⟩, hz⟩)

/-! ## effect.timing.mount -/

/-- **`mount` and `hydrate` run no `$effect`** (effect.timing.mount), not in the instantiation and not before
    they return; then the content is in the document and shows the rendering of the template. -/
theorem mount_quiet (hyd : Bool) (S : Store) (script : List Stmt) (body : List Tm) :
    Quiet (start hyd S script body).1 ∧ (start hyd S script body).2.inDoc = true ∧
      (start hyd S script body).2.doc = renderL S body :=
  ⟨instN_quiet S [] _ [], rfl, instN_doc S [] (.comp script body) []⟩

mutual
/-- A traversal without dirty effects changes nothing. -/
theorem travN_clean {S : Store} : ∀ (n : Node), dirtyN S n = false → (travN S n).2 = n
  | .eff t true l fn ran mark deps kids, h => by
    simp only [dirtyN, Bool.or_eq_false_iff] at h
    simp only [travN, h.1.2, Bool.false_eq_true, ↓reduceIte, travL_clean kids h.2]
  | .eff t false l fn ran mark deps kids, h => by
    simp only [dirtyN, Bool.or_eq_false_iff] at h
    simp only [travN, travL_clean kids h.2]
  | .root kids, h => by simp only [travN, travL_clean kids h]
  | .text p e deps v, h => by
    simp only [dirtyN] at h
    simp only [travN, h, Bool.false_eq_true, ↓reduceIte]
  | .inst _ a b c, h => by
    simp only [dirtyN, Bool.or_eq_false_iff] at h
    simp only [travN, travL_clean a h.1.1, travL_clean b h.1.2, travL_clean c h.2]
  | .block _ _ f _ _ v on _ kids, h => by
    simp only [dirtyN, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    simp only [travN, h.1, true_or, ↓reduceIte, travL_clean kids h.2]

theorem travL_clean {S : Store} : ∀ (ns : List Node), dirtyL S ns = false → (travL S ns).2 = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [dirtyL, Bool.or_eq_false_iff] at h
    simp only [travL, travN_clean n h.1, travL_clean ns h.2]
end

theorem waits_dirty {S : Store} {n : Node} {q : Path} {l : Nat} {fn : List Stmt}
    (h : Waits q l fn (topsN (travN S n).2)) : dirtyN S n = true := by
  cases hd : dirtyN S n with
  | true => rfl
  | false =>
    rw [travN_clean n hd] at h
    obtain ⟨m, d, k, h⟩ := h
    rw [← hd]; exact dirtyN_tops (.inl rfl) n h

/-- A user effect that waits after the traversal runs in the round, with the document of the round. -/
theorem waits_run {S : Store} {script : List Stmt} {body : List Tm} {n : Node} (hm : Mounted S script body n)
    {q : Path} {l : Nat} {fn : List Stmt} (h : Waits q l fn (topsN (travN S n).2)) :
    .user ⟨q, .late⟩ l (renderL S body) ∈ (roundN S n).1.user := by
  obtain ⟨m, d, k, h⟩ := h
  have := userN_runs S (docN (joinN (travN S n).2)) (.inl rfl) (joinN (travN S n).2) S (by rw [topsN_join]; exact h)
  rw [show docN (joinN (travN S n).2) = renderL S body from (roundN_ok hm).2.2.1] at this
  simp only [roundN, show docN (joinN (travN S n).2) = renderL S body from (roundN_ok hm).2.2.1]
  exact this

/-- **The top-level `$effect`s run in the next flush after `mount` or `hydrate`** (effect.timing.mount): after
    any writes, the first round of the flush runs the function of every `$effect` that the script of every
    rendered component called, directly or in a function or constructor. The document shows then the rendering
    of the whole template with the current sources. -/
theorem mount_runs (hyd : Bool) (S0 : Store) (script : List Stmt) (body : List Tm) (ws : List (Src × Nat))
    (k : Nat) {q : Path} {sc : List Stmt}
    (hq : ShownN (writes ws (start hyd S0 script body).2).S q sc [] (.comp script body)) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) sc) :
    ∃ r rest, ((Op.flush (k + 1)).run (writes ws (start hyd S0 script body).2)).1 = r :: rest ∧
      .user ⟨q, .late⟩ l (renderL (writes ws (start hyd S0 script body).2).S body) ∈ r.user := by
  obtain ⟨h1, h2, _⟩ := writes_ok ws (Reach.start (S := S0) (script := script) (body := body) hyd)
  have h3 : (writes ws (start hyd S0 script body).2).tree =
      some (joinN (instN S0 [] [] (.comp script body)).2) := h2
  have hm := reach_rep h1 h3
  have hw := travN_waits _ [] hr _ _ _ hm hq (.inl (by rw [topsN_join]; exact instN_notRun S0 [] _ []))
  obtain ⟨rest, h4⟩ := flush_first (k := k) (waits_dirty hw)
  exact ⟨_, rest, by simp only [Op.run, h3]; exact h4, waits_run hm hw⟩

/-- **The effects of content that a flush creates run in the same flush, after the content is in the
    document** (effect.timing.mount): in each round of a flush, with `m` the tree before the round, the
    `$effect`s of every component that the template renders now and that was not in the tree run in the
    round. The document is then the rendering of the template, so it has the new content. -/
theorem created_runs {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) :
    ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1 ∧
      ∀ q sc, ShownN r.S q sc [] (.comp script body) → q ∉ instsN m → ∀ l fn, Runs (.eff false l fn) sc →
        .user ⟨q, .late⟩ l (renderL r.S body) ∈ r.user := by
  obtain ⟨_, m, hm, e⟩ := run_rounds h k hr
  refine ⟨m, hm, e, fun q sc hq hn l fn hf => ?_⟩
  have := waits_run hm (travN_waits _ [] hf _ _ _ hm hq (.inr hn))
  rwa [← e] at this

/-! ## effect.timing.update -/

/-- **When the function of a `$effect` runs, the changes made before the round are in the DOM**
    (effect.timing.update): in each round of each flush, the document is the rendering of the template with
    the sources `r.S` at the start of the round, when each user effect runs. A change by a user effect that
    runs before it in the same round is not in the DOM yet: it belongs to the next round
    (effect.order.rounds). -/
theorem update_dom {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) :
    Ext st.S r.S ∧ r.doc = renderL r.S body ∧ ∀ t l d, .user t l d ∈ r.user → d = renderL r.S body := by
  obtain ⟨he, m, hm, e⟩ := run_rounds h k hr
  have hd : r.doc = renderL r.S body := by
    have := (roundN_ok hm).2.2.1; rwa [← e] at this
  refine ⟨he, hd, fun t l d hu => ?_⟩
  have := (round_ord hm).2.2.2
  rw [← e] at this
  rw [← hd]; exact (this _ hu).2 t l d rfl

/-- **A `$effect` with a changed dependency re-runs in the next flush, after the DOM updates of the same
    changes** (effect.timing.update): the source `s`, which the effect read in its last run, changes, and
    possibly other sources after it. If the traversal of the next flush does not destroy the effect, its
    function runs in the first round, and the document is then the rendering with all these changes. -/
theorem update_runs {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    {n : Node} (hn : st.tree = some n) {s : Src} {v : Nat} (hv : st.S.val s ≠ v) (ws : List (Src × Nat))
    {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps} {kids : List Node}
    (hx : .eff t false l fn ran mark deps kids ∈ stayN (writes ((s, v) :: ws) st).S n)
    (hs : s ∈ deps.map (·.1)) (k : Nat) :
    ∃ r rest, ((Op.flush (k + 1)).run (writes ((s, v) :: ws) st)).1 = r :: rest ∧
      .user t l (renderL (writes ((s, v) :: ws) st).S body) ∈ r.user := by
  obtain ⟨hr, ht, he⟩ := writes_ok ((s, v) :: ws) h
  have he' := (writes_ok ws (.op (.write s v) h)).2.2
  have hp : Past st.S deps := (deps_read (S' := st.S) h hn (.inr (stayN_tops n hx))).past
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  have hst : stale (writes ((d.1, v) :: ws) st).S deps = true :=
    stale_ext (hp.ext (ext_set st.S d.1 v)) he' (stale_set hp hd hv)
  have hm := reach_rep hr (ht.trans hn)
  obtain ⟨rest, h3⟩ := flush_first (k := k) (dirtyN_tops (.inr hst) n (stayN_tops n hx))
  obtain ⟨kids', h4⟩ := travN_stay n hx
  refine ⟨_, rest, by simp only [Op.run, ht.trans hn]; exact h3, ?_⟩
  have hdoc := (roundN_ok hm).2.2.1
  have := userN_runs _ (docN (joinN (travN (writes ((d.1, v) :: ws) st).S n).2)) (.inr hst) _
    (writes ((d.1, v) :: ws) st).S (by rw [topsN_join]; exact h4)
  have hdoc' : docN (joinN (travN (writes ((d.1, v) :: ws) st).S n).2) = _ := hdoc
  simp only [roundN, hdoc'] at this ⊢
  exact this

/-! ## effect.order.component -/

/-- **Child components first** (effect.order.component): in the user effects of each round of each flush, on
    mount and later, let `x` run before `y`. If `x` belongs to the top-level `$effect`s of the instance `p`,
    then `y` belongs to no component that the template of `p` renders, directly or in other components; so
    these ran before. If `y` belongs to what the script of `p` created at once (the `$effect`s in a
    function of `$effect.pre` or `$effect.root`), then `x` is no top-level `$effect` of `p`, and it belongs to
    no component below `p`. -/
theorem order_component {S0 : Store} {script : List Stmt} {body : List Tm} {st : St}
    (h : Reach S0 script body st) (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) {xs ys : List Ev}
    {x y : Ev} (e : r.user = xs ++ x :: ys) (hy : y ∈ ys) (p : Path) :
    (x.tag = ⟨p, .late⟩ → ¬ Below p y.tag.p) ∧
      (y.tag = ⟨p, .early⟩ → x.tag ≠ ⟨p, .late⟩ ∧ ¬ Below p x.tag.p) := by
  obtain ⟨_, m, hm, e'⟩ := run_rounds h k hr
  have ho := (round_ord hm).2.1
  rw [← e'] at ho
  have hb := ho.after e hy
  refine ⟨fun hx b => hb (.inr (.inl ⟨by rw [hx]; exact b, by rw [hx]⟩)), fun hy' => ⟨fun hx => ?_, fun b => ?_⟩⟩
  · exact hb (.inl ⟨by rw [hx, hy'], by rw [hx, hy']; exact Nat.zero_lt_two⟩)
  · exact hb (.inr (.inr ⟨by rw [hy']; exact b, by rw [hy']⟩))

theorem topsL_append : ∀ (a b : List Node), topsL (a ++ b) = topsL a ++ topsL b
  | [], _ => rfl
  | n :: a, b => by simp only [List.cons_append, topsL, topsL_append a b, List.append_assoc]

/-- The code of a function that runs at once in the script: of `$effect.root(g)` or `$effect.pre(g)`. -/
def AtOnce (g sc : List Stmt) : Prop := Runs (.root g) sc ∨ ∃ m, Runs (.eff true m g) sc

/-- **A `$effect` in a function of `$effect.root` or `$effect.pre` is created immediately**
    (effect.order.component): when the script is done, the effect is in the list of the effects that the
    script created, not in the list of the deferred ones. -/
theorem script_nested {L : Path} {sc g : List Stmt} (hg : AtOnce g sc) {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff false l fn) g) (S : Store) :
    .eff ⟨L, .early⟩ false l fn false false [] [] ∈ topsL (execL ⟨⟨L, .early⟩, true, false⟩ sc S).kids := by
  have step : ∀ S', .eff ⟨L, .early⟩ false l fn false false [] [] ∈
      (execL ⟨⟨L, .early⟩, false, false⟩ g S').kids := by
    intro S'
    obtain ⟨_, _, _, h2, _⟩ := execL_runs (cx := ⟨⟨L, .early⟩, false, false⟩) hr S'
    exact h2 _ (by simp only [execS, Bool.false_eq_true, ↓reduceIte]; exact List.mem_singleton.mpr rfl)
  rcases hg with hg | ⟨m, hg⟩
  · obtain ⟨S', _, _, h2, _⟩ := execL_runs (cx := ⟨⟨L, .early⟩, true, false⟩) hg S
    refine topsL_mem (h2 _ (by simp only [execS]; exact List.mem_singleton.mpr rfl)) ?_
    exact topsL_mem (step S') (List.mem_singleton.mpr rfl)
  · obtain ⟨S', _, _, h2, _⟩ := execL_runs (cx := ⟨⟨L, .early⟩, true, false⟩) hg S
    refine topsL_mem (h2 _ (by simp only [execS]; exact List.mem_singleton.mpr rfl)) ?_
    exact topsL_mem (step S') (List.mem_singleton.mpr rfl)

mutual
theorem instN_nested (S : Store) (p : Path) {q : Path} {sc g : List Stmt} (hg : AtOnce g sc) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) g) : ∀ (t : Tm) (L : Path), ShownN S q sc L t →
    .eff ⟨q, .early⟩ false l fn false false [] [] ∈ topsN (instN S p L t).2
  | .text _, _, h => h.elim
  | .comp script body, L, h => by
    simp only [instN, topsN, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl (.inl (script_nested hg hr S))
    · exact .inl (.inr (instL_nested S L hg hr body L 0 h))
  | .ifb f a b, L, h => by
    simp only [ShownN] at h
    simp only [instN, topsN]
    split at h
    · rename_i hs; rw [ite_eq_left hs]; exact instL_nested S p hg hr a _ 0 h
    · rename_i hs; rw [ite_eq_right hs]; exact instL_nested S p hg hr b _ 0 h

theorem instL_nested (S : Store) (p : Path) {q : Path} {sc g : List Stmt} (hg : AtOnce g sc) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) g) : ∀ (ts : List Tm) (L : Path) (i : Nat),
    ShownL S q sc L i ts → .eff ⟨q, .early⟩ false l fn false false [] [] ∈ topsL (instL S p L i ts).2
  | [], _, _, h => h.elim
  | t :: ts, L, i, h => by
    simp only [instL, topsL, List.mem_append]
    exact h.imp (instN_nested S p hg hr t _) (instL_nested S p hg hr ts L (i + 1))
end

mutual
/-- Right after the creation nothing is stale, so the traversal leaves every user effect in the tree. -/
theorem execS_stay (cx : Cx) (hw : cx.w = false) : ∀ (s : Stmt) (S : Store),
    stayL S (execS cx s S).kids = topsL (execS cx s S).kids ∧ stayL S (execS cx s S).defs = topsL (execS cx s S).defs
  | .say .., _ | .write .., _ => by simp [execS, topsL, stayL]
  | .eff true l fn, S => by
    simp only [execS, topsL, stayL, stayN, topsN, stale_snap, Bool.false_eq_true, ↓reduceIte,
      (execL_stay ⟨cx.t, false, false⟩ rfl fn S).1, and_self]
  | .eff false l fn, S => by
    simp only [execS]; split <;> simp [topsL, topsN, stayL, stayN]
  | .root fn, S => by
    simp only [execS, topsL, stayL, stayN, topsN, (execL_stay ⟨cx.t, false, cx.w⟩ hw fn S).1, and_self]
  | .call fn, S => by simp only [execS]; exact execL_stay cx hw fn S

theorem execL_stay (cx : Cx) (hw : cx.w = false) : ∀ (ss : List Stmt) (S : Store),
    stayL S (execL cx ss S).kids = topsL (execL cx ss S).kids ∧ stayL S (execL cx ss S).defs = topsL (execL cx ss S).defs
  | [], _ => by simp [execL, topsL, stayL]
  | s :: ss, S => by
    have ap : ∀ (a b : List Node), stayL S (a ++ b) = stayL S a ++ stayL S b := by
      intro a b; induction a with
      | nil => rfl
      | cons n a ih => simp only [List.cons_append, stayL, ih, List.append_assoc]
    have h1 := execS_stay cx hw s S
    have h2 := execL_stay cx hw ss S
    simp only [execL, (execS_ok cx s S).same hw, topsL_append, ap, h1.1, h1.2, h2.1, h2.2, and_self]
end

mutual
theorem instN_stay (S : Store) (p : Path) : ∀ (t : Tm) (L : Path),
    stayN S (joinN (instN S p L t).2) = topsN (instN S p L t).2
  | .text _, _ => rfl
  | .comp script body, L => by
    have h := execL_stay ⟨⟨L, .early⟩, true, false⟩ rfl script S
    simp only [instN, joinN, stayN, topsN, h.1, h.2, instL_stay S L body L 0]
  | .ifb f a b, L => by
    simp only [instN, joinN, stayN, topsN, true_or, ↓reduceIte]
    split
    · exact instL_stay S p a _ 0
    · exact instL_stay S p b _ 0

theorem instL_stay (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat),
    stayL S (joinL (instL S p L i ts).2) = topsL (instL S p L i ts).2
  | [], _, _ => rfl
  | t :: ts, L, i => by simp only [instL, joinL, stayL, topsL, instN_stay S p t, instL_stay S p ts]
end

/-- **On mount, the `$effect`s in a function of `$effect.root` or `$effect.pre` run in the first round of the
    next flush** (effect.order.component), like the top-level ones (`mount_runs`); so `order_component` gives
    the order: they run before the effects of the child components, and those before the top-level ones. -/
theorem mount_nested (hyd : Bool) (S : Store) (script : List Stmt) (body : List Tm) (k : Nat) {q : Path}
    {sc g : List Stmt} (hq : ShownN S q sc [] (.comp script body)) (hg : AtOnce g sc) {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff false l fn) g) :
    ∃ r rest, ((Op.flush (k + 1)).run (start hyd S script body).2).1 = r :: rest ∧
      .user ⟨q, .early⟩ l (renderL S body) ∈ r.user := by
  have hm : Mounted S script body (joinN (instN S [] [] (.comp script body)).2) :=
    joinN_rep S [] _ _ _ (instN_rep S [] _ _)
  have h1 := instN_nested S [] hg hr _ _ hq
  have h2 : .eff ⟨q, .early⟩ false l fn false false [] [] ∈ stayN S (joinN (instN S [] [] (.comp script body)).2) := by rw [instN_stay]; exact h1
  obtain ⟨rest, h3⟩ := flush_first (k := k) (dirtyN_tops (.inl rfl) _ (stayN_tops _ h2))
  obtain ⟨kids', h4⟩ := travN_stay _ h2
  refine ⟨_, rest, h3, ?_⟩
  have hdoc : docN (joinN (travN S (joinN (instN S [] [] (.comp script body)).2)).2) = renderL S body :=
    (roundN_ok hm).2.2.1
  have := userN_runs S (renderL S body) (.inl rfl) _ S (by rw [topsN_join]; exact h4)
  rw [← hdoc] at this ⊢
  exact this

/-! ## effect.class -/

mutual
/-- The template has at `q` a component with the script `sc`, in any branch. -/
def CompN (q : Path) (sc : List Stmt) : Path → Tm → Prop
  | _, .text _ => False
  | L, .comp script body => (L = q ∧ script = sc) ∨ CompL q sc L 0 body
  | L, .ifb _ a b => CompL q sc (arm L true) 0 a ∨ CompL q sc (arm L false) 0 b

/-- `CompN` of a fragment at `L` from position `i`. -/
def CompL (q : Path) (sc : List Stmt) (L : Path) (i : Nat) : List Tm → Prop
  | [] => False
  | t :: ts => CompN q sc (L ++ [i]) t ∨ CompL q sc L (i + 1) ts
end

mutual
theorem compN_at {q : Path} {sc : List Stmt} : ∀ (t : Tm) (L : Path), CompN q sc L t → L <+: q
  | .text _, _, h => h.elim
  | .comp _ body, L, h => by
    rcases h with ⟨rfl, _⟩ | h
    · exact List.prefix_refl L
    · obtain ⟨_, _, h⟩ := compL_at body L 0 h; exact (List.prefix_append _ _).trans h
  | .ifb f a b, L, h => by
    rcases h with h | h
    · obtain ⟨_, _, h⟩ := compL_at a _ 0 h
      exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans h)
    · obtain ⟨_, _, h⟩ := compL_at b _ 0 h
      exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans h)

theorem compL_at {q : Path} {sc : List Stmt} : ∀ (ts : List Tm) (L : Path) (i : Nat), CompL q sc L i ts →
    ∃ j, i ≤ j ∧ L ++ [j] <+: q
  | [], _, _, h => h.elim
  | t :: ts, L, i, h => by
    rcases h with h | h
    · exact ⟨i, Nat.le_refl _, compN_at t _ h⟩
    · obtain ⟨j, h1, h2⟩ := compL_at ts L (i + 1) h; exact ⟨j, by omega, h2⟩
end

mutual
theorem instsN_at {S : Store} {p q : Path} : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n → q ∈ instsN n → L <+: q
  | .text _, _, .text .., _, h => by simp [instsN] at h
  | .comp _ body, L, .inst q' a b c, h, hx => by
    simp only [instsN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [h.1]; exact List.prefix_refl L
    · obtain ⟨_, _, k⟩ := instsL_at body L 0 b h.2.2.1 hx; exact (List.prefix_append _ _).trans k
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h, hx => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    cases on with
    | true =>
      obtain ⟨_, _, k⟩ := instsL_at a _ 0 kids (h8 rfl) hx
      exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans k)
    | false =>
      obtain ⟨_, _, k⟩ := instsL_at b _ 0 kids (h9 rfl) hx
      exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans k)
  | .text _, _, .eff .., h, _ | .text _, _, .root _, h, _ | .text _, _, .inst .., h, _
  | .text _, _, .block .., h, _ => h.elim
  | .comp .., _, .eff .., h, _ | .comp .., _, .root _, h, _ | .comp .., _, .text .., h, _
  | .comp .., _, .block .., h, _ => h.elim
  | .ifb .., _, .eff .., h, _ | .ifb .., _, .root _, h, _ | .ifb .., _, .text .., h, _
  | .ifb .., _, .inst .., h, _ => h.elim

theorem instsL_at {S : Store} {p q : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → q ∈ instsL ns → ∃ j, i ≤ j ∧ L ++ [j] <+: q
  | [], _, _, [], _, h => by simp [instsL] at h
  | t :: ts, L, i, n :: ns, h, hx => by
    simp only [instsL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨i, Nat.le_refl _, instsN_at t _ n h.1 hx⟩
    · obtain ⟨j, h1, h2⟩ := instsL_at ts L (i + 1) ns h.2 hx; exact ⟨j, by omega, h2⟩
  | [], _, _, _ :: _, h, _ | _ :: _, _, _, [], h, _ => h.elim
end

/-- The part of the instance that an effect of the script belongs to. -/
def zoneOf (pre : Bool) : Zone := if pre then .early else .late

theorem below_self {L : Path} {j : Nat} (h : L ++ [j] <+: L) : False := by
  have := h.length_le; simp at this; omega

theorem Keeps.eff {p : Path} {script : List Stmt} {a c : List Node} (h : Keeps p script a c) {pre : Bool} {l : Nat}
    {fn : List Stmt} (hr : Runs (.eff pre l fn) script) :
    ∃ ran mark deps kids, .eff ⟨p, zoneOf pre⟩ pre l fn ran mark deps kids ∈ a ∨
      .eff ⟨p, zoneOf pre⟩ pre l fn ran mark deps kids ∈ c := by
  cases pre with
  | true => obtain ⟨m, d, k, h⟩ := h.pre l fn hr; exact ⟨_, m, d, k, .inl h⟩
  | false => obtain ⟨r, m, d, k, h⟩ := h.user l fn hr; exact ⟨r, m, d, k, .inr h⟩

mutual
theorem repN_own {S : Store} {p q : Path} {sc : List Stmt} {pre : Bool} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff pre l fn) sc) : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n → CompN q sc L t →
    q ∈ instsN n → ∃ ran mark deps kids, .eff ⟨q, zoneOf pre⟩ pre l fn ran mark deps kids ∈ ownN n
  | .text _, _, _, _, h, _ => h.elim
  | .comp script body, L, .inst q' a b c, h, hc, hx => by
    simp only [instsN, List.mem_cons] at hx
    simp only [ownN, List.mem_append]
    rcases hc with ⟨rfl, rfl⟩ | hc
    · obtain ⟨r, m, d, k, e⟩ := h.2.2.2.2.eff hr
      refine ⟨r, m, d, k, e.elim (fun e => .inl (.inl ?_)) (fun e => .inr ?_)⟩
      · exact ownL_mem e (by simp only [ownN]; exact List.mem_cons_self ..)
      · exact ownL_mem e (by simp only [ownN]; exact List.mem_cons_self ..)
    · rcases hx with rfl | hx
      · obtain ⟨_, _, k⟩ := compL_at body L 0 hc
        rw [h.1] at k; exact (below_self k).elim
      · obtain ⟨r, m, d, k, e⟩ := repL_own hr body L 0 b h.2.2.1 hc hx
        exact ⟨r, m, d, k, .inl (.inr e)⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids', h, hc, hx => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    have no : ∀ {o o' : Bool} {ts : List Tm} {us : List Tm}, o ≠ o' → CompL q sc (arm L o) 0 ts →
        RepL S p (arm L o') 0 us kids' → False := by
      intro o o' ts us hne h1 h2
      obtain ⟨_, _, k1⟩ := compL_at ts _ 0 h1
      obtain ⟨_, _, k2⟩ := instsL_at us _ 0 kids' h2 hx
      have := prefix_pos ((List.prefix_append _ _).trans k1) ((List.prefix_append _ _).trans k2)
      cases o <;> cases o' <;> simp_all
    cases on with
    | true =>
      rcases hc with hc | hc
      · exact repL_own hr a _ 0 kids' (h8 rfl) hc hx
      · exact (no (by decide) hc (h8 rfl)).elim
    | false =>
      rcases hc with hc | hc
      · exact (no (by decide) hc (h9 rfl)).elim
      · exact repL_own hr b _ 0 kids' (h9 rfl) hc hx
  | .comp .., _, .eff .., h, _, _ | .comp .., _, .root _, h, _, _ | .comp .., _, .text .., h, _, _
  | .comp .., _, .block .., h, _, _ => h.elim
  | .ifb .., _, .eff .., h, _, _ | .ifb .., _, .root _, h, _, _ | .ifb .., _, .text .., h, _, _
  | .ifb .., _, .inst .., h, _, _ => h.elim

theorem repL_own {S : Store} {p q : Path} {sc : List Stmt} {pre : Bool} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff pre l fn) sc) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node), RepL S p L i ts ns →
    CompL q sc L i ts → q ∈ instsL ns →
    ∃ ran mark deps kids, .eff ⟨q, zoneOf pre⟩ pre l fn ran mark deps kids ∈ ownL ns
  | [], _, _, _, _, h, _ => h.elim
  | t :: ts, L, i, n :: ns, h, hc, hx => by
    simp only [instsL, List.mem_append] at hx
    simp only [ownL, List.mem_append]
    rcases hc with hc | hc <;> rcases hx with hx | hx
    · obtain ⟨r, m, d, k, e⟩ := repN_own hr t _ n h.1 hc hx; exact ⟨r, m, d, k, .inl e⟩
    · obtain ⟨j, h1, h2⟩ := instsL_at ts L (i + 1) ns h.2 hx
      have := prefix_pos (compN_at t _ hc) h2; omega
    · obtain ⟨j, h1, h2⟩ := compL_at ts L (i + 1) hc
      have := prefix_pos (instsN_at t _ n h.1 hx) h2; omega
    · obtain ⟨r, m, d, k, e⟩ := repL_own hr ts L (i + 1) ns h.2 hc hx; exact ⟨r, m, d, k, .inr e⟩
  | _ :: _, _, _, [], h, _, _ => h.elim
end

/-- **An effect that a function or constructor creates during the initialization belongs to the component**
    (effect.class): in every reachable state in which the component `q` with the script `sc` is in the tree,
    each `$effect` and `$effect.pre` that `sc` calls, directly or in functions and constructors that it calls
    (`Runs`), is an effect of the instance `q`. -/
theorem class_child {S0 : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S0 script body st)
    {n : Node} (hn : st.tree = some n) {q : Path} {sc : List Stmt} (hc : CompN q sc [] (.comp script body))
    (hq : q ∈ instsN n) {pre : Bool} {l : Nat} {fn : List Stmt} (hr : Runs (.eff pre l fn) sc) :
    ∃ ran mark deps kids, .eff ⟨q, zoneOf pre⟩ pre l fn ran mark deps kids ∈ ownN n :=
  repN_own hr _ _ _ (reach_rep h hn) hc hq

mutual
theorem userN_same (S1 : Store) (d : List Nat) : ∀ (n : Node) (S : Store),
    instsN (userN S1 d n S).2.2 = instsN n
  | .eff _ false _ _ _ _ _ _, _ => by simp only [userN]; split <;> rfl
  | .eff _ true _ _ _ _ _ _, _ | .root _, _ | .text .., _ => rfl
  | .inst _ a b c, S => by simp only [userN, instsN, userL_same S1 d b]
  | .block _ _ _ _ _ _ _ _ kids, S => by simp only [userN, instsN, userL_same S1 d kids]

theorem userL_same (S1 : Store) (d : List Nat) : ∀ (ns : List Node) (S : Store),
    instsL (userL S1 d ns S).2.2 = instsL ns
  | [], _ => rfl
  | n :: ns, S => by simp only [userL, instsL, userN_same S1 d n, userL_same S1 d ns]
end

/-- **An effect is destroyed with its component** (effect.class): in each round of each flush, with `m` the
    tree before the round, let the template render the component `q` no more. Then every effect of the
    instance `q` that has run is destroyed in the round (its teardown is called), no user effect of `q` runs,
    and `q` is not in the tree after the round. -/
theorem class_destroyed {S0 : Store} {script : List Stmt} {body : List Tm} {st : St}
    (h : Reach S0 script body st) (k : Nat) {r : Round} (hr : r ∈ ((Op.flush k).run st).1) :
    ∃ m, Mounted r.S script body m ∧ r = (roundN r.S m).1 ∧
      ∀ q, (∀ sc, ¬ ShownN r.S q sc [] (.comp script body)) →
        (∀ z pre l fn mark deps kids, .eff ⟨q, z⟩ pre l fn true mark deps kids ∈ ownN m → .stop ⟨q, z⟩ l ∈ r.trav) ∧
        (∀ e ∈ r.user, e.tag.p ≠ q) ∧ q ∉ instsN (roundN r.S m).2.2 := by
  obtain ⟨_, m, hm, e⟩ := run_rounds h k hr
  refine ⟨m, hm, e, fun q hq => ?_⟩
  have hj := joinN_rep r.S [] _ _ _ (travN_rep r.S [] _ _ _ hm)
  have hi : q ∉ instsN (joinN (travN r.S m).2) := fun hx => by
    obtain ⟨sc, k⟩ := travN_insts r.S [] _ _ _ hm hx; exact hq sc k
  refine ⟨fun z pre l fn mark deps kids hx => ?_, fun x hx he => ?_, ?_⟩
  · have := travN_stops _ _ _ hm hq hx
    rw [e]; exact this
  · rw [e] at hx
    exact hi (he ▸ userN_insts r.S _ _ _ _ r.S hj hx)
  · simp only [roundN, userN_same]; exact hi

/-- `unmount` destroys every effect of the component and of the components below it (effect.class), and later
    flushes run nothing. -/
theorem class_unmount (st : St) {n : Node} (hn : st.tree = some n) :
    (∀ t pre l fn mark deps kids, .eff t pre l fn true mark deps kids ∈ ownN n →
      .stop t l ∈ (Op.unmount.run st).2.1) ∧
    ∀ ws k, ((Op.flush k).run (writes ws (Op.unmount.run st).2.2)).1 = [] := by
  constructor
  · intro t pre l fn mark deps kids hx
    simp only [Op.run, hn]; exact stopN_all n hx
  · have w : ∀ (ws : List (Src × Nat)) (s : St), (writes ws s).tree = s.tree := by
      intro ws; induction ws with
      | nil => intro s; rfl
      | cons w ws ih => intro s; exact ih _
    intro ws k
    have := w ws (Op.unmount.run st).2.2
    simp only [Op.run, hn] at this ⊢
    simp only [this]

end SvelteRender.Pkg05DerivedEffects08
