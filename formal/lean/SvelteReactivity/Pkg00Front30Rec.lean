/-
  Annex D.1, package 00-front-30: the records of template effects and block effects, for any values (conformance.runtime.client).

  These are `newRec`, `RI` and the lemmas about them of `SvelteSSR/Pkg00Front22Good.lean` and `Pkg00Front22See.lean`, with the values as a parameter. The
  invariant of the machine for whole components (`Good`, `Inv`) uses a value only through these four: a record is made (`rec_new`), other signals change
  (`rec_step`), MarkReactions runs (`rec_mark`), and an effect that nothing marked shows the value of its expression (`rec_now`).

  In package 00-front-22 the record holds the value `pv` of its expression. Here `pv` is no function, since an evaluation can make objects, so the record
  holds the evaluation: what `Says` says. That another evaluation now would give an equal value is `again_expr` (`Pkg00Front30Again.lean`).

  Clause references: sec-updatereaction, sec-commitdependencies, sec-markreactions, sec-isdirty, reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.Pkg00Front30Store

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt (Prg)

variable {C α : Type} {K : Vals C}

/-- An effect with the expression that it shows: the result of its last run, its dependencies, and whether nothing has marked it since. -/
structure Rc (α : Type) where
  val : α
  deps : Deps
  quiet : Bool

/-- The first run of an effect, `n` deriveds deep (`newRec` of package 00-front-22). -/
def newRc (K : Vals C) (n : Nat) (p : Prg C α) (S : Sto C) : Sto C × Rc α :=
  let r := run K n p S
  (r.1, ⟨r.2.1, r.2.2.1, true⟩)

/-- MarkReactions for a change of the signals `ws` (sec-markreactions). -/
def Rc.mark (n : Nat) (S : Sto C) (ws : List Nat) (r : Rc α) : Rc α := { r with quiet := r.quiet && !r.deps.any fun d => hit S ws n d.1 }

/-- The invariant of a record (`RI` of package 00-front-22): the evaluation that its last run made, for values `σ` that the signals still have if their
    versions are those that were read; and if nothing marks it, the dependencies are up to date. -/
structure RcOk (K : Vals C) (S : Sto C) (p : Prg C α) (r : Rc α) : Prop where
  hist : ∃ (σ : Nat → C) (c0 c1 : C) (rs : Reads), Says K.At σ p c0 rs r.val c1 ∧ rs.tracked = r.deps.map (·.1) ∧ K.good c0 ∧ K.grow c1 S.world ∧
    ∀ d ∈ r.deps, K.known S.world d.1 ∧ d.2 ≤ S.ver d.1 ∧ (S.ver d.1 = d.2 → σ d.1 = S.val d.1)
  held : r.quiet = true → Held K S r.deps

/-- **A new record** (`newRec_ok`): the run finishes, evaluates the expression, and changes nothing that was up to date (sec-updatereaction). -/
theorem rec_new {n : Nat} {p : Prg C α} {S : Sto C} (hw : Wf K S) (hc : Calm K.toWorlds S.world S.world p) (hs : (newRc K n p S).1.stuck = false) :
    Step K [] S (newRc K n p S).1 ∧ RcOk K (newRc K n p S).1 p (newRc K n p S).2 := by
  have h := run_ok hc hw hs
  obtain ⟨rs, h1, h2⟩ := h.says
  exact ⟨h.ev.step, ⟨_, _, _, rs, h1, h2, hw.good, K.grow_refl _, fun d hd =>
    ⟨(h.held d hd).2.known, Nat.le_of_eq (h.held d hd).1.symm, fun _ => rfl⟩⟩, fun _ => h.held⟩

theorem rec_grow {S S' : Sto C} {p : Prg C α} {r : Rc α} (g : Grow K S S') (h : RcOk K S p r) {q : Bool} (hh : q = true → Held K S' r.deps) :
    RcOk K S' p { r with quiet := q } := by
  obtain ⟨σ, c0, c1, rs, h1, h2, h3, h4, h5⟩ := h.hist
  refine ⟨⟨σ, c0, c1, rs, h1, h2, h3, K.grow_trans h4 g.world, fun d hd => ?_⟩, hh⟩
  obtain ⟨a, b, c⟩ := h5 d hd
  have := g.ver d.1
  exact ⟨K.known_grow g.world a, by omega, fun e => by rw [g.val _ (K.known_ne a) (by omega)]; exact c (by omega)⟩

/-- **Evaluations keep a record** (`ri_step`): deriveds that run elsewhere, and new objects. -/
theorem rec_step {S S' : Sto C} {p : Prg C α} {r : Rc α} (k : Step K [] S S') (h : RcOk K S p r) : RcOk K S' p r :=
  rec_grow k.grow h (q := r.quiet) fun q => (h.held q).step k

/-- **Writes keep it if MarkReactions follows** (`ri_mark`, reactivity.inv.no-lost-updates). -/
theorem rec_mark {S S' : Sto C} {ws : List Nat} {p : Prg C α} {r : Rc α} (n : Nat) (k : Step K ws S S') (h : RcOk K S p r) : RcOk K S' p (r.mark n S ws) :=
  rec_grow k.grow h (q := r.quiet && !r.deps.any fun d => hit S ws n d.1) fun q => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
    exact hits_ok n q.2 k (h.held q.1)

/-- **An effect that nothing marked shows its expression** (`ri_now`, sec-isdirty): its value is the result of an evaluation whose tracked reads have the
    values of now and are up to date. If it read nothing in `untrack`, it is the result for the present values of the signals. -/
theorem rec_now {S : Sto C} {p : Prg C α} {r : Rc α} (h : RcOk K S p r) (hq : r.quiet = true) :
    ∃ (σ : Nat → C) (c0 c1 : C) (rs : Reads), Says K.At σ p c0 rs r.val c1 ∧ K.good c0 ∧ K.grow c1 S.world ∧ (∀ s ∈ rs.tracked, σ s = S.val s ∧ Fresh K S s) ∧
      ((∀ q ∈ rs, q.1 = true) → Says K.At S.val p c0 rs r.val c1) := by
  obtain ⟨σ, c0, c1, rs, h1, h2, h3, h4, h5⟩ := h.hist
  have hh := h.held hq
  have ht : ∀ s ∈ rs.tracked, σ s = S.val s ∧ Fresh K S s := fun s hs => by
    rw [h2] at hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    exact ⟨(h5 d hd).2.2 (hh d hd).1, (hh d hd).2⟩
  refine ⟨σ, c0, c1, rs, h1, h3, h4, ht, fun hu => h1.congr fun q hq => ((ht q.2 ?_).1).symm⟩
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hu q hq⟩, rfl⟩

end SvelteReactivity.Pkg00Front30
