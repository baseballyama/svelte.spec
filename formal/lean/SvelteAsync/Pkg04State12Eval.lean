/-
  Annex D.9 (SvelteAsync), package 04-state-12: evaluation of code in two views (sec-evaluateeager). A run is
  determined by the values that it recorded; when the two views are the same, or outside a reaction, `$state.eager(e)` is `e`.
-/
import SvelteAsync.Pkg04State12

namespace SvelteAsync.Pkg04State12

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

theorem run_eager (rx : Bool) (c l : Sig → V) (e : Arg V) (k : V → Code V) :
    (Code.eager e k).run rx c l = match (evalEager rx c l e).out with
      | .ok v => ⟨((k v).run rx c l).out, (evalEager rx c l e).deps ++ ((k v).run rx c l).deps,
          (evalEager rx c l e).effs ++ ((k v).run rx c l).effs⟩
      | .error _ => evalEager rx c l e := by
  rw [Code.run]; cases (evalEager rx c l e).out <;> rfl

theorem cons_cons (o : Sig → V) (s : Sig) (v : V) (l : List (Sig × V)) :
    cons o ((s, v) :: l) = true ↔ o s = v ∧ cons o l = true := by simp [cons]

theorem cons_append (o : Sig → V) (l m : List (Sig × V)) :
    cons o (l ++ m) = true ↔ cons o l = true ∧ cons o m = true := by simp [cons, List.all_append]

theorem Arg.congr {o o' : Sig → V} : ∀ e : Arg V, cons o' (e.reads o) = true → e.eval o' = e.eval o ∧ e.reads o' = e.reads o
  | .ret _, _ => ⟨rfl, rfl⟩
  | .throw _, _ => ⟨rfl, rfl⟩
  | .read s k, h => by
    simp only [Arg.reads, cons_cons] at h
    obtain ⟨h1, h2⟩ := h
    have := Arg.congr (k (o s)) h2
    simp [Arg.eval, Arg.reads, h1, this.1, this.2]

theorem Arg.self (o : Sig → V) : ∀ e : Arg V, cons o (e.reads o) = true
  | .ret _ => rfl
  | .throw _ => rfl
  | .read s k => by rw [Arg.reads, cons_cons]; exact ⟨rfl, Arg.self o _⟩

/-- EvaluateEager gives the same when the values that it recorded are the same. -/
theorem evalEager_congr {c l c' l' : Sig → V} (e : Arg V) (h1 : cons c' (evalEager true c l e).deps = true)
    (h2 : (evalEager true c l e).effs.all (cons l') = true) : evalEager true c' l' e = evalEager true c l e := by
  unfold evalEager at h1 h2 ⊢
  simp only [ite_true] at h1 h2 ⊢
  cases hl : e.eval l with
  | ok v =>
    simp only [hl, List.all_cons, List.all_nil, Bool.and_true] at h2
    simp [Arg.congr e h2, hl]
  | error x =>
    simp only [hl, List.all_cons, List.all_nil, Bool.and_true] at h1 h2
    simp [Arg.congr e h2, hl, Arg.congr e h1]

/-- **A run is determined by what it recorded**: when the dependencies have the same values in the current view and those of its
  eager effects have the same latest values, a new run gives and records the same. -/
theorem run_congr {c l c' l' : Sig → V} : ∀ x : Code V, cons c' (x.run true c l).deps = true →
    (x.run true c l).effs.all (cons l') = true → x.run true c' l' = x.run true c l
  | .ret _, _, _ => rfl
  | .throw _, _, _ => rfl
  | .read s k, h1, h2 => by
    simp only [Code.run, ite_true, cons_cons] at h1 h2 ⊢
    rw [h1.1, run_congr (k (c s)) h1.2 h2]
  | .eager e k, h1, h2 => by
    rw [run_eager] at h1 h2 ⊢
    rw [run_eager]
    cases ho : (evalEager true c l e).out with
    | ok v =>
      simp only [ho, cons_append, List.all_append, Bool.and_eq_true] at h1 h2
      rw [evalEager_congr e h1.1 h2.1]
      simp only [ho]
      rw [run_congr (k v) h1.2 h2.2]
    | error y =>
      simp only [ho] at h1 h2
      rw [evalEager_congr e h1 h2]
      simp only [ho]

/-- What a run records are values of the views. -/
theorem run_self (c l : Sig → V) : ∀ x : Code V, cons c (x.run true c l).deps = true ∧ (x.run true c l).effs.all (cons l) = true
  | .ret _ => ⟨rfl, rfl⟩
  | .throw _ => ⟨rfl, rfl⟩
  | .read s k => by
    simp only [Code.run, ite_true, cons_cons]
    exact ⟨⟨trivial, (run_self c l _).1⟩, (run_self c l _).2⟩
  | .eager e k => by
    have he : cons c (evalEager true c l e).deps = true ∧ (evalEager true c l e).effs.all (cons l) = true := by
      unfold evalEager
      cases e.eval l with
      | ok v => simp only [ite_true, List.all_cons, List.all_nil, Bool.and_true]; exact ⟨rfl, Arg.self l e⟩
      | error x => simp only [ite_true, List.all_cons, List.all_nil, Bool.and_true]; exact ⟨Arg.self c e, Arg.self l e⟩
    rw [run_eager]
    cases ho : (evalEager true c l e).out with
    | ok v =>
      simp only [cons_append, List.all_append, Bool.and_eq_true]
      exact ⟨⟨he.1, (run_self c l _).1⟩, ⟨he.2, (run_self c l _).2⟩⟩
    | error y => exact he

theorem bind_out (rx : Bool) (c l : Sig → V) (k : V → Code V) : ∀ e : Arg V,
    ((e.bind k).run rx c l).out = match e.eval c with | .ok v => ((k v).run rx c l).out | .error x => .error x
  | .ret _ => rfl
  | .throw _ => rfl
  | .read s f => by
    have := bind_out rx c l k (f (c s))
    simpa [Arg.bind, Code.run, Arg.eval] using this

theorem bind_reads (c l : Sig → V) (k : V → Code V) : ∀ e : Arg V,
    ((e.bind k).run true c l).deps = e.reads c ++ match e.eval c with | .ok v => ((k v).run true c l).deps | .error _ => []
  | .ret _ => rfl
  | .throw _ => rfl
  | .read s f => by
    have := bind_reads c l k (f (c s))
    simpa [Arg.bind, Code.run, Arg.eval, Arg.reads] using this

/-- A step of the evaluation of `$state.eager(e)`. -/
theorem eager_out (rx : Bool) (c l : Sig → V) (e : Arg V) (k : V → Code V) :
    ((Code.eager e k).run rx c l).out =
      match (evalEager rx c l e).out with | .ok v => ((k v).run rx c l).out | .error x => .error x := by
  rw [run_eager]
  cases h : (evalEager rx c l e).out with
  | ok v => rfl
  | error x => exact h

/-- **When the current view has the latest values, `$state.eager(e)` is `e`** (state.eager.no-pending). -/
theorem plain_same (o : Sig → V) : ∀ x : Code V, (x.run true o o).out = (x.plain.run true o o).out
  | .ret _ => rfl
  | .throw _ => rfl
  | .read s k => by simpa [Code.run, Code.plain] using plain_same o (k (o s))
  | .eager e k => by
    have h : (evalEager true o o e).out = e.eval o := by
      unfold evalEager; cases e.eval o <;> simp
    rw [eager_out, Code.plain, bind_out, h]
    cases e.eval o with
    | ok v => exact plain_same o (k v)
    | error _ => rfl

/-- **Outside a reaction, `$state.eager(e)` is `e`** (state.eager.outside-reaction), whatever the latest values are, and
  nothing is recorded: no dependency, and no eager effect. -/
theorem plain_outside (c l : Sig → V) : ∀ x : Code V,
    x.run false c l = ⟨(x.plain.run false c c).out, [], []⟩
  | .ret _ => rfl
  | .throw _ => rfl
  | .read s k => by
    have := plain_outside c l (k (c s))
    simp [Code.run, Code.plain, this]
  | .eager e k => by
    have hb := bind_out false c c (fun v => (k v).plain) e
    rw [Code.plain, hb, run_eager]
    have he : evalEager false c l e = ⟨e.eval c, [], []⟩ := rfl
    rw [he]
    cases e.eval c with
    | ok v => simp only [plain_outside c l (k v), List.append_nil]
    | error _ => rfl

/-- Code without `$state.eager` does not use the latest values, and creates no eager effect. -/
theorem plain_run (c l l' : Sig → V) : ∀ x : Code V, x.Plain → x.run true c l = x.run true c l' ∧ (x.run true c l).effs = []
  | .ret _, _ => ⟨rfl, rfl⟩
  | .throw _, _ => ⟨rfl, rfl⟩
  | .read s k, h => by
    have := plain_run c l l' (k (c s)) (h _)
    simp only [Code.run]
    exact ⟨by rw [this.1], this.2⟩
  | .eager _ _, h => h.elim

/-- **A failed evaluation with the latest values is ignored** (state.eager.failed-read): the code then continues with
  `e` evaluated as an ordinary expression in the current view: its value or exception is the result, and its reads are
  dependencies of the reaction like those of the rest. Only the dependencies of the eager effect remain of the failed
  evaluation. -/
theorem failed_run (c l : Sig → V) (e : Arg V) (k : V → Code V) (x : V) (h : e.eval l = .error x) :
    (Code.eager e k).run true c l =
      { (e.bind k).run true c l with effs := e.reads l :: ((e.bind k).run true c l).effs } := by
  have heffs : ∀ f : Arg V, ((f.bind k).run true c l).effs =
      match f.eval c with | .ok v => ((k v).run true c l).effs | .error _ => [] := by
    intro f
    induction f with
    | ret _ => rfl
    | throw _ => rfl
    | read s f ih => simpa [Arg.bind, Code.run, Arg.eval] using ih (c s)
  have h1 := bind_out true c l k e
  have h2 := bind_reads c l k e
  have h3 := heffs e
  have he : evalEager true c l e = ⟨e.eval c, e.reads c, [e.reads l]⟩ := by simp [evalEager, h]
  have h0 : ∀ r : Rec V, { r with effs := e.reads l :: r.effs } = (⟨r.out, r.deps, e.reads l :: r.effs⟩ : Rec V) := fun _ => rfl
  rw [run_eager, he, h0, h1, h2, h3]
  cases e.eval c with
  | ok v => rfl
  | error y => simp

theorem bind_plain (k : V → Code V) (h : ∀ v, (k v).Plain) : ∀ e : Arg V, (e.bind k).Plain
  | .ret v => h v
  | .throw _ => trivial
  | .read _ f => fun v => bind_plain k h (f v)

theorem known_plain (l : Sig → V) : ∀ x : Code V, (x.known l).Plain
  | .ret _ => trivial
  | .throw _ => trivial
  | .read _ k => fun v => known_plain l (k v)
  | .eager e k => by
    unfold Code.known
    split
    · exact known_plain l _
    · exact bind_plain _ (fun v => known_plain l (k v)) e

/-- **`$state.eager` at any position**: the result and the dependencies of a run are those of the ordinary code `known`, which reads the current
  view only. -/
theorem run_known (c l l' : Sig → V) : ∀ x : Code V,
    (x.run true c l).out = ((x.known l).run true c l').out ∧ (x.run true c l).deps = ((x.known l).run true c l').deps
  | .ret _ => ⟨rfl, rfl⟩
  | .throw _ => ⟨rfl, rfl⟩
  | .read s k => by
    have := run_known c l l' (k (c s))
    simp only [Code.run, Code.known, ite_true]
    exact ⟨this.1, by rw [this.2]⟩
  | .eager e k => by
    cases hl : e.eval l with
    | ok v =>
      have := run_known c l l' (k v)
      have he : evalEager true c l e = ⟨.ok v, [], [e.reads l]⟩ := by simp [evalEager, hl]
      rw [run_eager, he]
      simp only [Code.known, hl, List.nil_append]
      exact this
    | error x =>
      have he : evalEager true c l e = ⟨e.eval c, e.reads c, [e.reads l]⟩ := by simp [evalEager, hl]
      rw [run_eager, he]
      simp only [Code.known, hl]
      rw [bind_out, bind_reads]
      cases e.eval c with
      | ok v => have := run_known c l l' (k v); exact ⟨this.1, congrArg (e.reads c ++ ·) this.2⟩
      | error y => simp

end SvelteAsync.Pkg04State12
