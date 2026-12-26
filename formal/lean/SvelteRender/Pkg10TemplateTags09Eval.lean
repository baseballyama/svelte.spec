/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: laws of the evaluation of the names of a parameter
  (`SvelteRender/Pkg10TemplateTags09.lean`).

  * `evalE_rn`, `walk_rn`, `part_rn`: what an expression, a path and a name read and yield depends only on what
    reading its names reads and yields;
  * `rn_out`: the value of an evaluation is the result `out` of package 09-control-flow-06;
  * `part_dflt`: a pattern with a default value reads as the pattern whose argument has the default value.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags09

namespace SvelteRender.Pkg10TemplateTags09

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers askQ evalE evalL evalPs lookE keyP coerceP getP ownP listP
  restObj dropV propOf iterate nullish truthy toText typeError referenceError noSlot Pat Props Elems Step Late
  out asks binop jsonP collectP)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In Sn Hp St Ops Param paramScope eval envLook Res)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Sequences -/

/-- A sequence of two evaluations (sec-algorithm-completions): the reads of both, unless the first one throws. -/
def rbind {α β : Type} (r : Res Val α) (f : α → Res Val β) : Res Val β := match r with
  | (t, .ok a) => (t ++ (f a).1, (f a).2)
  | (t, .error e) => (t, .error e)

theorem rbind_congr {α β : Type} {r r' : Res Val α} {f g : α → Res Val β} (h : r = r') (hf : ∀ a, f a = g a) :
    rbind r f = rbind r' g := by
  subst h; obtain ⟨t, r | a⟩ := r
  · rfl
  · simp only [rbind, hf a]

theorem rbind_assoc {α β γ : Type} (r : Res Val α) (f : α → Res Val β) (g : β → Res Val γ) :
    rbind (rbind r f) g = rbind r (fun a => rbind (f a) g) := by
  obtain ⟨t, r | a⟩ := r
  · rfl
  · simp only [rbind]
    generalize f a = y
    obtain ⟨s, y | b⟩ := y
    · rfl
    · simp [List.append_assoc]

theorem run_bind {α β : Type} (ρ : String → Res Val Val) (f : α → Rd Val β) : ∀ m : Rd Val α,
    (m.bind f).run ρ = rbind (m.run ρ) (fun a => (f a).run ρ)
  | .ret a => by simp [Rd.bind, Rd.run, rbind]
  | .err e => rfl
  | .read x k => by
    simp only [Rd.bind, Rd.run]
    generalize ρ x = r
    obtain ⟨t, r | v⟩ := r
    · rfl
    · simp only [run_bind ρ f (k v)]
      generalize (k v).run ρ = y
      obtain ⟨s, y | b⟩ := y <;> simp [rbind]

theorem toRd_bind {α β : Type} (l : Late) (f : α → P β) : ∀ m : P α,
    toRd l (Pkg09ControlFlow06.Prog.bind m f) = (toRd l m).bind (fun a => toRd l (f a))
  | .ret _ => rfl
  | .throw _ => rfl
  | .note _ k => toRd_bind l f k
  | .ask q k => by
    cases q with
    | elem => simp only [Pkg09ControlFlow06.Prog.bind, toRd, Rd.bind, toRd_bind l f]
    | glob x =>
      simp only [Pkg09ControlFlow06.Prog.bind, toRd, toRd_bind l f]
      split <;> rfl
    | late x =>
      simp only [Pkg09ControlFlow06.Prog.bind, toRd]
      cases l.answer x with
      | ok v => exact toRd_bind l f (k v)
      | error e => rfl
    | slot => rfl
    | get => rfl
    | own => rfl

theorem rn_bind {α β : Type} (l : Late) (ρ : String → Res Val Val) (m : P α) (f : α → P β) :
    rn l ρ (m >>= f) = rbind (rn l ρ m) (fun a => rn l ρ (f a)) := by
  unfold rn
  rw [Pkg09ControlFlow06.bind_eq, toRd_bind, run_bind]

theorem rn_ret {α : Type} (l : Late) (ρ : String → Res Val Val) (a : α) : rn l ρ (.ret a) = ([], .ok a) := rfl
theorem rn_pure {α : Type} (l : Late) (ρ : String → Res Val Val) (a : α) :
    rn l ρ (pure a : P α) = ([], .ok a) := rfl
theorem rn_throw {α : Type} (l : Late) (ρ : String → Res Val Val) (e : Val) :
    rn l ρ (.throw e : P α) = ([], .error e) := rfl
theorem rbind_ret {α β : Type} (a : α) (f : α → Res Val β) : rbind ([], .ok a) f = f a := by simp [rbind]

theorem rbind_ok {α β : Type} (t : List (Pkg10TemplateTags06.Sg Val)) (a : α) (f : α → Res Val β) :
    rbind (t, .ok a) f = (t ++ (f a).1, (f a).2) := rfl

theorem rn_elem (l : Late) (ρ : String → Res Val Val) : rn l ρ (askQ .elem) = ρ "" := by
  simp only [rn, askQ, toRd, Rd.run]
  generalize ρ "" = r
  obtain ⟨t, r | v⟩ := r <;> simp

theorem rn_glob (l : Late) (ρ : String → Res Val Val) (x : String) :
    rn l ρ (askQ (.glob x)) = if x = "" then ([], .error referenceError) else ρ x := by
  simp only [rn, askQ, toRd]
  split
  · rfl
  · simp only [Rd.run]
    generalize ρ x = r
    obtain ⟨t, r | v⟩ := r <;> simp

theorem rn_late (l : Late) (ρ : String → Res Val Val) (x : String) :
    rn l ρ (askQ (.late x)) = ([], l.answer x) := by
  simp only [rn, askQ, toRd]
  cases l.answer x <;> rfl

/-! ## Evaluations with the same answers -/

section same
variable {l l' : Late} {ρ ρ' : String → Res Val Val}

theorem getP_rn (v : Val) (k : PKey) : rn l ρ (getP v k) = rn l' ρ' (getP v k) := by cases v <;> rfl
theorem ownP_rn (v : Val) : rn l ρ (ownP v) = rn l' ρ' (ownP v) := by cases v <;> rfl
theorem coerceP_rn (v : Val) : rn l ρ (coerceP v) = rn l' ρ' (coerceP v) := by
  unfold coerceP; split <;> rfl
theorem listP_rn (v : Val) : rn l ρ (listP v) = rn l' ρ' (listP v) := by
  simp only [listP, rn_bind]
  refine rbind_congr (ownP_rn v) fun c => ?_
  cases iterate c <;> rfl
theorem binop_rn (op : String) (a b : Val) : rn l ρ (binop op a b) = rn l' ρ' (binop op a b) := by
  unfold binop
  repeat' split
  all_goals rfl
theorem collectP_rn {α : Type} (f : α → P (Option String)) (hf : ∀ a, rn l ρ (f a) = rn l' ρ' (f a)) :
    ∀ xs, rn l ρ (collectP f xs) = rn l' ρ' (collectP f xs)
  | [] => rfl
  | a :: xs => by
    simp only [collectP, rn_bind, rn_pure]
    exact rbind_congr (hf a) fun s => rbind_congr (collectP_rn f hf xs) fun _ => rfl
theorem jsonP_rn : ∀ n v, rn l ρ (jsonP n v) = rn l' ρ' (jsonP n v)
  | 0, _ => rfl
  | n + 1, v => by
    simp only [jsonP, rn_bind]
    refine rbind_congr (ownP_rn v) fun c => ?_
    cases c <;> simp only [rn_pure, rn_bind]
    · refine rbind_congr (collectP_rn _ (fun e => ?_) _) fun _ => rfl
      simp only [rn_bind, rn_pure]
      exact rbind_congr (jsonP_rn n e.2) fun _ => rfl
    · refine rbind_congr (collectP_rn _ (fun e => ?_) _) fun _ => rfl
      simp only [rn_bind, rn_pure]
      exact rbind_congr (jsonP_rn n e) fun _ => rfl

section expr
variable {look look' : String → P Val} (hl : ∀ x, rn l ρ (look x) = rn l' ρ' (look' x))
include hl

mutual
/-- What an expression reads and yields depends only on what reading its names reads and yields
    (sec-algorithm-runtime-semantics). -/
theorem evalE_rn : ∀ e : TE, rn l ρ (evalE look e) = rn l' ρ' (evalE look' e)
  | .lit v => rfl
  | .var x => by simp only [evalE]; exact hl x
  | .arr es => by
    simp only [evalE, rn_bind, rn_pure]
    exact rbind_congr (evalL_rn es) fun _ => rfl
  | .obj kvs => by
    simp only [evalE, rn_bind, rn_pure]
    exact rbind_congr (evalPs_rn kvs) fun _ => rfl
  | .mem e k opt => by
    simp only [evalE, rn_bind]
    refine rbind_congr (evalE_rn e) fun v => ?_
    split
    · rfl
    · exact getP_rn v _
  | .idx e i => by
    simp only [evalE, rn_bind]
    exact rbind_congr (evalE_rn e) fun v => rbind_congr (evalE_rn i) fun k => getP_rn v _
  | .un op e => by
    simp only [evalE, rn_bind]
    refine rbind_congr (evalE_rn e) fun v => ?_
    split
    · rfl
    · split <;> rfl
  | .bin op a b => by
    simp only [evalE, rn_bind]
    refine rbind_congr (evalE_rn a) fun x => ?_
    split
    · split
      · exact evalE_rn b
      · rfl
    · split
      · split
        · rfl
        · exact evalE_rn b
      · split
        · split
          · exact evalE_rn b
          · rfl
        · simp only [rn_bind]
          exact rbind_congr (evalE_rn b) fun y => binop_rn op x y
  | .cond c a b => by
    simp only [evalE, rn_bind]
    refine rbind_congr (evalE_rn c) fun x => ?_
    split
    · exact evalE_rn a
    · exact evalE_rn b
  | .call f args => by
    simp only [evalE, rn_bind]
    refine rbind_congr (evalL_rn args) fun vs => ?_
    split
    · simp only [rn_bind, rn_pure]
      exact rbind_congr (jsonP_rn _ _) fun _ => rfl
    · rfl
theorem evalL_rn : ∀ es : List TE, rn l ρ (evalL look es) = rn l' ρ' (evalL look' es)
  | [] => rfl
  | e :: es => by
    simp only [evalL, rn_bind, rn_pure]
    exact rbind_congr (evalE_rn e) fun v => rbind_congr (evalL_rn es) fun vs => rfl
theorem evalPs_rn : ∀ es : List (String × TE), rn l ρ (evalPs look es) = rn l' ρ' (evalPs look' es)
  | [] => rfl
  | (k, e) :: es => by
    simp only [evalPs, rn_bind, rn_pure]
    exact rbind_congr (evalE_rn e) fun v => rbind_congr (evalPs_rn es) fun vs => rfl
end

theorem keyP_rn (k : Pkg09ControlFlow06.Key) : rn l ρ (keyP look k) = rn l' ρ' (keyP look' k) := by
  cases k with
  | lit k => rfl
  | comp e =>
    simp only [keyP, rn_bind, rn_pure]
    exact rbind_congr (evalE_rn hl e) fun _ => rfl
end expr

variable {look look' : Nat → String → P Val} (hl : ∀ n x, rn l ρ (look n x) = rn l' ρ' (look' n x))
include hl

theorem keysP_rn : ∀ ks, rn l ρ (keysP look ks) = rn l' ρ' (keysP look' ks)
  | [] => rfl
  | (n, k) :: ks => by
    simp only [keysP, rn_bind, rn_pure]
    exact rbind_congr (keyP_rn (hl n) k) fun _ => rbind_congr (keysP_rn ks) fun _ => rfl

theorem stepP_rn (s : Step) (v : Val) : rn l ρ (stepP look s v) = rn l' ρ' (stepP look' s v) := by
  cases s with
  | prop n k =>
    simp only [stepP, rn_bind]
    exact rbind_congr (coerceP_rn v) fun o => rbind_congr (keyP_rn (hl n) k) fun k' => getP_rn o k'
  | rest ks =>
    simp only [stepP, rn_bind, rn_pure]
    exact rbind_congr (coerceP_rn v) fun o => rbind_congr (keysP_rn hl ks) fun _ =>
      rbind_congr (ownP_rn o) fun _ => rfl
  | elem i => simp only [stepP, rn_bind, rn_pure]; exact rbind_congr (listP_rn v) fun _ => rfl
  | elems i => simp only [stepP, rn_bind, rn_pure]; exact rbind_congr (listP_rn v) fun _ => rfl
  | dflt n e => cases v <;> first | exact evalE_rn (hl n) e | rfl

/-- What a path reads and yields depends only on what the names in its expressions read and yield. -/
theorem walk_rn : ∀ (π : List Step) (v : Val), rn l ρ (walk look π v) = rn l' ρ' (walk look' π v)
  | [], _ => rfl
  | s :: π, v => by
    simp only [walk, rn_bind]
    exact rbind_congr (stepP_rn hl s v) fun w => walk_rn π w
end same

/-! ## The names of a pattern -/

/-- How the expressions of the name number `j` read a name after `n` declared names. -/
def lookP (paths : List (String × List Step)) (all : List String) (j n : Nat) (x : String) : P Val :=
  match (paths.take n).findIdx? (fun q => q.1 == x) with
  | some i => if i < j then part paths all i else .throw noSlot
  | none => freeQ all x

theorem part_eq {paths : List (String × List Step)} {all : List String} {j : Nat} {x : String}
    {π : List Step} (h : paths[j]? = some (x, π)) :
    part paths all j = askQ .elem >>= walk (lookP paths all j) π := by
  rw [part]; simp only [h]; rfl

theorem part_none {paths : List (String × List Step)} {all : List String} {j : Nat} (h : paths[j]? = none) :
    part paths all j = .throw noSlot := by rw [part]; simp only [h]

theorem freeQ_lookE (all : List String) (x : String) : freeQ all x = lookE all [] x := rfl

theorem freeQ_rn {l : Late} {ρ ρ' : String → Res Val Val} {all : List String}
    (h : ∀ x, x ∉ all → x ≠ "" → ρ x = ρ' x) (x : String) : rn l ρ (freeQ all x) = rn l ρ' (freeQ all x) := by
  unfold freeQ
  split
  · rw [rn_late, rn_late]
  · rename_i hx
    rw [rn_glob, rn_glob]
    split
    · rfl
    · rename_i h0; exact h x (by simpa using hx) h0

/-- What a name of a pattern reads and yields depends only on the argument and on the names of the scope that
    the pattern and the later parameters do not declare. -/
theorem part_rn {l : Late} {ρ ρ' : String → Res Val Val} {all : List String} (h0 : ρ "" = ρ' "")
    (h : ∀ x, x ∉ all → x ≠ "" → ρ x = ρ' x) (paths : List (String × List Step)) (j : Nat) :
    rn l ρ (part paths all j) = rn l ρ' (part paths all j) := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    cases hp : paths[j]? with
    | none => rw [part_none hp]; rfl
    | some q =>
      rw [part_eq hp, rn_bind, rn_bind, rn_elem, rn_elem]
      refine rbind_congr h0 fun v => walk_rn (fun n x => ?_) _ v
      unfold lookP
      split
      · split
        · exact ih _ (by assumption)
        · rfl
      · exact freeQ_rn h x

/-- The value of the argument, or the default value `d` when it is undefined, with what both read
    (snippet.params.defaults). -/
def orDefault (arg d : Res Val Val) : Res Val Val := match arg with
  | (t, .ok .undef) => (t ++ d.1, d.2)
  | r => r

theorem orDefault_undef (t : List (Pkg10TemplateTags06.Sg Val)) (d : Res Val Val) :
    orDefault (t, .ok .undef) d = (t ++ d.1, d.2) := rfl
theorem orDefault_ok {t : List (Pkg10TemplateTags06.Sg Val)} {v : Val} (h : v ≠ .undef) (d : Res Val Val) :
    orDefault (t, .ok v) d = (t, .ok v) := by cases v <;> first | rfl | exact absurd rfl h
theorem orDefault_error (t : List (Pkg10TemplateTags06.Sg Val)) (e : Val) (d : Res Val Val) :
    orDefault (t, .error e) d = (t, .error e) := rfl

/-- A pattern with the default value `e` reads as the pattern whose argument is replaced by the default value when
    it is undefined. -/
theorem part_dflt {l : Late} {ρ ρ' : String → Res Val Val} {all : List String} {e : TE}
    (h0 : ρ' "" = orDefault (ρ "") (rn l ρ (evalE (freeQ all) e))) (h : ∀ x, x ≠ "" → ρ x = ρ' x)
    (paths : List (String × List Step)) (j : Nat) :
    rn l ρ (part (paths.map fun q => (q.1, .dflt 0 e :: q.2)) all j) = rn l ρ' (part paths all j) := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    cases hp : paths[j]? with
    | none => rw [part_none hp, part_none (by simp [hp])]; rfl
    | some q =>
      obtain ⟨x, π⟩ := q
      have hl : ∀ n y, rn l ρ (lookP (paths.map fun q => (q.1, .dflt 0 e :: q.2)) all j n y) =
          rn l ρ' (lookP paths all j n y) := by
        intro n y
        unfold lookP
        have hf : ((paths.map fun q => (q.1, Step.dflt 0 e :: q.2)).take n).findIdx? (fun q => q.1 == y) =
            (paths.take n).findIdx? (fun q => q.1 == y) := by
          rw [← List.map_take, List.findIdx?_map]; rfl
        rw [hf]
        split
        · split
          · exact ih _ (by assumption)
          · rfl
        · exact freeQ_rn (fun x _ h1 => h x h1) y
      rw [part_eq (x := x) (π := .dflt 0 e :: π) (by simp [hp]), part_eq hp, rn_bind, rn_bind, rn_elem,
        rn_elem, h0]
      generalize ρ "" = r
      obtain ⟨t, r | v⟩ := r
      · rfl
      · simp only [walk]
        rw [rbind_ok, rn_bind]
        by_cases hv : v = .undef
        · subst hv
          rw [orDefault_undef]
          simp only [stepP]
          have : (lookP (paths.map fun q => (q.1, Step.dflt 0 e :: q.2)) all j 0) = freeQ all := by
            funext y; simp [lookP]
          rw [this]
          generalize rn l ρ (evalE (freeQ all) e) = d
          obtain ⟨s, d | d⟩ := d
          · simp [rbind]
          · simp [rbind, walk_rn hl π d]
        · rw [orDefault_ok hv, rbind_ok]
          have : ∀ look, stepP look (.dflt 0 e) v = .ret v := by
            intro look; cases v <;> first | rfl | exact absurd rfl hv
          rw [this, rn_ret, rbind_ret, walk_rn hl π v]

/-! ## Values -/

/-- The answers of package 09-control-flow-06 that the machine gives. -/
def ans (l : Late) (ρ : String → Res Val Val) : Answers
  | .elem => (ρ "").2
  | .slot _ => .error noSlot
  | .late x => l.answer x
  | .glob x => if x = "" then .error referenceError else (ρ x).2
  | .get _ _ => .error (.err "unsupported object")
  | .own _ => .error (.err "unsupported object")

/-- The value or the exception of an evaluation. -/
theorem rn_out {α : Type} (l : Late) (ρ : String → Res Val Val) : ∀ m : P α,
    (rn l ρ m).2 = out (ans l ρ) m
  | .ret _ => rfl
  | .throw _ => rfl
  | .note _ k => rn_out l ρ k
  | .ask q k => by
    cases q with
    | elem =>
      simp only [rn, toRd, Rd.run, out, ans]
      generalize ρ "" = r
      obtain ⟨t, r | v⟩ := r
      · rfl
      · exact rn_out l ρ (k v)
    | glob x =>
      simp only [rn, toRd, out, ans]
      split
      · rfl
      · simp only [Rd.run]
        generalize ρ x = r
        obtain ⟨t, r | v⟩ := r
        · rfl
        · exact rn_out l ρ (k v)
    | late x =>
      simp only [rn, toRd, out, ans]
      cases l.answer x with
      | ok v => exact rn_out l ρ (k v)
      | error e => rfl
    | slot => rfl
    | get => rfl
    | own => rfl

end SvelteRender.Pkg10TemplateTags09
