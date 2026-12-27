/-
  Annex D.1, package 04-state-11: what a completed Clone has done (sec-snapshot-clone).

  * `Run`: an operation completes, from a memory and values of the sources, with a value, the operations on sources that it performed, and the memory and the values after it.
  * `Op`, `Goes`: the operations by which Clone looks at the values that it copies ([[Get]], [[HasProperty]], the keys, the content of a Map, Set or Date, `toJSON`, structured cloning), and any sequence
    of them. `Did W m a`: during the run `W`, the operation `m` was performed and gave `a`.
  * `Img W x c`: the value `x`, met during `W`, has the copy `c`. `Entry W x c`: the entry `x → c` of `cloned`, with the description of the copy. `Under W x z`: the snapshot meets `z` below `x`. `Lost W x`: structured cloning of `x` threw.
  * `clone_post`: for every value, every memory and every program, whatever its functions do: a completed Clone returns the image of its argument, every new entry of `cloned` is described, and every new
    value of `uncloned` was met below the argument and could not be cloned. Nothing is assumed of the environment.

  Clause references: sec-snapshot-clone.
-/
import SvelteReactivity.Pkg04State11
import SvelteReactivity.Pkg04State06Unsafe

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false

variable {P : Type}

/-! ### Runs -/

/-- A memory, and the values that the machine holds for the sources. -/
structure Cf (P : Type) where
  h : H P
  σ : Nat → SV P

/-- The operations on sources that a run performs, in order. -/
abbrev Acts (P : Type) : Type := List (Prg.Act (SV P))

variable [DecidableEq P]

/-- The operation `m` completes from `s` with the value `a`: it performs `B` on the sources and leaves `s'`. -/
def Run (eq : Nat → SV P → SV P → Bool) {α : Type} (m : M P α) (s : Cf P) (a : α) (B : Acts P) (s' : Cf P) : Prop :=
  (m s.h).exec eq s.σ = (.ok a s'.h, B, s'.σ)

section run
variable {eq : Nat → SV P → SV P → Bool} {α β : Type} {m : M P α} {f : α → M P β} {s s' : Cf P} {a : α} {b : β} {B : Acts P}

theorem Run.congr {m' : M P α} (h : m s.h = m' s.h) (r : Run eq m s a B s') : Run eq m' s a B s' := by unfold Run at r ⊢; rw [← h]; exact r

theorem Run.bind (r : Run eq (M.bind m f) s b B s') : ∃ a B1 s1 B2, Run eq m s a B1 s1 ∧ Run eq (f a) s1 b B2 s' ∧ B = B1 ++ B2 := by
  unfold Run M.bind at r
  rw [Prg.exec_bind] at r
  generalize hq : (m s.h).exec eq s.σ = q at r
  obtain ⟨res, B1, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec] at r
  | ok a h1 =>
    refine ⟨a, B1, ⟨h1, σ1⟩, ((f a h1).exec eq σ1).2.1, hq, ?_, ?_⟩
    · have := congrArg Prod.fst r
      have h2 := congrArg (fun x => x.2.2) r
      exact Prod.ext this (Prod.ext rfl h2)
    · exact (congrArg (fun x => x.2.1) r).symm

theorem Run.ret {a' : α} (r : Run eq (M.pure a) s a' B s') : a' = a ∧ B = [] ∧ s' = s := by
  unfold Run M.pure at r
  simp only [Prg.exec, Prod.mk.injEq, Res.ok.injEq] at r
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := r
  exact ⟨h1.symm, h3.symm, by cases s; cases s'; simp_all⟩

theorem Run.then {B2 : Acts P} {s1 : Cf P} {B1 : Acts P} (r1 : Run eq m s a B1 s1) (r2 : Run eq (f a) s1 b B2 s') : Run eq (M.bind m f) s b (B1 ++ B2) s' := by
  unfold Run at r1 r2 ⊢
  rw [Pkg04State06.bind_ok r1, r2]

theorem Run.unique {a' : α} {B' : Acts P} {s1 : Cf P} (r : Run eq m s a B s') (r' : Run eq m s a' B' s1) : a = a' ∧ B = B' ∧ s' = s1 := by
  unfold Run at r r'
  rw [r] at r'
  simp only [Prod.mk.injEq, Res.ok.injEq] at r'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := r'
  exact ⟨h1, h3, by cases s1; cases s'; simp_all⟩
end run

/-! ### What Clone does with the values -/

variable (C : Ctx P) {eq : Nat → SV P → SV P → Bool}

/-- The operations by which Clone looks at the values that it copies. -/
inductive Op : {α : Type} → M P α → Prop
  | get (v : XJ P) (k : PKey) : Op (vGet C.E v k)
  | has (v : XJ P) (k : PKey) : Op (vHas C.E v k)
  | keys (v : XJ P) : Op (vKeys C.E v)
  | map (v : XJ P) : Op (newMap C v)
  | set (v : XJ P) : Op (newSet C v)
  | date (v : XJ P) : Op (newDate C v)
  | gt (v : XJ P) : Op (noDate C v)
  | dval (v : XJ P) : Op (dateValue C v)
  | len (arr : Bool) (v : XJ P) : Op (lenOf C arr v)
  | json (v : XJ P) : Op (jsonOf C v)
  | structured (base fuel : Nat) (v : XJ P) : Op (structured C base fuel v)

/-- Any such operations, one after the other, lead from `s` to `s'` and perform `A` on the sources. -/
inductive Goes (eq : Nat → SV P → SV P → Bool) : Cf P → Acts P → Cf P → Prop
  | refl (s : Cf P) : Goes eq s [] s
  | step {α : Type} {m : M P α} {s s1 s2 : Cf P} {a : α} {B A : Acts P} : Op C m → Run eq m s a B s1 → Goes eq s1 A s2 → Goes eq s (B ++ A) s2

variable {C}

theorem Goes.one {α : Type} {m : M P α} {s s1 : Cf P} {a : α} {B : Acts P} (o : Op C m) (r : Run eq m s a B s1) : Goes C eq s B s1 := by
  have := Goes.step o r (.refl s1); rwa [List.append_nil] at this

theorem Goes.trans {s s1 s2 : Cf P} {A B : Acts P} (g : Goes C eq s A s1) (g' : Goes C eq s1 B s2) : Goes C eq s (A ++ B) s2 := by
  induction g with
  | refl s => exact g'
  | step o r _ ih => rw [List.append_assoc]; exact .step o r (ih g')

/-- A completed Clone of a program: its argument, where it starts, what it does, where it ends, and `cloned`, the copies and `uncloned` at the end. -/
structure Whole (P : Type) where
  v : XJ P
  s0 : Cf P
  A : Acts P
  s1 : Cf P
  st : CSt P

variable (C) (eq)

/-- During the run, the operation `m` was performed and gave `a`. -/
def Did (W : Whole P) {α : Type} (m : M P α) (a : α) : Prop :=
  ∃ s A0 B A1 s', Goes C eq W.s0 A0 s ∧ Run eq m s a B s' ∧ Goes C eq s' A1 W.s1 ∧ W.A = A0 ++ (B ++ A1)

/-- Before `s` there was a moment of the run at which `x` was a value whose class was decided: the number `x` refers to an object. -/
def Past (W : Whole P) (s : Cf P) (x : XJ P) : Prop := ∃ s0 B0 B1, Goes C eq W.s0 B0 s0 ∧ Goes C eq s0 B1 s ∧ cls C s0.h x ≠ .void

/-- During the run, after the class of `x` was decided, the operation `m` was performed and gave `a`. -/
def Rd (W : Whole P) (x : XJ P) {α : Type} (m : M P α) (a : α) : Prop :=
  ∃ s A0 B A1 s', Goes C eq W.s0 A0 s ∧ Run eq m s a B s' ∧ Goes C eq s' A1 W.s1 ∧ W.A = A0 ++ (B ++ A1) ∧ Past C eq W s x

variable {C} {eq} in
theorem Rd.did {W : Whole P} {x : XJ P} {α : Type} {m : M P α} {a : α} (h : Rd C eq W x m a) : Did C eq W m a := by
  obtain ⟨s, A0, B, A1, s', h1, h2, h3, h4, _⟩ := h; exact ⟨s, A0, B, A1, s', h1, h2, h3, h4⟩

/-- At some moment of the run, `Q` holds of the memory. -/
def During (W : Whole P) (Q : H P → Prop) : Prop := ∃ s A0 A1, Goes C eq W.s0 A0 s ∧ Goes C eq s A1 W.s1 ∧ Q s.h

/-- At some moment of the run, the step `k` of Clone applies to `x`. -/
abbrev Is (W : Whole P) (x : XJ P) (k : Cls) : Prop := During C eq W (fun h => cls C h x = k)

/-- The step 1.g or a later step of Clone applies to `x`, and then step 2 finds that `x` is an EventTarget (`b`), or that it is not. -/
def Evt (W : Whole P) (x : XJ P) (b : Bool) : Prop :=
  ∃ s A0 A1 s' A2, Goes C eq W.s0 A0 s ∧ Goes C eq s A1 s' ∧ Goes C eq s' A2 W.s1 ∧ cls C s.h x = .rest ∧ instOf C s'.h C.S.evtP x = b

/-- The nodes `l` are among the copies, from the number `b` on. -/
def Block (ns : List (Nd P)) (b : Nat) (l : List (Nd P)) : Prop := ∀ (j : Nat) nd, l[j]? = some nd → ns[b + j]? = some nd

/-- **`c` is the copy of the value `x`** that Clone meets during the run (sec-snapshot-clone): the entry of `cloned` (step 1.a); a new Map, Set or Date with the content of `x` (1.b, 1.c, 1.f); the structured clone of an object with %Date.prototype% on its prototype chain that is no Date (1.f); the copy of
  what `toJSON()` returned (1.g); `x` itself for an EventTarget (2); the structured clone of `x` (3); or `x` itself if structured cloning throws (4), and then `x` is in `uncloned`. -/
inductive Img (W : Whole P) : XJ P → CV P → Prop
  | entry {x : XJ P} {c : CV P} : isObj x = true → seen W.st.cl x = some c → Img W x c
  | map {x : XJ P} {l : List (XJ P × XJ P)} {j : Nat} : Is C eq W x .map → Did C eq W (newMap C x) l → W.st.ns[j]? = some (.map (l.map (fun e => (.val e.1, .val e.2)))) → Img W x (.node j)
  | set {x : XJ P} {l : List (XJ P)} {j : Nat} : Is C eq W x .set → Did C eq W (newSet C x) l → W.st.ns[j]? = some (.set (l.map .val)) → Img W x (.node j)
  | date {x t : XJ P} {j : Nat} : Is C eq W x .date → Did C eq W (newDate C x) t → W.st.ns[j]? = some (.date t) → Img W x (.node j)
  | nodate {x : XJ P} {c : CV P} {b n : Nat} {l : List (Nd P)} : Is C eq W x .nodate → Did C eq W (noDate C x) () → Did C eq W (structured C b n x) (some (c, l)) → Block W.st.ns b l → Img W x c
  | json {x r : XJ P} {c : CV P} : Is C eq W x .rest → Did C eq W (jsonOf C x) (some r) → Img W r c → Img W x c
  | target {x : XJ P} : Is C eq W x .rest → Did C eq W (jsonOf C x) none → Evt C eq W x true → Img W x (.val x)
  | cloned {x : XJ P} {c : CV P} {b n : Nat} {l : List (Nd P)} : Is C eq W x .rest → Did C eq W (jsonOf C x) none → Evt C eq W x false →
      Did C eq W (structured C b n x) (some (c, l)) → Block W.st.ns b l → Img W x c
  | kept {x : XJ P} {b n : Nat} : Is C eq W x .rest → Did C eq W (jsonOf C x) none → Evt C eq W x false →
      Did C eq W (structured C b n x) none → x ∈ W.st.unc → Img W x (.val x)

/-- The copies of the elements of `x` at the indices of a list: an index that `x` does not have gives no property. -/
inductive Elems (W : Whole P) (x : XJ P) : List Nat → List (PKey × CV P) → Prop
  | nil : Elems W x [] []
  | hole {n : Nat} {ns : List Nat} {ps : List (PKey × CV P)} : Rd C eq W x (vHas C.E x (.idx n)) false → Elems W x ns ps → Elems W x (n :: ns) ps
  | elem {n : Nat} {ns : List Nat} {ps : List (PKey × CV P)} {y : XJ P} {c : CV P} : Rd C eq W x (vHas C.E x (.idx n)) true → Rd C eq W x (vGet C.E x (.idx n)) y → Img C eq W y c →
      Elems W x ns ps → Elems W x (n :: ns) ((.idx n, c) :: ps)

/-- The copies of the values of the properties `ks` of `x`, one for each key. -/
inductive Props (W : Whole P) (x : XJ P) : List PKey → List (PKey × CV P) → Prop
  | nil : Props W x [] []
  | cons {k : PKey} {ks : List PKey} {ps : List (PKey × CV P)} {y : XJ P} {c : CV P} : Rd C eq W x (vGet C.E x k) y → Img C eq W y c → Props W x ks ps → Props W x (k :: ks) ((k, c) :: ps)

/-- **An entry of `cloned`**, with what the copy is: that of an array (step 1.d) or of a plain object (1.e), or the entry of an object whose `toJSON()` returned such an array or object. -/
inductive Entry (W : Whole P) : XJ P → CV P → Prop
  | array {x l : XJ P} {j : Nat} {ps : List (PKey × CV P)} : isObj x = true → Is C eq W x .array → Rd C eq W x (vGet C.E x PKey.length) l → W.st.ns[j]? = some (.ord true ps (lenJ C.E l)) →
      Elems C eq W x (List.range (lenJ C.E l)) ps → Entry W x (.node j)
  | plain {x : XJ P} {j : Nat} {ks : List PKey} {ps : List (PKey × CV P)} : isObj x = true → Is C eq W x .plain → Rd C eq W x (vKeys C.E x) ks → W.st.ns[j]? = some (.ord false ps 0) →
      Props C eq W x ks ps → Entry W x (.node j)
  | orig {x r : XJ P} {c : CV P} : isObj x = true → Is C eq W x .rest → Did C eq W (jsonOf C x) (some r) → isObj r = true → Is C eq W r .array ∨ Is C eq W r .plain → seen W.st.cl r = some c → Entry W x c

/-- `z` is met by the snapshot when it copies `x`: it is `x`, or it is met at the value of a property of the array or plain object `x` that became a property of the copy, or at what `x.toJSON()` returned. -/
inductive Under (W : Whole P) : XJ P → XJ P → Prop
  | refl (x : XJ P) : Under W x x
  | prop {x y z : XJ P} {k : PKey} {c : CV P} {j len : Nat} {arr : Bool} {ps : List (PKey × CV P)} : seen W.st.cl x = some (.node j) → W.st.ns[j]? = some (.ord arr ps len) → (k, c) ∈ ps →
      Rd C eq W x (vGet C.E x k) y → Img C eq W y c → Under W y z → Under W x z
  | json {x r z : XJ P} {c : CV P} : Is C eq W x .rest → Did C eq W (jsonOf C x) (some r) → Img C eq W r c → Under W r z → Under W x z

/-- Structured cloning of `x` threw (step 4), and `x` is kept. -/
def Lost (W : Whole P) (x : XJ P) : Prop :=
  Is C eq W x .rest ∧ Did C eq W (jsonOf C x) none ∧ Evt C eq W x false ∧ ∃ b n, Did C eq W (structured C b n x) none

variable {C} {eq}

/-! ### What the state of Clone keeps -/

/-- A completed Clone adds entries, copies and uncloned values, and changes none. -/
structure Keep (st st' : CSt P) : Prop where
  cl : ∀ x c, seen st.cl x = some c → seen st'.cl x = some c
  ns : ∀ (j : Nat) nd, st.ns[j]? = some nd → st'.ns[j]? = some nd
  unc : ∀ x, x ∈ st.unc → x ∈ st'.unc

/-- The same, except for the copies `O`, whose properties are still being copied. -/
structure Fut (O : Nat → Prop) (st st' : CSt P) : Prop where
  cl : ∀ x c, seen st.cl x = some c → seen st'.cl x = some c
  ns : ∀ (j : Nat) nd, ¬ O j → st.ns[j]? = some nd → st'.ns[j]? = some nd
  unc : ∀ x, x ∈ st.unc → x ∈ st'.unc

theorem Keep.refl (st : CSt P) : Keep st st := ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
theorem Keep.trans {a b c : CSt P} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  ⟨fun x d h => h2.cl x d (h1.cl x d h), fun j nd h => h2.ns j nd (h1.ns j nd h), fun x h => h2.unc x (h1.unc x h)⟩
theorem Keep.fut {O : Nat → Prop} {a b c : CSt P} (h1 : Keep a b) (h2 : Fut O b c) : Fut O a c :=
  ⟨fun x d h => h2.cl x d (h1.cl x d h), fun j nd hn h => h2.ns j nd hn (h1.ns j nd h), fun x h => h2.unc x (h1.unc x h)⟩
theorem Fut.refl (O : Nat → Prop) (a : CSt P) : Fut O a a := ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ h => h⟩

theorem some_lt {α : Type} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) : j < l.length := by
  rcases Nat.lt_or_ge j l.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem Keep.len {st st' : CSt P} (k : Keep st st') : st.ns.length ≤ st'.ns.length := by
  rcases Nat.lt_or_ge st'.ns.length st.ns.length with h | h
  · have := some_lt (k.ns _ _ (List.getElem?_eq_getElem h)); exact absurd this (Nat.lt_irrefl _)
  · exact h

theorem getElem?_app {α : Type} (l l' : List α) {j : Nat} {a : α} (h : l[j]? = some a) : (l ++ l')[j]? = some a := by
  rw [List.getElem?_append_left (some_lt h)]; exact h

theorem Keep.append (st : CSt P) (l : List (Nd P)) : Keep st { st with ns := st.ns ++ l } := ⟨fun _ _ h => h, fun _ _ h => getElem?_app _ _ h, fun _ h => h⟩

theorem seen_cons (a : XJ P) (c : CV P) (l : List (XJ P × CV P)) (x : XJ P) : seen ((a, c) :: l) x = if a = x then some c else seen l x := rfl

/-- What a part of Clone from `st` to `st'` adds: described entries of `cloned`, and values of `U` whose structured cloning threw. -/
structure New (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (U : XJ P → Prop) (st st' : CSt P) : Prop where
  cl : ∀ x c, seen st'.cl x = some c → seen st.cl x = some c ∨ Entry C eq W x c
  unc : ∀ x, x ∈ st'.unc → x ∈ st.unc ∨ (U x ∧ Lost C eq W x)

theorem New.refl (W : Whole P) (U : XJ P → Prop) (st : CSt P) : New C eq W U st st := ⟨fun _ _ h => .inl h, fun _ h => .inl h⟩
theorem New.weaken {W : Whole P} {U V : XJ P → Prop} {a b : CSt P} (h : New C eq W U a b) (i : ∀ x, U x → V x) : New C eq W V a b :=
  ⟨h.cl, fun x hx => (h.unc x hx).imp id (fun q => ⟨i x q.1, q.2⟩)⟩
theorem New.trans {W : Whole P} {U : XJ P → Prop} {a b c : CSt P} (h1 : New C eq W U a b) (h2 : New C eq W U b c) : New C eq W U a c :=
  ⟨fun x d h => (h2.cl x d h).elim (h1.cl x d) .inr, fun x h => (h2.unc x h).elim (h1.unc x) .inr⟩

/-- The part `B` from `s` to `s'` of the run `W`. -/
structure Part (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (s : Cf P) (B : Acts P) (s' : Cf P) : Prop where
  ex : ∃ A0 A1, Goes C eq W.s0 A0 s ∧ Goes C eq s' A1 W.s1 ∧ W.A = A0 ++ (B ++ A1)

theorem Part.did {W : Whole P} {α : Type} {m : M P α} {s s' : Cf P} {a : α} {B : Acts P} (p : Part C eq W s B s') (r : Run eq m s a B s') : Did C eq W m a := by
  obtain ⟨A0, A1, g0, g1, e⟩ := p.ex
  exact ⟨s, A0, B, A1, s', g0, r, g1, e⟩

theorem Part.rd {W : Whole P} {α : Type} {m : M P α} {s s' : Cf P} {a : α} {B : Acts P} (p : Part C eq W s B s') (r : Run eq m s a B s') {x : XJ P} (h : Past C eq W s x) : Rd C eq W x m a := by
  obtain ⟨A0, A1, g0, g1, e⟩ := p.ex
  exact ⟨s, A0, B, A1, s', g0, r, g1, e, h⟩

theorem Past.step {W : Whole P} {s s' : Cf P} {x : XJ P} {B : Acts P} (h : Past C eq W s x) (g : Goes C eq s B s') : Past C eq W s' x := by
  obtain ⟨s0, B0, B1, g0, g1, hc⟩ := h; exact ⟨s0, B0, B1 ++ B, g0, g1.trans g, hc⟩

theorem Part.past {W : Whole P} {s s' : Cf P} {B : Acts P} (p : Part C eq W s B s') {x : XJ P} (hc : cls C s.h x ≠ .void) : Past C eq W s x := by
  obtain ⟨A0, _, g0, _, _⟩ := p.ex; exact ⟨s, A0, [], g0, .refl s, hc⟩

theorem Part.left {W : Whole P} {s s1 s' : Cf P} {B1 B2 : Acts P} (p : Part C eq W s (B1 ++ B2) s') (g : Goes C eq s1 B2 s') : Part C eq W s B1 s1 := by
  obtain ⟨A0, A1, g0, g1, e⟩ := p.ex
  exact ⟨A0, B2 ++ A1, g0, g.trans g1, by rw [e]; simp only [List.append_assoc]⟩

theorem Part.right {W : Whole P} {s s1 s' : Cf P} {B1 B2 : Acts P} (p : Part C eq W s (B1 ++ B2) s') (g : Goes C eq s B1 s1) : Part C eq W s1 B2 s' := by
  obtain ⟨A0, A1, g0, g1, e⟩ := p.ex
  exact ⟨A0 ++ B1, A1, g0.trans g, g1, by rw [e]; simp only [List.append_assoc]⟩

theorem Part.start {W : Whole P} {s s' : Cf P} {B : Acts P} (p : Part C eq W s B s') (g : Goes C eq s B s') {Q : H P → Prop} (q : Q s.h) : During C eq W Q := by
  obtain ⟨A0, A1, g0, g1, _⟩ := p.ex
  exact ⟨s, A0, B ++ A1, g0, g.trans g1, q⟩

/-! ### The loops and Clone -/

/-- What is proved of Clone at a depth. `orig` is a value whose `toJSON()` returned `v`. -/
def CloneOk (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (rc : XJ P → Option (XJ P) → CSt P → M P (CV P × CSt P)) : Prop :=
  ∀ (v : XJ P) (orig : Option (XJ P)) (st : CSt P) (s : Cf P) (q : CV P × CSt P) (B : Acts P) (s' : Cf P), Run eq (rc v orig st) s q B s' →
    (∀ o, orig = some o → isObj o = true ∧ seen st.cl o = none) →
    Goes C eq s B s' ∧ Keep st q.2 ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.ns.length) → Fut O q.2 W.st →
      (∀ o, orig = some o → Is C eq W o .rest ∧ Did C eq W (jsonOf C o) (some v)) → New C eq W (Under C eq W v) st q.2 ∧ Img C eq W v q.1

/-- The values that Clone meets at the properties `ps` of the copy of `v`. -/
def Inner (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (v : XJ P) (ps : List (PKey × CV P)) (z : XJ P) : Prop :=
  ∃ k c y, (k, c) ∈ ps ∧ Rd C eq W v (vGet C.E v k) y ∧ Img C eq W y c ∧ Under C eq W y z

theorem Inner.tail {W : Whole P} {v z : XJ P} {ps : List (PKey × CV P)} {a : PKey × CV P} (h : Inner C eq W v ps z) : Inner C eq W v (a :: ps) z := by
  obtain ⟨k, c, y, h1, h2⟩ := h; exact ⟨k, c, y, List.mem_cons_of_mem _ h1, h2⟩

section loops
variable {rc : XJ P → Option (XJ P) → CSt P → M P (CV P × CSt P)}

theorem idx_post (hrc : CloneOk C eq rc) (v : XJ P) : ∀ (ns : List Nat) (st : CSt P) (s : Cf P) (q : List (PKey × CV P) × CSt P) (B : Acts P) (s' : Cf P),
    Run eq (cloneIdx C (fun x st => rc x none st) v ns st) s q B s' →
    Goes C eq s B s' ∧ Keep st q.2 ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.ns.length) → Fut O q.2 W.st → Past C eq W s v →
      New C eq W (Inner C eq W v q.1) st q.2 ∧ Elems C eq W v ns q.1
  | [], st, s, q, B, s', r => by
    obtain ⟨rfl, rfl, rfl⟩ := Run.ret r
    exact ⟨.refl _, .refl _, fun W O _ _ _ _ => ⟨.refl W _ st, .nil⟩⟩
  | n :: ns, st, s, q, B, s', r => by
    unfold cloneIdx at r
    obtain ⟨b, B1, s1, B2, r1, r2, rfl⟩ := r.bind
    have o1 : Goes C eq s B1 s1 := .one (.has _ _) r1
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at r2
      obtain ⟨g, k, p⟩ := idx_post hrc v ns st s1 q B2 s' r2
      refine ⟨o1.trans g, k, fun W O hp hO hf hv => ?_⟩
      obtain ⟨n1, e1⟩ := p W O (hp.right o1) hO hf (hv.step o1)
      exact ⟨n1, .hole ((hp.left g).rd r1 hv) e1⟩
    | true =>
      simp only [↓reduceIte] at r2
      obtain ⟨x, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
      obtain ⟨c, B5, s3, B6, r5, r6, rfl⟩ := r4.bind
      obtain ⟨q', B7, s4, B8, r7, r8, rfl⟩ := r6.bind
      obtain ⟨rfl, rfl, rfl⟩ := Run.ret r8
      have o2 : Goes C eq s1 B3 s2 := .one (.get _ _) r3
      obtain ⟨g1, k1, p1⟩ := hrc x none st s2 c B5 s3 r5 (fun _ h => by cases h)
      obtain ⟨g2, k2, p2⟩ := idx_post hrc v ns c.2 s3 q' B7 s' r7
      rw [List.append_nil]
      refine ⟨o1.trans (o2.trans (g1.trans g2)), k1.trans k2, fun W O hp hO hf hv => ?_⟩
      have h1 := hp.right o1
      have h2 := h1.right o2
      have d := (h1.left (g1.trans g2)).rd r3 (hv.step o1)
      obtain ⟨n1, i1⟩ := p1 W O (h2.left g2) hO (k2.fut hf) (fun _ h => by cases h)
      obtain ⟨n2, e2⟩ := p2 W O (h2.right g1) (fun j hj => Nat.lt_of_lt_of_le (hO j hj) k1.len) hf (((hv.step o1).step o2).step g1)
      exact ⟨(n1.weaken (fun z hz => ⟨_, _, _, List.mem_cons_self, d, i1, hz⟩)).trans (n2.weaken (fun _ => Inner.tail)), .elem ((hp.left (o2.trans (g1.trans g2))).rd r1 hv) d i1 e2⟩

theorem keys_post (hrc : CloneOk C eq rc) (v : XJ P) : ∀ (ks : List PKey) (st : CSt P) (s : Cf P) (q : List (PKey × CV P) × CSt P) (B : Acts P) (s' : Cf P),
    Run eq (cloneKeys C (fun x st => rc x none st) v ks st) s q B s' →
    Goes C eq s B s' ∧ Keep st q.2 ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.ns.length) → Fut O q.2 W.st → Past C eq W s v →
      New C eq W (Inner C eq W v q.1) st q.2 ∧ Props C eq W v ks q.1
  | [], st, s, q, B, s', r => by
    obtain ⟨rfl, rfl, rfl⟩ := Run.ret r
    exact ⟨.refl _, .refl _, fun W O _ _ _ _ => ⟨.refl W _ st, .nil⟩⟩
  | k :: ks, st, s, q, B, s', r => by
    unfold cloneKeys at r
    obtain ⟨x, B3, s2, B4, r3, r4, rfl⟩ := r.bind
    obtain ⟨c, B5, s3, B6, r5, r6, rfl⟩ := r4.bind
    obtain ⟨q', B7, s4, B8, r7, r8, rfl⟩ := r6.bind
    obtain ⟨rfl, rfl, rfl⟩ := Run.ret r8
    have o2 : Goes C eq s B3 s2 := .one (.get _ _) r3
    obtain ⟨g1, k1, p1⟩ := hrc x none st s2 c B5 s3 r5 (fun _ h => by cases h)
    obtain ⟨g2, k2, p2⟩ := keys_post hrc v ks c.2 s3 q' B7 s' r7
    rw [List.append_nil]
    refine ⟨o2.trans (g1.trans g2), k1.trans k2, fun W O hp hO hf hv => ?_⟩
    have h2 := hp.right o2
    have d := (hp.left (g1.trans g2)).rd r3 hv
    obtain ⟨n1, i1⟩ := p1 W O (h2.left g2) hO (k2.fut hf) (fun _ h => by cases h)
    obtain ⟨n2, e2⟩ := p2 W O (h2.right g1) (fun j hj => Nat.lt_of_lt_of_le (hO j hj) k1.len) hf ((hv.step o2).step g1)
    exact ⟨(n1.weaken (fun z hz => ⟨_, _, _, List.mem_cons_self, d, i1, hz⟩)).trans (n2.weaken (fun _ => Inner.tail)), .cons d i1 e2⟩

end loops

theorem seen_add {v : XJ P} {orig : Option (XJ P)} {c : CV P} {cl : List (XJ P × CV P)} (hv : seen cl v = none) (ho : ∀ o, orig = some o → seen cl o = none) (x : XJ P) (d : CV P)
    (h : seen cl x = some d) : seen (addCl v orig c cl) x = some d := by
  have h1 : v ≠ x := fun e => by rw [e, h] at hv; cases hv
  cases orig with
  | none => simp only [addCl, seen_cons, h1, ite_false]; exact h
  | some o =>
    have h2 : o ≠ x := fun e => by have := ho o rfl; rw [e, h] at this; cases this
    simp only [addCl, seen_cons, h1, h2, ite_false]; exact h

theorem seen_added {v : XJ P} {orig : Option (XJ P)} {c : CV P} {cl : List (XJ P × CV P)} (x : XJ P) (d : CV P) (h : seen (addCl v orig c cl) x = some d) :
    (x = v ∧ d = c) ∨ (orig = some x ∧ d = c) ∨ seen cl x = some d := by
  cases orig with
  | none =>
    simp only [addCl, seen_cons] at h
    split at h
    · rename_i e; cases h; exact .inl ⟨e.symm, rfl⟩
    · exact .inr (.inr h)
  | some o =>
    simp only [addCl, seen_cons] at h
    split at h
    · rename_i e; cases h; exact .inl ⟨e.symm, rfl⟩
    · split at h
      · rename_i e; cases h; exact .inr (.inl ⟨by rw [e], rfl⟩)
      · exact .inr (.inr h)

theorem seen_add_self (v : XJ P) (orig : Option (XJ P)) (c : CV P) (cl : List (XJ P × CV P)) : seen (addCl v orig c cl) v = some c := by
  cases orig <;> simp [addCl, seen_cons]

theorem lset_at {α : Type} : ∀ (l : List α) (i : Nat) (a : α), i < l.length → (lset l i a)[i]? = some a
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: l, n + 1, a, h => by simpa [lset] using lset_at l n a (Nat.lt_of_succ_lt_succ h)

theorem isObj_of_cls {h : H P} {v : XJ P} {k : Cls} (hc : cls C h v = k) (hk : k ≠ .rest) : isObj v = true := by
  cases hr : isObj v with
  | true => rfl
  | false => simp [cls, hr] at hc; exact absurd hc.symm hk

theorem jsonOf_some_ref {s s' : Cf P} {v r : XJ P} {B : Acts P} (h : Run eq (jsonOf C v) s (some r) B s') : isObj v = true := by
  cases hr : isObj v with
  | true => rfl
  | false =>
    unfold jsonOf at h
    simp only [hr, Bool.false_and, Bool.false_eq_true, ite_false] at h
    exact absurd (Run.ret h).1 (by simp)

/-- **What a completed Clone has done**, at every depth. -/
theorem clone_post : ∀ n : Nat, CloneOk C eq (clone C n)
  | 0 => fun v orig st s q B s' r _ => by simp [Run, clone, M.throw, Prg.exec] at r
  | n + 1 => by
    intro v orig st s q B s' r ho
    have ih := clone_post n
    unfold clone at r
    cases hs : (if isObj v then seen st.cl v else none) with
    | some c =>
      have r := Run.congr (m' := M.pure (c, st)) (by simp only [hs]) r
      obtain ⟨rfl, rfl, rfl⟩ := Run.ret r
      split at hs
      · rename_i hr
        exact ⟨.refl _, .refl _, fun W O _ _ hf _ => ⟨.refl W _ st, .entry hr (hf.cl v c hs)⟩⟩
      · cases hs
    | none =>
      -- the copies of one new object
      have one : ∀ {α : Type} (m : M P α) (nd : α → Nd P), Op C m → Run eq (M.bind m (fun a => M.pure (CV.node st.ns.length, { st with ns := st.ns ++ [nd a] }))) s q B s' →
          Goes C eq s B s' ∧ Keep st q.2 ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.ns.length) → Fut O q.2 W.st →
            New C eq W (Under C eq W v) st q.2 ∧ ∃ a, Did C eq W m a ∧ q.1 = .node st.ns.length ∧ W.st.ns[st.ns.length]? = some (nd a) := by
        intro α m nd op r
        obtain ⟨a, B1, s1, B2, r1, r2, rfl⟩ := r.bind
        obtain ⟨rfl, rfl, rfl⟩ := Run.ret r2
        rw [List.append_nil]
        exact ⟨.one op r1, .append _ _, fun W O hp hO hf => ⟨⟨fun _ _ h => .inl h, fun _ h => .inl h⟩, a, hp.did r1, rfl,
          hf.ns _ _ (fun h => Nat.lt_irrefl _ (hO _ h)) (by simp)⟩⟩
      -- the entries for a new array or plain object
      have open_ : isObj v = true → Keep st { st with cl := addCl v orig (.node st.ns.length) st.cl, ns := st.ns ++ [.open] } := fun hr =>
        ⟨seen_add (by rw [hr] at hs; exact hs) (fun o h => (ho o h).2), fun _ _ h => getElem?_app _ _ h, fun _ h => h⟩
      have fill : ∀ {st2 : CSt P} (nd : Nd P), Keep { st with cl := addCl v orig (.node st.ns.length) st.cl, ns := st.ns ++ [.open] } st2 →
          Keep { st with ns := st.ns } { st2 with ns := lset st2.ns st.ns.length nd } ∨ isObj v = false := by
        intro st2 nd k
        cases hr : isObj v with
        | false => exact .inr rfl
        | true =>
          refine .inl ⟨fun x c h => k.cl x c ((open_ hr).cl x c h), fun j nd' h => ?_, k.unc⟩
          rw [lset_getElem?_ne _ _ _ _ (Nat.ne_of_lt (some_lt h))]
          exact k.ns j nd' (getElem?_app _ _ h)
      have inner : ∀ {st2 : CSt P} {nd : Nd P} {W : Whole P} {O : Nat → Prop}, Keep { st with cl := addCl v orig (.node st.ns.length) st.cl, ns := st.ns ++ [.open] } st2 →
          (∀ j, O j → j < st.ns.length) → Fut O { st2 with ns := lset st2.ns st.ns.length nd } W.st →
          Fut (fun j => O j ∨ j = st.ns.length) st2 W.st ∧ (∀ j, (O j ∨ j = st.ns.length) → j < (st.ns ++ [Nd.open]).length) ∧ W.st.ns[st.ns.length]? = some nd ∧
            seen W.st.cl v = some (.node st.ns.length) := by
        intro st2 nd W O k hO hf
        refine ⟨⟨hf.cl, fun j nd' hn h => hf.ns j nd' (fun h => hn (.inl h)) ?_, hf.unc⟩, fun j hj => ?_, hf.ns _ _ (fun h => Nat.lt_irrefl _ (hO _ h)) ?_, hf.cl v _ (k.cl v _ (seen_add_self v orig _ st.cl))⟩
        · rw [lset_getElem?_ne _ _ _ _ (fun h => hn (.inr h))]; exact h
        · simp only [List.length_append, List.length_cons, List.length_nil]
          rcases hj with hj | hj
          · exact Nat.lt_succ_of_lt (hO j hj)
          · omega
        · exact lset_at _ _ _ (Nat.lt_of_lt_of_le (by simp) k.len)
      cases hc : cls C s.h v with
      | map =>
        have r := Run.congr (m' := M.bind (newMap C v) (fun l => M.pure (CV.node st.ns.length, { st with ns := st.ns ++ [.map (l.map (fun e => (.val e.1, .val e.2)))] }))) (by simp only [hs, hc]) r
        obtain ⟨g, k, p⟩ := one _ (fun l => .map (l.map (fun e => (.val e.1, .val e.2)))) (.map v) r
        refine ⟨g, k, fun W O hp hO hf _ => ?_⟩
        obtain ⟨n1, l, d, e, h⟩ := p W O hp hO hf
        exact ⟨n1, by rw [e]; exact .map (hp.start g hc) d h⟩
      | set =>
        have r := Run.congr (m' := M.bind (newSet C v) (fun l => M.pure (CV.node st.ns.length, { st with ns := st.ns ++ [.set (l.map .val)] }))) (by simp only [hs, hc]) r
        obtain ⟨g, k, p⟩ := one _ (fun l => .set (l.map .val)) (.set v) r
        refine ⟨g, k, fun W O hp hO hf _ => ?_⟩
        obtain ⟨n1, l, d, e, h⟩ := p W O hp hO hf
        exact ⟨n1, by rw [e]; exact .set (hp.start g hc) d h⟩
      | date =>
        have r := Run.congr (m' := M.bind (newDate C v) (fun t => M.pure (CV.node st.ns.length, { st with ns := st.ns ++ [.date t] }))) (by simp only [hs, hc]) r
        obtain ⟨g, k, p⟩ := one _ (fun t => .date t) (.date v) r
        refine ⟨g, k, fun W O hp hO hf _ => ?_⟩
        obtain ⟨n1, l, d, e, h⟩ := p W O hp hO hf
        exact ⟨n1, by rw [e]; exact .date (hp.start g hc) d h⟩
      | array =>
        have hr := isObj_of_cls hc (by simp)
        have r := Run.congr (m' := M.bind (vGet C.E v PKey.length) (fun l =>
          M.bind (cloneIdx C (fun x st => clone C n x none st) v (List.range (lenJ C.E l)) { st with cl := addCl v orig (.node st.ns.length) st.cl, ns := st.ns ++ [.open] }) (fun q =>
            M.pure (CV.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord true q.1 (lenJ C.E l)) })))) (by simp only [hs, hc]) r
        obtain ⟨l, B1, s1, B2, r1, r2, rfl⟩ := r.bind
        obtain ⟨q', B3, s2, B4, r3, r4, rfl⟩ := r2.bind
        obtain ⟨rfl, rfl, rfl⟩ := Run.ret r4
        have o1 : Goes C eq s B1 s1 := .one (.get _ _) r1
        obtain ⟨g, k, p⟩ := idx_post ih v _ _ _ _ _ _ r3
        rw [List.append_nil]
        have g' := o1.trans g
        refine ⟨g', (fill _ k).resolve_right (by rw [hr]; simp), fun W O hp hO hf hor => ?_⟩
        have hv := hp.start (Q := fun h => cls C h v = .array) g' hc
        obtain ⟨f1, f2, f3, f4⟩ := inner k hO hf
        obtain ⟨n1, e1⟩ := p W _ (hp.right o1) f2 f1 ((hp.past (by rw [hc]; simp)).step o1)
        have en : Entry C eq W v (.node st.ns.length) := .array hr hv ((hp.left g).rd r1 (hp.past (by rw [hc]; simp))) f3 e1
        refine ⟨⟨fun x c h => (n1.cl x c h).elim (fun h => ?_) .inr, fun x h => (n1.unc x h).imp id (fun q => ⟨by obtain ⟨⟨k, c, y, a1, a2, a3, a4⟩, _⟩ := q; exact .prop f4 f3 a1 a2 a3 a4, q.2⟩)⟩, .entry hr f4⟩
        rcases seen_added x c h with ⟨rfl, rfl⟩ | ⟨h', rfl⟩ | h
        · exact .inr en
        · exact .inr (.orig (ho x h').1 (hor x h').1 (hor x h').2 hr (.inl hv) f4)
        · exact .inl h
      | plain =>
        have hr := isObj_of_cls hc (by simp)
        have r := Run.congr (m' := M.bind (vKeys C.E v) (fun ks =>
          M.bind (cloneKeys C (fun x st => clone C n x none st) v ks { st with cl := addCl v orig (.node st.ns.length) st.cl, ns := st.ns ++ [.open] }) (fun q =>
            M.pure (CV.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord false q.1 0) })))) (by simp only [hs, hc]) r
        obtain ⟨l, B1, s1, B2, r1, r2, rfl⟩ := r.bind
        obtain ⟨q', B3, s2, B4, r3, r4, rfl⟩ := r2.bind
        obtain ⟨rfl, rfl, rfl⟩ := Run.ret r4
        have o1 : Goes C eq s B1 s1 := .one (.keys _) r1
        obtain ⟨g, k, p⟩ := keys_post ih v _ _ _ _ _ _ r3
        rw [List.append_nil]
        have g' := o1.trans g
        refine ⟨g', (fill _ k).resolve_right (by rw [hr]; simp), fun W O hp hO hf hor => ?_⟩
        have hv := hp.start (Q := fun h => cls C h v = .plain) g' hc
        obtain ⟨f1, f2, f3, f4⟩ := inner k hO hf
        obtain ⟨n1, e1⟩ := p W _ (hp.right o1) f2 f1 ((hp.past (by rw [hc]; simp)).step o1)
        have en : Entry C eq W v (.node st.ns.length) := .plain hr hv ((hp.left g).rd r1 (hp.past (by rw [hc]; simp))) f3 e1
        refine ⟨⟨fun x c h => (n1.cl x c h).elim (fun h => ?_) .inr, fun x h => (n1.unc x h).imp id (fun q => ⟨by obtain ⟨⟨k, c, y, a1, a2, a3, a4⟩, _⟩ := q; exact .prop f4 f3 a1 a2 a3 a4, q.2⟩)⟩, .entry hr f4⟩
        rcases seen_added x c h with ⟨rfl, rfl⟩ | ⟨h', rfl⟩ | h
        · exact .inr en
        · exact .inr (.orig (ho x h').1 (hor x h').1 (hor x h').2 hr (.inr hv) f4)
        · exact .inl h
      | nodate =>
        have r := Run.congr (m' := M.bind (noDate C v) (fun _ => M.bind (structured C st.ns.length n v) (fun r => match r with
          | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
          | none => M.throw .typeError))) (by simp only [hs, hc]; rfl) r
        obtain ⟨_, B1, s1, B2, r1, r2, rfl⟩ := r.bind
        obtain ⟨x, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
        cases x with
        | none => simp [Run, M.throw, Prg.exec] at r4
        | some x =>
          obtain ⟨rfl, rfl, rfl⟩ := Run.ret r4
          rw [List.append_nil]
          have o1 : Goes C eq s B1 s1 := .one (.gt _) r1
          have o2 : Goes C eq s1 B3 s' := .one (.structured _ _ _) r3
          refine ⟨o1.trans o2, .append _ _, fun W O hp hO hf _ => ⟨⟨fun _ _ h => .inl h, fun _ h => .inl h⟩, ?_⟩⟩
          refine .nodate (hp.start (o1.trans o2) hc) ((hp.left o2).did r1) ((hp.right o1).did r3) (fun j nd h => hf.ns _ nd (fun h => ?_) ?_)
          · have := hO _ h; omega
          · show (st.ns ++ x.2)[st.ns.length + j]? = some nd
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h
      | void =>
        have r := Run.congr (m' := (M.throw .typeError : M P (CV P × CSt P))) (by simp only [hs, hc]) r
        simp [Run, M.throw, Prg.exec] at r
      | rest =>
        have r := Run.congr (m' := M.bind (jsonOf C v) (fun r => match r with
          | some x => clone C n x (some v) st
          | none => fun h =>
            if instOf C h C.S.evtP v then M.pure (.val v, st) h
            else M.bind (structured C st.ns.length n v) (fun r => match r with
              | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
              | none => M.pure (.val v, { st with unc := st.unc ++ [v] })) h)) (by simp only [hs, hc]; rfl) r
        obtain ⟨j, B1, s1, B2, r1, r2, rfl⟩ := r.bind
        have o1 : Goes C eq s B1 s1 := .one (.json _) r1
        cases j with
        | some x =>
          have hr := jsonOf_some_ref r1
          obtain ⟨g, k, p⟩ := ih x (some v) st s1 q B2 s' r2 (fun o h => by cases h; exact ⟨hr, by rw [hr] at hs; exact hs⟩)
          refine ⟨o1.trans g, k, fun W O hp hO hf _ => ?_⟩
          have hv := hp.start (Q := fun h => cls C h v = .rest) (o1.trans g) hc
          have d := (hp.left g).did r1
          obtain ⟨n1, i1⟩ := p W O (hp.right o1) hO hf (fun o h => by cases h; exact ⟨hv, d⟩)
          exact ⟨n1.weaken (fun z hz => .json hv d i1 hz), .json hv d i1⟩
        | none =>
          simp only at r2
          cases he : instOf C s1.h C.S.evtP v with
          | true =>
            have r2 := Run.congr (m' := M.pure (CV.val v, st)) (by simp only [he, ite_true]) r2
            obtain ⟨rfl, rfl, rfl⟩ := Run.ret r2
            rw [List.append_nil]
            refine ⟨o1, .refl _, fun W O hp hO hf _ => ⟨.refl W _ st, ?_⟩⟩
            refine .target (hp.start o1 hc) (hp.did r1) ?_
            have hp' : Part C eq W s (B1 ++ []) s' := by rw [List.append_nil]; exact hp
            obtain ⟨A0, A1, g0, g1, _⟩ := hp'.ex
            exact ⟨s, A0, B1, s', A1, g0, o1, g1, hc, he⟩
          | false =>
            have r2 := Run.congr (m' := M.bind (structured C st.ns.length n v) (fun r => match r with
              | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
              | none => M.pure (.val v, { st with unc := st.unc ++ [v] }))) (by simp only [he, Bool.false_eq_true, ite_false]) r2
            obtain ⟨x, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
            have o2 : Goes C eq s1 B3 s2 := .one (.structured _ _ _) r3
            have evt : ∀ {W : Whole P}, Part C eq W s (B1 ++ B3) s2 → Evt C eq W v false := fun hp => by
              obtain ⟨A0, A1, g0, g1, _⟩ := hp.ex
              exact ⟨s, A0, B1, s1, B3 ++ A1, g0, o1, o2.trans g1, hc, he⟩
            have rest : ∀ {W : Whole P}, Part C eq W s (B1 ++ B3) s2 → Is C eq W v .rest ∧ Did C eq W (jsonOf C v) none ∧ Evt C eq W v false ∧
                Did C eq W (structured C st.ns.length n v) x := fun hp =>
              ⟨hp.start (o1.trans o2) hc, (hp.left o2).did r1, evt hp, (hp.right o1).did r3⟩
            cases x with
            | some x =>
              obtain ⟨rfl, rfl, rfl⟩ := Run.ret r4
              rw [List.append_nil]
              refine ⟨o1.trans o2, .append _ _, fun W O hp hO hf _ => ⟨⟨fun _ _ h => .inl h, fun _ h => .inl h⟩, ?_⟩⟩
              obtain ⟨a1, a2, a3, a4⟩ := rest hp
              refine .cloned a1 a2 a3 a4 (fun j nd h => hf.ns _ nd (fun h => ?_) ?_)
              · have := hO _ h; omega
              · show (st.ns ++ x.2)[st.ns.length + j]? = some nd
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h
            | none =>
              obtain ⟨rfl, rfl, rfl⟩ := Run.ret r4
              rw [List.append_nil]
              refine ⟨o1.trans o2, ⟨fun _ _ h => h, fun _ _ h => h, fun x h => List.mem_append_left _ h⟩, fun W O hp hO hf _ => ?_⟩
              obtain ⟨a1, a2, a3, a4⟩ := rest hp
              refine ⟨⟨fun _ _ h => .inl h, fun x h => ?_⟩, .kept a1 a2 a3 a4 (hf.unc v (by simp))⟩
              rcases List.mem_append.1 h with h | h
              · exact .inl h
              · rw [List.mem_singleton] at h; subst h; exact .inr ⟨.refl _, a1, a2, a3, _, _, a4⟩

end SvelteReactivity.Pkg04State11
