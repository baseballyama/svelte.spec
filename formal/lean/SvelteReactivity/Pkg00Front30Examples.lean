/-
  Annex D.1, package 00-front-30: the hypotheses of the theorems of `Pkg00Front30*.lean` are satisfiable, and hold together in a state in
  which something happens; and small programs that break the conditions of `Pkg00Front30Again.lean`, with what the document shows then.
-/
import SvelteReactivity.Pkg00Front30Again
import SvelteReactivity.Pkg00Front30Command
import SvelteReactivity.Pkg00Front30Rec

namespace SvelteReactivity.Pkg00Front30.Examples

open SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30
open SvelteReactivity.Pkg04State06 (newRun)

/-! ## The conditions on the host -/

/-- A program without functions of its own. The host has one function: the number of its arguments. -/
def C : Cx := { fns := fun _ => ⟨[], none, .undef, true⟩, cls := fun _ => { fields := [], meths := [], ctor := none }, lib := fun _ => none, host := fun _ vs => M.pure (.prim (.nat vs.length)), base := none }

theorem hostOk : HostOk C := fun _ _ _ _ => U.pure _

theorem al_len {α β : Type} {A : St → α → β → Prop} {S : St} : ∀ {l : List α} {m : List β}, Al A S l m → l.length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by simp [al_len h.2]

theorem hostSame : HostSame C := fun _ _ _ _ _ h => by
  refine .pure ?_
  show _ = _
  rw [al_len h]

/-! ## A start state -/

/-- **The start state is one that the operations make** (`Wf`), for every program. -/
theorem wf_start {C : Cx} (hH : HostOk C) {h : HH} (hh : Neat h) (v : Nat → SV Prim) : Wf (jsVals C hH) { val := fun s => if s = 0 then .mem h else v s, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false } :=
  ⟨⟨h, rfl, hh⟩, fun _ => Nat.le_refl _, fun _ _ e => by cases e⟩

theorem neat0 : Neat mem0 := ⟨by simp [mem0], fun i r h => by simp [mem0] at h⟩

/-! ## Two evaluations -/

/-- Nothing was written in between, and the first evaluation made no object: the conditions of `Two` hold for every memory in which no source
    is from the current run, whatever the signals hold. -/
def same (C : Cx) (H : HH) (v : Nat → SV Prim) (hf : ∀ s, H.nsrc ≤ s → v (src s) = .unset) (hb : ∀ (i : Nat) (r : PR Prim), H.prx[i]? = some r → r.born = 0 ∨ r.born ≠ newRun H) : Two C where
  H := H
  F := H
  G := H
  v1 := v
  v2 := v
  K := fun _ => True
  R := fun _ => True
  low := .refl H
  same := fun _ _ _ => rfl
  sameD := fun _ _ => rfl
  keys := fun i r k s hr _ hk => by simp only [hr, List.drop_length, List.not_mem_nil] at hk
  objs := fun a _ ha => ⟨by simp [Own, Nat.not_le.mpr ha], rfl⟩
  srcK := fun _ _ _ _ _ => trivial
  derK := fun _ _ _ _ => trivial
  prxK := fun _ _ _ _ => trivial
  objK := fun _ _ _ _ _ _ _ _ => trivial
  fresh := hf
  born := hb

/-- The memory after `let a = $state(5)`: the source 1. -/
def h1 : HH := { mem0 with nsrc := 2, inits := [(1, .js (.prim (.nat 5)))] }

def T1 : Two C := same C h1 (fun _ => .unset) (fun _ _ => rfl) (fun i r h => by simp [h1, mem0] at h)

/-- `a` in the template. -/
def ρ1 : Scope := [(.idx 0, sigV 1)]

theorem start1 : Start T1 (ρ1.map (·.2)) where
  neat := ⟨by simp [T1, same, h1, mem0], fun i r h => by simp [T1, same, h1, mem0] at h⟩
  firm := ⟨fun i r h => by simp [T1, same, h1, mem0] at h, fun a arr ps n h => by simp [T1, same, h1, mem0] at h, fun s v hs h => by
    have hs : s < 2 := hs
    match s, hs with
    | 0, _ => cases h
    | 1, _ => cases h; trivial⟩
  vals := fun v hv => by
    obtain rfl : v = sigV 1 := by simpa [ρ1] using hv
    exact ⟨trivial, trivial⟩

theorem at1 : T1.gr (src 1) (.mem h1) (.mem h1) :=
  ⟨⟨fun a e => ⟨a, e, by cases e; exact .refl _, fun _ _ => rfl⟩, ⟨_, rfl, start1.neat⟩, fun _ => rfl⟩, fun a h e => by simp only [src, derS] at e; omega⟩

/-- The first evaluation of `a`: it reads the source and gives 5. -/
theorem says1 : Says T1.gr T1.v1 (exprP C (.sig 0) ρ1) (.mem T1.H) [(true, src 1)] (.ok (.prim (.nat 5))) (.mem T1.F) :=
  .world (.get (C := SV Prim) (s := src 1) (c1 := .mem h1) (by decide) at1 (.put (.ret _ _)))

/-- All hypotheses of `again_expr` together: the second evaluation gives 5 too. -/
example : ∃ S r' rs' G', OutR T1 (VR T1) S (.ok (.prim (.nat 5))) r' ∧ Says Still T1.v2 (exprP C (.sig 0) ρ1) (.mem T1.G) rs' r' G' ∧ rs'.tracked = [src 1] :=
  again_expr hostOk hostSame start1 says1 (fun _ _ => trivial) (fun e => by cases e)

/-- The record of `a` in the template after its first run: all hypotheses of `rec_new` hold, and those of `rec_now` with them. -/
def S1 : Sto (SV Prim) := { val := fun s => if s = 0 then .mem h1 else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }

theorem rec1 : RcOk (jsVals C hostOk) (newRc (jsVals C hostOk) 1 (exprP C (.sig 0) ρ1) S1).1 (exprP C (.sig 0) ρ1) (newRc (jsVals C hostOk) 1 (exprP C (.sig 0) ρ1) S1).2 :=
  (rec_new (wf_start hostOk start1.neat _) ((jsVals C hostOk).eval_calm (.sig 0, ρ1) ⟨h1, rfl, start1.neat⟩) ⟨rfl, rfl⟩).2

example : (newRc (jsVals C hostOk) 1 (exprP C (.sig 0) ρ1) S1).2.quiet = true ∧ (newRc (jsVals C hostOk) 1 (exprP C (.sig 0) ρ1) S1).2.deps = [(src 1, 0)] := ⟨rfl, rfl⟩

/-! ## Two evaluations with a write in between

`T1` has the same memory and the same values twice. Here the expression makes an object and the source of a property, and before the second
evaluation a handler has written another property of the same proxy. So the memories differ, two signals have changed, and the result is not identical. -/

/-- `let o = $state({ [x]: 5 })` with a Symbol `x`: the proxy 0 with the object 0 for its target; the source 1 is its [[Version]], the source 2 is `o`. -/
def H2 : HH := { mem0 with prx := [⟨.ho 0, [], 1, false, 0⟩], objs := [.ord false [(symK 0, .prim (.nat 5))] 0], nsrc := 3, inits := [(1, .ver 0), (2, .js (.prx 0))] }

/-- The memory after an evaluation of `[o[x]]`: the source 3 of the property `x`, and the array 1. -/
def F2 : HH := { H2 with prx := [⟨.ho 0, [(symK 0, 3)], 1, false, 0⟩], objs := H2.objs ++ [.ord true [(.idx 0, .prim (.nat 5))] 1], nsrc := 4, inits := H2.inits ++ [(3, .js (.prim (.nat 5)))] }

/-- After `o[y] = 9` in a handler that also makes an object: the source 4 of `y`, and the object 2. -/
def G2 : HH := { F2 with prx := [⟨.ho 0, [(symK 0, 3), (symK 1, 4)], 1, false, 0⟩], objs := F2.objs ++ [.ord false [] 0], nsrc := 5, inits := F2.inits ++ [(4, .missing)] }

/-- What `[o[x]]` reaches: the proxy, its target, and primitives. -/
def reach : XV → Prop
  | .undef | .prim _ | .prx 0 | .ho 0 => True
  | _ => False

/-- The signals after the handler: the property `y` and the [[Version]] have new contents. -/
def v2 (s : Nat) : SV Prim := if s = src 4 then .js (.prim (.nat 9)) else if s = src 1 then .ver 1 else .unset

theorem reach_ho {a : Nat} (h : reach (.ho a) ∨ reach (.ext a)) : a = 0 := by
  rcases h with h | h
  · cases a with | zero => rfl | succ a => exact h.elim
  · exact h.elim

def T2 : Two C where
  H := H2
  F := F2
  G := G2
  v1 := fun _ => .unset
  v2 := v2
  K := reach
  R := fun s => s = src 2 ∨ s = src 3
  low := by
    refine ⟨fun i r h => ?_, by decide, by decide, fun s hs => ?_⟩
    · match i, h with
      | 0, h => cases h; exact ⟨[(symK 1, 4)], rfl⟩
      | i + 1, h => cases h
    · have hs : s < 4 := hs
      match s, hs with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  same := fun s hs _ => by
    have : s = 2 ∨ s = 3 := by simp only [src] at hs; omega
    rcases this with rfl | rfl <;> rfl
  sameD := fun a h => by simp only [src, derS] at h; omega
  keys := fun i r k s hr hv _ => by
    match i, hr with
    | 0, hr => cases hr; simp [src] at hv
    | i + 1, hr => cases hr
  objs := fun a h _ => by cases reach_ho h; exact ⟨rfl, rfl⟩
  srcK := fun s v hs _ h => by
    have : s = 2 ∨ s = 3 := by simp only [src] at hs; omega
    rcases this with rfl | rfl <;> cases h <;> trivial
  derK := fun a x h => by simp only [src, derS] at h; omega
  prxK := fun i r _ h => by
    match i, h with
    | 0, h => cases h; trivial
    | i + 1, h => cases h
  objK := fun a arr ps n h e => by
    cases reach_ho h
    cases e
    simp [reach]
  fresh := fun _ _ => rfl
  born := fun i r h => by
    match i, h with
    | 0, h => cases h; exact .inl rfl
    | i + 1, h => cases h

def ρ2 : Scope := [(.idx 0, sigV 2)]
def e2 : Ex := .arr [(false, .get (.sig 0) (.lit (.sym 0)))]

theorem start2 : Start T2 (ρ2.map (·.2)) where
  neat := by
    refine ⟨by decide, fun i r h => ?_⟩
    match i, h with
    | 0, h => cases h; exact ⟨by decide, by decide⟩
    | i + 1, h => cases h
  firm := by
    refine ⟨fun i r h => ?_, fun a arr ps n h => ?_, fun s v hs h => ?_⟩
    · match i, h with
      | 0, h => cases h; exact Nat.zero_lt_one
      | i + 1, h => cases h
    · match a, h with
      | 0, h => cases h; simp [Ex']
      | a + 1, h => cases h
    · have hs : s < 3 := hs
      match s, hs with
      | 0, _ => cases h
      | 1, _ => cases h
      | 2, _ => cases h; exact Nat.zero_lt_one
  vals := fun v hv => by
    obtain rfl : v = sigV 2 := by simpa [ρ2] using hv
    exact ⟨trivial, trivial⟩

theorem at2 (s : Nat) {h : HH} (hh : Neat h) : T2.gr (src s) (.mem h) (.mem h) :=
  ⟨⟨fun a e => ⟨a, e, by cases e; exact .refl _, fun _ _ => rfl⟩, ⟨_, rfl, hh⟩, fun _ => rfl⟩, fun a h e => by simp only [src, derS] at e; omega⟩

/-- The first evaluation of `[o[x]]`: it reads `o` and the new source of `x`, and gives the new array 1. -/
theorem says2 : Says T2.gr T2.v1 (exprP C e2 ρ2) (.mem T2.H) [(true, src 2), (true, src 3)] (.ok (.ho 1)) (.mem T2.F) :=
  .world (.get (C := SV Prim) (s := src 2) (c1 := .mem H2) (by decide) (at2 2 start2.neat)
    (.get (C := SV Prim) (s := src 3) (c1 := .mem H2) (by decide) (at2 3 start2.neat) (.put (.ret _ _))))

/-- **All hypotheses of `again_expr` hold together after a write**: the second evaluation finishes, reads the same signals, and gives another array, which is
    paired with the first one. -/
theorem again2 : ∃ (S : St) (b : Nat) (rs' : Reads) (G' : SV Prim), (1, b) ∈ St.P S ∧ Says Still T2.v2 (exprP C e2 ρ2) (.mem T2.G) rs' (.ok (.ho b)) G' ∧ rs'.tracked = [src 2, src 3] := by
  obtain ⟨S, r', rs', G', h1, h2, h3⟩ := again_expr hostOk hostSame start2 says2 (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl rfl
    · cases List.mem_singleton.mp hq; exact .inr rfl) (fun e => by cases e)
  cases r' with
  | error e => cases e <;> exact h1.elim
  | ok w => cases w with
    | ho b => exact ⟨S, b, rs', G', (show AR T2 S (.ho 1) 1 b from h1).elim (fun k => k.2.1.elim) fun k => k, h2, h3⟩
    | _ => exact h1.elim

/-! ## Programs that break a condition

`shown` is the text that an expression tag gets, with the signals that it depends on. A handler that writes no signal that the tag depends on marks nothing,
so the document keeps the text of the first evaluation, although a new one would give another. -/

/-- The host has one function, which counts its calls. -/
def tick : Cx := { C with host := fun _ _ => fun h => .ret (.ok (.prim (.nat h.warns.length)) { h with warns := h.warns ++ ["tick"] }) }

theorem tickOk : HostOk tick := fun _ _ _ _ _ hh _ => ⟨up_flags hh rfl rfl rfl rfl, fun _ => trivial⟩

def K : Vals (SV Prim) := jsVals tick tickOk
def S0 : Sto (SV Prim) := { val := fun s => if s = 0 then .mem mem0 else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }

def shown (e : Ex) (ρ : Scope) (S : Sto (SV Prim)) : Sto (SV Prim) × Option String × List Nat :=
  let r := run K 10 (tagP tick e ρ) S
  (r.1, (match r.2.1 with | .ok s => some s | .error _ => none), r.2.2.1.map (·.1))

/-- A handler: its value, and the signals that it wrote. -/
def act (e : Ex) (ρ : Scope) (S : Sto (SV Prim)) : Sto (SV Prim) × XV × List Nat :=
  let r := run K 10 (doP tick none e ρ) S
  (r.1, (match r.2.1 with | .ok v => v | .error _ => .undef), r.2.2.2)

def n (k : Nat) : Ex := .lit (.nat k)
def x : Ex := .lit (.str "x")

/-- A function of the host with a state of its own: the text would be another one at each evaluation, and nothing tells the document. -/
def hostTwice : Option String × Option String × List Nat :=
  let a := shown (.host 0 []) [] S0
  let b := shown (.host 0 []) [] a.1
  (a.2.1, b.2.1, a.2.2)

#guard hostTwice = (some "0", some "1", [])

/-- A write to an object that is no state proxy (state.raw.mutation-not-reactive): no signal is written. -/
def plainWrite : Option String × List Nat × Option String × List Nat :=
  let o := act (.obj [(some x, n 1)]) [] S0
  let ρ : Scope := [(.idx 0, o.2.1)]
  let a := shown (.get (.var 0) x) ρ o.1
  let w := act (.set (.var 0) x (n 2)) ρ a.1
  let b := shown (.get (.var 0) x) ρ w.1
  (a.2.1, w.2.2, b.2.1, a.2.2)

#guard plainWrite = (some "1", [], some "2", [])

/-- A read in `untrack` (untrack.reads): the handler writes a signal, and the tag does not depend on it. -/
def untracked : Option String × Bool × Option String × List Nat :=
  let o := act (.fn 0) [] { S0 with val := fun s => if s = 0 then .mem h1 else .unset }
  let a := shown (.untrack (.sig 0)) ρ1 o.1
  let w := act (.asgS false 0 (n 6)) ρ1 a.1
  let b := shown (.untrack (.sig 0)) ρ1 w.1
  (a.2.1, w.2.2 = [src 1], b.2.1, a.2.2)

#guard untracked = (some "5", true, some "6", [])

/-- The same with a tracked read: the tag depends on the signal, so it runs again. -/
def tracked : Option String × Bool × Option String × Bool :=
  let a := shown (.sig 0) ρ1 { S0 with val := fun s => if s = 0 then .mem h1 else .unset }
  let w := act (.asgS false 0 (n 6)) ρ1 a.1
  let b := shown (.sig 0) ρ1 w.1
  (a.2.1, w.2.2 = [src 1], b.2.1, a.2.2 = [src 1])

#guard tracked = (some "5", true, some "6", true)

end SvelteReactivity.Pkg00Front30.Examples
