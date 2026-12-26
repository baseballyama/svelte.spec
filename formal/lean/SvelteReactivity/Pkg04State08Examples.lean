/-
  Annex D.1, package 04-state-08: the hypotheses of the theorems of `Pkg04State08*.lean` are satisfiable, on the definitions of the
  executable, and the theorems apply to programs in which something happens.

  The memory `h` has the state proxies of `{ a: 1 }` (0), of a frozen `{ a: 1 }` (1), of an object with an accessor `acc` (2) and of the array `[1, 2]` (3).
  Three effects read `a`, test `'b' in p` and enumerate the keys of the first one.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-stateproxyhas, sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys.
-/
import SvelteReactivity.Pkg04State08Command
import SvelteReactivity.Pkg04State08Uniq
import SvelteReactivity.StateIntReach

namespace SvelteReactivity.Pkg04State08.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg04State08 SvelteReactivity.Pkg04State08.Cmd
open SvelteReactivity.StateExt.Cmd (XP O ObjD FnD tOracle lookupKey chain)
open SvelteReactivity.StateExt.TD (TGraph TReach treach_inv)
open SvelteReactivity.Pkg04State06 (EnvStays Ev StaysAt)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def num (n : Int) : XJ XP := .prim (.int n)
def kA : PKey := .str "a"
def kB : PKey := .str "b"
def kT : PKey := .str "toString"
def kAcc : PKey := .str "acc"

/-- %Object.prototype% with `toString`, a frozen object, and an object with an accessor. -/
def objs : List ObjD := [
  ⟨.other, none, true, [(kT, .data (num 0) true false true)], none, [], false, 0, none⟩,
  ⟨.plain, some 0, false, [(kA, .data (num 1) false true false)], none, [], false, 0, none⟩,
  ⟨.plain, some 0, true, [(.str "n", .data (num 1) true true true), (kAcc, .acc (some 0) (some 1) true true)], none, [], false, 0, none⟩]
def E : Env XP := envN objs [.getKey (.str "n"), .setKey (.str "n")] 0

theorem inv : E.inv = ecma E.O := rfl

theorem mem_keys (l : List (PKey × Desc XP)) (k : PKey) : (lookupKey l k).isSome = true ↔ ∃ d, (k, d) ∈ l := by
  induction l with
  | nil => simp [lookupKey]
  | cons a l ih =>
    obtain ⟨k', d⟩ := a
    unfold lookupKey
    by_cases h : k' = k
    · subst h; simp
    · simp only [h, ite_false, ih, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun ⟨d, hd⟩ => ⟨d, .inr hd⟩, fun ⟨d, hd⟩ => hd.elim (fun h2 => absurd h2.1.symm h) (fun h2 => ⟨d, h2⟩)⟩

theorem mem_three {α : Type} (l : List (PKey × α)) (q1 q2 q3 : PKey × α → Bool) (hq : ∀ p, q1 p = true ∨ q2 p = true ∨ q3 p = true) (k : PKey) :
    k ∈ (l.filter q1).map (·.1) ++ (l.filter q2).map (·.1) ++ (l.filter q3).map (·.1) ↔ ∃ d, (k, d) ∈ l := by
  simp only [List.mem_append, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ((⟨a, d, ⟨h, _⟩, rfl⟩ | ⟨a, d, ⟨h, _⟩, rfl⟩) | ⟨a, d, ⟨h, _⟩, rfl⟩) <;> exact ⟨d, h⟩
  · rintro ⟨d, h⟩
    rcases hq (k, d) with h1 | h1 | h1
    · exact .inl (.inl ⟨k, d, ⟨h, h1⟩, rfl⟩)
    · exact .inl (.inr ⟨k, d, ⟨h, h1⟩, rfl⟩)
    · exact .inr ⟨k, d, ⟨h, h1⟩, rfl⟩

theorem objs_ge (a : Nat) : objs[a + 3]? = none := rfl

/-- The objects of the input satisfy the laws of ordinary objects. -/
theorem laws : TLaws E.T := by
  refine ⟨fun a k d hd => ?_, fun a k => ?_, fun a k => ?_⟩
  · match a with
    | 0 | 1 | 2 =>
      simp only [E, envN, tOracle, objs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, chain] at hd ⊢
      rw [hd]; rfl
    | a + 3 => cases hd
  · match a with
    | 0 =>
      simp only [E, envN, tOracle, objs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, chain]
      cases lookupKey [(kT, Desc.data (num 0) true false true)] k <;> simp
    | 1 =>
      simp only [E, envN, tOracle, objs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, chain]
      cases lookupKey [(kT, Desc.data (num 0) true false true)] k <;> cases lookupKey [(kA, Desc.data (num 1) false true false)] k <;> simp
    | 2 =>
      simp only [E, envN, tOracle, objs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, chain]
      cases lookupKey [(kT, Desc.data (num 0) true false true)] k <;> cases lookupKey [(.str "n", Desc.data (num 1) true true true), (kAcc, .acc (some 0) (some 1) true true)] k <;> simp
    | a + 3 => simp [E, envN, tOracle, chain, objs_ge]
  · cases h : objs[a]? with
    | none => simp [E, envN, tOracle, h]
    | some o =>
      simp only [E, envN, tOracle, h, Option.elim, Option.bind_some]
      rw [mem_keys]
      exact mem_three _ _ _ _ (fun p => by rcases p with ⟨k | k | k, d⟩ <;> simp) k

theorem envGood : EnvGood E := ⟨fun _ _ _ => Good.pure _, fun _ => Good.throw _⟩
theorem envFresh : EnvFresh E := ⟨fun _ _ _ => FreshOp.pure _, fun _ => fun _ _ _ hf => hf⟩
theorem envStays : EnvStays E := ⟨fun _ _ _ h => .refl h, fun _ h => .refl h⟩

/-! ### The memory -/

def r0 : PR XP := ⟨.ho 0, [], 1, false, 0⟩
def r1 : PR XP := ⟨.ext 1, [], 2, false, 0⟩
def r2 : PR XP := ⟨.ext 2, [], 3, false, 0⟩
def r3 : PR XP := ⟨.ho 1, [(.length, 5)], 4, true, 0⟩
def h : H XP := ⟨[r0, r1, r2, r3], [.ord false [(kA, num 1)] 0, .ord true [(.idx 0, num 1), (.idx 1, num 2)] 2], 6, none, 0, false, [], [], [], []⟩
def σ : Nat → SV XP := fun i => match i with
  | 0 => .mem h | 1 | 2 | 3 | 4 => .ver 0 | 5 => .js (num 2) | _ => .unset

theorem prx_h {i : Nat} {r : PR XP} (hr : prxAt h i = some r) : (i = 0 ∧ r = r0) ∨ (i = 1 ∧ r = r1) ∨ (i = 2 ∧ r = r2) ∨ (i = 3 ∧ r = r3) := by
  match i with
  | 0 => cases hr; exact .inl ⟨rfl, rfl⟩
  | 1 => cases hr; exact .inr (.inl ⟨rfl, rfl⟩)
  | 2 => cases hr; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 3 => cases hr; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  | i + 4 => cases hr

theorem ok : Ok E h σ where
  wf := {
    pos := by decide
    prx := fun i r hr => by rcases prx_h hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    srcs := by decide
    nodup := by decide }
  fresh := {
    pos := by decide
    owned := fun s hs => by cases hs
    inits := fun s hs => by cases hs
    unset := fun s hs => by
      have : 6 ≤ s := hs
      match s, this with
      | s + 6, _ => rfl }

def eq : Nat → SV XP → SV XP → Bool := eq0
theorem eqs : ∀ s v w, eq s v w = svEq E.O v w := fun _ _ _ => rfl
theorem may (s : Nat) : MayWrite s h := mayWrite_of _ _ (.inl rfl)
theorem uniq0 : Uniq r0 := by simp [Uniq, r0]

theorem noSetter0 (k : PKey) : NoSetter E h r0 k := by
  intro g f e c hd
  have : tGop E h.objs r0.target k = (propOf [(kA, num 1)] k).map (fun v => .data v true true true) := by simp [tGop, h, r0]
  rw [this] at hd
  cases hp : propOf [(kA, num 1)] k <;> rw [hp] at hd <;> cases hd

/-! ### One operation -/

example := get_missing (eq := eq) laws ok (o := .prx 0) (i := 0) (r := r0) rfl rfl (k := kB) (.inr ⟨rfl, rfl⟩)
/-- `p.a = {...}`: the object 0 is proxyable, and a number is not. -/
example := set_deep (eq := eq) eqs ok (o := .prx 0) (i := 0) (r := r0) rfl rfl (may _) (k := kA) (by decide) (.inr (.inl rfl)) (noSetter0 _) (.ho 0)
example : Proxyable E h (.ho 0) ∧ ¬ Proxyable E h (num 1) := ⟨⟨rfl, .inl rfl⟩, by rintro ⟨_, h | h⟩ <;> cases h⟩
example := (set_accessor (eq := eq) inv eqs ok (i := 2) (r := r2) rfl (may _) (k := kAcc) (by decide) (g := some 0) (f := 1) rfl (num 5)).1 rfl
/-- An assignment of a frozen property throws for another value and does nothing for the same one. -/
example : setValY E (.prx 1) kA (num 2) h = .ret (.err .typeError h) ∧ setValY E (.prx 1) kA (num 1) h = .ret (.ok () h) := by
  have := set_non_writable (E := E) inv (h := h) (o := .prx 1) (i := 1) rfl (r := r1) rfl (may _) (k := kA) (by decide) rfl (x := num 1) (e := true) (c := false) rfl
  exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
example : ∃ w h' A σ', (evalE E J [(0, .prx 0)] (.asg (.var 0) kA (.obj false)) h).exec eq σ = (.ok w h', A, σ') ∧ w = .ho 2 := ⟨_, _, _, _, rfl, rfl⟩
/-- `p.toString = 5`: the property is inherited and writable. -/
example := set_inherited (eq := eq) laws inv eqs ok (o := .prx 0) (i := 0) (r := r0) rfl rfl (may _) (k := kT) (by decide) rfl rfl rfl rfl (x := num 0) (e := false) (c := true) rfl (num 5)
/-- The same on the frozen target, which is not extensible. -/
example : setValY E (.prx 1) kT (num 5) h = .ret (.ok () h) :=
  set_inherited_ignored inv rfl (r := r1) rfl (may _) (by decide) rfl rfl rfl (.inl rfl) _
example := define_fixed (E := E) (h := h) (i := 0) (r := r0) rfl kB (d := { value := some (num 1), e := some false }) (.inr (.inr (.inl rfl)))
/-- `Object.freeze(p)`: the key `a` is configurable, so the error is `state_descriptors_fixed`. -/
example : ∃ h' A, (freezeY E 0 h).exec eq σ = (.err (.rt "state_descriptors_fixed") h', A, σ) := by
  obtain ⟨x, h', A, e, _, _, h2⟩ := freeze_throws (eq := eq) laws inv ok (i := 0) (r := r0) rfl (k := kA) (ks := []) uniq0 rfl
  rw [h2 rfl (fun d hd => by cases hd; rfl)] at e
  exact ⟨h', A, e⟩
example := define_value (eq := eq) laws eqs ok (o := .prx 2) (i := 2) (r := r2) rfl rfl (may _) (k := kAcc) (by decide) (d := { value := some (num 5) }) rfl rfl
example := delete_absent_after (eq := eq) inv eqs ok (o := .prx 0) (i := 0) (r := r0) rfl rfl uniq0 (may _) (k := kA) (.inr rfl) (fun d hd => by cases hd; exact ⟨rfl, rfl⟩)
example := delete_non_configurable (eq := eq) laws inv eqs ok (o := .prx 1) (i := 1) (r := r1) rfl rfl (may _) (k := kA) (d := .data (num 1) false true false) rfl rfl
example := delete_inherited (eq := eq) envGood envFresh laws inv eqs J ok (ρ := [(0, .prx 0)]) (x := 0) (i := 0) (r := r0) rfl rfl (may _) (k := kT) (by decide) rfl rfl
/-- After `p.b = 1`, `b` is the last key and has the descriptor of an ordinary property. -/
example : ∃ h' σ' r', prxAt h' 0 = some r' ∧ keysNow E h' σ' r' = [kA, kB] ∧ ∃ l, Reads eq (vGop E (.prx 0) kB) h' σ' (some (.data (num 1) true true true)) h' l := by
  obtain ⟨s, pv, h', σ', _, w⟩ := set_run (eq := eq) eqs ok (o := .prx 0) (i := 0) rfl (r := r0) rfl (may _) (k := kB) (by decide) (.inr (.inr ⟨rfl, rfl⟩)) (noSetter0 _) (num 1)
  obtain ⟨u, l, h1, h2, h3⟩ := w.descriptor (eq := eq) inv (o := .prx 0) rfl rfl rfl
  refine ⟨h', σ', _, w.slot.rec_, w.keys_new laws ok rfl uniq0 rfl rfl (fun n h => (by cases h)), l, ?_⟩
  rw [w.kept (by rintro ⟨_, h | h⟩ <;> cases h)] at h1
  rcases h1 with rfl | h1
  · exact h3
  · cases u with
    | prim p => have : p = .int 1 := by simpa [xjEq, E, envN, O, num, Eq.comm] using h1
                subst this; exact h3
    | _ => cases h1
example := ownkeys_order (eq := eq) laws (h := h) (σ := σ) (o := .prx 0) (i := 0) (r := r0) rfl rfl uniq0
/-- `list.length = 1` removes the index 1. -/
example := length_run (eq := eq) envGood envFresh laws eqs ok (o := .prx 3) (i := 3) (r := r3) rfl rfl (may _) rfl (ls := 5) rfl (by decide) (by intro a b c d hd; cases hd) (p := .int 1) (n := 1) rfl

/-! ### The machine -/

/-- The effects: `print(p.a)`, `print('b' in p)`, `print(Reflect.ownKeys(p))`, `print(list[1])`. -/
def g : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (match e with
      | 0 => M.bind (vGet E (.prx 0) kA) (fun v => printL (J.value v))
      | 1 => M.bind (vHas E (.prx 0) kB) (fun b => printL (J.value (.prim (.bool b))))
      | 2 => M.bind (vOwnKeys E (.prx 0)) (fun ks => printL (J.keys ks))
      | _ => M.bind (vGet E (.prx 3) (.idx 1)) (fun v => printL (J.value v))), 4, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩
def st0 : St (SV XP) := init g σ

theorem acyclic : g.Acyclic := fun _ => trivial
theorem std : g.Std := ⟨rfl, fun _ _ _ _ hv hw => by obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩
theorem cells : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v := by
  intro v w h
  cases w with
  | mem u => have : v = u := by simpa [Graph.srcEquals, g, eq0, svEq] using h
             rw [this]
  | _ => cases h

theorem printL_good (s : String) : StateExt.Good E (printL s : M XP Unit) := fun h hw => ⟨⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩, ⟨fun _ r hr => ⟨r, hr, rfl, rfl, rfl, fun _ h => h⟩, fun _ o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩⟩
theorem printL_fresh (s : String) : FreshOp (printL s : M XP Unit) := fun _ _ _ hf => ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩
theorem printL_stays (s : String) : Ev StaysAt (printL s : M XP Unit) := fun h => ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem tgraph : TGraph E 0 g where
  eff := fun e => by
    refine ⟨.effect, _, rfl, ?_⟩
    split
    · exact ⟨.bind (fresh_vGet envFresh _ _) (fun _ => printL_fresh _), .bind (good_vGet envGood _ _) (fun _ => printL_good _)⟩
    · exact ⟨.bind (fresh_vHas envFresh _ _) (fun _ => printL_fresh _), .bind (good_vHas envGood _ _) (fun _ => printL_good _)⟩
    · exact ⟨.bind (fresh_vOwnKeys envFresh _) (fun _ => printL_fresh _), .bind (good_vOwnKeys envGood _) (fun _ => printL_good _)⟩
    · exact ⟨.bind (fresh_vGet envFresh _ _) (fun _ => printL_fresh _), .bind (good_vGet envGood _ _) (fun _ => printL_good _)⟩
  teardown := fun _ _ _ h => by cases h
  cell := cells

/-- `get_depends`, `has_depends` and `keys_depends` for the first runs of the effects 0, 1 and 2, each of which depends on nothing else. -/
example : ∃ s, sigs ((runEff g 0 st0).effDeps 0) = [Sig.src s] ∧ Reader (runEff g 0 st0) 0 0 (some kA) s := by
  obtain ⟨s, h1, h2⟩ := get_depends laws rfl cells (fun _ => printL_stays _) (e := 0) (kd := .effect) (o := .prx 0) (k := kA) (g := g) rfl (st := st0) (h := h) rfl ok (i := 0) rfl (r := r0) rfl (by decide) (.inr (.inr rfl))
  exact ⟨s, h2 (fun _ _ _ => rfl), h1⟩
example : ∃ s, sigs ((runEff g 1 st0).effDeps 1) = [Sig.src s] ∧ Reader (runEff g 1 st0) 1 0 (some kB) s := by
  obtain ⟨s, h1, h2⟩ := has_depends laws rfl cells (fun _ => printL_stays _) (e := 1) (kd := .effect) (o := .prx 0) (k := kB) (g := g) rfl (st := st0) (h := h) rfl ok (i := 0) rfl (r := r0) rfl (by decide) (.inr (.inl rfl))
  exact ⟨s, h2 (fun _ _ _ => rfl), h1⟩
example : sigs ((runEff g 2 st0).effDeps 2) = [Sig.src 1] ∧ Reader (runEff g 2 st0) 2 0 none 1 := by
  obtain ⟨h1, h2⟩ := keys_depends (E := E) rfl cells (fun _ => printL_stays _) (e := 2) (kd := .effect) (o := .prx 0) (g := g) rfl (st := st0) (h := h) rfl (i := 0) rfl (r := r0) rfl (by decide)
  exact ⟨h2 (fun _ _ _ => rfl), h1⟩

/-- The state after the first flush. -/
def st1 : St (SV XP) := match flush g 9 st0 with | .ok st' => st' | _ => st0
def h1 : H XP := memOf st1
def q0 : PR XP := h1.prx.getD 0 r0
def q3 : PR XP := h1.prx.getD 3 r0

theorem world : World E g st1 h1 := by
  have a : SReach g st1 ∧ TReach E 0 g st1 := by
    have b : SReach g st0 ∧ TReach E 0 g st0 := ⟨.init σ h rfl, .init σ h rfl ok.wf ok.fresh (Nat.zero_le _)⟩
    unfold st1
    split
    · rename_i st' hf; exact ⟨.flushOk 9 b.1 hf, .flushOk 9 b.2 hf⟩
    · exact b
  obtain ⟨⟨m, c1, c2, c3, _⟩, _⟩ := treach_inv tgraph a.2
  have : h1 = m := by unfold h1 memOf; rw [c1]
  exact ⟨acyclic, std, fun _ _ _ => rfl, a.1, by rw [this]; exact c1, by rw [this]; exact ⟨c2, c3⟩⟩
theorem awake (e : Nat) (he : e < 4) : Awake g st1 e := by
  match e, he with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem at0 : prxAt h1 0 = some q0 := by decide +kernel
theorem at3 : prxAt h1 3 = some q3 := by decide +kernel
theorem reader0 : Reader st1 0 0 (some kA) 6 := ⟨by decide +kernel, h1, q0, world.mem, at0, by decide +kernel⟩
theorem reader1 : Reader st1 1 0 (some kB) 7 := ⟨by decide +kernel, h1, q0, world.mem, at0, by decide +kernel⟩
theorem reader2 : Reader st1 2 0 none 1 := ⟨by decide +kernel, h1, q0, world.mem, at0, by decide +kernel⟩
theorem reader3 : Reader st1 3 3 (some (.idx 1)) 8 := ⟨by decide +kernel, h1, q3, world.mem, at3, by decide +kernel⟩
theorem noSetter1 (k : PKey) : NoSetter E h1 q0 k := by
  have ht : q0.target = .ho 0 := by decide +kernel
  have ho : h1.objs = h.objs := by decide +kernel
  intro g f e c hd
  rw [ht, ho] at hd
  exact noSetter0 k g f e c hd
theorem settable (k : PKey) (hk : (srcOf q0.sources k).isSome = true) : Settable E h1 q0 k := .inl hk

/-- `p.a = 5` runs effect 0 again, `p.b = 1` the effects 1 and 2; `p.a = 5` does not run them. -/
example : 0 ∈ (topRun g (top (setValY E (.prx 0) kA (num 5))) st1).sched :=
  set_reruns world (awake 0 (by decide)) reader0 rfl at0 (by decide +kernel) (settable _ (by decide +kernel)) (noSetter1 _)
    (.inl ⟨rfl, by rintro - (h | h) <;> revert h <;> decide +kernel, by
      have : Pkg04State05.cur h1 st1.src.val 6 = .js (num 1) := by decide +kernel
      intro n hn; rw [this] at hn; cases hn⟩)
example : 1 ∈ (topRun g (top (setValY E (.prx 0) kB (num 1))) st1).sched ∧ 2 ∈ (topRun g (top (setValY E (.prx 0) kB (num 1))) st1).sched :=
  ⟨set_reruns world (awake 1 (by decide)) reader1 rfl at0 (by decide +kernel) (settable _ (by decide +kernel)) (noSetter1 _) (hit_missing world reader1 at0 (.inl rfl) (by decide +kernel) _),
    set_reruns world (awake 2 (by decide)) reader2 rfl at0 (by decide +kernel) (settable _ (by decide +kernel)) (noSetter1 _) (hit_missing world reader2 at0 (.inr rfl) (by decide +kernel) _)⟩
example : 2 ∈ (topRun g (top (defineY E 0 kB { value := some (.ho 0) })) st1).sched :=
  define_reruns world (awake 2 (by decide)) reader2 at0 (by decide +kernel) rfl rfl (hit_missing world reader2 at0 (.inr rfl) (by decide +kernel) _)
example : 0 ∈ (topRun g (top (delVal E (.prx 0) kA)) st1).sched ∧ 2 ∈ (topRun g (top (delVal E (.prx 0) kA)) st1).sched :=
  ⟨delete_reruns world (awake 0 (by decide)) reader0 rfl at0 (.inl (by decide +kernel)) (.inl ⟨rfl, by decide +kernel⟩),
    delete_reruns world (awake 2 (by decide)) reader2 rfl at0 (.inl (by decide +kernel)) (.inr rfl)⟩
example : 0 ∉ (topRun g (top (setValY E (.prx 0) kB (num 1))) st1).sched := by
  intro hs
  have hd : ∀ d ∈ st1.effDeps 0, d.sig = .src 6 := by decide +kernel
  have := other_quiet world (e := 0) (o := .prx 0) rfl at0 (k := kB) (by decide +kernel) (noSetter1 _) (num 1)
    (fun d hm => ⟨some kA, 6, hd d hm, by decide +kernel, .inl ⟨kA, rfl, by decide, by rintro ⟨h, _⟩; revert h; decide +kernel⟩⟩) hs
  revert this; decide +kernel
/-- `list.length = 1` runs the effect again that reads `list[1]`. -/
example : 3 ∈ (topRun g (top (setValY E (.prx 3) .length (.prim (.int 1)))) st1).sched :=
  length_reruns envGood envFresh laws world (awake 3 (by decide)) reader3 (o := .prx 3) rfl at3 (by decide +kernel) (ls := 5) (by decide +kernel) (by decide +kernel)
    (by
      have ht : q3.target = .ho 1 := by decide +kernel
      have ho : h1.objs = h.objs := by decide +kernel
      intro a b c d hd; rw [ht, ho] at hd; cases hd)
    (n := 1) (fun _ => rfl) (.inr ⟨1, by decide, by decide +kernel, by decide +kernel, .inl rfl⟩)

/-- `'acc' in p` in an effect reads nothing when `acc` is an accessor of the target: the condition of `has_depends` is needed, and `delete p.acc` does not run the
  effect again. The algorithm of sec-stateproxyhas says so; the sentence of req state.proxy.has has no such exception. -/
example : Reads eq (phas E 2 kAcc) (startRun .effect h) σ true (startRun .effect h) [] := has_untracked (r := r2) rfl rfl (.inr ⟨rfl, rfl⟩) σ

/-! ### The other cases -/

/-- The inherited `toString` is read without a source. -/
example : Reads eq (vGet E (.prx 0) kT) h σ (num 0) h [] := untracked_get (o := .prx 0) (i := 0) rfl (r := r0) rfl rfl rfl (.inr ⟨rfl, true, false, true, rfl⟩) σ
/-- `delete` of the property of the frozen object. -/
example := delete_not_extensible (eq := eq) laws inv eqs ok (o := .prx 1) (i := 1) (r := r1) rfl rfl (may _) (k := kA) (d := .data (num 1) false true false) rfl rfl
/-- `Object.defineProperty(list, 'length', { value: 1 })`. -/
example := define_length_run (eq := eq) envGood envFresh laws eqs ok (i := 3) (r := r3) rfl (may _) rfl (ls := 5) rfl (by decide) (by intro a b c d hd; cases hd) (d := { value := some (num 1) }) rfl (p := .int 1) rfl (n := 1) rfl
theorem noSetter3 : NoSetter E h1 q3 .length := by
  have ht : q3.target = .ho 1 := by decide +kernel
  have ho : h1.objs = h.objs := by decide +kernel
  intro a b c d hd; rw [ht, ho] at hd; cases hd
example : 3 ∈ (topRun g (top (defineY E 3 .length { value := some (num 1) })) st1).sched :=
  define_length_reruns envGood envFresh laws world (awake 3 (by decide)) reader3 at3 (by decide +kernel) (ls := 5) (by decide +kernel) (by decide +kernel) noSetter3 rfl (p := .int 1) rfl
    (n := 1) (fun _ => rfl) (.inr ⟨1, by decide, by decide +kernel, by decide +kernel, .inl rfl⟩)
/-- `list.length = 2`, or a larger length, does not run the effect that reads `list[1]`. -/
example : 3 ∉ (topRun g (top (setValY E (.prx 3) .length (.prim (.int 5)))) st1).sched := by
  intro hs
  have hd : ∀ d ∈ st1.effDeps 3, d.sig = .src 8 := by decide +kernel
  have := length_quiet envGood envFresh laws world (e := 3) (o := .prx 3) rfl at3 (by decide +kernel) (ls := 5) (by decide +kernel) (by decide +kernel) noSetter3 (n := 5) (fun _ => rfl)
    (fun d hm => ⟨.idx 1, 8, hd d hm, by decide +kernel, by decide, fun m hm h5 => by cases hm; exact absurd h5 (by decide)⟩) hs
  revert this; decide +kernel

/-! A proxy of the object with the accessor `acc`, which was deleted through the proxy: `acc` has the source 2. The effects read `p.acc` and enumerate the keys. -/

def rA : PR XP := ⟨.ext 2, [(kAcc, 2)], 1, false, 0⟩
def hA : H XP := ⟨[rA], [], 3, none, 0, false, [], [], [], []⟩
def σA (w : SV XP) : Nat → SV XP := fun i => match i with | 0 => .mem hA | 1 => .ver 1 | 2 => w | _ => .unset
theorem okA (w : SV XP) : Ok E hA (σA w) where
  wf := {
    pos := by decide
    prx := fun i r hr => by
      match i with
      | 0 => cases hr; rfl
      | i + 1 => cases hr
    srcs := by decide
    nodup := by decide }
  fresh := {
    pos := by decide
    owned := fun s hs => by cases hs
    inits := fun s hs => by cases hs
    unset := fun s hs => by
      have : 3 ≤ s := hs
      match s, this with
      | s + 3, _ => rfl }
/-- After `p.acc = 7`, which stores the value, the descriptor is that of an ordinary property. -/
example := descriptor_readded (eq := eq) inv (h := hA) (σ := σA (.js (num 7))) (o := .prx 0) (i := 0) rfl (r := rA) rfl (k := kAcc) (s := 2) rfl (.inr ⟨some 0, some 1, true, rfl⟩) (by decide)

def gA : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (match e with
      | 0 => M.bind (vGet E (.prx 0) kAcc) (fun v => printL (J.value v))
      | _ => M.bind (vOwnKeys E (.prx 0)) (fun ks => printL (J.keys ks))), 2, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩
theorem tgraphA : TGraph E 0 gA where
  eff := fun e => by
    refine ⟨.effect, _, rfl, ?_⟩
    split
    · exact ⟨.bind (fresh_vGet envFresh _ _) (fun _ => printL_fresh _), .bind (good_vGet envGood _ _) (fun _ => printL_good _)⟩
    · exact ⟨.bind (fresh_vOwnKeys envFresh _) (fun _ => printL_fresh _), .bind (good_vOwnKeys envGood _) (fun _ => printL_good _)⟩
  teardown := fun _ _ _ h => by cases h
  cell := cells
def stA0 : St (SV XP) := init gA (σA .missing)
def stA : St (SV XP) := match flush gA 9 stA0 with | .ok st' => st' | _ => stA0
theorem worldA : World E gA stA (memOf stA) := by
  have a : SReach gA stA ∧ TReach E 0 gA stA := by
    have b : SReach gA stA0 ∧ TReach E 0 gA stA0 := ⟨.init _ hA rfl, .init _ hA rfl (okA .missing).wf (okA .missing).fresh (Nat.zero_le _)⟩
    unfold stA
    split
    · rename_i st' hf; exact ⟨.flushOk 9 b.1 hf, .flushOk 9 b.2 hf⟩
    · exact b
  obtain ⟨⟨m, c1, c2, c3, _⟩, _⟩ := treach_inv tgraphA a.2
  have : memOf stA = m := by unfold memOf; rw [c1]
  exact ⟨fun _ => trivial, ⟨rfl, fun _ _ _ _ hv hw => by obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩, fun _ _ _ => rfl, a.1, by rw [this]; exact c1, by rw [this]; exact ⟨c2, c3⟩⟩
theorem atA : prxAt (memOf stA) 0 = some rA := by decide +kernel
/-- `p.acc = 7` calls the setter and runs both effects again. -/
example : 0 ∈ (topRun gA (top (setValY E (.prx 0) kAcc (num 7))) stA).sched ∧ 1 ∈ (topRun gA (top (setValY E (.prx 0) kAcc (num 7))) stA).sched := by
  have r0 : Reader stA 0 0 (some kAcc) 2 := ⟨by decide +kernel, _, rA, worldA.mem, atA, rfl⟩
  have r1 : Reader stA 1 0 none 1 := ⟨by decide +kernel, _, rA, worldA.mem, atA, rfl⟩
  have hm : had E (memOf stA) stA.src.val rA kAcc = false := by decide +kernel
  exact ⟨set_reruns_setter envGood envFresh envStays worldA ⟨by decide, by decide +kernel, by decide +kernel⟩ r0 rfl atA (by decide) rfl (a := some 0) (fn := 1) (en := true) (c := true) rfl
      (hit_missing worldA r0 atA (.inl rfl) hm _) (fun h => by cases h),
    set_reruns_setter envGood envFresh envStays worldA ⟨by decide, by decide +kernel, by decide +kernel⟩ r1 rfl atA (by decide) rfl (a := some 0) (fn := 1) (en := true) (c := true) rfl
      (hit_missing worldA r1 atA (.inr rfl) hm _) (fun _ => by
        have : ((((setValY E (.prx 0) kAcc (num 7) (endRun (memOf stA))).exec gA.srcEquals stA.src.val).1 matches .ok _ _) : Bool) = true := by decide +kernel
        unfold Pkg04State06.Done
        split at this
        · rename_i a b h; exact ⟨a, b, h⟩
        · cases this)⟩

end SvelteReactivity.Pkg04State08.Examples
