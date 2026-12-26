/-
  Annex D.1, package 14-element-directives-06: the hypotheses of the theorems can hold together. Each
  example builds a page with the functions that the command runs, and applies a theorem of the
  package to it.

  * `Nums`: a page over numbers, with an action whose parameter expression reads source 0 and whose
    `update` reads source 1, an attach tag whose expression reads source 2, and an attachment that reads
    source 3 and creates an effect that reads source 4.
  * `Ders`: the page of `Nums` whose code reads the deriveds 0, ..., 4 instead, where the derived `i` is the
    source `i` modulo 5. When a handler has written a source, no version of a derived has changed yet.
  * `Proxies`: a page whose parameter expression evaluates to the state proxy of `{ a: 1 }`.

  Clause references: sec-applyaction, sec-applyattachment, sec-deepreadstate.
-/
import SvelteReactivity.Pkg14ElementDirectives06Command
import SvelteReactivity.Pkg14ElementDirectives06Settled

namespace SvelteReactivity.Pkg14ElementDirectives06.Examples

open SvelteReactivity SvelteReactivity.XM

def isSettled {X : Type} : Status X → Bool
  | .settled => true
  | _ => false
theorem fineOf {X : Type} {r : Status X} (hr : isSettled r = true) : r.Fine := by
  intro x hx; rw [hx] at hr; cases hr

namespace Nums

/-- Reads a source with Get, then runs `k`. -/
def rd (i : Nat) (k : Nat → Code Nat String) : Code Nat String :=
  .get (.src i) (fun r => match r with | .ok v => k v | .error x => .throw x)

/-- The page has no deriveds. -/
def g : XGraph Nat String Unit := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }

/-- The functions of the page. The value 9 of the parameter makes `update` throw, and 3 stands for an object. -/
def h : Host Nat String where
  orphan := "effect_orphan"
  truthy := fun v => decide (v ≠ 0)
  nullish := fun v => decide (v = 0)
  strictEq := fun a b => decide (a = b)
  isObj := fun v => decide (v = 3)
  undef := 0
  action := fun _ _ _ => .effect (rd 4 (fun _ => .ret 0)) (.payload true (fun v => if v = 9 then .throw "boom" else rd 1 (fun _ => .ret 0)) true (.ret 0))
  attach := fun _ _ => rd 3 (fun _ => .effect (rd 4 (fun _ => .ret 0)) (.fn (.ret 0)))
  deep := fun v => .ret v

/-- The directives. -/
def dirs : List (Dir Nat String) := [.use (.ret 1) (some (rd 0 .ret)), .attach (rd 2 .ret)]
/-- Every source holds 1. -/
def start : Page Nat String Unit := mount g h (fun _ => 1) dirs 7 false
/-- The page after its first flush. -/
def p0 : Page Nat String Unit := start.runOps g h [.flush 3]
/-- An event handler writes a source. -/
def wr (i v : Nat) : Op Nat String := .handler (.set i v (.ret 0))

theorem acyclic : g.Acyclic := by intro k; trivial

theorem ready (ops : List (Op Nat String)) (ha : (start.runOps g h ops).alive = true) : Ready g h (start.runOps g h ops) :=
  ready_reach h acyclic _ _ _ _ ops ha

/-- `Ready`, for a page that an event handler has changed. -/
example : Ready g h (start.runOps g h [.flush 3, wr 0 2]) := ready _ (by decide +kernel)

/-- The law of IsStrictlyEqual of `use_update_tracked`. -/
theorem objLaw : ∀ a b, h.strictEq a b = true → h.isObj a = h.isObj b := by
  intro a b hab; simp only [h, decide_eq_true_eq] at hab; rw [hab]

/-- The state of the first directive, an action that has been applied with `update`. -/
def app (p : Page Nat String Unit) : App Nat String × Upd Nat String :=
  match (p.dirs[0]?).map Prod.snd with
  | some (DSt.use (some a)) => (a, a.upd.getD ⟨fun _ => .ret 0, none, [], []⟩)
  | _ => (⟨0, [], none, none, []⟩, ⟨fun _ => .ret 0, none, [], []⟩)

/-- The state of the second directive, an attach tag, and its attachment. -/
def att (p : Page Nat String Unit) : Att Nat String × Eff Nat String :=
  match (p.dirs[1]?).map Prod.snd with
  | some (DSt.att a) => (a, a.child.getD (.mk 0 .user (.ret 0) false [] none []))
  | _ => (⟨false, [], 0, none⟩, .mk 0 .user (.ret 0) false [] none [])

/-- After a write of source 0, of source 2 and of source 3. -/
def p1 : Page Nat String Unit := start.runOps g h [.flush 3, wr 0 2]
def p3 : Page Nat String Unit := start.runOps g h [.flush 3, wr 2 2]
def p4 : Page Nat String Unit := start.runOps g h [.flush 3, wr 3 2]

/-- After a write of source 4. -/
def p5 : Page Nat String Unit := start.runOps g h [.flush 3, wr 4 2]

theorem r5 : Ready g h p5 := ready _ (by decide +kernel)
theorem r1 : Ready g h p1 := ready _ (by decide +kernel)
theorem r3 : Ready g h p3 := ready _ (by decide +kernel)
theorem r4 : Ready g h p4 := ready _ (by decide +kernel)

theorem fine {p : Page Nat String Unit} {n : Nat} (hs : (p.flush g h n).2 = .settled) : (p.flush g h n).2.Fine := by
  intro x hx; rw [hs] at hx; cases hx

/-- `use_update`: the parameter changed from 1 to 2, and `update` is called once, with 2. -/
example : ∃ v vs, proj 0 (since p1.m (p1.flush g h 3).1.m) = trace h 0 1 none (v :: vs) := by
  obtain ⟨v, vs, _, _, _, e⟩ := use_update h acyclic r1 (j := 0) (ref := .ret 1) (pc := rd 0 .ret) (a := (app p1).1) (u := (app p1).2)
    (by rfl) (by rfl) (by decide +kernel) (n := 2) (fine (by rfl))
  exact ⟨v, vs, e⟩

/-- `use_update_only`: a write of source 3, which the update effect did not read. -/
example : proj 0 (since p0.m (p0.runOps g h [wr 3 5, .flush 3]).m) = [] :=
  use_update_only h acyclic (ready _ (by decide +kernel)) (j := 0) (ref := .ret 1) (pc := rd 0 .ret) (a := (app p0).1) (u := (app p0).2)
    (by rfl) (by rfl) _ (by decide +kernel) (by unfold Same; decide +kernel)

/-- `use_update_throws`: the parameter is 9, for which `update` throws. -/
example : let p := start.runOps g h [.flush 3, wr 0 9]; p.flush g h 3 = ((p.round g h).fail g h "boom", .failed "boom") :=
  use_update_throws h acyclic (ready [.flush 3, wr 0 9] (by decide +kernel)) (j := 0) (ref := .ret 1) (pc := rd 0 .ret)
    (a := (app (start.runOps g h [.flush 3, wr 0 9])).1) (u := (app (start.runOps g h [.flush 3, wr 0 9])).2)
    (by rfl) (by rfl) (by rfl) (by decide +kernel) ⟨9, 9, by rfl, by decide +kernel, by rfl, by rfl⟩ 2

/-- `attach_change_dep`: source 2 changed. -/
example : ∃ f m0, (exec g h true false (rd 2 .ret) [] [] m0).res.toVal = .ok f ∧ VerStep p3.m.ds m0.ds := by
  obtain ⟨f, m0, _, e1, e2, _⟩ := attach_change_dep h acyclic r3 (j := 1) (e := rd 2 .ret) (a := (att p3).1) (by rfl) (by decide +kernel) (n := 2) (fine (by rfl))
  exact ⟨f, m0, e2, e1⟩

/-- The memory in which the page starts. -/
def m0 : Mem Nat String Unit := ⟨DS.init (fun _ => 1), 0, [], none, 0⟩

/-- `attach_change`: the attachment expression read source 2, which then changed. -/
example : ∃ f, h.strictEq f 1 = false ∧ ∀ k ∈ (att p3).2.ids, Killed k (since p3.m (p3.flush g h 3).1.m) := by
  have hc : ReadChanged g h false (rd 2 .ret) (att p3).1.deps (.src 2) p3.m.ds :=
    ⟨m0, init_inv g _, by rfl, by decide +kernel, show VerStep (DS.init _) (setS g 2 2 (DS.init _)) from set_vs (init_inv g _) 2 2, by decide +kernel⟩
  obtain ⟨f, m1, rest, e1, e2, e3⟩ := attach_change h acyclic r3 (j := 1) (e := rd 2 .ret) (a := (att p3).1) (by rfl) hc (n := 2) (fine (by rfl))
  rcases e3 with ⟨a1, a2⟩ | ⟨a1, a2, _⟩
  · exfalso
    have : proj 1 (since p3.m (p3.flush g h 3).1.m) = .expr 1 2 :: (proj 1 (since p3.m (p3.flush g h 3).1.m)).tail := by rfl
    rw [this] at a2; cases a2
    exact absurd a1 (by decide +kernel)
  · exact ⟨f, a1, a2 _ (by rfl)⟩

/-- `attach_tracking`: the attachment read source 3, which then changed: it is called again. -/
example : ∃ n, Ev.run (.attach 1 1 7) n ∈ since p4.m (p4.flush g h 3).1.m := by
  have hc : ReadChanged g h true (h.attach (att p4).1.cur p4.el) (att p4).2.deps (.src 3) p4.m.ds :=
    ⟨m0, init_inv g _, by rfl, by decide +kernel, show VerStep (DS.init _) (setS g 3 2 (DS.init _)) from set_vs (init_inv g _) 3 2, by decide +kernel⟩
  obtain ⟨rest, e⟩ := attach_tracking h acyclic r4 (j := 1) (e := rd 2 .ret) (a := (att p4).1) (c := (att p4).2) (by rfl) (by rfl) hc (n := 2) (fine (by rfl))
  rcases e with ⟨pre, _, e⟩ | ⟨f, a1, e⟩
  · exact ⟨_, (List.mem_filter.mp (show _ ∈ proj 1 _ by rw [e]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))).1⟩
  · exfalso
    have : proj 1 (since p4.m (p4.flush g h 3).1.m) = .td (.attach 1 1 7) (att p4).2.id :: (proj 1 (since p4.m (p4.flush g h 3).1.m)).tail := by rfl
    rw [this] at e; cases e

/-- `attach_independent`: a write of source 0, which neither the attachment expression nor the attachment
  read. -/
example : proj 1 (since p0.m (p0.runOps g h [wr 0 5, .flush 3]).m) = [] :=
  (attach_independent h acyclic (ready _ (by decide +kernel)) (j := 1) (e := rd 2 .ret) (a := (att p0).1) (by rfl) _ (by decide +kernel) (by rfl)
    (by unfold Same; decide +kernel) (fun c hc => by
      have : (att p0).1.child = some (att p0).2 := by rfl
      rw [this] at hc; cases hc
      exact ⟨by rfl, by unfold Same; decide +kernel⟩)).1

/-- `attach_effect_independent` and `use_effect_runs`: source 4, which the effects that the attachment and the
  action created read, changed. -/
example :  proj 1 (since p5.m (p5.flush g h 3).1.m) = [] ∧ (∃ x ∈ nodesL (att p5).2.kids, Ran x.id (since p5.m (p5.flush g h 3).1.m) ∨ Killed x.id (since p5.m (p5.flush g h 3).1.m)) ∧
      ∃ x ∈ nodesL (app p5).1.below, Ran x.id (since p5.m (p5.flush g h 3).1.m) ∨ Killed x.id (since p5.m (p5.flush g h 3).1.m) := by
  have f : (p5.flush g h (2 + 1)).2.Fine := fine (by rfl)
  obtain ⟨e1, e2⟩ := attach_effect_independent h acyclic r5 (j := 1) (e := rd 2 .ret) (a := (att p5).1) (c := (att p5).2) (by rfl) (by rfl) f (by rfl)
    (by unfold Same; decide +kernel) (by rfl) (by unfold Same; decide +kernel)
  have e3 := (use_effect_runs h acyclic r5 (n := 2) (j := 0) (ref := .ret 1) (param := some (rd 0 .ret))).2 (app p5).1 (by rfl) f
  have k1 : (nodesL (att p5).2.kids).head? = some ((nodesL (att p5).2.kids).headD (att p5).2) := by rfl
  have k2 : (nodesL (app p5).1.below).head? = some ((nodesL (app p5).1.below).headD (att p5).2) := by rfl
  exact ⟨e1, ⟨_, List.mem_of_mem_head? k1, e2 _ (List.mem_of_mem_head? k1) (by decide +kernel)⟩,
    ⟨_, List.mem_of_mem_head? k2, e3 _ (List.mem_of_mem_head? k2) (by decide +kernel)⟩⟩

/-- `use_effect_created`: the call of the action creates one effect. -/
example : (applyUse g h 0 7 (.ret 1) (some (rd 0 .ret)) m0).1.kids.length = 1 := by
  have := use_effect_created (g := g) h 0 7 (.ret 1) (some (rd 0 .ret)) m0 (arg := some 1) (f := 1) (by rfl) (by rfl) (by rfl)
  have := congrArg List.length this
  rw [List.length_map] at this
  exact this.trans (by rfl)

/-- The functions of a page whose action creates no effect. -/
def k : Host Nat String := { h with action := fun _ _ _ => .payload true (fun _ => rd 1 (fun _ => .ret 0)) false (.ret 0) }
def startS : Page Nat String Unit := mount g k (fun _ => 1) [.use (.ret 1) (some (rd 0 .ret))] 7 false
/-- After a write of source 0, its flush, in which `update` ran and read source 1, and a write of source 1. -/
def p2 : Page Nat String Unit := startS.runOps g k [.flush 1, wr 0 3, .flush 1, wr 1 2]
/-- The page of `p2` before its second flush. -/
def q2 : Page Nat String Unit := startS.runOps g k [.flush 1, wr 0 3]
theorem rq : Ready g k q2 := ready_reach k acyclic _ _ _ _ _ (by decide +kernel)
theorem r2 : Ready g k p2 := ready_reach k acyclic _ _ _ _ _ (by decide +kernel)

/-- `use_update_tracked`: the last call `update(3)` read source 1, which then changed; the parameter is
  evaluated again and `update` called again with 3, which is an object here. -/
example : ∃ v, Ev.update 0 1 v ∈ since p2.m (p2.flush g k (2 + 1)).1.m := by
  have hc : (app p2).2.Changed g k 0 1 (rd 0 .ret) (.src 1) p2.m.ds :=
    ⟨q2.m, rq.good.1, Or.inr ⟨(app q2).2, by have : (app q2).2.kids = [] := by rfl
                                             rw [this]; trivial, by rfl, by decide +kernel,
      show VerStep q2.m.ds (setS g 1 2 q2.m.ds) from set_vs rq.good.1 1 2, by decide +kernel⟩⟩
  obtain ⟨v, vs, m0, _, e2, e3, e4, _⟩ := use_update_tracked k acyclic objLaw r2 (j := 0) (ref := .ret 1) (pc := rd 0 .ret) (a := (app p2).1) (u := (app p2).2)
    (by rfl) (by rfl) hc (n := 2) (fineOf (by decide +kernel))
  have t : proj 0 (since p2.m (p2.flush g k (2 + 1)).1.m) = [.param 0 3, .update 0 1 3] := by rfl
  rw [t] at e3
  have hv : v = 3 := by
    unfold trace at e3
    split at e3 <;> (injection e3 with e3 _; injection e3 with _ e3; exact e3.symm)
  exact ⟨v, e4 (by rw [hv]; rfl) (by simp [k, h])⟩

end Nums

namespace Ders

/-- Reads a derived with Get, then runs `k`. -/
def rd (i : Nat) (k : Nat → Code Nat String) : Code Nat String :=
  .get (.der i) (fun r => match r with | .ok v => k v | .error x => .throw x)
/-- The derived `i` is the source `i` modulo 5. -/
def g : XGraph Nat String Unit where
  fn := fun i => .read (.src i) (fun r => match r with | .ok v => .ret (v % 5) | .error x => .throw x)
  strictEq := fun a b => decide (a = b)
  stale := ()
  isError := fun _ => true
def h : Host Nat String := { Nums.h with
  action := fun _ _ _ => .effect (rd 4 (fun _ => .ret 0)) (.payload true (fun _ => rd 1 (fun _ => .ret 0)) true (.ret 0))
  attach := fun _ _ => rd 3 (fun _ => .effect (rd 4 (fun _ => .ret 0)) (.fn (.ret 0))) }
def start : Page Nat String Unit := mount g h (fun _ => 1) [.use (.ret 1) (some (rd 0 .ret)), .attach (rd 2 .ret)] 7 false

theorem acyclic : g.Acyclic := by
  intro k
  show XProg.Below k (.read (.src k) _)
  refine And.intro (fun j hj => by cases hj) (fun r => ?_)
  cases r <;> trivial

/-- The page after its first flush and a write of 2 to the source `i`. -/
def p (i : Nat) : Page Nat String Unit := start.runOps g h [.flush 3, .handler (.set i 2 (.ret 0))]
theorem ready (i : Nat) (hi : (p i).alive = true) : Ready g h (p i) := ready_reach h acyclic _ _ _ _ _ hi

/-- When the flush begins, no version that the update effect recorded has changed, so `use_update` does not
  apply. -/
example : ∀ x ∈ (Nums.app (p 0)).2.deps, (p 0).m.ds.curVer x.sig = x.ver := by decide +kernel

/-- Two results are different. -/
def ne : Except String Nat → Except String Nat → Bool
  | .ok a, .ok b => decide (a ≠ b)
  | _, _ => false
theorem differsOf {d : DS Nat String Unit} {l : List (Dep (Except String Nat))} (hl : l.any (fun x => ne (XM.get g x.sig d).2 x.val) = true) : Differs g d l := by
  obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp hl
  refine ⟨x, hx, fun he => ?_⟩
  rw [he] at hn
  cases hv : x.val <;> simp [hv, ne] at hn
theorem settledOf {X : Type} {r : Status X} (hr : isSettled r = true) : r = .settled := by cases r <;> simp_all [isSettled]

/-- The states of the two directives. -/
theorem dir0 {q : Page Nat String Unit} {d : Dir Nat String} {s : DSt Nat String} (hq : q.dirs[0]? = some (d, s))
    (hc : (match (q.dirs[0]?).map Prod.snd with | some (DSt.use (some a)) => a.upd.isSome | _ => false) = true) :
    q.dirs[0]? = some (d, .use (some (Nums.app q).1)) ∧ (Nums.app q).1.upd = some (Nums.app q).2 := by
  unfold Nums.app
  rw [hq] at hc ⊢
  match s, hc with
  | .use (some a), hc =>
    refine ⟨rfl, ?_⟩
    cases hu : a.upd with
    | none => simp [hu] at hc
    | some u => simp [hu]
theorem dir1 {q : Page Nat String Unit} {d : Dir Nat String} {s : DSt Nat String} (hq : q.dirs[1]? = some (d, s))
    (hc : (match (q.dirs[1]?).map Prod.snd with | some (DSt.att a) => a.child.isSome | _ => false) = true) :
    q.dirs[1]? = some (d, .att (Nums.att q).1) ∧ (Nums.att q).1.child = some (Nums.att q).2 := by
  unfold Nums.att
  rw [hq] at hc ⊢
  match s, hc with
  | .att a, hc =>
    refine ⟨rfl, ?_⟩
    cases hu : a.child with
    | none => simp [hu] at hc
    | some u => simp [hu]
theorem dirAt (i j : Nat) (hi : (p i).alive = true) {d : Dir Nat String} {s : DSt Nat String} (hs : start.dirs[j]? = some (d, s)) : ∃ s', (p i).dirs[j]? = some (d, s') := by
  obtain ⟨a1, a2⟩ := mount_ok (g := g) (R := Unit) h acyclic (fun _ => 1) [.use (.ret 1) (some (rd 0 .ret)), .attach (rd 2 .ret)] 7 false
  obtain ⟨s', hs', _⟩ := (runOps_ok h acyclic [.flush 3, .handler (.set i 2 (.ret 0))] start a1.good a2).1.live h hi hs
  exact ⟨s', hs'⟩
theorem use0 (i : Nat) (hi : (p i).alive = true) : ∃ s', (p i).dirs[0]? = some (.use (.ret 1) (some (rd 0 .ret)), s') := by
  obtain ⟨a1, _⟩ := mount_ok (g := g) (R := Unit) h acyclic (fun _ => 1) [.use (.ret 1) (some (rd 0 .ret)), .attach (rd 2 .ret)] 7 false
  obtain ⟨s, hs, _⟩ := a1.live h (j := 0) (by decide +kernel) rfl
  exact dirAt i 0 hi hs
theorem att1 (i : Nat) (hi : (p i).alive = true) : ∃ s', (p i).dirs[1]? = some (.attach (rd 2 .ret), s') := by
  obtain ⟨a1, _⟩ := mount_ok (g := g) (R := Unit) h acyclic (fun _ => 1) [.use (.ret 1) (some (rd 0 .ret)), .attach (rd 2 .ret)] 7 false
  obtain ⟨s, hs, _⟩ := a1.live h (j := 1) (by decide +kernel) rfl
  exact dirAt i 1 hi hs

/-- `use_update_settled`: the derived 0 has another value at the end of the flush. -/
example : ∃ v vs, proj 0 (since (p 0).m ((p 0).flush g h 3).1.m) = trace h 0 (Nums.app (p 0)).1.f (Nums.app (p 0)).2.prev (v :: vs) := by
  have hi : (p 0).alive = true := by decide +kernel
  obtain ⟨s, hs⟩ := use0 0 hi
  obtain ⟨d1, d2⟩ := dir0 hs (by decide +kernel)
  obtain ⟨v, vs, _, _, _, e⟩ := use_update_settled h acyclic (ready 0 hi) d1 d2 (n := 3) (settledOf (by decide +kernel)) (differsOf (by decide +kernel))
  exact ⟨v, vs, e⟩

/-- `attach_change_settled`, with the derived 2. -/
example : ∃ pre f l, proj 1 (since (p 2).m ((p 2).flush g h 3).1.m) = pre ++ l ∧
    Evaluated h 1 (p 2).el (Nums.att (p 2)).1.cur ((Nums.att (p 2)).1.child.map Eff.id) f l := by
  have hi : (p 2).alive = true := by decide +kernel
  obtain ⟨s, hs⟩ := att1 2 hi
  obtain ⟨d1, _⟩ := dir1 hs (by decide +kernel)
  obtain ⟨pre, f, l, _, _, _, _, e1, e2⟩ := attach_change_settled h acyclic (ready 2 hi) d1 (n := 3) (settledOf (by decide +kernel)) (differsOf (by decide +kernel))
  exact ⟨pre, f, l, e1, e2⟩

/-- `attach_tracking_settled`, with the derived 3, and `effects_settled`, with the derived 4: the effect
  that the attachment created. -/
example : Recalled h 1 (p 3).el (Nums.att (p 3)).1.cur (Nums.att (p 3)).2 (proj 1 (since (p 3).m ((p 3).flush g h 3).1.m)) := by
  have hi : (p 3).alive = true := by decide +kernel
  obtain ⟨s, hs⟩ := att1 3 hi
  obtain ⟨d1, d2⟩ := dir1 hs (by decide +kernel)
  exact attach_tracking_settled h acyclic (ready 3 hi) d1 d2 (n := 3) (settledOf (by decide +kernel)) (differsOf (by decide +kernel))
example : ∃ x ∈ (DSt.att (Nums.att (p 4)).1).nodes.tail, Ran x.id (since (p 4).m ((p 4).flush g h 3).1.m) ∨ Killed x.id (since (p 4).m ((p 4).flush g h 3).1.m) := by
  have hi : (p 4).alive = true := by decide +kernel
  obtain ⟨s, hs⟩ := att1 4 hi
  obtain ⟨d1, _⟩ := dir1 hs (by decide +kernel)
  have hk : (DSt.att (Nums.att (p 4)).1).nodes.tail.any (fun y => y.deps.any (fun x => ne (XM.get g x.sig ((p 4).flush g h 3).1.m.ds).2 x.val)) = true := by decide +kernel
  obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp hk
  exact ⟨x, hx, effects_settled h acyclic (ready 4 hi) d1 (n := 3) (settledOf (by decide +kernel)) x (List.mem_of_mem_tail hx) (differsOf hn)⟩

end Ders

namespace Proxies

open SvelteReactivity.StateExt
open SvelteReactivity.StateExt.Cmd (XP O tOracle stdInv)
open SvelteReactivity.Pkg14ElementDirectives06.Cmd (errName isObjV truthyV)

/-- No external objects; functions of the program return undefined. -/
def E : Env XP := { O := O, T := tOracle [], dev := true, fns := fun _ _ _ => M.pure .undef, toPrim := fun _ => M.throw .typeError, inv := stdInv }
def D : DOracle := ⟨fun a => decide (1000 ≤ a), fun _ => [], fun _ => none, fun _ => []⟩
def g : XGraph (SV XP) String Unit := { fn := fun _ => .ret (.js .undef), strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
def h : Host (SV XP) String where
  orphan := "effect_orphan"
  truthy := fun v => truthyV (decode v)
  nullish := fun v => decide (decode v = .undef)
  strictEq := fun a b => decide (a = b)
  isObj := fun v => isObjV (decode v)
  undef := .js .undef
  action := fun _ _ _ => .payload true (fun _ => .ret .missing) true (.ret .missing)
  attach := fun _ _ => .ret .missing
  deep := deepOf E D errName 4
/-- The memory with the state proxy of `{ a: 1 }`, whose [[Version]] is source 1. -/
def hp : H XP := ⟨[⟨.ho 0, [], 1, false, 0⟩], [.ord false [(.str "a", .prim (.int 1))] 0], 2, none, 0, false, [], [], [], [(1, .ver 0)]⟩
def vals : Nat → (SV XP) := fun i => if i = 0 then .mem hp else .unset
def pc : Code (SV XP) String := .ret (.js (.prx 0))
def start : Page (SV XP) String Unit := mount g h vals [.use (.ret (.js (.ext 1000))) (some pc)] 0 false
def p0 : Page (SV XP) String Unit := start.runOps g h [.flush 3]
def app (p : Page (SV XP) String Unit) : App (SV XP) String × Upd (SV XP) String :=
  match (p.dirs[0]?).map Prod.snd with
  | some (DSt.use (some a)) => (a, a.upd.getD ⟨fun _ => .ret .missing, none, [], []⟩)
  | _ => (⟨.missing, [], none, none, []⟩, ⟨fun _ => .ret .missing, none, [], []⟩)

theorem acyclic : g.Acyclic := by intro k; trivial
theorem ready : Ready g h p0 := ready_reach h acyclic _ _ _ _ [.flush 3] (by decide +kernel)

/-- The laws of ordinary objects, for an input without external objects. -/
theorem laws : TLaws E.T := by
  refine ⟨fun a k d hd => ?_, fun a k => ?_, fun a k => ?_⟩ <;> simp_all [E, tOracle, Cmd.chain]

/-- `EnvReads`: the functions of the program only read. -/
theorem envReads : EnvReads E := by
  intro f v args eq σ m ho _
  exact Wp.pure ⟨⟨ho, Later.refl E σ m⟩, fun x h' he => by cases he; intro i hi; cases hi⟩

def m0 : Mem (SV XP) String Unit := ⟨DS.init vals, 0, [], none, 0⟩
/-- The deep read of the first run of the update effect. -/
def dr := (deepReadState E D 4 (.prx 0) (startRun .effect hp)).exec g.srcEquals vals
def h' : H XP := dr.1.mem

theorem last : LastRun E D g h 4 0 (app p0).1.f pc (app p0).2 (.prx 0) hp h' vals (gets dr.2.1) p0.m.ds where
  run := ⟨m0, m0, dr.2.1, match dr.1 with | .ok l _ => l | _ => [], init_inv g _, by rfl, by rfl, by rfl, by rfl, by rfl,
    Or.inl ⟨_, _, rfl, by rfl, by rfl, show VerStep p0.m.ds p0.m.ds from VerStep.refl (curVer_le ready.good.1)⟩⟩

/-- `Ok`: the memory in which the update effect ran. -/
theorem ok : Ok E vals (startRun .effect hp) where
  rx := rfl
  untrack := rfl
  owned := rfl
  born := fun i r hr => by
    match i with
    | 0 => cases hr; rfl
    | i + 1 => cases hr
  fresh := fun s hs => by
    have : s ≠ 0 := by intro he; subst he; exact absurd hs (by decide)
    unfold vals; rw [ite_eq_right this]
  inits := by decide +kernel
  srcs := fun i r hr => by
    match i with
    | 0 => cases hr; exact ⟨by decide, fun q hq => by cases hq⟩
    | i + 1 => cases hr
  vals := fun s x hs hv => by
    match s, hs with
    | 0, _ => cases hv
    | 1, _ => cases hv
  objs := fun t k x w e c hx => by
    cases t with
    | ho i =>
      match i with
      | 0 =>
        change (if false = true ∧ k = PKey.length then _ else (if PKey.str "a" = k then some (XJ.prim (XP.int 1)) else none).map _) = _ at hx
        rw [ite_eq_right (by simp)] at hx
        split at hx
        · cases hx; intro j hj; cases hj
        · cases hx
      | i + 1 => cases hx
    | ext a => simp [tGop, E, tOracle] at hx
    | _ => cases hx
  inh := fun t k x w e c hx => by
    cases t with
    | ho i => simp [tInh, E, tOracle] at hx
    | ext a => simp [tInh, E, tOracle] at hx
    | _ => cases hx

/-- The memory of the page and the record of the proxy in it. -/
def h2 : H XP := memOf (p0.m.ds.sval cell)
def r2 : PR XP := (prxAt h2 0).getD ⟨.undef, [], 0, false, 0⟩

theorem src2 {k : PKey} {s : Nat} (hs : srcOf r2.sources k = some s) : k = .str "a" ∧ s = 2 := by
  have : r2.sources = [(.str "a", 2)] := by rfl
  rw [this] at hs
  simp only [srcOf] at hs
  split at hs <;> simp_all

/-- The page after an event handler assigned 2 to the property `a` of the proxy. -/
def p' : Page (SV XP) String Unit := p0.step g h (.handler (op errName false (vSet E (.prx 0) (.str "a") (.prim (.int 2))) (fun _ => .ret .missing)))

theorem own : valOf p0.m.ds.sval (endRun h2) 2 ≠ SV.missing := by decide +kernel
theorem own' : valOf vals h' 2 ≠ SV.missing := by decide +kernel
theorem alters : Alters E p0.m.ds.sval (endRun h2) (.prx 0) r2 (vSet E (.prx 0) (.str "a") (.prim (.int 2))) :=
  .set (s := 2) (by decide) ⟨rfl, own⟩ (by rfl) (by decide +kernel) (fun y h1 he => by cases he; decide +kernel)
theorem srcLaw : ∀ s a b, g.srcEquals s a b = true → a = b := by intro s a b hab; simpa [g, XGraph.srcEquals] using hab
theorem objLaw : ∀ a b, h.strictEq a b = true → h.isObj a = h.isObj b := by
  intro a b hab; simp only [h, decide_eq_true_eq] at hab; rw [hab]
theorem dir : p0.dirs[0]? = some (.use (.ret (.js (.ext 1000))) (some pc), .use (some (app p0).1)) := by rfl
theorem upd : (app p0).1.upd = some (app p0).2 := by rfl
theorem mem : p0.m.ds.sval cell = .mem h2 := by rfl
theorem rec : prxAt h' 0 = some r2 := by rfl
theorem rec2 : prxAt h2 0 = some r2 := by rfl

theorem isDeep : h.deep = deepOf E D errName 4 := rfl
theorem here : Here E (startRun .effect hp) (.prx 0) := fun i hi => by cases hi; exact ⟨_, rfl⟩
theorem enters : skips E D h' (.prx 0) = false := rfl
theorem reaches : Reaches E D vals h' (.prx 0) (.prx 0) := by
  unfold Reaches; rw [ite_eq_left (by rfl)]; exact Nested.self
theorem bounds : r2.version < h2.nsrc ∧ 0 < r2.version ∧ ∀ q ∈ r2.sources, 0 < q.2 := by decide +kernel
theorem keys : ∀ k s, OwnKey E p0.m.ds.sval (endRun h2) r2 k → srcOf r2.sources k = some s → OwnKey E vals h' r2 k ∧ srcOf r2.sources k = some s :=
  fun k s _ hs => by obtain ⟨rfl, rfl⟩ := src2 hs; exact ⟨⟨rfl, own'⟩, hs⟩

/-- The hypotheses of `use_update_deep` for this page and this assignment. -/
theorem deepAt : ∀ q, q = p0.step g h (.handler (op errName false (vSet E (.prx 0) (.str "a") (.prim (.int 2))) (fun _ => .ret .missing))) → (q.flush g h (2 + 1)).2.Fine →
    ∃ v' vs m0, VerStep q.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v' ∧
      proj 0 (since q.m (q.flush g h (2 + 1)).1.m) = trace h 0 (app p0).1.f (app p0).2.prev (v' :: vs) ∧
      (h.isObj v' = true → h.strictEq v' v' = true → .update 0 (app p0).1.f v' ∈ since q.m (q.flush g h (2 + 1)).1.m) := by
  intro q hq
  subst hq
  have e0 : ∀ z : Page (SV XP) String Unit, z.runOps g h (([] : List (Code (SV XP) String)).map .handler) = z := fun _ => rfl
  have key := use_update_deep (E := E) (D := D) (g := g) h acyclic srcLaw objLaw laws envReads (ex := errName) (n := 4) isDeep ready (j := 0) dir upd last ok
    here enters (w := .prx 0) (i := 0) reaches enters rfl mem rec rec2 rfl bounds.1 bounds.2 keys alters [] (N := 2)
  rw [e0] at key
  exact key

theorem st : isSettled (p'.flush g h (2 + 1)).2 = true := by decide +kernel

theorem pcVal (m : Mem (SV XP) String Unit) : (exec g h true true pc [] [] m).res.toVal = .ok (.js (.prx 0)) := rfl
theorem objVal : h.isObj (.js (.prx 0)) = true ∧ h.strictEq (.js (.prx 0)) (.js (.prx 0)) = true := ⟨rfl, by decide +kernel⟩
/-- `use_update_deep`: an event handler assigns 2 to the property `a` of the proxy, which the deep read
  read, and `update` is called again. -/
theorem again : ∃ v, Ev.update 0 (app p0).1.f v ∈ since p'.m (p'.flush g h (2 + 1)).1.m :=
  (deepAt p' rfl (fineOf st)).elim fun v e => e.elim fun _ e => e.elim fun m1 e =>
    have e5 : v = .js (.prx 0) := Except.ok.inj (e.2.1.symm.trans (pcVal m1))
    ⟨v, e.2.2.2 (e5 ▸ objVal.1) (e5 ▸ objVal.2)⟩

/-- `deep_ignored`: the deep read of a function reads nothing in this page. -/
example : reads (g := g) true true (deepOf E D errName 4 (.js (.ext 1000))) m0 = [] :=
  (deep_ignored (g := g) h errName 4 true true [] [] m0 (hp := hp) rfl (.inl rfl)).2

end Proxies
end SvelteReactivity.Pkg14ElementDirectives06.Examples
