/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": theorems on the evaluation of
  client modules (`Pkg19CustomElements01.lean`): ce.compile.element, ce.compile.no-element,
  ce.compile.define, ce.compile.define-twice, ce.compile.define-hmr, ce.compile.no-define and the
  module part of ce.class.extend. They hold for every JavaScript oracle and every program, from
  every state of the registry.
-/
import SvelteElements.Pkg19CustomElements01

namespace SvelteElements.Pkg19CustomElements01

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V W E S : Type}

/-! ## What the evaluation of modules never undoes -/

/-- The state `w'` comes after `w`: classes and events are only added, and a defined tag keeps its
    class. -/
structure Grow (w w' : World V W S) : Prop where
  classes : ∃ cs, w'.classes = w.classes ++ cs
  registry : ∀ t k, getAttr t w.registry = some k → getAttr t w'.registry = some k
  trace : ∃ tr, w'.trace = w.trace ++ tr

/-- The registry maps names to classes of the program. -/
def WF (w : World V W S) : Prop := ∀ p ∈ w.registry, p.2 < w.classes.length

theorem Grow.refl (w : World V W S) : Grow w w :=
  ⟨⟨[], by simp⟩, fun _ _ h => h, ⟨[], by simp⟩⟩

theorem Grow.trans {a b c : World V W S} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨⟨x, hx⟩, r1, ⟨t, ht⟩⟩ := h1
  obtain ⟨⟨y, hy⟩, r2, ⟨u, hu⟩⟩ := h2
  exact ⟨⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩, fun t k h => r2 t k (r1 t k h),
    ⟨t ++ u, by rw [hu, ht, List.append_assoc]⟩⟩

theorem Grow.length {a b : World V W S} (h : Grow a b) : a.classes.length ≤ b.classes.length := by
  obtain ⟨x, hx⟩ := h.classes
  rw [hx]; simp

/-- Growing and staying well formed. -/
structure Good (w w' : World V W S) : Prop where
  grow : Grow w w'
  wf : WF w → WF w'

theorem Good.refl (w : World V W S) : Good w w := ⟨Grow.refl w, id⟩

theorem Good.trans {a b c : World V W S} (h1 : Good a b) (h2 : Good b c) : Good a c :=
  ⟨h1.grow.trans h2.grow, fun h => h2.wf (h1.wf h)⟩

/-- A state that differs only in added classes and events, and in the parts that `Grow` does not
    speak about. -/
theorem good_same {w w' : World V W S} (hc : ∃ cs, w'.classes = w.classes ++ cs)
    (hr : w'.registry = w.registry) (ht : ∃ tr, w'.trace = w.trace ++ tr) : Good w w' := by
  refine ⟨⟨hc, fun t k h => by rw [hr]; exact h, ht⟩, fun h p hp => ?_⟩
  obtain ⟨cs, hc⟩ := hc
  rw [hr] at hp
  have := h p hp
  rw [hc, List.length_append]; omega

theorem define_ok {O : ModOracle V W E S} {w w' : World V W S} {t : String} {v : V}
    (h : define O w t v = (w', .ok ())) :
    ∃ k, classOf O w v = some k ∧ getAttr t w.registry = none ∧ (∀ p ∈ w.registry, p.2 ≠ k) ∧
      w' = { w with registry := (t, k) :: w.registry } := by
  unfold define at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        refine ⟨k, hk, by simpa using h1, ?_, by cases h; rfl⟩
        intro p hp e
        exact h2 (List.any_eq_true.mpr ⟨p, hp, by simp [e]⟩)

theorem define_error {O : ModOracle V W E S} {w w' : World V W S} {t : String} {v : V}
    {x : Exn V} (h : define O w t v = (w', .error x)) : w' = w := by
  unfold define at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h <;> cases h; rfl

theorem classOf_lt {O : ModOracle V W E S} {w : World V W S} {v : V} {k : Nat}
    (h : classOf O w v = some k) : O.toClass v = some k ∧ k < w.classes.length := by
  unfold classOf at h
  rw [Option.filter_eq_some_iff] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem define_good (O : ModOracle V W E S) (w : World V W S) (t : String) (v : V) :
    Good w (define O w t v).1 := by
  rcases hd : define O w t v with ⟨w', r⟩
  cases r with
  | error x => rw [define_error hd]; exact Good.refl w
  | ok u =>
    obtain ⟨k, hk, hfree, _, rfl⟩ := define_ok hd
    refine ⟨⟨⟨[], by simp⟩, fun t' k' h => ?_, ⟨[], by simp⟩⟩, fun h p hp => ?_⟩
    · have hne : t ≠ t' := by intro e; rw [e, h] at hfree; cases hfree
      simp only [getAttr, hne, ite_false]; exact h
    · rcases List.mem_cons.mp hp with e | e
      · subst e; exact (classOf_lt hk).2
      · exact h p e

theorem absorb_good (w : World V W S) (r : JsRes V W S) : Good w (absorb w r).1 :=
  good_same ⟨_, rfl⟩ rfl ⟨[], by simp [absorb]⟩

theorem emit_good (w : World V W S) (e : Ev) : Good w (emit w e) :=
  good_same ⟨[], by simp [emit]⟩ rfl ⟨_, rfl⟩

theorem evalItem_good (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S)
    (it : Item E) : Good w (evalItem O sc m w it).1 := by
  cases it with
  | imports => exact Good.refl w
  | decl => exact (emit_good w _).trans (absorb_good _ _)
  | stmt => exact (emit_good w _).trans (absorb_good _ _)
  | defineClass name =>
    exact (good_same (w' := { w with classes := w.classes ++ [.user ⟨.html, [], [], []⟩] })
      ⟨_, rfl⟩ rfl ⟨[], by simp⟩).trans (define_good O _ _ _)
  | defineElement name src =>
    cases h : getAttr src w.elements with
    | none => simp only [evalItem, h]; exact Good.refl w
    | some v => simp only [evalItem, h]; exact define_good O _ _ _

theorem evalItems_good (O : ModOracle V W E S) (sc : Scope) (m : String) :
    ∀ (its : List (Item E)) (w : World V W S), Good w (evalItems O sc m w its).1
  | [], w => Good.refl w
  | it :: its, w => by
    have h := evalItem_good O sc m w it
    unfold evalItems
    split
    · rename_i w1 e he; rw [he] at h; exact h
    · rename_i w1 e he; rw [he] at h
      exact h.trans (evalItems_good O sc m its w1)

theorem evalShadow_good (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S)
    (s : ShadowExpr E) : Good w (evalShadow O sc m w s).1 := by
  cases s with
  | obj e => exact (emit_good w _).trans (absorb_good _ _)
  | _ => exact Good.refl w

theorem evalExtend_good (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S)
    (e : Option E) : Good w (evalExtend O sc m w e).1 := by
  cases e with
  | some e => exact (emit_good w _).trans (absorb_good _ _)
  | none => exact Good.refl w

theorem evalShadow_registry (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S)
    (s : ShadowExpr E) : (evalShadow O sc m w s).1.registry = w.registry := by
  cases s <;> rfl

theorem evalExtend_registry (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S)
    (e : Option E) : (evalExtend O sc m w e).1.registry = w.registry := by
  cases e <;> rfl

/-- The state after the class C is created. -/
def withClass (w : World V W S) (m : Mod W E) (cfg : Config E) (sv : Option V) : World V W S :=
  { w with classes := w.classes ++
    [.comp { owner := m.id, base := .html, comp := m.comp cfg, exports := m.exports,
             shadow := sv }] }

theorem withClass_good (w : World V W S) (m : Mod W E) (cfg : Config E) (sv : Option V) :
    Good w (withClass w m cfg sv) := good_same ⟨_, rfl⟩ rfl ⟨[], by simp [withClass]⟩

theorem createClass_good (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) (cfg : Config E)
    (sv ext : Option V) : Good (withClass w m cfg sv) (createClass O w m cfg sv ext).1 := by
  unfold createClass
  cases ext with
  | none => exact Good.refl _
  | some f => exact (emit_good _ _).trans (absorb_good _ _)

theorem createClass_registry (O : ModOracle V W E S) (w : World V W S) (m : Mod W E)
    (cfg : Config E) (sv ext : Option V) :
    (createClass O w m cfg sv ext).1.registry = w.registry := by
  cases ext <;> rfl

/-! ## The course of DefineComponentElement -/

/-- What DefineComponentElement does when step 2 does not return and nothing throws before
    `customElements.define` (sec-definecomponentelement steps 3 to 7): the values of `shadow`
    and `extend` are computed from the state `w` that the script left, the class C is the next
    class, and `v` is the value of `component.element`. -/
structure Course (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) (sv ext : Option V) (w2 w3 : World V W S) (v : V) : Prop where
  shadow : (evalShadow O sc m.id w cfg.shadow).2 = .ok sv
  extend : evalExtend O sc m.id (evalShadow O sc m.id w cfg.shadow).1 cfg.extend = (w2, .ok ext)
  create : createClass O w2 m cfg sv ext = (w3, .ok v)

/-- The state after `component.element` is set. -/
def setElement (w : World V W S) (m : Mod W E) (v : V) : World V W S :=
  { w with elements := setAttr m.id v w.elements }

theorem setElement_good (w : World V W S) (m : Mod W E) (v : V) : Good w (setElement w m v) :=
  good_same ⟨[], by simp [setElement]⟩ rfl ⟨[], by simp [setElement]⟩

/-- `define` with the outcome of the module. -/
def finish (O : ModOracle V W E S) (w : World V W S) (tag : Option String) (v : V) :
    World V W S × Outcome V :=
  match tag with
  | none => (w, ⟨none, some v⟩)
  | some t =>
    match define O w t v with
    | (w5, .error x) => (w5, ⟨some x, some v⟩)
    | (w5, .ok _) => (w5, ⟨none, some v⟩)

/-- DefineComponentElement either returns at step 2, or stops at an exception of the evaluation of
    `shadow` or `extend` or of the call of `extend`, with nothing registered and no `element`, or
    goes through its steps to `customElements.define`. -/
theorem defineCE_cases (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) :
    (skips m.hmr cfg.tag w.registry = true ∧ defineCE O sc w m cfg = (w, ⟨none, none⟩)) ∨
    skips m.hmr cfg.tag w.registry = false ∧
      ((∃ w' x, defineCE O sc w m cfg = (w', ⟨some x, none⟩) ∧ Good w w' ∧
          w'.registry = w.registry ∧ ¬ ∃ sv ext w2 w3 v, Course O sc w m cfg sv ext w2 w3 v) ∨
       ∃ sv ext w2 w3 v, Course O sc w m cfg sv ext w2 w3 v ∧
          defineCE O sc w m cfg = finish O (setElement w3 m v) cfg.tag v) := by
  cases hs : skips m.hmr cfg.tag w.registry with
  | true => left; exact ⟨rfl, by simp [defineCE, hs]⟩
  | false =>
    right; refine ⟨rfl, ?_⟩
    have g1 := evalShadow_good O sc m.id w cfg.shadow
    have r1 := evalShadow_registry O sc m.id w cfg.shadow
    have hd : defineCE O sc w m cfg = defineCE O sc w m cfg := rfl
    conv at hd => rhs; unfold defineCE
    simp only [hs, Bool.false_eq_true, ite_false] at hd
    rcases h1 : evalShadow O sc m.id w cfg.shadow with ⟨w1, r | sv⟩
    · left
      rw [h1] at hd g1 r1
      refine ⟨w1, r, hd, g1, r1, ?_⟩
      rintro ⟨sv, ext, w2, w3, v, c⟩
      have := c.shadow; rw [h1] at this; cases this
    · rw [h1] at hd g1 r1
      have g2 := evalExtend_good O sc m.id w1 cfg.extend
      have r2 := evalExtend_registry O sc m.id w1 cfg.extend
      rcases h2 : evalExtend O sc m.id w1 cfg.extend with ⟨w2, r | ext⟩
      · left
        rw [h2] at g2 r2
        simp only [h2] at hd
        refine ⟨w2, r, hd, g1.trans g2, r2.trans r1, ?_⟩
        rintro ⟨sv, ext, w2, w3, v, c⟩
        have := c.extend; rw [h1] at this; simp only at this; rw [h2] at this; cases this
      · rw [h2] at g2 r2
        simp only [h2] at hd
        have g3 := createClass_good O w2 m cfg sv ext
        have r3 := createClass_registry O w2 m cfg sv ext
        rcases h3 : createClass O w2 m cfg sv ext with ⟨w3, r | v⟩
        · left
          rw [h3] at g3 r3
          simp only [h3] at hd
          refine ⟨w3, r, hd, ((g1.trans g2).trans (withClass_good w2 m cfg sv)).trans g3,
            (r3.trans r2).trans r1, ?_⟩
          rintro ⟨sv', ext', w2', w3', v, c⟩
          have e1 := c.shadow; rw [h1] at e1
          have e2 := c.extend; rw [h1] at e2; simp only at e2; rw [h2] at e2
          cases e1; cases e2
          have e3 := c.create; rw [h3] at e3; cases e3
        · right
          simp only [h3] at hd
          refine ⟨sv, ext, w2, w3, v, ⟨by rw [h1], by rw [h1]; exact h2, h3⟩, ?_⟩
          rw [hd]; unfold finish setElement
          cases cfg.tag <;> rfl

theorem Course.good {O : ModOracle V W E S} {sc : Scope} {w : World V W S} {m : Mod W E}
    {cfg : Config E} {sv ext : Option V} {w2 w3 : World V W S} {v : V}
    (c : Course O sc w m cfg sv ext w2 w3 v) :
    Good w w2 ∧ w2.registry = w.registry ∧ Good (withClass w2 m cfg sv) w3 ∧
      w3.registry = w.registry := by
  have g1 := evalShadow_good O sc m.id w cfg.shadow
  have r1 := evalShadow_registry O sc m.id w cfg.shadow
  have g2 := evalExtend_good O sc m.id (evalShadow O sc m.id w cfg.shadow).1 cfg.extend
  have r2 := evalExtend_registry O sc m.id (evalShadow O sc m.id w cfg.shadow).1 cfg.extend
  have g3 := createClass_good O w2 m cfg sv ext
  have r3 := createClass_registry O w2 m cfg sv ext
  rw [c.extend] at g2 r2
  rw [c.create] at g3 r3
  exact ⟨g1.trans g2, r2.trans r1, g3, r3.trans (r2.trans r1)⟩

theorem Course.good3 {O : ModOracle V W E S} {sc : Scope} {w : World V W S} {m : Mod W E}
    {cfg : Config E} {sv ext : Option V} {w2 w3 : World V W S} {v : V}
    (c : Course O sc w m cfg sv ext w2 w3 v) : Good w w3 :=
  (c.good.1.trans (withClass_good w2 m cfg sv)).trans c.good.2.2.1

theorem finish_good (O : ModOracle V W E S) (w : World V W S) (tag : Option String) (v : V) :
    Good w (finish O w tag v).1 := by
  unfold finish
  cases tag with
  | none => exact Good.refl w
  | some t =>
    have g := define_good O w t v
    simp only
    split <;> (rename_i h; rw [h] at g; exact g)

theorem defineCE_good (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) : Good w (defineCE O sc w m cfg).1 := by
  rcases defineCE_cases O sc w m cfg with ⟨_, h⟩ | ⟨_, ⟨w', x, h, g, _⟩ | ⟨sv, ext, w2, w3, v, c, h⟩⟩
  · rw [h]; exact Good.refl w
  · rw [h]; exact g
  · rw [h]; exact (c.good3.trans (setElement_good w3 m v)).trans (finish_good O _ _ _)

/-! ## The evaluation of a module -/

/-- The state in which DefineComponentElement of the module `m` runs: the script has run. -/
def afterScript (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) : World V W S :=
  (evalItems O (scopeOf w m) m.id (enter w m) m.script).1

/-- The script of the module `m` throws nothing. -/
def ScriptOk (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) : Prop :=
  (evalItems O (scopeOf w m) m.id (enter w m) m.script).2 = .ok ()

theorem afterScript_good (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) :
    Good w (afterScript O w m) :=
  (good_same (w := w) (w' := enter w m) ⟨[], by simp [enter]⟩ rfl ⟨[], by simp [enter]⟩).trans
    (evalItems_good O (scopeOf w m) m.id m.script (enter w m))

theorem evalMod_script_error (O : ModOracle V W E S) (w : World V W S) (m : Mod W E)
    (h : ¬ ScriptOk O w m) :
    ∃ x, evalMod O w m = (afterScript O w m, ⟨some x, none⟩) := by
  unfold ScriptOk at h
  unfold evalMod afterScript
  rcases he : evalItems O (scopeOf w m) m.id (enter w m) m.script with ⟨w1, x | u⟩
  · exact ⟨x, rfl⟩
  · rw [he] at h; exact absurd rfl h

theorem evalMod_ordinary (O : ModOracle V W E S) (w : World V W S) (m : Mod W E)
    (h : ScriptOk O w m) (hc : m.config = none) :
    evalMod O w m = (afterScript O w m, ⟨none, none⟩) := by
  unfold ScriptOk at h
  unfold evalMod afterScript
  rcases he : evalItems O (scopeOf w m) m.id (enter w m) m.script with ⟨w1, x | u⟩
  · rw [he] at h; cases h
  · simp [hc]

theorem evalMod_ce (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) (cfg : Config E)
    (h : ScriptOk O w m) (hc : m.config = some cfg) :
    evalMod O w m = defineCE O (scopeOf w m) (afterScript O w m) m cfg := by
  unfold ScriptOk at h
  unfold evalMod afterScript
  rcases he : evalItems O (scopeOf w m) m.id (enter w m) m.script with ⟨w1, x | u⟩
  · rw [he] at h; cases h
  · simp [hc]

theorem evalMod_good (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) :
    Good w (evalMod O w m).1 := by
  have g := afterScript_good O w m
  by_cases h : ScriptOk O w m
  · cases hc : m.config with
    | none => rw [evalMod_ordinary O w m h hc]; exact g
    | some cfg => rw [evalMod_ce O w m cfg h hc]; exact g.trans (defineCE_good O _ _ _ _)
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx]; exact g

theorem run_good (O : ModOracle V W E S) :
    ∀ (ms : List (Mod W E)) (w : World V W S), Good w (run O w ms).1
  | [], w => Good.refl w
  | m :: ms, w => (evalMod_good O w m).trans (run_good O ms _)

/-- The module `m` of a program that starts in state `w0` is evaluated in state `w`, with the
    outcome `o` and the state `w1` after it, and `w'` is the state at the end of the program. -/
structure At (O : ModOracle V W E S) (w0 : World V W S) (ms : List (Mod W E)) (m : Mod W E)
    (w w1 : World V W S) (o : Outcome V) (w' : World V W S) : Prop where
  split : ∃ pre post, ms = pre ++ m :: post ∧ w = (run O w0 pre).1 ∧ w' = (run O w1 post).1 ∧
    (run O w0 ms).2[pre.length]? = some o
  eval : evalMod O w m = (w1, o)
  final : w' = (run O w0 ms).1

theorem run_append (O : ModOracle V W E S) :
    ∀ (pre post : List (Mod W E)) (w : World V W S),
      run O w (pre ++ post) = ((run O (run O w pre).1 post).1,
        (run O w pre).2 ++ (run O (run O w pre).1 post).2)
  | [], post, w => rfl
  | m :: pre, post, w => by
    have ih := run_append O pre post (evalMod O w m).1
    simp only [List.cons_append, run, ih]

theorem run_length (O : ModOracle V W E S) :
    ∀ (ms : List (Mod W E)) (w : World V W S), (run O w ms).2.length = ms.length
  | [], _ => rfl
  | m :: ms, w => by simp [run, run_length O ms]

/-- Every module of a program is evaluated in some state (so the hypothesis `At` of the theorems
    below holds for every module of every program). -/
theorem at_of_mem (O : ModOracle V W E S) (w0 : World V W S) (ms : List (Mod W E)) (i : Nat)
    (m : Mod W E) (h : ms[i]? = some m) :
    ∃ w w1 o w', At O w0 ms m w w1 o w' ∧ w = (run O w0 (ms.take i)).1 ∧
      (run O w0 ms).2[i]? = some o := by
  have hi : i < ms.length := (List.getElem?_eq_some_iff.mp h).1
  have hsplit : ms = ms.take i ++ m :: ms.drop (i + 1) := by
    have : ms[i] = m := (List.getElem?_eq_some_iff.mp h).2
    rw [← this, List.getElem_cons_drop, List.take_append_drop]
  have hlen : (ms.take i).length = i := by simp; omega
  have hr := run_append O (ms.take i) (m :: ms.drop (i + 1)) w0
  rw [← hsplit] at hr
  have ho : (run O w0 ms).2[(ms.take i).length]? =
      some (evalMod O (run O w0 (ms.take i)).1 m).2 := by
    rw [hr]
    simp only
    rw [List.getElem?_append_right (by rw [run_length]; exact Nat.le_refl _), run_length]
    simp [run]
  refine ⟨_, _, _, _, ⟨⟨ms.take i, ms.drop (i + 1), hsplit, rfl, rfl, ho⟩, rfl, ?_⟩, rfl, ?_⟩
  · rw [hr]; rfl
  · rw [hlen] at ho; exact ho

theorem At.good {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') :
    Good w0 w ∧ Good w w1 ∧ Good w1 w' := by
  obtain ⟨pre, post, _, h1, h2, _⟩ := a.split
  refine ⟨by rw [h1]; exact run_good O _ _, ?_, by rw [h2]; exact run_good O _ _⟩
  have := evalMod_good O w m; rw [a.eval] at this; exact this

/-! ## Requirements -/

/-- ce.compile.no-element: a component that is not a custom element component (`customElement` is
    not set, and the attribute is absent or `null`) has no `element` property after its module is
    evaluated, in every program; and its evaluation registers nothing beyond what its own script
    registers. -/
theorem no_element {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w')
    (hopt : m.option = false) (hattr : m.attr = .absent ∨ m.attr = .null) :
    o.element = none ∧ w1 = afterScript O w m := by
  have hc : m.config = none := by
    unfold Mod.config configOf; rcases hattr with h | h <;> simp [h, hopt]
  have he := a.eval
  by_cases h : ScriptOk O w m
  · rw [evalMod_ordinary O w m h hc] at he; cases he; exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he; exact ⟨rfl, rfl⟩

/-- Whether a component is a custom element component, by its option and attribute
    (sec-custom-element-compilation-static); used with `no_element`: every other component has a
    configuration. -/
theorem config_isSome (m : Mod W E) :
    m.config.isSome = true ↔ m.option = true ∨ (m.attr ≠ .absent ∧ m.attr ≠ .null) := by
  unfold Mod.config configOf
  cases m.attr <;> simp

/-- What an evaluation without an exception of the module of a custom element component gives:
    either step 2 returned, or it went through all steps. -/
theorem ce_outcome {O : ModOracle V W E S} {w w1 : World V W S} {m : Mod W E} {o : Outcome V}
    {cfg : Config E} (he : evalMod O w m = (w1, o)) (hc : m.config = some cfg)
    (ht : o.threw = none) :
    ScriptOk O w m ∧
    ((skips m.hmr cfg.tag (afterScript O w m).registry = true ∧ w1 = afterScript O w m ∧
        o.element = none) ∨
     (skips m.hmr cfg.tag (afterScript O w m).registry = false ∧
      ∃ sv ext w2 w3 v, Course O (scopeOf w m) (afterScript O w m) m cfg sv ext w2 w3 v ∧
        o.element = some v ∧ finish O (setElement w3 m v) cfg.tag v = (w1, o))) := by
  by_cases h : ScriptOk O w m
  · refine ⟨h, ?_⟩
    rw [evalMod_ce O w m cfg h hc] at he
    rcases defineCE_cases O (scopeOf w m) (afterScript O w m) m cfg with
      ⟨hs, h⟩ | ⟨hs, ⟨w', x, h, _⟩ | ⟨sv, ext, w2, w3, v, c, h⟩⟩
    · rw [h] at he; cases he; exact .inl ⟨hs, rfl, rfl⟩
    · rw [h] at he; cases he; cases ht
    · rw [h] at he
      refine .inr ⟨hs, sv, ext, w2, w3, v, c, ?_, he⟩
      unfold finish at he
      split at he
      · cases he; rfl
      · split at he <;> cases he <;> rfl
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he; cases ht

theorem skips_iff (hmr : Bool) (tag : Option String) (reg : List (String × Nat)) :
    skips hmr tag reg = true ↔ hmr = true ∧ ∃ t, tag = some t ∧ (getAttr t reg).isSome = true := by
  unfold skips
  cases tag <;> simp

/-- ce.compile.define: in every program, when the evaluation of the module of a component with the
    tag `t` throws nothing (and `hmr` does not find the tag already defined, when the script of
    the module has run), the component has an `element`, a constructor, and the registry maps `t`
    to it, from the end of the module on, whatever later modules do. -/
theorem define_tag {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String}
    (hc : m.config = some cfg) (htag : cfg.tag = some t) (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none) :
    ∃ v k, o.element = some v ∧ O.toClass v = some k ∧ getAttr t w1.registry = some k ∧
      getAttr t w'.registry = some k := by
  obtain ⟨_, ⟨hs, _⟩ | ⟨_, sv, ext, w2, w3, v, _, hel, hf⟩⟩ := ce_outcome a.eval hc hthrew
  · obtain ⟨hh, t', e, hd⟩ := (skips_iff _ _ _).mp hs
    rw [htag] at e; cases e
    rw [hhmr hh] at hd; cases hd
  · rw [htag] at hf
    unfold finish at hf
    simp only at hf
    split at hf
    · cases hf; cases hthrew
    · rename_i w5 u hd
      cases hf
      obtain ⟨k, hk, _, _, rfl⟩ := define_ok hd
      have h1 : getAttr t ((t, k) :: (setElement w3 m v).registry) = some k := by simp [getAttr]
      exact ⟨v, k, rfl, (classOf_lt hk).1, h1, a.good.2.2.grow.registry t k h1⟩

/-- The evaluation of a module without `hmr` whose tag is defined reaches `define` or throws
    before it; the registry stays as it was. -/
theorem defined_throws (O : ModOracle V W E S) (w w1 : World V W S) (m : Mod W E) (o : Outcome V)
    (he : evalMod O w m = (w1, o)) (cfg : Config E) (t : String) (hc : m.config = some cfg)
    (htag : cfg.tag = some t) (hhmr : m.hmr = false)
    (hdef : (getAttr t w.registry).isSome = true) :
    (∃ x, o.threw = some x) ∧ w1.registry = (afterScript O w m).registry ∧
      ∀ sv ext w2 w3 v k, ScriptOk O w m →
        Course O (scopeOf w m) (afterScript O w m) m cfg sv ext w2 w3 v →
        classOf O w3 v = some k → o.threw = some .notSupported := by
  have hdef' : (getAttr t (afterScript O w m).registry).isSome = true := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdef
    rw [(afterScript_good O w m).grow.registry t k hk]; rfl
  by_cases h : ScriptOk O w m
  · rw [evalMod_ce O w m cfg h hc] at he
    rcases defineCE_cases O (scopeOf w m) (afterScript O w m) m cfg with
      ⟨hs, _⟩ | ⟨_, ⟨w', x, hd, _, hr, hno⟩ | ⟨sv, ext, w2, w3, v, c, hd⟩⟩
    · simp [skips, hhmr] at hs
    · rw [hd] at he; cases he
      exact ⟨⟨x, rfl⟩, hr, fun sv ext w2 w3 v k _ c _ => absurd ⟨sv, ext, w2, w3, v, c⟩ hno⟩
    · rw [hd, htag] at he
      have hreg : (setElement w3 m v).registry = (afterScript O w m).registry := c.good.2.2.2
      unfold finish define at he
      simp only at he
      rw [hreg] at he
      have hcl : classOf O (setElement w3 m v) v = classOf O w3 v := rfl
      rw [hcl] at he
      cases hk : classOf O w3 v with
      | none =>
        rw [hk] at he; cases he
        refine ⟨⟨_, rfl⟩, hreg, fun sv' ext' w2' w3' v' k _ c' hk' => ?_⟩
        have e1 := c.shadow.symm.trans c'.shadow
        have e2 := c.extend.symm.trans c'.extend
        cases e1; cases e2
        have e3 := c.create.symm.trans c'.create
        cases e3; rw [hk] at hk'; cases hk'
      | some k =>
        rw [hk] at he; simp only [hdef', ite_true] at he; cases he
        exact ⟨⟨_, rfl⟩, hreg, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he
    exact ⟨⟨x, rfl⟩, rfl, fun _ _ _ _ _ _ h' _ _ => absurd h' h⟩

/-- ce.compile.define-twice: in every program, when the tag of a component is defined when its
    module is evaluated, by whatever defined it, and `hmr` is false, the evaluation throws, the
    component's module registers nothing, and the tag keeps the class it had, to the end of the
    program. The exception is the NotSupportedError of `customElements.define`, unless the
    script, `shadow` or `extend` throws an exception of its own before, or `extend` returns
    something that is not a constructor. -/
theorem define_twice_throws {O : ModOracle V W E S} {w0 w w1 w' : World V W S}
    {ms : List (Mod W E)} {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w')
    {cfg : Config E} {t : String} {k0 : Nat} (hc : m.config = some cfg) (htag : cfg.tag = some t)
    (hhmr : m.hmr = false) (hdef : getAttr t w.registry = some k0) :
    (∃ x, o.threw = some x) ∧ w1.registry = (afterScript O w m).registry ∧
      getAttr t w'.registry = some k0 ∧
      ∀ sv ext w2 w3 v k, ScriptOk O w m →
        Course O (scopeOf w m) (afterScript O w m) m cfg sv ext w2 w3 v →
        classOf O w3 v = some k → o.threw = some .notSupported := by
  obtain ⟨h1, h2, h3⟩ := defined_throws O w w1 m o a.eval cfg t hc htag hhmr (by simp [hdef])
  exact ⟨h1, h2, (a.good.2.1.trans a.good.2.2).grow.registry t k0 hdef, h3⟩

/-- ce.compile.define-hmr: in every program, when `hmr` is true and the tag is defined when the
    module is evaluated, the module throws nothing (beyond what its own script throws), changes
    nothing after its script: the registry, the classes and the events are those that the script
    left, so neither `shadow` nor `extend` is evaluated; the component has no `element`; and the
    tag keeps its class to the end of the program. -/
theorem hmr_defined {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String}
    {k0 : Nat} (hc : m.config = some cfg) (htag : cfg.tag = some t) (hhmr : m.hmr = true)
    (hdef : getAttr t w.registry = some k0) :
    o.element = none ∧ w1 = afterScript O w m ∧ (ScriptOk O w m → o.threw = none) ∧
      getAttr t w'.registry = some k0 := by
  have hk := (a.good.2.1.trans a.good.2.2).grow.registry t k0 hdef
  have he := a.eval
  by_cases h : ScriptOk O w m
  · have hs : skips m.hmr cfg.tag (afterScript O w m).registry = true :=
      (skips_iff _ _ _).mpr ⟨hhmr, t, htag, by
        rw [(afterScript_good O w m).grow.registry t k0 hdef]; rfl⟩
    rw [evalMod_ce O w m cfg h hc] at he
    simp only [defineCE, hs, ite_true] at he
    cases he
    exact ⟨rfl, rfl, fun _ => rfl, hk⟩
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he
    exact ⟨rfl, rfl, fun h' => absurd h' h, hk⟩

/-! ## The class C and `element` -/

theorem getElem?_grow {w w' : World V W S} (h : Grow w w') {k : Nat} {r : ClassRec V W}
    (hk : w.classes[k]? = some r) : w'.classes[k]? = some r := by
  obtain ⟨cs, hc⟩ := h.classes
  have := (List.getElem?_eq_some_iff.mp hk).1
  rw [hc, List.getElem?_append_left this]; exact hk

/-- The record of the class C of a module (sec-createcustomelementclass steps 1 to 5). -/
def recOf (m : Mod W E) (cfg : Config E) (sv : Option V) : CompClass V W :=
  { owner := m.id, base := .html, comp := m.comp cfg, exports := m.exports, shadow := sv }

/-- The value of shadowInit in the state `w` (sec-definecomponentelement steps 3 to 5): that of
    `{ mode: "open" }`, none for `"none"`, and for an object literal the value of the literal,
    evaluated in the scope `sc` and the state `w`. -/
def ShadowValue (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (e : ShadowExpr E)
    (sv : Option V) : Prop :=
  match e with
  | .absent | .openStr => sv = some O.openInit
  | .none => sv = none
  | .obj x => ∃ v, sv = some v ∧ (O.evaluate (resolveIn sc) w.classes.length w.st x).res = .ok v

theorem evalShadow_value {O : ModOracle V W E S} {sc : Scope} {n : String} {w : World V W S}
    {e : ShadowExpr E} {sv : Option V} (h : (evalShadow O sc n w e).2 = .ok sv) :
    ShadowValue O sc w e sv := by
  cases e with
  | obj x =>
    simp only [evalShadow, absorb] at h
    split at h
    · rename_i v hv
      split at hv
      · rename_i y hy
        cases hv; cases h
        exact ⟨_, rfl, hy⟩
      · cases hv
    · cases h
  | _ => simp only [evalShadow, Except.ok.injEq] at h; exact h.symm

/-- What `component.element` is, for the class C with number `c` and the state `w1` in which
    `extend` is evaluated (sec-definecomponentelement step 6, sec-createcustomelementclass steps 6
    and 7): C itself without `extend`; otherwise `extend` has a value `f`, evaluated in the
    scope `sc`, and the element is what the call `f(C)` returns in the state that this evaluation
    left, or C itself when `f` is falsy. `called` is whether there is a call. -/
def ElementValue (O : ModOracle V W E S) (sc : Scope) (w1 : World V W S) (e : Option E) (c : Nat)
    (called : Bool) (v : V) : Prop :=
  match e with
  | none => called = false ∧ v = O.ofClass c
  | some x =>
    let r := O.evaluate (resolveIn sc) w1.classes.length w1.st x
    ∃ f, r.res = .ok f ∧ called = O.toBoolean f ∧
      if O.toBoolean f then (O.call (c + 1) r.st f (O.ofClass c)).res = .ok v else v = O.ofClass c

/-- The events of DefineComponentElement (sec-definecomponentelement steps 5 to 7): the evaluation
    of the `shadow` literal, that of `extend`, and, if `called` holds, one call of `extend` with the
    class `c`. -/
def ceTrace (m : Mod W E) (cfg : Config E) (sc : Scope) (called : Bool) (c : Nat) : List Ev :=
  (match cfg.shadow with | .obj _ => [.config m.id .shadow sc] | _ => []) ++
  (match cfg.extend with
   | some _ => .config m.id .extend sc :: if called then [.callExtend m.id c] else []
   | none => [])

theorem evalShadow_trace (O : ModOracle V W E S) (sc : Scope) (n : String) (w : World V W S)
    (e : ShadowExpr E) : (evalShadow O sc n w e).1.trace = w.trace ++
      (match e with | .obj _ => [.config n .shadow sc] | _ => []) := by
  cases e <;> simp [evalShadow, absorb, emit]

theorem evalExtend_trace (O : ModOracle V W E S) (sc : Scope) (n : String) (w : World V W S)
    (e : Option E) : (evalExtend O sc n w e).1.trace = w.trace ++
      (match e with | some _ => [.config n .extend sc] | none => []) := by
  cases e <;> simp [evalExtend, absorb, emit]

theorem finish_same (O : ModOracle V W E S) (w : World V W S) (tag : Option String) (v : V) :
    (finish O w tag v).1.trace = w.trace ∧ (finish O w tag v).1.classes = w.classes := by
  unfold finish
  cases tag with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    simp only
    split
    · rename_i h; rw [define_error h]; exact ⟨rfl, rfl⟩
    · rename_i u h; obtain ⟨k, _, _, _, rfl⟩ := define_ok h; exact ⟨rfl, rfl⟩

/-- What a `Course` computes, in terms of the JavaScript evaluations. -/
theorem Course.spec {O : ModOracle V W E S} {sc : Scope} {w : World V W S} {m : Mod W E}
    {cfg : Config E} {sv ext : Option V} {w2 w3 : World V W S} {v : V}
    (co : Course O sc w m cfg sv ext w2 w3 v) :
    ShadowValue O sc w cfg.shadow sv ∧
      ∃ b, ElementValue O sc (evalShadow O sc m.id w cfg.shadow).1 cfg.extend w2.classes.length b v ∧
      w3.trace = w.trace ++ ceTrace m cfg sc b w2.classes.length := by
  refine ⟨evalShadow_value co.shadow, ?_⟩
  have hts := evalShadow_trace O sc m.id w cfg.shadow
  have hte := evalExtend_trace O sc m.id (evalShadow O sc m.id w cfg.shadow).1 cfg.extend
  have h2 := co.extend
  have h3 := co.create
  rw [h2, hts] at hte
  simp only at hte
  cases he : cfg.extend with
  | none =>
    rw [he] at h2 hte
    cases h2
    simp only [createClass, Prod.mk.injEq, Except.ok.injEq] at h3
    obtain ⟨h3, rfl⟩ := h3
    refine ⟨false, ⟨rfl, rfl⟩, ?_⟩
    rw [← h3]
    simp only [ceTrace, he, hte, List.append_nil]
  | some x =>
    rw [he] at h2 hte
    simp only [evalExtend, absorb, emit, Prod.mk.injEq] at h2
    obtain ⟨hw2, h2⟩ := h2
    split at h2
    · rename_i f hf
      split at hf
      · rename_i y hy
        cases hf
        cases hb : O.toBoolean f with
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h2
          subst h2
          simp only [createClass, Prod.mk.injEq, Except.ok.injEq] at h3
          obtain ⟨hw3, rfl⟩ := h3
          refine ⟨false, ⟨f, hy, hb.symm, by rw [hb]; rfl⟩, ?_⟩
          rw [← hw3]
          simp only [ceTrace, he, hte, List.append_assoc]
          rfl
        | true =>
        simp only [hb, ↓reduceIte, Except.ok.injEq] at h2
        subst h2
        simp only [createClass, absorb, emit, Prod.mk.injEq] at h3
        obtain ⟨hw3, h3⟩ := h3
        split at h3
        · rename_i z hz
          cases h3
          refine ⟨true, ⟨_, hy, hb.symm, ?_⟩, ?_⟩
          · rw [ite_eq_left hb]
            have hst : w2.st = (O.evaluate (resolveIn sc)
                (evalShadow O sc m.id w cfg.shadow).1.classes.length
                (evalShadow O sc m.id w cfg.shadow).1.st x).st := by rw [← hw2]
            rw [← hst]; exact hz
          · rw [← hw3]
            simp only [ceTrace, he, hte, List.append_assoc, List.cons_append,
              List.nil_append, ↓reduceIte]
        · cases h3
      · cases hf
    · cases h2

theorem evalItems_trace (O : ModOracle V W E S) (sc : Scope) (n : String) :
    ∀ (its : List (Item E)) (w : World V W S),
      ∃ k, (evalItems O sc n w its).1.trace = w.trace ++ List.replicate k (Ev.item n)
  | [], w => ⟨0, by simp [evalItems]⟩
  | it :: its, w => by
    have h1 : ∃ k, (evalItem O sc n w it).1.trace = w.trace ++ List.replicate k (Ev.item n) := by
      cases it with
      | imports => exact ⟨0, by simp [evalItem]⟩
      | decl => exact ⟨1, by simp [evalItem, absorb, emit]⟩
      | stmt => exact ⟨1, by simp [evalItem, absorb, emit]⟩
      | defineClass name =>
        refine ⟨0, ?_⟩
        simp only [evalItem, List.replicate_zero, List.append_nil]
        rcases hd : define O { w with classes := w.classes ++ [.user ⟨.html, [], [], []⟩] } name
          (O.ofClass w.classes.length) with ⟨w', r⟩
        cases r with
        | error x => rw [define_error hd]
        | ok u => obtain ⟨_, _, _, _, rfl⟩ := define_ok hd; rfl
      | defineElement name src =>
        refine ⟨0, ?_⟩
        simp only [evalItem, List.replicate_zero, List.append_nil]
        split
        · rfl
        · rename_i v _
          rcases hd : define O w name v with ⟨w', r⟩
          cases r with
          | error x => rw [define_error hd]
          | ok u => obtain ⟨_, _, _, _, rfl⟩ := define_ok hd; rfl
    obtain ⟨k, hk⟩ := h1
    unfold evalItems
    split
    · rename_i w1 e he; rw [he] at hk; exact ⟨k, hk⟩
    · rename_i w1 e he
      rw [he] at hk
      obtain ⟨k', hk'⟩ := evalItems_trace O sc n its w1
      exact ⟨k + k', by rw [hk', hk, List.append_assoc, List.replicate_append_replicate]⟩

/-- ce.compile.element, ce.class.extend, ce.compile.config-scope, ce.class.shadow-init (the value):
    in every program, when the module of a custom element component defines its class (nothing
    throws, and step 2 does not return), there is a class C, new when the module is evaluated,
    whose prototype inherits from `HTMLElement.prototype` and whose constructor holds the value of
    `shadow`; `component.element` is C when the configuration has no `extend` or its value is
    falsy, and what `extend` returned for C otherwise. The events of the module are the statements of its script, then the
    evaluation of `shadow`, then that of `extend`, both in the scope of the module and in the
    state that the script left, then, if `b` holds, exactly one call of `extend`, with C
    (`b` is whether there is an `extend` whose value is truthy, `ElementValue`). C and its record stay
    the same to the end of the program. -/
theorem element_class {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E}
    (hc : m.config = some cfg) (hthrew : o.threw = none)
    (hs : skips m.hmr cfg.tag (afterScript O w m).registry = false) :
    ∃ c sv v n b, (afterScript O w m).classes.length ≤ c ∧ o.element = some v ∧
      w'.classes[c]? = some (.comp (recOf m cfg sv)) ∧
      inheritsHTML w'.classes (w'.classes.length + 1) c = true ∧
      O.toClass (O.ofClass c) = some c ∧
      ShadowValue O (scopeOf w m) (afterScript O w m) cfg.shadow sv ∧
      ElementValue O (scopeOf w m)
        (evalShadow O (scopeOf w m) m.id (afterScript O w m) cfg.shadow).1 cfg.extend c b v ∧
      w1.trace = w.trace ++ List.replicate n (Ev.item m.id) ++ ceTrace m cfg (scopeOf w m) b c := by
  obtain ⟨_, ⟨hs', _⟩ | ⟨_, sv, ext, w2, w3, v, co, hel, hf⟩⟩ := ce_outcome a.eval hc hthrew
  · rw [hs] at hs'; cases hs'
  have g3 := co.good.2.2.1
  have gw : Good w3 w' := by
    have := (setElement_good w3 m v).trans (finish_good O _ cfg.tag v)
    rw [hf] at this; exact this.trans a.good.2.2
  have hrec : (withClass w2 m cfg sv).classes[w2.classes.length]? =
      some (.comp (recOf m cfg sv)) := by simp [withClass, recOf]
  have hrec' := getElem?_grow (g3.trans gw).grow hrec
  obtain ⟨s1, b, s2, s3⟩ := co.spec
  obtain ⟨n, hn⟩ := evalItems_trace O (scopeOf w m) m.id m.script (enter w m)
  refine ⟨w2.classes.length, sv, v, n, b, co.good.1.grow.length, hel, hrec', ?_,
    O.toClass_ofClass _, s1, s2, ?_⟩
  · unfold inheritsHTML; rw [hrec']; rfl
  · have ht := (finish_same O (setElement w3 m v) cfg.tag v).1
    rw [hf] at ht
    simp only at ht
    rw [ht]
    show w3.trace = _
    rw [s3]
    show (evalItems O (scopeOf w m) m.id (enter w m) m.script).1.trace ++ _ = _
    rw [hn]; rfl

/-- ce.class.extend, "called once": the events of `element_class` contain one call of `extend`,
    with C, when the configuration has an `extend` whose value is truthy (`b`), and none
    otherwise. -/
theorem extend_called_once (m : Mod W E) (cfg : Config E) (sc : Scope) (b : Bool) (c n : Nat) :
    (List.replicate n (Ev.item m.id) ++ ceTrace m cfg sc b c).filter
        (fun e => match e with | .callExtend _ _ => true | _ => false) =
      if cfg.extend.isSome && b then [.callExtend m.id c] else [] := by
  rw [List.filter_append]
  have : (List.replicate n (Ev.item m.id)).filter
      (fun e => match e with | .callExtend _ _ => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; rw [List.eq_of_mem_replicate he]; simp
  rw [this]
  unfold ceTrace
  cases cfg.shadow <;> cases cfg.extend <;> cases b <;> simp

/-- sec-createcustomelementclass step 6: an `extend` whose value is falsy counts as absent: nothing is
    called, and `component.element` is the class C itself. -/
theorem extend_falsy {O : ModOracle V W E S} {sc : Scope} {w1 : World V W S} {e : E} {c : Nat}
    {b : Bool} {v f : V} (h : ElementValue O sc w1 (some e) c b v)
    (hf : (O.evaluate (resolveIn sc) w1.classes.length w1.st e).res = .ok f)
    (ht : O.toBoolean f = false) : b = false ∧ v = O.ofClass c := by
  obtain ⟨f', h1, h2, h3⟩ := h
  rw [hf] at h1; cases h1
  rw [ht] at h2 h3
  exact ⟨h2, h3⟩

/-- sec-createcustomelementclass step 6: an `extend` whose value is truthy is called with C, and
    `component.element` is what the call returns. -/
theorem extend_truthy {O : ModOracle V W E S} {sc : Scope} {w1 : World V W S} {e : E} {c : Nat}
    {b : Bool} {v f : V} (h : ElementValue O sc w1 (some e) c b v)
    (hf : (O.evaluate (resolveIn sc) w1.classes.length w1.st e).res = .ok f)
    (ht : O.toBoolean f = true) : b = true ∧ (O.call (c + 1)
      (O.evaluate (resolveIn sc) w1.classes.length w1.st e).st f (O.ofClass c)).res = .ok v := by
  obtain ⟨f', h1, h2, h3⟩ := h
  rw [hf] at h1; cases h1
  rw [ht] at h2 h3
  exact ⟨h2, h3⟩

/-- ce.class.extend: a class returned by `extend` is the one defined for the tag: `define_tag`
    gives the class of the value that `element_class` describes. `c` is the class C of the module,
    and `ElementValue` says that `v` is what the value of `extend`, evaluated in the scope of the
    module after `shadow`, returned for C (`extend_truthy`), or C itself when that value is falsy
    (`extend_falsy`). -/
theorem extend_defined {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String} {e : E}
    (hc : m.config = some cfg) (htag : cfg.tag = some t) (hext : cfg.extend = some e)
    (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none) :
    ∃ c v k b, (afterScript O w m).classes.length ≤ c ∧
      ElementValue O (scopeOf w m)
        (evalShadow O (scopeOf w m) m.id (afterScript O w m) cfg.shadow).1 (some e) c b v ∧
      (∃ sv, w'.classes[c]? = some (.comp (recOf m cfg sv))) ∧
      o.element = some v ∧ O.toClass v = some k ∧ getAttr t w'.registry = some k := by
  have hs : skips m.hmr cfg.tag (afterScript O w m).registry = false := by
    cases h : skips m.hmr cfg.tag (afterScript O w m).registry with
    | false => rfl
    | true =>
      obtain ⟨hh, t', e1, hd⟩ := (skips_iff _ _ _).mp h
      rw [htag] at e1; cases e1; rw [hhmr hh] at hd; cases hd
  obtain ⟨c, sv, v, n, b, hn, hel, hrec, _, _, _, hv, _⟩ := element_class a hc hthrew hs
  obtain ⟨v', k, hel', hk, _, hreg⟩ := define_tag a hc htag hthrew hhmr
  rw [hel] at hel'; cases hel'
  rw [hext] at hv
  exact ⟨c, v, k, b, hn, hv, ⟨_, hrec⟩, hel, hk, hreg⟩

end SvelteElements.Pkg19CustomElements01
