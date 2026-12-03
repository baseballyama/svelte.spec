/-
  Annex D.6 (SvelteRender), render integration: the instance tree connected to `render` and to the
  dynamic effect tree of the reactivity model.

  * `tr` translates a template of the instance tree (`Comp.Tmpl`) to the core language of `render`:
    a component element becomes a component element of `render` (`RNode.comp`) whose component has
    a marker element followed by the translation of its template, and a branch slot becomes an
    `{#if}` chain that tests the key of the slot (`{#if k === 0}...{:else if k === 1}...{/if}`, as
    the generated tests write it). `render_marks` proves that for every program that defines these
    components and every evaluation in which the tests select the key `σ s`, `render` succeeds and
    the markers of its DOM, in document order, are those of `instPaths σ`: the instances whose
    content is in the document for the keys (component.instance.in-place,
    sec-instantiatecomponent, sec-createbranchslot). With `instPaths_loc`, the instances whose
    scripts the instance tree runs are exactly those whose content `render` puts in the DOM.
  * `toET` maps the effect tree of the instance tree to the dynamic effect tree of the reactivity
    model (`SvelteReactivity.Values.Tree.ETree`), and `tdL_destroy` proves that the teardowns that
    the instance tree runs when it destroys effects (`tdL`, used by `unmount` and by the destruction
    of a branch) are those that DestroyEffect of the reactivity model calls, in the same order
    (sec-destroyeffect, sec-destroyeffectchildren).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import SvelteRender.Semantics
import SvelteRender.ComponentsDom
import SvelteReactivity.ValuesTree

namespace SvelteRender.Integ

open SvelteCore SvelteRender.Comp

variable {K W V : Type}

section render
variable (nm : Path → String) (keyJs : Nat → Nat → Js) (mark : Path → String)

/-- The marker element of the instance at `p`: `<i>` with the text `mark p`, the first node of the
    component's template, so it is in the DOM exactly when the instance's content is
    (component.instance.in-place, sec-instantiatecomponent step 4.b). -/
def marker (p : Path) : RNode := .element .html "i" [] [.text [.text (mark p)]]

mutual
/-- The translation of a node of the instance tree at `p`: a component element
    (sec-instantiatecomponentelement) with no props, or the `{#if}` chain of a branch slot
    (sec-createifblock, sec-createbranchslot). -/
def tr : Path → Tmpl K W → RNode
  | p, .comp _ _ => .comp (nm p) [] []
  | p, .slot s alts => trSel p s 0 alts

/-- The `{#if}` chain of a slot at `p` from alternative `i`: `{#if k === i}`, else the next one
    (sec-createifblock, sec-createbranchslot). -/
def trSel : Path → Nat → Nat → List (Tmpl K W) → RNode
  | _, s, i, [] => .ifb (keyJs s i) [] []
  | p, s, i, t :: ts => .ifb (keyJs s i) [tr (p ++ [i]) t] [trSel p s (i + 1) ts]

/-- The translation of a fragment at `p` from position `i`. (sec-instantiatefragment) -/
def trL : Path → Nat → List (Tmpl K W) → List RNode
  | _, _, [] => []
  | p, i, t :: ts => tr (p ++ [i]) t :: trL p (i + 1) ts
end

mutual
/-- `P` defines the component of every component element of the template at `p`: no props, and
    the marker followed by the translation of its template (component.name.capitalized: the
    components are resolved by name). (sec-instantiatecomponent) -/
def CompsOK (P : Prog) : Path → Tmpl K W → Prop
  | p, .comp _ b => P.comp (nm p) = some ⟨[], marker mark p :: trL nm keyJs p 0 b⟩ ∧ CompsOKL P p 0 b
  | p, .slot _ alts => CompsOKL P p 0 alts

/-- `CompsOK` for the nodes of a fragment (or the alternatives of a slot) from position `i`. (sec-instantiatecomponent) -/
def CompsOKL (P : Prog) : Path → Nat → List (Tmpl K W) → Prop
  | _, _, [] => True
  | p, i, t :: ts => CompsOK P (p ++ [i]) t ∧ CompsOKL P p (i + 1) ts
end

end render

mutual
/-- The nesting of component elements of a template: the recursion bound that `render` needs. (sec-instantiatecomponent) -/
def depth : Tmpl K W → Nat
  | .comp _ b => depthL b + 1
  | .slot _ alts => depthL alts
/-- The largest `depth` of a list. (sec-instantiatecomponent) -/
def depthL : List (Tmpl K W) → Nat
  | [] => 0
  | t :: ts => max (depth t) (depthL ts)
end

mutual
/-- The texts of the marker elements of a DOM forest, in document order. (sec-instantiatefragment) -/
def marks : Tree V → List String
  | .elem _ "i" _ [.text s] => [s]
  | .elem _ _ _ cs => marksL cs
  | _ => []
/-- `marks` of a forest. (sec-instantiatefragment) -/
def marksL : List (Tree V) → List String
  | [] => []
  | t :: ts => marks t ++ marksL ts
end

theorem marksL_append (a b : List (Tree V)) : marksL (a ++ b) = marksL a ++ marksL b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [marksL, ih, List.append_assoc]

section proofs
variable (P : Prog) (C : RCtx V) (nm : Path → String) (keyJs : Nat → Nat → Js) (mark : Path → String)
  (σ : Nat → Option Nat)

/-- The nodes of a translation have no const tag and no snippet block. (sec-instantiatefragment) -/
def NoDecl : RNode → Prop
  | .constTag _ _ => False
  | .snippet _ _ => False
  | _ => True

theorem constBinds_noDecl (sc : Scope V) : ∀ ns : List RNode, (∀ n ∈ ns, NoDecl n) →
    constBinds C sc ns = .ok sc
  | [], _ => rfl
  | n :: ns, h => by
    have hn := h n (by simp)
    have ht := constBinds_noDecl sc ns (fun m hm => h m (by simp [hm]))
    cases n <;> simp_all [constBinds, NoDecl]

theorem snippetBinds_noDecl (sc : Scope V) : ∀ ns : List RNode, (∀ n ∈ ns, NoDecl n) →
    snippetBinds sc ns = []
  | [], _ => rfl
  | n :: ns, h => by
    have hn := h n (by simp)
    have ht := snippetBinds_noDecl sc ns (fun m hm => h m (by simp [hm]))
    cases n <;> simp_all [snippetBinds, NoDecl]

theorem fragScope_noDecl (sc : Scope V) (ns : List RNode) (h : ∀ n ∈ ns, NoDecl n) :
    fragScope C sc ns = .ok sc := by
  simp only [fragScope, constBinds_noDecl C sc ns h, bind, Except.bind, pure, Except.pure,
    snippetBinds_noDecl sc ns h, List.nil_append]

theorem noDecl_tr (p : Path) (t : Tmpl K W) : NoDecl (tr nm keyJs p t) := by
  cases t with
  | comp => simp [tr, NoDecl]
  | slot s alts => cases alts <;> simp [tr, trSel, NoDecl]

theorem noDecl_trL : ∀ (p : Path) (i : Nat) (b : List (Tmpl K W)), ∀ n ∈ trL nm keyJs p i b, NoDecl n
  | _, _, [], n, h => by simp [trL] at h
  | p, i, t :: ts, n, h => by
    simp only [trL, List.mem_cons] at h
    rcases h with rfl | h
    · exact noDecl_tr nm keyJs _ t
    · exact noDecl_trL p (i + 1) ts n h

/-- The DOM of a marker. -/
theorem rNode_marker (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) (p : Path) :
    rNode P C call sc (marker mark p) = .ok [.elem .html "i" ⟨[], none, none, []⟩ [.text (mark p)]] := by
  simp [marker, rNode, rList, attrsOf, fragScope, constBinds, snippetBinds, textRun, classState,
    styleState, bind, Except.bind, pure, Except.pure]

theorem depthL_le_of_mem : ∀ {b : List (Tmpl K W)} {i : Nat} {t : Tmpl K W}, b[i]? = some t →
    depth t ≤ depthL b
  | [], i, t, h => by simp at h
  | u :: us, 0, t, h => by simp at h; subst h; simp only [depthL]; omega
  | u :: us, i + 1, t, h => by
    simp at h
    have := depthL_le_of_mem (b := us) (i := i) h
    simp [depthL]; omega

/-- The key tests select the key: the test `k === i` of slot `s` evaluates, in every scope, to a
    value that is truthy exactly when the key of `s` is `i` (sec-createifblock, if.truthiness). -/
def KeysOK : Prop :=
  ∀ (sc : Scope V) (s i : Nat), ∃ v, C.eval sc (keyJs s i) = .ok v ∧ (C.truthy v = true ↔ σ s = some i)

mutual
theorem rNode_tr (hk : KeysOK C keyJs σ) : ∀ (t : Tmpl K W) (p : Path) (m : Nat) (sc : Scope V),
    CompsOK nm keyJs mark P p t → depth t ≤ m →
    ∃ ts, rNode P C (render P C m) sc (tr nm keyJs p t) = .ok ts ∧
      marksL ts = (instPaths σ p t).map mark
  | .comp S b, p, m, sc, ⟨hP, hb⟩, hd => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [depth] at hd; omega⟩
    have hd' : depthL b ≤ m' := by simp [depth] at hd; omega
    obtain ⟨ts, hts, hm⟩ := rList_trL hk b p 0 m' [] hb hd'
    refine ⟨[.elem .html "i" ⟨[], none, none, []⟩ [.text (mark p)]] ++ ts, ?_, ?_⟩
    · have hs : propScope C sc ⟨[], marker mark p :: trL nm keyJs p 0 b⟩ [] [] = .ok [] := rfl
      have hf : fragScope C [] (marker mark p :: trL nm keyJs p 0 b) = .ok [] := by
        apply fragScope_noDecl
        intro n hn
        simp only [List.mem_cons] at hn
        rcases hn with rfl | hn
        · simp [marker, NoDecl]
        · exact noDecl_trL nm keyJs p 0 b n hn
      simp only [tr, rNode, List.mapM_nil, hP, hs, render, hf, rList, rNode_marker, hts, bind,
        Except.bind, pure, Except.pure, List.singleton_append]
    · simp only [instPaths, List.map_cons, List.singleton_append]
      exact congrArg (mark p :: ·) hm
  | .slot s alts, p, m, sc, h, hd => by
    simp only [tr, instPaths]
    exact rNode_trSel hk alts p s 0 m sc h hd

theorem rNode_trSel (hk : KeysOK C keyJs σ) : ∀ (alts : List (Tmpl K W)) (p : Path) (s i m : Nat)
    (sc : Scope V), CompsOKL nm keyJs mark P p i alts → depthL alts ≤ m →
    ∃ ts, rNode P C (render P C m) sc (trSel nm keyJs p s i alts) = .ok ts ∧
      marksL ts = (selPaths σ p (σ s) i alts).map mark
  | [], p, s, i, m, sc, _, _ => by
    obtain ⟨v, hv, _⟩ := hk sc s i
    refine ⟨[], ?_, by simp [selPaths, marksL]⟩
    have h0 : fragScope C sc ([] : List RNode) = .ok sc := fragScope_noDecl C sc [] (by simp)
    simp only [trSel, rNode, hv, bind, Except.bind, h0, rList, pure, Except.pure]
    split <;> rfl
  | t :: ts, p, s, i, m, sc, ⟨ht, hts⟩, hd => by
    obtain ⟨v, hv, hiff⟩ := hk sc s i
    simp only [depthL] at hd
    simp only [trSel, rNode, hv, selPaths]
    by_cases hkey : σ s = some i
    · have htr : C.truthy v = true := hiff.mpr hkey
      obtain ⟨a, ha, hma⟩ := rNode_tr hk t (p ++ [i]) m sc ht (by omega)
      refine ⟨a ++ [], ?_, ?_⟩
      · have h0 : fragScope C sc [tr nm keyJs (p ++ [i]) t] = .ok sc :=
          fragScope_noDecl C sc _ (by simp [noDecl_tr])
        simp only [bind, Except.bind, htr, ite_true, h0, rList, ha, pure, Except.pure]
      · simp [hkey, hma]
    · have htr : C.truthy v = false := by
        cases hc : C.truthy v
        · rfl
        · exact absurd (hiff.mp hc) hkey
      obtain ⟨a, ha, hma⟩ := rNode_trSel hk ts p s (i + 1) m sc hts (by omega)
      refine ⟨a ++ [], ?_, ?_⟩
      · have h0 : fragScope C sc [trSel nm keyJs p s (i + 1) ts] = .ok sc :=
          fragScope_noDecl C sc _ (by cases ts <;> simp [trSel, NoDecl])
        simp only [bind, Except.bind, htr, Bool.false_eq_true, ite_false, h0, rList, ha, pure,
          Except.pure]
      · simp [hkey, hma]

theorem rList_trL (hk : KeysOK C keyJs σ) : ∀ (b : List (Tmpl K W)) (p : Path) (i m : Nat)
    (sc : Scope V), CompsOKL nm keyJs mark P p i b → depthL b ≤ m →
    ∃ ts, rList P C (render P C m) sc (trL nm keyJs p i b) = .ok ts ∧
      marksL ts = (instPathsL σ p i b).map mark
  | [], p, i, m, sc, _, _ => ⟨[], rfl, by simp [instPathsL, marksL]⟩
  | t :: ts, p, i, m, sc, ⟨ht, hts⟩, hd => by
    simp only [depthL] at hd
    obtain ⟨a, ha, hma⟩ := rNode_tr hk t (p ++ [i]) m sc ht (by omega)
    obtain ⟨r, hr, hmr⟩ := rList_trL hk ts p (i + 1) m sc hts (by omega)
    refine ⟨a ++ r, ?_, ?_⟩
    · simp only [trL, rList, ha, hr, bind, Except.bind, pure, Except.pure]
    · simp [instPathsL, marksL_append, hma, hmr]
end

/-- **The instance tree is what `render` renders** (component.instance.in-place,
    sec-instantiatecomponent, sec-createbranchslot, sec-instantiatefragment): for every program
    that defines the components of the translation, every evaluation of JavaScript in which the
    key tests select the keys `σ` (`KeysOK`), and every recursion bound above the nesting of
    component elements, `render` of the translation succeeds, and the marker elements of its DOM,
    in document order, are those of the instances that `instPaths σ` lists: the instances whose
    content is in the document for the keys, which `instPaths_loc` shows to be the instances whose
    scripts run. -/
theorem render_marks (hk : KeysOK C keyJs σ) (t : Tmpl K W) (n : Nat) (sc : Scope V)
    (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) :
    ∃ ts, render P C n sc [tr nm keyJs [] t] = .ok ts ∧
      marksL ts = (instPaths σ [] t).map mark := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ts, hts, hm⟩ := rNode_tr P C nm keyJs mark σ hk t [] n' sc hP (by omega)
  refine ⟨ts ++ [], ?_, by simp [hm]⟩
  have hf : fragScope C sc [tr nm keyJs [] t] = .ok sc :=
    fragScope_noDecl C sc _ (by simp [noDecl_tr])
  simp only [render, hf, rList, hts, bind, Except.bind, pure, Except.pure]

/-- **The instances that run are the instances that `render` shows**: an instance at `c` is in the
    template for the keys (`Loc`, so its script runs at the mount, `inst_read`) exactly when its
    marker is in the DOM that `render` gives for the translation (for an injective `mark`). -/
theorem render_loc [DecidableEq K] (hk : KeysOK C keyJs σ) (t : Tmpl K W) (n : Nat) (sc : Scope V)
    (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) (hinj : ∀ a b, mark a = mark b → a = b)
    (c : Path) :
    (∃ A S, Loc σ [] t c A S) ↔
      ∃ ts, render P C n sc [tr nm keyJs [] t] = .ok ts ∧ mark c ∈ marksL ts := by
  obtain ⟨ts, hts, hm⟩ := render_marks P C nm keyJs mark σ hk t n sc hP hd
  constructor
  · intro hl
    refine ⟨ts, hts, ?_⟩
    rw [hm]
    exact List.mem_map.mpr ⟨c, (instPaths_loc σ [] t c).mpr hl, rfl⟩
  · rintro ⟨ts', hts', hc⟩
    rw [hts] at hts'
    cases hts'
    rw [hm] at hc
    obtain ⟨c', hc', he⟩ := List.mem_map.mp hc
    rw [← hinj c' c he]
    exact (instPaths_loc σ [] t c').mp hc'

end proofs

/-! ## The effect tree of the reactivity model -/

section etree
open SvelteReactivity.Values.Tree (ETree destroy destroyL)
variable (enc : Path × Nat → Nat)

mutual
/-- The effect tree of the instance tree as an effect tree of the reactivity model
    (`SvelteReactivity.Values.Tree.ETree`, sec-createeffect): a user effect is an effect without
    children whose teardown exists when it has run and its run returned one; a slot is an effect
    whose children are the effects of its branch. `enc` numbers the user effects. -/
def toET : Eff K W → ETree
  | .user c r k ran => .node (enc (c, r)) (ran && k.teardown) []
  | .slot _ _ _ _ _ br => .node 0 false (toETL br)

/-- `toET` of a list of effects (the [[Children]] of an effect, in order). (sec-destroyeffectchildren) -/
def toETL : List (Eff K W) → List ETree
  | [] => []
  | e :: es => toET e :: toETL es
end

/-- The event of the reactivity model of a teardown of the instance tree (sec-runteardown). -/
def tdEv : Ev K W → SvelteReactivity.Values.Tree.Ev
  | .teardown c r => .teardown (enc (c, r))
  | _ => .run 0

mutual
/-- **Destruction is DestroyEffect of the reactivity model** (sec-destroyeffect,
    sec-destroyeffectchildren): the teardowns that the instance tree runs when it destroys an effect
    are those that DestroyEffect of the dynamic effect tree of the reactivity model calls, in the
    same order. -/
theorem tdE_destroy : ∀ e : Eff K W, (tdE e).map (tdEv enc) = destroy (toET enc e)
  | .user c r k ran => by
    simp only [tdE, toET, destroy, destroyL, List.nil_append]
    cases ran && k.teardown <;> rfl
  | .slot _ _ _ _ _ br => by
    simp only [tdE, toET, destroy, Bool.false_eq_true, ite_false, List.append_nil]
    exact tdL_destroy br

theorem tdL_destroy : ∀ es : List (Eff K W), (tdL es).map (tdEv enc) = destroyL (toETL enc es)
  | [] => rfl
  | e :: es => by
    simp only [tdL, toETL, destroyL, List.map_append, tdE_destroy e, tdL_destroy es]
end

/-- `unmount` (sec-unmount) removes the DOM and then calls the teardowns of DestroyEffect of the
    root effect of the reactivity model, whose children are the effects of the instance tree. -/
theorem unmount_destroy (effs : List (Eff K W)) :
    ((unmount effs).drop 1).map (tdEv enc) = destroy (.node 0 false (toETL enc effs)) := by
  simp [unmount, destroy, tdL_destroy]

end etree

end SvelteRender.Integ
