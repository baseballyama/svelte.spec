/-
  Annex D.6 (SvelteRender), work package 00-front-16: programs of the core language with other expressions
  (notation.tests.whitespace-insignificant). `jN f` applies `f` to every JavaScript fragment of a node;
  with `f` the move of its positions this is the action on nodes that `param` uses, and with `f` the
  removal of its positions it is what two components that differ only in the white space of `_` and
  `__` have in common.
-/
import SvelteStatic.Pkg00Front16Component
import SvelteRender.UnifyLower

set_option maxHeartbeats 0
set_option linter.unusedVariables false

namespace SvelteRender.Pkg00Front16

open SvelteCore SvelteRender

/-- A fragment without its positions (sec-annex-d-core-javascript). -/
def noPos (e : Js) : Js := { e with span := ⟨0, 0⟩ }

section
variable (f : Js → Js)

/-- A part of a text run with other expressions (sec-evaluatetextrun). -/
def jPart : TPart → TPart
  | .text s => .text s
  | .expr e => .expr (f e)

/-- An attribute value with other expressions (sec-evaluateattributevalue). -/
def jVal : AVal → AVal
  | .bool => .bool
  | .text s => .text s
  | .expr e => .expr (f e)
  | .concat ps => .concat (ps.map (jPart f))

/-- An item of a start tag with other expressions (sec-attribute-runtime-client). -/
def jAttr : RAttr → RAttr
  | .attr n v => .attr n (jVal f v)
  | .classAttr v c => .classAttr (jVal f v) c
  | .styleAttr v => .styleAttr (jVal f v)
  | .classDir n e => .classDir n (f e)
  | .styleDir n v i => .styleDir n (jVal f v) i
  | .event t e => .event t (f e)

mutual
/-- A node of the core language with other expressions (sec-annex-d-render-core). -/
def jN : RNode → RNode
  | .text ps => .text (ps.map (jPart f))
  | .html e => .html (f e)
  | .element ns t as cs => .element ns t (as.map (jAttr f)) (jL cs)
  | .dynamic ns t as cs => .dynamic ns (f t) (as.map (jAttr f)) (jL cs)
  | .ifb t a b => .ifb (f t) (jL a) (jL b)
  | .each c x i k b e => .each (f c) (x.map f) i (k.map f) (jL b) (jL e)
  | .key e b => .key (f e) (jL b)
  | .await e p tp tb cp cb h => .await (f e) (jL p) (tp.map f) (jL tb) (cp.map f) (jL cb) h
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag (f p) (f i)
  | .render c as o => .render c (as.map f) o
  | .comp n ps ss => .comp n (ps.map fun p => (p.1, jVal f p.2)) ss
  | .boundary e cs => .boundary e (jL cs)
/-- Nodes of the core language with other expressions (sec-annex-d-render-core). -/
def jL : List RNode → List RNode
  | [] => []
  | x :: l => jN x :: jL l
end

theorem jL_map (l : List RNode) : jL f l = l.map (jN f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [jL, List.map_cons, ih]

/-- A snippet of a program with other expressions (sec-snippet-block). -/
def jSnip (d : SnipDef) : SnipDef := { params := d.params.map f, body := jL f d.body, group := d.group }

/-- A component of a program with other expressions (sec-component-instantiation). -/
def jComp (d : CompDef) : CompDef :=
  { props := d.props.map fun p => (p.1, p.2.map f), body := jL f d.body }

/-- A program with other expressions (sec-annex-d-render-core). -/
def jProg (P : Prog) : Prog :=
  { snippets := P.snippets.map fun p => (p.1, jSnip f p.2), comps := P.comps.map fun p => (p.1, jComp f p.2) }

end

/-! ## Two changes of the expressions, one after the other -/

section
variable (f g : Js → Js)

theorem jPart_comp (p : TPart) : jPart f (jPart g p) = jPart (f ∘ g) p := by cases p <;> rfl
theorem jVal_comp (v : AVal) : jVal f (jVal g v) = jVal (f ∘ g) v := by
  cases v <;> first | rfl | (simp only [jVal, List.map_map]; congr 1; exact List.map_congr_left fun p _ => jPart_comp f g p)
theorem jAttr_comp (v : RAttr) : jAttr f (jAttr g v) = jAttr (f ∘ g) v := by
  cases v <;> simp only [jAttr, jVal_comp, Function.comp]

theorem jPart_fun : jPart f ∘ jPart g = jPart (f ∘ g) := funext (jPart_comp f g)
theorem jAttr_fun : jAttr f ∘ jAttr g = jAttr (f ∘ g) := funext (jAttr_comp f g)

mutual
theorem jN_comp : ∀ n, jN f (jN g n) = jN (f ∘ g) n
  | .text ps => by simp only [jN, List.map_map, jPart_fun]
  | .html e => rfl
  | .element ns t as cs => by simp only [jN, List.map_map, jAttr_fun, jL_comp cs]
  | .dynamic ns t as cs => by simp only [jN, List.map_map, jAttr_fun, jL_comp cs, Function.comp]
  | .ifb t a b => by simp only [jN, jL_comp a, jL_comp b, Function.comp]
  | .each c x i k b e => by simp only [jN, jL_comp b, jL_comp e, Function.comp, Option.map_map]
  | .key e b => by simp only [jN, jL_comp b, Function.comp]
  | .await e p tp tb cp cb h => by
    simp only [jN, jL_comp p, jL_comp tb, jL_comp cb, Function.comp, Option.map_map]
  | .snippet n s => rfl
  | .constTag p i => rfl
  | .render c as o => by simp only [jN, List.map_map]
  | .comp n ps ss => by simp only [jN, List.map_map, Function.comp_def, jVal_comp]
  | .boundary e cs => by simp only [jN, jL_comp cs]
theorem jL_comp : ∀ l, jL f (jL g l) = jL (f ∘ g) l
  | [] => rfl
  | x :: l => by simp only [jL, jN_comp x, jL_comp l]
end

theorem jSnip_comp (d : SnipDef) : jSnip f (jSnip g d) = jSnip (f ∘ g) d := by
  simp only [jSnip, jL_comp, Option.map_map]
end

theorem noPos_move (σ : SvelteStatic.Pkg00Front16.Mv) :
    noPos ∘ SvelteStatic.Pkg00Front16.A.SvelteCore.Js σ = noPos := rfl

end SvelteRender.Pkg00Front16

namespace SvelteStatic.Pkg00Front16

open SvelteRender.Pkg00Front16

param_type SvelteRender.RAttr

mutual
/-- A node of the core language with moved positions (sec-annex-d-render-core). -/
def A.SvelteRender.RNode (σ : Mv) : _root_.SvelteRender.RNode → _root_.SvelteRender.RNode
  | .text ps => .text (ps.map (A.SvelteRender.TPart σ))
  | .html e => .html (A.SvelteCore.Js σ e)
  | .element ns t as cs => .element ns t (as.map (A.SvelteRender.RAttr σ)) (AL.SvelteRender.RNode σ cs)
  | .dynamic ns t as cs =>
    .dynamic ns (A.SvelteCore.Js σ t) (as.map (A.SvelteRender.RAttr σ)) (AL.SvelteRender.RNode σ cs)
  | .ifb t a b => .ifb (A.SvelteCore.Js σ t) (AL.SvelteRender.RNode σ a) (AL.SvelteRender.RNode σ b)
  | .each c x i k b f =>
    .each (A.SvelteCore.Js σ c) (x.map (A.SvelteCore.Js σ)) i (k.map (A.SvelteCore.Js σ)) (AL.SvelteRender.RNode σ b)
      (AL.SvelteRender.RNode σ f)
  | .key e b => .key (A.SvelteCore.Js σ e) (AL.SvelteRender.RNode σ b)
  | .await e p tp tb cp cb h =>
    .await (A.SvelteCore.Js σ e) (AL.SvelteRender.RNode σ p) (tp.map (A.SvelteCore.Js σ)) (AL.SvelteRender.RNode σ tb)
      (cp.map (A.SvelteCore.Js σ)) (AL.SvelteRender.RNode σ cb) h
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag (A.SvelteCore.Js σ p) (A.SvelteCore.Js σ i)
  | .render c as o => .render c (as.map (A.SvelteCore.Js σ)) o
  | .comp n ps ss => .comp n (ps.map fun p => (p.1, A.SvelteRender.AVal σ p.2)) ss
  | .boundary f cs => .boundary f (AL.SvelteRender.RNode σ cs)
/-- Nodes of the core language with moved positions (sec-annex-d-render-core). -/
def AL.SvelteRender.RNode (σ : Mv) : List _root_.SvelteRender.RNode → List _root_.SvelteRender.RNode
  | [] => []
  | x :: l => A.SvelteRender.RNode σ x :: AL.SvelteRender.RNode σ l
end

@[act_simp] theorem AL.SvelteRender.RNode_map (σ : Mv) (l : List _root_.SvelteRender.RNode) :
    AL.SvelteRender.RNode σ l = l.map (A.SvelteRender.RNode σ) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [AL.SvelteRender.RNode, List.map_cons, ih]
attribute [act_simp] A.SvelteRender.RNode

/-! ## The action is a change of the expressions -/

theorem part_j (σ : Mv) : A.SvelteRender.TPart σ = jPart (A.SvelteCore.Js σ) := by funext p; cases p <;> rfl
theorem val_j (σ : Mv) : A.SvelteRender.AVal σ = jVal (A.SvelteCore.Js σ) := by
  funext p; cases p <;> first | rfl | (simp only [jVal, ← part_j])
theorem attr_j (σ : Mv) : A.SvelteRender.RAttr σ = jAttr (A.SvelteCore.Js σ) := by
  funext p; cases p <;> first | rfl | (simp only [jAttr, ← val_j])

mutual
theorem node_j (σ : Mv) : ∀ n, A.SvelteRender.RNode σ n = jN (A.SvelteCore.Js σ) n
  | .text ps => by simp only [A.SvelteRender.RNode, jN, part_j]
  | .html _ | .snippet _ _ | .constTag _ _ | .render _ _ _ => rfl
  | .element _ _ _ cs | .dynamic _ _ _ cs => by simp only [A.SvelteRender.RNode, jN, attr_j, nodes_j σ cs]
  | .ifb _ a b => by simp only [A.SvelteRender.RNode, jN, nodes_j σ a, nodes_j σ b]
  | .each _ _ _ _ a b => by simp only [A.SvelteRender.RNode, jN, nodes_j σ a, nodes_j σ b]
  | .key _ a => by simp only [A.SvelteRender.RNode, jN, nodes_j σ a]
  | .await _ a _ b _ c _ => by simp only [A.SvelteRender.RNode, jN, nodes_j σ a, nodes_j σ b, nodes_j σ c]
  | .comp _ _ _ => by simp only [A.SvelteRender.RNode, jN, fun v => congrFun (val_j σ) v]
  | .boundary _ a => by simp only [A.SvelteRender.RNode, jN, nodes_j σ a]
theorem nodes_j (σ : Mv) : ∀ l, AL.SvelteRender.RNode σ l = jL (A.SvelteCore.Js σ) l
  | [] => rfl
  | x :: l => by simp only [AL.SvelteRender.RNode, jL, node_j σ x, nodes_j σ l]
end

/-! ## The state of the lowering

A program can have several components, each with its own source text and its own move of positions. So the
snippets that earlier components put into the table are compared without positions. -/

/-- Two snippets that are the same up to positions (sec-snippet-block). -/
def S.SvelteRender.SnipDef (_ : Mv) (d' d : _root_.SvelteRender.SnipDef) : Prop :=
  jSnip noPos d' = jSnip noPos d

theorem R.SvelteRender.SnipDef.mk : param_stmt% SvelteRender.SnipDef.mk := by
  intro σ p' p hp b' b hb g' g hg
  subst hg
  have h1 : b' = jL (A.SvelteCore.Js σ) b := by
    rw [hb.toMap (f := A.SvelteRender.RNode σ) (fun _ _ h => h), ← AL.SvelteRender.RNode_map, nodes_j]
  have h2 : p' = p.map (A.SvelteCore.Js σ) := hp.toMap fun _ _ h => h
  subst h1 h2
  show jSnip _ _ = jSnip _ _
  simp only [jSnip, jL_comp, Option.map_map, noPos_move]

end SvelteStatic.Pkg00Front16
