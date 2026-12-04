/-
  Annex D.5 (SvelteStatic), rows 01, 02, 03 and Annex C: the nodes of an ECMAScript syntax tree
  (`Es`, SvelteStatic/EsScope.lean), read independently of the scope analysis.

  `children` lists the direct children of a node, by its constructor only (ECMA-262 parse nodes as
  the oracle gives them). `Sub x e` (x is a node of the tree e) is the reflexive and transitive
  closure of "is a child of", stated as an inductive predicate. `nodes` is the executable
  traversal (preorder, structural recursion). The theorem `mem_nodes_iff` proves that the
  traversal lists exactly the nodes of the tree: every node is reached, and only nodes are. The
  rules of SvelteStatic/UnifiedModule.lean and SvelteStatic/UnifiedCreation.lean read the tree
  through `nodes`, and their theorems are stated with `Sub`.

  ECMAScript syntax stays an oracle: the tree is a parameter of every definition and theorem.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.EsScope

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es

/-- The direct children of a node of the syntax tree, in source order (sec-annex-d-static-es: the
    nodes that the oracle keeps). The name of a function or class, the identifiers of an import
    declaration and the keys of members are not nodes. -/
def children : Es → List Es
  | .ident _ _ | .leaf _ _ | .lit _ _ => []
  | .node _ ks _ => ks
  | .call f args _ _ => f :: args
  | .new f args _ => f :: args
  | .member o p _ _ => o :: p
  | .assign _ t v _ => [t, v]
  | .update t _ => [t]
  | .await a _ => [a]
  | .func _ _ params body _ _ => params ++ body
  | .cls _ _ sup members _ => sup ++ members
  | .field _ _ ke v _ => ke ++ v
  | .method _ _ _ ke f _ => ke ++ [f]
  | .staticBlock body _ => body
  | .objectPat ps _ => ps
  | .arrayPat es _ => es
  | .property ke v _ => ke ++ [v]
  | .defaultVal t v _ => [t, v]
  | .rest a _ => [a]
  | .varDecl _ ds _ => ds
  | .declarator t i _ => t :: i
  | .block body _ => body
  | .forStmt head body _ => head ++ [body]
  | .forInOf _ l r body _ => [l, r, body]
  | .catchClause ps body _ => ps ++ body
  | .switchStmt d cs _ => d :: cs
  | .labeled _ body _ => [body]
  | .importDecl _ _ _ _ => []
  | .exportNamed ls _ => ls

/-- `Sub x e`: the node `x` occurs in the tree `e` (`e` itself, or a node of one of its children)
    (sec-annex-d-static-unified). -/
inductive Sub : Es → Es → Prop
  | refl (e : Es) : Sub e e
  | child {x c e : Es} : c ∈ children e → Sub x c → Sub x e

mutual

/-- The nodes of a tree in preorder (sec-annex-d-static-unified), by structural recursion. -/
def nodes : Es → List Es
  | e@(.ident _ _) => [e]
  | e@(.leaf _ _) => [e]
  | e@(.lit _ _) => [e]
  | e@(.node _ ks _) => e :: nodesL ks
  | e@(.call f args _ _) => e :: (nodes f ++ nodesL args)
  | e@(.new f args _) => e :: (nodes f ++ nodesL args)
  | e@(.member o p _ _) => e :: (nodes o ++ nodesL p)
  | e@(.assign _ t v _) => e :: (nodes t ++ nodes v)
  | e@(.update t _) => e :: nodes t
  | e@(.await a _) => e :: nodes a
  | e@(.func _ _ params body _ _) => e :: (nodesL params ++ nodesL body)
  | e@(.cls _ _ sup members _) => e :: (nodesL sup ++ nodesL members)
  | e@(.field _ _ ke v _) => e :: (nodesL ke ++ nodesL v)
  | e@(.method _ _ _ ke f _) => e :: (nodesL ke ++ nodes f)
  | e@(.staticBlock body _) => e :: nodesL body
  | e@(.objectPat ps _) => e :: nodesL ps
  | e@(.arrayPat es _) => e :: nodesL es
  | e@(.property ke v _) => e :: (nodesL ke ++ nodes v)
  | e@(.defaultVal t v _) => e :: (nodes t ++ nodes v)
  | e@(.rest a _) => e :: nodes a
  | e@(.varDecl _ ds _) => e :: nodesL ds
  | e@(.declarator t i _) => e :: (nodes t ++ nodesL i)
  | e@(.block body _) => e :: nodesL body
  | e@(.forStmt head body _) => e :: (nodesL head ++ nodes body)
  | e@(.forInOf _ l r body _) => e :: (nodes l ++ nodes r ++ nodes body)
  | e@(.catchClause ps body _) => e :: (nodesL ps ++ nodesL body)
  | e@(.switchStmt d cs _) => e :: (nodes d ++ nodesL cs)
  | e@(.labeled _ body _) => e :: nodes body
  | e@(.importDecl _ _ _ _) => [e]
  | e@(.exportNamed ls _) => e :: nodesL ls

/-- The nodes of a list of trees, in order (sec-annex-d-static-unified). -/
def nodesL : List Es → List Es
  | [] => []
  | e :: es => nodes e ++ nodesL es

end

theorem nodesL_append (a b : List Es) : nodesL (a ++ b) = nodesL a ++ nodesL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [nodesL, ih, List.append_assoc]

theorem mem_nodesL {x : Es} {l : List Es} : x ∈ nodesL l ↔ ∃ c ∈ l, x ∈ nodes c := by
  induction l with
  | nil => simp [nodesL]
  | cons e es ih => simp [nodesL, ih]

/-- The traversal of a node is the node followed by the traversal of its children. -/
theorem nodes_eq (e : Es) : nodes e = e :: nodesL (children e) := by
  cases e <;> simp [nodes, children, nodesL, nodesL_append, List.append_assoc]

theorem sizeOf_lt_of_mem_children {c e : Es} (h : c ∈ children e) : sizeOf c < sizeOf e := by
  cases e <;> simp only [children, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h <;>
    first
    | (rcases h with rfl | h <;> simp <;>
        first | omega | (have := List.sizeOf_lt_of_mem h; omega))
    | (rcases h with h | h <;> simp <;>
        first | omega | (subst h; omega) | (have := List.sizeOf_lt_of_mem h; omega))
    | (rcases h with rfl | rfl | rfl <;> simp <;> omega)
    | (rcases h with rfl | rfl <;> simp <;> omega)
    | (subst h; simp; omega)
    | (simp; have := List.sizeOf_lt_of_mem h; omega)

/-- **The traversal lists exactly the nodes of the tree** (sec-annex-d-static-unified): every node
    of `e` (in the sense of `Sub`, which reads only the constructors) is reached by `nodes`, and
    every element of `nodes e` is a node of `e`. -/
theorem mem_nodes_iff (x e : Es) : x ∈ nodes e ↔ Sub x e := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rw [nodes_eq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact .refl _
      · obtain ⟨c, hc, hx⟩ := mem_nodesL.mp h
        exact .child hc ((ih c (sizeOf_lt_of_mem_children hc)).mp hx)
    · intro h
      cases h with
      | refl => exact List.mem_cons_self
      | child hc hs =>
        exact List.mem_cons_of_mem _
          (mem_nodesL.mpr ⟨_, hc, (ih _ (sizeOf_lt_of_mem_children hc)).mpr hs⟩)

/-- The nodes of a list of roots (sec-annex-d-static-unified). -/
theorem mem_nodesL_iff (x : Es) (l : List Es) : x ∈ nodesL l ↔ ∃ r ∈ l, Sub x r := by
  rw [mem_nodesL]
  simp only [mem_nodes_iff]

/-- `Sub` is transitive. -/
theorem Sub.trans {x y z : Es} (h1 : Sub x y) (h2 : Sub y z) : Sub x z := by
  induction h2 with
  | refl => exact h1
  | child hc _ ih => exact .child hc ih

end SvelteStatic.Unified
