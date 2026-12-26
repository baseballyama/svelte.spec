/-
  Annex D.6 (SvelteRender), package 02-markup-08: the DOM nodes of a fragment, piece by piece, in source
  order (markup.fragment.order), with one `Text` node for each maximal text run (text.runtime.node,
  markup.expression-tag.stringify) and the comments at their position (markup.comment.preserved).

  Clause references: sec-instantiatefragment, sec-cleanfragmentnodes, sec-evaluatetextrun, sec-comments.
-/
import SvelteRender.Pkg02Markup08Made

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## White space processing keeps the order -/

/-- A node without the value of its text (sec-cleanfragmentnodes): what white space processing never
    changes of a node. -/
def shell (n : Node) : Node := setText n []

theorem shell_setText (n : Node) (s : List Char) : shell (setText n s) = shell n := by
  cases n <;> rfl

theorem map_shell_dropWhile (p : Node → Bool) (ns : List Node) :
    List.Sublist ((ns.dropWhile p).map shell) (ns.map shell) := (List.dropWhile_sublist p).map shell

theorem trimLead_order (ns : List Node) : List.Sublist ((trimLeadN ns).map shell) (ns.map shell) := by
  have h := map_shell_dropWhile wsOnlyN ns
  unfold trimLeadN
  split
  · rename_i n rest he
    rw [he] at h
    split
    · simpa [shell_setText] using h
    · exact h
  · simp

theorem trimTrail_order : ∀ ns : List Node, List.Sublist ((trimTrailN ns).map shell) (ns.map shell)
  | [] => by simp [trimTrailN]
  | n :: rest => by
    have ih := trimTrail_order rest
    unfold trimTrailN
    split
    · split
      · simp
      · split <;> simp [shell_setText]
    · simpa using ih

theorem step5_order (r : Bool) : ∀ (p : Option Markup.WNode) (ns : List Node),
    List.Sublist ((step5N r p ns).map shell) (ns.map shell)
  | _, [] => by simp [step5N]
  | p, n :: rest => by
    unfold step5N
    split
    · dsimp only
      rw [List.map_append]
      split
      · simpa [shell_setText] using step5_order r _ rest
      · simpa using (step5_order r _ rest).cons (shell n)
    · simpa using step5_order r _ rest

theorem step7_order (c : Markup.WCtx) (ns : List Node) :
    List.Sublist ((step7N c ns).map shell) (ns.map shell) := by
  unfold step7N
  split
  · split
    · split
      · split
        · simp
        · simp [shell_setText]
      · simp
    · simp
  · simp

/-- **White space processing never reorders** (markup.fragment.order, sec-cleanfragmentnodes): the nodes
    of the cleaned fragment are nodes of the fragment, in the same order; only the value of a text node
    may be another one. -/
theorem clean_order (c : Markup.WCtx) (ns : List Node) :
    List.Sublist ((cleanN c ns).map shell) (ns.map shell) := by
  have h1 : List.Sublist ((step1N c ns).map shell) (ns.map shell) := List.filter_sublist.map shell
  unfold cleanN
  split
  · exact (step7_order c _).trans h1
  · exact ((step5_order _ _ _).trans (trimTrail_order _)).trans ((trimLead_order _).trans h1)

/-! ## The pieces of a fragment -/

section
variable (cfg : Cfg) (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
variable (P : Prog) (C : RCtx V)

/-- The DOM nodes `ds` come from the piece `nds` of a cleaned fragment whose scope is `sc`
    (sec-instantiatefragment): a text
    run becomes one `Text` node whose data is EvaluateTextRun of the run (text.runtime.node,
    markup.expression-tag.stringify); any other node becomes the DOM nodes of the instances of what it is
    lowered to. -/
inductive Piece (sc : Scope V) (f : FCtx) (fns : Ns) : List Node → List (DomNode V) → Prop
  | run {nds : List Node} {id : NodeId} {str : String} :
      nds ≠ [] → (∀ nd ∈ nds, isRun nd = true) → textRun C sc (partsOf nds) = .ok str →
      Piece sc f fns nds [.text id str]
  | node {nd : Node} {r : List RNode} {xs : List (Inst V)} {n : Nat} {s s' : LState} :
      isRun nd = false → lowerNodeX cfg comps renderCall n f fns nd s = .ok (r, s') → MadeL P C sc r xs →
      Piece sc f fns [nd] (domL xs)

/-- A cleaned fragment and its DOM nodes in the scope `sc`, piece by piece, in order (markup.fragment.order). A text run is
    maximal: the node after it is not part of a run (sec-expression-tag-runtime). -/
inductive Pieces (sc : Scope V) (f : FCtx) (fns : Ns) : List Node → List (DomNode V) → Prop
  | nil : Pieces sc f fns [] []
  | cons {nds rest : List Node} {ds ds' : List (DomNode V)} :
      Piece cfg comps renderCall P C sc f fns nds ds → Pieces sc f fns rest ds' →
      ((∀ nd ∈ nds, isRun nd = true) → ∀ nd ∈ rest.head?, isRun nd = false) →
      Pieces sc f fns (nds ++ rest) (ds ++ ds')

variable {cfg comps renderCall P C}

theorem head_dropWhile (l : List Node) : ∀ nd ∈ (l.dropWhile isRun).head?, isRun nd = false := by
  intro nd h
  have := List.head?_dropWhile_not isRun l
  cases hd : (l.dropWhile isRun).head? with
  | none => rw [hd] at h; cases h
  | some a => rw [hd] at h this; cases h; simpa using this

theorem mem_takeWhile_run : ∀ (l : List Node) {x : Node}, x ∈ l.takeWhile isRun → isRun x = true
  | [], _, h => by cases h
  | y :: l, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact mem_takeWhile_run l h
    · cases h

theorem runs_pieces {sc : Scope V} : ∀ (n : Nat) {f : FCtx} {fns : Ns} {nodes : List Node} {s s' : LState}
    {out : List RNode} {is : List (Inst V)}, lowerRunsX cfg comps renderCall n f fns nodes s = .ok (out, s') →
      MadeL P C sc out is → Pieces cfg comps renderCall P C sc f fns nodes (domL is)
  | 0, _, _, _, _, _, _, _, h, _ => by simp only [lowerRunsX] at h; exact (lm_throw h).elim
  | n + 1, f, fns, [], _, _, _, _, h, hm => by
    simp only [lowerRunsX] at h
    obtain ⟨rfl, _⟩ := lm_pure h
    cases hm; exact .nil
  | n + 1, f, fns, nd :: rest, _, _, _, _, h, hm => by
    simp only [lowerRunsX] at h
    split at h
    · rename_i hr
      obtain ⟨tail, _, ht, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      cases hm with
      | cons hx hxs =>
        obtain ⟨id, str, rfl, he⟩ := made_text hx
        have hp : nd :: rest = (nd :: rest.takeWhile isRun) ++ rest.dropWhile isRun := by simp
        rw [hp]
        refine Pieces.cons (ds := [.text id str]) (.run (by simp) (fun x hxm => ?_) he) (runs_pieces n ht hxs)
          (fun _ => head_dropWhile rest)
        rcases List.mem_cons.mp hxm with rfl | hxm
        · exact hr
        · exact mem_takeWhile_run rest hxm
    · rename_i hr
      obtain ⟨r, _, hn, h⟩ := lm_bind h
      obtain ⟨tail, _, ht, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      obtain ⟨xs, ys, rfl, h1, h2⟩ := madeL_append hm
      rw [domL_append]
      have hr : isRun nd = false := by simpa using hr
      exact Pieces.cons (nds := [nd]) (.node hr hn h1) (runs_pieces n ht h2)
        (fun h => by rw [h nd (by simp)] at hr; cases hr)

theorem decls_decl : ∀ (n : Nat) {f : FCtx} {group : List (String × Nat)} {nodes : List Node} {s s' : LState}
    {out : List RNode}, lowerDeclsX cfg comps renderCall n f group nodes s = .ok (out, s') →
      ∀ r ∈ out, (∃ a b, r = .constTag a b) ∨ ∃ a b, r = .snippet a b
  | 0, _, _, _, _, _, _, h => by simp only [lowerDeclsX] at h; exact (lm_throw h).elim
  | n + 1, _, _, [], _, _, _, h => by
    simp only [lowerDeclsX] at h
    obtain ⟨rfl, _⟩ := lm_pure h; simp
  | n + 1, f, group, nd :: rest, _, _, _, h => by
    simp only [lowerDeclsX] at h
    obtain ⟨tail, _, ht, h⟩ := lm_bind h
    have ih := decls_decl n ht
    split at h
    · obtain ⟨rfl, _⟩ := lm_pure h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl ⟨_, _, rfl⟩
      · exact ih r hr
    · obtain ⟨body, _, _, h⟩ := lm_bind h
      obtain ⟨_, _, _, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr ⟨_, _, rfl⟩
      · exact ih r hr
    · obtain ⟨rfl, _⟩ := lm_pure h; exact ih

theorem decls_dom {sc : Scope V} : ∀ {out : List RNode} {is : List (Inst V)}, MadeL P C sc out is →
    (∀ r ∈ out, (∃ a b, r = .constTag a b) ∨ ∃ a b, r = .snippet a b) → domL is = []
  | _, _, .nil, _ => rfl
  | _, _, .cons hx hr, h => by
    rw [made_decl (h _ (List.mem_cons_self ..)) hx, domL, dom,
      decls_dom hr (fun r hr => h r (List.mem_cons_of_mem _ hr))]; rfl

/-- **The DOM nodes of a fragment are those of its nodes, in source order** (markup.fragment.order), after
    its instantiation (`mList_made`, `mount_made`) and after every update (`uList_made`, `update_made`):
    they are the DOM nodes of the pieces of the cleaned fragment, one piece after the other (`Pieces`),
    and the cleaned fragment has its nodes in the order of the source (`clean_order`). The fragment is any
    fragment of a template: the component root, whose nodes are those of the mount target, the content of
    an element, whose nodes are its children (`made_element`), or the content of a block. Every piece is
    evaluated in the one scope `sc`, that of the instantiation or of the last update. -/
theorem fragment_order {sc : Scope V} {n : Nat} {f : FCtx} {parent : PKind} {nodes : List Node} {s s' : LState}
    {out : List RNode} {is : List (Inst V)}
    (h : lowerFragX cfg comps renderCall (n + 1) f parent nodes s = .ok (out, s')) (hm : MadeL P C sc out is) :
    Pieces cfg comps renderCall P C sc (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
        (cleanN (wctxX cfg f (fragNs f.cls f.inh parent nodes)) nodes) (domL is) ∧
      List.Sublist ((cleanN (wctxX cfg f (fragNs f.cls f.inh parent nodes)) nodes).map shell) (nodes.map shell) := by
  simp only [lowerFragX] at h
  split at h
  · obtain ⟨_, _, h, _⟩ := lm_bind h; exact (lm_throw h).elim
  obtain ⟨group, _, _, h⟩ := lm_bind h
  obtain ⟨decls, _, hd, h⟩ := lm_bind h
  obtain ⟨body, _, hb, h⟩ := lm_bind h
  obtain ⟨rfl, _⟩ := lm_pure h
  obtain ⟨xs, ys, rfl, h1, h2⟩ := madeL_append hm
  refine ⟨?_, clean_order _ _⟩
  rw [domL_append, decls_dom h1 (decls_decl _ hd), List.nil_append]
  exact runs_pieces _ hb h2

/-- `mount` of a lowered fragment in the scope `sc` is `fragment_order` (markup.fragment.order,
    sec-term-mount), in `sc` with the const tags and the snippets of the fragment. -/
theorem mount_order {n g k : Nat} {f : FCtx} {parent : PKind} {nodes : List Node} {s s' : LState}
    {out : List RNode} {p : List Nat} {sc : Scope V} {is : List (Inst V)}
    (h : lowerFragX cfg comps renderCall (n + 1) f parent nodes s = .ok (out, s'))
    (hm : mount P C g k p sc out = .ok is) :
    ∃ s, fragScope C sc out = .ok s ∧
      Pieces cfg comps renderCall P C s (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
        (cleanN (wctxX cfg f (fragNs f.cls f.inh parent nodes)) nodes) (domL is) :=
  have ⟨s, hs, hm⟩ := mount_made hm
  ⟨s, hs, (fragment_order h hm).1⟩

/-- `update` of a lowered fragment in the scope `sc` is `fragment_order` (markup.fragment.order, sec-effects),
    in the new scope: the pieces are those of the current state, not of the state before. -/
theorem update_order {n g k : Nat} {f : FCtx} {parent : PKind} {nodes : List Node} {s s' : LState}
    {out : List RNode} {p : List Nat} {sc : Scope V} {xs is : List (Inst V)}
    (h : lowerFragX cfg comps renderCall (n + 1) f parent nodes s = .ok (out, s'))
    (hm : update P C g k p sc out xs = .ok is) :
    ∃ s, fragScope C sc out = .ok s ∧
      Pieces cfg comps renderCall P C s (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
        (cleanN (wctxX cfg f (fragNs f.cls f.inh parent nodes)) nodes) (domL is) :=
  have ⟨s, hs, hm⟩ := update_made hm
  ⟨s, hs, (fragment_order h hm).1⟩

/-! ## Reading the pieces -/

/-- The pieces before a node and after it (markup.fragment.order): the DOM nodes of the nodes before the
    node come before its own, and those of the nodes after it come after. For a node of a text run the
    piece is the whole run. -/
theorem pieces_split {sc : Scope V} {f : FCtx} {fns : Ns} {nodes : List Node} {ds : List (DomNode V)}
    (h : Pieces cfg comps renderCall P C sc f fns nodes ds) :
    ∀ pre nd post, nodes = pre ++ nd :: post →
      ∃ a nds b d1 d d2, nodes = a ++ nds ++ b ∧ ds = d1 ++ d ++ d2 ∧ nd ∈ nds ∧ a.length ≤ pre.length ∧
        pre.length < a.length + nds.length ∧ Pieces cfg comps renderCall P C sc f fns a d1 ∧
        Piece cfg comps renderCall P C sc f fns nds d ∧ Pieces cfg comps renderCall P C sc f fns b d2 := by
  induction h with
  | nil => intro pre nd post h; cases pre <;> cases h
  | @cons nds rest ds ds' hp hps hmax ih =>
    intro pre nd post he
    by_cases hl : pre.length < nds.length
    · refine ⟨[], nds, rest, [], ds, ds', rfl, rfl, ?_, Nat.zero_le _, by simpa using hl, .nil, hp, hps⟩
      have := congrArg (·[pre.length]?) he
      simp only [List.getElem?_append_left hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at this
      exact List.mem_of_getElem? this
    · have hl : nds.length ≤ pre.length := Nat.le_of_not_lt hl
      obtain ⟨q, hq⟩ : ∃ q, pre = nds ++ q := by
        have := congrArg (List.take nds.length) he
        rw [List.take_left', List.take_append_of_le_length hl] at this
        · exact ⟨pre.drop nds.length, by conv => lhs; rw [← List.take_append_drop nds.length pre, ← this]⟩
        · rfl
      subst hq
      rw [List.append_assoc] at he
      obtain ⟨a, m, b, d1, d, d2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih q nd post (List.append_cancel_left he)
      refine ⟨nds ++ a, m, b, ds ++ d1, d, d2, by rw [h1]; simp, by rw [h2]; simp, h3, by simp; omega,
        by simp; omega, .cons hp h6 (fun hall x hx => hmax hall x ?_), h7, h8⟩
      cases a with
      | nil => cases hx
      | cons y a => rw [h1]; exact hx

/-- **A text node produces one `Text` node, or contributes to one** (text.runtime.node): the text node `t`
    of the cleaned fragment lies in a piece that is a text run; the piece is exactly one `Text` node, whose
    data is the values of the texts and of the expressions of the run in order; and when the run is `t`
    alone, the data is the value of `t`. -/
theorem text_node {sc : Scope V} {f : FCtx} {fns : Ns} {pre post : List Node} {t : Text} {ds : List (DomNode V)}
    (h : Pieces cfg comps renderCall P C sc f fns (pre ++ .text t :: post) ds) :
    ∃ a nds b d1 d2 id str, pre ++ .text t :: post = a ++ nds ++ b ∧ ds = d1 ++ .text id str :: d2 ∧
      a.length ≤ pre.length ∧ pre.length < a.length + nds.length ∧ .text t ∈ nds ∧
      (∀ nd ∈ nds, isRun nd = true) ∧ textRun C sc (partsOf nds) = .ok str ∧
      Pieces cfg comps renderCall P C sc f fns a d1 ∧ Pieces cfg comps renderCall P C sc f fns b d2 ∧
      (nds = [.text t] → str = t.data) := by
  obtain ⟨a, nds, b, d1, d, d2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := pieces_split h pre _ post rfl
  cases h7 with
  | @run _ id str hne hall he =>
    refine ⟨a, nds, b, d1, d2, id, str, h1, by simpa using h2, h4, h5, h3, hall, he, h6, h8, fun e => ?_⟩
    subst e
    simp only [partsOf, List.filterMap, partOf, textRun] at he
    have := E.pure_ok he
    simpa using this.symm
  | node hr => rw [List.mem_singleton] at h3; subst h3; cases hr

/-- **A preserved comment produces a `Comment` node with its data, at its position**
    (markup.comment.preserved): between the DOM nodes of the nodes before it and those of the nodes after
    it. -/
theorem comment_node {sc : Scope V} {f : FCtx} {fns : Ns} {pre post : List Node} {c : Comment} {ds : List (DomNode V)}
    (h : Pieces cfg comps renderCall P C sc f fns (pre ++ .comment c :: post) ds) :
    ∃ d1 d2 id, ds = d1 ++ .comment id c.data :: d2 ∧ Pieces cfg comps renderCall P C sc f fns pre d1 ∧
      Pieces cfg comps renderCall P C sc f fns post d2 := by
  obtain ⟨a, nds, b, d1, d, d2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := pieces_split h pre _ post rfl
  cases h7 with
  | run _ hall => exact absurd (hall _ h3) (by simp [isRun])
  | @node nd r xs n s s' _ hl hm =>
    rw [List.mem_singleton] at h3; subst h3
    have hlen : a.length = pre.length := by simp at h5; omega
    rw [List.append_assoc] at h1
    obtain ⟨rfl, hb⟩ := List.append_inj h1 hlen.symm
    simp at hb; subst hb
    cases n with
    | zero => simp only [lowerNodeX] at hl; exact (lm_throw hl).elim
    | succ n =>
      simp only [lowerNodeX] at hl
      split at hl
      · obtain ⟨rfl, _⟩ := lm_pure hl
        cases hm with
        | cons hx hr =>
          cases hr
          obtain ⟨id, d, ks, _, rfl, _, _, _⟩ := made_element hx
          refine ⟨d1, d2, id, ?_, h6, h8⟩
          rw [h2]; simp [domL, dom, mkNode, dec_comment]
      · exact (lm_throw hl).elim

/-- **Every comment of a fragment is kept, in its place among the other nodes** (markup.comment.preserved,
    sec-cleanfragmentnodes step 1): with `preserveComments`, the nodes of the cleaned fragment that are not
    text nodes are the comments and the nodes that render in place, in source order. Without it there is
    no comment (markup.comment.removed). -/
theorem comments_kept (c : Markup.WCtx) (ns : List Node) :
    (cleanN c ns).filter (fun n => match n with | .comment _ => true | _ => false) =
      if c.preserveComments then ns.filter (fun n => match n with | .comment _ => true | _ => false) else [] := by
  have h := congrArg (List.filter (fun n => match n with | .comment _ => true | _ => false)) (cleanN_others c ns)
  rw [List.filter_filter] at h
  have e : ∀ n : Node, ((match n with | .comment _ => true | _ => false) && !isTextN n) =
      (match n with | .comment _ => true | _ => false) := by intro n; cases n <;> rfl
  simp only [e] at h
  rw [h, List.filter_filter]
  unfold step1N
  rw [List.filter_filter]
  split
  · rename_i hp
    apply List.filter_congr
    intro n _
    cases n <;> simp [proj, isTextN, hp]
  · rename_i hp
    apply List.filter_eq_nil_iff.mpr
    intro n _
    cases n <;> simp [proj, hp]

end

end SvelteRender.Pkg02Markup08
