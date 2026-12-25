/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": a `textarea` element of a custom
  renderer component is an ordinary element whose children are rendered as its children
  (renderer.static.textarea; that `textarea_invalid_content` is not an error is
  `textarea_no_error`, Pkg22CustomRenderers02Relax.lean).

  * `lower_textarea`: the lowering of the template that `render` runs (`Unify.lowerNodeU`) keeps the
    content of a `textarea`, texts and expression tags, as one text child with these parts, next to
    all its attributes: the content does not become a `value` attribute.
  * `mount_textarea`, `update_textarea`: at any place of a template, an instance of the element is an
    element with one text node, whose data are the parts in the current scope; an update keeps both
    nodes and sets the data.
  * `textarea_store`: after every run (a mount and updates) of a `textarea`, on the node store of a
    custom renderer (createElement, createTextNode, insert, setAttribute, setText), the target has a
    `textarea` element with its attributes, `value` too, and one text child with the last data.

  Simplification: the parser reads the content of a `textarea` as texts and expression tags only
  (`isRunNode`). The line feed that starts the content as written is not part of it (`content`,
  markup.whitespace.pre-newline); this needs `FCtx.inside` of SvelteRender/UnifyLower.lean to apply
  step 7 of CleanFragmentNodes to `textarea` too.
-/
import SvelteElements.RendererBlocksRun
import SvelteRender.Rows1016Head

namespace SvelteElements.Pkg22CustomRenderers02.Textarea

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false

/-! ## The template -/

/-- The nodes that the content of a `textarea` can have (sec-elements-syntax): texts and expression
    tags. -/
def isRunNode : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

/-- The part of a text run that a node of the content gives (sec-expression-tag-runtime). -/
def partOf : Node → Option TPart
  | .text t => some (.text t.data)
  | .expressionTag t => some (.expr t.expr)
  | _ => none

/-- **The content of a `textarea` element** whose nodes in the source text are `ns`
    (markup.whitespace.pre-newline): these nodes, without one line feed (optionally preceded by
    U+000D) at the start of the first text; a text that is then empty is no node
    (sec-cleanfragmentnodes step 7). No other white space changes. -/
def content : List Node → List Node
  | .text t :: rest =>
    if startsNl t.data.toList then
      if stripNl t.data.toList = [] then rest
      else .text { t with data := String.ofList (stripNl t.data.toList) } :: rest
    else .text t :: rest
  | ns => ns

/-- The parts of the text child of a `textarea` with the nodes `ns` in the source text. -/
def contentParts (ns : List Node) : List TPart := (content ns).filterMap partOf

/-- `content`, for a first text that starts with a line feed `lf`. -/
theorem contentParts_lf (t : SvelteCore.Text) (rest : List Node) (lf s : List Char)
    (hlf : lf = ['\n'] ∨ lf = ['\r', '\n']) (ht : t.data.toList = lf ++ s) :
    contentParts (.text t :: rest) =
      (if s = [] then [] else [.text (String.ofList s)]) ++ rest.filterMap partOf := by
  have h1 : startsNl t.data.toList = true := by rw [ht]; rcases hlf with rfl | rfl <;> rfl
  have h2 : stripNl t.data.toList = s := by rw [ht]; rcases hlf with rfl | rfl <;> rfl
  simp only [contentParts, content, h1, h2, ↓reduceIte]
  split <;> simp [partOf]

/-- `content`, for nodes that do not start with a line feed: nothing is removed. The value of an
    expression tag is not looked at (markup.whitespace.pre-newline-value). -/
theorem contentParts_other (ns : List Node)
    (h : ∀ t rest, ns = .text t :: rest → startsNl t.data.toList = false) :
    contentParts ns = ns.filterMap partOf := by
  unfold contentParts content
  split
  · rename_i t rest
    simp [h t rest rfl]
  · rfl

theorem content_run {ns : List Node} (h : ∀ x ∈ ns, isRunNode x = true) :
    ∀ x ∈ content ns, isRunNode x = true := by
  intro x hx
  unfold content at hx
  split at hx
  · split at hx
    · split at hx
      · exact h x (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact h x (List.mem_cons_of_mem _ hx)
    · exact h x hx
  · exact h x hx

section lowering
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

theorem clean_run (f : FCtx) (fns : Ns) (hp : f.preserve = true) (hpre : f.parentPre = true)
    (ns : List Node) (h : ∀ x ∈ ns, isRunNode x = true) : cleanN (wctx f fns) ns = content ns := by
  have h1 : step1N (wctx f fns) ns = ns := by
    unfold step1N
    rw [List.filter_eq_self]
    intro x hx
    have := h x hx
    cases x <;> simp_all [isRunNode, proj]
  unfold cleanN
  rw [h1]
  simp only [wctx, hp, ↓reduceIte]
  cases ns with
  | nil => rfl
  | cons x xs =>
    have hx := h x (List.mem_cons_self ..)
    cases x <;> first
      | (simp [isRunNode] at hx; done)
      | (simp [step7N, content, proj, setText, hpre]; done)

theorem decls_run : ∀ (n : Nat) (f : FCtx) (g : List (String × Nat)) (ns : List Node) (s : LState)
    (out : List RNode) (s' : LState), (∀ x ∈ ns, isRunNode x = true) →
    lowerDeclsU comps rc n f g ns s = .ok (out, s') → out = []
  | 0, _, _, _, _, _, _, _, h => by
    simp [lowerDeclsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | _ + 1, _, _, [], _, _, _, _, h => by
    simp only [lowerDeclsU] at h; exact (spure_ok h).1.symm
  | n + 1, f, g, x :: xs, s, out, s', hr, h => by
    simp only [lowerDeclsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    have ih := decls_run n f g xs s tail s1 (fun y hy => hr y (List.mem_cons_of_mem _ hy)) ht
    have hx := hr x (List.mem_cons_self ..)
    cases x <;> first
      | (simp [isRunNode] at hx; done)
      | (rw [← (spure_ok h1).1]; exact ih)

theorem specials_run : ∀ (n : Nat) (f : FCtx) (ns : List Node) (s : LState)
    (out : List RNode) (s' : LState), (∀ x ∈ ns, isRunNode x = true) →
    lowerSpecialsU comps rc n f ns s = .ok (out, s') → out = []
  | 0, _, _, _, _, _, _, h => by
    simp [lowerSpecialsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | _ + 1, _, [], _, _, _, _, h => by
    simp only [lowerSpecialsU] at h; exact (spure_ok h).1.symm
  | n + 1, f, x :: xs, s, out, s', hr, h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    have ih := specials_run n f xs s tail s1 (fun y hy => hr y (List.mem_cons_of_mem _ hy)) ht
    have hx := hr x (List.mem_cons_self ..)
    cases x <;> first
      | (simp [isRunNode] at hx; done)
      | (rw [← (spure_ok h1).1]; exact ih)

theorem takeWhile_run (p : Node → Bool) : ∀ (ns : List Node), (∀ x ∈ ns, p x = true) →
    ns.takeWhile p = ns
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.takeWhile_cons, h x (List.mem_cons_self ..)]
    simp only [↓reduceIte]
    rw [takeWhile_run p xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem runs_run (n : Nat) (f : FCtx) (fns : Ns) (ns : List Node) (s : LState) (out : List RNode)
    (s' : LState) (hr : ∀ x ∈ ns, isRunNode x = true) (hne : ns ≠ [])
    (h : lowerRunsU comps rc n f fns ns s = .ok (out, s')) :
    out = [.text (ns.filterMap partOf)] := by
  cases n with
  | zero => simp [lowerRunsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | succ n =>
    cases ns with
    | nil => exact absurd rfl hne
    | cons x xs =>
      have hx := hr x (List.mem_cons_self ..)
      have htake := takeWhile_run isRunNode (x :: xs) hr
      cases x with
      | text t =>
        simp only [lowerRunsU] at h
        change (lowerRunsU comps rc n f fns
            (((Node.text t :: xs).drop (((Node.text t :: xs).takeWhile isRunNode).length))) >>= fun tail =>
          pure (RNode.text (((Node.text t :: xs).takeWhile isRunNode).filterMap partOf) :: tail)) s =
            .ok (out, s') at h
        rw [htake, List.drop_length] at h
        obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
        have : tail = [] := by
          cases n with
          | zero => simp [lowerRunsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at ht; cases ht
          | succ n => simp only [lowerRunsU] at ht; exact (spure_ok ht).1.symm
        rw [← (spure_ok h1).1, this]
      | expressionTag t =>
        simp only [lowerRunsU] at h
        change (lowerRunsU comps rc n f fns
            (((Node.expressionTag t :: xs).drop (((Node.expressionTag t :: xs).takeWhile isRunNode).length))) >>= fun tail =>
          pure (RNode.text (((Node.expressionTag t :: xs).takeWhile isRunNode).filterMap partOf) :: tail)) s =
            .ok (out, s') at h
        rw [htake, List.drop_length] at h
        obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
        have : tail = [] := by
          cases n with
          | zero => simp [lowerRunsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at ht; cases ht
          | succ n => simp only [lowerRunsU] at ht; exact (spure_ok ht).1.symm
        rw [← (spure_ok h1).1, this]
      | _ => simp [isRunNode] at hx

theorem lift_ok {α : Type} {x : Except String α} {a : α} {s s' : LState}
    (h : (liftM x : LM α) s = .ok (a, s')) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- **renderer.static.textarea**, the template: when a `textarea` element is lowered, the result is
    an element `textarea` with all its lowered attributes (`lowerAttrs`, a `value` attribute included)
    and one child, the text run of its content in source order, white space included; the line feed
    that starts the content as written is not part of it (`content`,
    markup.whitespace.pre-newline). An element without content has no child. -/
theorem lower_textarea (n : Nat) (f : FCtx) (fns : Ns) (e : Element) (s : LState)
    (out : List RNode) (s' : LState) (hform : e.form = .regular) (hname : e.name = "textarea")
    (hr : ∀ x ∈ e.children, isRunNode x = true)
    (h : lowerNodeU comps rc n f fns (.element e) s = .ok (out, s')) :
    ∃ ns attrs, lowerAttrs e.attributes = .ok attrs ∧
      out = [.element ns "textarea" attrs
        (if content e.children = [] then [] else [.text (contentParts e.children)])] := by
  cases n with
  | zero => simp [lowerNodeU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | succ n =>
    simp only [lowerNodeU, hform] at h
    obtain ⟨u, s1, _, h1⟩ := sbind_ok h
    obtain ⟨attrs, s2, ha, h2⟩ := sbind_ok h1
    obtain ⟨kids, s3, hk, h3⟩ := sbind_ok h2
    obtain ⟨hout, _⟩ := spure_ok h3
    refine ⟨elemNs e.name fns f.encl, attrs, lift_ok ha, ?_⟩
    cases n with
    | zero => simp [lowerFragU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hk; cases hk
    | succ n =>
      obtain ⟨group, decls, specials, body, t1, t2, t3, hd, hs, hb, hkids⟩ :=
        lowerFragU_split comps rc n _ _ _ _ _ _ hk
      rw [clean_run _ _ (by simp [FCtx.inside, hname]) (by simp [FCtx.inside, hname]) _ hr] at hb
      have e1 := decls_run comps rc _ _ _ _ _ _ _ hr hd
      have e2 := specials_run comps rc _ _ _ _ _ _ hr hs
      have e3 : body = if content e.children = [] then [] else [.text (contentParts e.children)] := by
        split
        · rename_i hc
          rw [hc] at hb
          cases n with
          | zero => simp [lowerRunsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hb; cases hb
          | succ n => simp only [lowerRunsU] at hb; exact (spure_ok hb).1.symm
        · rename_i hc
          exact runs_run comps rc _ _ _ _ _ _ _ (content_run hr) hc hb
      rw [← hout, hkids, e1, e2, e3, hname]
      have : "textarea".toLower = "textarea" := by
        rw [← String.toList_inj]
        unfold String.toLower
        rw [String.toList_map]
        decide
      rw [this]
      simp

end lowering

/-! ## The instances -/

section instances
variable {V : Type} (P : SvelteRender.Prog) (C : RCtx V)

theorem bindR {α β ε : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem fragScope_text (sc : Scope V) (parts : List TPart) : fragScope C sc [.text parts] = .ok sc := by
  rfl

/-- **renderer.static.textarea**, mounting: wherever the element is in a template, its instance is
    an element `textarea` with the attributes of the scope and one text node with the parts of the
    content. -/
theorem mount_textarea (g : Nat) (callM) (p : List Nat) (sc : Scope V) (ns : Ns)
    (as : List RAttr) (parts : List TPart) (i : Inst V)
    (h : mNode P C g callM p sc (.element ns "textarea" as [.text parts]) = .ok i) :
    ∃ d s, attrsOf C false sc as = .ok d ∧ textRun C sc parts = .ok s ∧
      i = .elem (g, p) ns "textarea" d [.text (g, 0 :: p) s] := by
  simp only [mNode] at h
  obtain ⟨d, hd, h⟩ := bindR h
  rw [fragScope_text] at h
  obtain ⟨sc', hs, h⟩ := bindR h
  cases hs
  obtain ⟨kids, hk, h⟩ := bindR h
  simp only [mList, mNode] at hk
  obtain ⟨a, ha, hk⟩ := bindR hk
  obtain ⟨s, hs, ha⟩ := bindR ha
  cases ha
  cases hk
  cases h
  exact ⟨d, s, hd, hs, rfl⟩

/-- **renderer.static.textarea**, updating (attr.runtime.update, markup.expression-tag.update): the
    element and its text node are kept, and get the attributes and the text of the new scope. -/
theorem update_textarea (g : Nat) (callM callU) (p : List Nat) (sc : Scope V) (ns : Ns)
    (as : List RAttr) (parts : List TPart) (id id' : NodeId) (ns' : Ns) (tag' : String)
    (d' : EData V) (s' : String) (i : Inst V)
    (h : uNode P C g callM callU p sc (.element ns "textarea" as [.text parts])
      (.elem id ns' tag' d' [.text id' s']) = .ok i) :
    ∃ d s, attrsOf C false sc as = .ok d ∧ textRun C sc parts = .ok s ∧
      i = .elem id ns "textarea" d [.text id' s] := by
  simp only [uNode] at h
  obtain ⟨d, hd, h⟩ := bindR h
  rw [fragScope_text] at h
  obtain ⟨sc', hs, h⟩ := bindR h
  cases hs
  obtain ⟨kids, hk, h⟩ := bindR h
  simp only [uList, uNode] at hk
  obtain ⟨a, ha, hk⟩ := bindR hk
  obtain ⟨s, hs, ha⟩ := bindR ha
  cases ha
  cases hk
  cases h
  exact ⟨d, s, hd, hs, rfl⟩

/-- The scope of the last step of a run is one in which its instances are the element with one text
    node. -/
theorem run_textarea (n : Nat) (path : List Nat) (ns : Ns) (as : List RAttr) (parts : List TPart)
    (g : Nat) (first cur : List (Inst V)) (ups : List (List (Inst V)))
    (hr : CRun P C n path [.element ns "textarea" as [.text parts]] g first ups cur) :
    ∃ sc d s id id', attrsOf C false sc as = .ok d ∧ textRun C sc parts = .ok s ∧
      cur = [.elem id ns "textarea" d [.text id' s]] := by
  induction hr with
  | @mount g sc is hm =>
    cases n with
    | zero => cases hm
    | succ n =>
      simp only [mount] at hm
      obtain ⟨sc', _, hm⟩ := bindR hm
      simp only [mList] at hm
      obtain ⟨a, ha, hm⟩ := bindR hm
      cases hm
      obtain ⟨d, s, h1, h2, h3⟩ := mount_textarea P C _ _ _ _ _ _ _ _ ha
      exact ⟨sc', d, s, _, _, h1, h2, by rw [h3]⟩
  | @update g g' sc first cur cur' ups _ _ hu ih =>
    obtain ⟨_, d0, s0, id, id', _, _, rfl⟩ := ih
    cases n with
    | zero => cases hu
    | succ n =>
      simp only [update] at hu
      obtain ⟨sc', _, hu⟩ := bindR hu
      simp only [uList] at hu
      obtain ⟨a, ha, hu⟩ := bindR hu
      cases hu
      obtain ⟨d, s, h1, h2, h3⟩ := update_textarea P C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
      exact ⟨sc', d, s, id, id', h1, h2, by rw [h3]⟩

/-- **renderer.static.textarea**, on a custom renderer (renderer.tree.elements, renderer.tree.text):
    after every run of a `textarea` with the parts `parts` as its content, the program of the run on
    the node store of a custom renderer leaves one node in the target after those that were there:
    an element `textarea` with the attributes of the last scope and one child, a text with the content
    in the last scope. `value` is an attribute like any other: `d.attrs` has what
    `attrsOf` gives for the attributes (without the parts of `class` and `style`, which
    `SvelteRender.EData` keeps apart: renderer.attr.class), and the text child does not depend on
    them. -/
theorem textarea_store {E : Type} (n : Nat) (path : List Nat) (ns : Ns) (as : List RAttr)
    (parts : List TPart) (g : Nat) (first cur : List (Inst V)) (ups : List (List (Inst V)))
    (hr : CRun P C n path [.element ns "textarea" as [.text parts]] g first ups cur)
    (p len : Nat) (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E))
    (rp : Rec Nat String) (pre : List Nat) (hp : B.1 p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment)
    (hpl : p < len) (hpre : pre.Nodup) (hprel : ∀ c ∈ pre, c < len) (hf : Fresh B.1 len) :
    ∃ (sc : Scope V) (d : EData V) (s : String) (B' : XRef String) (len' x : Nat),
      attrsOf C false sc as = .ok d ∧ textRun C sc parts = .ok s ∧
      execRefX (runProg p (iOfInstL first) (ups.map iOfInstL) len k) B len
        (List.replicate (evRun (iOfInstL first) (ups.map iOfInstL) len) .ok ++ τ) =
          execRefX (k len') B' len' τ ∧
      B'.1 p = some { rp with children := pre ++ [x] } ∧
      ∃ b, ∀ f, b ≤ f → ∃ attrs, B'.1.view f x = some (.elem "textarea" attrs [.text s]) ∧
        ∀ j, getAttr j attrs = getAttr j (setAll d.attrs) := by
  obtain ⟨sc, d, s, id, id', h1, h2, rfl⟩ := run_textarea P C n path ns as parts g first cur ups hr
  obtain ⟨B', len', pns, r1, r2, r3, _, b, r5⟩ :=
    run_client_store P C n path _ g first _ ups hr p len k B τ rp pre hp hk hpl hpre hprel hf
  match pns, r2 with
  | [], r2 => simp [iOfL, iOfInstL, iOfInst] at r2
  | _ :: _ :: _, r2 => simp [iOfL, iOfInstL, iOfInst] at r2
  | [q], r2 =>
    refine ⟨sc, d, s, B', len', q.pos, h1, h2, r1, by simpa using r3, b, fun f hf => ?_⟩
    obtain ⟨ts, ht, he⟩ := r5 f hf
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil] at ht
    cases hv : B'.1.view f q.pos with
    | none => simp [hv] at ht
    | some a =>
      simp only [hv, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ht
      subst ht
      simp only [Inst.viewL, Inst.view, List.append_nil, aOfTreeL, aOfTree] at he
      cases a with
      | elem t as' cs =>
        simp only [AEqL, AEq, and_true] at he
        obtain ⟨rfl, ha, hc⟩ := he
        cases cs with
        | nil => simp [AEqL] at hc
        | cons c cs =>
          cases cs with
          | cons _ _ => simp [AEqL] at hc
          | nil =>
            cases c <;> simp [AEqL, AEq] at hc
            subst hc
            exact ⟨as', rfl, ha⟩
      | _ => simp [AEqL, AEq] at he

end instances

end SvelteElements.Pkg22CustomRenderers02.Textarea
