/-
  Annex D.6 (SvelteRender), render integration: snippets passed as values in the instance tree.

  The instance tree of `SvelteRender/ComponentsTree.lean` has no snippets: a render tag of a
  snippet that a parent declares and a child renders was encoded as content of the child, which was
  a modelling assumption for context.parent.render-tree. This file adds snippets as values with
  their closures (`X`): a component element passes snippet props whose content is declared in the
  template that contains the element and closes over that template's snippet props
  (snippet.scope.closure, component.props.snippets); a render tag `{@render p()}` in a component's
  template instantiates the content of its snippet prop `p` where the tag is, while the component
  context that is current is the one of the component whose template has the render tag
  (sec-renderrendertag, sec-instantiatefragment, sec-currentcomponentcontext: no component context
  is created for the render tag, so the [[Parent]] of an instance in the snippet is the context of
  the component that renders it).

  `xev_expand` proves that this semantics gives the events of the instance tree of the expansion
  (`expand`), in which each render tag is replaced by its content: the encoding of the earlier
  model is a theorem, and the theorems of the instance tree (`mount_read` and the laws of context
  maps) apply to templates with snippets passed as values (`xmount_read`).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import SvelteRender.ComponentsLaws

namespace SvelteRender.Integ

open SvelteRender.Comp

/-- A template with snippets passed as values (sec-snippet-values, sec-componentsnippetprops,
    sec-renderrendertag, component.props.snippets):
    * `comp script snips body`: a component element; `snips` are its snippet props in order (each
      the content of a snippet block of the template that contains the element, or of the content
      of the element passed as `children`, component.props.snippets, component.props.children);
      `body` is the template of its component;
    * `slot s alts`: a branch slot (sec-createbranchslot), as in `Tmpl`;
    * `render i`: `{@render p()}` (sec-renderrendertag) in a component's template, where `p` is the
      snippet prop number `i` of that component. -/
inductive X (K V : Type) where
  | comp (script : List (Stmt K V)) (snips : List (List (X K V))) (body : List (X K V))
  | slot (s : Nat) (alts : List (X K V))
  | render (i : Nat)

/-- A snippet value (snippet.scope.closure): its content and the snippet props of the template that
    declares it, which its own render tags refer to. (sec-renderrendertag) -/
inductive Clo (K V : Type) where
  | mk (content : List (X K V)) (env : List (Clo K V))

variable {K V : Type} [DecidableEq K]

mutual
/-- The events of instantiating a node at `p` (sec-instantiatecomponent, sec-createbranchslot,
    sec-renderrendertag) in the component contexts `chain`, where the snippet props of the
    enclosing component are `env`. A component's snippet props close over the `env` of the
    template that contains the element. A render tag instantiates the content of its snippet with
    the snippet's own `env` (its closure) but in the current component contexts (`chain`): those of
    the component whose template has the render tag. `fuel` bounds the nesting of render tags. -/
def xev : Nat → (Nat → Option Nat) → List (Option (CMap K V)) → List (Clo K V) → Path →
    X K V → List (Ev K V)
  | n, σ, chain, env, p, .comp S snips b =>
    let x := runScript p (inherit chain) 0 none S
    x.2.1 ++ xevL n σ (x.1 :: chain) (snips.map (fun c => Clo.mk c env)) p 0 b
  | n, σ, chain, env, p, .slot s alts => xevSel n σ chain env p (σ s) 0 alts
  | 0, _, _, _, _, .render _ => []
  | n + 1, σ, chain, env, p, .render i =>
    match env[i]? with
    | some (.mk c env0) => xevL n σ chain env0 p 0 c
    | none => []
termination_by n _ _ _ _ t => (n, sizeOf t)

/-- `xev` of the nodes of a fragment at `p` from position `i` (sec-instantiatefragment). -/
def xevL : Nat → (Nat → Option Nat) → List (Option (CMap K V)) → List (Clo K V) → Path → Nat →
    List (X K V) → List (Ev K V)
  | _, _, _, _, _, _, [] => []
  | n, σ, chain, env, p, i, t :: ts => xev n σ chain env (p ++ [i]) t ++ xevL n σ chain env p (i + 1) ts
termination_by n _ _ _ _ _ b => (n, sizeOf b)

/-- `xev` of the branch of key `key` of a slot (sec-updatebranchslot step 3). -/
def xevSel : Nat → (Nat → Option Nat) → List (Option (CMap K V)) → List (Clo K V) → Path →
    Option Nat → Nat → List (X K V) → List (Ev K V)
  | _, _, _, _, _, _, _, [] => []
  | n, σ, chain, env, p, key, i, t :: ts =>
    if key = some i then xev n σ chain env (p ++ [i]) t else xevSel n σ chain env p key (i + 1) ts
termination_by n _ _ _ _ _ _ b => (n, sizeOf b)
end

mutual
/-- The expansion of a template (sec-renderrendertag, sec-getcontextmap): each render tag is replaced by
    the content of its snippet, expanded in the snippet's closure, as the content of a component
    element with an empty instance script (which creates no context map, so `inherit` sees through
    it, sec-getcontextmap step 3). This is the encoding of the earlier model. -/
def expand : Nat → List (Clo K V) → X K V → Tmpl K V
  | n, env, .comp S snips b => .comp S (expandL n (snips.map (fun c => Clo.mk c env)) b)
  | n, env, .slot s alts => .slot s (expandL n env alts)
  | 0, _, .render _ => .comp [] []
  | n + 1, env, .render i =>
    match env[i]? with
    | some (.mk c env0) => .comp [] (expandL n env0 c)
    | none => .comp [] []
termination_by n _ t => (n, sizeOf t)

/-- `expand` of a fragment. (sec-renderrendertag) -/
def expandL : Nat → List (Clo K V) → List (X K V) → List (Tmpl K V)
  | _, _, [] => []
  | n, env, t :: ts => expand n env t :: expandL n env ts
termination_by n _ b => (n, sizeOf b)
end

/-! ## The events depend on the contexts only through `inherit` -/

omit [DecidableEq K] in
theorem inherit_cons_none (ch : List (Option (CMap K V))) : inherit (none :: ch) = inherit ch := rfl

mutual
/-- The events of an instantiation depend on the component contexts only through the map that
    GetContextMap would copy (`inherit`, sec-getcontextmap step 3). -/
theorem inst_events_inherit (σ : Nat → Option Nat) : ∀ (t : Tmpl K V)
    (ch₁ ch₂ : List (Option (CMap K V))) (p : Path), inherit ch₁ = inherit ch₂ →
    (inst σ ch₁ p t).1 = (inst σ ch₂ p t).1
  | .comp S b, ch₁, ch₂, p, h => by
    simp only [inst, h]
    congr 1
    apply instL_events_inherit σ b
    cases (runScript p (inherit ch₂) 0 none S).1 with
    | some m => rfl
    | none => simpa [inherit] using h
  | .slot s alts, ch₁, ch₂, p, h => by
    simp only [inst]
    exact instSel_events_inherit σ alts ch₁ ch₂ p (σ s) 0 h
theorem instL_events_inherit (σ : Nat → Option Nat) : ∀ (b : List (Tmpl K V))
    (ch₁ ch₂ : List (Option (CMap K V))) (p : Path) (i : Nat), inherit ch₁ = inherit ch₂ →
    (instL σ ch₁ p i b).1 = (instL σ ch₂ p i b).1
  | [], _, _, _, _, _ => rfl
  | t :: ts, ch₁, ch₂, p, i, h => by
    simp only [instL]
    rw [inst_events_inherit σ t ch₁ ch₂ _ h, instL_events_inherit σ ts ch₁ ch₂ p (i + 1) h]
theorem instSel_events_inherit (σ : Nat → Option Nat) : ∀ (alts : List (Tmpl K V))
    (ch₁ ch₂ : List (Option (CMap K V))) (p : Path) (key : Option Nat) (i : Nat),
    inherit ch₁ = inherit ch₂ → (instSel σ ch₁ p key i alts).1 = (instSel σ ch₂ p key i alts).1
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, ch₁, ch₂, p, key, i, h => by
    simp only [instSel]
    split
    · exact inst_events_inherit σ t ch₁ ch₂ _ h
    · exact instSel_events_inherit σ ts ch₁ ch₂ p key (i + 1) h
end

/-! ## Snippets as values are their expansion -/

mutual
/-- **Snippets passed as values are rendered in the contexts of the renderer**
    (context.parent.render-tree, sec-renderrendertag): the events of a template with snippet props
    and render tags are those of its expansion, in which the content of each snippet is placed under
    the render tag that renders it, in the template of the component that renders it. -/
theorem xev_expand (σ : Nat → Option Nat) : ∀ (n : Nat) (t : X K V)
    (chain : List (Option (CMap K V))) (env : List (Clo K V)) (p : Path),
    xev n σ chain env p t = (inst σ chain p (expand n env t)).1
  | n, .comp S snips b, chain, env, p => by
    simp only [xev, expand, inst]
    rw [xevL_expand σ n b]
  | n, .slot s alts, chain, env, p => by
    simp only [xev, expand, inst]
    exact xevSel_expand σ n alts chain env p (σ s) 0
  | 0, .render i, chain, env, p => by simp [xev, expand, inst, runScript, instL]
  | n + 1, .render i, chain, env, p => by
    simp only [xev, expand]
    cases env[i]? with
    | none => simp [inst, runScript, instL]
    | some c =>
      cases c with
      | mk c env0 =>
        simp only [inst, runScript, List.nil_append, List.append_nil]
        rw [xevL_expand σ n c chain env0 p 0]
        exact instL_events_inherit σ _ _ _ p 0 (inherit_cons_none chain).symm
theorem xevL_expand (σ : Nat → Option Nat) : ∀ (n : Nat) (b : List (X K V))
    (chain : List (Option (CMap K V))) (env : List (Clo K V)) (p : Path) (i : Nat),
    xevL n σ chain env p i b = (instL σ chain p i (expandL n env b)).1
  | _, [], _, _, _, _ => by simp [xevL, expandL, instL]
  | n, t :: ts, chain, env, p, i => by
    simp only [xevL, expandL, instL]
    rw [xev_expand σ n t, xevL_expand σ n ts]
theorem xevSel_expand (σ : Nat → Option Nat) : ∀ (n : Nat) (alts : List (X K V))
    (chain : List (Option (CMap K V))) (env : List (Clo K V)) (p : Path) (key : Option Nat)
    (i : Nat), xevSel n σ chain env p key i alts = (instSel σ chain p key i (expandL n env alts)).1
  | _, [], _, _, _, _, _ => by simp [xevSel, expandL, instSel]
  | n, t :: ts, chain, env, p, key, i => by
    simp only [xevSel, expandL, instSel]
    split
    · exact xev_expand σ n t chain env (p ++ [i])
    · exact xevSel_expand σ n ts chain env p key (i + 1)
end

/-- `mount` for templates with snippets passed as values (sec-mount): the root context with the
    `context` option, no snippet props at the root. -/
def xmount (n : Nat) (σ : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : X K V) : List (Ev K V) :=
  xev n σ (opt :: caller) [] [] t

/-- **Context reads with snippets passed as values** (context.parent.render-tree, context.get,
    context.get.nearest, context.set.no-effect-on-ancestors): every value that `getContext`,
    `hasContext` or `getAllContexts` gives in a mounted template with snippets passed as values is
    what the statement gives on the map of the root context with the `setContext` calls of its
    ancestors in the expansion (where an instance inside a snippet is under the render tag, in the
    template of the component that renders the snippet) applied from the outermost, then those of
    its own script before it. -/
theorem xmount_read (n : Nat) (σ : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : X K V) (e : Ev K V) (he : e ∈ xmount n σ caller opt t)
    (hr : e.isRead = true) :
    ∃ c A S j s, Loc σ [] (expand n [] t) c A S ∧ S[j]? = some s ∧
      readEv c j (applySets ((A.map setsOf).flatten ++ setsOf (S.take j))
        (ctxMap (inherit caller) opt)) s = some e := by
  simp only [xmount] at he
  rw [xev_expand] at he
  exact mount_read σ caller opt (expand n [] t) e he hr

/-- An example (context.parent.render-tree): a component `D` sets `a` to 1 and passes a snippet
    whose content is a component that reads `a` to a component `Q`, which sets `a` to 2 and renders
    the snippet. The reader sees 2, the value of the renderer `Q`. -/
theorem render_tree_example :
    xmount 3 (fun _ => none) [] none
      (X.comp [.set "a" (1 : Int)] []
        [.comp [.set "a" 2] [[.comp [.get "a"] [] []]] [.render 0]]) =
      [.got [0, 0, 0] 0 (some 2)] := by
  simp [xmount, xev, xevL, runScript, stepStmt, inherit, ctxMap, cset, cget]

end SvelteRender.Integ
