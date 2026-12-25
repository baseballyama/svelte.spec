/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: the walk of the template reads the static
  oracle only through the bound names of patterns (`JsStatic.boundNames`,
  sec-template-declarations), which the scope analysis does not replace. So the fragments of a
  component and their scopes are the same on the oracle of the analysis and on the tables.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Analysis

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic

set_option linter.unusedSectionVars false

variable {st st' : JsStatic} (h : st.boundNames = st'.boundNames)

include h

theorem fragDecls_congr (sc : ScopeKind) (ns : List Node) :
    fragDecls st sc ns = fragDecls st' sc ns := by
  unfold fragDecls
  congr 1
  funext n
  cases n <;> simp only [nodeDecls, h]

theorem letBindings_congr (s : ScopeKind) (is : List AttrItem) :
    letBindings st s is = letBindings st' s is := by
  unfold letBindings; rw [h]

theorem plainFrame_congr (k : ScopeKind) (e : List Binding) (ns : List Node) :
    plainFrame st k e ns = plainFrame st' k e ns := by
  unfold plainFrame; rw [fragDecls_congr h]

theorem contentFrame_congr (f : ElementForm) (l : List AttrItem) (ns : List Node) :
    contentFrame st f l ns = contentFrame st' f l ns := by
  unfold contentFrame
  rw [plainFrame_congr h, fragDecls_congr h, letBindings_congr h, letBindings_congr h]

theorem snippetHead_congr (b : SnippetBlock) : snippetHead st b = snippetHead st' b := by
  unfold snippetHead; rw [h]

theorem awaitHead_congr (f : BindingForm) (cl : AwaitClause) :
    awaitHead st f cl = awaitHead st' f cl := by
  unfold awaitHead; rw [h]

theorem eachFrame_congr (b : EachBlock) : eachFrame st b = eachFrame st' b := by
  unfold eachFrame; rw [fragDecls_congr h, h]

theorem snippetFrame_congr (b : SnippetBlock) : snippetFrame st b = snippetFrame st' b := by
  unfold snippetFrame; rw [fragDecls_congr h, h]

theorem awaitFrame_congr (f : BindingForm) (cl : AwaitClause) :
    awaitFrame st f cl = awaitFrame st' f cl := by
  unfold awaitFrame; rw [fragDecls_congr h, h]

theorem instanceFrame_congr (c : Component) : instanceFrame st c = instanceFrame st' c := by
  unfold instanceFrame implicitBindings; rw [h]

mutual

theorem visitNode_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ n, visitNode st env anc ign n = visitNode st' env anc ign n
  | .element e => by simp only [visitNode]; exact visitElement_congr env anc ign e
  | .ifBlock b => by simp only [visitNode]; exact visitIf_congr env anc ign b
  | .eachBlock b => by simp only [visitNode]; exact visitEach_congr env anc ign b
  | .awaitBlock b => by simp only [visitNode]; exact visitAwait_congr env anc ign b
  | .keyBlock b => by simp only [visitNode]; exact visitKey_congr env anc ign b
  | .snippetBlock b => by simp only [visitNode]; exact visitSnippet_congr env anc ign b
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .debugTag _ | .declarationTag _ => by simp only [visitNode]

theorem visitNodes_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ (ns : List Node) (pend : List String),
      visitNodes st env anc ign pend ns = visitNodes st' env anc ign pend ns
  | [], _ => by simp only [visitNodes]
  | n :: ns, pend => by
    have h1 := visitNode_congr env anc (ign ++ pend) n
    have h2 := fun p => visitNodes_congr env anc ign ns p
    cases n <;> simp only [visitNodes, h1, h2]

theorem visitElement_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ e, visitElement st env anc ign e = visitElement st' env anc ign e
  | ⟨form, name, _, attrs, children, _, _⟩ => by
    simp only [visitElement, contentFrame_congr h]
    rw [visitNodes_congr _ _ _ children]

theorem visitIf_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitIf st env anc ign b = visitIf st' env anc ign b
  | ⟨bs, alt, _⟩ => by
    simp only [visitIf]
    rw [visitBranches_congr _ _ _ bs, visitElse_congr _ _ _ alt]

theorem visitBranches_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ bs, visitBranches st env anc ign bs = visitBranches st' env anc ign bs
  | [] => by simp only [visitBranches]
  | b :: bs => by
    simp only [visitBranches]
    rw [visitBranch_congr _ _ _ b, visitBranches_congr _ _ _ bs]

theorem visitBranch_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitBranch st env anc ign b = visitBranch st' env anc ign b
  | ⟨_, body, _⟩ => by
    simp only [visitBranch, plainFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitElse_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ o, visitElse st env anc ign o = visitElse st' env anc ign o
  | none => by simp only [visitElse]
  | some body => by
    simp only [visitElse, plainFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitEach_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitEach st env anc ign b = visitEach st' env anc ign b
  | ⟨_, _, _, _, body, fb, _⟩ => by
    simp only [visitEach, eachFrame_congr h]
    rw [visitNodes_congr _ _ _ body, visitEachElse_congr _ _ _ _ _ fb]

theorem visitEachElse_congr (env : Env) (anc : List Anc) (ign : List String) (k : Bool) (n : Nat) :
    ∀ o, visitEachElse st env anc ign k n o = visitEachElse st' env anc ign k n o
  | none => by simp only [visitEachElse]
  | some body => by
    simp only [visitEachElse, plainFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitAwait_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitAwait st env anc ign b = visitAwait st' env anc ign b
  | ⟨_, p, t, c, _⟩ => by
    simp only [visitAwait]
    rw [visitPending_congr _ _ _ p, visitClause_congr _ _ _ _ _ t, visitClause_congr _ _ _ _ _ c]

theorem visitPending_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ o, visitPending st env anc ign o = visitPending st' env anc ign o
  | none => by simp only [visitPending]
  | some body => by
    simp only [visitPending, plainFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitClause_congr (env : Env) (anc : List Anc) (ign : List String) (f : BindingForm)
    (k : FragKind) : ∀ o, visitClause st env anc ign f k o = visitClause st' env anc ign f k o
  | none => by simp only [visitClause]
  | some ⟨_, body, _, _⟩ => by
    simp only [visitClause, awaitFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitKey_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitKey st env anc ign b = visitKey st' env anc ign b
  | ⟨_, body, _⟩ => by
    simp only [visitKey, plainFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

theorem visitSnippet_congr (env : Env) (anc : List Anc) (ign : List String) :
    ∀ b, visitSnippet st env anc ign b = visitSnippet st' env anc ign b
  | ⟨_, _, _, body, _⟩ => by
    simp only [visitSnippet, snippetFrame_congr h]
    rw [visitNodes_congr _ _ _ body]

end

/-- The fragments of the template with their scopes (sec-scope-tree). -/
theorem fragVisits_congr (c : Component) : fragVisits st c = fragVisits st' c := by
  simp only [fragVisits, rootEnv, rootFrame, plainFrame_congr h, instanceFrame_congr h,
    visitNodes_congr h]

theorem nodeFrags_congr (env : Env) (anc : List Anc) (n : Node) :
    nodeFrags st env anc n = nodeFrags st' env anc n := by
  cases n <;> simp only [nodeFrags, eachFrame_congr h, awaitHead_congr h, snippetHead_congr h]

/-- The JavaScript fragments of a component with their scopes (sec-identifier-resolution). -/
theorem fragOccs_congr (c : Component) : fragOccs st c = fragOccs st' c := by
  have hn : nodeFrags st = nodeFrags st' := by
    funext env anc n; exact nodeFrags_congr h env anc n
  simp only [fragOccs, instanceEnv, instanceFrame_congr h, fragVisits_congr h, hn]

end SvelteStatic.Pkg01SourceText01
