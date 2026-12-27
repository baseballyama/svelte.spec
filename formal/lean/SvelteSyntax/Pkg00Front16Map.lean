/-
  Annex D.4 (SvelteSyntax), work package 00-front-16: **the abstract syntax with other positions**
  (sec-grammar-notation-abstract-syntax, notation.tests.whitespace-insignificant). `g* m` writes
  `m.st` of its start and `m.en` of its stop for each span; the texts and the shape stay.
-/
import SvelteSyntax.SyntaxFullSheet
import SvelteSyntax.Pkg00Front03Nodes

namespace SvelteSyntax.Pkg00Front16

open SvelteCore

/-- A map of positions (sec-grammar-notation-abstract-syntax): of the starts, and of the ends. -/
structure Pm where
  st : Nat → Nat
  en : Nat → Nat
  /-- For the end of an element without an end tag (sec-closed-by-end-tag). -/
  im : Nat → Nat

/-- One map after another. -/
def Pm.comp (m k : Pm) : Pm := ⟨fun p => m.st (k.st p), fun p => m.en (k.en p), fun p => m.im (k.im p)⟩
/-- The map that changes nothing. -/
def Pm.id : Pm := ⟨fun p => p, fun p => p, fun p => p⟩

section
variable (m : Pm)

/-- A span with other positions (sec-grammar-notation-abstract-syntax). -/
def gSpan (s : Span) : Span := ⟨m.st s.start, m.en s.stop⟩
/-- The span of an element with other positions (sec-regular-elements-syntax). -/
def gESpan (e : ElementEnd) (s : Span) : Span := ⟨m.st s.start, if e = .implicit then m.im s.stop else m.en s.stop⟩
/-- A JavaScript fragment with other positions (sec-external-nonterminals). -/
def gJs (j : Js) : Js := ⟨j.kind, gSpan m j.span, j.text⟩
/-- An identifier with other positions (sec-identifier). -/
def gIdent (i : Ident) : Ident := ⟨i.name, gSpan m i.span⟩
/-- A chunk of an attribute value with other positions (sec-attribute-values). -/
def gChunk : Chunk → Chunk
  | .text raw data s => .text raw data (gSpan m s)
  | .expression e s => .expression (gJs m e) (gSpan m s)
/-- An attribute value with other positions (sec-attribute-values). -/
def gValue : AttrValue → AttrValue
  | .boolean => .boolean
  | .expression e s sp => .expression (gJs m e) s (gSpan m sp)
  | .chunks q cs => .chunks q (cs.map (gChunk m))
/-- A directive with other positions (sec-directives). -/
def gDirective (d : Directive) : Directive :=
  { d with value := d.value.map (gValue m), nameSpan := gSpan m d.nameSpan, span := gSpan m d.span }
/-- An item of a start tag with other positions (sec-attributes-syntax). -/
def gItem : AttrItem → AttrItem
  | .attribute a => .attribute { name := a.name, nameSpan := gSpan m a.nameSpan, value := gValue m a.value,
                                 span := gSpan m a.span }
  | .spread e s => .spread (gJs m e) (gSpan m s)
  | .directive d => .directive (gDirective m d)
  | .attach e s => .attach (gJs m e) (gSpan m s)

mutual
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gNode : Node → Node
  | .text t => .text { t with span := gSpan m t.span }
  | .comment c => .comment { c with span := gSpan m c.span }
  | .expressionTag t => .expressionTag ⟨gJs m t.expr, gSpan m t.span⟩
  | .element e => .element (gElement e)
  | .ifBlock b => .ifBlock (gIf b)
  | .eachBlock b => .eachBlock (gEach b)
  | .awaitBlock b => .awaitBlock (gAwait b)
  | .keyBlock b => .keyBlock (gKey b)
  | .snippetBlock b => .snippetBlock (gSnippet b)
  | .htmlTag t => .htmlTag ⟨gJs m t.expr, gSpan m t.span⟩
  | .renderTag t => .renderTag ⟨gJs m t.expr, gSpan m t.span⟩
  | .constTag t => .constTag ⟨gJs m t.pattern, gJs m t.init, gSpan m t.span⟩
  | .debugTag t => .debugTag ⟨t.expr.map (gJs m), gSpan m t.span⟩
  | .declarationTag t => .declarationTag ⟨gJs m t.declaration, gSpan m t.span⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gNodes : List Node → List Node
  | [] => []
  | n :: ns => gNode n :: gNodes ns
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gElement : Element → Element
  | ⟨form, name, ns, attributes, children, ending, s⟩ =>
    ⟨form, name, gSpan m ns, attributes.map (gItem m), gNodes children, ending, gESpan m ending s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gBranch : IfBranch → IfBranch
  | ⟨test, body, s⟩ => ⟨gJs m test, gNodes body, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gBranches : List IfBranch → List IfBranch
  | [] => []
  | b :: bs => gBranch b :: gBranches bs
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gOptNodes : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (gNodes ns)
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gIf : IfBlock → IfBlock
  | ⟨branches, alternate, s⟩ => ⟨gBranches branches, gOptNodes alternate, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gEach : EachBlock → EachBlock
  | ⟨expression, context, index, key, body, fallback, s⟩ =>
    ⟨gJs m expression, context.map (gJs m), index.map (gIdent m), key.map (gJs m), gNodes body,
      gOptNodes fallback, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gClause : AwaitClause → AwaitClause
  | ⟨pattern, body, o, s⟩ => ⟨pattern.map (gJs m), gNodes body, o, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gOptClause : Option AwaitClause → Option AwaitClause
  | none => none
  | some c => some (gClause c)
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gAwait : AwaitBlock → AwaitBlock
  | ⟨expression, pending, thenClause, catchClause, s⟩ =>
    ⟨gJs m expression, gOptNodes pending, gOptClause thenClause, gOptClause catchClause, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gKey : KeyBlock → KeyBlock
  | ⟨expression, body, s⟩ => ⟨gJs m expression, gNodes body, gSpan m s⟩
/-- A node of a fragment, or a part of one, with other positions (sec-fragments-syntax). -/
def gSnippet : SnippetBlock → SnippetBlock
  | ⟨name, tp, parameters, body, s⟩ => ⟨gIdent m name, tp, gJs m parameters, gNodes body, gSpan m s⟩
end

/-- `gNodes` node by node (sec-fragments-syntax). -/
theorem gNodes_map (ns : List Node) : gNodes m ns = ns.map (gNode m) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [gNodes, ih]
/-- `gBranches` branch by branch (sec-if-block-syntax). -/
theorem gBranches_map (ns : List IfBranch) : gBranches m ns = ns.map (gBranch m) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [gBranches, ih]

/-- A declarator with other positions (sec-script-content). -/
def gDeclarator (d : Declarator) : Declarator :=
  { pattern := gJs m d.pattern, names := d.names.map (gIdent m), init := d.init.map (gJs m) }
/-- An import specifier with other positions (sec-script-content). -/
def gImport : ImportSpecifier → ImportSpecifier
  | .defaultImport i => .defaultImport (gIdent m i)
  | .namespaceImport i => .namespaceImport (gIdent m i)
  | .named n i t => .named n (gIdent m i) t
/-- An export specifier with other positions (sec-script-content). -/
def gExport (s : ExportSpecifier) : ExportSpecifier := { s with span := gSpan m s.span }
/-- A top-level statement of a script with other positions (sec-script-content). -/
def gTopLevel : TopLevelItem → TopLevelItem
  | .variableDecl k ds e c => .variableDecl k (ds.map (gDeclarator m)) e (gJs m c)
  | .functionDecl n a g e c => .functionDecl (gIdent m n) a g e (gJs m c)
  | .classDecl n e c => .classDecl (gIdent m n) e (gJs m c)
  | .importDecl s ss t c => .importDecl s (ss.map (gImport m)) t (gJs m c)
  | .exportNamed ss s c => .exportNamed (ss.map (gExport m)) s (gJs m c)
  | .exportAll s e c => .exportAll s e (gJs m c)
  | .exportDefault v c => .exportDefault (gJs m v) (gJs m c)
  | .labeled l b c => .labeled l (gJs m b) (gJs m c)
  | .typeOnly c => .typeOnly (gJs m c)
  | .statement c => .statement (gJs m c)
/-- A static attribute with other positions (sec-script-element). -/
def gStatic (a : StaticAttribute) : StaticAttribute := { a with span := gSpan m a.span }
/-- A script with other positions (sec-script-element). -/
def gScript (s : Script) : Script :=
  { span := gSpan m s.span, attributes := s.attributes.map (gStatic m), content := gJs m s.content,
    body := s.body.map (gTopLevel m) }

end

/-! ## One map after another -/

section
variable (m k : Pm)

theorem gSpan_comp (s : Span) : gSpan m (gSpan k s) = gSpan (m.comp k) s := rfl
theorem gESpan_comp (e : ElementEnd) (s : Span) : gESpan m e (gESpan k e s) = gESpan (m.comp k) e s := by
  unfold gESpan; split <;> rfl
theorem gJs_comp : gJs m ∘ gJs k = gJs (m.comp k) := rfl
theorem gIdent_comp : gIdent m ∘ gIdent k = gIdent (m.comp k) := rfl
theorem gChunk_comp : gChunk m ∘ gChunk k = gChunk (m.comp k) := by funext c; cases c <;> rfl
theorem gValue_comp : gValue m ∘ gValue k = gValue (m.comp k) := by
  funext c; cases c <;> simp [gValue, gSpan_comp, gChunk_comp, ← congrFun (gJs_comp m k)]
theorem gDirective_comp : gDirective m ∘ gDirective k = gDirective (m.comp k) := by
  funext c; simp [gDirective, gSpan_comp, gValue_comp]
theorem gItem_comp : gItem m ∘ gItem k = gItem (m.comp k) := by
  funext c
  cases c <;> simp [gItem, gSpan_comp, ← congrFun (gJs_comp m k), ← congrFun (gValue_comp m k),
    ← congrFun (gDirective_comp m k)]

mutual
theorem gNode_comp : ∀ n, gNode m (gNode k n) = gNode (m.comp k) n
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .declarationTag _ => rfl
  | .debugTag t => by simp [gNode, gSpan_comp, gJs_comp]
  | .element e => by simp only [gNode, gElement_comp e]
  | .ifBlock ⟨bs, a, s⟩ => by
    simp only [gNode, gIf, gBranches_comp bs, gOptNodes_comp a, gSpan_comp]
  | .eachBlock ⟨e, c, i, key, b, f, s⟩ => by
    simp only [gNode, gEach, gNodes_comp b, gOptNodes_comp f, gSpan_comp, Option.map_map, gJs_comp,
      gIdent_comp, ← congrFun (gJs_comp m k) e, Function.comp]
  | .awaitBlock ⟨e, p, t, c, s⟩ => by
    simp only [gNode, gAwait, gOptNodes_comp p, gOptClause_comp t, gOptClause_comp c, gSpan_comp,
      ← congrFun (gJs_comp m k) e, Function.comp]
  | .keyBlock ⟨e, b, s⟩ => by
    simp only [gNode, gKey, gNodes_comp b, gSpan_comp, ← congrFun (gJs_comp m k) e, Function.comp]
  | .snippetBlock ⟨n, t, p, b, s⟩ => by
    simp only [gNode, gSnippet, gNodes_comp b, gSpan_comp, ← congrFun (gJs_comp m k) p,
      ← congrFun (gIdent_comp m k) n, Function.comp]
theorem gNodes_comp : ∀ ns, gNodes m (gNodes k ns) = gNodes (m.comp k) ns
  | [] => rfl
  | n :: ns => by simp only [gNodes, gNode_comp n, gNodes_comp ns]
theorem gElement_comp : ∀ e, gElement m (gElement k e) = gElement (m.comp k) e
  | ⟨_, _, _, _, c, _, _⟩ => by
    simp only [gElement, gNodes_comp c, gSpan_comp, gESpan_comp, List.map_map, gItem_comp]
theorem gBranch_comp : ∀ b, gBranch m (gBranch k b) = gBranch (m.comp k) b
  | ⟨e, b, _⟩ => by
    simp only [gBranch, gNodes_comp b, gSpan_comp, ← congrFun (gJs_comp m k) e, Function.comp]
theorem gBranches_comp : ∀ b, gBranches m (gBranches k b) = gBranches (m.comp k) b
  | [] => rfl
  | b :: bs => by simp only [gBranches, gBranch_comp b, gBranches_comp bs]
theorem gOptNodes_comp : ∀ b, gOptNodes m (gOptNodes k b) = gOptNodes (m.comp k) b
  | none => rfl
  | some b => by simp only [gOptNodes, gNodes_comp b]
theorem gClause_comp : ∀ b, gClause m (gClause k b) = gClause (m.comp k) b
  | ⟨p, b, _, _⟩ => by simp only [gClause, gNodes_comp b, gSpan_comp, Option.map_map, gJs_comp]
theorem gOptClause_comp : ∀ b, gOptClause m (gOptClause k b) = gOptClause (m.comp k) b
  | none => rfl
  | some b => by simp only [gOptClause, gClause_comp b]
end

theorem gDeclarator_comp : gDeclarator m ∘ gDeclarator k = gDeclarator (m.comp k) := by
  funext d; simp [gDeclarator, gIdent_comp, gJs_comp, ← congrFun (gJs_comp m k)]
theorem gImport_comp : gImport m ∘ gImport k = gImport (m.comp k) := by funext d; cases d <;> rfl
theorem gExport_comp : gExport m ∘ gExport k = gExport (m.comp k) := rfl
theorem gTopLevel_comp : gTopLevel m ∘ gTopLevel k = gTopLevel (m.comp k) := by
  funext d
  cases d <;> simp [gTopLevel, gDeclarator_comp, gImport_comp, gExport_comp, ← congrFun (gJs_comp m k),
    ← congrFun (gIdent_comp m k)]
theorem gStatic_comp : gStatic m ∘ gStatic k = gStatic (m.comp k) := rfl
theorem gScript_comp : gScript m ∘ gScript k = gScript (m.comp k) := by
  funext s; simp [gScript, gSpan_comp, gStatic_comp, gTopLevel_comp, ← congrFun (gJs_comp m k)]

end

/-! ## The map that changes nothing -/

theorem gSpan_id : gSpan Pm.id = id := rfl
theorem gESpan_id (e : ElementEnd) (s : Span) : gESpan Pm.id e s = s := by unfold gESpan; split <;> rfl
theorem gJs_id : gJs Pm.id = id := rfl
theorem gIdent_id : gIdent Pm.id = id := rfl
theorem gChunk_id : gChunk Pm.id = id := by funext c; cases c <;> rfl
theorem gValue_id : gValue Pm.id = id := by
  funext c; cases c <;> simp [gValue, gSpan_id, gChunk_id, gJs_id]
theorem gDirective_id : gDirective Pm.id = id := by funext c; simp [gDirective, gSpan_id, gValue_id]
theorem gItem_id : gItem Pm.id = id := by
  funext c; cases c <;> simp [gItem, gSpan_id, gJs_id, gValue_id, gDirective_id]

mutual
theorem gNode_id : ∀ n, gNode Pm.id n = n
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _
  | .declarationTag _ => rfl
  | .debugTag t => by simp [gNode, gSpan_id, gJs_id]
  | .element e => by simp only [gNode, gElement_id e]
  | .ifBlock ⟨bs, a, s⟩ => by simp [gNode, gIf, gBranches_id bs, gOptNodes_id a, gSpan_id]
  | .eachBlock ⟨e, c, i, key, b, f, s⟩ => by
    simp [gNode, gEach, gNodes_id b, gOptNodes_id f, gSpan_id, gJs_id, gIdent_id]
  | .awaitBlock ⟨e, p, t, c, s⟩ => by
    simp [gNode, gAwait, gOptNodes_id p, gOptClause_id t, gOptClause_id c, gSpan_id, gJs_id]
  | .keyBlock ⟨e, b, s⟩ => by simp [gNode, gKey, gNodes_id b, gSpan_id, gJs_id]
  | .snippetBlock ⟨n, t, p, b, s⟩ => by simp [gNode, gSnippet, gNodes_id b, gSpan_id, gJs_id, gIdent_id]
theorem gNodes_id : ∀ ns, gNodes Pm.id ns = ns
  | [] => rfl
  | n :: ns => by simp only [gNodes, gNode_id n, gNodes_id ns]
theorem gElement_id : ∀ e, gElement Pm.id e = e
  | ⟨_, _, _, _, c, _, _⟩ => by simp [gElement, gNodes_id c, gSpan_id, gESpan_id, gItem_id]
theorem gBranch_id : ∀ b, gBranch Pm.id b = b
  | ⟨e, b, _⟩ => by simp [gBranch, gNodes_id b, gSpan_id, gJs_id]
theorem gBranches_id : ∀ b, gBranches Pm.id b = b
  | [] => rfl
  | b :: bs => by simp only [gBranches, gBranch_id b, gBranches_id bs]
theorem gOptNodes_id : ∀ b, gOptNodes Pm.id b = b
  | none => rfl
  | some b => by simp only [gOptNodes, gNodes_id b]
theorem gClause_id : ∀ b, gClause Pm.id b = b
  | ⟨p, b, _, _⟩ => by simp [gClause, gNodes_id b, gSpan_id, gJs_id]
theorem gOptClause_id : ∀ b, gOptClause Pm.id b = b
  | none => rfl
  | some b => by simp only [gOptClause, gClause_id b]
end

theorem gDeclarator_id : gDeclarator Pm.id = id := by funext d; simp [gDeclarator, gIdent_id, gJs_id]
theorem gImport_id : gImport Pm.id = id := by funext d; cases d <;> rfl
theorem gExport_id : gExport Pm.id = id := rfl
theorem gTopLevel_id : gTopLevel Pm.id = id := by
  funext d; cases d <;> simp [gTopLevel, gDeclarator_id, gImport_id, gExport_id, gJs_id, gIdent_id]
theorem gStatic_id : gStatic Pm.id = id := rfl
theorem gScript_id : gScript Pm.id = id := by
  funext s; simp [gScript, gSpan_id, gStatic_id, gTopLevel_id, gJs_id]

end SvelteSyntax.Pkg00Front16
