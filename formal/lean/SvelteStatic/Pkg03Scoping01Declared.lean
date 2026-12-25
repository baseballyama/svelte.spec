/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the declarations of the scripts
  (scope.module-scope, scope.instance-scope, scope.import-hoisting), stated on the statements of
  the scripts and not on the function of the model that collects them (`itemBindings`): every
  variable, function, class and import declaration at the top level of a script gives a binding of
  its scope, and this binding is what the references of its name resolve to.
-/
import SvelteStatic.Pkg03Scoping01Scripts

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The identifier that an import specifier declares (its local name), and whether the specifier
    is type-only. -/
def localName : ImportSpecifier → Ident × Bool
  | .defaultImport i => (i, false)
  | .namespaceImport i => (i, false)
  | .named _ i t => (i, t)

/-- `ItemDeclares k it b`: the top-level statement `it` declares `b` in the scope `k`
    (sec-scope-tree items 1 and 2): a name of a declarator of a variable declaration, the name of
    a function or class declaration, or the local name of an import specifier. -/
inductive ItemDeclares (k : ScopeKind) : TopLevelItem → Binding → Prop
  | «variable» (v : VarKind) (ds : List Declarator) (e : Bool) (js : Js) (d : Declarator)
      (i : Ident) : d ∈ ds → i ∈ d.names → ItemDeclares k (.variableDecl v ds e js)
        { name := i.name, span := i.span, form := varForm v, scope := k, init := d.init,
          exported := e }
  | function (n : Ident) (a g e : Bool) (js : Js) : ItemDeclares k (.functionDecl n a g e js)
      { name := n.name, span := n.span, form := .function_, scope := k, exported := e }
  | «class» (n : Ident) (e : Bool) (js : Js) : ItemDeclares k (.classDecl n e js)
      { name := n.name, span := n.span, form := .class_, scope := k, exported := e }
  | «import» (src : String) (specs : List ImportSpecifier) (t : Bool) (js : Js)
      (s : ImportSpecifier) : s ∈ specs → ItemDeclares k (.importDecl src specs t js)
        { name := (localName s).1.name, span := (localName s).1.span,
          form := if t || (localName s).2 then .typeImport else .import_, scope := k,
          source := some src }

theorem itemDeclares_iff (k : ScopeKind) (it : TopLevelItem) (b : Binding) :
    b ∈ itemBindings k it ↔ ItemDeclares k it b := by
  constructor
  · intro h
    cases it with
    | variableDecl v ds e js =>
      obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact .«variable» v ds e js d i hd hi
    | functionDecl n a g e js => rw [List.mem_singleton.mp h]; exact .function n a g e js
    | classDecl n e js => rw [List.mem_singleton.mp h]; exact .class n e js
    | importDecl src specs t js =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      have := ItemDeclares.import (k := k) src specs t js s hs
      cases s <;> exact this
    | _ => cases h
  · intro h
    cases h with
    | «variable» v ds e js d i hd hi =>
      exact List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
    | function => exact List.mem_singleton.mpr rfl
    | «class» => exact List.mem_singleton.mpr rfl
    | «import» src specs t js s hs =>
      refine List.mem_map.mpr ⟨s, hs, ?_⟩
      cases s <;> rfl

/-- **The declarations of the module scope** (scope.module-scope, scope.import-hoisting): those of
    the statements of the module script, and the imports of the instance script, without the type-only
    imports of either (ts.erase.static). (The exportable
    snippet blocks are in `module_scope_contents`.) -/
theorem module_scope_declares (d : Binding) :
    d ∈ (moduleFrame c).bindings ↔
      (∃ it ∈ itemsOf (moduleScript c), ItemDeclares .module it d ∧ d.form ≠ .typeImport) ∨
      (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .module it d ∧ d.form = .import_) := by
  have ht : (d.form != .typeImport) = true ↔ d.form ≠ .typeImport := by cases d.form <;> decide
  have hm : (d.form == .import_) = true ↔ d.form = .import_ := by cases d.form <;> decide
  simp only [moduleFrame, List.mem_append, List.mem_filter, List.mem_flatMap, itemDeclares_iff,
    ht, hm]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨⟨it, hit, h⟩, hi⟩; exact ⟨it, hit, h, hi⟩
  · rintro ⟨it, hit, h, hi⟩; exact ⟨⟨it, hit, h⟩, hi⟩
  · rintro ⟨⟨it, hit, h⟩, hi⟩; exact ⟨it, hit, h, hi⟩
  · rintro ⟨it, hit, h, hi⟩; exact ⟨⟨it, hit, h⟩, hi⟩

/-- **The declarations of the instance scope** (scope.instance-scope, sec-scope-tree item 2): those
    of the statements of the instance script other than its imports, and the implicit
    declarations of the reactive statements of legacy mode (Annex B). -/
theorem instance_scope_declares (d : Binding) :
    d ∈ (instanceFrame st c).bindings ↔
      (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .instance it d ∧ d.isImport = false) ∨
      d ∈ implicitBindings st c := by
  simp only [instanceFrame, declaredInstanceBindings, List.mem_append, List.mem_filter,
    List.mem_flatMap, itemDeclares_iff, Bool.not_eq_true']
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨it, hit, h⟩, hi⟩; exact ⟨it, hit, h, hi⟩
  · rintro ⟨it, hit, h, hi⟩; exact ⟨⟨it, hit, h⟩, hi⟩

/-- A name that a scope declares is found there: the binding found has the name, and it is the
    given one when the scope declares the name once (ECMA-262 allows a second declaration only
    with `var` and for functions). -/
theorem frame_declared {fr : Frame} {b : Binding} (h : b ∈ fr.bindings) :
    ∃ b', fr.lookup b.name = some b' ∧ b' ∈ fr.bindings ∧ b'.name = b.name ∧
      ((∀ x ∈ fr.bindings, x.name = b.name → x = b) → b' = b) := by
  cases hl : fr.lookup b.name with
  | none => exact absurd (List.find?_eq_none.mp hl _ h) (by simp)
  | some b' =>
    obtain ⟨h1, h2⟩ := mem_of_lookup hl
    exact ⟨b', rfl, h1, h2, fun hu => hu b' h1 h2⟩

/-- **Every declaration of the module script, and every import of either script that is not type-only
    (ts.erase.static), is visible in
    the module script, in the instance script and in the template** (scope.module-scope,
    scope.import-hoisting): a reference of its name resolves to a declaration `b'` of the module
    scope with this name (to `b` itself when the module scope declares the name once), in the
    instance script and in the template unless a scope in between declares the name. -/
theorem module_declaration_visible {b : Binding}
    (h : (∃ it ∈ itemsOf (moduleScript c), ItemDeclares .module it b ∧ b.form ≠ .typeImport) ∨
      (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .module it b ∧ b.form = .import_)) :
    ∃ b', b' ∈ (moduleFrame c).bindings ∧ b'.name = b.name ∧
      ((∀ x ∈ (moduleFrame c).bindings, x.name = b.name → x = b) → b' = b) ∧
      (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = b.name →
        r.binding = some b') ∧
      ((topSnippetFrame c).lookup b.name = none → (instanceFrame st c).lookup b.name = none →
        ∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = b.name →
          r.binding = some b') ∧
      ((instanceFrame st c).lookup b.name = none → ∀ G, InTemplate st c G → ∀ env sp,
        RefAt syn st G env b.name sp →
        (∀ pre, env = pre ++ instanceScopeEnv st c → ∀ f ∈ pre, f.lookup b.name = none) →
        Reported syn st o c b.name sp (some b')) := by
  obtain ⟨b', hl, hm, hn, hu⟩ := frame_declared ((module_scope_declares b).mpr h)
  exact ⟨b', hm, hn, hu, module_binding_visible hl⟩

/-- **Every declaration of the instance script other than an import is visible in the instance
    script and in the template, and not in the module script** (scope.instance-scope). -/
theorem instance_declaration_visible (hacc : Accepted syn st o c) {it : TopLevelItem}
    {b : Binding} (hit : it ∈ itemsOf (instanceScript c)) (h : ItemDeclares .instance it b)
    (hi : b.isImport = false) :
    ∃ b', b' ∈ (instanceFrame st c).bindings ∧ b'.name = b.name ∧
      ((∀ x ∈ (instanceFrame st c).bindings, x.name = b.name → x = b) → b' = b) ∧
      (∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = b.name →
        r.binding = some b') ∧
      (∀ G, InTemplate st c G → ∀ env sp, RefAt syn st G env b.name sp →
        (∀ pre, env = pre ++ instanceScopeEnv st c → ∀ f ∈ pre, f.lookup b.name = none) →
        Reported syn st o c b.name sp (some b')) ∧
      (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.binding ≠ some b) := by
  have hb := (instance_scope_declares (st := st) b).mpr (.inl ⟨it, hit, h, hi⟩)
  obtain ⟨b', hl, hm, hn, hu⟩ := frame_declared hb
  obtain ⟨h1, h2⟩ := instance_binding_visible hacc hl
  exact ⟨b', hm, hn, hu, h1, h2, fun r hr hp =>
    (instance_binding_not_in_module hr hp).2.1 b hb⟩

/-- **A binding of the template is not visible in the scripts** (scope.fragment: "not visible
    outside it"): when a reference of a script resolves to the position of a declaration `d` of
    the own scope of a fragment `F`, `d` is the name of a snippet block at the top level of the
    root fragment (scope.top-level-snippet, snippet.export.module-visible). The hypothesis `hap` says that no
    declaration of a script has the position. -/
theorem fragment_not_in_scripts {F : Scoped} (hF : InTemplate st c F)
    (hdist : DistinctDeclarations st c) {fr : Frame} {out : Env} (he : F.env = fr :: out)
    {d : Binding} (hd : d ∈ fr.bindings)
    (hap : (∀ b ∈ (instanceFrame st c).bindings, b.span ≠ d.span) ∧
      (∀ b ∈ (moduleFrame c).bindings, b.span ≠ d.span))
    {r : RefOcc} (hr : r ∈ refOccs syn st c) (hp : r.occ.place ≠ .template) {b : Binding}
    (hb : r.binding = some b) (hs : b.span = d.span) :
    F = rootScoped st c ∧ ∃ s, Node.snippetBlock s ∈ c.fragment ∧
      d = binds .snippet .template s.name := by
  have key : ∀ s, Node.snippetBlock s ∈ c.fragment → s.name.span = d.span →
      F = rootScoped st c ∧ ∃ s, Node.snippetBlock s ∈ c.fragment ∧
        d = binds .snippet .template s.name := by
    intro s hs' hsp
    obtain ⟨h1, h2⟩ := own_unique hdist hF (inTemplate_root st c) he (fr' := rootFrame st c) rfl hd
      ((plain_scope_contents ..).mpr (.inr ⟨_, hs', .snippet s⟩)) hsp.symm
    exact ⟨h1, s, hs', h2⟩
  cases hpl : r.occ.place with
  | template => exact absurd hpl hp
  | instanceScript =>
    rcases instance_script_bindings hr hpl hb with ⟨s, h1, _, rfl⟩ | h | h
    · exact key s h1 hs
    · exact absurd hs (hap.1 b h)
    · exact absurd hs (hap.2 b h)
  | moduleScript =>
    rcases ((instance_binding_not_in_module hr hpl).1 b hb).2 with
      ⟨it, h1, h2, h3⟩ | ⟨it, h1, h2, h3⟩ | ⟨s, h1, _, _, _, rfl⟩
    · exact absurd hs (hap.2 b ((module_scope_declares b).mpr
        (.inl ⟨it, h1, (itemDeclares_iff ..).mp h2, h3⟩)))
    · exact absurd hs (hap.2 b ((module_scope_declares b).mpr
        (.inr ⟨it, h1, (itemDeclares_iff ..).mp h2, h3⟩)))
    · exact key s h1 hs

end SvelteStatic.Pkg03Scoping01
