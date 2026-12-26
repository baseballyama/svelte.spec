/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: components that render the snippets of each other.

  A component is a snippet of the machine of `Pkg10TemplateTags06`: its parameters are the names that
  `$props()` binds, its body are the declarations of the instance script and then the template, and it closes
  over the names of all components (`"component:Child"`). A component element is a render tag of this
  snippet, in a fragment of its own with the snippet blocks of its content and with the hidden snippet
  `"content:children"` of the rest of its content (sec-componentsnippetprops). So every theorem about render
  tags is also about component elements.

  * `propOf`: what the content of a component element gives, and `let_children`
    (snippet.props.invalid-default);
  * `exportsOf`: the instance exports (sec-instanceexports), `settle`: `bind:this` (sec-bind-this), and
    `export_value`, `export_rendered` (snippet.export.instance);
  * `node`, `frag`: the translation of the abstract syntax; `body_snippet`.

  Simplifications: `settle` assigns the instance exports after the flush, and flushes again; the instance
  exports are an object with the values of the exported names at that time.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags08Reqs
import SvelteRender.Pkg10TemplateTags08Static
import SvelteRender.Pkg10TemplateTags07

namespace SvelteRender.Pkg10TemplateTags08

open SvelteCore SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06
open SvelteRender.Pkg10TemplateTags06.Cmd (ops ops_lawful paramOf namesP select identOf)
open SvelteRender.Pkg10TemplateTags07 (componentSnippetProps contentNodes inChildren Src)
open SvelteRender.Pkg15Components05 (blocksOf snippetNames)
open SvelteRender.Unify (isAttrNamed)

set_option autoImplicit false

/-! ## Expressions of the source text -/

/-- The tokens of an expression, where the function `() => e` is `e` (it occurs as the argument of `attempt`),
    and with a token `;`. -/
def tokens (s : String) : Option (List Tok) := do
  let parts ← (s.splitOn ";").mapM (fun p => tokenize (p.length + 1) p.toList)
  pure (strip (List.flatten (parts.intersperse [Tok.ident ";"])))
where
  /-- Remove `() =>` where an argument starts. -/
  strip : List Tok → List Tok
    | .punct "(" :: .punct "(" :: .punct ")" :: .punct "=>" :: ts => .punct "(" :: strip ts
    | t :: ts => t :: strip ts
    | [] => []

/-! ## Optional chains

The abstract syntax `TE` has the flag of `?.` at a member access, but neither parentheses nor the flag of an
optional call. So the short circuit of a chain is made explicit when an expression is parsed (`chains`), and
the texts for which this would need the parentheses are refused (`grouped`, `optionalCall`). -/

/-- `v === undefined || v === null`, for the value of `e`. -/
def isNullish (e : TE) : TE := .bin "||" (.bin "===" e (.lit .undef)) (.bin "===" e (.lit .null))

/-- `e`, or `undefined` if one of the expressions `gs` is nullish; they are evaluated in order, up to the first
    nullish one. -/
def short : List TE → TE → TE
  | [], e => e
  | g :: gs, e => .cond (isNullish g) (.lit .undef) (short gs e)

/-- The objects of the optional links of a chain, the innermost first (ECMA-262, OptionalExpression): for
    `a?.b.c?.d` they are `a` and `a?.b.c`. -/
def links : TE → List TE
  | .mem e _ opt => links e ++ (if opt then [e] else [])
  | .idx e _ => links e
  | .call f _ => links f
  | _ => []

mutual
/-- An expression whose optional chains are explicit: a chain is `undefined` if the object of one of its optional
    links is nullish, whatever follows the link. -/
def chains : TE → TE
  | .lit v => .lit v
  | .var x => .var x
  | .arr es => .arr (chainsL es)
  | .obj kvs => .obj (chainsKV kvs)
  | .mem e k opt => short (links (.mem (link e) k opt)) (.mem (link e) k opt)
  | .idx e i => short (links (link e)) (.idx (link e) (chains i))
  | .un op e => .un op (chains e)
  | .bin op a b => .bin op (chains a) (chains b)
  | .cond c a b => .cond (chains c) (chains a) (chains b)
  | .call f args => short (links (link f)) (.call (link f) (chainsL args))
/-- `chains` for a part of a chain, whose short circuit is that of the whole chain. -/
def link : TE → TE
  | .mem e k opt => .mem (link e) k opt
  | .idx e i => .idx (link e) (chains i)
  | .call f args => .call (link f) (chainsL args)
  | .lit v => .lit v
  | .var x => .var x
  | .arr es => .arr (chainsL es)
  | .obj kvs => .obj (chainsKV kvs)
  | .un op e => .un op (chains e)
  | .bin op a b => .bin op (chains a) (chains b)
  | .cond c a b => .cond (chains c) (chains a) (chains b)
/-- `chains` for a list. -/
def chainsL : List TE → List TE
  | [] => []
  | e :: es => chains e :: chainsL es
/-- `chains` for the properties of an object literal. -/
def chainsKV : List (String × TE) → List (String × TE)
  | [] => []
  | (k, e) :: kvs => (k, chains e) :: chainsKV kvs
end

/-- The nesting of the brackets after some tokens. -/
def depth : Nat → List Tok → Nat
  | d, [] => d
  | d, .punct p :: ts =>
    if p == "(" || p == "[" || p == "{" then depth (d + 1) ts
    else if p == ")" || p == "]" || p == "}" then depth (d - 1) ts
    else depth d ts
  | d, _ :: ts => depth d ts

/-- Whether there is a `?.` that is in no bracket. -/
def outer : Nat → List Tok → Bool
  | _, [] => false
  | d, .punct p :: ts =>
    (p == "?." && d == 0) ||
    (if p == "(" || p == "[" || p == "{" then outer (d + 1) ts
    else if p == ")" || p == "]" || p == "}" then outer (d - 1) ts
    else outer d ts)
  | d, _ :: ts => outer d ts

/-- `outer` finds each `?.` that is in no bracket. -/
theorem outer_iff : ∀ (ts : List Tok) (d : Nat),
    outer d ts = true ↔ ∃ pre post, ts = pre ++ .punct "?." :: post ∧ depth d pre = 0
  | [], d => by simp [outer]
  | t :: ts, d => by
    have cons : ∀ d', (∀ pre, depth d (t :: pre) = depth d' pre) →
        ((∃ pre post, t :: ts = pre ++ .punct "?." :: post ∧ depth d pre = 0) ↔
          (t = .punct "?." ∧ d = 0) ∨ ∃ pre post, ts = pre ++ .punct "?." :: post ∧ depth d' pre = 0) := by
      intro d' hd
      constructor
      · rintro ⟨pre, post, h1, h2⟩
        cases pre with
        | nil => cases h1; exact .inl ⟨rfl, h2⟩
        | cons t' pre => cases h1; exact .inr ⟨pre, post, rfl, by rw [← hd]; exact h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨pre, post, rfl, h2⟩)
        · exact ⟨[], ts, rfl, rfl⟩
        · exact ⟨t :: pre, post, rfl, by rw [hd]; exact h2⟩
    cases t with
    | punct p =>
      by_cases h1 : (p == "(" || p == "[" || p == "{") = true
      · rw [cons (d + 1) (fun pre => by simp only [depth, h1, ite_true]), ← outer_iff ts (d + 1)]
        simp only [outer, h1, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Tok.punct.injEq]
      · by_cases h2 : (p == ")" || p == "]" || p == "}") = true
        · rw [cons (d - 1) (fun pre => by simp only [depth, h1, h2, ite_true, ite_false, Bool.false_eq_true]),
            ← outer_iff ts (d - 1)]
          simp only [outer, h1, h2, ite_true, ite_false, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq, Tok.punct.injEq]
        · rw [cons d (fun pre => by simp only [depth, h1, h2, ite_false, Bool.false_eq_true]), ← outer_iff ts d]
          simp only [outer, h1, h2, ite_false, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq, Tok.punct.injEq]
    | num _ | str _ | ident _ =>
      rw [cons d (fun pre => by simp only [depth]), ← outer_iff ts d]
      simp [outer]

/-- Whether a chain in parentheses is continued, as in `(a?.b).c`: there the short circuit ends at the
    parenthesis, which `TE` does not show. The list has for each open bracket whether there is a `?.` in it. -/
def grouped : List Bool → List Tok → Bool
  | _, [] => false
  | s, .punct p :: ts =>
    if p == "(" || p == "[" || p == "{" then grouped (false :: s) ts
    else if p == ")" || p == "]" || p == "}" then
      (s.headD false && (match ts with
        | .punct q :: _ => q == "." || q == "?." || q == "[" || q == "("
        | _ => false)) || grouped (s.drop 1) ts
    else if p == "?." then grouped (true :: s.drop 1) ts
    else grouped s ts
  | s, _ :: ts => grouped s ts

/-- Whether there is an optional call `f?.(...)`, whose flag `TE` does not show. -/
def optionalCall : List Tok → Bool
  | .punct "?." :: .punct "(" :: _ => true
  | _ :: ts => optionalCall ts
  | [] => false

/-- Parse the tokens of an expression. -/
def parseToks (fuel : Nat) (ts : List Tok) : Option (TE × List Tok) :=
  if grouped [] ts || optionalCall ts then none else (pExpr fuel ts).map fun (e, r) => (chains e, r)

/-- Parse an expression. -/
def parse (s : String) : Except String TE := match tokens s with
  | some ts => match parseToks (fuelOf s) ts with
    | some (e, []) => .ok e
    | _ => .error s!"unsupported expression: {s}"
  | none => .error s!"unsupported expression: {s}"

/-- The tokens before the last bracket of the reversed tokens, and those in it with the brackets, reversed. -/
def lastGroup : Nat → List Tok → List Tok × List Tok
  | _, [] => ([], [])
  | d, t :: ts =>
    let d := match t with
      | .punct p => if p == ")" || p == "]" || p == "}" then d + 1
        else if p == "(" || p == "[" || p == "{" then d - 1 else d
      | _ => d
    if d == 0 then (ts, [t]) else let (a, b) := lastGroup d ts; (a, t :: b)

/-- Whether the tokens of a render tag have a chain that `chains` cannot translate, in the callee or in the
    arguments. The last call can follow a chain in parentheses, and it can be optional. -/
def refused (ts : List Tok) : Bool :=
  let (pre, args) := lastGroup 0 ts.reverse
  let callee := (match pre with | .punct "?." :: r => r | r => r).reverse
  let args := args.reverse.drop 1
  callee.isEmpty || grouped [] callee || optionalCall callee || grouped [] args || optionalCall args

/-- The expression of a render tag (sec-render-tag-syntax): its callee, its arguments, and whether the tag is
    optional. The callee is evaluated as a chain of its own (sec-renderrendertag step 3.a). -/
def parseTag (s : String) : Except String (TE × List TE × Bool) := match tokens s with
  | none => .error s!"unsupported render tag: {s}"
  | some ts =>
    if refused ts then .error s!"unsupported render tag: {s}"
    else match pExpr (fuelOf s) ts with
      | some (.call f es, []) => .ok (chains f, chainsL es, outer 0 ts)
      | _ => .error s!"unsupported render tag: {s}"

/-- **[render.optional]**, which tags: the expression of a render tag is an optional chain, and so the tag is
    optional, exactly if there is a `?.` in it that is in no bracket: `f?.()`, `o?.f()` and `o?.f.g()`, but not
    `(o?.f)()` and `f(o?.x)`. -/
theorem optional_tag {s : String} {f : TE} {args : List TE} {opt : Bool} (h : parseTag s = .ok (f, args, opt)) :
    ∃ ts, tokens s = some ts ∧
      (opt = true ↔ ∃ pre post, ts = pre ++ .punct "?." :: post ∧ depth 0 pre = 0) := by
  unfold parseTag at h
  split at h
  · cases h
  · rename_i ts h1
    refine ⟨ts, h1, ?_⟩
    split at h
    · cases h
    · split at h
      · cases h; exact outer_iff ts 0
      · cases h

section
variable (O : Ops TV) (σ : List TV) (E : Env TV) (c : Cfg)

theorem eval_isNullish {g : TE} {v : TV} (h : (eval O σ E (evalS c g)).2 = .ok v) :
    (eval O σ E (evalS c (isNullish g))).2 = .ok (.bool (nullish v)) := by
  have eq : ∀ w : TV, (eval O σ E (evalS c (.bin "===" g (.lit w)))).2 = .ok (.bool (strictEq v w)) := by
    intro w
    simp only [evalS]
    rw [eval_bind O σ E h]
    simp only [String.reduceBEq, Bool.false_eq_true, ite_false]
    rw [eval_bind O σ E (eval_ret O σ E w), eval_lift]
    simp [operator, binop]
  rw [isNullish, evalS.eq_8, eval_bind O σ E (eq .undef)]
  simp only [String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
  cases v <;> simp [strictEq, toBoolean, nullish, eval_ret, eq]

/-- **The short circuit of an optional chain** (ECMA-262; sec-renderrendertag step 3.a): `gs` are the objects of
    its optional links (`links`). When one of them is nullish, and those before it are not, the chain is
    `undefined`, without an exception, whatever follows the link. -/
theorem short_circuit {e g : TE} {post : List TE} {w : TV} (hg : (eval O σ E (evalS c g)).2 = .ok w)
    (hw : nullish w = true) : ∀ {pre : List TE},
    (∀ x ∈ pre, ∃ v, (eval O σ E (evalS c x)).2 = .ok v ∧ nullish v = false) →
    (eval O σ E (evalS c (short (pre ++ g :: post) e))).2 = .ok .undef
  | [], _ => by
    simp only [List.nil_append, short]
    rw [evalS.eq_9, eval_bind O σ E (eval_isNullish O σ E c hg), hw]
    rfl
  | x :: pre, h => by
    obtain ⟨v, h1, h2⟩ := h x (.head _)
    simp only [List.cons_append, short]
    rw [evalS.eq_9, eval_bind O σ E (eval_isNullish O σ E c h1), h2]
    exact short_circuit hg hw (fun y hy => h y (.tail _ hy))

/-- When no object of an optional link is nullish, the chain has the value of its last part. -/
theorem no_short_circuit {e : TE} : ∀ {gs : List TE},
    (∀ x ∈ gs, ∃ v, (eval O σ E (evalS c x)).2 = .ok v ∧ nullish v = false) →
    (eval O σ E (evalS c (short gs e))).2 = (eval O σ E (evalS c e)).2
  | [], _ => rfl
  | x :: gs, h => by
    obtain ⟨v, h1, h2⟩ := h x (.head _)
    simp only [short]
    rw [evalS.eq_9, eval_bind O σ E (eval_isNullish O σ E c h1), h2]
    exact no_short_circuit (fun y hy => h y (.tail _ hy))

/-- **[render.optional]**, a callee that is a chain: when the object of an optional link of the callee `f` is
    nullish, the callee of the optional tag evaluates to `undefined`, for which `optional_initial` and
    `optional_change` say that nothing is rendered. -/
theorem optional_link {nr : Bool} {args : Nat} {f g : TE} {pre post : List TE} {w : TV}
    (hg : (eval O σ E (evalS c g)).2 = .ok w) (hw : nullish w = true)
    (hp : ∀ x ∈ pre, ∃ v, (eval O σ E (evalS c x)).2 = .ok v ∧ nullish v = false) :
    (eval O σ E (calleeRd c nr true args (short (pre ++ g :: post) f))).2 = .ok .undef := by
  rw [calleeRd, eval_bind O σ E (short_circuit O σ E c hg hw hp), eval_lift]
  rfl
end

/-- The assignments of a handler `() => { x = e; y += e; }` or `() => x = e` (sec-event-attributes). -/
def handler (c : Cfg) (s : String) : Except String (List (String × Rd TV TV)) := do
  let some ts := tokens s | throw s!"unsupported handler: {s}"
  match ts with
  | .punct "(" :: .punct ")" :: .punct "=>" :: .punct "{" :: r => go (r.length + 1) r
  | .punct "(" :: .punct ")" :: .punct "=>" :: r => go (r.length + 1) r
  | _ => throw s!"unsupported handler: {s}"
where
  /-- The assignments of a list of statements. -/
  go : Nat → List Tok → Except String (List (String × Rd TV TV))
    | 0, _ => .error "unsupported handler"
    | _ + 1, [] | _ + 1, [.punct "}"] => .ok []
    | n + 1, .ident ";" :: r => go n r
    | n + 1, .ident x :: .punct "=" :: r => match parseToks (fuelOf s) r with
      | some (e, r) => do pure ((x, evalS c e) :: (← go n r))
      | none => .error "unsupported handler"
    | n + 1, .ident x :: .punct "+" :: .punct "=" :: r => match parseToks (fuelOf s) r with
      | some (e, r) => do pure ((x, evalS c (.bin "+" (.var x) e)) :: (← go n r))
      | none => .error "unsupported handler"
    | _ + 1, _ => .error "unsupported handler"

/-! ## The props of a component element -/

/-- Whether a component element has a `let:` directive (Annex B). -/
def hasLet (e : Element) : Bool := e.attributes.any fun
  | .directive d => d.kind == .let_
  | _ => false

/-- The value of the prop `p` that the content of a component element gives (sec-componentsnippetprops):
    a direct snippet block, or for `children` the snippet of the content; with a `let:` directive the
    content is no snippet, and the prop is the function `invalidDefault` (sec-snippets-children-let). `pw` and
    `pc` say whether white space and comments count as content (sec-componentsnippetprops step 3). -/
def propOf (pw pc : Bool) (e : Element) (p : String) : Option (Rd TV TV) :=
  ((componentSnippetProps pw pc e).find? (·.1 == p)).map fun
    | (_, .block b) => .read b.name.name .ret
    | (_, .content _) => if hasLet e then .ret invalidDefault else .read "content:children" .ret

/-- The arguments of the render tag of a component element: for each prop that the component binds, the value
    from the content, or that of an attribute, or `undefined`. -/
def propArgs (pw pc : Bool) (e : Element) (attrs : List (String × Rd TV TV)) (names : List String) :
    List (Rd TV TV) :=
  names.map fun p => ((propOf pw pc e p).or (attrs.lookup p)).getD (.ret .undef)

theorem find_children {props : List (String × Src)} {ns : List Node} :
    (props.filter (fun p => p.1 != "children") ++ [("children", Src.content ns)]).find? (·.1 == "children") =
      some ("children", .content ns) := by
  rw [List.find?_append, List.find?_eq_none.mpr]
  · simp
  · intro p hp
    have := (List.mem_filter.mp hp).2
    simpa using this

/-- **[snippet.props.invalid-default]**, which component elements: `e` has a `let:` directive, no attribute
    `children`, and content that is not only snippet blocks, white space and comments. In particular when it
    has no explicit `children` snippet, the `children` prop is `invalidDefault`. -/
theorem let_children (pw pc : Bool) (e : Element) (hl : hasLet e = true)
    (hc : (e.children.filter (inChildren pw pc)).isEmpty = false)
    (ha : e.attributes.any (isAttrNamed "children") = false) :
    propOf pw pc e "children" = some (.ret invalidDefault) := by
  unfold propOf componentSnippetProps
  simp only [hc, ha, Bool.not_false, Bool.and_self, ite_true, find_children, Option.map_some, hl]

/-- **[snippet.props.invalid-default]**, in the component: `names` are the props that the component binds with
    `$props()`, and the prop `children` is bound to the variable `v` (`ps` are the parameters of the
    component). In the scope of the instance of the component, `v` reads as `invalidDefault`, whatever the
    values of the state cells are; and so `invalid_default` applies to every `{@render v()}` in it. -/
theorem let_children_read (pw pc : Bool) (e : Element) (hl : hasLet e = true)
    (hc : (e.children.filter (inChildren pw pc)).isEmpty = false)
    (ha : e.attributes.any (isAttrNamed "children") = false) (attrs : List (String × Rd TV TV))
    {names : List String} {ps : List (Param TV)} {i : Nat} (hn : names[i]? = some "children") {v : String}
    (hp : ps[i]? = some (ident v)) (hv : v ∉ paramNames (ps.drop (i + 1))) (σ : List TV) (tag clo : Env TV) :
    envLook ops σ (paramScope ops tag ps (propArgs pw pc e attrs names) clo) v = ([], .ok invalidDefault) := by
  rw [(param_value (O := ops) σ tag hp hv).1 (.ret invalidDefault)]
  · rfl
  · simp [propArgs, hn, let_children pw pc e hl hc ha]

/-- Without a `let:` directive the same content gives a snippet of the content (sec-componentsnippetprops step
    4.b). -/
theorem no_let_children (pw pc : Bool) (e : Element) (hl : hasLet e = false)
    (hc : (e.children.filter (inChildren pw pc)).isEmpty = false)
    (ha : e.attributes.any (isAttrNamed "children") = false) :
    propOf pw pc e "children" = some (.read "content:children" .ret) := by
  unfold propOf componentSnippetProps
  simp only [hc, ha, Bool.not_false, Bool.and_self, ite_true, find_children, Option.map_some, hl]
  rfl

/-! ## Instance exports -/

/-- The object of the instance exports (sec-instanceexports) of a component instance with the scope `E`: for
    each export specifier (exported name, local name) of the instance script the value of the local name. -/
def exportsOf (σ : List TV) (E : Env TV) (specs : List (String × String)) : TV :=
  .obj (specs.map fun (ex, x) => (ex, match (envLook ops σ E x).2 with | .ok v => v | .error _ => .undef))

theorem lookup_map {α β : Type} (f : α → β) : ∀ {l : List (String × α)} {k : String} {a : α},
    (l.map (·.1)).Nodup → (k, a) ∈ l → (l.map fun (k, a) => (k, f a)).lookup k = some (f a)
  | [], _, _, _, h => by cases h
  | (k', a') :: l, k, a, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hne : k ≠ k' := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      simp only [List.map_cons]
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact lookup_map f hn.2 h

/-- The value of an export specifier of an instance: the property with the exported name has the value of the
    local name. -/
theorem export_property (σ : List TV) (E : Env TV) {specs : List (String × String)}
    (hs : (specs.map (·.1)).Nodup) {ex nm : String} (he : (ex, nm) ∈ specs) {v : TV}
    (hv : (envLook ops σ E nm).2 = .ok v) : getV (exportsOf σ E specs) ex = .ok v := by
  have h := lookup_map (fun x => match (envLook ops σ E x).2 with | .ok v => v | .error _ => .undef) hs he
  simp only [exportsOf, getV, getProp]
  rw [h, hv]
  rfl

/-- **[snippet.export.instance]**, the property: a component whose body is the fragment `N` (at the place `a`; its
    scope `E` is the instance scope with the template scope) declares the snippet `nm` at the top level of its
    template, and exports it as `ex`. The instance exports of this instance have the property `ex`, whose
    value is the snippet `i` of this instance: its parameters and its body are those of the block, and it
    closes over the scope `E` of this instance. It stays the same value as long as the instance lives
    (`snippet_identity`). Nothing is assumed about the names that the body references
    (IsExportableSnippet). -/
theorem export_value {env : Env TV} {ns : List (Nd TV)} {st0 : St TV} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In TV} {st : St TV} (hr : Reach ops env ns st0 x st) {a : List Step}
    {N : List (Nd TV)} (hN : tmpl st.toHp a ns = some N) {E : Env TV} {own : List Nat} {K : List (In TV)}
    (hk : sub a x = some (.fr E own K)) {nm : String} {ps : List (Param TV)} {b : List (Nd TV)}
    (hm : Nd.snippet nm ps b ∈ N) (hn : (snipNames N).Nodup) (hd : nm ∉ declNames N)
    {specs : List (String × String)} (hs : (specs.map (·.1)).Nodup) {ex : String} (he : (ex, nm) ∈ specs) :
    ∃ i, st.snips[i]? = some ⟨ps, b, E⟩ ∧ ∀ σ, getV (exportsOf σ E specs) ex = .ok (.host i) := by
  obtain ⟨h1, _, _⟩ := reach_shows hw0 hb0 hr
  obtain ⟨_, h2⟩ := place_shows a h1 hN hk
  obtain ⟨i, h3, h4⟩ := snippet_read ops (shown_open h2).1 hn hm hd
  exact ⟨i, h4, fun σ => export_property σ E hs he (by rw [h3]; rfl)⟩

/-- **[snippet.export.instance]**, the use in another component: anywhere in the same reachable instance, for
    example in the component that rendered the instance, a render tag `{@render r.ex(args)}` (or `r?.ex`),
    where the variable `r` has the instance exports, for example by `bind:this={r}` (`settled_this`). The tag
    shows an instance of the body `b` of the exported snippet, with the arguments of the tag, and the body
    sees the scope `E` of the instance that exports it. -/
theorem export_rendered {env : Env TV} {ns : List (Nd TV)} {st0 : St TV} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In TV} {st : St TV} (hr : Reach ops env ns st0 x st)
    -- the instance that exports the snippet
    {a : List Step} {N : List (Nd TV)} (hN : tmpl st.toHp a ns = some N) {E : Env TV} {own : List Nat}
    {K : List (In TV)} (hk : sub a x = some (.fr E own K)) {nm : String} {ps : List (Param TV)}
    {b : List (Nd TV)} (hm : Nd.snippet nm ps b ∈ N) (hn : (snipNames N).Nodup) (hd : nm ∉ declNames N)
    {specs : List (String × String)} (hs : (specs.map (·.1)).Nodup) {ex : String} (he : (ex, nm) ∈ specs)
    -- the render tag
    {a2 : List Step} {N2 : List (Nd TV)} (hN2 : tmpl st.toHp a2 ns = some N2) {E2 : Env TV} {own2 : List Nat}
    {K2 : List (In TV)} (hk2 : sub a2 x = some (.fr E2 own2 K2)) {j : Nat} {c : Cfg} {nr opt o : Bool}
    {args : List TE} {r : String} (hj : N2[j]? = some (renderNd c nr opt (.mem (.var r) ex o) args))
    {σ : List TV} (hv : (envLook ops st.cells E2 r).2 = .ok (exportsOf σ E specs)) :
    ∃ i k, st.snips[i]? = some ⟨ps, b, E⟩ ∧ K2[j]? = some (.blk (i + 1) [k]) ∧
      ShF ops st.toHp (paramScope ops E2 ps (args.map (evalS c)) E) b k := by
  obtain ⟨i, h1, h2⟩ := export_value hw0 hb0 hr hN hk hm hn hd hs he
  obtain ⟨s1, _, _⟩ := reach_shows hw0 hb0 hr
  obtain ⟨_, h3⟩ := place_shows a2 s1 hN2 hk2
  have h4 : (eval ops st.cells E2 (evalS c (.mem (.var r) ex o))).2 = .ok (.host i) := by
    simp only [evalS.eq_5]
    rw [eval_bind ops _ E2 (a := exportsOf σ E specs) (by rw [eval_var]; exact hv)]
    have : nullish (exportsOf σ E specs) = false := rfl
    simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [eval_lift, h2 σ]
  obtain ⟨s, k, h5, h6, h7⟩ := (slot_shows (shown_open h3).2 hj (callee_snippet (nr := nr) (opt := opt)
    (args := args) h4)).1 i rfl
  rw [h1] at h5; cases h5
  exact ⟨i, k, h1, h6, h7⟩

/-! ## `bind:this` -/

/-- The state cell of the variable of `bind:this={r}` in the fragment of a component element: the hidden name
    `"bind:this"` is a read of `r` there (`element`). -/
def thisCell (E : Env TV) : Option Nat := match E.lookup "bind:this" with
  | some (.thunk _ (.read r _) env) => match env.lookup r with
    | some (.cell n) => some n
    | _ => none
  | _ => none

/-- The component instance of a component element: the snippet number `i + 1` is the component number `i`. -/
def instanceRef (σ : List TV) (specs : List (List (String × String))) (E : Env TV) : In TV → List (Nat × TV)
  | .blk (i + 2) [.fr E2 _ _] => match specs[i]?, thisCell E with
    | some l, some n => [(n, exportsOf σ E2 l)]
    | _, _ => []
  | _ => []

mutual
/-- The variables of the `bind:this` directives of all component elements of an instance, each with the
    instance exports of the component instance (sec-bind-this). `specs` are the export specifiers of the
    components. -/
def refs (σ : List TV) (specs : List (List (String × String))) : In TV → List (Nat × TV)
  | .text _ _ | .none => []
  | .el _ _ _ _ _ k => refs σ specs k
  | .blk _ ks => refsL σ specs none ks
  | .fr E _ ks => refsL σ specs (some E) ks
/-- `refs` for a list, where `E` is the scope of the fragment. -/
def refsL (σ : List TV) (specs : List (List (String × String))) (E : Option (Env TV)) : List (In TV) → List (Nat × TV)
  | [] => []
  | x :: xs => (match E with | some E => instanceRef σ specs E x | none => []) ++ refs σ specs x ++ refsL σ specs E xs
end

/-- The assignments that `bind:this` has to do: `bound` are the variables that were bound before; one whose
    component instance is destroyed becomes `null`. -/
def pending (specs : List (List (String × String))) (bound : List Nat) (x : In TV) (st : St TV) : List (Nat × TV) :=
  let now : List (Nat × TV) := refs st.cells specs x
  let gone : List (Nat × TV) := (bound.filter fun n => !(now.map (·.1)).contains n).map fun n => (n, TV.null)
  (now ++ gone).filter fun p => decide (st.cells[p.1]? ≠ some p.2)

/-- Assign the instance exports to the variables of `bind:this`, and flush, until nothing changes. -/
def settle (specs : List (List (String × String))) (fuel : Nat) (ns : List (Nd TV)) : Nat → List Nat → In TV → St TV →
    R TV (In TV × St TV × List Nat)
  | 0, _, _, _ => .error (.model "bind:this does not settle")
  | n + 1, bound, x, st =>
    if (pending specs bound x st).isEmpty then .ok (x, st, (refs st.cells specs x).map (·.1))
    else match uF ops fuel ns x (st.write (pending specs bound x st)) with
      | .ok (x', st') => settle specs fuel ns n ((refs st.cells specs x).map (·.1)) x' st'
      | .error e => .error e

/-- `settle` is a run of assignments and flushes: what it gives is reachable, so all the theorems apply. -/
theorem settle_reach {specs : List (List (String × String))} {fuel : Nat} {env : Env TV} {ns : List (Nd TV)}
    {st0 : St TV} : ∀ (n : Nat) {bound bound' : List Nat} {x x' : In TV} {st st' : St TV},
    Reach ops env ns st0 x st → settle specs fuel ns n bound x st = .ok (x', st', bound') →
    Reach ops env ns st0 x' st'
  | 0, _, _, _, _, _, _, _, h => by simp [settle] at h
  | n + 1, bound, _, x, _, st, _, hr, h => by
    simp only [settle] at h
    split at h
    · cases h; exact hr
    · split at h
      · rename_i hu; exact settle_reach n (.flush _ hr hu) h
      · cases h

/-- After `settle`, the variable of each `bind:this` has the instance exports of its component instance. -/
theorem settled_this {specs : List (List (String × String))} {fuel : Nat} {ns : List (Nd TV)} :
    ∀ (n : Nat) {bound bound' : List Nat} {x x' : In TV} {st st' : St TV},
    settle specs fuel ns n bound x st = .ok (x', st', bound') →
    ∀ p ∈ refs st'.cells specs x', st'.cells[p.1]? = some p.2
  | 0, _, _, _, _, _, _, h => by simp [settle] at h
  | n + 1, bound, _, x, _, st, _, h => by
    simp only [settle] at h
    split at h
    · rename_i hp
      cases h
      intro p hp'
      have h1 := List.isEmpty_iff.mp hp
      unfold pending at h1
      have h2 := List.filter_eq_nil_iff.mp h1 p (List.mem_append_left _ hp')
      simpa using h2
    · split at h
      · exact settled_this n h
      · cases h

/-! ## The translation of a component -/

/-- A component: its name, the props that `$props()` binds (or `export let`), each with its pattern, the
    declarations of the instance script, the export specifiers (exported name, local name), the template,
    and the static answer for the callee of the render tag at a position (`nonReactiveCallee`). -/
structure Comp where
  name : String
  props : List (String × TP)
  decls : List (Nd TV)
  exports : List (String × String)
  template : List Node
  nr : Span → TE → Bool

/-- A parameter of a component: the prop is the argument. -/
def Comp.params (c : Comp) : List (Param TV) := c.props.map fun (_, p) => paramOf 400 p

/-- The attributes of a component element that give props, and the variable of `bind:this`. -/
def attributes (c : Cfg) : List AttrItem → Except String (List (String × Rd TV TV) × Option String)
  | [] => .ok ([], none)
  | .attribute a :: r => do
    let (l, t) ← attributes c r
    match a.value.singleExpression?, a.value with
    | some js, _ => pure ((a.name, evalS c (← parse js.text)) :: l, t)
    | none, .boolean => pure ((a.name, .ret (.bool true)) :: l, t)
    | none, .chunks _ [.text _ d _] => pure ((a.name, .ret (.str d)) :: l, t)
    | _, _ => .error s!"unsupported attribute: {a.name}"
  | .directive d :: r => do
    let (l, t) ← attributes c r
    if d.kind == .let_ then pure (l, t)
    else if d.kind == .bind && d.name == "this" then match d.value.bind (·.singleExpression?) with
      | some js => pure (l, some (← identOf js.text))
      | none => .error "unsupported bind:this"
    else .error s!"unsupported directive: {d.name}"
  | _ :: _ => .error "unsupported attribute"

/-- The attachment and the assignments of the start tag of a regular element. -/
def startTag (c : Cfg) : List AttrItem → Except String (Option (Rd TV TV) × List (String × Rd TV TV))
  | [] => .ok (none, [])
  | .attach js _ :: r => do
    let (_, h) ← startTag c r
    match ← parse js.text with
    | .call (.var "probe") [e] => pure (some (textRd c e), h)
    | _ => .error s!"unsupported attachment: {js.text}"
  | .attribute a :: r => do
    let (p, h) ← startTag c r
    match a.name, a.value.singleExpression? with
    | "onclick", some js => pure (p, (← handler c js.text) ++ h)
    | n, _ => .error s!"unsupported attribute: {n}"
  | _ => .error "unsupported start tag"

mutual
/-- Translate a node of the abstract syntax; `comps` are all components, `me` is the one that contains it. -/
def node (c : Cfg) (comps : List Comp) (me : Comp) : Nat → Node → Except String (List (Nd TV))
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.ret (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (textRd c (← parse t.expr.text))]
    | .element e => match e.form with
      | .regular => do
        let (att, acts) ← startTag c e.attributes
        pure [.el e.name att acts (← frag c comps me n e.children)]
      | .component => do
        let some d := comps.find? (·.name == e.name) | throw s!"unknown component: {e.name}"
        let (attrs, this) ← attributes c e.attributes
        -- the snippet blocks of the content, and the rest of the content
        let blocks ← frag c comps me n ((blocksOf e.children).map .snippetBlock)
        let content ← if hasLet e then pure [] else frag c comps me n (contentNodes e.children)
        pure [.ifb (.ret (.bool true))
          (blocks ++ [.snippet "content:children" [] content,
            .const "bind:this" (match this with | some r => .read r .ret | none => .ret .undef),
            .render (.read ("component:" ++ e.name) .ret) false (propArgs false false e attrs (d.props.map (·.1)))]) []]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches c comps me n b.branches b.alternate
    | .eachBlock b => do
      let coll ← parse b.expression.text
      match b.context, b.key, b.fallback with
      | some p, none, none =>
        pure [.each (evalS c coll) (← identOf p.text) (b.index.map (·.name)) (← frag c comps me n b.body)]
      | _, _, _ => .error "unsupported each block"
    | .renderTag t => do
      let (f, args, opt) ← parseTag t.expr.text
      pure [renderNd c (me.nr t.span f) opt f args]
    | .snippetBlock b => do
      match parseParams b.parameters.text with
      | some ps => pure [.snippet b.name.name (ps.map (paramOf (fuelOf b.parameters.text))) (← frag c comps me n b.body)]
      | none => .error s!"unsupported parameters: {b.parameters.text}"
    | .constTag t => do
      let e ← parse t.init.text
      match parsePattern t.pattern.text with
      | some (.id x) => pure [.const x (evalS c e)]
      | _ => .error s!"unsupported pattern: {t.pattern.text}"
    | .declarationTag t => do
      match tokens t.declaration.text with
      | some (.ident _ :: .ident x :: .punct "=" :: r) => match parseToks (fuelOf t.declaration.text) r with
        | some (.call (.var "$state") [e], []) => pure [.state x (evalS c e)]
        | some (.call (.var "$derived") [e], []) => pure [.const x (evalS c e)]
        | some (.call _ _, []) | none => .error s!"unsupported declaration: {t.declaration.text}"
        | some (e, []) => pure [.state x (evalS c e)]
        | _ => .error s!"unsupported declaration: {t.declaration.text}"
      | _ => .error s!"unsupported declaration: {t.declaration.text}"
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag (c : Cfg) (comps : List Comp) (me : Comp) : Nat → List Node → Except String (List (Nd TV))
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do
    let a ← node c comps me n nd
    let b ← frag c comps me n ns
    pure (a ++ b)
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches (c : Cfg) (comps : List Comp) (me : Comp) : Nat → List IfBranch → Option (List Node) →
    Except String (List (Nd TV))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag c comps me n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (evalS c (← parse test.text)) (← frag c comps me n body) (← branches c comps me n bs alt)]
end

theorem bind_ok {α β : Type} {r : Except String α} {f : α → Except String β} {b : β} (h : (r >>= f) = .ok b) :
    ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The snippet blocks of a fragment are nodes of its translation, and the callee of a render tag gets the
    answer `nr` for its position: the theorems about `Nd.snippet` and `renderNd` are about the blocks and the
    tags of the source text; `optional_tag` says which tags are optional. -/
theorem body_nodes {c : Cfg} {comps : List Comp} {me : Comp} : ∀ (n : Nat) {ns : List Node} {out : List (Nd TV)},
    frag c comps me n ns = .ok out →
    (∀ b : SnippetBlock, Node.snippetBlock b ∈ ns → ∃ ps body, Nd.snippet b.name.name ps body ∈ out) ∧
    (∀ t : RenderTag, Node.renderTag t ∈ ns → ∃ f args opt, parseTag t.expr.text = .ok (f, args, opt) ∧
      renderNd c (me.nr t.span f) opt f args ∈ out)
  | 0, _, _, h => by simp [frag] at h
  | _ + 1, [], _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | n + 1, nd :: ns, out, h => by
    simp only [frag] at h
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨y, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨i1, i2⟩ := body_nodes n h2
    cases n with
    | zero => simp [node] at h1
    | succ n =>
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [node] at h1
          split at h1
          · obtain ⟨body, _, h1⟩ := bind_ok h1
            cases h1
            exact ⟨_, body, List.mem_append_left _ (.head _)⟩
          · cases h1
        · obtain ⟨ps, body, h3⟩ := i1 b hb
          exact ⟨ps, body, List.mem_append_right _ h3⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simp only [node] at h1
          obtain ⟨⟨f, args, opt⟩, h3, h1⟩ := bind_ok h1
          cases h1
          exact ⟨f, args, opt, h3, List.mem_append_left _ (.head _)⟩
        · obtain ⟨f, args, opt, h3, h4⟩ := i2 t ht
          exact ⟨f, args, opt, h3, List.mem_append_right _ h4⟩

/-- The snippet of a component (`Sn`): its body is the declarations of the script and then the template. -/
def Comp.compile (c : Cfg) (comps : List Comp) (base : Env TV) (me : Comp) : Except String (Sn TV) := do
  let t ← frag c comps me 400 me.template
  pure ⟨me.params, me.decls ++ t, base⟩

/-- The names of the components, and the global `document`. The snippet number 0 is not used, so that the key of
    a component instance is at least 2 (`instanceRef`). -/
def baseEnv (comps : List Comp) : Env TV :=
  ("document", .thunk false (.ret (.intr "document")) []) ::
    comps.zipIdx.map fun (c, i) => ("component:" ++ c.name, .snip (i + 1))

/-- The store before the mount of the first component. -/
def initial (c : Cfg) (comps : List Comp) : Except String (Hp TV) := do
  let l ← comps.mapM (Comp.compile c comps (baseEnv comps))
  pure ⟨[], ⟨[], [], []⟩ :: l⟩

/-- The root: an instance of the first component, without props. -/
def root (comps : List Comp) : List (Nd TV) :=
  [.render (.read ("component:" ++ (comps.head?.map (·.name)).getD "") .ret) false []]

theorem baseEnv_cells (comps : List Comp) : envCells (baseEnv comps) = [] := by
  unfold baseEnv
  simp only [envCells, bndCells, List.nil_append]
  generalize comps.zipIdx = l
  induction l with
  | nil => rfl
  | cons p l ih => simpa [envCells, bndCells] using ih

theorem mapM_ok {α β : Type} {f : α → Except String β} {P : β → Prop} (hf : ∀ a b, f a = .ok b → P b) :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ b ∈ r, P b
  | [], r, h, b, hb => by simp [pure, Except.pure] at h; subst h; cases hb
  | a :: l, r, h, b, hb => by
    rw [List.mapM_cons] at h
    obtain ⟨b', h1, h⟩ := bind_ok h
    obtain ⟨r', h2, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hf _ _ h1
    · exact mapM_ok hf h2 b hb

/-- The store and the scope from which the executable starts satisfy the hypotheses `Wf` and `Below` of the
    theorems. -/
theorem initial_ok {c : Cfg} {comps : List Comp} {h : Hp TV} (hi : initial c comps = .ok h) :
    Wf h ∧ Below h (baseEnv comps) := by
  have hb : ∀ h : Hp TV, Below h (baseEnv comps) := fun h c hc => by rw [baseEnv_cells] at hc; cases hc
  refine ⟨?_, hb h⟩
  obtain ⟨l, h1, hi⟩ := bind_ok hi
  cases hi
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · intro c hc; simp [envCells] at hc
  · refine mapM_ok (P := fun s => Below _ s.env) (fun me s h2 => ?_) h1 s hs
    obtain ⟨t, _, h2⟩ := bind_ok h2
    cases h2
    exact hb _

end SvelteRender.Pkg10TemplateTags08
