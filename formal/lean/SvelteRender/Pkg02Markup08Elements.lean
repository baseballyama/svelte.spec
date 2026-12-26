/-
  Annex D.6 (SvelteRender), package 02-markup-08: the DOM element of a regular element of the template
  (markup.element.create, markup.element.lowercase), and the elements that the runtime treats on their own:
  `noscript` (markup.element.noscript), `script` (markup.element.script), a static `is` attribute
  (markup.element.is-static), `template` (html.template.content) and `command` (markup.void.command).

  Clause references: sec-instantiateregularelement, sec-elementnamespace, sec-raw-text-elements,
  sec-void-elements, sec-template-element, sec-applyspreadattributes.
-/
import SvelteRender.Pkg02Markup08Order

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-- The namespace in which an element of a fragment of namespace `fns` is created (ElementNamespace,
    sec-elementnamespace). -/
abbrev nsOf (f : FCtx) (fns : Ns) (e : Element) : Ns := elemNs e.name fns f.encl

/-- The local name of an element of a fragment of namespace `fns` (markup.element.lowercase). -/
abbrev nameOf (f : FCtx) (fns : Ns) (e : Element) : String := localName e.name (nsOf f fns e)

/-- The context of the content of an element (sec-instantiateregularelement: ChildNamespace). -/
abbrev inner (f : FCtx) (fns : Ns) (e : Element) : FCtx :=
  f.inside e.name (nsOf f fns e) (ofM (Markup.childNs e.name (clsU f.cls e.name e.children)))

section
variable {cfg : Cfg} {comps : List String} {renderCall : Js → Option (String × List Js × Bool)}
variable {P : Prog} {C : RCtx V}

/-- **What the content of an element is lowered to** (sec-instantiateregularelement): one text with the raw
    text for an element named exactly `script` (sec-raw-text-elements, markup.element.script), and otherwise the fragment of its children in the namespace
    of its content. -/
def KidsOf (cfg : Cfg) (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (f : FCtx)
    (fns : Ns) (e : Element) (kids : List RNode) : Prop :=
  if e.name = "script" then kids = scriptKids e.children
  else ∃ n s s', lowerFragX cfg comps renderCall n (inner f fns e)
    (.regular e.name (clsU f.cls e.name e.children)) e.children s = .ok (kids, s')

/-- **A regular element produces one DOM element** (markup.element.create): with the local name of its tag
    name, in the namespace of sec-namespaces, with the state of its start tag, and containing the DOM nodes
    of its content, which are its children, or the template contents of a `template` element
    (html.template.content). The start tag and the content are those of the scope `sc` of the instantiation or
    of the last update. `noscript` on the client is `element_noscript`. -/
theorem element_create {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} {s s' : LState} {out : List RNode}
    {xs : List (Inst V)} (hf : e.form = .regular)
    (hl : lowerNodeX cfg comps renderCall n f fns (.element e) s = .ok (out, s')) (hm : MadeL P C sc out xs)
    (hn : cfg.server = true ∨ nameOf f fns e ≠ "noscript") :
    ∃ items attrs kids ks id d s1, expandItems cfg e.attributes = .ok items ∧ lowerAttrs items = .ok attrs ∧
      attrsOf C false sc attrs = .ok d ∧ KidsOf cfg comps renderCall f fns e kids ∧
      fragScope C sc kids = .ok s1 ∧ MadeL P C s1 kids ks ∧
      domL xs = [if nsOf f fns e = .html ∧ nameOf f fns e = "template" then
          .elem id (nsOf f fns e) (nameOf f fns e) (isValue cfg (nsOf f fns e) items) d [] (domL ks)
        else .elem id (nsOf f fns e) (nameOf f fns e) (isValue cfg (nsOf f fns e) items) d (domL ks) []] := by
  cases n with
  | zero => simp only [lowerNodeX] at hl; exact (lm_throw hl).elim
  | succ n =>
    simp only [lowerNodeX, hf] at hl
    split at hl
    · exact (lm_throw hl).elim
    rename_i hok
    split at hl
    · rename_i hns
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hns
      rcases hn with h | h
      · rw [hns.1] at h; cases h
      · exact absurd hns.2 h
    obtain ⟨items, _, h1, hl⟩ := lm_bind hl
    obtain ⟨g1, rfl⟩ := lm_lift h1
    obtain ⟨_, _, h2, hl⟩ := lm_bind hl
    obtain ⟨g2, rfl⟩ := lm_lift h2
    obtain ⟨attrs, _, h3, hl⟩ := lm_bind hl
    obtain ⟨g3, rfl⟩ := lm_lift h3
    have key : ∃ kids, KidsOf cfg comps renderCall f fns e kids ∧
        out = [.element (nsOf f fns e) (encTag (nameOf f fns e) (isValue cfg (nsOf f fns e) items)) attrs kids] := by
      unfold KidsOf
      split at hl
      · rename_i hs
        obtain ⟨kids, _, h4, hl⟩ := lm_bind hl
        obtain ⟨h4, _⟩ := lm_pure h4
        obtain ⟨rfl, _⟩ := lm_pure hl
        exact ⟨kids, by rw [ite_eq_left (by simpa using hs)]; exact h4.symm, rfl⟩
      · rename_i hs
        obtain ⟨kids, _, h4, hl⟩ := lm_bind hl
        obtain ⟨rfl, _⟩ := lm_pure hl
        exact ⟨kids, by rw [ite_eq_right (by simpa using hs)]; exact ⟨n, _, _, h4⟩, rfl⟩
    obtain ⟨kids, hk, rfl⟩ := key
    cases hm with
    | cons hx hr =>
      cases hr
      obtain ⟨id, d, ks, s1, rfl, hd, hfs, hks⟩ := made_element hx
      refine ⟨items, attrs, kids, ks, id, d, s1, g1, g3, hd, hk, hfs, hks, ?_⟩
      have hok : tagOk (nameOf f fns e) = true := by simpa using hok
      simp only [domL, dom, mkNode, dec_tag hok, List.append_nil]

/-! ## Names -/

/-- The ASCII lowercase form of a code point ([Infra, ASCII lowercase]; markup.element.lowercase): `A` to
    `Z` become `a` to `z`, and every other code point is kept. -/
def asciiLower (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

theorem toLower_ascii (c : Char) : c.toLower = asciiLower c := by
  unfold asciiLower Char.toLower
  by_cases h : 'A' ≤ c ∧ c ≤ 'Z'
  · have h1 : c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val := h
    simp only [h, and_self, ite_true, h1, dite_true]
    apply Char.ext
    have h2 : c.val.toNat ≤ 90 := by have := UInt32.le_iff_toNat_le.mp h1.2; simpa using this
    have h3 : (c.toNat + 32).isValidChar := .inl (by unfold Char.toNat; omega)
    apply UInt32.toNat_inj.mp
    simp only [Char.ofNat, h3, dite_true, Char.ofNatAux, UInt32.toNat_add]
    change (c.val.toNat + 32) % 2 ^ 32 = c.val.toNat + 32
    omega
  · have h1 : ¬ (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) := h
    simp only [h, ite_false, h1, dite_false]

/-- **The local name of an element** (markup.element.lowercase): in the HTML namespace every upper-case
    ASCII letter of the tag name is lowered and nothing else changes; in the SVG namespace the tag name is
    as written, so a name of the table for adjusting SVG tag names keeps its case, and a name without
    upper-case letters is kept. By `element_create` it is the local name of the DOM element. -/
theorem local_name (name : String) (ens : Ns) :
    (ens = .html → (localName name ens).toList = name.toList.map asciiLower) ∧
      (ens = .svg → localName name ens = name) := by
  refine ⟨fun h => ?_, fun h => by simp [localName, h]⟩
  simp only [localName, h, ite_true, String.toLower, String.toList_map]
  exact List.map_congr_left (fun c _ => toLower_ascii c)

/-! ## `noscript` -/

/-- **On the client a `noscript` element is empty and has no attributes** (markup.element.noscript),
    whatever its attributes, directives and content are: they are not even read. -/
theorem element_noscript {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} {s s' : LState} {out : List RNode}
    {xs : List (Inst V)} (hf : e.form = .regular) (hc : cfg.server = false) (hn : nameOf f fns e = "noscript")
    (hl : lowerNodeX cfg comps renderCall n f fns (.element e) s = .ok (out, s')) (hm : MadeL P C sc out xs) :
    ∃ id d, domL xs = [.elem id (nsOf f fns e) "noscript" none d [] []] ∧
      d.attrs = [] ∧ d.classes = none ∧ d.style = none ∧ d.listeners = [] := by
  cases n with
  | zero => simp only [lowerNodeX] at hl; exact (lm_throw hl).elim
  | succ n =>
    simp only [lowerNodeX, hf] at hl
    split at hl
    · exact (lm_throw hl).elim
    split at hl
    · obtain ⟨rfl, _⟩ := lm_pure hl
      cases hm with
      | cons hx hr =>
        cases hr
        obtain ⟨id, d, ks, _, rfl, hd, _, hks⟩ := made_element hx
        cases hks
        have hdec : decTag "noscript" = .elem "noscript" none := by decide
        have hn : localName e.name (elemNs e.name fns f.encl) = "noscript" := hn
        refine ⟨id, d, ?_, ?_⟩
        · simp only [domL, dom, mkNode, hn, hdec, List.append_nil]
          simp
        · simp only [attrsOf, List.foldlM, pure, bind, Except.pure, Except.bind] at hd
          cases hd
          exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i h
      exact absurd (show (!cfg.server && localName e.name (elemNs e.name fns f.encl) == "noscript") = true by
        rw [hc, show localName e.name (elemNs e.name fns f.encl) = "noscript" from hn]; rfl) h

/-! ## A static `is` attribute -/

theorem staticIs_append (a b : List AttrItem) : staticIs (a ++ b) = (staticIs a).or (staticIs b) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x <;> simp only [List.cons_append, staticIs, ih]
    split
    · split <;> simp
    · rfl

theorem staticIs_spread (ps : List (String × Js)) (sp : Span) :
    staticIs (ps.map fun p => .attribute { name := p.1, nameSpan := sp, value := .expression p.2 false sp, span := sp })
      = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, staticIs, avalOf, ih, ite_self]

/-- **Spread attributes do not change the `is` value** (markup.element.is-static): the items of the start
    tag with its spread attributes replaced by their properties have the static `is` of the start tag. -/
theorem staticIs_expand : ∀ {items r : List AttrItem}, expandItems cfg items = .ok r →
    staticIs r = staticIs items
  | [], _, h => by simp only [expandItems] at h; cases E.pure_ok h; rfl
  | it :: rest, _, h => by
    simp only [expandItems] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rw [staticIs_append, staticIs_expand hb]
    cases it with
    | spread e sp =>
      simp only [expandItem] at ha
      split at ha
      · split at ha
        · cases E.pure_ok ha
          rw [staticIs_spread]; simp [staticIs]
        · cases ha
      · cases ha
    | _ =>
      simp only [expandItem] at ha
      cases E.pure_ok ha
      rw [← staticIs_append]; rfl

theorem staticIs_mem {a : Attribute} {v : String} (hn : a.name = "is") (hv : avalOf a.value = .text v) :
    ∀ {items : List AttrItem}, .attribute a ∈ items →
      (∀ b, .attribute b ∈ items → b.name = "is" → b = a) → staticIs items = some v
  | [], h, _ => by cases h
  | it :: rest, h, hu => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [staticIs, hn, ite_true, hv]
    · have ih := staticIs_mem hn hv h (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      cases it with
      | «attribute» b =>
        simp only [staticIs]
        split
        · rename_i hb
          rw [hu b (List.mem_cons_self ..) hb, hv]
        · exact ih
      | _ => exact ih

/-- **A static `is` attribute gives the element its `is` value** (markup.element.is-static): an element of
    the HTML namespace whose start tag has an attribute named `is` with a text-only value (the only one of
    that name, attr.duplicate) is created on the client with that value, whatever the other items of the
    start tag are, spread attributes included. -/
theorem element_is {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} {s s' : LState} {out : List RNode}
    {xs : List (Inst V)} {a : Attribute} {v : String} (hf : e.form = .regular) (hc : cfg.server = false)
    (hh : nsOf f fns e = .html) (hn : nameOf f fns e ≠ "noscript") (ha : .attribute a ∈ e.attributes)
    (hi : a.name = "is") (hv : avalOf a.value = .text v)
    (hu : ∀ b, .attribute b ∈ e.attributes → b.name = "is" → b = a)
    (hl : lowerNodeX cfg comps renderCall n f fns (.element e) s = .ok (out, s')) (hm : MadeL P C sc out xs) :
    ∃ id d children contents, domL xs = [.elem id .html (nameOf f fns e) (some v) d children contents] := by
  obtain ⟨items, attrs, kids, ks, id, d, _, h1, _, _, _, _, _, h2⟩ := element_create hf hl hm (.inr hn)
  have : isValue cfg (nsOf f fns e) items = some v := by
    rw [isValue, ite_eq_left ⟨hc, hh⟩, staticIs_expand h1, staticIs_mem hi hv ha hu]
  rw [h2, this]
  split
  · exact ⟨id, d, [], domL ks, by rw [hh]⟩
  · exact ⟨id, d, domL ks, [], by rw [hh]⟩

/-! ## `script`, `template` and `command` -/

omit cfg comps renderCall P C in
/-- An element named exactly `script` has the local name `script` in every namespace (markup.element.lowercase). -/
theorem nameOf_script {f : FCtx} {fns : Ns} {e : Element} (h : e.name = "script") : nameOf f fns e = "script" := by
  show localName e.name _ = _
  rw [h]; unfold localName; split
  · apply String.toList_inj.mp
    rw [String.toLower, String.toList_map]; decide
  · rfl

omit cfg comps renderCall P C in
/-- An element whose local name is not `script` is not named `script` (markup.element.lowercase). -/
theorem ne_script {f : FCtx} {fns : Ns} {e : Element} {t : String} (hn : nameOf f fns e = t) (ht : t ≠ "script") :
    e.name ≠ "script" := by
  exact fun h => ht (hn.symm.trans (nameOf_script h))

/-- **A nested `script` element, an element named exactly `script`, has its raw text as content**
    (markup.element.script, sec-raw-text-elements): its only child is a
    text node with the raw text as written, white space included; it has none when the raw text is empty. -/
theorem element_script {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} {s s' : LState} {out : List RNode}
    {xs : List (Inst V)} {t : Text} (hf : e.form = .regular) (hn0 : e.name = "script")
    (ht : e.children = [.text t]) (hl : lowerNodeX cfg comps renderCall n f fns (.element e) s = .ok (out, s'))
    (hm : MadeL P C sc out xs) :
    ∃ id is d cs, domL xs = [.elem id (nsOf f fns e) "script" is d cs []] ∧
      (t.data ≠ "" → ∃ i, cs = [.text i t.data]) ∧ (t.data = "" → cs = []) := by
  have hn : nameOf f fns e = "script" := nameOf_script hn0
  obtain ⟨items, attrs, kids, ks, id, d, _, h1, _, _, hk, _, hks, h2⟩ :=
    element_create hf hl hm (.inr (by rw [hn]; decide))
  rw [hn, ite_eq_right (by rintro ⟨_, h⟩; exact absurd h (by decide))] at h2
  refine ⟨id, _, d, _, h2, ?_⟩
  rw [KidsOf, ite_eq_left hn0, ht] at hk
  have hraw : rawOf [.text t] = t.data := by simp [rawOf]
  simp only [scriptKids, hraw] at hk
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right h] at hk
    subst hk
    cases hks with
    | cons hx hr =>
      cases hr
      obtain ⟨i, str, rfl, he⟩ := made_text hx
      refine ⟨i, ?_⟩
      simp only [textRun] at he
      have := E.pure_ok he
      simp [domL, dom, ← this]
  · rw [ite_eq_left h] at hk
    subst hk; cases hks; rfl

/-- **The content of a `template` element is in its template contents** (html.template.content): the
    element has no child nodes, and its contents are the DOM nodes of its fragment, in order. -/
theorem element_template {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} {s s' : LState} {out : List RNode}
    {xs : List (Inst V)} (hf : e.form = .regular) (hh : nsOf f fns e = .html) (hn : nameOf f fns e = "template")
    (hl : lowerNodeX cfg comps renderCall n f fns (.element e) s = .ok (out, s')) (hm : MadeL P C sc out xs) :
    ∃ id is d contents, domL xs = [.elem id .html "template" is d [] contents] ∧
      ∃ kids s1 g fns', KidsOf cfg comps renderCall f fns e kids ∧ fragScope C sc kids = .ok s1 ∧
        Pieces cfg comps renderCall P C s1 g fns' (cleanN (wctxX cfg (inner f fns e) fns') e.children) contents := by
  obtain ⟨items, attrs, kids, ks, id, d, s1, h1, _, _, hk0, hfs, hks, h2⟩ :=
    element_create hf hl hm (.inr (by rw [hn]; decide))
  rw [ite_eq_left ⟨hh, hn⟩, hn, hh] at h2
  refine ⟨id, _, d, _, h2, ?_⟩
  have hk := hk0
  rw [KidsOf, ite_eq_right (ne_script hn (by decide))] at hk
  obtain ⟨m, _, _, hk⟩ := hk
  cases m with
  | zero => simp only [lowerFragX] at hk; exact (lm_throw hk).elim
  | succ m => exact ⟨kids, s1, _, _, hk0, hfs, (fragment_order hk hks).1⟩

/-! ### The nodes after a `command` element -/

/-- A DOM node without what it contains (markup.void.command). -/
def bare : DomNode V → DomNode V
  | .elem id ns t is d _ _ => .elem id ns t is d [] []
  | n => n

mutual
/-- The nodes of a DOM tree in tree order, each without what it contains (markup.void.command). -/
def order : DomNode V → List (DomNode V)
  | .elem id ns t is d cs ts => .elem id ns t is d [] [] :: (orderL cs ++ orderL ts)
  | n => [n]
/-- `order` for a list of nodes (markup.void.command). -/
def orderL : List (DomNode V) → List (DomNode V)
  | [] => []
  | x :: xs => order x ++ orderL xs
end

/-- Whether a node is a `command` element of HTML (markup.void.command). -/
def isCommand : DomNode V → Bool
  | .elem _ .html "command" _ _ _ _ => true
  | _ => false

/-- The nodes that follow a `command` element as its children (markup.void.command): what the HTML parser
    of the current standard makes of them, which the specification also allows. -/
def nest : List (DomNode V) → List (DomNode V)
  | [] => []
  | .elem id .html "command" is d cs ts :: rest => [.elem id .html "command" is d (cs ++ nest rest) ts]
  | n :: rest => n :: nest rest

theorem orderL_append (a b : List (DomNode V)) : orderL (a ++ b) = orderL a ++ orderL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [orderL, ih, List.append_assoc]

/-- The order of the nodes does not depend on where the nodes after a `command` element are, as its
    siblings or as its children (markup.void.command: that place is implementation-defined). The element
    itself has no content. -/
theorem order_nest : ∀ ds : List (DomNode V),
    (∀ d ∈ ds, isCommand d = true → ∃ id is e, d = .elem id .html "command" is e [] []) →
      orderL (nest ds) = orderL ds
  | [], _ => rfl
  | x :: rest, h => by
    have ih := order_nest rest (fun d hd => h d (List.mem_cons_of_mem _ hd))
    by_cases hx : isCommand x = true
    · obtain ⟨id, is, e, rfl⟩ := h x (List.mem_cons_self ..) hx
      simp [nest, orderL, order, ih]
    · have : nest (x :: rest) = x :: nest rest := by
        conv => lhs; unfold nest
        split
        · rename_i heq; cases heq
        · rename_i heq; cases heq; exact absurd rfl hx
        · rename_i heq; cases heq; rfl
      rw [this]; simp only [orderL, ih]

/-- **The nodes after a `command` element are rendered in order, and updated** (markup.void.command):
    after an instantiation and after every update (`mount_order`, `update_order`) in the scope `sc`, the DOM
    nodes of a
    fragment with a `command` element, which has no content, are those of the nodes before it, one empty
    element, and those of the nodes after it in the same scope `sc` (which are thus the nodes of the current
    state, as after any other element), in this order; and the order is the same when the nodes that follow are the children of
    the element. -/
theorem command_following {sc : Scope V} {f : FCtx} {fns : Ns} {pre post : List Node} {e : Element} {ds : List (DomNode V)}
    (hf : e.form = .regular) (hh : nsOf f fns e = .html) (hn : nameOf f fns e = "command")
    (hc : e.children = []) (h : Pieces cfg comps renderCall P C sc f fns (pre ++ .element e :: post) ds) :
    ∃ d1 d2 id is d, ds = d1 ++ .elem id .html "command" is d [] [] :: d2 ∧
      Pieces cfg comps renderCall P C sc f fns pre d1 ∧ Pieces cfg comps renderCall P C sc f fns post d2 ∧
      orderL (d1 ++ [.elem id .html "command" is d d2 []]) = orderL ds := by
  obtain ⟨a, nds, b, d1, d, d2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := pieces_split h pre _ post rfl
  cases h7 with
  | run _ hall => exact absurd (hall _ h3) (by simp [isRun])
  | @node nd r xs n s s' _ hl hm =>
    rw [List.mem_singleton] at h3; subst h3
    have hlen : a.length = pre.length := by simp at h5; omega
    rw [List.append_assoc] at h1
    obtain ⟨rfl, hb⟩ := List.append_inj h1 hlen.symm
    simp at hb; subst hb
    obtain ⟨items, attrs, kids, ks, id, d, _, _, _, _, hk, _, hks, h9⟩ :=
      element_create hf hl hm (.inr (by rw [hn]; decide))
    rw [ite_eq_right (by rw [hn]; rintro ⟨_, h⟩; exact absurd h (by decide)), hn, hh] at h9
    have hempty : domL ks = [] := by
      rw [KidsOf, ite_eq_right (ne_script hn (by decide)), hc] at hk
      obtain ⟨m, s1, s2, hk⟩ := hk
      cases m with
      | zero => simp only [lowerFragX] at hk; exact (lm_throw hk).elim
      | succ m =>
        have h10 := (fragment_order hk hks).1
        have he : ∀ c : Markup.WCtx, cleanN c [] = [] := by
          intro c; simp [cleanN, step1N, step7N, trimLeadN, trimTrailN, step5N]
        rw [he] at h10
        generalize hds : domL ks = dk at h10
        generalize hnn : ([] : List Node) = nn at h10
        cases h10 with
        | nil => rfl
        | cons hp _ _ =>
          cases hp with
          | run hne _ _ => simp at hnn; exact absurd hnn.1 hne
          | node _ _ _ => cases hnn
    rw [hempty] at h9
    refine ⟨d1, d2, id, isValue cfg .html items, d, by rw [h2, h9]; simp, h6, h8, ?_⟩
    rw [h2, h9]
    simp [orderL_append, orderL, order]

end

end SvelteRender.Pkg02Markup08
