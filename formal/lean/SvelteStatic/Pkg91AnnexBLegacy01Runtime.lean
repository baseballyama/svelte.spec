/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: the values of the bindings of `let:`
  directives (legacy.let.runes-mode: "`let:` directives MUST work in runes mode").

  `runLets` runs the parent component of a component element: `check` decides whether the parent is
  accepted in its mode, and the content of the element is rendered with the bindings of the `let:`
  directives, taken from the slot props. `Takes` says, in the words of legacy.let.default,
  legacy.let.rename and legacy.let.destructure and without a mode, which value a name of a
  directive has. `lets_work` connects them for every mode.

  The content is the text and the expression tags `{name}` of the element; object patterns are
  modelled at any depth, without default values, rest elements and arrays, which the reference
  rejects or gets wrong (sec-annex-f-let-destructure).
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Command
import SvelteStatic.Pkg91AnnexBLegacy01Let

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore Pkg15Components02

/-- A slot prop value, as far as the rendered text needs it: `undefined` (a missing prop), a value
    with its string conversion, or an object with its properties. -/
inductive SlotVal where
  | undefined
  | prim (text : String)
  | object (fields : List (String × SlotVal))
deriving Inhabited, Lean.ToJson, Lean.FromJson

/-- The value of the property `k`. -/
def SlotVal.get (v : SlotVal) (k : String) : SlotVal :=
  match v with
  | .object fs => (fs.lookup k).getD .undefined
  | _ => .undefined

/-- The text of `{v}` in the content (sec-stringifytextvalue): nothing for `undefined`. -/
def SlotVal.text : SlotVal → String
  | .undefined => ""
  | .prim s => s
  | .object _ => "[object Object]"

/-- The property name of a key of an object pattern without a computed key. -/
def keyName : JsKey → Option String
  | .name k => some k
  | .literal (.string k) => some k
  | _ => none

/-- The value part of a property of an object pattern `{ k: p }` or `{ k }`. -/
def fieldOf (p : JsProperty) : Option (String × Js) :=
  if p.form == .init || p.form == .shorthand then (keyName p.key).map (·, p.value) else none

/-- Destructuring of a slot prop with the pattern of a `let:` directive (legacy.let.rename,
    legacy.let.destructure): the names with their values, or `none` when the pattern is not an
    identifier or an object pattern of the model. The recursion is on the length of the source
    text, as for `eraseTs`. -/
def destructure (syn : JsSyntax) (p : Js) (v : SlotVal) : Option (List (String × SlotVal)) :=
  match syn.shape p with
  | .identifier n => some [(n, v)]
  | .object ps =>
    (ps.mapM fun q => (fieldOf q).bind fun (k, sub) =>
      if sub.text.length < p.text.length then destructure syn sub (v.get k) else none).map (·.flatten)
  | _ => none
termination_by p.text.length

/-- The bindings of one `let:` directive on the slot props `props`. -/
def bindLet (syn : JsSyntax) (props : SlotVal) (d : Directive) : Option (List (String × SlotVal)) :=
  match d.value with
  | none => some [(d.name, props.get d.name)]
  | some v => v.singleExpression?.bind (destructure syn · (props.get d.name))

/-- The `let:` directives of an element. -/
def letsOf (e : Element) : List Directive :=
  e.attributes.filterMap fun
    | .directive d => if d.kind == .let_ then some d else none
    | _ => none

/-- The text of a node of the content under the bindings: text, or the value of `{name}`. -/
def nodeText (syn : JsSyntax) (env : List (String × SlotVal)) : Node → Option String
  | .text t => some t.data
  | .expressionTag t => match syn.shape t.expr with
    | .identifier n => (env.lookup n).map (·.text)
    | _ => none
  | _ => none

/-- The rendered text of the content of `e` for the slot props `props`. -/
def contentText (syn : JsSyntax) (e : Element) (props : SlotVal) : Option String := do
  let env ← (letsOf e).mapM (bindLet syn props)
  let ts ← e.children.mapM (nodeText syn env.flatten)
  return String.join ts

/-- The first element of the template: the component element that renders the slot. -/
def firstElement (c : Component) : Option Element :=
  c.fragment.findSome? fun | .element e => some e | _ => none

/-- The result of compiling the parent and rendering the content. -/
inductive LetsResult where
  | rejected (codes : List Code)
  | rendered (warnings : List Code) (text : String)
  | unsupported
deriving Repr, DecidableEq

/-- Compiles the parent component (`check`, in the mode that it determines) and renders the
    content of its component element with the slot props. -/
def runLets (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (props : SlotVal) :
    LetsResult :=
  let ds := check syn st o c
  if (errors ds).isEmpty then
    match (firstElement c).bind (contentText syn · props) with
    | some t => .rendered (ds.map (·.code)) t
    | none => .unsupported
  else .rejected ((errors ds).map (·.code))

/-! ## What the clauses say -/

/-- `Takes syn p v n w`: destructuring `v` with the pattern `p` gives the name `n` the value `w`. An
    identifier takes the value (legacy.let.rename); a property of an object pattern takes the
    property of the value (legacy.let.destructure). -/
inductive Takes (syn : JsSyntax) : Js → SlotVal → String → SlotVal → Prop where
  | name {p : Js} {v : SlotVal} {n : String} : syn.shape p = .identifier n → Takes syn p v n v
  | field {p : Js} {v : SlotVal} {n : String} {w : SlotVal} {ps : List JsProperty} {q : JsProperty}
      {k : String} {sub : Js} : syn.shape p = .object ps → q ∈ ps → fieldOf q = some (k, sub) →
      Takes syn sub (v.get k) n w → Takes syn p v n w

/-- The value that a `let:` directive gives a name: `let:name` the slot prop `name`
    (legacy.let.default), `let:name={p}` what `p` takes from it. No mode occurs in it. -/
inductive LetTakes (syn : JsSyntax) (props : SlotVal) (d : Directive) : String → SlotVal → Prop where
  | plain : d.value = none → LetTakes syn props d d.name (props.get d.name)
  | pattern {v : AttrValue} {p : Js} {n : String} {w : SlotVal} : d.value = some v →
      v.singleExpression? = some p → Takes syn p (props.get d.name) n w → LetTakes syn props d n w

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β},
    l.mapM f = some r → (∀ a ∈ l, ∃ b ∈ r, f a = some b) ∧ ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some hbs
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- `destructure` computes exactly `Takes`. -/
theorem destructure_iff (syn : JsSyntax) (p : Js) (v : SlotVal) {env : List (String × SlotVal)}
    (h : destructure syn p v = some env) (n : String) (w : SlotVal) :
    (n, w) ∈ env ↔ Takes syn p v n w := by
  unfold destructure at h
  split at h
  · rename_i m hs
    cases h
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .name hs
    · intro h
      cases h with
      | name h => rw [hs] at h; cases h; exact ⟨rfl, rfl⟩
      | field h => rw [hs] at h; cases h
  · rename_i ps hs
    obtain ⟨envs, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := mapM_some he
    rw [List.mem_flatten]
    constructor
    · rintro ⟨env', hm, hn⟩
      obtain ⟨q, hq, h⟩ := h2 env' hm
      obtain ⟨⟨k, sub⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact .field hs hq hf ((destructure_iff syn sub (v.get k) h n w).mp hn)
      · cases h
    · intro h
      cases h with
      | name h => rw [hs] at h; cases h
      | @field _ _ _ _ ps' q k sub h hq hf ht =>
        rw [hs] at h; cases h
        obtain ⟨env', hm, h⟩ := h1 q hq
        rw [hf] at h
        simp only [Option.bind_some] at h
        split at h
        · exact ⟨env', hm, (destructure_iff syn sub (v.get k) h n w).mpr ht⟩
        · cases h
  · cases h
termination_by p.text.length

/-- `bindLet` computes exactly `LetTakes`. -/
theorem bindLet_iff (syn : JsSyntax) (props : SlotVal) (d : Directive)
    {env : List (String × SlotVal)} (h : bindLet syn props d = some env) (n : String) (w : SlotVal) :
    (n, w) ∈ env ↔ LetTakes syn props d n w := by
  unfold bindLet at h
  split at h
  · rename_i hv
    cases h
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .plain hv
    · intro h
      cases h with
      | plain => exact ⟨rfl, rfl⟩
      | pattern h => rw [hv] at h; cases h
  · rename_i v hv
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [destructure_iff syn p _ h]
    constructor
    · intro ht; exact .pattern hv hp ht
    · intro ht
      cases ht with
      | plain h => rw [hv] at h; cases h
      | pattern h1 h2 h3 => rw [hv] at h1; cases h1; rw [hp] at h2; cases h2; exact h3

/-- The value of the expression tag `{n}` of the content of `e`: the value that a `let:` directive
    of `e` gives the name `n`. -/
def ContentValue (syn : JsSyntax) (e : Element) (props : SlotVal) (n : String) (w : SlotVal) : Prop :=
  ∃ d, .directive d ∈ e.attributes ∧ d.kind = .let_ ∧ LetTakes syn props d n w

/-- The text that the clauses give a node of the content. -/
inductive NodeShows (syn : JsSyntax) (e : Element) (props : SlotVal) : Node → String → Prop where
  | text (t : Text) : NodeShows syn e props (.text t) t.data
  | value {t : ExpressionTag} {n : String} {w : SlotVal} : syn.shape t.expr = .identifier n →
      ContentValue syn e props n w → NodeShows syn e props (.expressionTag t) w.text

theorem mem_letsOf {e : Element} {d : Directive} :
    d ∈ letsOf e ↔ .directive d ∈ e.attributes ∧ d.kind = .let_ := by
  unfold letsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · split at h
      · rename_i hk; cases h; exact ⟨hi, (kind_beq _ _).mp hk⟩
      · cases h
    · cases h
  · rintro ⟨h, hk⟩
    exact ⟨_, h, ite_eq_left ((kind_beq _ _).mpr hk)⟩

theorem lookup_mem {α : Type} {n : String} {w : α} : ∀ {l : List (String × α)},
    l.lookup n = some w → (n, w) ∈ l
  | [], h => by cases h
  | (m, x) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hm; cases h; rw [beq_iff_eq] at hm; subst hm; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- Two lists related element by element. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

theorem mapM_each {α β : Type} {f : α → Option β} {R : α → β → Prop}
    (hR : ∀ a b, f a = some b → R a b) : ∀ {l : List α} {r : List β}, l.mapM f = some r → Each R l r
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons (hR a b hb) (mapM_each hR hbs)

/-- The rendered content shows, node by node, what the clauses give. -/
theorem contentText_shows {syn : JsSyntax} {e : Element} {props : SlotVal} {t : String}
    (h : contentText syn e props = some t) :
    ∃ ts, Each (NodeShows syn e props) e.children ts ∧ t = String.join ts := by
  unfold contentText at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨envs, he, ts, hts, rfl⟩ := h
  refine ⟨ts, mapM_each (fun n b hb => ?_) hts, rfl⟩
  unfold nodeText at hb
  split at hb
  · cases hb; exact .text _
  · split at hb
    · rename_i m hs
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hb
      refine .value hs ?_
      obtain ⟨env, henv, hm⟩ := List.mem_flatten.mp (lookup_mem hw)
      obtain ⟨d, hd, h⟩ := (mapM_some he).2 env henv
      obtain ⟨h1, h2⟩ := mem_letsOf.mp hd
      exact ⟨d, h1, h2, (bindLet_iff syn props d h m w).mp hm⟩
    · cases hb
  · cases hb

/-- **legacy.let.runes-mode, "MUST work in runes mode"**: whatever the mode of the parent is, when
    the program renders, the parent has no compile error and the content of the component element
    shows for each expression tag the value that a `let:` directive takes from the slot props
    (`LetTakes`: legacy.let.default, legacy.let.rename, legacy.let.destructure). -/
theorem lets_work {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {props : SlotVal} {ws : List Code} {t : String} (h : runLets syn st o c props = .rendered ws t) :
    errors (check syn st o c) = [] ∧ ws = (check syn st o c).map (·.code) ∧
      ∃ e, firstElement c = some e ∧
        ∃ ts, Each (NodeShows syn e props) e.children ts ∧ t = String.join ts := by
  unfold runLets at h
  dsimp only at h
  split at h
  · rename_i he
    split at h
    · rename_i t' ht
      obtain ⟨rfl, rfl⟩ := LetsResult.rendered.inj h
      obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.mp ht
      exact ⟨List.isEmpty_iff.mp he, rfl, e, h1, contentText_shows h2⟩
    · exact LetsResult.noConfusion h
  · exact LetsResult.noConfusion h

/-- **legacy.let.runes-mode, the two modes agree**: if the parent is accepted in runes mode and in
    legacy mode (which differ in the compile options `o` and `o'`), the content shows the same text
    in both, or the model supports neither. -/
theorem lets_modes_agree {syn : JsSyntax} {st : JsStatic} {o o' : CheckOptions} {c : Component}
    {props : SlotVal} (h : errors (check syn st o c) = []) (h' : errors (check syn st o' c) = []) :
    (∃ t, runLets syn st o c props = .rendered ((check syn st o c).map (·.code)) t ∧
      runLets syn st o' c props = .rendered ((check syn st o' c).map (·.code)) t) ∨
    (runLets syn st o c props = .unsupported ∧ runLets syn st o' c props = .unsupported) := by
  unfold runLets
  simp only [h, h', List.isEmpty_nil, ↓reduceIte]
  cases (firstElement c).bind (contentText syn · props) with
  | none => exact .inr ⟨rfl, rfl⟩
  | some t => exact .inl ⟨t, rfl, rfl⟩

/-! ## The command -/

/-- One input of `let-slots`: an input of `check` and the slot props. -/
def runLetsJson (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let props : SlotVal ← Lean.fromJson? (← j.getObjVal? "props")
  let codes (cs : List Code) := Lean.Json.arr (cs.map (fun c => Lean.Json.str c.name)).toArray
  return match runLets i.«syntax».toJsSyntax i.«static».toJsStatic i.options i.component props with
    | .rejected cs => Lean.Json.mkObj [("rejected", codes cs)]
    | .rendered ws t => Lean.Json.mkObj [("warnings", codes ws), ("text", Lean.Json.str t)]
    | .unsupported => Lean.Json.mkObj [("unsupported", Lean.Json.bool true)]

/-- The subcommand `let-slots`. -/
def letSlotsCommand : Command where
  name := "let-slots"
  summary := "legacy.let.runes-mode: compile a component that uses let: directives and render the " ++
    "content with slot props (input: an array of {component, syntax, static, options, props})"
  run j := match j with
    | .arr xs => return Lean.Json.arr (← xs.mapM runLetsJson)
    | _ => runLetsJson j

end SvelteStatic.Pkg91AnnexBLegacy01
