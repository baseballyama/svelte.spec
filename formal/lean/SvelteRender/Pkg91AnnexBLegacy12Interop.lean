/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the requirements of the `children` prop, of `$$slots`
  and of slots filled by snippets (legacy.let.children-invalid, sec-legacy-dollar-slots,
  sec-legacy-slots-interop), and the server output.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Reqs

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envLook bndVal)

section
variable {V : Type} {O : Ops V} {P : List (Comp V)} {props : List (Attr V)} {xs : List (In V)} {st : St V}
  {sc sc' : Sc V} {attrs sattrs : List (Attr V)} {lets slets : List (Let V)} {kids fb : List (Nd V)}
  {x : In V} {C : Comp V} {own : Own} {ks : List (In V)}

/-! ## The `children` prop with `let:` directives (legacy.let.children-invalid) -/

/-- When the parent uses `let:` directives for the default slot: on the component element, or on a
    `svelte:fragment` among the default slot content. -/
theorem usesLet_iff : usesLet lets kids = true ↔
    lets ≠ [] ∨ ∃ a l k, .frag a l k ∈ kids ∧ slotOf (.frag a l k : Nd V) = some "default" ∧ l ≠ [] := by
  simp only [usesLet, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
  refine or_congr (by cases lets <;> simp) ⟨?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    split at h
    · simp only [content, List.mem_filter, beq_iff_eq] at hk
      exact ⟨_, _, _, hk.1, hk.2, by rintro rfl; simp at h⟩
    · cases h
  · rintro ⟨a, l, k, h1, h2, h3⟩
    exact ⟨_, List.mem_filter.2 ⟨h1, by simp [h2]⟩, by cases l <;> simp at h3 ⊢⟩

/-- The component element passes the default slot content and no `children` of another origin: the default slot
    has content, and there is neither an attribute `children` nor a snippet block with this name. -/
structure Implicit (attrs : List (Attr V)) (kids : List (Nd V)) : Prop where
  content : present "default" kids = true
  attr : hasAttr "children" attrs = false
  snippet : snipNamed "children" kids = none

/-- With `let:` directives, the name `children` is bound to the function that throws, in the template of every
    component that has this prop. -/
theorem children_bound (h : Implicit attrs kids) (hl : usesLet lets kids = true) (hc : "children" ∈ C.props)
    (hh : "children" ∉ hides C) (own : Own) (sc : Sc V) :
    List.lookup "children" (childSc O C own sc attrs lets kids).env = some .invalid := by
  rw [child_prop hh hc, propBd, h.snippet]
  simp [h.attr, h.content, hl]

/-- A name that is bound to the function that throws: a component that gets it in an attribute has the function in
    its prop too. -/
theorem invalid_passed {a : List (Attr V)} {sco : Sco V} {q y : String} (hn : (names a).Nodup)
    (ha : .named q (.name y) ∈ a) (hs : ∀ e, .spread e ∉ a) (hb : List.lookup y sco = some .invalid) :
    attrBd O a sco q = .invalid := by
  obtain ⟨u, w, e, hu⟩ := reverse_split hn ha
  have hp : passed q a.reverse = some y := by
    rw [e]
    have hs' : ∀ z ∈ u, ∀ e', z ≠ .spread e' := fun z hz e' h =>
      hs e' (h ▸ List.mem_reverse.1 (e ▸ List.mem_append_left _ hz))
    clear e
    induction u with
    | nil => simp only [List.nil_append, passed, ↓reduceIte]
    | cons z u ih =>
      cases z with
      | named n v =>
        simp only [List.cons_append, passed, ite_eq_right (hu _ (.head _) n v rfl)]
        exact ih (fun z hz => hu z (.tail _ hz)) fun z hz => hs' z (.tail _ hz)
      | spread e' => exact absurd rfl (hs' _ (.head _) e')
  simp [attrBd, hp, hb]

/-- **Rendering the function that throws** (snippet.props.invalid-default): in every scope that binds the name to
    it, a render tag, optional or not and with any arguments, throws `invalid_default_snippet` when it is
    instantiated, when it is updated, and on the server. -/
theorem render_throws {s : Sc V} {y : String} (h : List.lookup y s.env = some .invalid) (n : Nat) (opt : Bool)
    (args : List (Rd V V)) :
    (∀ st, mN O P (n + 1) s (.render y opt args) st = .error (.js O.invalidDefault)) ∧
    (∀ id hd own ps st, uN O P (n + 1) s (.render y opt args) (.node id hd own ps) st =
      .error (.js O.invalidDefault)) ∧
    ∀ σ, sN O P (n + 1) s (.render y opt args) σ = .error (.js O.invalidDefault) := by
  have hr : ∀ σ own, resolve O P σ own s (.render y opt args) = .error (.js O.invalidDefault) := by
    intro σ own; simp only [resolve, h]
  refine ⟨fun st => ?_, fun id hd own ps st => ?_, fun σ => ?_⟩
  · simp only [mN, runScript, scriptOf, initState, hr]; rfl
  · simp only [uN, hr]; rfl
  · simp only [sN, runScript, scriptOf, initState, hr]; rfl

/-- **legacy.let.children-invalid.** A component element has default slot content and `let:` directives for the
    default slot (`usesLet_iff`), in any reachable state of any program.
    * The content is passed as the default slot: every slot element of the default slot shows it.
    * The prop `children` of the component is the function that throws: at every place of its template, at any
      depth, that does not declare the name again, `children` is bound to it; a render tag of it throws
      `invalid_default_snippet` (on the client and on the server), and so no reachable state shows one. -/
theorem let_children_invalid (hr : Reach O P props xs st)
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hi : Implicit attrs kids)
    (hl : usesLet lets kids = true) :
    (∀ (sc' : Sc V) (sattrs : List (Attr V)) (slets : List (Let V)) (fb : List (Nd V)) (x : In V),
      SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x → slotName sattrs = "default" →
      ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
        shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws) ∧
    ("children" ∈ C.props → "children" ∉ hides C →
      ∀ (path : List (Nat × Nat)) (s : Sc V) (ns : List (Nd V)) (zs : List (In V)),
        At O P st.cells (sees "children") path (childSc O C own sc attrs lets kids) C.tmpl ks s ns zs →
        List.lookup "children" s.env = some .invalid ∧
        (∀ (n : Nat) (opt : Bool) (args : List (Rd V V)),
          (∀ st', mN O P (n + 1) s (.render "children" opt args) st' = .error (.js O.invalidDefault)) ∧
          ∀ σ, sN O P (n + 1) s (.render "children" opt args) σ = .error (.js O.invalidDefault)) ∧
        ∀ (j : Nat) (opt : Bool) (args : List (Rd V V)), ns[j]? ≠ some (.render "children" opt args)) := by
  refine ⟨fun sc' sattrs slets fb x hx hn => ?_, fun hc hh path s ns zs ha => ?_⟩
  · have := content_shown hr hx (by rw [hn]; exact hi.content)
    rwa [hn] at this
  · have hb : List.lookup "children" s.env = some .invalid := by
      rw [at_lookup ha]; exact children_bound hi hl hc hh own sc
    refine ⟨hb, fun n opt args => ⟨(render_throws hb n opt args).1, (render_throws hb n opt args).2.2⟩,
      fun j opt args hj => ?_⟩
    obtain ⟨z, -, e⟩ := shL_get (at_shows ha (h.shows hr).1) hj
    cases z with
    | fr _ => simp only [shN] at e
    | node id hd own ps =>
      simp only [shN, resolve, hb] at e
      obtain ⟨⟨_, e, -⟩, -⟩ := e
      cases e

/-! ## `$$slots` (sec-legacy-dollar-slots) -/

theorem snipNamed_mem {y : String} {s : List (Pat V) × List (Nd V)} : ∀ {kids : List (Nd V)},
    snipNamed y kids = some s → .snippet y s.1 s.2 ∈ kids
  | [], h => by simp [snipNamed] at h
  | k :: r, h => by
    cases k with
    | snippet z ps b =>
      simp only [snipNamed] at h
      split at h
      · rename_i e; subst e; cases h; exact .head _
      · exact .tail _ (snipNamed_mem h)
    | _ => simp only [snipNamed] at h; exact .tail _ (snipNamed_mem h)

theorem snipNamed_some {y : String} {ps : List (Pat V)} {b : List (Nd V)} : ∀ {kids : List (Nd V)},
    .snippet y ps b ∈ kids → ∃ s, snipNamed y kids = some s
  | k :: r, h => by
    cases k with
    | snippet z ps' b' =>
      simp only [snipNamed]
      split
      · exact ⟨_, rfl⟩
      · rename_i e
        exact snipNamed_some ((List.mem_cons.1 h).resolve_left fun h => by cases h; exact e rfl)
    | _ =>
      simp only [snipNamed]
      exact snipNamed_some ((List.mem_cons.1 h).resolve_left fun h => by cases h)

/-- **The content of a slot wins over a snippet block of its name** (sec-legacy-slots-interop): if the content for
    the slot `n` renders a node, the content fills the slot, whatever snippet blocks the component element has;
    without such content the snippet block does. -/
theorem content_wins (lets : List (Let V)) (kids : List (Nd V)) (env : List (String × Bd V)) (up : Up V) (n : String) :
    (present n kids = true → (Up.some lets kids env up).fill n =
      some (.content (if n = "default" then lets else []) (content n kids) env up)) ∧
    (present n kids = false → (Up.some lets kids env up).fill n =
      (snipFor n kids).map fun s => .snip s.1 s.2 env up) :=
  ⟨fun h => by simp only [Up.fill, h, ite_true], fun h => by simp only [Up.fill, h, Bool.false_eq_true, ite_false]⟩

/-- The names of the slot map are the slots that it fills. -/
theorem mem_keys {up : Up V} {n : String} : n ∈ up.keys ↔ (up.fill n).isSome = true := by
  cases up with
  | none => simp [Up.keys, Up.fill]
  | some l kids env up =>
    simp only [Up.keys, List.mem_filter, List.mem_map]
    refine ⟨(·.2), fun h => ⟨?_, h⟩⟩
    simp only [Up.fill] at h
    split at h
    · rename_i hp
      obtain ⟨k, hk, -⟩ := List.any_eq_true.1 hp
      simp only [content, List.mem_filter, beq_iff_eq] at hk
      refine ⟨k, hk.1, ?_⟩
      cases k <;> simp only [slotOf, Option.some.injEq, reduceCtorEq, and_false] at hk <;>
        simp [slotKey, slotOf, hk.2]
    · rw [Option.isSome_map] at h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
      unfold snipFor at hs
      split at hs
      · cases hs
      · rename_i hn
        refine ⟨_, snipNamed_mem hs, ?_⟩
        simp only [slotKey, snipName]
        by_cases hd : n = "default"
        · simp [hd]
        · simp [hd, hn]

theorem lookup_const {α : Type} {n : String} {v : α} : ∀ l : List String,
    (l.map (·, v)).lookup n = if n ∈ l then some v else none
  | [] => by simp
  | y :: l => by
    rw [List.map_cons, List.lookup_cons]
    by_cases h : n = y
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h]; simp only [lookup_const l, List.mem_cons, h, false_or]

/-- The properties of `$$slots`: `default` if the `children` prop was truthy, and every slot that the slot map
    fills; they have the value true, and every other name is `undefined`. -/
theorem slots_get (hO : O.Lawful) (kid : Bool) (up : Up V) (n : String) : O.get (slotsObj O kid up) n =
    if (n = "default" ∧ kid = true) ∨ (up.fill n).isSome = true then O.yes else O.undef := by
  simp only [Ops.get, slotsObj, hO.obj, lookup_const, List.mem_append, mem_keys]
  cases kid <;> simp <;> split <;> rfl

/-- Whether the `children` prop is truthy, for the values `σ` of the state cells: always when it is a snippet or
    the function that throws. -/
theorem kid_bound {σ : List V} {c : Nat} (hO : O.Lawful) {b : Bd V} (hb : propBd O attrs lets kids
    (parentEnv O sc attrs lets) sc.up "children" = b) (hv : ∀ v, b ≠ .val v) :
    kidOf O σ sc (.comp c attrs lets kids) = true := by
  have e : (eval O.toOps σ [("children", b.value)] (.read "children" .ret)).2 = .ok (O.ofSnip 0) := by
    cases b with
    | val v => exact absurd rfl (hv v)
    | _ => simp [eval, Rd.run, envLook, Bd.value, bndVal]
  simp only [kidOf]
  rw [show (compSc O sc attrs lets).1.env = parentEnv O sc attrs lets from rfl, hb, e]
  exact hO.snip 0

/-- With an attribute `children` and no snippet block with this name, the `children` prop is truthy when the value
    of the attribute is. -/
theorem kid_attr {σ : List V} {c : Nat} {v : AV V} (hn : (names attrs).Nodup) (ha : .named "children" v ∈ attrs)
    (hs : ∀ e, .spread e ∉ attrs) (hk : snipNamed "children" kids = none) :
    kidOf O σ sc (.comp c attrs lets kids) =
      match valOf O σ (vals (parentEnv O sc attrs lets)) (avRd O v) with
      | .ok w => O.truthy w
      | .error _ => false := by
  rw [← attrBd_value hn ha hs, ← propBd_attr (lets := lets) (up := sc.up) ha hk]
  simp only [kidOf, eval, Rd.run, envLook, ↓reduceIte]
  rcases bndVal O.toOps σ (propBd O attrs lets kids (compSc O sc attrs lets).1.env sc.up "children").value
    with ⟨t, w | w⟩ <;> rfl

theorem propOf_absent {σ : List V} {env : Env V} {q : String} (h : hasAttr q attrs = false)
    (hs : ∀ e, .spread e ∉ attrs) : valOf O σ env (propOf O q attrs.reverse) = .ok O.undef := by
  rw [← List.append_nil attrs.reverse, propOf_skip]
  · exact valOf_ret.2 rfl
  · intro z hz
    cases z with
    | spread e => exact absurd (List.mem_reverse.1 hz) (hs e)
    | named n v =>
      rintro rfl
      rw [hasAttr_mem (List.mem_reverse.1 hz)] at h; cases h

theorem passed_absent {q : String} : ∀ {l : List (Attr V)}, (∀ v, .named q v ∉ l) → passed q l = none
  | [], _ => rfl
  | .spread _ :: _, _ => rfl
  | .named n v :: r, h => by
    have : n ≠ q := by rintro rfl; exact h v (.head _)
    simp only [passed, ite_eq_right this]
    exact passed_absent fun v hv => h v (.tail _ hv)

/-- Without an attribute, a snippet block or content for it, the `children` prop is `undefined`. -/
theorem kid_none {σ : List V} {c : Nat} (hO : O.Lawful) (ha : hasAttr "children" attrs = false)
    (hs : ∀ e, .spread e ∉ attrs) (hk : snipNamed "children" kids = none) (hp : present "default" kids = false) :
    kidOf O σ sc (.comp c attrs lets kids) = false := by
  have hb : propBd O attrs lets kids (compSc O sc attrs lets).1.env sc.up "children" =
      .val (.thunk false (propOf O "children" attrs.reverse) (vals (compSc O sc attrs lets).1.env)) := by
    simp only [propBd, hk, hp, Bool.false_eq_true, and_false, ↓reduceIte, attrBd]
    rw [passed_absent fun v hv => by rw [hasAttr_mem (List.mem_reverse.1 hv)] at ha; cases ha]
    rfl
  have e := propOf_absent (O := O) (σ := σ) (env := vals (compSc O sc attrs lets).1.env) ha hs
  simp only [valOf] at e
  simp only [kidOf, hb, eval, Rd.run, envLook, ↓reduceIte, Bd.value, bndVal, Bool.false_eq_true]
  simp only [eval] at e
  rcases h : (propOf O "children" attrs.reverse).run
    (envLook O.toOps σ (vals (compSc O sc attrs lets).1.env)) with ⟨t, w | w⟩ <;> rw [h] at e <;> cases e
  exact hO.falsy

/-- The value of `$$slots` in every component instance of a reachable state, in its script and wherever its template
    does not declare the name: the object whose property `n` is true exactly if the slot map fills the slot `n`,
    or if `n` is `default` and the `children` prop was truthy (`own.kid`, `CompAt.shows`). -/
theorem slots_value (hO : O.Lawful) (hr : Reach O P props xs st)
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (h1 : "$$slots" ∉ hides C)
    (h2 : "$$slots" ∉ C.props) :
    ∃ v, Avail O P st.cells (childSc O C own sc attrs lets kids) C.tmpl ks "$$slots" (· = .ok v) ∧
      ∀ n, O.get v n = if (n = "default" ∧ own.kid = true) ∨
        ((received O sc attrs lets kids).fill n).isSome = true then O.yes else O.undef :=
  ⟨_, avail_of (h.shows hr).1 (child_slots h1 h2), slots_get hO _ _⟩

/-- What a new instance keeps was computed from the state at its creation: `kid` is whether the `children` prop is
    truthy then; and an update of the instance keeps it, so `$$slots` is computed once. -/
theorem created_kid {n : Nat} {s : Sc V} {nd : Nd V} {st st' : St V} {id : Nat} {hd : Hd V} {ps : List (In V)} :
    (mN O P n s nd st = .ok (.node id hd own ps, st') → own.kid = kidOf O st.cells s nd) ∧
    ∀ {z : In V}, uN O P n s nd (.node id hd own ps) st = .ok (z, st') →
      ∃ hd' ps', z = .node id hd' own ps' := by
  constructor
  · intro h
    cases n with
    | zero => simp only [mN] at h; cases h
    | succ n =>
      simp only [mN] at h
      obtain ⟨σ, -, h⟩ := E.bind_ok h
      obtain ⟨⟨hd', parts⟩, -, h⟩ := E.bind_ok h
      obtain ⟨⟨ps', st1⟩, -, h⟩ := E.bind_ok h
      cases E.pure_ok h; rfl
  · intro z h
    cases n with
    | zero => simp only [uN] at h; cases h
    | succ n =>
      simp only [uN] at h
      obtain ⟨⟨hd', parts⟩, -, h⟩ := E.bind_ok h
      split at h <;> obtain ⟨⟨ps', st1⟩, -, h⟩ := E.bind_ok h <;> cases E.pure_ok h <;>
        exact ⟨_, _, rfl⟩

/-- **legacy.slots-object.children-attribute.** A component element has an attribute `children`, and no snippet
    block with this name.
    * Whenever an instance of it is created (at the mount or in a flush) while the value of the attribute is
      truthy, `$$slots.default` is true in this instance, now and after every later update of it; if the value is
      falsy and the default slot has no content, it is `undefined`.
    * The attribute does not fill the default slot: without default slot content, every slot element of the
      default slot renders its fallback content, in every reachable state. -/
theorem children_attribute (hO : O.Lawful) {v : AV V} (hn : (names attrs).Nodup)
    (ha : .named "children" v ∈ attrs) (hs : ∀ e, .spread e ∉ attrs) (hk : snipNamed "children" kids = none) :
    (∀ (c n id : Nat) (hd : Hd V) (own : Own) (ps : List (In V)) (st st' : St V) (w : V),
      mN O P n sc (.comp c attrs lets kids) st = .ok (.node id hd own ps, st') →
      valOf O st.cells (vals (parentEnv O sc attrs lets)) (avRd O v) = .ok w →
      (O.truthy w = true → O.get (slotsObj O own.kid (received O sc attrs lets kids)) "default" = O.yes) ∧
      (O.truthy w = false → present "default" kids = false →
        O.get (slotsObj O own.kid (received O sc attrs lets kids)) "default" = O.undef) ∧
      ∀ (n' : Nat) (st1 st2 : St V) (z : In V),
        uN O P n' sc (.comp c attrs lets kids) (.node id hd own ps) st1 = .ok (z, st2) →
        ∃ hd' ps', z = .node id hd' own ps') ∧
    (present "default" kids = false → Reach O P props xs st →
      SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x → slotName sattrs = "default" →
      ∃ id own ws, x = .node id (.slot false) own [.fr ws] ∧ view x = viewL ws ∧
        shL O P st.cells (sc'.enter O slets) fb ws) := by
  have hf : snipFor "default" kids = none := by simp [snipFor, snipName, hk]
  refine ⟨fun c n id hd own ps st st' w h hw => ?_, fun hp hr h hd => ?_⟩
  · have hkid := created_kid.1 h
    rw [kid_attr hn ha hs hk, hw] at hkid
    simp only at hkid
    refine ⟨fun ht => ?_, fun ht hp => ?_, fun n' st1 st2 z hz => created_kid.2 hz⟩
    · rw [slots_get hO, hkid, ht]; simp
    · rw [slots_get hO, hkid, ht]; simp [received, Up.fill, hp, hf]
  · exact fallback_shown hr h (by rw [hd]; exact hp) (by rw [hd]; exact hf)

/-- **legacy.slots-object.children-attribute, in every reachable state.** When the value of the attribute is truthy
    whatever the state is, for example a snippet or a constant, `$$slots.default` is true in every instance of
    the component element that a run shows, wherever the template of the component reads `$$slots`. -/
theorem children_attribute_shown (hO : O.Lawful) (hr : Reach O P props xs st)
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (h1 : "$$slots" ∉ hides C)
    (h2 : "$$slots" ∉ C.props) {v : AV V} (hn : (names attrs).Nodup) (ha : .named "children" v ∈ attrs)
    (hs : ∀ e, .spread e ∉ attrs) (hk : snipNamed "children" kids = none)
    (ht : ∀ σ, ∃ w, valOf O σ (vals (parentEnv O sc attrs lets)) (avRd O v) = .ok w ∧ O.truthy w = true) :
    ∃ v, Avail O P st.cells (childSc O C own sc attrs lets kids) C.tmpl ks "$$slots" (· = .ok v) ∧
      O.get v "default" = O.yes := by
  obtain ⟨u, e1, e2⟩ := slots_value hO hr h h1 h2
  refine ⟨u, e1, ?_⟩
  obtain ⟨σ0, c, e⟩ := (h.shows hr).2
  obtain ⟨w, e3, e4⟩ := ht σ0
  rw [kid_attr hn ha hs hk, e3] at e
  simp only at e
  rw [e2, e, e4]; simp

/-- **legacy.slots-object.runes.** In every component instance of a reachable state, whatever the modes of the
    component (`C.runes`) and of the parent are, `$$slots` can be read wherever the template of the component does
    not declare the name, and it has the value true
    * for the name of each snippet block among the children of the component element (`default` for
      `children`), and
    * for `default` when there is default slot content, the implicit `children`;
    * without an attribute `children` and spread attributes, every name for which there is neither a snippet
      block nor content is `undefined`. -/
theorem slots_runes (hO : O.Lawful) (hr : Reach O P props xs st)
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (h1 : "$$slots" ∉ hides C)
    (h2 : "$$slots" ∉ C.props) :
    ∃ v, Avail O P st.cells (childSc O C own sc attrs lets kids) C.tmpl ks "$$slots" (· = .ok v) ∧
      (∀ y ps b, .snippet y ps b ∈ kids → y ≠ "default" →
        O.get v (if y = "children" then "default" else y) = O.yes) ∧
      (present "default" kids = true → O.get v "default" = O.yes) ∧
      (hasAttr "children" attrs = false → (∀ e, .spread e ∉ attrs) →
        ∀ n, present n kids = false → snipFor n kids = none → O.get v n = O.undef) := by
  obtain ⟨u, e1, e2⟩ := slots_value hO hr h h1 h2
  refine ⟨u, e1, fun y ps b hy hd => ?_, fun hp => ?_, fun ha hs n hp hsn => ?_⟩
  · obtain ⟨s, hsn⟩ := snipNamed_some hy
    have : snipFor (if y = "children" then "default" else y) kids = some s := by
      unfold snipFor snipName
      by_cases hc : y = "children"
      · simp [hc, ← hsn]
      · simp [hc, hd, hsn]
    rw [e2]
    refine ite_eq_left (.inr ?_)
    simp only [received, Up.fill, this]
    generalize present (if y = "children" then "default" else y) kids = c
    cases c <;> rfl
  · rw [e2]
    exact ite_eq_left (.inr (by simp [received, Up.fill, hp]))
  · rw [e2]
    refine ite_eq_right ?_
    rintro (⟨rfl, hk⟩ | hf)
    · obtain ⟨σ0, c, e⟩ := (h.shows hr).2
      have : snipNamed "children" kids = none := by simpa [snipFor, snipName] using hsn
      rw [kid_none hO ha hs this hp] at e
      rw [e] at hk; cases hk
    · simp [received, Up.fill, hp, hsn] at hf

/-! ## Slots filled by snippets (legacy.slot.interop-snippet) -/

/-- The scope of the body of the snippet block `(ps, b)`, rendered by a slot element: that of the parent, with the
    parameters, whose only argument is the slot props object of the slot element. -/
abbrev bodySc (O : Ops V) (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) (sc' : Sc V)
    (sattrs : List (Attr V)) (slets : List (Let V)) (ps : List (Pat V)) : Sc V :=
  snipSc O ps (parentEnv O sc attrs lets) sc.up [slotObj O sattrs] (slotEnv O sc' slets)

/-- **legacy.slot.interop-snippet.** Among the children of a component element there is a snippet block with the
    parameters `ps` and the body `b` for the slot `n` (`snipFor`: its name is `n`, or `children` for the default
    slot), and no other content for this slot. Wherever a slot element for `n` stands, in any reachable state:
    * it renders the body of the snippet, in the scope of the parent;
    * the first parameter gets the slot props object of the slot element: a name `props` is this object, whose
      property `k` is the slot prop `k`, for every `k`; a pattern takes its parts from it;
    * the first parameter has a value whenever the slot props object has one (`slotObj_total`: when the attributes
      of the slot element have values);
    * it is the only argument: every other parameter gets `undefined`;
    * every other name has the value that it has for the parent. -/
theorem interop_snippet (hO : O.Lawful) (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hp : present (slotName sattrs) kids = false) {ps : List (Pat V)} {b : List (Nd V)}
    (hs : snipFor (slotName sattrs) kids = some (ps, b)) (hd : (ps.flatMap Pat.names).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      shL O P st.cells (bodySc O sc attrs lets sc' sattrs slets ps) b ws ∧
      (∀ (i : Nat) (q : Pat V) (y : String), ps[i]? = some q → y ∈ q.names →
        Avail O P st.cells (bodySc O sc attrs lets sc' sattrs slets ps) b ws y fun r =>
          LetRead O st.cells q (if i = 0 then slotObj O sattrs else .ret O.undef) (slotEnv O sc' slets)
            (vals (parentEnv O sc attrs lets)) y r ∧
          (q = .id y → (i = 0 → ∀ u, r = .ok u →
              ∀ k, valOf O st.cells (slotEnv O sc' slets) (slotProp O sattrs k) = .ok (O.get u k)) ∧
            (i = 0 → (∃ v, valOf O st.cells (slotEnv O sc' slets) (slotObj O sattrs) = .ok v) → ∃ u, r = .ok u) ∧
            (i ≠ 0 → r = .ok O.undef))) ∧
      ∀ y, y ∉ ps.flatMap Pat.names → Avail O P st.cells (bodySc O sc attrs lets sc' sattrs slets ps) b ws y
        (· = look O st.cells (parentEnv O sc attrs lets) y) := by
  obtain ⟨id, own, ws, h1, h2⟩ := slot_element hr h
  have hf : (received O sc attrs lets kids).fill (slotName sattrs) =
      some (.snip ps b (parentEnv O sc attrs lets) sc.up) := by simp [received, Up.fill, hp, hs]
  rw [hf] at h2
  refine ⟨id, own, ws, h2.1, h1, h2.2, fun i q y hi hy => avail_of h2.2 ?_,
    fun y hy => avail_of h2.2 ?_⟩
  · unfold look
    simp only [bodySc, snipSc]
    rw [vals_append, vals_ofVals]
    have g := param_read (O := O) (σ := st.cells) (tag := slotEnv O sc' slets)
      (env := vals (parentEnv O sc attrs lets)) (args := [slotObj O sattrs])
      (rest := vals (parentEnv O sc attrs lets)) hy hi hd
    have e : ([slotObj O sattrs][i]?).getD (.ret O.undef) = if i = 0 then slotObj O sattrs else .ret O.undef := by
      cases i <;> simp
    rw [e] at g
    refine ⟨g, fun hq => ?_⟩
    subst hq
    refine ⟨fun h0 u hu k => ?_, fun h0 ⟨v, hv⟩ => g.2 ⟨v, by rw [ite_eq_left h0]; exact hv, trivial⟩, fun h0 => ?_⟩
    · have gv := gets_name (g.1 u hu)
      rw [ite_eq_left h0] at gv; exact slotObj_get hO gv k
    · obtain ⟨u, hu⟩ := g.2 ⟨O.undef, by rw [ite_eq_right h0]; exact valOf_ret.2 rfl, trivial⟩
      have gv := gets_name (g.1 u hu)
      rw [ite_eq_right h0] at gv; rw [hu, ← valOf_ret.1 gv]
  · simp only [bodySc, snipSc]
    exact look_skip (by rw [names_ofVals, bindParams_names]; exact hy)

/-- **legacy.slot.interop-snippet, attributes.** A snippet passed as an attribute does not fill a slot: whatever the
    attributes of the component element are, also `n={s}` with a snippet `s`, a slot element for `n` renders its
    fallback content when the children have neither a snippet block nor content for `n`. And the slot map is the
    same for all attributes. -/
theorem attribute_fills_nothing (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hp : present (slotName sattrs) kids = false) (hs : snipFor (slotName sattrs) kids = none) :
    (∃ id own ws, x = .node id (.slot false) own [.fr ws] ∧ view x = viewL ws ∧
      shL O P st.cells (sc'.enter O slets) fb ws) ∧
    ∀ attrs' : List (Attr V), (received O sc attrs' lets kids).fill (slotName sattrs) = none :=
  ⟨fallback_shown hr h hp hs, fun _ => by simp [received, Up.fill, hp, hs]⟩

/-! ## Slot content as the `children` snippet (legacy.slot.interop-children) -/

/-- **legacy.slot.interop-children.** A component element passes default slot content, without `let:` directives, an
    attribute `children` or a snippet block with this name. In every reachable state, for a component `C` with
    the prop `children`, in runes mode or not, and a parent in either mode, a render tag of `children`, optional
    or not and with any arguments, at any place of the template of `C` that does not declare the name again,
    shows the default slot content, in the scope of the parent. -/
theorem interop_children (hr : Reach O P props xs st)
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hi : Implicit attrs kids)
    (hl : usesLet lets kids = false) (hc : "children" ∈ C.props) (hh : "children" ∉ hides C)
    {path : List (Nat × Nat)} {s : Sc V} {ns : List (Nd V)} {zs : List (In V)}
    (ha : At O P st.cells (sees "children") path (childSc O C own sc attrs lets kids) C.tmpl ks s ns zs)
    {j : Nat} {opt : Bool} {args : List (Rd V V)} (hj : ns[j]? = some (.render "children" opt args)) :
    ∃ id own ws, zs[j]? = some (.node id .render own [.fr ws]) ∧
      view (.node id .render own [.fr ws]) = viewL ws ∧
      shL O P st.cells ⟨parentEnv O sc attrs lets, none, sc.up⟩ (content "default" kids) ws := by
  have hb : List.lookup "children" s.env =
      some (.snip [] (content "default" kids) (parentEnv O sc attrs lets) sc.up) := by
    rw [at_lookup ha, child_prop hh hc, propBd, hi.snippet]
    simp [hi.attr, hi.content, hl]
  obtain ⟨z, e1, e2⟩ := shL_get (at_shows ha (h.shows hr).1) hj
  cases z with
  | fr _ => simp only [shN] at e2
  | node id hd own ps =>
    simp only [shN, resolve, hb] at e2
    obtain ⟨⟨parts, h1, h2⟩, -⟩ := e2
    cases h1
    obtain ⟨ws, rfl, h4⟩ := one_part h2
    exact ⟨id, own, ws, e1, by simp [view, viewL, Hd.html], by simpa [snipSc, bindParams, ofVals] using h4⟩

/-- The same content fills the default slot, so a component can also render it with a slot element. -/
theorem interop_children_slot (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) (hi : Implicit attrs kids)
    (hn : slotName sattrs = "default") : ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧
      view x = viewL ws ∧ shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws := by
  have := content_shown hr h (by rw [hn]; exact hi.content)
  rwa [hn] at this

/-! ## The server -/

/-- The client result `r` of an instantiation and the server result `s` agree: the same document and the same
    state cells, or the same exception. -/
def Same {α : Type} (html : α → List Ht) : R V (α × St V) → R V (List Ht × List V) → Prop
  | .ok (x, st), .ok (h, σ) => h = html x ∧ σ = st.cells
  | .error e, .error e' => e = e'
  | _, _ => False

theorem server_same (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (st : St V),
      Same viewL (mL O P n sc ns st) (sL O P n sc ns st.cells)) ∧
    (∀ (sc : Sc V) (nd : Nd V) (st : St V), Same view (mN O P n sc nd st) (sN O P n sc nd st.cells)) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (st : St V),
      Same viewL (mPs O P n ps st) (sPs O P n ps st.cells)) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [mL, mN, mPs, sL, sN, sPs, Same]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns st => ?_, fun sc nd st => ?_, fun ps st => ?_⟩
    · cases ns with
      | nil => simp only [mL, sL, Same, viewL, and_self]
      | cons nd ns =>
        have h1 := i2 sc nd st
        simp only [mL, sL]
        rcases a : mN O P n sc nd st with e | ⟨x, st1⟩ <;> rcases b : sN O P n sc nd st.cells with e' | ⟨h, σ⟩ <;>
          rw [a, b] at h1 <;> simp only [Same] at h1
        · subst h1; exact rfl
        · obtain ⟨rfl, rfl⟩ := h1
          have h2 := i1 sc ns st1
          simp only [bind, Except.bind]
          rcases c : mL O P n sc ns st1 with e | ⟨xs, st2⟩ <;> rcases d : sL O P n sc ns st1.cells with e' | ⟨h, σ⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, rfl⟩
    · simp only [mN, sN]
      rcases runScript O P st.cells sc nd with e | σ
      · exact rfl
      · simp only [bind, Except.bind]
        rcases resolve O P σ (ownOf O P st.cells sc nd) sc nd with e | ⟨hd, parts⟩
        · exact rfl
        · have h2 := i3 parts ⟨σ, st.next + 1⟩
          simp only at h2 ⊢
          rcases c : mPs O P n parts ⟨σ, st.next + 1⟩ with e | ⟨xs, st2⟩ <;> rcases d : sPs O P n parts σ with e' | ⟨h, σ'⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨by simp only [view], rfl⟩
    · cases ps with
      | nil => simp only [mPs, sPs, Same, viewL, and_self]
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        have h1 := i1 sc ns st
        simp only [mPs, sPs]
        rcases a : mL O P n sc ns st with e | ⟨x, st1⟩ <;> rcases b : sL O P n sc ns st.cells with e' | ⟨h, σ⟩ <;>
          rw [a, b] at h1 <;> simp only [Same] at h1
        · subst h1; exact rfl
        · obtain ⟨rfl, rfl⟩ := h1
          have h2 := i3 ps st1
          simp only [bind, Except.bind]
          rcases c : mPs O P n ps st1 with e | ⟨xs, st2⟩ <;> rcases d : sPs O P n ps st1.cells with e' | ⟨h, σ⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨by simp only [viewL, view], rfl⟩

/-- **The server.** The server output of a program is the document that the client shows after the mount, or both
    throw the same exception: so the theorems about the mounted state, and `invalid_default_snippet`, hold for the
    server output too. -/
theorem server (props : List (Attr V)) (n : Nat) :
    Same viewL (mL O P n Sc.top (root props) ⟨[], 0⟩) (sL O P n Sc.top (root props) []) :=
  (server_same n).1 Sc.top (root props) ⟨[], 0⟩

end

end SvelteRender.Pkg91AnnexBLegacy12
