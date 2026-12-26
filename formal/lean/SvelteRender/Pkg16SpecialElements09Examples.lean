/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: the hypotheses of the theorems of
  `Pkg16SpecialElements09Attrs.lean`, `Pkg16SpecialElements09Steps.lean` and `Pkg16SpecialElements09Reqs.lean` can
  be satisfied, with the oracles of the subcommand `svelte-element` (`Cmd.world`).
-/
import SvelteRender.Pkg16SpecialElements09Command
import SvelteRender.Pkg16SpecialElements09Reqs

namespace SvelteRender.Pkg16SpecialElements09.Examples

open SvelteCore SvelteRender.Tiny SvelteRender.Pkg16SpecialElements09.Cmd

/-- Development mode, with a custom element `my-el` that has the property `data`. -/
def w : World TV := world true [("my-el", ["data"])]

theorem strictEq_eq {a b : TV} (h : strictEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [strictEq]

/-- The oracles of the subcommand satisfy `Laws`. -/
theorem laws (dev : Bool) (customs : List (String × List String)) : Laws (world dev customs) where
  lawful := ⟨fun _ _ h => strictEq_eq h, rfl, rfl, rfl, fun a h => by
    show (typeOf a == .undefined || typeOf a == .null) = true
    rw [show (typeOf a == .undefined) = true from h]; rfl⟩
  str_isStr _ := rfl
  str_nullish _ := rfl
  str_isFn _ := rfl
  str_text s := by show Except.ok (toStr (.str s)) = _; rw [toStr]
  str_nullishC _ := rfl
  str_class s := by
    show Except.ok (if toStr (.str s) = "" then none else some (toStr (.str s))) = _
    rw [toStr]

/-- Undefined is not a function. -/
theorem undef_notFn (dev : Bool) (customs : List (String × List String)) :
    (world dev customs).O.isFn (world dev customs).O.undef = false := rfl

/-- An expression. -/
def ex (s : String) : Js := ⟨.expression, ⟨0, 0⟩, s⟩

/-- `title="a" data="d" class={c} use:f bind:this={r} in:g in:g|global`. -/
def items : List Item :=
  [.tag (.attr "title" (.text "a")), .tag (.attr "data" (.text "d")), .tag (.classAttr (.expr (ex "c")) true),
   .use (ex "f") none, .bindThis "r", .intro (ex "g") false, .intro (ex "g") true]

/-- The content `{c}`. -/
def kids : List Node := [.text [.expr (ex "c")]]

/-- The `<svelte:element this={t}>` with them. -/
def dynE : Node := .dyn .html (ex "t") items kids

/-- It is in an `<main>`, after a text. -/
def tree : List Node := [.el .html "main" [] [.text [.text "x"], dynE]]

/-- The scope with the value `t` of the tag. -/
def scope (t : TV) : Scope TV :=
  [("t", .val t), ("c", .val (.str "k")), ("f", .val (.intr "f")), ("g", .val (.intr "g"))]

theorem lower {s : String} (h : s.toList.map Char.toLower = s.toList) : s.toLower = s := by
  rw [← String.toList_inj, String.toLower, String.toList_map, h]

theorem facts_div : madeFacts w .html "div" = w.facts .html "div" := by
  show w.facts .html ("div".toLower) = _
  rw [lower (by decide)]

theorem facts_my : madeFacts w .html "my-el" = w.facts .html "my-el" := by
  show w.facts .html ("my-el".toLower) = _
  rw [lower (by decide)]

theorem not_on {k : String} (h : ¬ "on".toList <+: k.toList) : Unify.Spread.evKey k = false :=
  String.startsWith_string_eq_false_iff.mpr h

/-- `Agree` holds for the start tag on a `div`. -/
theorem agree : Agree w (madeFacts w .html "div") items where
  named := ⟨by decide, by decide⟩
  items := by
    have plain : ∀ k s, k = "title" ∨ k = "data" → Plain w (madeFacts w .html "div") k (.text s) := by
      intro k s hk
      rw [facts_div]
      refine ⟨fun h => (by cases h), fun _ _ h => (by cases h; rfl), ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, fun h => (by cases h)⟩ <;>
        rcases hk with rfl | rfl <;>
        first | decide | exact lower (by decide) | exact fun h => absurd h (by decide) | exact String.startsWith_string_eq_false_iff.mpr (by decide)
    intro i hi
    simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain _ _ (.inl rfl)
    · exact plain _ _ (.inr rfl)
    · exact ⟨fun h => (by cases h), fun _ _ => rfl⟩
    all_goals trivial

/-- `Agree` holds for the start tag on the custom element, too. -/
theorem agree_custom : Agree w (madeFacts w .html "my-el") items where
  named := ⟨by decide, by decide⟩
  items := by
    have plain : ∀ k s, k = "title" ∨ k = "data" → Plain w (madeFacts w .html "my-el") k (.text s) := by
      intro k s hk
      rw [facts_my]
      refine ⟨fun h => (by cases h), fun _ _ h => (by cases h; rfl), rfl, ?_, ?_, ⟨?_, ?_⟩, ?_, fun _ h => (by cases h),
        fun _ _ _ h => (by cases h; rfl)⟩ <;>
        rcases hk with rfl | rfl <;>
        first | decide | exact String.startsWith_string_eq_false_iff.mpr (by decide)
    intro i hi
    simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain _ _ (.inl rfl)
    · exact plain _ _ (.inr rfl)
    · exact ⟨fun h => (by cases h), fun _ _ => rfl⟩
    all_goals trivial

/-- `disabled={true}` on a `button`: a property attribute whose value is a Boolean is `Plain`. -/
theorem plain_disabled : Plain w (madeFacts w .html "button") "disabled" (.expr (ex "true")) := by
  have hf : madeFacts w .html "button" = w.facts .html "button" := by
    show w.facts .html ("button".toLower) = _
    rw [lower (by decide)]
  have hv : ∀ sc v, attrValue w.C sc (.expr (ex "true")) = .ok v → v = .bool true := fun sc v h => by
    have h' : attrValue w.C sc (.expr (ex "true")) = .ok (.bool true) := rfl
    rw [h'] at h; cases h; rfl
  rw [hf]
  refine ⟨fun h => (by cases h), fun _ _ h => (by rw [hv _ _ h]; rfl), lower (by decide), by decide, ?_, ⟨?_, ?_⟩, by decide,
    fun _ _ => ⟨by decide, fun _ _ h => (by rw [hv _ _ h]; exact ⟨rfl, rfl⟩)⟩, fun h => (by cases h)⟩ <;>
    first | decide | exact String.startsWith_string_eq_false_iff.mpr (by decide)

example : w.isProp "disabled" = true := by decide

/-- `Generic` holds for `data="d"`, on the custom element, where it is a property, and on a `div`. -/
theorem generic (t : String) (h : t = "my-el" ∨ t = "div") : Generic w (madeFacts w .html t) "data" (.text "d") := by
  rcases h with rfl | rfl <;> simp only [facts_div, facts_my] <;>
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, fun _ _ h => (by cases h; rfl)⟩ <;>
    first | decide | exact lower (by decide) | exact String.startsWith_string_eq_false_iff.mpr (by decide)

example : (madeFacts w .html "my-el").custom = true ∧ (madeFacts w .html "my-el").hasSetter "data" = true ∧
    (madeFacts w .html "div").hasSetter "data" = false := by rw [facts_my, facts_div]; decide

/-- `Custom` holds for the start tag on the custom element. -/
theorem custom : Custom (madeFacts w .html "my-el") items := by
  rw [facts_my]; exact ⟨by decide, by decide, by decide, fun _ _ => rfl⟩

/-- The page after a mount with the tag `div` and the updates. -/
def page (ts : List TV) : Page TV := run w tree true (scope (.str "div")) (ts.map fun t => .update (scope t))

/-- A page whose `<main>` contains the instance `i` of the `<svelte:element>`. -/
def Has (p : Page TV) (q : Inst TV → Prop) : Prop :=
  ∃ e x i, p.inst = some [.el e [x, i]] ∧ q i

/-- The tag of the element that the `<svelte:element>` in the `<main>` shows (`none`: it shows nothing). -/
def shows (p : Page TV) : Option (Option String) :=
  match p.inst with
  | some [.el _ [_, .on t _ _]] => some (some t)
  | some [.el _ [_, .off]] => some none
  | _ => none

theorem has_on {p : Page TV} {t : String} (h : shows p = some (some t)) : Has p fun i => ∃ e ks, i = .on t e ks := by
  unfold shows at h
  split at h
  · rename_i hi; cases h; exact ⟨_, _, _, hi, _, _, rfl⟩
  · cases h
  · cases h

theorem has_none {p : Page TV} (h : shows p = some none) : Has p fun i => i = .off := by
  unfold shows at h
  split at h
  · cases h
  · rename_i hi; exact ⟨_, _, _, hi, rfl⟩
  · cases h

/-- A String is a String. -/
theorem str (s : String) : w.C.string? (.str s) = some s := by
  have h : toStr (.str s) = s := by rw [toStr]
  exact congrArg some h

/-- The oracles with equations for Strings that the kernel computes. -/
def quick : World TV :=
  { w with C := { w.C with
      string? := fun v => match v with | .str s => some s | v => w.C.string? v
      text := fun v => match v with | .str s => .ok s | v => w.C.text v
      classOf := fun b v => match b, v with
        | true, .str s => .ok (if s = "" then none else some s)
        | b, v => w.C.classOf b v } }

theorem quick_eq : w = quick := by
  have h1 : (fun v => match v with | .str s => some s | v => w.C.string? v) = w.C.string? := by
    funext v; split
    · exact (str _).symm
    · rfl
  have h2 : (fun v => match v with | .str s => .ok s | v => w.C.text v) = w.C.text := by
    funext v; split
    · exact ((laws _ _).str_text _).symm
    · rfl
  have h3 : (fun b v => match b, v with
      | true, .str s => .ok (if s = "" then none else some s)
      | b, v => w.C.classOf b v) = w.C.classOf := by
    funext b v; split
    · exact ((laws _ _).str_class _).symm
    · rfl
  unfold quick
  rw [h1, h2, h3]

theorem has_mount : Has (page []) fun i => ∃ e ks, i = .on "div" e ks := has_on (by unfold page; rw [quick_eq]; decide +kernel)
theorem has_change : Has (page [.str "p"]) fun i => ∃ e ks, i = .on "p" e ks := has_on (by unfold page; rw [quick_eq]; decide +kernel)
theorem has_custom : Has (page [.str "my-el"]) fun i => ∃ e ks, i = .on "my-el" e ks := has_on (by unfold page; rw [quick_eq]; decide +kernel)
theorem has_off : Has (page [.null]) fun i => i = .off := has_none (by unfold page; rw [quick_eq]; decide +kernel)
theorem has_again : Has (page [.null, .str "p"]) fun i => ∃ e ks, i = .on "p" e ks := has_on (by unfold page; rw [quick_eq]; decide +kernel)

/-- The place of the `<svelte:element>`. -/
theorem live {e : Elem TV} {x i : Inst TV} (sc : Scope TV) : Live sc tree [.el e [x, i]] sc dynE i :=
  .el (.tail .head)

theorem both {e e' : Elem TV} {x x' i i' : Inst TV} (sc : Scope TV) :
    Both sc tree [.el e [x, i]] [.el e' [x', i']] sc dynE i i' := .el (.tail .head)

/-- `r` is bound by one directive. -/
example : cntL "r" tree = 1 := by decide

theorem reach (ts : List TV) : Reach w tree (page ts) := ⟨_, _, _, rfl⟩

/-- `create` on the page after the mount. -/
example : ∃ e x e' ks, (page []).inst = some [.el e [x, .on "div" e' ks]] ∧ e'.tag = "div".toLower ∧
    OkN w (scope (.str "div")) (.el .html "div".toLower items kids) (.el e' ks) := by
  obtain ⟨e, x, i, hi, _⟩ := has_mount
  obtain ⟨e', ks, rfl, h1, _, h2⟩ := create (ops := []) hi (live _) (v := .str "div") (t' := "div") rfl rfl (str _)
  exact ⟨e, x, e', ks, hi, h1, h2 (laws _ _) agree⟩

/-- `custom_element_props` on the page after an update to the custom element, and after the mount of a `div`. -/
example : ∃ e x e' ks, (page [.str "my-el"]).inst = some [.el e [x, .on "my-el" e' ks]] ∧
    e'.els.attrs "data" = none ∧ (e'.els.props "data").getD .undef = .str "d" := by
  obtain ⟨e, x, i, hi, e', ks, rfl⟩ := has_custom
  obtain ⟨v, h1, h2, _⟩ := custom_element_props (ops := [.update (scope (.str "my-el"))]) (W := w) (laws _ _) rfl hi (live _)
    agree.named (fun _ => custom) (by rw [facts_my]; exact fun _ _ => rfl) (k := "data") (a := .text "d") (by simp [items]) (generic _ (.inl rfl))
  cases h1
  have := h2 (by rw [facts_my]; decide) (by rw [facts_my]; decide)
  exact ⟨e, x, e', ks, hi, this.2, this.1⟩

/-- `tag_change`, `bind_this_current`, `bind_this_replaced` and `replaced_no_intro`: from `div` to `p`. -/
example : ∃ x y, x ≠ y ∧ (page []).refs "r" = .node x ∧ (page [.str "p"]).refs "r" = .node y ∧
    ∃ new, (page [.str "p"]).log = (page []).log ++ new ∧ ∀ f, .intro y f ∉ new := by
  obtain ⟨e, x, i, hi, e1, ks1, rfl⟩ := has_mount
  obtain ⟨e', x', i', hi', _⟩ := has_change
  have hr := bind_this_current (ops := []) (x := "r") (by decide) (fun _ h => by cases h) hi (by simp [items])
    (live (scope (.str "div")))
  obtain ⟨e2, ks2, rfl, hne, h2⟩ := bind_this_replaced (reach []) hi hi' (by decide) (by simp [items]) (both _) hr
    (v := .str "p") (t' := "p") rfl rfl (str _) (by decide)
  obtain ⟨new, h3, h4⟩ := replaced_no_intro (reach []) hi hi' (both _) (v := .str "p") (t' := "p") rfl rfl (str _) (by decide)
  exact ⟨e1.id, e2.id, hne.symm, hr, h2, new, h3, h4 _ (List.mem_cons_self ..)⟩

/-- `bind_this_null`: from `div` to null. -/
example : (page [.null]).refs "r" = .null := by
  obtain ⟨e, x, i, hi, e1, ks1, rfl⟩ := has_mount
  obtain ⟨e', x', i', hi', _⟩ := has_off
  have hr := bind_this_current (ops := []) (x := "r") (by decide) (fun _ h => by cases h) hi (by simp [items])
    (live (scope (.str "div")))
  exact (bind_this_null (reach []) hi hi' (by decide) (by simp [items]) (both _) hr (v := .null) rfl rfl).2

/-- `shown_intro`: from null to `p` the two intros run. -/
example : ∃ e ks new, (page [.null, .str "p"]).log = (page [.null]).log ++ new ∧
    (∃ e0 x, (page [.null, .str "p"]).inst = some [.el e0 [x, .on "p" e ks]]) ∧ .intro e.id (.intr "g") ∈ new := by
  obtain ⟨e, x, i, hi, rfl⟩ := has_off
  obtain ⟨e', x', i', hi', _⟩ := has_again
  obtain ⟨e2, ks2, new, rfl, h1, h2⟩ := shown_intro (reach [.null]) hi hi' (both _) (v := .str "p") (t' := "p") rfl rfl (str _)
  obtain ⟨v, hv, h3⟩ := h2 (ex "g") false (by simp [items])
  cases hv
  exact ⟨e2, ks2, new, h1, ⟨e', x', hi'⟩, h3⟩

/-- An invalid name, in a boundary whose failed snippet has the parameter `err`: the hypotheses of `invalid_name`,
    `invalid_name_mount` and `invalid_name_boundary`. -/
example : w.C.eval (scope (.str "a b")) (ex "t") = .ok (.str "a b") ∧ w.valid "a b" = false ∧ w.valid "div" = true ∧
    SvelteSSR.isVoid "a b".toList = false := ⟨rfl, by decide, by decide, by decide⟩

/-- An expression that throws the exception of the DOM, for the hypothesis `hf` of `invalid_name_mount`: such an
    expression exists for the oracles that are those of the subcommand except for the name `boom`. -/
def w' : World TV :=
  { w with C := { w.C with eval := fun sc e => if e.text = "boom" then .error (.js (w.domErr "a b")) else w.C.eval sc e } }

example : w'.C.eval (scope (.str "a b")) (ex "boom") = .error (.js (w'.domErr "a b")) ∧
    w'.C.eval (scope (.str "a b")) (ex "t") = .ok (.str "a b") ∧ w'.valid "a b" = false := ⟨rfl, rfl, by decide⟩

/-- `invalid_name_flush`: from the page with a `div` in the `<main>`, an update with the tag `a b` gets to the
    `<svelte:element>`, and the flush throws the exception of the DOM. -/
example : (page [.str "a b"]).err = some (.js (w.domErr "a b")) ∧ (page [.str "a b"]).inst = none := by
  obtain ⟨e, x, i, hi, e1, ks1, rfl⟩ := has_mount
  obtain ⟨r, m, l, hr⟩ : ∃ r m l, elemStep w updCx (scope (.str "a b")) .html "main" []
      (some (e, [x, .on "div" e1 ks1])) (page []).next = ⟨.ok r, m, l⟩ := ⟨_, _, _, rfl⟩
  exact invalid_name_flush (p := page []) hi (.el hr (.tail (i := .text "x") (m := m) (l := []) rfl .head)) (v := .str "a b") rfl rfl (str _) rfl (by decide)

/-- `SilentL`: the text in the `<svelte:element>` warns of nothing, so that `void_warning_once` applies to it. -/
example : SilentL w kids := by simp [kids, SilentL, SilentN]

/-- A value that is truthy and not a String: the hypotheses of `invalid_this`, `invalid_this_mount` and
    `invalid_this_server`. -/
example : w.dev = true ∧ w.C.eval (scope (.num 1)) (ex "t") = .ok (.num 1) ∧ w.C.truthy (.num 1) = true ∧
    w.C.string? (.num 1) = none := ⟨rfl, rfl, rfl, rfl⟩

/-- `void_warning_mount`: a mount that shows a `br` with content. -/
example : .warn "dynamic_void_element_content" ∈ (mount w tree false (scope (.str "br"))).log := by
  have : Has (mount w tree false (scope (.str "br"))) fun i => ∃ e ks, i = .on "br" e ks := has_on (by rw [quick_eq]; decide +kernel)
  obtain ⟨e, x, i, hi, e', ks, rfl⟩ := this
  exact void_warning_mount hi (live _) rfl (by decide) (by decide)

/-- `block_like`: an update from null, next to an `#if` block that begins to show its content. -/
example : (match stepN w updCx (scope (.str "div")) (.ifb (ex "t") [.el .html "div" items kids])
    (some (.ifb false [])) 5 with | ⟨.ok _, _, _⟩ => true | _ => false) = true := by rw [quick_eq]; decide +kernel

/-- The hypotheses `Laws` and `hp : W.dev = false` of `no_warnings`. -/
example : (world false []).dev = false := rfl

end SvelteRender.Pkg16SpecialElements09.Examples
