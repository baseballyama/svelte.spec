/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the requirements of `let:` directives at run time
  (sec-let-directive-runtime), in every state that a run reaches (`Reach`), so after every flush.

  `SlotAt` is a slot element anywhere in the template of a component, with its instance, and the component element
  that the component is rendered by. `Avail` says that a name is available in a fragment, at every depth, and
  which value it has.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Places

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envLook bndVal)

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- The directives of a component element that apply to the content of its slot `n`: those of an element without a
    `slot` attribute, for the default slot (sec-let-directive-scoping). -/
def slotLets (attrs : List (Attr V)) (lets : List (Let V)) (n : String) : List (Let V) :=
  if n = "default" ∧ textAttr "slot" attrs = none then lets else []

/-- The scope of the content of a slot: that of the parent, with the bindings of the directives, which read the
    slot props of the slot element `sattrs` in its scope. -/
def slotSc (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) (sc' : Sc V) (sattrs : List (Attr V))
    (slets : List (Let V)) : Sc V :=
  contentSc O (slotLets attrs lets (slotName sattrs)) (parentEnv O sc attrs lets) sc.up sattrs
    (slotEnv O sc' slets)

variable {O P} {props : List (Attr V)} {xs : List (In V)} {st : St V} {sc sc' : Sc V}
  {attrs sattrs : List (Attr V)} {lets slets : List (Let V)} {kids fb : List (Nd V)} {x : In V}

/-- A slot element whose slot has content shows it, in the scope `slotSc`. -/
theorem content_shown (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hp : present (slotName sattrs) kids = true) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content (slotName sattrs) kids) ws := by
  obtain ⟨id, own, ws, h1, h2⟩ := slot_element hr h
  have hf : (received O sc attrs lets kids).fill (slotName sattrs) =
      some (.content (slotLets attrs lets (slotName sattrs)) (content (slotName sattrs) kids)
        (parentEnv O sc attrs lets) sc.up) := by
    have e : (compSc O sc attrs lets).2 = if textAttr "slot" attrs = none then lets else [] := by
      unfold compSc; cases textAttr "slot" attrs <;> simp
    simp only [received, Up.fill, hp, ↓reduceIte, slotLets, e]
    by_cases hn : slotName sattrs = "default" <;> simp [hn]
  rw [hf] at h2
  exact ⟨id, own, ws, h2.1, h1, h2.2⟩

/-- A slot element whose slot has no content and no snippet block shows its fallback content, in its own
    scope. The attributes of the component element play no part. -/
theorem fallback_shown (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hp : present (slotName sattrs) kids = false) (hs : snipFor (slotName sattrs) kids = none) :
    ∃ id own ws, x = .node id (.slot false) own [.fr ws] ∧ view x = viewL ws ∧
      shL O P st.cells (sc'.enter O slets) fb ws := by
  obtain ⟨id, own, ws, h1, h2⟩ := slot_element hr h
  have hf : (received O sc attrs lets kids).fill (slotName sattrs) = none := by
    simp [received, Up.fill, hp, hs]
  rw [hf] at h2
  exact ⟨id, own, ws, h2.1, h1, h2.2⟩

/-! ## `let:` on a component element -/

theorem let_read {σ : List V} {senv env : Env V} {n : String} {p : Pat V} {y : String}
    {l : List (Let V)} {rest : Sco V} (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    LetRead O σ p (slotProp O sattrs n) senv env y
      (look O σ (ofVals (bindLets O (some (sattrs, senv)) env l) ++ rest) y) := by
  unfold look
  rw [vals_append, vals_ofVals, bindLets_look hy _ hl hd]
  exact select_read hy

/-- **legacy.let.destructure.** A component element without a `slot` attribute has a directive `let:n={p}` with
    any pattern. Wherever a slot element of its default slot renders the default slot content, every name of the
    pattern is available in this content, at any depth, and has the value that destructuring the present value of
    the slot prop `n` with the pattern gives it, default values included (`LetRead`); an expression tag of the
    name shows this value. A default value can read the names before it in the pattern. -/
theorem let_destructure (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    {n y : String} {p : Pat V} (hl : (n, p) ∈ lets) (hy : y ∈ p.names) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets) (vals (parentEnv O sc attrs lets)) y) := by
  obtain ⟨id, own, ws, h1, h2, h3⟩ := content_shown hr h (hn ▸ hp)
  have e : slotLets attrs lets (slotName sattrs) = lets := ite_eq_left ⟨hn, hs⟩
  refine ⟨id, own, ws, h1, h2, ?_⟩
  rw [hn] at h3
  refine avail_of h3 ?_
  simp only [slotSc, contentSc, e]
  exact let_read hl hy hd

/-- **legacy.let.rename.** For `let:n={y}`, the local name `y` is available in the default slot content and has
    the present value of the slot prop `n` of the slot element that renders the content, evaluated in the scope
    of the slot element. -/
theorem let_rename (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    {n y : String} (hl : (n, .id y) ∈ lets) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws y
        (· = valOf O st.cells (slotEnv O sc' slets) (slotProp O sattrs n)) := by
  obtain ⟨id, own, ws, h1, h2, h3⟩ := content_shown hr h (hn ▸ hp)
  have e : slotLets attrs lets (slotName sattrs) = lets := ite_eq_left ⟨hn, hs⟩
  refine ⟨id, own, ws, h1, h2, ?_⟩
  rw [hn] at h3
  refine avail_of h3 ?_
  simp only [slotSc, contentSc, e]
  exact let_value_name hl hd

/-- **legacy.let.default.** For `let:n`, whose pattern is the name `n`, the slot prop `n` is available in the
    default slot content as `n`; and a name that no directive declares keeps the value that it has for the
    parent. -/
theorem let_default (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hs : textAttr "slot" attrs = none) (hn : slotName sattrs = "default") (hp : present "default" kids = true)
    {n : String} (hl : (n, .id n) ∈ lets) (hd : (declared lets).Nodup) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws n
        (· = valOf O st.cells (slotEnv O sc' slets) (slotProp O sattrs n)) ∧
      ∀ z, z ∉ declared lets → Avail O P st.cells (slotSc O sc attrs lets sc' sattrs slets)
        (content "default" kids) ws z (· = look O st.cells (parentEnv O sc attrs lets) z) := by
  obtain ⟨id, own, ws, h1, h2, h3⟩ := content_shown hr h (hn ▸ hp)
  have e : slotLets attrs lets (slotName sattrs) = lets := ite_eq_left ⟨hn, hs⟩
  refine ⟨id, own, ws, h1, h2, ?_⟩
  rw [hn] at h3
  refine ⟨avail_of h3 ?_, fun z hz => avail_of h3 ?_⟩
  · simp only [slotSc, contentSc, e]
    exact let_value_name hl hd
  · simp only [slotSc, contentSc, e]
    exact let_other hz

/-- The names of the scope around a component element are those of its children too, unless its own directives
    declare them: a name that is available where the component element stands is available, with this value,
    where its content is written. (With this, the statements above reach the content of component elements inside
    the slot content.) -/
theorem nested_look {σ : List V} {s : Sc V} {a : List (Attr V)} {l : List (Let V)} {y : String}
    (hy : y ∉ declared l) : look O σ (parentEnv O s a l) y = look O σ s.env y ∧
      ∀ (s' : Sc V) (sa : List (Attr V)) (sl : List (Let V)),
        look O σ (slotSc O s a l s' sa sl).env y = look O σ s.env y := by
  have h1 : look O σ (parentEnv O s a l) y = look O σ s.env y := by
    simp only [parentEnv, compSc]
    split
    · exact let_other hy
    · exact let_other (by simp [declared])
  refine ⟨h1, fun s' sa sl => ?_⟩
  rw [← h1]
  simp only [slotSc, contentSc]
  refine let_other fun h => hy ?_
  unfold slotLets at h
  split at h
  · exact h
  · simp [declared] at h

/-! ## `let:` on a child with a `slot` attribute -/

/-- The attributes and the `let:` directives of a node that can have a `slot` attribute. -/
def startOf : Nd V → Option (List (Attr V) × List (Let V))
  | .el _ a l _ _ | .comp _ a l _ | .slot a l _ | .frag a l _ => some (a, l)
  | _ => none

/-- The scope of the attributes and of the content of a child `k` with the directives `l` in slot content. -/
abbrev kidSc (O : Ops V) (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) (sc' : Sc V)
    (sattrs : List (Attr V)) (slets l : List (Let V)) : Sc V := (slotSc O sc attrs lets sc' sattrs slets).enter O l

variable {k : Nd V} {a : List (Attr V)} {l : List (Let V)} {m n y : String} {p : Pat V}

/-- **legacy.let.named-slot.** A child `k` of a component element (an element, a `svelte:fragment`, a slot element
    or a component element) has a text attribute `slot="m"` and a directive `let:n={p}`. Every slot element for
    `m` (`m` can be `default`) shows an instance of `k`, and in the scope of the attributes and of the content of
    `k` the names of the pattern read the slot prop `n` of this slot element. -/
theorem let_named_slot (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) (hk : k ∈ kids)
    (ht : startOf k = some (a, l)) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m)
    (hv : renders k = true) (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    (∃ (id : Nat) (own : Own) (ws : List (In V)) (j : Nat) (z : In V),
      x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      (content m kids)[j]? = some k ∧ ws[j]? = some z ∧
      shN O P st.cells (slotSc O sc attrs lets sc' sattrs slets) k z) ∧
    LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
      (vals (slotSc O sc attrs lets sc' sattrs slets).env) y
      (look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) := by
  have ho : slotOf k = some m := by
    cases k <;> simp only [startOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ht <;>
      obtain ⟨rfl, rfl⟩ := ht <;> simp [slotOf, hs]
  have hc : k ∈ content m kids := by simp [content, List.mem_filter, hk, ho]
  refine ⟨?_, let_read hl hy hd⟩
  obtain ⟨id, own, ws, h1, h2, h3⟩ := content_shown hr h
    (by rw [hm]; exact List.any_eq_true.2 ⟨k, hc, hv⟩)
  rw [hm] at h3
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  obtain ⟨z, e1, e2⟩ := shL_get h3 hj
  exact ⟨id, own, ws, j, z, h1, h2, hj, e1, e2⟩

/-- An instance of a regular element: one element, with the attributes and the content. -/
theorem el_shown {σ : List V} {s : Sc V} {tag : String} {a : List (Attr V)} {l : List (Let V)}
    {acts : List (String × Rd V V)} {k : List (Nd V)} {y : In V} (h : shN O P σ s (.el tag a l acts k) y) :
    ∃ as ks, view y = [.el tag as (viewL ks)] ∧ evAttrs O σ (vals (s.enter O l).env) a = .ok as ∧
      shL O P σ (s.enter O l) k ks := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨⟨parts, h1, h2⟩, -⟩ := h
    obtain ⟨as, h3, h1⟩ := E.bind_ok h1
    cases E.pure_ok h1
    obtain ⟨ks, rfl, h4⟩ := one_part h2
    exact ⟨as, ks, by simp [view, viewL, Hd.html], h3, h4⟩

/-- An instance of a `svelte:fragment`: only the content. -/
theorem frag_shown {σ : List V} {s : Sc V} {a : List (Attr V)} {l : List (Let V)} {k : List (Nd V)} {y : In V}
    (h : shN O P σ s (.frag a l k) y) : ∃ ks, view y = viewL ks ∧ shL O P σ (s.enter O l) k ks := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨⟨parts, h1, h2⟩, -⟩ := h
    cases h1
    obtain ⟨ks, rfl, h4⟩ := one_part h2
    exact ⟨ks, by simp [view, viewL, Hd.html], h4⟩

/-- **legacy.let.named-slot, elements.** For an element `k`: the document has the element at the place of the slot
    element, its attributes are evaluated in the scope with the names of the pattern, and these are available in
    its content. -/
theorem let_named_element (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {tag : String}
    {acts : List (String × Rd V V)} {kk : List (Nd V)} (hk : .el tag a l acts kk ∈ kids)
    (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m) (hl : (n, p) ∈ l) (hy : y ∈ p.names)
    (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j : Nat) (z : In V) (as : List (String × String)) (ks : List (In V)),
      view x = viewL ws ∧ ws[j]? = some z ∧ view z = [.el tag as (viewL ks)] ∧
      evAttrs O st.cells (vals (kidSc O sc attrs lets sc' sattrs slets l).env) a = .ok as ∧
      LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
        (vals (slotSc O sc attrs lets sc' sattrs slets).env) y
        (look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) ∧
      Avail O P st.cells (kidSc O sc attrs lets sc' sattrs slets l) kk ks y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
          (vals (slotSc O sc attrs lets sc' sattrs slets).env) y) := by
  obtain ⟨⟨id, own, ws, j, z, -, h2, -, h3, h4⟩, h5⟩ := let_named_slot hr h hk rfl hs hm rfl hl hy hd
  obtain ⟨as, ks, e1, e2, e3⟩ := el_shown h4
  exact ⟨ws, j, z, as, ks, h2, h3, e1, e2, h5, avail_of e3 h5⟩

/-- **legacy.let.named-slot, svelte:fragment.** The same for the content of a `svelte:fragment`. -/
theorem let_named_fragment (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {kk : List (Nd V)}
    (hk : .frag a l kk ∈ kids) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m)
    (hv : kk.any solid = true) (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j : Nat) (z : In V) (ks : List (In V)),
      view x = viewL ws ∧ ws[j]? = some z ∧ view z = viewL ks ∧
      Avail O P st.cells (kidSc O sc attrs lets sc' sattrs slets l) kk ks y
        (LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
          (vals (slotSc O sc attrs lets sc' sattrs slets).env) y) := by
  obtain ⟨⟨id, own, ws, j, z, -, h2, -, h3, h4⟩, h5⟩ := let_named_slot hr h hk rfl hs hm hv hl hy hd
  obtain ⟨ks, e1, e3⟩ := frag_shown h4
  exact ⟨ws, j, z, ks, h2, h3, e1, avail_of e3 h5⟩

/-- **legacy.let.slotted-component.** A child of a component element is itself a component element, of the component
    `D`, with `slot="m"` and a directive `let:n={p}`. Every slot element for `m` shows an instance of `D`; in the
    scope in which the attributes and the content of the component element are evaluated, the names of the
    pattern read the slot prop `n` of this slot element (the directives do not apply again to the default slot of
    `D`); and each prop of `D` that an attribute gives has the value of the attribute in this scope, so
    `q={y}` gives the prop `q` the value of `y`. -/
theorem let_slotted_component (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {d : Nat} {kk : List (Nd V)}
    (hk : .comp d a l kk ∈ kids) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m)
    (hl : (n, p) ∈ l) (hy : y ∈ p.names) (hd : (declared l).Nodup) :
    ∃ (ws : List (In V)) (j id : Nat) (own : Own) (ks : List (In V)) (D : Comp V),
      view x = viewL ws ∧ ws[j]? = some (.node id .comp own [.fr ks]) ∧ P[d]? = some D ∧
      shL O P st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l kk) D.tmpl ks ∧
      LetRead O st.cells p (slotProp O sattrs n) (slotEnv O sc' slets)
        (vals (slotSc O sc attrs lets sc' sattrs slets).env) y
        (look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) ∧
      received O (slotSc O sc attrs lets sc' sattrs slets) a l kk =
        .some [] kk (kidSc O sc attrs lets sc' sattrs slets l).env sc.up ∧
      ∀ (q : String) (v : AV V), .named q v ∈ a → q ∈ D.props → q ∉ hides D → (names a).Nodup →
        (∀ e, .spread e ∉ a) → snipNamed q kk = none →
        look O st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l kk).env q =
          valOf O st.cells (vals (kidSc O sc attrs lets sc' sattrs slets l).env) (avRd O v) ∧
        (v = .name y → look O st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l kk).env q =
          look O st.cells (kidSc O sc attrs lets sc' sattrs slets l).env y) := by
  obtain ⟨⟨id, own, ws, j, z, -, h2, -, h3, h4⟩, h5⟩ := let_named_slot hr h hk rfl hs hm rfl hl hy hd
  obtain ⟨D, id', own', ks, e1, rfl, e2, -⟩ := comp_shown h4
  have e : compSc O (slotSc O sc attrs lets sc' sattrs slets) a l =
      (kidSc O sc attrs lets sc' sattrs slets l, []) := by simp [compSc, hs]
  refine ⟨ws, j, id', own', ks, D, h2, h3, e1, e2, h5, ?_, fun q v hv hq hh hn hsp hkk => ?_⟩
  · simp only [received, e]; rfl
  · have := child_value (O := O) (σ := st.cells) (own := own') (sc := slotSc O sc attrs lets sc' sattrs slets)
      (lets := l) hh hq hn hv hsp hkk
    rw [e] at this
    refine ⟨this, fun hv => ?_⟩
    subst hv
    rw [this]; simp only [avRd]; rw [valOf_read]

end

end SvelteRender.Pkg91AnnexBLegacy12
