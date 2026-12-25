/-
  Annex D.5 (SvelteStatic), package 06-props-03: the theorems about the early errors
  (props.early.identifier, props.early.computed, props.early.nested, props.early.illegal-name,
  props.early.illegal-member, props.id.early.constant) and about `custom_element_props_identifier`
  (props.warn.custom-element), for every input that `check` accepts. Each says exactly when, and
  where, the code is reported.
-/
import SvelteStatic.Pkg06Props03Paths

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

variable {y : XCtx} {keys : List KeyEntry} {p : Prog} {f g : Frag} {n m : String} {s b : Span}
  {t : Es} {i anc rest : List Es} {ds : List UDiag}

/-! ## Props declarations -/

/-- A declarator with the target `t` and the initializer `i` occurs in the instance script, in the
    fragment `f`, and `rest` are the ancestors of its `VariableDeclaration`
    (sec-props-rune-syntax). -/
def ScriptDecl (p : Prog) (f : Frag) (k : VarKind) (t : Es) (i rest : List Es) : Prop :=
  f.place = .instanceScript ∧ ∃ dcls vsp dsp, Occ p f (.varDecl k dcls vsp) rest ∧
    .declarator t i dsp ∈ dcls

/-- The initializer `i` is a rune call `n(...)` (sec-getrunename, sec-rune-references). -/
def IsRuneInit (p : Prog) (n : String) (i : List Es) : Prop :=
  ∃ s args o cs, i = [.call (.ident n s) args o cs] ∧ p.runeAt s = true

/-- **A props declaration** (sec-props-rune-syntax): a `VariableDeclarator` of the instance script
    with the target `t` whose initializer is a rune call `$props(...)`. -/
def PropsDecl (p : Prog) (f : Frag) (k : VarKind) (t : Es) (rest : List Es) : Prop :=
  ∃ i, ScriptDecl p f k t i rest ∧ IsRuneInit p "$props" i

theorem mem_scriptDeclarators : (t, i) ∈ scriptDeclarators p ↔ ∃ f k rest, ScriptDecl p f k t i rest := by
  simp only [scriptDeclarators, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨f, ⟨hf, hp⟩, x, hx, h⟩
    split at h
    · rename_i k dcls vsp
      obtain ⟨d, hd, h⟩ := List.mem_filterMap.mp h
      split at h
      · cases h
        obtain ⟨rest, hu⟩ := under_of_sub ((Unified.mem_nodes_iff _ _).mp hx) []
        exact ⟨f, k, rest, hp, dcls, vsp, _, ⟨hf, hu⟩, hd⟩
      · cases h
    · cases h
  · rintro ⟨f, k, rest, hp, dcls, vsp, dsp, hocc, hd⟩
    exact ⟨f, ⟨hocc.1, hp⟩, _, (Unified.mem_nodes_iff _ _).mpr hocc.2.sub,
      List.mem_filterMap.mpr ⟨_, hd, rfl⟩⟩

theorem runeInit_iff : runeInit p n i = true ↔ IsRuneInit p n i := by
  constructor
  · intro h
    unfold runeInit at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨s, args, o, cs, rfl, h⟩
    simp [runeInit, h]

theorem mem_propsTargets : t ∈ propsTargets p ↔ ∃ f k rest, PropsDecl p f k t rest := by
  simp only [propsTargets, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t', i⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i h3
      cases h2
      obtain ⟨f, k, rest, h⟩ := mem_scriptDeclarators.mp h1
      exact ⟨f, k, rest, i, h, runeInit_iff.mp h3⟩
    · cases h2
  · rintro ⟨f, k, rest, i, h, hi⟩
    refine ⟨(t, i), mem_scriptDeclarators.mpr ⟨f, k, rest, h⟩, ?_⟩
    dsimp only; rw [ite_eq_left (runeInit_iff.mpr hi)]

/-! ## The parts of the check -/

theorem ok_of_check (h : check y keys p = .ok ds) : okInput keys p = true ∧ ds = diags y keys p := by
  unfold check at h
  split at h
  · exact ⟨by assumption, by cases h; rfl⟩
  · cases h

theorem ok_prog (h : okInput keys p = true) : p.ok = true := by
  simp only [okInput, Bool.and_eq_true] at h; exact h.1.1.1

theorem ok_idents (h : okInput keys p = true) :
    (p.frags.flatMap (fun f => idents f.root)).Nodup := by
  simp only [okInput, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

theorem ok_binds (h : okInput keys p = true) :
    ((propsBinds p).map (·.1) ++ stateBinds p).Nodup := by
  simp only [okInput, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem reserved_iff {k : String} : reserved k = true ↔ ∃ r, k.toList = '$' :: '$' :: r := by
  unfold reserved
  split
  · rename_i r h; simp [h]
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    exact fun ⟨r, hr⟩ => h r hr

theorem isIdent_iff {e : Es} : isIdent e = true ↔ ∃ n b, e = .ident n b := by
  cases e <;> simp [isIdent]

/-- The element of a property, after removing its initializer, is a BindingIdentifier
    (props.early.nested). -/
def ElementIsIdent (v : Es) : Prop :=
  ∃ n b, v = .ident n b ∨ ∃ d sp, v = .defaultVal (.ident n b) d sp

theorem element_iff {v : Es} : isIdent (propElement v) = true ↔ ElementIsIdent v := by
  rw [isIdent_iff]
  constructor
  · rintro ⟨n, b, h⟩
    unfold propElement at h
    split at h
    · subst h; exact ⟨n, b, .inr ⟨_, _, rfl⟩⟩
    · subst h; exact ⟨n, b, .inl rfl⟩
  · rintro ⟨n, b, rfl | ⟨d, sp, rfl⟩⟩ <;> exact ⟨n, b, rfl⟩

theorem mem_targetDiags {c : UCode} : ⟨c, s⟩ ∈ targetDiags keys t ↔
    (c = .base .props_invalid_identifier ∧ (¬∃ n b, t = .ident n b) ∧ (¬∃ ps sp, t = .objectPat ps sp) ∧
      t.span = s) ∨
    ∃ ps sp ke v, t = .objectPat ps sp ∧ .property ke v s ∈ ps ∧
      ((c = .base .props_invalid_pattern ∧ (ke ≠ [] ∨ ¬ElementIsIdent v)) ∨
       (c = .base .props_illegal_name ∧ ke = [] ∧ ∃ k, keyAt keys s = some k ∧
        ∃ r, (propNameOf k).toList = '$' :: '$' :: r)) := by
  have key : ∀ {e : Es}, ⟨c, s⟩ ∈ propertyDiags keys e ↔ ∃ ke v, e = .property ke v s ∧
      ((c = .base .props_invalid_pattern ∧ (ke ≠ [] ∨ ¬ElementIsIdent v)) ∨
       (c = .base .props_illegal_name ∧ ke = [] ∧ ∃ k, keyAt keys s = some k ∧
        ∃ r, (propNameOf k).toList = '$' :: '$' :: r)) := by
    intro e
    unfold propertyDiags
    split
    · rename_i ke v sp
      have h1 : (ke.isEmpty && isIdent (propElement v)) = true ↔ ¬(ke ≠ [] ∨ ¬ElementIsIdent v) := by
        rw [Bool.and_eq_true, element_iff, List.isEmpty_iff, not_or, Classical.not_not,
          Classical.not_not]
      have h2 : ∀ sp, (ke.isEmpty && (keyAt keys sp).any (fun k => reserved (propNameOf k))) = true ↔
          (ke = [] ∧ ∃ k, keyAt keys sp = some k ∧ ∃ r, (propNameOf k).toList = '$' :: '$' :: r) := by
        intro sp
        rw [Bool.and_eq_true, List.isEmpty_iff, opt_any_iff]
        simp only [reserved_iff]
      simp only [List.mem_append]
      constructor
      · rintro (h | h)
        · split at h
          · cases h
          · rename_i h3
            simp only [List.mem_singleton, UDiag.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨ke, v, rfl, .inl ⟨rfl, Classical.not_not.mp (fun h4 => h3 (h1.mpr h4))⟩⟩
        · split at h
          · rename_i h3
            simp only [List.mem_singleton, UDiag.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨ke, v, rfl, .inr ⟨rfl, (h2 _).mp h3⟩⟩
          · cases h
      · rintro ⟨ke', v', h, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩
        · cases h
          left
          split
          · rename_i h4; exact absurd h3 (h1.mp h4)
          · exact .head _
        · cases h
          right
          rw [ite_eq_left ((h2 _).mpr h3)]
          exact .head _
    · rename_i hne
      constructor
      · intro h; cases h
      · rintro ⟨ke, v, rfl, _⟩; exact absurd rfl (hne _ _ _)
  unfold targetDiags
  split
  · constructor
    · intro h; cases h
    · rintro (⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩)
      · exact absurd ⟨_, _, rfl⟩ h
      · cases h
  · rename_i ps sp
    simp only [List.mem_flatMap, key]
    constructor
    · rintro ⟨e, he, ke, v, rfl, h⟩
      exact .inr ⟨ps, sp, ke, v, rfl, he, h⟩
    · rintro (⟨_, _, h, _⟩ | ⟨ps', sp', ke, v, h, he, h'⟩)
      · exact absurd ⟨_, _, rfl⟩ h
      · cases h; exact ⟨_, he, ke, v, rfl, h'⟩
  · rename_i h1 h2
    simp only [List.mem_singleton, UDiag.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact .inl ⟨rfl, fun ⟨n, b, h⟩ => h1 n b h, fun ⟨ps, sp, h⟩ => h2 ps sp h, rfl⟩
    · rintro (⟨rfl, _, _, rfl⟩ | ⟨ps, sp, _, _, h, _⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd h (h2 ps sp)

/-- What `b` binds in the target `t` of a props declaration (sec-props-rune-syntax,
    sec-bindable-rune): the identifier of the identifier form (`whole`); the identifier of the rest
    property (`rest`); the local binding of a prop, whose initializer is a rune call `$bindable(...)`
    (`bindable`) or not (`prop`). -/
def BindsAs (p : Prog) (t : Es) (b : Span) : BindKind → Prop
  | .whole => ∃ n, t = .ident n b
  | .rest => ∃ ps sp n rsp, t = .objectPat ps sp ∧ .rest (.ident n b) rsp ∈ ps
  | .prop => ∃ ps sp ke v psp n, t = .objectPat ps sp ∧ .property ke v psp ∈ ps ∧
      (v = .ident n b ∨ ∃ d dsp, v = .defaultVal (.ident n b) d dsp ∧ ¬IsRuneInit p "$bindable" [d])
  | .bindable => ∃ ps sp ke v psp n, t = .objectPat ps sp ∧ .property ke v psp ∈ ps ∧
      ∃ d dsp, v = .defaultVal (.ident n b) d dsp ∧ IsRuneInit p "$bindable" [d]

theorem mem_targetBinds {vk : BindKind} : (b, vk) ∈ targetBinds p t ↔ BindsAs p t b vk := by
  have key : ∀ {e : Es}, propertyBind p e = some (b, vk) ↔
      (vk = .rest ∧ ∃ n rsp, e = .rest (.ident n b) rsp) ∨
      (∃ ke v psp n, e = .property ke v psp ∧ ((vk = .prop ∧ v = .ident n b) ∨
        ∃ d dsp, v = .defaultVal (.ident n b) d dsp ∧
          ((vk = .bindable ∧ IsRuneInit p "$bindable" [d]) ∨
           (vk = .prop ∧ ¬IsRuneInit p "$bindable" [d])))) := by
    intro e
    constructor
    · intro h
      unfold propertyBind at h
      split at h
      · cases h; exact .inr ⟨_, _, _, _, rfl, .inl ⟨rfl, rfl⟩⟩
      · rename_i d _ _
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine .inr ⟨_, _, _, _, rfl, .inr ⟨_, _, rfl, ?_⟩⟩
        split
        · rename_i h1; exact .inl ⟨rfl, runeInit_iff.mp h1⟩
        · rename_i h1; exact .inr ⟨rfl, fun h2 => h1 (runeInit_iff.mpr h2)⟩
      · cases h; exact .inl ⟨rfl, _, _, rfl⟩
      · cases h
    · rintro (⟨rfl, n, rsp, rfl⟩ | ⟨ke, v, psp, n, rfl, ⟨rfl, rfl⟩ | ⟨d, dsp, rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩⟩)
      · rfl
      · rfl
      · simp only [propertyBind]; rw [ite_eq_left (runeInit_iff.mpr h)]
      · have : runeInit p "$bindable" [d] = false := by
          cases h1 : runeInit p "$bindable" [d] with
          | false => rfl
          | true => exact absurd (runeInit_iff.mp h1) h
        simp [propertyBind, this]
  cases t with
  | ident n b' =>
    simp only [targetBinds, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨n, rfl⟩
    · intro h; cases vk with
      | whole => obtain ⟨n, h⟩ := h; cases h; exact ⟨rfl, rfl⟩
      | rest => obtain ⟨_, _, _, _, h, _⟩ := h; cases h
      | prop | bindable => obtain ⟨_, _, _, _, _, _, h, _⟩ := h; cases h
  | objectPat ps sp =>
    simp only [targetBinds, List.mem_filterMap, key]
    constructor
    · rintro ⟨e, he, ⟨rfl, n, rsp, rfl⟩ | ⟨ke, v, psp, n, rfl, ⟨rfl, rfl⟩ | ⟨d, dsp, rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩⟩⟩
      · exact ⟨ps, sp, n, rsp, rfl, he⟩
      · exact ⟨ps, sp, ke, _, psp, n, rfl, he, .inl rfl⟩
      · exact ⟨ps, sp, ke, _, psp, n, rfl, he, d, dsp, rfl, h⟩
      · exact ⟨ps, sp, ke, _, psp, n, rfl, he, .inr ⟨d, dsp, rfl, h⟩⟩
    · intro h; cases vk with
      | whole => obtain ⟨n, h⟩ := h; cases h
      | rest =>
        obtain ⟨_, _, n, rsp, h, he⟩ := h; cases h
        exact ⟨_, he, .inl ⟨rfl, n, rsp, rfl⟩⟩
      | prop =>
        obtain ⟨_, _, ke, v, psp, n, h, he, h'⟩ := h; cases h
        rcases h' with rfl | ⟨d, dsp, rfl, h'⟩
        · exact ⟨_, he, .inr ⟨ke, _, psp, n, rfl, .inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨_, he, .inr ⟨ke, _, psp, n, rfl, .inr ⟨d, dsp, rfl, .inr ⟨rfl, h'⟩⟩⟩⟩
      | bindable =>
        obtain ⟨_, _, ke, v, psp, n, h, he, d, dsp, rfl, h'⟩ := h; cases h
        exact ⟨_, he, .inr ⟨ke, _, psp, n, rfl, .inr ⟨d, dsp, rfl, .inl ⟨rfl, h'⟩⟩⟩⟩
  | _ =>
    simp only [targetBinds, List.not_mem_nil, false_iff]
    intro h
    cases vk with
    | whole => obtain ⟨n, h⟩ := h; cases h
    | rest => obtain ⟨_, _, _, _, h, _⟩ := h; cases h
    | prop | bindable => obtain ⟨_, _, _, _, _, _, h, _⟩ := h; cases h

theorem mem_propsBinds {vk : BindKind} : (b, vk) ∈ propsBinds p ↔
    ∃ f k t rest, PropsDecl p f k t rest ∧ BindsAs p t b vk := by
  simp only [propsBinds, List.mem_flatMap, mem_targetBinds, mem_propsTargets]
  exact ⟨fun ⟨t, ⟨f, k, r, h⟩, h'⟩ => ⟨f, k, t, r, h, h'⟩, fun ⟨f, k, t, r, h, h'⟩ => ⟨t, ⟨f, k, r, h⟩, h'⟩⟩

/-- The declaration at `b` holds the props object (props.early.illegal-member): it is the rest
    binding of the pattern form of a props declaration, or the binding of the identifier form. -/
def ObjectBinding (p : Prog) (b : Span) : Prop :=
  ∃ f k t rest, PropsDecl p f k t rest ∧ (BindsAs p t b .rest ∨ BindsAs p t b .whole)

theorem isObjectBind_iff : isObjectBind p b = true ↔ ObjectBinding p b := by
  simp only [isObjectBind, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨b', vk⟩, h, rfl, h1⟩
    obtain ⟨f, k, t, r, h2, h3⟩ := mem_propsBinds.mp h
    dsimp only at h1
    rcases h1 with rfl | rfl
    · exact ⟨f, k, t, r, h2, .inl h3⟩
    · exact ⟨f, k, t, r, h2, .inr h3⟩
  · rintro ⟨f, k, t, r, h2, h3 | h3⟩
    · exact ⟨_, mem_propsBinds.mpr ⟨f, k, t, r, h2, h3⟩, rfl, .inl rfl⟩
    · exact ⟨_, mem_propsBinds.mpr ⟨f, k, t, r, h2, h3⟩, rfl, .inr rfl⟩

/-- `lookup` is ResolveBinding of the reference at a span (sec-resolvebinding). -/
theorem lookup_iff (hw : p.ok = true) {q : Decl → Bool} : (p.lookup s).any q = true ↔
    ∃ r ∈ p.sites, r.sp = s ∧ ∃ d, p.resolve r = some d ∧ q d = true := by
  constructor
  · intro h
    obtain ⟨d, hd, hq⟩ := opt_any_iff.mp h
    unfold Prog.lookup at hd
    obtain ⟨r, hr, hres⟩ := Option.bind_eq_some_iff.mp hd
    have h2 := List.find?_some hr
    simp only [decide_eq_true_eq] at h2
    exact ⟨r, List.mem_of_find?_eq_some hr, h2, d, hres, hq⟩
  · rintro ⟨r, hr, rfl, d, hd, hq⟩
    exact opt_any_iff.mpr ⟨d, by rw [lookup_site hw hr, hd], hq⟩

theorem mem_memberDiags (hw : p.ok = true) {c : UCode} : ⟨c, s⟩ ∈ memberDiags p ↔
    c = .base .props_illegal_name ∧ ∃ f anc n o k, Occ p f (.member (.ident n o) [] (.name k) s) anc ∧
      (∃ r, k.toList = '$' :: '$' :: r) ∧ ∃ b, Denotes p o b ∧ ObjectBinding p b := by
  simp only [memberDiags, List.mem_filterMap, Pkg05DerivedEffects01.mem_nodes_iff]
  have hl : ∀ {o : Span}, (p.lookup o).any (fun d => isObjectBind p d.sp) = true ↔
      ∃ b, Denotes p o b ∧ ObjectBinding p b := by
    intro o
    rw [lookup_iff hw]
    constructor
    · rintro ⟨r, hr, hs, d, hd, h⟩
      exact ⟨d.sp, ⟨r, hr, hs, d, hd, rfl⟩, isObjectBind_iff.mp h⟩
    · rintro ⟨b, ⟨r, hr, hs, d, hd, rfl⟩, h⟩
      exact ⟨r, hr, hs, d, hd, isObjectBind_iff.mpr h⟩
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · split at hx
      · rename_i h1
        cases hx
        rw [Bool.and_eq_true] at h1
        exact ⟨rfl, f, anc, _, _, _, h, reserved_iff.mp h1.1, hl.mp h1.2⟩
      · cases hx
    · cases hx
  · rintro ⟨rfl, f, anc, n, o, k, h, h1, h2⟩
    refine ⟨_, ⟨f, anc, h⟩, ?_⟩
    dsimp only
    rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨reserved_iff.mpr h1, hl.mpr h2⟩)]

theorem mem_customElementDiags {c : UCode} : ⟨c, s⟩ ∈ customElementDiags y p ↔
    c = .ext .custom_element_props_identifier ∧ Pkg06Props01.isCE y = true ∧
      hasPropsOption y = false ∧ ∃ t ∈ propsTargets p, readsObject t = true ∧ t.span = s := by
  unfold customElementDiags
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.mem_map, List.mem_filter, UDiag.mk.injEq]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl, h3⟩; exact ⟨rfl, h.1, h.2, t, h1, h2, h3⟩
    · rintro ⟨rfl, _, _, t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, rfl, h3⟩
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    constructor
    · intro h; cases h
    · rintro ⟨_, h1, h2, _⟩; exact absurd ⟨h1, h2⟩ h

/-- The initializer is a rune call `$props.id()` (sec-props-id-syntax). -/
def IsPropsIdInit (p : Prog) (i : List Es) : Prop :=
  ∃ s ms args o cs, i = [.call (.member (.ident "$props" s) [] (.name "id") ms) args o cs] ∧
    p.runeAt s = true

theorem propsIdInit_iff : propsIdInit p i = true ↔ IsPropsIdInit p i := by
  constructor
  · intro h
    unfold propsIdInit at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact ⟨_, _, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨s, ms, args, o, cs, rfl, h⟩
    simp [propsIdInit, h]

/-- The expression of a `bind:` directive of the program is the identifier at the span `s`
    (sec-bind-directive-syntax). -/
def Bound (p : Prog) (s : Span) : Prop :=
  ∃ f ∈ p.frags, ∃ n, f.role = .bind ∧ f.root = .ident n s

/-- The identifier at the span `s` is one of AssignedNames of an assignment expression, of an update
    expression or of the head of a `for`-`in` or `for`-`of` statement (sec-assignednames). -/
def AssignedName (p : Prog) (s : Span) : Prop :=
  ∃ f x anc t n, Occ p f x anc ∧ (n, s) ∈ boundIds t ∧
    ((∃ op v sp, x = .assign op t v sp) ∨ (∃ sp, x = .update t sp) ∨
      ∃ aw r body sp, x = .forInOf aw t r body sp)

theorem mem_assignedNames : s ∈ assignedNames p ↔ AssignedName p s := by
  simp only [assignedNames, List.mem_flatMap, Pkg05DerivedEffects01.mem_nodes_iff]
  constructor
  · rintro ⟨x, ⟨f, anc, h⟩, hx⟩
    split at hx
    · obtain ⟨⟨n, s'⟩, h1, rfl⟩ := List.mem_map.mp hx
      exact ⟨f, _, anc, _, n, h, h1, .inl ⟨_, _, _, rfl⟩⟩
    · obtain ⟨⟨n, s'⟩, h1, rfl⟩ := List.mem_map.mp hx
      exact ⟨f, _, anc, _, n, h, h1, .inr (.inl ⟨_, rfl⟩)⟩
    · obtain ⟨⟨n, s'⟩, h1, rfl⟩ := List.mem_map.mp hx
      exact ⟨f, _, anc, _, n, h, h1, .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
    · cases hx
  · rintro ⟨f, x, anc, t, n, h, h1, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩ | ⟨aw, r, body, sp, rfl⟩⟩ <;>
      exact ⟨_, ⟨f, anc, h⟩, List.mem_map.mpr ⟨(n, s), h1, rfl⟩⟩

theorem mem_idDiags {c : UCode} : ⟨c, s⟩ ∈ idDiags p ↔
    ∃ d, p.lookup s = some d ∧ propsIdInit p d.init = true ∧
      ((c = .base .constant_assignment ∧ ((AssignedName p s ∧ isConst d = false) ∨
          ((∃ n, Assigned p n s) ∧ isConst d = true))) ∨
       (Bound p s ∧ c = .base (if isConst d then .constant_binding else .constant_assignment))) := by
  simp only [idDiags, List.mem_append, List.mem_filterMap]
  constructor
  · rintro ((⟨s', h1, h2⟩ | ⟨⟨n, s'⟩, h1, h2⟩) | ⟨f, hf, h2⟩)
    · split at h2
      · rename_i h3
        cases h2
        obtain ⟨d, hd, hi⟩ := opt_any_iff.mp h3
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hi
        exact ⟨d, hd, hi.1, .inl ⟨rfl, .inl ⟨mem_assignedNames.mp h1, hi.2⟩⟩⟩
      · cases h2
    · dsimp only at h2
      split at h2
      · rename_i h3
        cases h2
        obtain ⟨d, hd, hi⟩ := opt_any_iff.mp h3
        rw [Bool.and_eq_true] at hi
        exact ⟨d, hd, hi.1, .inl ⟨rfl, .inr ⟨⟨n, mem_assigned.mp h1⟩, hi.2⟩⟩⟩
      · cases h2
    · split at h2
      · rename_i n s' hr he
        obtain ⟨d, hd, h3⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨hd, hi⟩ := Option.filter_eq_some_iff.mp hd
        simp only [UDiag.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact ⟨d, hd, hi, .inr ⟨⟨f, hf, n, hr, he⟩, rfl⟩⟩
      · cases h2
  · rintro ⟨d, hd, hi, ⟨rfl, ⟨ha, hc⟩ | ⟨⟨n, ha⟩, hc⟩⟩ | ⟨⟨f, hf, n, hr, he⟩, rfl⟩⟩
    · refine .inl (.inl ⟨s, mem_assignedNames.mpr ha, ?_⟩)
      rw [ite_eq_left (opt_any_iff.mpr ⟨d, hd, by simp [hi, hc]⟩)]
    · refine .inl (.inr ⟨(n, s), mem_assigned.mpr ha, ?_⟩)
      dsimp only; rw [ite_eq_left (opt_any_iff.mpr ⟨d, hd, by simp [hi, hc]⟩)]
    · refine .inr ⟨f, hf, ?_⟩
      simp only [hr, he, hd, Option.filter_some, hi, ite_true, Option.map_some]

theorem mem_localDiags {c : UCode} : ⟨c, s⟩ ∈ localDiags p ↔
    c = .es .state_referenced_locally ∧ ∃ r ∈ p.sites, r.sp = s ∧ warns p r = true := by
  simp only [localDiags, List.mem_map, List.mem_filter, UDiag.mk.injEq]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl, h3⟩; exact ⟨rfl, r, h1, h3, h2⟩
  · rintro ⟨rfl, r, h1, h3, h2⟩; exact ⟨r, ⟨h1, h2⟩, rfl, h3⟩

theorem mem_diags {c : UCode} : ⟨c, s⟩ ∈ diags y keys p ↔
    (∃ f k t rest, PropsDecl p f k t rest ∧ ⟨c, s⟩ ∈ targetDiags keys t) ∨ ⟨c, s⟩ ∈ memberDiags p ∨
    ⟨c, s⟩ ∈ idDiags p ∨ ⟨c, s⟩ ∈ customElementDiags y p ∨ ⟨c, s⟩ ∈ localDiags p := by
  have : (∃ f k t rest, PropsDecl p f k t rest ∧ ⟨c, s⟩ ∈ targetDiags keys t) ↔
      ⟨c, s⟩ ∈ (propsTargets p).flatMap (targetDiags keys) := by
    simp only [List.mem_flatMap, mem_propsTargets]
    exact ⟨fun ⟨f, k, t, r, h, h'⟩ => ⟨t, ⟨f, k, r, h⟩, h'⟩, fun ⟨t, ⟨f, k, r, h⟩, h'⟩ => ⟨f, k, t, r, h, h'⟩⟩
  rw [this]
  simp only [diags, List.mem_append, or_assoc]

/-! ## The early errors of the target -/

/-- **[props.early.identifier].** `props_invalid_identifier` is reported at a span exactly when it is
    the span of the target of a props declaration, and the target is neither a BindingIdentifier nor
    an ObjectBindingPattern. -/
theorem invalid_identifier_iff (hok : check y keys p = .ok ds) :
    ⟨.base .props_invalid_identifier, s⟩ ∈ ds ↔ ∃ f k t rest, PropsDecl p f k t rest ∧ t.span = s ∧
      (¬∃ n b, t = .ident n b) ∧ ¬∃ ps sp, t = .objectPat ps sp := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags]
  simp only [mem_targetDiags]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨_, _, _, _, _, _, h1 | h1⟩⟩ | h | ⟨d, _, _, h | h⟩ | h | h)
    · exact ⟨f, k, t, r, h, h1.2.2.2, h1.2.1, h1.2.2.1⟩
    · cases h1.1
    · cases h1.1
    · cases h.1
    · cases h.1
    · have := h.2; split at this <;> cases this
    · cases h.1
    · cases h.1
  · rintro ⟨f, k, t, r, h, h1, h2, h3⟩
    exact .inl ⟨f, k, t, r, h, .inl ⟨trivial, h2, h3, h1⟩⟩

/-- **[props.early.computed] and [props.early.nested].** `props_invalid_pattern` is reported at a
    span exactly when it is the span of a property (other than the rest property) of the pattern form
    of a props declaration whose key is computed (a literal key in brackets included), or whose
    element, after removing its initializer, is not a BindingIdentifier. -/
theorem invalid_pattern_iff (hok : check y keys p = .ok ds) :
    ⟨.base .props_invalid_pattern, s⟩ ∈ ds ↔ ∃ f k ps sp rest ke v,
      PropsDecl p f k (.objectPat ps sp) rest ∧ .property ke v s ∈ ps ∧
        (ke ≠ [] ∨ ¬ElementIsIdent v) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags]
  simp only [mem_targetDiags]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨ps, sp, ke, v, rfl, h2, h1 | h1⟩⟩ | h | ⟨d, _, _, h | h⟩ | h | h)
    · cases h1.1
    · exact ⟨f, k, ps, sp, r, ke, v, h, h2, h1.2⟩
    · cases h1.1
    · cases h.1
    · cases h.1
    · have := h.2; split at this <;> cases this
    · cases h.1
    · cases h.1
  · rintro ⟨f, k, ps, sp, r, ke, v, h, h2, h1⟩
    exact .inl ⟨f, k, _, r, h, .inr ⟨ps, sp, ke, v, rfl, h2, .inl ⟨trivial, h1⟩⟩⟩

/-- **[props.early.computed].** A property of the pattern form of a props declaration with a computed
    key is an error, whatever its key expression and its element are. -/
theorem computed_key (hok : check y keys p = .ok ds) {k : VarKind} {ps : List Es} {sp : Span}
    {ke : List Es} {v : Es} (hd : PropsDecl p f k (.objectPat ps sp) rest)
    (hp : .property ke v s ∈ ps) (hk : ke ≠ []) : ⟨.base .props_invalid_pattern, s⟩ ∈ ds :=
  (invalid_pattern_iff hok).mpr ⟨f, k, ps, sp, rest, ke, v, hd, hp, .inl hk⟩

/-- **[props.early.nested].** A property of the pattern form of a props declaration whose element,
    after removing its initializer, is not a BindingIdentifier is an error. -/
theorem nested_pattern (hok : check y keys p = .ok ds) {k : VarKind} {ps : List Es} {sp : Span}
    {ke : List Es} {v : Es} (hd : PropsDecl p f k (.objectPat ps sp) rest)
    (hp : .property ke v s ∈ ps) (hv : ¬ElementIsIdent v) : ⟨.base .props_invalid_pattern, s⟩ ∈ ds :=
  (invalid_pattern_iff hok).mpr ⟨f, k, ps, sp, rest, ke, v, hd, hp, .inr hv⟩

/-- **[props.early.illegal-name] and [props.early.illegal-member].** `props_illegal_name` is reported
    at a span exactly when it is
    * the span of a property of the pattern form of a props declaration, with a key that is not
      computed and whose PropNameOf (an IdentifierName, a StringLiteral or a NumericLiteral) starts
      with `$$`, or
    * the span of a member access that is not computed, anywhere in the program, whose property name
      starts with `$$` and whose object is an identifier that resolves to the rest binding or to the
      binding of the identifier form. -/
theorem illegal_name_iff (hok : check y keys p = .ok ds) :
    ⟨.base .props_illegal_name, s⟩ ∈ ds ↔
      (∃ f k ps sp rest v key, PropsDecl p f k (.objectPat ps sp) rest ∧ .property [] v s ∈ ps ∧
        keyAt keys s = some key ∧ ∃ r, (propNameOf key).toList = '$' :: '$' :: r) ∨
      (∃ f anc n o k, Occ p f (.member (.ident n o) [] (.name k) s) anc ∧
        (∃ r, k.toList = '$' :: '$' :: r) ∧ ∃ b, Denotes p o b ∧ ObjectBinding p b) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags]
  simp only [mem_targetDiags]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨ps, sp, ke, v, rfl, h2, h1 | ⟨_, rfl, key, h1⟩⟩⟩ | h |
      ⟨d, _, _, h | h⟩ | h | h)
    · cases h1.1
    · cases h1.1
    · exact .inl ⟨f, k, ps, sp, r, v, key, h, h2, h1⟩
    · exact .inr h.2
    · cases h.1
    · have := h.2; split at this <;> cases this
    · cases h.1
    · cases h.1
  · rintro (⟨f, k, ps, sp, r, v, key, h, h2, h1⟩ | h)
    · exact .inl ⟨f, k, _, r, h, .inr ⟨ps, sp, [], v, rfl, h2, .inr ⟨trivial, rfl, key, h1⟩⟩⟩
    · exact .inr (.inl ⟨trivial, h⟩)

/-- Every property without a computed key of a props declaration has a prop name, so that
    `illegal_name_iff` says something about each of them (props.early.illegal-name). -/
theorem key_exists (hok : check y keys p = .ok ds) {k : VarKind} {ps : List Es} {sp : Span}
    {v : Es} (hd : PropsDecl p f k (.objectPat ps sp) rest) (hp : .property [] v s ∈ ps) :
    ∃ key, keyAt keys s = some key := by
  obtain ⟨hw, _⟩ := ok_of_check hok
  simp only [okInput, okKeys, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.2.2 _ (mem_propsTargets.mpr ⟨f, k, rest, hd⟩)
  simp only [List.all_eq_true] at this
  exact Option.isSome_iff_exists.mp (this _ hp)

/-- A NumericLiteral is never an illegal prop name (props.early.illegal-name, sec-propnameof
    step 4). -/
theorem number_key_legal (hok : check y keys p = .ok ds) {nt : String}
    (hk : keyAt keys s = some (.number nt)) : ¬∃ r, (propNameOf (.number nt)).toList = '$' :: '$' :: r := by
  obtain ⟨hw, _⟩ := ok_of_check hok
  simp only [okInput, okKeys, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨e, he, hk⟩ := Option.map_eq_some_iff.mp hk
  have := hw.2.1 e (List.mem_of_find?_eq_some he)
  rw [hk] at this
  rintro ⟨r, hr⟩
  simp only [propNameOf] at hr
  simp only [numberText, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with rfl | h
  · exact absurd (List.cons.inj hr).1 (by decide)
  · rw [hr] at h; simp only [List.head?_cons, Option.any_some] at h; exact absurd h (by decide)

/-! ## The binding of `$props.id()` -/

/-- **[props.id.early.constant].** For every reference that denotes the variable that a declaration of
    kind `k` initializes with `$props.id()`: `constant_assignment` is reported at the reference
    exactly when
    * the declaration is a `let` or `var` declaration, and the reference is one of AssignedNames of an
      assignment expression, an update expression or the head of a `for`-`in` or `for`-`of`
      statement, or the expression of a `bind:` directive (scope.assign.props-id), or
    * the declaration is a `const` declaration, and the reference is a target of an assignment or
      update expression, directly or inside a pattern (scope.assign.patterns; what happens to a
      constant in a rest element, a default or a statement head is implementation-defined). -/
theorem props_id_constant_iff (hok : check y keys p = .ok ds) {k : VarKind}
    (hv : DeclaredVar p g m b k i rest) (hi : IsPropsIdInit p i) (hd : Denotes p s b) :
    ⟨.base .constant_assignment, s⟩ ∈ ds ↔ (k ≠ .const_ ∧ (AssignedName p s ∨ Bound p s)) ∨
      (k = .const_ ∧ ∃ n, Assigned p n s) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  obtain ⟨r, d, _, _, _, hl, _, _, hf, hdi, _⟩ := hd.decl (ok_prog hw) hv
  have hcf : isConst d = false ↔ k ≠ .const_ := by
    rw [← Bool.not_eq_true, isConst_var hf]
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags]
  simp only [mem_targetDiags]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨ps, sp, ke, v, rfl, h2, h1 | h1⟩⟩ | h |
      ⟨d', h1, _, ⟨_, ⟨h, hc⟩ | ⟨h, hc⟩⟩ | h⟩ | h | h)
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases h.1
    · rw [hl] at h1; cases h1
      exact .inl ⟨hcf.mp hc, .inl h⟩
    · rw [hl] at h1; cases h1
      exact .inr ⟨(isConst_var hf).mp hc, h⟩
    · rw [hl] at h1; cases h1
      refine .inl ⟨fun hk => ?_, .inr h.1⟩
      have := h.2
      rw [ite_eq_left ((isConst_var hf).mpr hk)] at this
      cases this
    · cases h.1
    · cases h.1
  · intro h
    refine .inr (.inr (.inl ⟨d, hl, by rw [hdi]; exact propsIdInit_iff.mpr hi, ?_⟩))
    rcases h with ⟨hk, h | h⟩ | ⟨hk, h⟩
    · exact .inl ⟨trivial, .inl ⟨h, hcf.mpr hk⟩⟩
    · refine .inr ⟨h, ?_⟩
      rw [hcf.mpr hk]; rfl
    · exact .inl ⟨trivial, .inr ⟨h, (isConst_var hf).mpr hk⟩⟩

/-! ## The warning of custom elements -/

/-- The component is compiled as a custom element (sec-svelte-options-custom-element,
    sec-resolvecomponentoptions step 7): the `customElement` compile option is, or returns, `true`,
    or the `svelte:options` element has a `customElement` attribute whose value is not `null`. -/
def CustomElement (y : XCtx) : Prop :=
  (y.co.get "customElement" = .bool true ∨ y.co.get "customElement" = .function (.bool true)) ∨
    ∃ a, y.optionsAttr "customElement" = some a ∧
      ¬∃ e sp, a.value.chunkList.head? = some (.expression e sp) ∧ y.x.syn.bareShape e = .literal .null

/-- The customElement options include a `props` property (props.warn.custom-element): the
    `customElement` attribute is an object literal with a property, not a spread, whose key is the
    IdentifierName `props`. -/
def PropsOption (y : XCtx) : Prop :=
  ∃ a e sp ps q, y.optionsAttr "customElement" = some a ∧
    a.value.chunkList.head? = some (.expression e sp) ∧ y.x.syn.bareShape e = .object ps ∧ q ∈ ps ∧
      q.form ≠ .spread ∧ q.key = .name "props"

theorem hasPropsOption_iff : hasPropsOption y = true ↔ PropsOption y := by
  have key : ∀ ps : List JsProperty, (XCtx.propNamed ps "props").isSome = true ↔
      ∃ q ∈ ps, q.form ≠ .spread ∧ q.key = .name "props" := by
    intro ps
    rw [XCtx.propNamed, List.find?_isSome]
    refine exists_congr fun q => and_congr Iff.rfl ?_
    rw [Bool.and_eq_true]
    refine and_congr ?_ ?_
    · cases q.form <;> decide
    · constructor
      · intro h
        cases hk : q.key with
        | name n =>
          rw [hk] at h
          rw [show n = "props" from by simpa [BEq.beq, instBEqJsKey.beq] using h]
        | _ => rw [hk] at h; simp [BEq.beq, instBEqJsKey.beq] at h
      · intro h; rw [h]; rfl
  unfold hasPropsOption
  rw [opt_any_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · rename_i e sp he
      split at h
      · rename_i ps hs
        obtain ⟨q, h1, h2, h3⟩ := (key ps).mp h
        exact ⟨a, e, sp, ps, q, ha, he, hs, h1, h2, h3⟩
      · cases h
    · cases h
  · rintro ⟨a, e, sp, ps, q, ha, he, hs, h1, h2, h3⟩
    refine ⟨a, ha, ?_⟩
    simp only [he, hs]
    exact (key ps).mpr ⟨q, h1, h2, h3⟩

theorem readsObject_iff : readsObject t = true ↔
    (∃ n b, t = .ident n b) ∨ ∃ ps sp a rsp, t = .objectPat ps sp ∧ .rest a rsp ∈ ps := by
  cases t with
  | ident n b => simp [readsObject]
  | objectPat ps sp =>
    simp only [readsObject, List.any_eq_true, reduceCtorEq, exists_false, false_or, Es.objectPat.injEq]
    constructor
    · rintro ⟨x, hx, h⟩
      unfold isRest at h
      split at h
      · exact ⟨ps, sp, _, _, ⟨rfl, rfl⟩, hx⟩
      · cases h
    · rintro ⟨_, _, a, rsp, ⟨rfl, rfl⟩, h⟩; exact ⟨_, h, rfl⟩
  | _ => simp [readsObject]

/-- **[props.warn.custom-element].** `custom_element_props_identifier` is reported at a span exactly
    when the component is compiled as a custom element, its customElement options do not include a
    `props` property, and the span is that of the target of a props declaration in the identifier
    form, or in the pattern form with a rest property. In particular, there is no warning for a
    pattern without a rest property. -/
theorem custom_element_iff (hok : check y keys p = .ok ds) :
    ⟨.ext .custom_element_props_identifier, s⟩ ∈ ds ↔ CustomElement y ∧ ¬PropsOption y ∧
      ∃ f k t rest, PropsDecl p f k t rest ∧ t.span = s ∧
        ((∃ n b, t = .ident n b) ∨ ∃ ps sp a rsp, t = .objectPat ps sp ∧ .rest a rsp ∈ ps) := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  have h2 : hasPropsOption y = false ↔ ¬PropsOption y := by
    rw [← hasPropsOption_iff, Bool.not_eq_true]
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags,
    Pkg06Props01.isCE_iff, h2]
  simp only [mem_targetDiags, readsObject_iff, mem_propsTargets]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨ps, sp, ke, v, rfl, h2, h1 | h1⟩⟩ | h |
      ⟨d, _, _, h | h⟩ | ⟨_, h1, h2, t, ⟨f, k, r, h3⟩, h4, h5⟩ | h)
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases h.1
    · cases h.1
    · cases h.2
    · exact ⟨h1, h2, f, k, t, r, h3, h5, h4⟩
    · cases h.1
  · rintro ⟨h1, h2, f, k, t, r, h3, h5, h4⟩
    exact .inr (.inr (.inr (.inl ⟨trivial, h1, h2, t, ⟨f, k, r, h3⟩, h4, h5⟩)))

end SvelteStatic.Pkg06Props03
