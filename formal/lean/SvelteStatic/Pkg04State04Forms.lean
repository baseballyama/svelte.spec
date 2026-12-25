/-
  Annex D.5 (SvelteStatic), package 04-state-04: the forms of a state field declaration and the
  placement of its rune call (sec-state-field-declarations), for every occurrence of a call of `$state`
  or `$state.raw` in every program that `check` accepts as input:

  - state.field.forms: `field_form`, `constructor_form`, `single_field`, `forms_names`;
  - state.field.constructor-position: `constructor_form`, `single_constructor_field`;
  - state.field.invalid-static: `invalid_static`;
  - state.field.invalid-computed: `invalid_computed_field`, `invalid_computed_member`;
  - state.field.invalid-nested: `invalid_nested`, `invalid_other_method`;
  - state.field.invalid-operator: `invalid_operator`, `invalid_object`, `invalid_chained`.
-/
import SvelteStatic.Pkg04State04Reqs

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Pkg04State02 (StateCall StateRuneCallee placement_iff placement_valid)

variable {opt : Option Bool} {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es}
  {args anc : List Es} {o : Bool} {ds : List UDiag}

/-- A rune call of `$state` or `$state.raw` is the value of a state field
    (sec-state-field-declarations). -/
theorem creation_of_call (h : StateCall p f r s call args o anc) (hr : r = .state ∨ r = .stateRaw) :
    isCreation p call = true := by
  obtain ⟨callee, cs, rfl, hc⟩ := h.shape
  refine isCreation_iff.mpr ⟨callee, args, o, cs, s, rfl, ?_, h.rune⟩
  rcases hr with rfl | rfl
  · exact .inl hc
  · exact .inr (.inl hc)

/-- **[state.placement.invalid]** for the check of this package: `state_invalid_placement` is
    reported at a call of `$state` or `$state.raw` if and only if IsValidStateRunePlacement, read on
    its ancestors, is false. -/
theorem placement (hok : check opt p = .ok ds) (h : StateCall p f r s call args o anc)
    (hr : r = .state ∨ r = .stateRaw) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔ ¬ ValidStatePlacement call anc := by
  obtain ⟨ds0, h0, h1⟩ := program_other (s := s) hok (c := .base .state_invalid_placement)
    (fun _ _ => by simp)
  rw [h1, placement_iff h0 h hr]

/-- At a call with a valid placement and at most one argument, not a spread, nothing but class errors
    can be reported, and those are not about the call. -/
theorem nothing_at (hok : check opt p = .ok ds) (h : StateCall p f r s call args o anc)
    (hr : r = .state ∨ r = .stateRaw) (hv : ValidStatePlacement call anc) (hl : args.length ≤ 1)
    (ha : ∀ a ∈ args, isSpreadArg a = false) (c : UCode) (hc : ∀ e, ClassCode e → c ≠ .es e) :
    ⟨c, s⟩ ∉ ds := by
  obtain ⟨ds0, h0, h1⟩ := program_other (s := s) hok hc
  rw [h1]
  exact placement_valid h0 h hr hv hl ha c

/-! ## The accepted forms -/

/-- **[state.field.forms]**, class fields: `k = $state(v)` and `k = $state.raw(v)` for every key `k`
    that is not computed (`forms_names`: an identifier, a private name, a string or a numeric
    literal), with any argument or none: the call is accepted, and the field is a state field
    declaration of its class with the name of the key. -/
theorem field_form {k : Key} {n : String} {fsp : Span} {rest : List Es}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.field false k [] [call] fsp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (hk : k.fieldName = some n) (hl : args.length ≤ 1)
    (ha : ∀ a ∈ args, isSpreadArg a = false) :
    (∀ c, (∀ e, ClassCode e → c ≠ .es e) → ⟨c, s⟩ ∉ ds) ∧
      ∀ ms, .field false k [] [call] fsp ∈ ms → Declares p ms n fsp :=
  ⟨fun c hc => nothing_at hok h hr ⟨by simp, rfl, rfl⟩ hl ha c hc,
    fun _ hm => .inl ⟨k, call, hm, hk, creation_of_call h hr⟩⟩

/-- The names of the forms of a key (sec-state-field-declarations: "The name of a state field"): the
    identifier name, the private name with its `#`, or the String value of the literal. -/
theorem forms_names (n : String) : (Key.name n).fieldName = some (publicName n) ∧
    (Key.privateName n).fieldName = some ("#" ++ n) ∧ (Key.literal n).fieldName = some (publicName n) ∧
    ∀ k : Key, (∃ m, k.fieldName = some m) ↔ k ≠ .computed :=
  ⟨rfl, rfl, rfl, fun k => by cases k <;> simp [Key.fieldName]⟩

/-- The occurrence of the value of the assignment of a statement in the body of a constructor. -/
theorem constructor_occ {st : Bool} {k : Key} {ke ps pre post : List Es} {fk : FnKind}
    {nm : List Ident} {fsp msp esp dsp : Span} {t : Es}
    (h : Occ p f (.method .constructor st k ke
      (.func fk nm ps (pre ++ .node "ExpressionStatement" [.assign "=" t call dsp] esp :: post) false
        fsp) msp) anc) :
    Occ p f call (.assign "=" t call dsp :: .node "ExpressionStatement" [.assign "=" t call dsp] esp ::
      .func fk nm ps (pre ++ .node "ExpressionStatement" [.assign "=" t call dsp] esp :: post) false
        fsp :: .method .constructor st k ke (.func fk nm ps
      (pre ++ .node "ExpressionStatement" [.assign "=" t call dsp] esp :: post) false fsp) msp ::
      anc) :=
  ⟨h.1, h.2.trans (.kid (by simp [Es.children]) (.kid (by simp [Es.children])
    (.kid (by simp [Es.children]) (.kid (by simp [Es.children]) (.refl _ _)))))⟩

/-- **[state.field.forms], [state.field.constructor-position]**: in the body of a constructor,
    `this.x = R(v);`, `this.#x = R(v);` and `this[literal] = R(v);` for a rune call `R(v)` of `$state`
    or `$state.raw`, after any statements `pre` (a call of `super`, a declaration, a block, ...) and
    before any statements `post`, wherever the class is: the call is accepted, and the statement is a
    state field declaration of its class. -/
theorem constructor_form {st : Bool} {k : Key} {ke ps pre post : List Es} {fk : FnKind}
    {nm : List Ident} {fsp msp esp dsp cs : Span} {t callee : Es} {n : String}
    (hok : check opt p = .ok ds)
    (h : Occ p f (.method .constructor st k ke (.func fk nm ps
      (pre ++ .node "ExpressionStatement" [.assign "=" t (.call callee args o cs) dsp] esp :: post)
        false fsp) msp) anc)
    (hc : StateRuneCallee r s callee) (hs : p.runeAt s = true) (hr : r = .state ∨ r = .stateRaw)
    (ht : FieldMember t n) (hl : args.length ≤ 1) (ha : ∀ a ∈ args, isSpreadArg a = false) :
    (∀ c, (∀ e, ClassCode e → c ≠ .es e) → ⟨c, s⟩ ∉ ds) ∧
      ∀ ms, .method .constructor st k ke (.func fk nm ps
        (pre ++ .node "ExpressionStatement" [.assign "=" t (.call callee args o cs) dsp] esp :: post)
          false fsp) msp ∈ ms → Declares p ms n dsp := by
  have hsc : StateCall p f r s (.call callee args o cs) args o _ :=
    ⟨constructor_occ h, ⟨callee, cs, rfl, hc⟩, hs⟩
  have htt : ThisMemberTarget t := by
    obtain ⟨tsp, tps, k', tms, rfl, hk⟩ := ht
    refine ⟨tsp, tps, k', tms, rfl, ?_⟩
    cases k' with
    | name n => exact .inl ⟨n, rfl⟩
    | privateName n => exact .inr (.inl ⟨n, rfl⟩)
    | literal n => exact .inr (.inr (.inl ⟨n, rfl⟩))
    | computed => cases hk
  refine ⟨fun c hcc => nothing_at hok hsc hr ?_ hl ha c hcc, fun ms hm => ?_⟩
  · exact ⟨rfl, rfl, htt, _, _, _, rfl, List.mem_singleton_self _,
      fk, nm, ps, _, fsp, st, k, ke, msp, anc, rfl, by simp⟩
  · exact .inr ⟨ps, _, ⟨st, k, ke, fk, nm, false, fsp, msp, hm⟩, t, _, esp, by simp, ht,
      creation_of_call hsc hr⟩

/-- **[state.field.forms]**: a class that has one state field and no other element is accepted, for
    every form of the key. -/
theorem single_field {k : Key} {n : String} {v : Es} {d sp : Span} (hk : k.fieldName = some n)
    (hv : isCreation p v = true) : classErrors p [.field false k [] [v] d] sp = [] := by
  have hc : ctorDecls p [.field false k [] [v] d] = [] := rfl
  have hs : stateDecls p [.field false k [] [v] d] = [(n, d)] := by
    simp [stateDecls, bodyDecls, bodyDecl_iff.mpr ⟨k, v, rfl, hk, hv⟩, hc]
  refine classErrors_nil.mpr ⟨fun e => ?_, Bool.eq_false_iff.mpr fun h => ?_, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨m, t, h⟩; rw [hs] at h; exact absurd h.length_le (by simp)
  · rcases duplicated_iff'.mp h with ⟨a, b, h, _⟩ | ⟨m, t, h, _⟩
    · exact absurd h.length_le (by simp)
    · rw [hc] at h; cases h
  · rintro ⟨_, _, ⟨_, _, _, _, _, _, _, _, h⟩, _⟩
    simp at h
  · rintro ⟨m, ke, w, h, hke, _⟩
    simp only [List.mem_singleton, Es.field.injEq] at h
    exact hke h.2.2.1

/-- The scan does not record the constructor. (sec-checkduplicateclassmembers step 2.b) -/
theorem entry_ctor (st : Bool) (k : Key) (ke : List Es) (g : Es) (sp : Span) :
    entry (.method .constructor st k ke g sp) = none := by cases ke <;> rfl

/-- **[state.field.forms], [state.field.constructor-position]**: a class that has a constructor with
    one state field declaration at any place among any other statements, and the declaration `#x;` of a
    private name or another field of that name without an initializer, if any, is accepted, when no
    assignment to the field begins before the declaration outside nested functions. -/
theorem single_constructor_field {st eb : Bool} {k : Key} {ke ps pre post decl : List Es}
    {fk : FnKind} {nm : List Ident} {fsp msp esp d sp : Span} {t v : Es} {n : String}
    (ht : FieldMember t n) (hv : isCreation p v = true)
    (hdecl : ∀ m ∈ decl, ∃ k s, m = .field false k [] [] s ∧ k.fieldName = some n)
    (hlen : decl.length ≤ 1) (hother : ∀ m ∈ pre ++ post, ctorDecl p m = none)
    (hearly : ∀ x ∈ ps ++ (pre ++ .node "ExpressionStatement" [.assign "=" t v d] esp :: post),
      ∀ y s, Outer x y → Assigns y n s → d.start ≤ s.start) :
    classErrors p (decl ++ [.method .constructor st k ke (.func fk nm ps
      (pre ++ .node "ExpressionStatement" [.assign "=" t v d] esp :: post) eb fsp) msp]) sp = [] := by
  have hd1 : ctorDecl p (.node "ExpressionStatement" [.assign "=" t v d] esp) = some (n, d) :=
    ctorDecl_iff.mpr ⟨t, v, esp, rfl, ht, hv⟩
  have hbody : (pre ++ .node "ExpressionStatement" [.assign "=" t v d] esp :: post).filterMap
      (ctorDecl p) = [(n, d)] := by
    have h1 : pre.filterMap (ctorDecl p) = [] :=
      List.filterMap_eq_nil_iff.mpr fun m hm => hother m (List.mem_append_left _ hm)
    have h2 : post.filterMap (ctorDecl p) = [] :=
      List.filterMap_eq_nil_iff.mpr fun m hm => hother m (List.mem_append_right _ hm)
    rw [List.filterMap_append, List.filterMap_cons_some hd1, h1, h2]; rfl
  -- the class body has at most the declaration before the constructor
  have main : ∀ M : Es, ctorOf M = some (ps, pre ++ .node "ExpressionStatement"
      [.assign "=" t v d] esp :: post) → bodyDecl p M = none → entry M = none → literalField M = none →
      classErrors p [M] sp = [] := by
    intro M h1 h2 h3 h4
    have hc : ctorDecls p [M] = [(n, d)] := by simp [ctorDecls, h1, hbody]
    have hb : bodyDecls p [M] = [] := by simp [bodyDecls, h2]
    refine classErrors_nil.mpr ⟨fun e => ?_, Bool.eq_false_iff.mpr fun h => ?_, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨m, u, h⟩
      rw [stateDecls, hb, hc] at h; exact absurd h.length_le (by simp)
    · rcases duplicated_iff'.mp h with ⟨a, b, h, _⟩ | ⟨m, u, _, _, x, hx, κ, h, _⟩
      · exact absurd h.length_le (by simp)
      · rw [List.mem_singleton.mp hx, h3] at h; cases h
    · intro h
      rw [← mem_earlyAssigns] at h
      simp only [earlyAssigns, List.filterMap_cons, h1, List.filterMap_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hbody, List.mem_map, List.mem_filter, List.mem_filterMap,
        Prod.exists, fieldTarget_iff] at h
      obtain ⟨m, u, ⟨⟨x, hx, ha⟩, hbf⟩, _⟩ := h
      obtain ⟨e, h5, h6⟩ := before_iff.mp hbf
      simp only [List.mem_singleton, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      obtain ⟨c, hc, hx⟩ := mem_outerL.mp hx
      exact absurd h6 (Nat.not_lt.mpr (hearly c hc x u ((mem_outer _ _).mp hx) ha))
    · intro h
      rw [← mem_earlyFields] at h
      simp [earlyFields, h4] at h
  have hM := main (.method .constructor st k ke (.func fk nm ps
    (pre ++ .node "ExpressionStatement" [.assign "=" t v d] esp :: post) eb fsp) msp) rfl rfl
    (entry_ctor _ _ _ _ _) rfl
  match decl, hlen with
  | [], _ => exact hM
  | [m], _ =>
    obtain ⟨k', s', rfl, hk'⟩ := hdecl m (by simp)
    have := predeclared (p := p) (sp := sp) (pre := []) (post := [.method .constructor st k ke
      (.func fk nm ps (pre ++ .node "ExpressionStatement" [.assign "=" t v d] esp :: post) eb fsp)
      msp]) (s := s') hk' (by
        intro m hm κ
        rw [List.mem_singleton.mp hm]
        exact fun h => nomatch (entry_ctor _ _ _ _ _).symm.trans h)
    exact this.trans hM

/-! ## Invalid placements -/

/-- **[state.field.invalid-static].** `state_invalid_placement` is reported at a call of `$state` or
    `$state.raw` that is the value of a static class field, whatever its key is. -/
theorem invalid_static {k : Key} {ke v rest : List Es} {fsp : Span} (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.field true k ke v fsp :: rest))
    (hr : r = .state ∨ r = .stateRaw) : ⟨.base .state_invalid_placement, s⟩ ∈ ds :=
  (placement hok h hr).mpr (by simp [ValidStatePlacement])

/-- **[state.field.invalid-computed]**, class fields: the value of a class field with a computed key,
    whatever the key expression is (also a literal, as in `['x'] = $state(0)`). -/
theorem invalid_computed_field {st : Bool} {k : Key} {e : Es} {ke v rest : List Es} {fsp : Span}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.field st k (e :: ke) v fsp :: rest))
    (hr : r = .state ∨ r = .stateRaw) : ⟨.base .state_invalid_placement, s⟩ ∈ ds :=
  (placement hok h hr).mpr (by simp [ValidStatePlacement])

/-- **[state.field.invalid-computed]**, assignments: the right operand of an assignment to a computed
    member whose property `e` is not a literal (`this[key] = $state(0)`), with any operator and
    anywhere. -/
theorem invalid_computed_member {op : String} {ob e : Es} {tsp asp : Span} {rest : List Es}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op (.member ob [e] .computed tsp) call asp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (h1 : ∀ l lsp, e ≠ .lit l lsp)
    (h2 : ∀ lsp, e ≠ .leaf "Literal" lsp) : ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement hok h hr]
  rintro ⟨_, _, ⟨_, ps, k, _, h3, h4⟩, _⟩
  cases h3
  rcases h4 with ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨_, ⟨l, lsp, h4⟩ | ⟨lsp, h4⟩⟩
  · cases h4
  · cases h4
  · cases h4
  · cases h4; exact h1 _ _ rfl
  · cases h4; exact h2 _ rfl

/-- **[state.field.invalid-nested].** `state_invalid_placement` is reported at the call of
    `this.x = $state(...)` (for any target and operator) when the assignment is inside a block, or
    inside a function that is not that of a constructor (a nested function, a method, a getter or a
    setter), at any depth `mid` below it, with no constructor in between. -/
theorem invalid_nested {op : String} {t b : Es} {asp : Span} {mid rest : List Es}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: (mid ++ b :: rest)))
    (hr : r = .state ∨ r = .stateRaw)
    (hmid : ∀ a ∈ mid, ∀ st k ke g sp, a ≠ .method .constructor st k ke g sp)
    (hb : (∃ body sp, b = .block body sp) ∨
      isFunc b = true ∧ ∀ st k ke sp up, rest ≠ .method .constructor st k ke b sp :: up) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement hok h hr]
  rintro ⟨_, _, _, ks, esp, rest', h1, _, k, nm, ps, body, fsp, st, key, ke, msp, up, h2, _⟩
  subst h2
  match mid, hmid, h1 with
  | [], _, h1 =>
    cases h1
    rcases hb with ⟨_, _, hb⟩ | ⟨hb, _⟩ <;> cases hb
  | [_], _, h1 =>
    cases h1
    rcases hb with ⟨_, _, hb⟩ | ⟨_, hb⟩
    · cases hb
    · exact hb _ _ _ _ _ rfl
  | [_, _], _, h1 =>
    cases h1
    rcases hb with ⟨_, _, hb⟩ | ⟨hb, _⟩ <;> cases hb
  | _ :: _ :: c :: _, hmid, h1 =>
    simp only [List.cons_append, List.cons.injEq] at h1
    exact hmid c (by simp) _ _ _ _ _ h1.2.2.1

/-- **[state.field.invalid-nested]**, methods: an assignment at any depth in a method, getter or setter
    that is not the constructor. -/
theorem invalid_other_method {op : String} {t g : Es} {asp msp : Span} {mid rest ke : List Es}
    {mk : MethodKind} {st : Bool} {k : Key} (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: (mid ++ g :: .method mk st k ke g msp :: rest)))
    (hr : r = .state ∨ r = .stateRaw) (hg : isFunc g = true) (hk : mk ≠ .constructor)
    (hmid : ∀ a ∈ mid, ∀ st k ke g sp, a ≠ .method .constructor st k ke g sp) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds :=
  invalid_nested hok h hr hmid (.inr ⟨hg, fun _ _ _ _ _ h => hk (by cases h; rfl)⟩)

/-- **[state.field.invalid-operator]**, compound assignments: the right operand of an assignment with
    an operator other than `=`. -/
theorem invalid_operator {op : String} {t : Es} {asp : Span} {rest : List Es}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (hop : op ≠ "=") : ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement hok h hr]
  exact fun hv => hop hv.2.1

/-- **[state.field.invalid-operator]**, other objects: the right operand of an assignment to a member of
    an object `ob` that is not `this` (`other.x = $state(0)`, `this.a.b = $state(0)`). -/
theorem invalid_object {op : String} {ob : Es} {ps : List Es} {k : Key} {tsp asp : Span}
    {rest : List Es} (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op (.member ob ps k tsp) call asp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (hob : ∀ sp, ob ≠ .leaf "ThisExpression" sp) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement hok h hr]
  rintro ⟨_, _, ⟨tsp', _, _, _, h3, _⟩, _⟩
  cases h3
  exact hob tsp' rfl

/-- **[state.field.invalid-operator]**, chained assignments: the right operand of an assignment that is
    an operand of another assignment (`this.y = this.x = $state(0)`). -/
theorem invalid_chained {op op' : String} {t t' v' : Es} {asp asp' : Span} {rest : List Es}
    (hok : check opt p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: .assign op' t' v' asp' :: rest))
    (hr : r = .state ∨ r = .stateRaw) : ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement hok h hr]
  rintro ⟨_, _, _, _, _, _, h1, _⟩
  cases h1

end SvelteStatic.Pkg04State04
