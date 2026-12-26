/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the constructs of sec-typescript-early-errors.
  `Invalid x s` states each of the five requirements on the syntax: the node `x` is an error at `s`.
  `constructs_iff` proves that the rule `XCtx.tsInvalid` of the library, applied to the constructs
  that `constructs` lists, selects exactly the errors of the nodes that are not in an ambient
  declaration,
  at any depth.
-/
import SvelteStatic.Pkg03Scoping09

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es

/-- **Type declarations only** (ts.invalid.namespace: "interfaces, type aliases, `declare`
    declarations, and nested namespaces that satisfy this rule"), exported or not, with any nesting. -/
inductive TypesOnly : Ts → Prop
  | type (k : TypeDeclKind) (n : String) (tys : List Ty) (s : Span) : TypesOnly (.typeDecl k n tys s)
  | declared (d : Ts) (s : Span) : TypesOnly (.declared d s)
  | ambient (body : List Ts) (s : Span) : TypesOnly (.ns true body s)
  | nested {body : List Ts} (s : Span) : (∀ t ∈ body, TypesOnly t) → TypesOnly (.ns false body s)
  | exported {d : Ts} (s : Span) : TypesOnly d → TypesOnly (.exportDecl d s)

theorem typesOnlyL_iff {l : List Ts} : typesOnlyL l = true ↔ ∀ t ∈ l, typesOnly t = true := by
  induction l with
  | nil => simp [typesOnlyL]
  | cons t ts ih => simp [typesOnlyL, ih]

/-- The test of the model is the rule of ts.invalid.namespace, for every nesting of namespaces. -/
theorem typesOnly_iff (t : Ts) : typesOnly t = true ↔ TypesOnly t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | typeDecl k n tys s => exact ⟨fun _ => .type .., fun _ => rfl⟩
    | declared d s => exact ⟨fun _ => .declared .., fun _ => rfl⟩
    | exportDecl d s =>
      have := ih d (by simp [Ts.kids])
      simp only [typesOnly, this]
      exact ⟨fun h => .exported s h, fun h => by cases h; assumption⟩
    | ns d body s =>
      cases d with
      | true => exact ⟨fun _ => .ambient .., fun _ => rfl⟩
      | false =>
        simp only [typesOnly, Bool.false_or, typesOnlyL_iff]
        constructor
        · exact fun h => .nested s (fun t ht => (ih t ht).mp (h t ht))
        · intro h; cases h with
          | nested _ h => exact fun t ht => (ih t ht).mpr (h t ht)
    | _ => exact ⟨fun h => by simp [typesOnly] at h, fun h => by cases h⟩

/-- A parameter with an accessibility modifier, `readonly` or `override`, at `s`
    (ts.invalid.parameter-property), with decorators or not. -/
inductive PropParam : Ts → Span → Prop
  | mods {m : Mods} (p : Ts) (s : Span) : (m.access ≠ none ∨ m.readonly = true ∨ m.override = true) →
      PropParam (.paramProp m p s) s
  | decorated {t : Ts} {s : Span} (ds : List Ts) (s' : Span) : PropParam t s →
      PropParam (.decorated ds t s') s

theorem mem_propSpan {t : Ts} {s : Span} : s ∈ propSpan t ↔ PropParam t s := by
  induction t using Ts.kidsInduction generalizing s with
  | h t ih =>
    cases t with
    | paramProp m p s' =>
      have : (m.access.isSome || m.readonly || m.override) = true ↔
          (m.access ≠ none ∨ m.readonly = true ∨ m.override = true) := by
        cases m.access <;> simp
      simp only [propSpan, this]
      constructor
      · intro h
        split at h
        · rename_i hm
          rw [List.mem_singleton] at h; subst h; exact .mods _ _ hm
        · cases h
      · intro h; cases h with
        | mods _ _ hm => rw [ite_eq_left hm]; exact List.mem_singleton.mpr rfl
    | decorated ds t s' =>
      simp only [propSpan]
      rw [ih t (by simp [Ts.kids])]
      exact ⟨fun h => .decorated _ _ h, fun h => by cases h; assumption⟩
    | _ => exact ⟨fun h => by simp [propSpan] at h, fun h => by cases h⟩

/-- **The non-erasable constructs** (sec-typescript-early-errors): the node is an error at `s`.
* ts.invalid.enum: an enum declaration (`const enum` and `declare enum` are enum declarations, the
  second inside `declared`);
* ts.invalid.decorator: a decorator of a class, a class member or a parameter, but not of a
  `declare class`;
* ts.invalid.accessor: an `accessor` field;
* ts.invalid.parameter-property: a parameter of a class constructor with an accessibility modifier,
  `readonly` or `override`;
* ts.invalid.namespace: a namespace or module without `declare` whose body has a statement that is
  no type declaration. -/
inductive Invalid : Ts → Span → Prop
  | enum (n : Ident) (is : List Ts) (s : Span) : Invalid (.enum n is s) s
  | decorator {ds : List Ts} {d : Ts} (t : Ts) (s : Span) : ambientBody t = false → d ∈ ds →
      Invalid (.decorated ds t s) d.span
  | accessor (st : Bool) (k : Key) (ke v : List Ts) (m : Mods) (tys : List Ty) (s : Span) :
      Invalid (.field st k ke v m true tys s) s
  | paramProp {f p : Ts} {s : Span} (st : Bool) (k : Key) (ke : List Ts) (m : Mods) (s' : Span) :
      p ∈ paramsOf f → PropParam p s → Invalid (.method .constructor st k ke f m s') s
  | nonTypes {body : List Ts} {t : Ts} (s : Span) : t ∈ body → ¬ TypesOnly t →
      Invalid (.ns false body s) s

/-- `At x t`: the node `x` occurs in the tree `t`, at any depth, and is not in an ambient
    declaration (sec-typescript-early-errors, `ambientBody`): a declaration of a variable, a function, a
    class, a namespace or a module with `declare`, or `declare global`. -/
inductive At : Ts → Ts → Prop
  | refl (t : Ts) : At t t
  | kid {x c t : Ts} : ambientBody t = false → c ∈ t.kids → At x c → At x t

theorem mem_constructsL {amb : Bool} {k : TsConstruct} {l : List Ts} :
    k ∈ constructsL amb l ↔ ∃ t ∈ l, k ∈ constructs amb t := by
  induction l with
  | nil => simp [constructsL]
  | cons t ts ih => simp [constructsL, ih]

theorem own_ambient {t : Ts} {k : TsConstruct} (h : k ∈ ownConstructs true t) :
    k.ambient = true := by
  unfold ownConstructs at h
  split at h
  · rw [List.mem_singleton] at h; subst h; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  · split at h
    · rw [List.mem_singleton] at h; subst h; rfl
    · cases h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  · rw [List.mem_singleton] at h; subst h; rfl
  · cases h

theorem constructs_ambient {t : Ts} {k : TsConstruct} : k ∈ constructs true t → k.ambient = true := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    intro h
    rw [constructs_eq] at h
    rcases List.mem_append.mp h with h | h
    · exact own_ambient h
    · rw [Bool.true_or] at h
      obtain ⟨c, hc, h⟩ := mem_constructsL.mp h
      exact ih c hc h

theorem nsTypesOnly_members (all : List TsConstruct) (n : Nat) (body : List Ts) :
    XCtx.nsTypesOnly all (n + 1) (body.map memberOf) = true ↔ ∀ t ∈ body, typesOnly t = true := by
  simp only [XCtx.nsTypesOnly, List.all_map, List.all_eq_true]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  simp only [Function.comp, memberOf]
  cases typesOnly t <;> simp

/-- The rule of the library on the constructs of one node: exactly the errors of the node. -/
theorem own_iff (all : List TsConstruct) (t : Ts) (s : Span) :
    (∃ k ∈ ownConstructs false t, XCtx.tsInvalid all k = true ∧ k.span = s) ↔ Invalid t s := by
  constructor
  · rintro ⟨k, hk, hi, rfl⟩
    unfold ownConstructs at hk
    split at hk
    · rw [List.mem_singleton] at hk; subst hk; exact .enum ..
    · rename_i ds t _
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
      refine .decorator _ _ ?_ hd
      cases ha : ambientBody t with
      | false => rfl
      | true => simp [XCtx.tsInvalid, ha] at hi
    · split at hk
      · rename_i h; subst h; rw [List.mem_singleton] at hk; subst hk; exact .accessor ..
      · cases hk
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
      obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hs
      exact .paramProp _ _ _ _ _ hp (mem_propSpan.mp hs)
    · rename_i d body s
      rw [List.mem_singleton] at hk; subst hk
      simp only [XCtx.tsInvalid, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        ← Bool.not_eq_true, nsTypesOnly_members] at hi
      obtain ⟨h1, h2⟩ := hi
      have hd : d = false := by cases d <;> simp_all
      subst hd
      simp only [Classical.not_forall] at h2
      obtain ⟨t, ht, h⟩ := h2
      exact .nonTypes _ ht (fun h' => h ((typesOnly_iff t).mpr h'))
    · cases hk
  · intro h
    cases h with
    | enum n is => exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl⟩
    | decorator t s' ha hd =>
      exact ⟨_, List.mem_map.mpr ⟨_, hd, rfl⟩, by simp only [ha, Bool.or_false]; rfl, rfl⟩
    | accessor => exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl⟩
    | paramProp _ _ _ _ _ hp hs =>
      exact ⟨_, List.mem_map.mpr ⟨s, List.mem_flatMap.mpr ⟨_, hp, mem_propSpan.mpr hs⟩, rfl⟩, rfl, rfl⟩
    | @nonTypes body t _ ht hn =>
      refine ⟨_, List.mem_singleton.mpr rfl, ?_, rfl⟩
      have : XCtx.nsTypesOnly all (all.length + 1) (body.map memberOf) = false := by
        rw [Bool.eq_false_iff, Ne, nsTypesOnly_members]
        exact fun h => hn ((typesOnly_iff t).mp (h t ht))
      simp [XCtx.tsInvalid, this]

/-- **The early errors of a tree** (ts.invalid.enum, ts.invalid.parameter-property,
    ts.invalid.decorator, ts.invalid.accessor, ts.invalid.namespace): the rule of the library, applied
    to the constructs of a tree, gives an error at `s` exactly when a node of the tree that is not in
    an ambient declaration is a non-erasable construct at `s`. -/
theorem constructs_iff (all : List TsConstruct) (t : Ts) (s : Span) :
    (∃ k ∈ constructs false t, XCtx.tsInvalid all k = true ∧ k.span = s) ↔
      ∃ x, At x t ∧ Invalid x s := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    rw [constructs_eq]
    constructor
    · rintro ⟨k, hk, hi, hs⟩
      rcases List.mem_append.mp hk with hk | hk
      · exact ⟨t, .refl t, (own_iff all t s).mp ⟨k, hk, hi, hs⟩⟩
      · obtain ⟨c, hc, hk⟩ := mem_constructsL.mp hk
        cases ha : ambientBody t with
        | true =>
          rw [ha] at hk
          have := constructs_ambient hk
          simp [XCtx.tsInvalid, this] at hi
        | false =>
          rw [ha] at hk
          obtain ⟨x, hx, h⟩ := (ih c hc).mp ⟨k, hk, hi, hs⟩
          exact ⟨x, .kid ha hc hx, h⟩
    · rintro ⟨x, hx, h⟩
      cases hx with
      | refl =>
        obtain ⟨k, hk, h⟩ := (own_iff all t s).mpr h
        exact ⟨k, List.mem_append_left _ hk, h⟩
      | kid ha hc hx =>
        obtain ⟨k, hk, h⟩ := (ih _ hc).mpr ⟨x, hx, h⟩
        rw [ha]
        exact ⟨k, List.mem_append_right _ (mem_constructsL.mpr ⟨_, hc, hk⟩), h⟩

end SvelteStatic.Pkg03Scoping09
