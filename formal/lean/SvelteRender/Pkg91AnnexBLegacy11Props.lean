/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: the values of slot props and of `let:` bindings
  (sec-renderslotelement step 3, sec-let-directive-runtime), and of the names of the parent in slot
  content.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Local

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells envLook bndVal)

section
variable {V : Type} (O : Ops V) (σ : List V)

/-- The value of an expression in a scope, or the exception that it throws. -/
def valOf (env : Env V) (e : Rd V V) : Except V V := (eval O.toOps σ env e).2

/-- The value of a name in a scope. -/
def look (env : Env V) (x : String) : Except V V := (envLook O.toOps σ env x).2

variable {O σ}

theorem valOf_read (env : Env V) (x : String) : valOf O σ env (.read x .ret) = look O σ env x := by
  simp only [valOf, look, eval, Rd.run]
  rcases h : envLook O.toOps σ env x with ⟨t, v | v⟩ <;> rfl

theorem run_bind {ρ : String → Pkg10TemplateTags06.Res V V} (f : V → Rd V V) : ∀ e : Rd V V,
    ((e.bind f).run ρ).2 = match (e.run ρ).2 with | .ok v => ((f v).run ρ).2 | .error w => .error w
  | .ret a => rfl
  | .err e => rfl
  | .read x k => by
    simp only [Rd.bind, Rd.run]
    rcases h : ρ x with ⟨t, v | v⟩
    · rfl
    · exact run_bind f (k v)

/-- An attribute that does not give the property `p`: another name, or a spread attribute whose value has
    no property `p`. -/
def Skips (O : Ops V) (σ : List V) (env : Env V) (p : String) : Attr V → Prop
  | .named n _ => n ≠ p
  | .spread e => ∃ w, valOf O σ env e = .ok w ∧ O.prop? w p = none

theorem propOf_skip {env : Env V} {p : String} : ∀ (a b : List (Attr V)), (∀ x ∈ a, Skips O σ env p x) →
    valOf O σ env (propOf O p (a ++ b)) = valOf O σ env (propOf O p b)
  | [], _, _ => rfl
  | .named n v :: a, b, h => by
    have h1 : n ≠ p := h (.named n v) (.head _)
    simp only [List.cons_append, propOf, ite_eq_right h1]
    exact propOf_skip a b (fun x hx => h x (.tail _ hx))
  | .spread e :: a, b, h => by
    obtain ⟨w, h1, h2⟩ : ∃ w, _ := h (.spread e) (.head _)
    rw [← propOf_skip a b (fun x hx => h x (.tail _ hx))]
    simp only [valOf, eval] at h1
    simp only [List.cons_append, propOf, valOf, eval, run_bind, h1, h2]

theorem propOf_named {p : String} (v : AV V) (b : List (Attr V)) :
    propOf O p (.named p v :: b) = avRd O v := by simp [propOf]

theorem propOf_spread {env : Env V} {p : String} {e : Rd V V} {w u : V} (b : List (Attr V))
    (h1 : valOf O σ env e = .ok w) (h2 : O.prop? w p = some u) :
    valOf O σ env (propOf O p (.spread e :: b)) = .ok u := by
  simp only [valOf, eval] at h1
  simp only [propOf, valOf, eval, run_bind, h1, h2, Rd.run]

/-- The names of the attributes that are not spread attributes. -/
def names (attrs : List (Attr V)) : List String :=
  attrs.filterMap fun | .named n _ => some n | .spread _ => none

theorem mem_names {attrs : List (Attr V)} {n : String} {v : AV V} (h : .named n v ∈ attrs) :
    n ∈ names attrs := List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- The attributes of a list with distinct names, in reverse order, up to the one with the name `p`. -/
theorem reverse_split {attrs : List (Attr V)} (hn : (names attrs).Nodup) {p : String} {v : AV V}
    (h : .named p v ∈ attrs) : ∃ a b, attrs.reverse = a ++ .named p v :: b ∧
      ∀ x ∈ a, ∀ n w, x = .named n w → n ≠ p := by
  obtain ⟨b, a, rfl⟩ := List.append_of_mem h
  refine ⟨a.reverse, b.reverse, by simp, fun x hx n w hxe hnp => ?_⟩
  subst hxe; subst hnp
  simp only [names, List.filterMap_append, List.filterMap_cons] at hn
  have := (List.nodup_append.1 hn).2.1
  rw [List.nodup_cons] at this
  exact this.1 (List.mem_filterMap.2 ⟨_, List.mem_reverse.1 hx, rfl⟩)

theorem names_filter {attrs : List (Attr V)} (f : Attr V → Bool) (hn : (names attrs).Nodup) :
    (names (attrs.filter f)).Nodup :=
  (List.Sublist.filterMap _ List.filter_sublist).nodup hn

/-! ## Slot props (legacy.slot.props) -/

variable {attrs : List (Attr V)} {env : Env V} {p : String}

/-- **A slot prop is the value of the attribute** with its name (legacy.slot.props), when the name is not
    `name` or `slot`, and no spread attribute has the property. -/
theorem slotProp_attr (hn : (names attrs).Nodup) {v : AV V} (h : .named p v ∈ attrs) (h1 : p ≠ "name")
    (h2 : p ≠ "slot") (hs : ∀ e, .spread e ∈ attrs → Skips O σ env p (.spread e)) :
    valOf O σ env (slotProp O attrs p) = valOf O σ env (avRd O v) := by
  have hm : .named p v ∈ attrs.filter isSlotProp := List.mem_filter.2 ⟨h, by simp [isSlotProp, h1, h2]⟩
  obtain ⟨a, b, e, ha⟩ := reverse_split (names_filter _ hn) hm
  rw [slotProp, List.reverse_append, e, ← List.append_assoc, propOf_skip, propOf_named]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨hx, hf⟩ := List.mem_filter.1 (List.mem_reverse.1 hx)
    cases x with
    | named n w => simp [isSpread] at hf
    | spread e => exact hs e hx
  · cases x with
    | named n w => exact ha _ hx n w rfl
    | spread e' =>
      have : .spread e' ∈ (attrs.filter isSlotProp).reverse := by rw [e]; exact List.mem_append_left _ hx
      have := (List.mem_filter.1 (List.mem_reverse.1 this)).2
      simp [isSlotProp] at this

/-- **The properties of a spread attribute are slot props** (legacy.slot.props): the last spread attribute that
    has the property gives its value, whatever attribute has the same name and wherever it stands. -/
theorem slotProp_spread {a b : List (Attr V)} {e : Rd V V} {w u : V} (ha : attrs = a ++ .spread e :: b)
    (h1 : valOf O σ env e = .ok w) (h2 : O.prop? w p = some u)
    (hb : ∀ e, .spread e ∈ b → Skips O σ env p (.spread e)) :
    valOf O σ env (slotProp O attrs p) = .ok u := by
  subst ha
  have : (List.filter isSpread (a ++ .spread e :: b)).reverse =
      (List.filter isSpread b).reverse ++ .spread e :: (List.filter isSpread a).reverse := by
    have : List.filter isSpread (.spread e :: b) = .spread e :: List.filter isSpread b := by
      rw [List.filter_cons]; rfl
    rw [List.filter_append, this, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  rw [slotProp, List.reverse_append, this, List.append_assoc, propOf_skip, List.cons_append,
    propOf_spread _ h1 h2]
  intro x hx
  obtain ⟨hx, hf⟩ := List.mem_filter.1 (List.mem_reverse.1 hx)
  cases x with
  | named n w => simp [isSpread] at hf
  | spread e => exact hb e hx

/-- **`name` and `slot` are not slot props** (legacy.slot.props), and neither is a name that no attribute has:
    the value is undefined unless a spread attribute has the property. -/
theorem slotProp_none (h : p = "name" ∨ p = "slot" ∨ p ∉ names attrs)
    (hs : ∀ e, .spread e ∈ attrs → Skips O σ env p (.spread e)) :
    valOf O σ env (slotProp O attrs p) = .ok O.undef := by
  rw [slotProp, ← List.append_nil (List.reverse _), propOf_skip]
  · rfl
  intro x hx
  rcases List.mem_append.1 (List.mem_reverse.1 hx) with hx | hx
  · obtain ⟨hx, hf⟩ := List.mem_filter.1 hx
    cases x with
    | spread e => simp [isSlotProp] at hf
    | named n w =>
      simp only [isSlotProp, Bool.and_eq_true, bne_iff_ne] at hf
      show n ≠ p
      rintro rfl
      rcases h with h | h | h
      · exact hf.1 h
      · exact hf.2 h
      · exact h (mem_names hx)
  · obtain ⟨hx, hf⟩ := List.mem_filter.1 hx
    cases x with
    | named n w => simp [isSpread] at hf
    | spread e => exact hs e hx

/-! ## Names in slot content -/

theorem bindLets_names (sp : Option (List (Attr V) × Env V)) (lets : List Let) :
    (bindLets O sp lets).map (·.1) = lets.map (·.2) := by
  simp [bindLets, List.map_map, Function.comp_def]

/-- **A `let:` directive gives the slot prop** (legacy.slot.props): its local name has the value of the slot
    prop, evaluated now in the scope of the slot element. -/
theorem let_value {senv : Env V} {x : String} : ∀ {lets : List Let} (rest : Env V), (p, x) ∈ lets →
    (lets.map (·.2)).Nodup → look O σ (bindLets O (some (attrs, senv)) lets ++ rest) x =
      valOf O σ senv (slotProp O attrs p)
  | [], _, h, _ => by cases h
  | (q, y) :: r, rest, h, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [bindLets, List.map_cons, List.cons_append, look, envLook]
    rcases List.mem_cons.1 h with e | h
    · cases e; simp [bndVal, valOf, eval]
    · have hy : y ≠ x := fun e => hn.1 (e ▸ List.mem_map.2 ⟨_, h, rfl⟩)
      rw [ite_eq_right hy]
      exact let_value rest h hn.2

/-- **Slot content is evaluated in the scope of the parent** (legacy.slot.content-scope): every name that no
    `let:` directive declares has the value that it has in the scope of the component element. -/
theorem content_look {sp : Option (List (Attr V) × Env V)} {lets : List Let} {x : String}
    (h : x ∉ lets.map (·.2)) (rest : Env V) :
    look O σ (bindLets O sp lets ++ rest) x = look O σ rest x := by
  unfold look
  rw [Pkg10TemplateTags06.look_append O.toOps _ _ _ (by rw [bindLets_names]; exact h)]

/-- A state variable has the present value of its state cell. -/
theorem look_cell {x : String} {c : Nat} (h : env.lookup x = some (.cell c)) :
    look O σ env x = .ok ((σ[c]?).getD O.undef) := by
  induction env with
  | nil => simp at h
  | cons b env ih =>
    obtain ⟨y, b⟩ := b
    simp only [look, envLook]
    rw [List.lookup_cons] at h
    by_cases hy : y = x
    · subst hy; simp at h; subst h; simp [bndVal]
    · have : (x == y) = false := beq_eq_false_iff_ne.2 (fun e => hy e.symm)
      rw [this] at h
      rw [ite_eq_right hy]; exact ih h

/-! ## Props of a component -/

theorem propEnv_look {ps : List String} (hp : p ∈ ps) :
    look O σ (propEnv O ps attrs env) p = valOf O σ env (propOf O p attrs.reverse) := by
  induction ps with
  | nil => cases hp
  | cons q ps ih =>
    simp only [propEnv, List.map_cons, look, envLook]
    by_cases hq : q = p
    · subst hq; simp [bndVal, valOf, eval]
    · rw [ite_eq_right hq]
      exact ih ((List.mem_cons.1 hp).resolve_left (fun e => hq e.symm))

theorem stateEnv_look {x : String} : ∀ {l : List (String × Rd V V)} {own : List Nat} {env : Env V},
    x ∉ l.map (·.1) → look O σ (stateEnv env l own) x = look O σ env x
  | [], _, _, _ => by simp only [stateEnv]
  | _ :: _, [], _, _ => by simp only [stateEnv]
  | (y, e) :: r, c :: cs, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [stateEnv]
    rw [stateEnv_look h.2]
    simp only [look, envLook, ite_eq_right (fun e : y = x => h.1 e.symm)]

end

end SvelteRender.Pkg91AnnexBLegacy11
