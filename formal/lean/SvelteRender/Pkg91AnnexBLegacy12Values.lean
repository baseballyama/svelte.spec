/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the values of the names in the scopes of the model.

  * `Takes`: which value a pattern gives to a name, in the words of legacy.let.destructure: the part of the
    value at the place of the name, with the default values on the way; `dest_takes`: BindingInitialization of
    the model computes it;
  * `slotProp_attr`, `slotProp_spread`: the slot props of a slot element (sec-renderslotelement step 3), and
    `slotObj_get`: they are the properties of the slot props object that a snippet gets;
  * `let_value`: what a `let:` directive binds; `param_value`: what a parameter of a snippet binds;
  * `child_value`, `child_bound`: what the names of the props and `$$slots` are in a component instance.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Shows

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envLook bndVal)

section
variable {V : Type} (O : Ops V) (σ : List V)

/-- The result of an expression in a scope: its value, or the exception that it throws. -/
def valOf {α : Type} (env : Env V) (e : Rd V α) : Except V α := (eval O.toOps σ env e).2

/-- The value of a name in a scope, when the state cells have the values `σ`. -/
def look (env : Sco V) (x : String) : Except V V := (envLook O.toOps σ (vals env) x).2

variable {O σ}

theorem valOf_read (env : Sco V) (x : String) : valOf O σ (vals env) (.read x .ret) = look O σ env x := by
  simp only [valOf, look, eval, Rd.run]
  rcases h : envLook O.toOps σ (vals env) x with ⟨t, v | v⟩ <;> rfl

theorem run_bind {α β : Type} {ρ : String → Pkg10TemplateTags06.Res V V} (f : α → Rd V β) : ∀ e : Rd V α,
    ((e.bind f).run ρ).2 = match (e.run ρ).2 with | .ok v => ((f v).run ρ).2 | .error w => .error w
  | .ret a => rfl
  | .err e => rfl
  | .read x k => by
    simp only [Rd.bind, Rd.run]
    rcases h : ρ x with ⟨t, v | v⟩
    · rfl
    · exact run_bind f (k v)

theorem valOf_bind {α β : Type} {env : Env V} {e : Rd V α} {f : α → Rd V β} {b : β} :
    valOf O σ env (e.bind f) = .ok b ↔ ∃ a, valOf O σ env e = .ok a ∧ valOf O σ env (f a) = .ok b := by
  simp only [valOf, eval, run_bind]
  rcases (e.run (envLook O.toOps σ env)).2 with v | v <;> simp

theorem valOf_ret {α : Type} {env : Env V} {a b : α} : valOf O σ env (.ret a) = .ok b ↔ a = b := by
  simp [valOf, eval, Rd.run]

/-! ## Lookups -/

theorem look_append : ∀ (a b : Env V) (x : String), x ∉ a.map (·.1) →
    envLook O.toOps σ (a ++ b) x = envLook O.toOps σ b x := Pkg10TemplateTags06.look_append O.toOps

theorem vals_append (a b : Sco V) : vals (a ++ b) = vals a ++ vals b := by simp [vals]

theorem vals_ofVals (a : Env V) : vals (ofVals a) = a := by
  simp [vals, ofVals, List.map_map, Function.comp_def, Bd.value]

theorem names_ofVals (a : Env V) : (ofVals a).map (·.1) = a.map (·.1) := by
  simp [ofVals, List.map_map, Function.comp_def]

theorem names_vals (a : Sco V) : (vals a).map (·.1) = a.map (·.1) := by
  simp [vals, List.map_map, Function.comp_def]

/-- A name that is not bound first is read in the rest of the scope. -/
theorem look_skip {a b : Sco V} {x : String} (h : x ∉ a.map (·.1)) : look O σ (a ++ b) x = look O σ b x := by
  unfold look; rw [vals_append, look_append _ _ _ (by rw [names_vals]; exact h)]

theorem lookup_skip {α : Type} {b : List (String × α)} {x : String} : ∀ {a : List (String × α)},
    x ∉ a.map (·.1) → List.lookup x (a ++ b) = List.lookup x b
  | [], _ => rfl
  | (y, c) :: a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 h.1]
    exact lookup_skip h.2

/-- The value of a name is that of its first binding. -/
theorem look_lookup {x : String} {b : Bd V} : ∀ {env : Sco V}, List.lookup x env = some b →
    look O σ env x = (bndVal O.toOps σ b.value).2
  | [], h => by simp at h
  | (y, c) :: r, h => by
    rw [List.lookup_cons] at h
    by_cases hy : y = x
    · subst hy; simp at h; subst h; simp [look, vals, envLook]
    · rw [beq_eq_false_iff_ne.2 (fun e => hy e.symm)] at h
      have := look_lookup h
      simpa only [look, vals, List.map_cons, envLook, ite_eq_right hy] using this

/-! ## Destructuring (legacy.let.destructure) -/

/-- The value of a part of a pattern with the default value `d`, where the value to destructure has `v` at its
    place: `v`, or the default value if `v` is `undefined` and there is one. -/
inductive Part (O : Ops V) (σ : List V) (env : Env V) : Option (Rd V V) → V → V → Prop
  | none {v : V} : Part O σ env none v v
  | given {e : Rd V V} {v : V} : O.isUndef v = false → Part O σ env (some e) v v
  | default {e : Rd V V} {v w : V} : O.isUndef v = true → valOf O σ env e = .ok w → Part O σ env (some e) v w

/-- The values of the names of a pattern that a default value can read: `L` has the values of all names of the
    pattern, and `seen` are the names before the default value. -/
def before (L : List (String × V)) (seen : List String) (x : String) : Option V :=
  if x ∈ seen then L.lookup x else none

mutual
/-- `Takes O σ env ns L seen p v x u`: destructuring `v` with the pattern `p` gives the name `x` the value `u`. A
    name takes the whole value; a property `k: q` of an object pattern takes the property `k` with the pattern
    `q`; the element `q` at the position `i` of an array pattern takes the element `i` that the iteration of the
    value gives; a rest element takes an object of the other properties, or an array of the other elements. `p`
    is a part of a pattern with the names `ns`, to which it gives the values `L`; `seen` are the names before
    `p`. A default value reads these names with their values in `L`, no other name of the pattern (`within`), and
    all other names in the scope `env`. -/
inductive Takes (O : Ops V) (σ : List V) (env : Env V) (ns : List String) (L : List (String × V)) :
    List String → Pat V → V → String → V → Prop
  | name {s : List String} {x : String} {v : V} : Takes O σ env ns L s (.id x) v x v
  | prop {s : List String} {ps : Props V} {rest : Option String} {v u : V} {x : String} :
      TakesP O σ env ns L s ps v x u → Takes O σ env ns L s (.obj ps rest) v x u
  | others {s : List String} {ps : Props V} {r : String} {v : V} : Takes O σ env ns L s (.obj ps (some r)) v r
      (O.obj ((O.entries v).filter fun e => !ps.keys.contains e.1))
  | element {s : List String} {ps : Items V} {v u : V} {vs : List V} {x : String} : O.iter v = some vs →
      TakesI O σ env ns L s ps vs x u → Takes O σ env ns L s (.arr ps) v x u
/-- `Takes` for one of the properties of an object pattern. -/
inductive TakesP (O : Ops V) (σ : List V) (env : Env V) (ns : List String) (L : List (String × V)) :
    List String → Props V → V → String → V → Prop
  | here {s : List String} {k x : String} {p : Pat V} {d : Option (Rd V V)} {r : Props V} {v w u : V} :
      Part O σ env (d.map (within O ns (before L s))) (O.get v k) w → Takes O σ env ns L s p w x u →
      TakesP O σ env ns L s (.cons k p d r) v x u
  | there {s : List String} {k x : String} {p : Pat V} {d : Option (Rd V V)} {r : Props V} {v u : V} :
      TakesP O σ env ns L (s ++ p.names) r v x u → TakesP O σ env ns L s (.cons k p d r) v x u
/-- `Takes` for one of the elements of an array pattern, where `vs` are the elements of the value from this
    position on; a missing element is `undefined`. -/
inductive TakesI (O : Ops V) (σ : List V) (env : Env V) (ns : List String) (L : List (String × V)) :
    List String → Items V → List V → String → V → Prop
  | here {s : List String} {x : String} {p : Pat V} {d : Option (Rd V V)} {r : Items V} {vs : List V} {w u : V} :
      Part O σ env (d.map (within O ns (before L s))) (vs.headD O.undef) w → Takes O σ env ns L s p w x u →
      TakesI O σ env ns L s (.cons p d r) vs x u
  | there {s : List String} {x : String} {p : Pat V} {d : Option (Rd V V)} {r : Items V} {vs : List V} {u : V} :
      TakesI O σ env ns L (s ++ p.names) r vs.tail x u → TakesI O σ env ns L s (.cons p d r) vs x u
  | skip {s : List String} {x : String} {r : Items V} {vs : List V} {u : V} :
      TakesI O σ env ns L s r vs.tail x u → TakesI O σ env ns L s (.hole r) vs x u
  | left {s : List String} {x : String} {p : Pat V} {vs : List V} {u : V} :
      Takes O σ env ns L s p (O.arr vs) x u → TakesI O σ env ns L s (.rest p) vs x u
end

theorem takes_name {env : Env V} {ns s : List String} {L : List (String × V)} {x y : String} {v u : V}
    (h : Takes O σ env ns L s (.id x) v y u) : y = x ∧ u = v := by
  cases h; exact ⟨rfl, rfl⟩

/-- The names before a part have the values that were computed for them. -/
theorem before_eq (acc rest : List (String × V)) :
    before (acc ++ rest) (acc.map (·.1)) = (acc.lookup ·) := by
  funext x
  induction acc with
  | nil => simp [before]
  | cons a acc ih =>
    obtain ⟨y, u⟩ := a
    simp only [before, List.map_cons, List.cons_append, List.lookup_cons, List.mem_cons] at ih ⊢
    by_cases h : x = y
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h]; simpa only [h, false_or] using ih

theorem orDefault_part {env : Env V} {d : Option (Rd V V)} {v w : V}
    (h : valOf O σ env (orDefault O d v) = .ok w) : Part O σ env d v w := by
  cases d with
  | none => cases valOf_ret.1 h; exact .none
  | some e =>
    simp only [orDefault] at h
    split at h
    · rename_i hu; exact .default hu h
    · rename_i hu; cases valOf_ret.1 h; exact .given (by simpa using hu)

mutual
/-- **Destructuring** (legacy.let.destructure): when BindingInitialization of a pattern completes, it gives
    exactly the names of the pattern, and each has the value that `Takes` says, default values included; `post`
    are the values of the names after this part. -/
theorem dest_takes {env : Env V} {ns : List String} : ∀ (p : Pat V) {acc : List (String × V)} {v : V}
    {l : List (String × V)}, valOf O σ env (dest O ns acc p v) = .ok l → l.map (·.1) = p.names ∧
      ∀ post, ∀ e ∈ l, Takes O σ env ns (acc ++ (l ++ post)) (acc.map (·.1)) p v e.1 e.2
  | .id x, acc, v, l, h => by
    simp only [dest] at h
    cases valOf_ret.1 h
    exact ⟨rfl, fun _ e he => by cases List.mem_singleton.1 he; exact .name⟩
  | .obj ps rest, acc, v, l, h => by
    simp only [dest] at h
    split at h
    · simp [valOf, eval, Rd.run] at h
    · obtain ⟨a, h1, h2⟩ := valOf_bind.1 h
      cases valOf_ret.1 h2
      obtain ⟨n1, t1⟩ := destP_takes ps h1
      refine ⟨by cases rest <;> simp [Pat.names, n1], fun post e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · rw [List.append_assoc]; exact .prop (t1 _ e he)
      · cases rest with
        | none => simp at he
        | some r => simp at he; subst he; simpa using Takes.others
  | .arr ps, acc, v, l, h => by
    simp only [dest] at h
    split at h
    · simp [valOf, eval, Rd.run] at h
    · rename_i vs hv
      obtain ⟨n1, t1⟩ := destI_takes ps h
      exact ⟨by simp [Pat.names, n1], fun post e he => .element hv (t1 post e he)⟩
theorem destP_takes {env : Env V} {ns : List String} : ∀ (ps : Props V) {acc : List (String × V)} {v : V}
    {l : List (String × V)}, valOf O σ env (destP O ns acc ps v) = .ok l → l.map (·.1) = ps.names ∧
      ∀ post, ∀ e ∈ l, TakesP O σ env ns (acc ++ (l ++ post)) (acc.map (·.1)) ps v e.1 e.2
  | .nil, acc, v, l, h => by
    simp only [destP] at h; cases valOf_ret.1 h; exact ⟨rfl, fun _ _ h => by cases h⟩
  | .cons k p d r, acc, v, l, h => by
    simp only [destP] at h
    obtain ⟨w, h1, h⟩ := valOf_bind.1 h
    obtain ⟨a, h2, h⟩ := valOf_bind.1 h
    obtain ⟨b, h3, h⟩ := valOf_bind.1 h
    cases valOf_ret.1 h
    obtain ⟨n1, t1⟩ := dest_takes p h2
    obtain ⟨n2, t2⟩ := destP_takes r h3
    refine ⟨by simp [Props.names, n1, n2], fun post e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · refine .here (by rw [before_eq]; exact orDefault_part h1) ?_
      rw [List.append_assoc]; exact t1 _ e he
    · refine .there ?_
      have := t2 post e he
      rw [List.map_append, n1] at this
      simpa only [List.append_assoc] using this
theorem destI_takes {env : Env V} {ns : List String} : ∀ (ps : Items V) {acc : List (String × V)} {vs : List V}
    {l : List (String × V)}, valOf O σ env (destI O ns acc ps vs) = .ok l → l.map (·.1) = ps.names ∧
      ∀ post, ∀ e ∈ l, TakesI O σ env ns (acc ++ (l ++ post)) (acc.map (·.1)) ps vs e.1 e.2
  | .nil, acc, vs, l, h => by
    simp only [destI] at h; cases valOf_ret.1 h; exact ⟨rfl, fun _ _ h => by cases h⟩
  | .hole r, acc, vs, l, h => by
    simp only [destI] at h
    obtain ⟨n1, t1⟩ := destI_takes r h
    exact ⟨n1, fun post e he => .skip (t1 post e he)⟩
  | .rest p, acc, vs, l, h => by
    simp only [destI] at h
    obtain ⟨n1, t1⟩ := dest_takes p h
    exact ⟨n1, fun post e he => .left (t1 post e he)⟩
  | .cons p d r, acc, vs, l, h => by
    simp only [destI] at h
    obtain ⟨w, h1, h⟩ := valOf_bind.1 h
    obtain ⟨a, h2, h⟩ := valOf_bind.1 h
    obtain ⟨b, h3, h⟩ := valOf_bind.1 h
    cases valOf_ret.1 h
    obtain ⟨n1, t1⟩ := dest_takes p h2
    obtain ⟨n2, t2⟩ := destI_takes r h3
    refine ⟨by simp [Items.names, n1, n2], fun post e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · refine .here (by rw [before_eq]; exact orDefault_part h1) ?_
      rw [List.append_assoc]; exact t1 _ e he
    · refine .there ?_
      have := t2 post e he
      rw [List.map_append, n1] at this
      simpa only [List.append_assoc] using this
end

/-! Destructuring completes when the value has the shape of the pattern (`Fits`), so the values of
`dest_takes` exist. -/

mutual
/-- The value `v` can be destructured with the pattern: it has properties for an object pattern and elements for
    an array pattern, the default values that are used do not throw, and the same holds for the parts. `acc` are
    the values of the names before this part, which the default values can read. -/
def Fits (O : Ops V) (σ : List V) (env : Env V) (ns : List String) : List (String × V) → Pat V → V → Prop
  | _, .id _, _ => True
  | acc, .obj ps _, v => O.nullish v = false ∧ FitsP O σ env ns acc ps v
  | acc, .arr ps, v => ∃ vs, O.iter v = some vs ∧ FitsI O σ env ns acc ps vs
/-- `Fits` for the properties of an object pattern. -/
def FitsP (O : Ops V) (σ : List V) (env : Env V) (ns : List String) : List (String × V) → Props V → V → Prop
  | _, .nil, _ => True
  | acc, .cons k p d r, v => ∃ w, Part O σ env (d.map (within O ns (acc.lookup ·))) (O.get v k) w ∧
      Fits O σ env ns acc p w ∧ ∀ a, valOf O σ env (dest O ns acc p w) = .ok a → FitsP O σ env ns (acc ++ a) r v
/-- `Fits` for the elements of an array pattern. -/
def FitsI (O : Ops V) (σ : List V) (env : Env V) (ns : List String) : List (String × V) → Items V → List V → Prop
  | _, .nil, _ => True
  | acc, .hole r, vs => FitsI O σ env ns acc r vs.tail
  | acc, .rest p, vs => Fits O σ env ns acc p (O.arr vs)
  | acc, .cons p d r, vs => ∃ w, Part O σ env (d.map (within O ns (acc.lookup ·))) (vs.headD O.undef) w ∧
      Fits O σ env ns acc p w ∧
      ∀ a, valOf O σ env (dest O ns acc p w) = .ok a → FitsI O σ env ns (acc ++ a) r vs.tail
end

theorem part_orDefault {env : Env V} {d : Option (Rd V V)} {v w : V} (h : Part O σ env d v w) :
    valOf O σ env (orDefault O d v) = .ok w := by
  cases h with
  | none => exact valOf_ret.2 rfl
  | given h => simp only [orDefault, h]; exact valOf_ret.2 rfl
  | default h h' => simp only [orDefault, h, ↓reduceIte]; exact h'

mutual
/-- Destructuring a value that fits the pattern completes. -/
theorem dest_total {env : Env V} {ns : List String} : ∀ (p : Pat V) {acc : List (String × V)} {v : V},
    Fits O σ env ns acc p v → ∃ l, valOf O σ env (dest O ns acc p v) = .ok l
  | .id x, _, v, _ => ⟨_, by simp only [dest]; exact valOf_ret.2 rfl⟩
  | .obj ps rest, _, v, h => by
    simp only [Fits] at h
    obtain ⟨l, hl⟩ := destP_total ps h.2
    simp only [dest, h.1]
    exact ⟨_, valOf_bind.2 ⟨l, hl, valOf_ret.2 rfl⟩⟩
  | .arr ps, _, v, h => by
    simp only [Fits] at h
    obtain ⟨vs, h1, h2⟩ := h
    simp only [dest, h1]
    exact destI_total ps h2
theorem destP_total {env : Env V} {ns : List String} : ∀ (ps : Props V) {acc : List (String × V)} {v : V},
    FitsP O σ env ns acc ps v → ∃ l, valOf O σ env (destP O ns acc ps v) = .ok l
  | .nil, _, v, _ => ⟨_, by simp only [destP]; exact valOf_ret.2 rfl⟩
  | .cons k p d r, _, v, h => by
    simp only [FitsP] at h
    obtain ⟨w, h1, h2, h3⟩ := h
    obtain ⟨a, ha⟩ := dest_total p h2
    obtain ⟨b, hb⟩ := destP_total r (h3 a ha)
    simp only [destP]
    exact ⟨_, valOf_bind.2 ⟨w, part_orDefault h1, valOf_bind.2 ⟨a, ha, valOf_bind.2 ⟨b, hb, valOf_ret.2 rfl⟩⟩⟩⟩
theorem destI_total {env : Env V} {ns : List String} : ∀ (ps : Items V) {acc : List (String × V)} {vs : List V},
    FitsI O σ env ns acc ps vs → ∃ l, valOf O σ env (destI O ns acc ps vs) = .ok l
  | .nil, _, vs, _ => ⟨_, by simp only [destI]; exact valOf_ret.2 rfl⟩
  | .hole r, _, vs, h => by
    simp only [FitsI] at h
    simp only [destI]; exact destI_total r h
  | .rest p, _, vs, h => by
    simp only [FitsI] at h
    simp only [destI]; exact dest_total p h
  | .cons p d r, _, vs, h => by
    simp only [FitsI] at h
    obtain ⟨w, h1, h2, h3⟩ := h
    obtain ⟨a, ha⟩ := dest_total p h2
    obtain ⟨b, hb⟩ := destI_total r (h3 a ha)
    simp only [destI]
    exact ⟨_, valOf_bind.2 ⟨w, part_orDefault h1, valOf_bind.2 ⟨a, ha, valOf_bind.2 ⟨b, hb, valOf_ret.2 rfl⟩⟩⟩⟩
end

theorem lookup_mem {α : Type} {x : String} : ∀ {l : List (String × α)}, x ∈ l.map (·.1) →
    ∃ u, l.lookup x = some u ∧ (x, u) ∈ l
  | [], h => by simp at h
  | (y, u) :: l, h => by
    rw [List.lookup_cons]
    by_cases hy : x = y
    · subst hy; exact ⟨u, by simp, .head _⟩
    · rw [beq_eq_false_iff_ne.2 hy]
      obtain ⟨w, h1, h2⟩ := lookup_mem ((List.mem_cons.1 h).resolve_left hy)
      exact ⟨w, h1, .tail _ h2⟩

/-- The scope in which the default values of a pattern are evaluated: the scope `env` of the directive or of the
    snippet, with the value to destructure under the name `""`, which no expression can use
    (`patScope_look`). -/
def patScope (src : Rd V V) (senv env : Env V) : Env V := ("", .thunk true src senv) :: env

theorem patScope_look {src : Rd V V} {senv env : Env V} {x : String} (h : x ≠ "") :
    envLook O.toOps σ (patScope src senv env) x = envLook O.toOps σ env x := by
  simp only [patScope, envLook, ite_eq_right h.symm]

/-- `x` gets the value `u` from the pattern `p` and the value that `src` has in the scope `senv`: `src` has a
    value, the names of the pattern have values `L`, each the one that the pattern takes for it, and `u` is that
    of `x`. -/
def Gets (O : Ops V) (σ : List V) (p : Pat V) (src : Rd V V) (senv env : Env V) (x : String) (u : V) : Prop :=
  ∃ v L, valOf O σ senv src = .ok v ∧ L.map (·.1) = p.names ∧
    (∀ e ∈ L, Takes O σ (patScope src senv env) p.names L [] p v e.1 e.2) ∧ (x, u) ∈ L

theorem gets_name {x y : String} {src : Rd V V} {senv env : Env V} {u : V}
    (h : Gets O σ (.id x) src senv env y u) : valOf O σ senv src = .ok u := by
  obtain ⟨v, L, h1, -, h2, h3⟩ := h; cases (takes_name (h2 _ h3)).2; exact h1

theorem read_src {src : Rd V V} {senv env : Env V} {β : Type} (f : V → Rd V β) {b : β} :
    valOf O σ (patScope src senv env) (.read "" f) = .ok b ↔
      ∃ v, valOf O σ senv src = .ok v ∧ valOf O σ (patScope src senv env) (f v) = .ok b := by
  have : (Rd.read "" f : Rd V β) = (Rd.read "" .ret : Rd V V).bind f := rfl
  rw [this, valOf_bind]
  have e : valOf O σ (patScope src senv env) (.read "" .ret) = valOf O σ senv src := by
    simp only [valOf, eval, Rd.run, patScope, envLook, bndVal, ↓reduceIte]
    rcases (src.run (envLook O.toOps σ senv)).2 with v | v <;> rfl
  rw [e]

theorem binds_names (p : Pat V) (src : Rd V V) (senv env : Env V) :
    (binds O p src senv env).map (·.1) = p.names := by
  simp [binds, List.map_map, Function.comp_def]

/-- A name of a pattern has the value that the pattern takes from the current value of its source. -/
theorem binds_look {p : Pat V} {src : Rd V V} {senv env : Env V} {x : String} (hx : x ∈ p.names)
    (rest : Env V) :
    (envLook O.toOps σ (binds O p src senv env ++ rest) x).2 =
      valOf O σ (patScope src senv env) (select O p x) := by
  unfold binds
  generalize p.names = l at hx
  induction l with
  | nil => cases hx
  | cons y l ih =>
    simp only [List.map_cons, List.cons_append, envLook]
    by_cases hy : y = x
    · subst hy; simp only [↓reduceIte, bndVal]; rfl
    · rw [ite_eq_right hy]; exact ih ((List.mem_cons.1 hx).resolve_left fun e => hy e.symm)

theorem select_gets {p : Pat V} {src : Rd V V} {senv env : Env V} {x : String} (hx : x ∈ p.names) {u : V}
    (h : valOf O σ (patScope src senv env) (select O p x) = .ok u) : Gets O σ p src senv env x u := by
  obtain ⟨v, h1, h2⟩ := (read_src _).1 h
  obtain ⟨l, h3, h4⟩ := valOf_bind.1 h2
  cases valOf_ret.1 h4
  obtain ⟨n, t⟩ := dest_takes p h3
  obtain ⟨w, e1, e2⟩ := lookup_mem (n ▸ hx)
  rw [e1]
  exact ⟨v, l, h1, n, by simpa using t [], e2⟩

/-- When the source has a value that fits the pattern, every name of the pattern has a value. -/
theorem select_total {p : Pat V} {src : Rd V V} {senv env : Env V} (x : String) {v : V}
    (h1 : valOf O σ senv src = .ok v) (h2 : Fits O σ (patScope src senv env) p.names [] p v) :
    ∃ u, valOf O σ (patScope src senv env) (select O p x) = .ok u := by
  obtain ⟨l, h⟩ := dest_total p h2
  exact ⟨_, (read_src _).2 ⟨v, h1, valOf_bind.2 ⟨l, h, valOf_ret.2 rfl⟩⟩⟩

/-- For a pattern that is a name, the value is that of the source, exceptions included. -/
theorem select_name {x : String} {src : Rd V V} {senv env : Env V} :
    valOf O σ (patScope src senv env) (select O (.id x) x) = valOf O σ senv src := by
  rcases h : valOf O σ senv src with w | v
  · simp only [valOf, eval, select, Rd.run, patScope, envLook, bndVal, ↓reduceIte] at h ⊢
    rw [h]
  · refine (read_src _).2 ⟨v, h, valOf_bind.2 ⟨[(x, v)], ?_, ?_⟩⟩
    · simp only [dest]; exact valOf_ret.2 rfl
    · exact valOf_ret.2 (by simp)

/-! ## Slot props (sec-renderslotelement step 3) -/

/-- The names of the attributes that are not spread attributes. -/
def names (attrs : List (Attr V)) : List String :=
  attrs.filterMap fun | .named n _ => some n | .spread _ => none

/-- An attribute that does not give the property `p`: another name, or a spread attribute whose value has
    no property `p`. -/
def Skips (O : Ops V) (σ : List V) (env : Env V) (p : String) : Attr V → Prop
  | .named n _ => n ≠ p
  | .spread e => ∃ w, valOf O σ env e = .ok w ∧ (O.entries w).lookup p = none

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

theorem names_filter {attrs : List (Attr V)} (f : Attr V → Bool) (hn : (names attrs).Nodup) :
    (names (attrs.filter f)).Nodup :=
  (List.Sublist.filterMap _ List.filter_sublist).nodup hn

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

variable {attrs : List (Attr V)} {env : Env V} {p : String}

/-- A slot prop is the value of the attribute with its name, when the name is not `name` or `slot` and no spread
    attribute has the property (legacy.slot.props). -/
theorem slotProp_attr (hn : (names attrs).Nodup) {v : AV V} (h : .named p v ∈ attrs) (h1 : p ≠ "name")
    (h2 : p ≠ "slot") (hs : ∀ e, .spread e ∈ attrs → Skips O σ env p (.spread e)) :
    valOf O σ env (slotProp O attrs p) = valOf O σ env (avRd O v) := by
  have hm : .named p v ∈ attrs.filter isSlotProp := List.mem_filter.2 ⟨h, by simp [isSlotProp, h1, h2]⟩
  obtain ⟨a, b, e, ha⟩ := reverse_split (names_filter _ hn) hm
  rw [slotProp, slotDefs, List.reverse_append, e, ← List.append_assoc, propOf_skip]
  · simp [propOf]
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

/-- The last spread attribute that has the property gives the slot prop, whatever attribute has the same name
    (legacy.slot.props). -/
theorem slotProp_spread {a b : List (Attr V)} {e : Rd V V} {w u : V} (ha : attrs = a ++ .spread e :: b)
    (h1 : valOf O σ env e = .ok w) (h2 : (O.entries w).lookup p = some u)
    (hb : ∀ e, .spread e ∈ b → Skips O σ env p (.spread e)) :
    valOf O σ env (slotProp O attrs p) = .ok u := by
  subst ha
  have : (List.filter isSpread (a ++ .spread e :: b)).reverse =
      (List.filter isSpread b).reverse ++ .spread e :: (List.filter isSpread a).reverse := by
    have : List.filter isSpread (.spread e :: b) = .spread e :: List.filter isSpread b := by
      rw [List.filter_cons]; rfl
    rw [List.filter_append, this, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  rw [slotProp, slotDefs, List.reverse_append, this, List.append_assoc, propOf_skip, List.cons_append]
  · simp only [propOf]
    exact valOf_bind.2 ⟨w, h1, by rw [h2]; exact valOf_ret.2 rfl⟩
  intro x hx
  obtain ⟨hx, hf⟩ := List.mem_filter.1 (List.mem_reverse.1 hx)
  cases x with
  | named n w => simp [isSpread] at hf
  | spread e => exact hb e hx

theorem lookup_append' {α : Type} {x : String} : ∀ (a b : List (String × α)),
    (a ++ b).lookup x = (a.lookup x).or (b.lookup x)
  | [], _ => by simp
  | (y, u) :: a, b => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    split
    · simp
    · exact lookup_append' a b

theorem entriesOf_prop : ∀ {ds : List (Attr V)} {l : List (String × V)},
    valOf O σ env (entriesOf O ds) = .ok l → valOf O σ env (propOf O p ds) = .ok ((l.lookup p).getD O.undef)
  | [], l, h => by simp only [entriesOf] at h; cases valOf_ret.1 h; exact valOf_ret.2 (by simp)
  | .named n v :: ds, l, h => by
    simp only [entriesOf] at h
    obtain ⟨w, h1, h⟩ := valOf_bind.1 h
    obtain ⟨r, h2, h⟩ := valOf_bind.1 h
    cases valOf_ret.1 h
    simp only [propOf, List.lookup_cons]
    by_cases hn : n = p
    · subst hn; simpa using h1
    · rw [ite_eq_right hn, beq_eq_false_iff_ne.2 fun e => hn e.symm]; exact entriesOf_prop h2
  | .spread e :: ds, l, h => by
    simp only [entriesOf] at h
    obtain ⟨w, h1, h⟩ := valOf_bind.1 h
    obtain ⟨r, h2, h⟩ := valOf_bind.1 h
    cases valOf_ret.1 h
    simp only [propOf, lookup_append']
    refine valOf_bind.2 ⟨w, h1, ?_⟩
    cases (O.entries w).lookup p with
    | some u => exact valOf_ret.2 (by simp)
    | none => simpa using entriesOf_prop h2

/-- **The slot props object**: its property `p` is the slot prop `p`, for every name (legacy.slot.interop-snippet,
    legacy.slot.props). -/
theorem slotObj_get (hO : O.Lawful) {v : V} (h : valOf O σ env (slotObj O attrs) = .ok v) (p : String) :
    valOf O σ env (slotProp O attrs p) = .ok (O.get v p) := by
  obtain ⟨l, h1, h2⟩ := valOf_bind.1 h
  cases valOf_ret.1 h2
  rw [slotProp, entriesOf_prop h1, Ops.get, hO.obj]

theorem entriesOf_total : ∀ {ds : List (Attr V)},
    (∀ n v, .named n v ∈ ds → ∃ w, valOf O σ env (avRd O v) = .ok w) →
    (∀ e, .spread e ∈ ds → ∃ w, valOf O σ env e = .ok w) → ∃ l, valOf O σ env (entriesOf O ds) = .ok l
  | [], _, _ => ⟨_, valOf_ret.2 rfl⟩
  | .named n v :: ds, h1, h2 => by
    obtain ⟨w, hw⟩ := h1 n v (.head _)
    obtain ⟨l, hl⟩ := entriesOf_total (fun n v h => h1 n v (.tail _ h)) fun e h => h2 e (.tail _ h)
    exact ⟨_, valOf_bind.2 ⟨w, hw, valOf_bind.2 ⟨l, hl, valOf_ret.2 rfl⟩⟩⟩
  | .spread e :: ds, h1, h2 => by
    obtain ⟨w, hw⟩ := h2 e (.head _)
    obtain ⟨l, hl⟩ := entriesOf_total (fun n v h => h1 n v (.tail _ h)) fun e h => h2 e (.tail _ h)
    exact ⟨_, valOf_bind.2 ⟨w, hw, valOf_bind.2 ⟨l, hl, valOf_ret.2 rfl⟩⟩⟩

/-- The slot props object has a value whenever the attributes of the slot element, other than `name` and `slot`,
    and its spread attributes have values. -/
theorem slotObj_total (h1 : ∀ n v, .named n v ∈ attrs → n ≠ "name" → n ≠ "slot" →
      ∃ w, valOf O σ env (avRd O v) = .ok w)
    (h2 : ∀ e, .spread e ∈ attrs → ∃ w, valOf O σ env e = .ok w) :
    ∃ v, valOf O σ env (slotObj O attrs) = .ok v := by
  obtain ⟨l, hl⟩ := entriesOf_total (O := O) (σ := σ) (env := env) (ds := slotDefs attrs) (fun n v h => by
    simp only [slotDefs, List.mem_reverse, List.mem_append, List.mem_filter, isSpread, isSlotProp, Bool.and_eq_true,
      bne_iff_ne, Bool.false_eq_true, and_false, or_false] at h
    exact h1 n v h.1 h.2.1 h.2.2) (fun e h => by
    simp only [slotDefs, List.mem_reverse, List.mem_append, List.mem_filter, isSpread, isSlotProp,
      Bool.false_eq_true, and_false, false_or, and_true] at h
    exact h2 e h)
  exact ⟨_, valOf_bind.2 ⟨l, hl, valOf_ret.2 rfl⟩⟩

/-! ## `let:` directives and parameters of snippets -/

/-- The names that directives declare. -/
def declared (lets : List (Let V)) : List String := lets.flatMap fun l => l.2.names

theorem bindLets_names (sp : Option (List (Attr V) × Env V)) (env : Env V) : ∀ lets : List (Let V),
    (bindLets O sp env lets).map (·.1) = declared lets
  | [] => rfl
  | (n, p) :: r => by
    have := bindLets_names sp env r
    simp only [declared] at this
    cases sp <;> simp [bindLets, declared, binds_names, this]

/-- What a name of a `let:` directive reads: the part that the pattern takes from the slot prop, which is
    evaluated in the scope of the slot element. -/
theorem bindLets_look {sattrs : List (Attr V)} {senv env : Env V} {n : String} {p : Pat V} {y : String}
    (hy : y ∈ p.names) : ∀ {lets : List (Let V)} (rest : Env V), (n, p) ∈ lets → (declared lets).Nodup →
    (envLook O.toOps σ (bindLets O (some (sattrs, senv)) env lets ++ rest) y).2 =
      valOf O σ (patScope (slotProp O sattrs n) senv env) (select O p y)
  | [], _, h, _ => by cases h
  | (m, q) :: r, rest, h, hn => by
    simp only [declared, List.flatMap_cons, List.nodup_append] at hn
    simp only [bindLets, List.append_assoc]
    rcases List.mem_cons.1 h with e | h
    · cases e; exact binds_look hy _
    · rw [look_append _ _ _ (by
        rw [binds_names]
        exact fun hq => hn.2.2 y hq y (List.mem_flatMap.2 ⟨_, h, hy⟩) rfl)]
      exact bindLets_look hy rest h hn.2.1

/-- **A `let:` directive** (sec-let-directive-runtime): in a scope that starts with the bindings of directives,
    a name `y` of `let:n={p}` has the value that `p` takes for it from the slot prop `n`. -/
theorem let_value {sattrs : List (Attr V)} {senv env : Env V} {n : String} {p : Pat V} {y : String}
    {lets : List (Let V)} {rest : Sco V} {u : V} (hl : (n, p) ∈ lets) (hy : y ∈ p.names)
    (hd : (declared lets).Nodup)
    (h : look O σ (ofVals (bindLets O (some (sattrs, senv)) env lets) ++ rest) y = .ok u) :
    Gets O σ p (slotProp O sattrs n) senv env y u := by
  unfold look at h
  rw [vals_append, vals_ofVals, bindLets_look hy _ hl hd] at h
  exact select_gets hy h

/-- For `let:n={y}` and `let:y`, the value is that of the slot prop, exceptions included. -/
theorem let_value_name {sattrs : List (Attr V)} {senv env : Env V} {n y : String} {lets : List (Let V)}
    {rest : Sco V} (hl : (n, .id y) ∈ lets) (hd : (declared lets).Nodup) :
    look O σ (ofVals (bindLets O (some (sattrs, senv)) env lets) ++ rest) y =
      valOf O σ senv (slotProp O sattrs n) := by
  unfold look
  rw [vals_append, vals_ofVals, bindLets_look (by simp [Pat.names]) _ hl hd, select_name]

/-- A name that no directive declares is read in the scope around it. -/
theorem let_other {sp : Option (List (Attr V) × Env V)} {env : Env V} {lets : List (Let V)} {rest : Sco V}
    {y : String} (h : y ∉ declared lets) :
    look O σ (ofVals (bindLets O sp env lets) ++ rest) y = look O σ rest y :=
  look_skip (by rw [names_ofVals, bindLets_names]; exact h)

theorem bindParams_names (tag env : Env V) : ∀ (ps : List (Pat V)) (args : List (Rd V V)),
    (bindParams O tag env ps args).map (·.1) = ps.flatMap Pat.names
  | [], _ => rfl
  | p :: ps, args => by simp [bindParams, binds_names, bindParams_names tag env ps]

/-- What a name of a parameter reads: the part that its pattern takes from the argument at the position of the
    parameter, or from `undefined` if there is none. -/
theorem bindParams_look {tag env : Env V} {y : String} {q : Pat V} (hy : y ∈ q.names) :
    ∀ {ps : List (Pat V)} {args : List (Rd V V)} {i : Nat} {rest : Env V}, ps[i]? = some q →
    (ps.flatMap Pat.names).Nodup → (envLook O.toOps σ (bindParams O tag env ps args ++ rest) y).2 =
      valOf O σ (patScope ((args[i]?).getD (.ret O.undef)) tag env) (select O q y)
  | [], _, _, _, h, _ => by simp at h
  | p :: ps, args, i, rest, h, hn => by
    simp only [List.flatMap_cons, List.nodup_append] at hn
    simp only [bindParams, List.append_assoc]
    cases i with
    | zero =>
      simp at h; subst h
      rw [binds_look hy]
      have : args.headD (.ret O.undef) = (args[0]?).getD (.ret O.undef) := by cases args <;> rfl
      rw [this]
    | succ i =>
      simp at h
      rw [look_append _ _ _ (by
        rw [binds_names]
        exact fun hq => hn.2.2 y hq y (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? h, hy⟩) rfl)]
      have : args.tail[i]? = args[i + 1]? := by cases args <;> simp
      rw [← this]; exact bindParams_look hy h hn.2.1

/-- What a pattern `p` says about the result `r` of reading its name `y`, where the value to destructure is that of
    `src` in the scope `senv`, and default values are evaluated in the scope `env`: a value is the one that the
    pattern takes from the value (`Gets`, `Takes`), and there is a value whenever `src` has one that fits the
    pattern (`Fits`). For a `let:` directive, `src` is the slot prop and `senv` the scope of the slot element. -/
def LetRead (O : Ops V) (σ : List V) (p : Pat V) (src : Rd V V) (senv env : Env V) (y : String)
    (r : Except V V) : Prop :=
  (∀ u, r = .ok u → Gets O σ p src senv env y u) ∧
    ((∃ v, valOf O σ senv src = .ok v ∧ Fits O σ (patScope src senv env) p.names [] p v) → ∃ u, r = .ok u)

theorem select_read {p : Pat V} {src : Rd V V} {senv env : Env V} {y : String} (hy : y ∈ p.names) :
    LetRead O σ p src senv env y (valOf O σ (patScope src senv env) (select O p y)) :=
  ⟨fun _ hu => select_gets hy hu, fun ⟨_, h1, h2⟩ => select_total y h1 h2⟩

/-- **A parameter of a snippet** (sec-rendersnippet step 3): the names of the parameter at the position `i` have
    the values that its pattern takes from the argument `i`, or from `undefined` if there is none; they have a
    value whenever the argument has one that fits the pattern. -/
theorem param_read {tag env : Env V} {y : String} {q : Pat V} (hy : y ∈ q.names) {ps : List (Pat V)}
    {args : List (Rd V V)} {i : Nat} {rest : Env V} (h : ps[i]? = some q) (hn : (ps.flatMap Pat.names).Nodup) :
    LetRead O σ q ((args[i]?).getD (.ret O.undef)) tag env y
      (envLook O.toOps σ (bindParams O tag env ps args ++ rest) y).2 := by
  rw [bindParams_look hy h hn]; exact select_read hy

/-! ## The scope of a component instance -/

/-- The names that hide a prop of the same name in the template of a component: the variables of the script, and
    the snippet blocks of the template. -/
def hides (C : Comp V) : List String := (snipBds [] .none C.tmpl).map (·.1) ++ C.state.map (·.1)

theorem snipBds_names (env : Sco V) (up : Up V) : ∀ ns : List (Nd V),
    (snipBds env up ns).map (·.1) = (snipBds [] .none ns).map (·.1)
  | [] => rfl
  | nd :: r => by
    have := snipBds_names env up r
    cases nd <;> simp only [snipBds, List.map_cons, this]

theorem stateEnv_lookup {x : String} : ∀ {l : List (String × Rd V V)} {own : List Nat} {env : Sco V},
    x ∉ l.map (·.1) → List.lookup x (stateEnv env l own) = List.lookup x env
  | [], _, _, _ => by simp only [stateEnv]
  | _ :: _, [], _, _ => by simp only [stateEnv]
  | (y, e) :: r, c :: cs, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [stateEnv]
    rw [stateEnv_lookup h.2, List.lookup_cons, beq_eq_false_iff_ne.2 h.1]

theorem child_lookup {C : Comp V} {own : Own} {sc : Sc V} {lets : List (Let V)} {kids : List (Nd V)}
    {x : String} (h : x ∉ hides C) : List.lookup x (childSc O C own sc attrs lets kids).env =
      List.lookup x (baseEnv O C own.kid sc attrs lets kids) := by
  simp only [hides, List.mem_append, not_or] at h
  simp only [childSc, scriptEnv]
  rw [lookup_skip (by rw [snipBds_names]; exact h.1), stateEnv_lookup h.2]

/-- **A prop of a component instance** is what `propBd` says, computed in the scope of the component
    element. -/
theorem child_prop {C : Comp V} {own : Own} {sc : Sc V} {lets : List (Let V)} {kids : List (Nd V)}
    {x : String} (h : x ∉ hides C) (hx : x ∈ C.props) :
    List.lookup x (childSc O C own sc attrs lets kids).env =
      some (propBd O attrs lets kids (compSc O sc attrs lets).1.env sc.up x) := by
  rw [child_lookup h, baseEnv]
  generalize C.props = l at hx
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rw [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases hy : x = y
    · subst hy; simp
    · rw [beq_eq_false_iff_ne.2 hy]; exact ih ((List.mem_cons.1 hx).resolve_left hy)

/-- The value of `$$slots` in a component instance. -/
theorem child_slots {C : Comp V} {own : Own} {sc : Sc V} {lets : List (Let V)} {kids : List (Nd V)}
    (h : "$$slots" ∉ hides C) (hx : "$$slots" ∉ C.props) :
    look O σ (childSc O C own sc attrs lets kids).env "$$slots" =
      .ok (slotsObj O own.kid (received O sc attrs lets kids)) := by
  have : List.lookup "$$slots" (childSc O C own sc attrs lets kids).env =
      some (.val (.thunk true (.ret (slotsObj O own.kid (received O sc attrs lets kids))) [])) := by
    rw [child_lookup h, baseEnv, lookup_skip (by simpa [List.map_map, Function.comp_def] using hx)]
    simp
  rw [look_lookup this]; rfl

/-- The name that an attribute value is, if it is one. -/
def AV.name? : AV V → Option String
  | .name x => some x
  | _ => none

/-- **An attribute of a component element as a prop**: the prop `q` has the value that the attribute has in the
    scope of the component element. -/
theorem attrBd_value {sco : Sco V} (hn : (names attrs).Nodup) {q : String} {v : AV V} (h : .named q v ∈ attrs)
    (hs : ∀ e, .spread e ∉ attrs) :
    (bndVal O.toOps σ (attrBd O attrs sco q).value).2 = valOf O σ (vals sco) (avRd O v) := by
  obtain ⟨a, b, e, ha⟩ := reverse_split hn h
  have hs' : ∀ x ∈ a, ∃ n w, x = .named n w ∧ n ≠ q := fun x hx => by
    cases x with
    | named n w => exact ⟨n, w, rfl, ha _ hx n w rfl⟩
    | spread e' => exact absurd (List.mem_reverse.1 (e ▸ List.mem_append_left _ hx)) (hs e')
  have hp : passed q attrs.reverse = v.name? := by
    rw [e]; clear e ha
    induction a with
    | nil => simp only [List.nil_append, passed, ↓reduceIte]; cases v <;> rfl
    | cons x a ih =>
      obtain ⟨n, w, rfl, hne⟩ := hs' x (.head _)
      simp only [List.cons_append, passed, ite_eq_right hne]
      exact ih fun x hx => hs' x (.tail _ hx)
  have hv : valOf O σ (vals sco) (propOf O q attrs.reverse) = valOf O σ (vals sco) (avRd O v) := by
    rw [e, propOf_skip]
    · simp [propOf]
    · intro x hx; obtain ⟨n, w, rfl, hne⟩ := hs' x hx; exact hne
  unfold attrBd
  split
  · rename_i ps b' e' u' hl
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    rw [hp] at h1
    cases v <;> simp [AV.name?] at h1
    subst h1
    simp only [avRd]; rw [valOf_read, look_lookup h2]
  · rename_i hl
    obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    rw [hp] at h1
    cases v <;> simp [AV.name?] at h1
    subst h1
    simp only [avRd]; rw [valOf_read, look_lookup h2]
  · simp only [Bd.value, bndVal]; exact hv

theorem hasAttr_mem {x : String} {v : AV V} : ∀ {l : List (Attr V)}, .named x v ∈ l → hasAttr x l = true
  | .named n w :: r, h => by
    simp only [hasAttr, Bool.or_eq_true, beq_iff_eq]
    rcases List.mem_cons.1 h with e | h
    · cases e; exact .inl rfl
    · exact .inr (hasAttr_mem h)
  | .spread _ :: r, h => by
    simp only [hasAttr]
    exact hasAttr_mem ((List.mem_cons.1 h).resolve_left fun e => by cases e)

/-- The attribute `q` gives the prop `q` when no snippet block among the children has this name. -/
theorem propBd_attr {lets : List (Let V)} {kids : List (Nd V)} {sco : Sco V} {up : Up V} {q : String}
    {v : AV V} (h : .named q v ∈ attrs) (hk : snipNamed q kids = none) :
    propBd O attrs lets kids sco up q = attrBd O attrs sco q := by
  unfold propBd
  rw [hk]
  refine ite_eq_right ?_
  rintro ⟨rfl, h2, -⟩
  rw [hasAttr_mem h] at h2; cases h2

/-- **A component element with a name in an attribute**: in the instance, the prop `q` has the value of the
    attribute. -/
theorem child_value {C : Comp V} {own : Own} {sc : Sc V} {lets : List (Let V)} {kids : List (Nd V)}
    {q : String} (h : q ∉ hides C) (hx : q ∈ C.props) (hn : (names attrs).Nodup) {v : AV V}
    (ha : .named q v ∈ attrs) (hs : ∀ e, .spread e ∉ attrs) (hk : snipNamed q kids = none) :
    look O σ (childSc O C own sc attrs lets kids).env q =
      valOf O σ (vals (compSc O sc attrs lets).1.env) (avRd O v) := by
  rw [look_lookup (child_prop h hx), propBd_attr ha hk, attrBd_value hn ha hs]

end

end SvelteRender.Pkg91AnnexBLegacy12
