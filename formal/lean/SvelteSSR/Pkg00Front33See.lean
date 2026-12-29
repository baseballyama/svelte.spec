/-
  Annex D.7 (SvelteSSR), package 00-front-33: what a template shows, for any values (conformance.runtime.client, conformance.profile.hydration).

  This is `seeA` of `Pkg00Front22See.lean` and the lemmas about it that name the values `V`, `pv`, for any `Vals`. An evaluation can make objects and
  can throw, so the meaning of a template is a relation: `seeK` tells which documents an instance can show. The states of an instance come from
  `Means` (`SvelteReactivity/Pkg00Front33Mean.lean`).

  * `AlgK`, `seeK`: the constructs, with expressions of the structure. An item of an each block is a value, with its index, and not a number.
  * `bind_means`, `cond_means`, `throw_means`: a program in parts: a condition decides, and an exception ends the evaluation. In package 00-front-26 an exception
    is a value with a code (`Tidy`, `either_ok`, `throws_ok`); here it is the result of the evaluation.
  * `text_shows`, `attrs_show`, `if_shows`, `each_shows`: effects that nothing marked show what their expressions mean.
  * `each_congr`, `el_congr`, `if_congr`: the meaning of a block depends only on the branches that its value selects.
  * `Both`, `bothK`, `Both.same`: two states in which the expressions that are shown mean the same show the same documents.
  * `old_means` to `old_each`: with the values of the machine (`oldVals`) `seeK` allows what `seeA` gives.

  Clause references: sec-get, sec-updatereaction, sec-isdirty, sec-instantiatefragment, markup.expression-tag.stringify, sec-attribute-runtime-client,
  if.branch-change, sec-each-block, each.key.duplicate, reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.Pkg00Front33Mean
import SvelteSSR.Pkg00Front30Old
import SvelteSSR.Pkg00Front22See

namespace SvelteSSR.Pkg00Front33See

open SvelteSSR
open SvelteReactivity.StateExt (Prg)
open SvelteReactivity.Pkg00Front30 (Vals Worlds Calm Says Still Reads Rc RcOk Wf)
open SvelteReactivity.Pkg00Front33Mean (Means Right means_ok right_ok)
open SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-- The state of the store of `SvelteReactivity/Pkg00Front30Store.lean`. -/
abbrev StoK := SvelteReactivity.Pkg00Front30.Sto

/-! ## Programs in parts -/

section
variable {C : Type} {K : Vals C} {S : StoK C}

/-- **The value of a program in two parts** comes from a value of the first part (sec-get): for programs that only evaluate. -/
theorem bind_means {α β : Type} {p : Prg C α} {f : α → Prg C β} (hp : ∀ c, K.good c → Calm K.toWorlds c c p) (hf : ∀ a c, K.good c → Calm K.toWorlds c c (f a)) {b : β}
    (h : Means K S (p.bind f) b) : ∃ a, Means K S p a ∧ Means K S (f a) b := by
  obtain ⟨σ, c0, c2, rs, h1, h2, h3, h4⟩ := h
  obtain ⟨r1, r2, a, c1, e1, e2, rfl⟩ := h1.bind
  obtain ⟨-, g2, -⟩ := Calm.said e1 (hp c0 h2)
  obtain ⟨g3, -, -⟩ := Calm.said e2 (hf a c1 g2)
  rw [SvelteReactivity.Pkg00Front30.tracked_append] at h4
  exact ⟨a, ⟨σ, c0, c1, r1, e1, h2, K.grow_trans (K.later_grow g3) h3, fun s hs => h4 s (List.mem_append_left _ hs)⟩,
    ⟨σ, c1, c2, r2, e2, g2, h3, fun s hs => h4 s (List.mem_append_right _ hs)⟩⟩

/-- An evaluation that can throw, and what follows it if it does not. -/
def andThen {X α β : Type} (p : Prg C (Except X α)) (f : α → Prg C (Except X β)) : Prg C (Except X β) :=
  p.bind fun r => match r with
    | .ok a => f a
    | .error e => .ret (.error e)

theorem andThen_calm {X α β : Type} {p : Prg C (Except X α)} {f : α → Prg C (Except X β)} (hp : ∀ c, K.good c → Calm K.toWorlds c c p) (hf : ∀ a c, K.good c → Calm K.toWorlds c c (f a))
    (c : C) (hc : K.good c) : Calm K.toWorlds c c (andThen p f) := by
  -- the second part starts later, and what it keeps from there it keeps from the start
  have low : ∀ {γ : Type} (q : Prg C γ) (c0 c1 c2 : C), K.later c0 c1 → Calm K.toWorlds c1 c2 q → Calm K.toWorlds c0 c2 q := by
    intro γ q
    induction q with
    | ret a => exact fun c0 c1 c2 h k => ⟨K.later_trans h k.1, k.2⟩
    | get s k ih => exact fun c0 c1 c2 h q => ⟨q.1, q.2.1, fun v c' hc => ih v c0 c1 c' h (q.2.2 v c' hc)⟩
    | peek s k ih => exact fun c0 c1 c2 h q => ⟨fun e => ih _ c0 c1 c2 h (q.1 e), fun e => ⟨(q.2 e).1, fun v c' hc => ih v c0 c1 c' h ((q.2 e).2 v c' hc)⟩⟩
    | set s v k ih => exact fun c0 c1 c2 h q => ⟨q.1, q.2.1, q.2.2.1, K.later_trans h q.2.2.2.1, ih c0 c1 v h q.2.2.2.2⟩
  refine SvelteSSR.Pkg00Front30.calm_bind (fun r c' h g => ?_) (hp c hc)
  cases r with
  | ok a => exact low _ _ _ _ h (hf a c' g)
  | error e => exact ⟨h, g⟩

/-- **An exception ends the evaluation, and a value goes on** (`throws_ok`, `either_ok`): what the whole gives is the exception of the first part, or what the second part
    gives for its value. -/
theorem throw_means {X α β : Type} {p : Prg C (Except X α)} {f : α → Prg C (Except X β)} (hp : ∀ c, K.good c → Calm K.toWorlds c c p) (hf : ∀ a c, K.good c → Calm K.toWorlds c c (f a))
    {r : Except X β} (h : Means K S (andThen p f) r) : (∃ e, Means K S p (.error e) ∧ r = .error e) ∨ ∃ a, Means K S p (.ok a) ∧ Means K S (f a) r := by
  obtain ⟨x, h1, h2⟩ := bind_means hp (fun a c hc => by cases a with
    | ok a => exact hf a c hc
    | error e => exact ⟨K.later_refl _, hc⟩) h
  cases x with
  | error e => exact .inl ⟨e, h1, SvelteReactivity.Pkg00Front33Mean.means_ret h2⟩
  | ok a => exact .inr ⟨a, h1, h2⟩

/-- `c ? a : b` for expressions of the structure. -/
def condP (K : Vals C) (c a b : K.Code) : Prg C (Except K.X K.V) := andThen (K.eval c) fun v => if K.truthy v then K.eval a else K.eval b

/-- **A condition** (`pv_cond`): the value is that of the branch that the value of the condition selects; the other one is not evaluated. The states of an `{#await}` block
    and of a boundary are selected in this way (`sem_isN`, `await_shown`, `boundary_shown`). -/
theorem cond_means {c a b : K.Code} {r : Except K.X K.V} (h : Means K S (condP K c a b) r) :
    (∃ e, Means K S (K.eval c) (.error e) ∧ r = .error e) ∨ ∃ v, Means K S (K.eval c) (.ok v) ∧ Means K S (if K.truthy v then K.eval a else K.eval b) r :=
  throw_means (fun _ hc => K.eval_calm c hc) (fun v _ hc => by split; exact K.eval_calm a hc; exact K.eval_calm b hc) h

/-! ## What a template shows -/

/-- The text of an expression tag, the value of an attribute, and the items of an each block. -/
def textK (K : Vals C) (e : K.Code) : Prg C (Except K.X String) := andThen (K.eval e) K.text
def attrK (K : Vals C) (e : K.Code) : Prg C (Except K.X (Option String)) := andThen (K.eval e) K.attr
def itemsK (K : Vals C) (e : K.Code) : Prg C (Except K.X (List K.V)) := andThen (K.eval e) K.items

theorem textK_calm (e : K.Code) (c : C) (hc : K.good c) : Calm K.toWorlds c c (textK K e) := andThen_calm (fun _ hc => K.eval_calm e hc) (fun v _ hc => K.text_calm v hc) c hc
theorem attrK_calm (e : K.Code) (c : C) (hc : K.good c) : Calm K.toWorlds c c (attrK K e) := andThen_calm (fun _ hc => K.eval_calm e hc) (fun v _ hc => K.attr_calm v hc) c hc
theorem itemsK_calm (e : K.Code) (c : C) (hc : K.good c) : Calm K.toWorlds c c (itemsK K e) := andThen_calm (fun _ hc => K.eval_calm e hc) (fun v _ hc => K.items_calm v hc) c hc

end

/-- A meaning for the constructs of the machine (`Alg` of `Pkg00Front19.lean`) with the expressions of `K`; `E` is an effect and `H` a handler. `text` has the nodes that a
    String makes (a text, or the nodes of `{@html}`). An each block gives an item and its index; `keyed` is whether it has a key. -/
structure AlgK {C : Type} (K : Vals C) (E H R : Type) where
  nil : R
  cons : R → R → R
  text : (String → List (DNode Unit)) → K.Code → R
  el : EName → List (String × K.Code) → List (Hnd H) → R → R
  ifb : K.Code → R → R → R
  each : Bool → K.Code → (K.V → Nat → R) → R
  comp : List E → List E → R → R

/-- What is shown: the nodes, the effects in the order of the effect tree, and the elements with their handlers (`See`). -/
structure Shown (E H : Type) where
  dom : List (DNode Unit)
  effs : List E
  hands : Row H → List (Row H)

variable {E H : Type}

def Shown.none : Shown E H := ⟨[], [], fun _ => []⟩
def Shown.app (a b : Shown E H) : Shown E H := ⟨a.dom ++ b.dom, a.effs ++ b.effs, fun up => a.hands up ++ b.hands up⟩

/-- The items one after the other. -/
def Shown.all : List (Shown E H) → Shown E H
  | [] => .none
  | x :: xs => x.app (all xs)

/-- The attributes that an element shows: none for a value without a text (attr.runtime.nullish). -/
def attrsS (as : List (String × Option String)) : List (Str × Str) := as.filterMap fun a => a.2.map fun t => (a.1.toList, t.toList)

/-- Element by element, with the index. -/
def Each2 {α β : Type} (R : α → Nat → β → Prop) : Nat → List α → List β → Prop
  | _, [], [] => True
  | i, a :: as, b :: bs => R a i b ∧ Each2 R (i + 1) as bs
  | _, _, _ => False

/-- An attribute and what it shows. -/
def AttrR {C : Type} (K : Vals C) (S : StoK C) (a : String × K.Code) (_ : Nat) (b : String × Option String) : Prop := a.1 = b.1 ∧ Means K S (attrK K a.2) (.ok b.2)

/-- No two keys are the same (each.key.duplicate). -/
def Uniq {V : Type} (same : V → V → Bool) : List V → Prop
  | [] => True
  | v :: vs => (∀ w ∈ vs, same v w = false) ∧ Uniq same vs

/-- **What the constructs show in the state `S`** (sec-instantiatefragment): each value in the document is one that its expression means.
    For a component use it with `Vals.from`, so that the evaluations know the objects of the component. -/
def seeK {C : Type} (K : Vals C) (E H : Type) (S : StoK C) : AlgK K E H (Shown E H → Prop) where
  nil := fun x => x = .none
  cons a b := fun x => ∃ y z, a y ∧ b z ∧ x = y.app z
  text lf e := fun x => ∃ t, Means K S (textK K e) (.ok t) ∧ x = ⟨stripList (lf t), [], fun up => rowsL up (lf t)⟩
  el name as click r := fun x => ∃ y vs, r y ∧ Each2 (AttrR K S) 0 as vs ∧
    x = ⟨[.element name.ns name.name.toList (attrsS vs) [] y.dom], y.effs, fun up => ((name, click) :: up) :: y.hands ((name, click) :: up)⟩
  ifb c a b := fun x => ∃ v, Means K S (K.eval c) (.ok v) ∧ if K.truthy v then a x else b x
  each keyed e f := fun x => ∃ vs xs, Means K S (itemsK K e) (.ok vs) ∧ (keyed = true → Uniq K.keyed vs) ∧ Each2 f 0 vs xs ∧ x = .all xs
  comp pre post r := fun x => ∃ y, r y ∧ x = ⟨y.dom, pre ++ y.effs ++ post, y.hands⟩

/-! ## Effects that nothing marked -/

section
variable {C : Type} {K : Vals C} {S : StoK C}

/-- **An expression tag** (`ri_now`, `see_ok`): the text of an effect that nothing marked is one that the template shows. -/
theorem text_shows (hw : Wf K S) {lf : String → List (DNode Unit)} {e : K.Code} {r : Rc (Except K.X String)} {t : String} (h : RcOk K S (textK K e) r) (hq : r.quiet = true)
    (ht : r.val = .ok t) : (seeK K E H S).text lf e ⟨stripList (lf t), [], fun up => rowsL up (lf t)⟩ := ⟨t, ht ▸ means_ok hw h hq, rfl⟩

/-- An attribute with its effect. -/
def AttrOk (K : Vals C) (S : StoK C) (a : String × K.Code) (_ : Nat) (b : (String × Option String) × Rc (Except K.X (Option String))) : Prop :=
  a.1 = b.1.1 ∧ RcOk K S (attrK K a.2) b.2 ∧ b.2.quiet = true ∧ b.2.val = .ok b.1.2

/-- **The attributes** (`attrs_now`). -/
theorem attrs_show (hw : Wf K S) : ∀ {as : List (String × K.Code)} {rs : List ((String × Option String) × Rc (Except K.X (Option String)))} {i : Nat},
    Each2 (AttrOk K S) i as rs → Each2 (AttrR K S) i as (rs.map (·.1))
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _, h => ⟨⟨h.1.1, h.1.2.2.2 ▸ means_ok hw h.1.2.1 h.1.2.2.1⟩, attrs_show hw h.2⟩

theorem el_shows (hw : Wf K S) {name : EName} {as : List (String × K.Code)} {rs : List ((String × Option String) × Rc (Except K.X (Option String)))} {click : List (Hnd H)}
    {r : Shown E H → Prop} {y : Shown E H} (h : Each2 (AttrOk K S) 0 as rs) (hy : r y) : (seeK K E H S).el name as click r
      ⟨[.element name.ns name.name.toList (attrsS (rs.map (·.1))) [] y.dom], y.effs, fun up => ((name, click) :: up) :: y.hands ((name, click) :: up)⟩ :=
  ⟨y, _, hy, attrs_show hw h, rfl⟩

/-- **An if block** (`see_blk`, if.branch-change): the branch that the value of a block effect that nothing marked selects. -/
theorem if_shows (hw : Wf K S) {c : K.Code} {r : Rc (Except K.X K.V)} {v : K.V} {a b : Shown E H → Prop} {x : Shown E H} (h : RcOk K S (K.eval c) r) (hq : r.quiet = true)
    (hv : r.val = .ok v) (hx : if K.truthy v then a x else b x) : (seeK K E H S).ifb c a b x := ⟨v, hv ▸ means_ok hw h hq, hx⟩

/-- **An each block** (`see_blk`, sec-each-block): the items of a block effect that nothing marked, each with its value and its index. -/
theorem each_shows (hw : Wf K S) {keyed : Bool} {e : K.Code} {r : Rc (Except K.X (List K.V))} {vs : List K.V} {f : K.V → Nat → Shown E H → Prop} {xs : List (Shown E H)}
    (h : RcOk K S (itemsK K e) r) (hq : r.quiet = true) (hv : r.val = .ok vs) (hk : keyed = true → Uniq K.keyed vs) (hx : Each2 f 0 vs xs) :
    (seeK K E H S).each keyed e f (.all xs) := ⟨vs, xs, hv ▸ means_ok hw h hq, hk, hx, rfl⟩

end

/-! ## Two meanings -/

theorem each2_congr {α β : Type} {R Q : α → Nat → β → Prop} : ∀ {as : List α} {bs : List β} {i : Nat}, (∀ a ∈ as, ∀ j b, R a j b → Q a j b) → Each2 R i as bs → Each2 Q i as bs
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, _, k, h => ⟨k _ List.mem_cons_self _ _ h.1, each2_congr (fun a ha => k a (List.mem_cons_of_mem _ ha)) h.2⟩

section
variable {C : Type} {K : Vals C} {S T : StoK C}

/-- **An each block depends on the items that it has** (`sameS_each`): the meaning of an item that no value of the expression has does not matter. -/
theorem each_congr {keyed : Bool} {e : K.Code} {f g : K.V → Nat → Shown E H → Prop} (h : ∀ vs, Means K S (itemsK K e) (.ok vs) → ∀ v ∈ vs, ∀ i x, f v i x → g v i x) {x : Shown E H}
    (hx : (seeK K E H S).each keyed e f x) : (seeK K E H S).each keyed e g x := by
  obtain ⟨vs, xs, h1, h2, h3, h4⟩ := hx
  exact ⟨vs, xs, h1, h2, each2_congr (h vs h1) h3, h4⟩

/-- An if block depends on the branch that is shown (`sameS_ifb`). -/
theorem if_congr {c : K.Code} {a b a' b' : Shown E H → Prop} (h : ∀ v, Means K S (K.eval c) (.ok v) → ∀ x, (if K.truthy v then a x else b x) → if K.truthy v then a' x else b' x) {x : Shown E H}
    (hx : (seeK K E H S).ifb c a b x) : (seeK K E H S).ifb c a' b' x := by
  obtain ⟨v, h1, h2⟩ := hx
  exact ⟨v, h1, h v h1 x h2⟩

/-- An element depends on its children (`sameS_el`). -/
theorem el_congr {name : EName} {as : List (String × K.Code)} {click : List (Hnd H)} {r r' : Shown E H → Prop} (h : ∀ x, r x → r' x) {x : Shown E H}
    (hx : (seeK K E H S).el name as click r x) : (seeK K E H S).el name as click r' x := by
  obtain ⟨y, vs, h1, h2, h3⟩ := hx
  exact ⟨y, vs, h y h1, h2, h3⟩

/-- **The program has the same values in both states** (`sameV`). -/
def SameP {α : Type} (K : Vals C) (S T : StoK C) (p : Prg C α) : Prop := ∀ a, Means K S p a ↔ Means K T p a

end

/-- What a template means in two states, and that the expressions that are shown mean the same in both (`Both` of `Pkg00Front27Same.lean`). -/
structure Both (E H : Type) where
  a : Shown E H → Prop
  b : Shown E H → Prop
  ok : Prop
  same : ok → ∀ x, a x ↔ b x

/-- **The meaning in the states `S` and `T`** (`bothA`). Only the branches and the items that are shown count. -/
def bothK {C : Type} (K : Vals C) (E H : Type) (S T : StoK C) : AlgK K E H (Both E H) where
  nil := ⟨(seeK K E H S).nil, (seeK K E H T).nil, True, fun _ _ => .rfl⟩
  cons x y := ⟨(seeK K E H S).cons x.a y.a, (seeK K E H T).cons x.b y.b, x.ok ∧ y.ok, fun h u =>
    ⟨fun ⟨y1, z1, h1, h2, e⟩ => ⟨y1, z1, (x.same h.1 _).mp h1, (y.same h.2 _).mp h2, e⟩, fun ⟨y1, z1, h1, h2, e⟩ => ⟨y1, z1, (x.same h.1 _).mpr h1, (y.same h.2 _).mpr h2, e⟩⟩⟩
  text lf e := ⟨(seeK K E H S).text lf e, (seeK K E H T).text lf e, SameP K S T (textK K e), fun h _ =>
    ⟨fun ⟨t, h1, e⟩ => ⟨t, (h _).mp h1, e⟩, fun ⟨t, h1, e⟩ => ⟨t, (h _).mpr h1, e⟩⟩⟩
  el name as click r := ⟨(seeK K E H S).el name as click r.a, (seeK K E H T).el name as click r.b, (∀ a ∈ as, SameP K S T (attrK K a.2)) ∧ r.ok, fun h _ =>
    ⟨fun ⟨y, vs, h1, h2, e⟩ => ⟨y, vs, (r.same h.2 _).mp h1, each2_congr (fun a ha _ _ k => ⟨k.1, (h.1 a ha _).mp k.2⟩) h2, e⟩,
      fun ⟨y, vs, h1, h2, e⟩ => ⟨y, vs, (r.same h.2 _).mpr h1, each2_congr (fun a ha _ _ k => ⟨k.1, (h.1 a ha _).mpr k.2⟩) h2, e⟩⟩⟩
  ifb c x y := ⟨(seeK K E H S).ifb c x.a y.a, (seeK K E H T).ifb c x.b y.b, SameP K S T (K.eval c) ∧ ∀ v, Means K S (K.eval c) (.ok v) → if K.truthy v then x.ok else y.ok, fun h u => by
    have key : ∀ v, Means K S (K.eval c) (.ok v) → ((if K.truthy v then x.a u else y.a u) ↔ if K.truthy v then x.b u else y.b u) := fun v hv => by
      have := h.2 v hv
      split at this <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true]
      · exact x.same this u
      · exact y.same this u
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, (h.1 _).mp h1, (key v h1).mp h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, (h.1 _).mpr h1, (key v ((h.1 _).mpr h1)).mpr h2⟩⟩⟩
  each keyed e f := ⟨(seeK K E H S).each keyed e fun v i => (f v i).a, (seeK K E H T).each keyed e fun v i => (f v i).b,
    SameP K S T (itemsK K e) ∧ ∀ vs, Means K S (itemsK K e) (.ok vs) → ∀ v ∈ vs, ∀ i, (f v i).ok, fun h _ =>
      ⟨fun ⟨vs, xs, h1, h2, h3, h4⟩ => ⟨vs, xs, (h.1 _).mp h1, h2, each2_congr (fun v hv i x k => ((f v i).same (h.2 vs h1 v hv i) x).mp k) h3, h4⟩,
        fun ⟨vs, xs, h1, h2, h3, h4⟩ => ⟨vs, xs, (h.1 _).mpr h1, h2, each2_congr (fun v hv i x k => ((f v i).same (h.2 vs ((h.1 _).mpr h1) v hv i) x).mpr k) h3, h4⟩⟩⟩
  comp pre post r := ⟨(seeK K E H S).comp pre post r.a, (seeK K E H T).comp pre post r.b, r.ok, fun h _ =>
    ⟨fun ⟨y, h1, e⟩ => ⟨y, (r.same h _).mp h1, e⟩, fun ⟨y, h1, e⟩ => ⟨y, (r.same h _).mpr h1, e⟩⟩⟩

/-! ## The values of the present machine -/

section
variable {ns : List CE} {hn : SvelteSSR.Pkg00Front30.Closed ns} {S : StoK V} {S' : Pkg00Front22.Sto}

/-- The signals that the expression reads have the values of the store of the machine, and are right. -/
def OldOk (ns : List CE) (hn : SvelteSSR.Pkg00Front30.Closed ns) (S : StoK V) (S' : Pkg00Front22.Sto) (e : CE) : Prop :=
  ∀ c ∈ sigs S' e, Right (SvelteSSR.Pkg00Front30.oldVals ns hn) S (SvelteSSR.Pkg00Front30.num ns c)

/-- **`pv` is a value that the expression means** in the instance for the present machine (`means_ok`). -/
theorem old_means {e : CE} (hs : SvelteSSR.Pkg00Front30.Shows ns S.val S') (hk : SvelteSSR.Pkg00Front30.NoKey e) (hl : ∀ d ∈ SvelteSSR.Pkg00Front30.leaves e, d ∈ ns) (h : OldOk ns hn S S' e) :
    Means (SvelteSSR.Pkg00Front30.oldVals ns hn) S (SvelteSSR.Pkg00Front30.oP ns e) (pv S' e) := by
  have h1 := SvelteSSR.Pkg00Front30.pv_says hs S.world hk hl
  refine ⟨S.val, S.world, S.world, _, SvelteReactivity.Pkg00Front33Mean.Says.imp h1 fun _ _ x y e => ?_, trivial, Nat.le_refl _, fun s hs' => ?_⟩
  · cases (show x = y from e); exact ⟨Nat.le_refl _, trivial, fun _ => rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact ⟨rfl, h c hc⟩

/-- An evaluation followed by a result. -/
theorem means_map {C α β : Type} {K : Vals C} {S : StoK C} {p : Prg C α} {f : α → Prg C β} {a : α} {b : β} (h : Means K S p a) (hf : f a = .ret b) : Means K S (p.bind f) b := by
  obtain ⟨σ, c0, c1, rs, h1, h2, h3, h4⟩ := h
  exact ⟨σ, c0, c1, rs ++ [], h1.seq (by rw [hf]; exact .ret _ _), h2, h3, by simpa using h4⟩

/-- An expression of the machine as one of the structure. -/
def codeO (ns : List CE) (hn : SvelteSSR.Pkg00Front30.Closed ns) (e : CE) (hl : ∀ d ∈ SvelteSSR.Pkg00Front30.leaves e, d ∈ ns) : (SvelteSSR.Pkg00Front30.oldVals ns hn).Code := ⟨e, hl⟩

variable {e : CE} (hs : SvelteSSR.Pkg00Front30.Shows ns S.val S') (hk : SvelteSSR.Pkg00Front30.NoKey e) (hl : ∀ d ∈ SvelteSSR.Pkg00Front30.leaves e, d ∈ ns) (h : OldOk ns hn S S' e)
include hs hk h

theorem old_eval : Means (SvelteSSR.Pkg00Front30.oldVals ns hn) S ((SvelteSSR.Pkg00Front30.oldVals ns hn).eval (codeO ns hn e hl)) (.ok (pv S' e)) := means_map (old_means hs hk hl h) rfl

/-- **The text that `seeA` shows** is one that `seeK` allows. -/
theorem old_text : (seeK (SvelteSSR.Pkg00Front30.oldVals ns hn) E (List CAct) S).text (leaf e) (codeO ns hn e hl) ⟨((seeA S').text e).dom, [], ((seeA S').text e).hands⟩ :=
  ⟨(pv S' e).v.text, means_map (old_eval hs hk hl h) rfl, rfl⟩

/-- **The attribute**: `attrsDom` leaves out the same values. -/
theorem old_attr (n : String) : AttrR (SvelteSSR.Pkg00Front30.oldVals ns hn) S (n, codeO ns hn e hl) 0 (n, if (pv S' e).v = .undef then none else some (pv S' e).v.text) :=
  ⟨rfl, means_map (old_eval hs hk hl h) rfl⟩

/-- **The branch**. -/
theorem old_ifb {a b : See} {x y : Shown E (List CAct) → Prop} {u : Shown E (List CAct)} (hx : if (pv S' e).v.truthy then x u else y u) (hd : u.dom = (if (pv S' e).v.truthy then a else b).dom)
    (hh : u.hands = (if (pv S' e).v.truthy then a else b).hands) :
    (seeK (SvelteSSR.Pkg00Front30.oldVals ns hn) E (List CAct) S).ifb (codeO ns hn e hl) x y u ∧ u.dom = ((seeA S').ifb e a b).dom ∧ u.hands = ((seeA S').ifb e a b).hands :=
  ⟨⟨_, old_eval hs hk hl h, hx⟩, hd, hh⟩

/-- **The items** (sec-each-block): the numbers of the array, with their indices. -/
theorem old_each {keyed : Bool} {f : V → Nat → Shown E (List CAct) → Prop} {xs : List (Shown E (List CAct))} (hq : keyed = true → Uniq V.same ((pv S' e).v.items.map fun n => (⟨.num n, none⟩ : V)))
    (hx : Each2 f 0 ((pv S' e).v.items.map fun n => (⟨.num n, none⟩ : V)) xs) : (seeK (SvelteSSR.Pkg00Front30.oldVals ns hn) E (List CAct) S).each keyed (codeO ns hn e hl) f (.all xs) :=
  ⟨_, xs, means_map (old_eval hs hk hl h) rfl, hq, hx, rfl⟩

end

/-- The attributes of `seeA` and those of `seeK` are the same list. -/
theorem attrs_old (as : List (String × Val)) : attrsS (as.map fun a => (a.1, if a.2 = .undef then none else some a.2.text)) = attrsDom as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [attrsS, attrsDom, List.map_cons, List.filterMap_cons] at ih ⊢
    split <;> rename_i h <;> split at h <;> simp_all

end SvelteSSR.Pkg00Front33See
