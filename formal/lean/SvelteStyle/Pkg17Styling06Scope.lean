/-
  Annex D.8 (SvelteStyle), work package 17-styling-06, second part of the theorems: combinators
  (`descendant_iff`, `sibling_iff`: css.analysis.descendant, css.analysis.sibling), `svelte:head`
  (css.analysis.svelte-head), and the elements that the rules of the effective style sheet apply to
  (css.scope.own-elements, css.scope.only-own-elements, css.nested-style.element).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle
open SvelteStyle.Pkg17Styling05 (Distinct)
open SvelteStyle.Pkg17Styling08 (effectiveU rulesIn effCx usedOf unusedArgs propsOf argIdsRels mem_effItemsU drop_nil_rels)

/-! ## Combinators -/

/-- The combinator that ApplyCombinator reads (step 1 of sec-applycombinator). -/
def combAt (dir : Dir) (r : Rel) (sels : List Rel) (frm to : Nat) : Option Comb :=
  match dir with
  | .fwd => if frm < to then (sels[frm]?.map (fun (x : Rel) => x.comb)).getD none else none
  | .bwd => r.comb

/-- **css.analysis.descendant** (sec-applycombinator, sec-ancestorelements): for a descendant or a child
    combinator before the compound selector of an element, the rest of the selector is compared with exactly
    the elements `Up`: the element ancestors in the template, through blocks and components, and from a
    snippet block those of every render site (only the nearest on each way for `>`). The only other way to
    succeed is a rest that is global, for `>` only if there is no such element. -/
theorem descendant_iff {t : List Node} {env : Env} {fuel : Nat} {r : Rel} {sels : List Rel} {frm to : Nat} {rc : RCtx} {n : Node}
    {c : List Fr} (hn : InT t ⟨n, c⟩) {k : Comb} (hk : k = .desc ∨ k = .child) (hc : r.comb = some k) :
    (applyCombinator (searchOf t) env (fuel + 1) r sels frm to rc ⟨n, c⟩ .bwd).1 = true ↔
      (∃ p, Up t (k == .child) c p ∧ (applySelector (searchOf t) env fuel sels rc p .bwd frm to).1 = true) ∨
      ((k = .desc ∨ ∀ p, ¬ Up t true c p) ∧ everyIsGlobal env fuel sels frm to rc = true) := by
  have hup := fun adj p => ancestors_iff t adj hn p
  rw [applyCombinator.eq_def]
  rcases hk with rfl | rfl <;> simp only [hc]
  · rw [show (some Comb.desc == some Comb.child) = false from rfl, show (Comb.desc == Comb.child) = false from rfl]
    simp only [Bool.or_eq_true, List.any_map, List.any_eq_true, Function.comp, searchOf, hup]
    simp [show (Dir.bwd == Dir.bwd) = true from rfl]
  · rw [show (some Comb.child == some Comb.child) = true from rfl, show (Comb.child == Comb.child) = true from rfl]
    simp only [Bool.or_eq_true, List.any_map, List.any_eq_true, Function.comp, searchOf, hup]
    have he : (ancestorElements t c true).isEmpty = true ↔ ∀ p, ¬ Up t true c p := by
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      exact forall_congr' fun p => not_congr (hup true p)
    simp [he, show (Dir.bwd == Dir.bwd) = true from rfl]

/-- **css.analysis.sibling** (sec-applycombinator, sec-possibleelementsiblings): for a `+` or `~` combinator,
    in the direction of the search (`~backward~` for the subject, `~forward~` for a relative selector of
    `:has(...)`), the rest of the selector is compared with exactly what `Beyond` finds: elements in the
    fragments of blocks and in other iterations, in the children of components and in the snippets that render
    tags and components may render, up to the first node that is always there for `+`; a node with unknown
    content (`none`) matches a rest that is one global relative selector. The only other way to succeed is
    a global rest before an element without element ancestors. -/
theorem sibling_iff {t : List Node} {env : Env} {fuel : Nat} {r : Rel} {sels : List Rel} {frm to : Nat} {rc : RCtx} {n : Node}
    {c : List Fr} (hn : InT t ⟨n, c⟩) {dir : Dir} {k : Comb} (hk : k = .next ∨ k = .sub) (hc : combAt dir r sels frm to = some k) :
    (applyCombinator (searchOf t) env (fuel + 1) r sels frm to rc ⟨n, c⟩ dir).1 = true ↔
      (∃ p, Beyond t dir (k == .next) c (some p) ∧ (applySelector (searchOf t) env fuel sels rc p dir frm to).1 = true) ∨
      (Beyond t dir (k == .next) c none ∧ to - frm = 1 ∧ ∃ q, sels[frm]? = some q ∧ q.isGlobal = true) ∨
      (dir = .bwd ∧ pathElements c = [] ∧ everyIsGlobal env fuel sels frm to rc = true) := by
  have hb := fun adj x => siblings_iff t dir adj hn x
  have hd : (dir == Dir.bwd) = true ↔ dir = .bwd := by cases dir <;> simp <;> decide
  unfold combAt at hc
  rw [applyCombinator.eq_def]
  have hadj : (some k == some Comb.next) = (k == .next) := by cases k <;> rfl
  have key : ∀ adj : Bool, (((possibleSiblings t dir adj c).map fun s => match s with
      | none => (to - frm == 1 && (sels[frm]?.map Rel.isGlobal).getD false, ({} : Marks))
      | some p => applySelector (searchOf t) env fuel sels rc p dir frm to).any (·.1) = true ↔
      (∃ p, Beyond t dir adj c (some p) ∧ (applySelector (searchOf t) env fuel sels rc p dir frm to).1 = true) ∨
      (Beyond t dir adj c none ∧ to - frm = 1 ∧ ∃ q, sels[frm]? = some q ∧ q.isGlobal = true)) := by
    intro adj
    rw [List.any_map, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h⟩
      have hx := (hb adj x).mp hx
      cases x with
      | some p => exact .inl ⟨p, hx, h⟩
      | none =>
        simp only [Function.comp, Bool.and_eq_true, beq_iff_eq] at h
        refine .inr ⟨hx, h.1, ?_⟩
        cases hq : sels[frm]? with
        | none => simp [hq] at h
        | some q => exact ⟨q, rfl, by simpa [hq] using h.2⟩
    · rintro (⟨p, h1, h2⟩ | ⟨h1, h2, q, h3, h4⟩)
      · exact ⟨some p, (hb adj _).mpr h1, h2⟩
      · exact ⟨none, (hb adj _).mpr h1, by simp [h2, h3, h4]⟩
  rcases hk with rfl | rfl <;> cases dir <;> simp only at hc <;> simp only [hc, searchOf] <;> rw [Bool.or_eq_true, ← or_assoc] <;>
    refine or_congr (key _) ?_ <;> simp only [Bool.and_eq_true, hd, List.isEmpty_iff, and_assoc]

/-! ## What the searches reach -/

/-- **The content of `svelte:head` stands apart** (sec-css-analysis-template): `svelte:head` is at the top level
    of the component (sec-svelte-head-early-errors), and it contains no snippet block and nothing that may
    render a snippet of the component. Without it css.analysis.svelte-head does not hold for elements before a
    combinator, in the specification and in the reference (`Pkg17Styling06Examples.lean`). -/
structure HeadApart (t : List Node) : Prop where
  top : ∀ k c, InT t ⟨.head k, c⟩ → ∃ j, c = [⟨.root t, 0, j⟩]
  noSnippet : ∀ a, InT t a → inHead a.ctx = true → (∀ s nm k, a.node ≠ .snippet s nm k) ∧ mayRender t a.node = []

/-- An element of the template, outside `svelte:head` if its content stands apart
    (sec-css-analysis-template). -/
def Reached (t : List Node) (e : At) : Prop := InT t e ∧ e.node.isElement = true ∧ (HeadApart t → inHead e.ctx = false)

theorem inHead_cons (f : Fr) (c : List Fr) : inHead (f :: c) = true ↔ (∃ k, f.owner = .head k) ∨ inHead c = true := by
  unfold inHead
  rw [List.any_cons, Bool.or_eq_true]
  refine or_congr ?_ Iff.rfl
  cases f.owner <;> simp

theorem inHead_rest {f : Fr} {c : List Fr} (h : inHead (f :: c) = false) : inHead c = false ∧ ∀ k, f.owner ≠ .head k := by
  constructor
  · exact Bool.eq_false_iff.mpr fun h' => Bool.eq_false_iff.mp h ((inHead_cons f c).mpr (.inr h'))
  · exact fun k hk => Bool.eq_false_iff.mp h ((inHead_cons f c).mpr (.inl ⟨k, hk⟩))

theorem inHead_push {f : Fr} {c : List Fr} (h : inHead c = false) (ho : ∀ k, f.owner ≠ .head k) : inHead (f :: c) = false :=
  Bool.eq_false_iff.mpr fun h' => ((inHead_cons f c).mp h').elim (fun ⟨k, hk⟩ => ho k hk) (fun h'' => Bool.eq_false_iff.mp h h'')

theorem site_head {t : List Node} {s : Nat} {a : At} (ha : a ∈ sites t s) : InT t a ∧ (HeadApart t → inHead a.ctx = false) := by
  obtain ⟨h1, h2⟩ := (mem_sites t s a).mp ha
  refine ⟨h1, fun hh => Bool.eq_false_iff.mpr fun h => ?_⟩
  rw [(hh.noSnippet a h1 h).2] at h2; simp at h2

theorem decl_head {t : List Node} {s : Nat} {a : At} (ha : a ∈ decls t s) :
    InT t a ∧ (∃ nm k, a.node = .snippet s nm k) ∧ (HeadApart t → inHead a.ctx = false) := by
  obtain ⟨h1, nm, k, h2⟩ := (mem_decls t s a).mp ha
  exact ⟨h1, ⟨nm, k, h2⟩, fun hh => Bool.eq_false_iff.mpr fun h => (hh.noSnippet a h1 h).1 s nm k h2⟩

theorem up_reached {t : List Node} {adj : Bool} {c : List Fr} {p : At} (h : Up t adj c p) : ∀ n, InT t ⟨n, c⟩ →
    (HeadApart t → inHead c = false) → Reached t p := by
  induction h with
  | here h => intro n hn hh; exact ⟨hn.owner.1, h, fun ha => (inHead_rest (hh ha)).1⟩
  | past _ _ _ ih => intro n hn hh; exact ih _ hn.owner.1 fun ha => (inHead_rest (hh ha)).1
  | through _ _ ih => intro n hn hh; exact ih _ hn.owner.1 fun ha => (inHead_rest (hh ha)).1
  | site _ ha _ ih => intro n hn hh; exact ih _ (site_head ha).1 (site_head ha).2

theorem path_reached {t : List Node} : ∀ (c : List Fr) (n : Node), InT t ⟨n, c⟩ → (HeadApart t → inHead c = false) →
    ∀ p ∈ pathElements c, Reached t p
  | [], _, _, _, p, hp => by simp [pathElements] at hp
  | f :: rest, n, hn, hh, p, hp => by
    have hr : HeadApart t → inHead rest = false := fun ha => (inHead_rest (hh ha)).1
    simp only [pathElements] at hp
    split at hp
    · rename_i he
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hn.owner.1, he, hr⟩
      · exact path_reached rest _ hn.owner.1 hr p hp
    · exact path_reached rest _ hn.owner.1 hr p hp

/-- The place is in the template, outside `svelte:head` if its content stands apart; nodes that are passed to
    a slot may be replaced by text
    (sec-css-analysis-template). -/
def TgIn (t : List Node) : Tg → Prop
  | .node c n => InT t ⟨n, c⟩ ∧ (HeadApart t → inHead c = false)
  | .list o fi c j ms => (∀ i m, ms[i]? = some m → m = .text ∨ InT t ⟨m, ⟨o, fi, j + i⟩ :: c⟩) ∧ (HeadApart t → inHead c = false) ∧
      (HeadApart t → ∀ k, o ≠ .head k)

theorem frag_tgIn {t : List Node} {o : Node} {fi : Nat} {c : List Fr} {ns : List Node} (h : InT t ⟨o, c⟩) (hf : o.frags[fi]? = some (some ns))
    (hh : HeadApart t → inHead c = false) (ho : HeadApart t → ∀ k, o ≠ .head k) : TgIn t (.list o fi c 0 ns) :=
  ⟨fun i m hm => .inr (by rw [Nat.zero_add]; exact .kid h hf hm), hh, ho⟩

theorem found_reached {t : List Node} {d : Dir} {adj : Bool} {g : Tg} {x : Option At} (h : Found t d adj g x) :
    TgIn t g → ∀ e, x = some e → Reached t e := by
  induction h with
  | el h => rintro ⟨h1, h2⟩ e he; cases he; exact ⟨h1, h, h2⟩
  | frag hb hi _ ih => rintro ⟨h1, h2⟩; exact ih (frag_tgIn h1 hi h2 (fun _ k hk => by subst hk; simp [Node.isBlock] at hb))
  | unk _ => rintro _ e he; simp at he
  | kids _ ih => rintro ⟨h1, h2⟩; exact ih (frag_tgIn h1 rfl h2 (by simp))
  | @snip c i k ks r x s a hs ha _ ih =>
    rintro _
    obtain ⟨h1, ⟨nm, kk, h2⟩, h3⟩ := decl_head ha
    obtain ⟨an, ac⟩ := a
    simp only at h2; subst h2
    exact ih (frag_tgIn h1 rfl h3 (by simp))
  | @first o fi c j m ms x _ hf ih =>
    rintro ⟨h1, h2, h3⟩
    rcases h1 0 m rfl with rfl | h
    · cases hf with
      | el h => simp [Node.isElement] at h
      | frag h => simp [Node.isBlock] at h
    · exact ih ⟨h, fun ha => inHead_push (h2 ha) (h3 ha)⟩
  | @rest o fi c j m ms x _ _ ih =>
    rintro ⟨h1, h2, h3⟩
    refine ih ⟨fun i m' hm => ?_, h2, h3⟩
    have := h1 (i + 1) m' (by simpa using hm)
    rwa [show j + (i + 1) = j + 1 + i by omega] at this

theorem beside_tgIn {t : List Node} {d : Dir} {f : Fr} {rest : List Fr} {n : Node} (hn : InT t ⟨n, f :: rest⟩)
    (hh : HeadApart t → inHead (f :: rest) = false) : TgIn t (besideTg d f rest) := by
  obtain ⟨h1, ns, h2, _⟩ := hn.owner
  have hf := frag_of h2
  have hidden : ∀ m, hide f.owner m = .text ∨ hide f.owner m = m := fun m => by
    cases m with
    | el => simp only [hide]; split <;> simp
    | _ => exact .inr rfl
  have key : ∀ i m, ns[i]? = some m → hide f.owner m = .text ∨ InT t ⟨hide f.owner m, ⟨f.owner, f.fi, i⟩ :: rest⟩ := fun i m hm =>
    (hidden m).imp id fun h => by rw [h]; exact .kid h1 h2 hm
  refine ⟨fun i m hm => ?_, fun ha => (inHead_rest (hh ha)).1, fun ha => (inHead_rest (hh ha)).2⟩
  cases d with
  | fwd =>
    simp only [beside, hf, List.getElem?_map, List.getElem?_drop, Option.map_eq_some_iff] at hm ⊢
    obtain ⟨m', hm, rfl⟩ := hm
    exact key _ _ hm
  | bwd =>
    simp only [beside, hf, List.getElem?_map, Option.map_eq_some_iff, Nat.zero_add] at hm ⊢
    obtain ⟨m', hm, rfl⟩ := hm
    rw [List.getElem?_take] at hm
    split at hm
    · exact key _ _ hm
    · simp at hm

theorem beyond_reached {t : List Node} {d : Dir} {adj : Bool} {c : List Fr} {x : Option At} (h : Beyond t d adj c x) :
    ∀ n, InT t ⟨n, c⟩ → (HeadApart t → inHead c = false) → ∀ e, x = some e → Reached t e := by
  induction h with
  | beside h => intro n hn hh; exact found_reached h (beside_tgIn hn hh)
  | out _ _ _ ih => intro n hn hh; exact ih _ hn.owner.1 fun ha => (inHead_rest (hh ha)).1
  | again _ _ _ h => intro n hn hh; exact found_reached h ⟨hn.owner.1, fun ha => (inHead_rest (hh ha)).1⟩
  | site _ _ ha _ ih => intro n hn hh; exact ih _ (site_head ha).1 (site_head ha).2

theorem below_head {t : List Node} {n : Node} {c : List Fr} {a : At} (h : Below n c a) (hn : InT t ⟨n, c⟩) (hr : ∀ k, n ≠ .root k)
    (hk : ∀ k, n ≠ .head k) (hh : HeadApart t → inHead c = false) : HeadApart t → inHead a.ctx = false := by
  intro ha
  induction h with
  | self => exact hh ha
  | @kid o m c' i j ns h _ _ ih =>
    refine inHead_push ih fun k hk' => ?_
    simp only at hk'; subst hk'
    obtain ⟨j', hc⟩ := ha.top k c' (h.trans hn)
    subst hc
    generalize hb : (⟨.head k, [⟨.root t, 0, j'⟩]⟩ : At) = b at h
    cases h with
    | self => simp only [At.mk.injEq] at hb; exact hk k hb.1.symm
    | kid h _ _ =>
      simp only [At.mk.injEq, List.cons.injEq, Fr.mk.injEq] at hb
      obtain ⟨_, ⟨rfl, _⟩, rfl⟩ := hb
      generalize hb' : (⟨.root t, []⟩ : At) = b' at h
      cases h with
      | self => simp only [At.mk.injEq] at hb'; exact hr t hb'.1.symm
      | kid => simp at hb'

theorem downList_hit (t : List Node) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (h : Hit) : ∀ (ms : List Node) (j : Nat),
    h ∈ downList t adj o fi c j ms → ∃ k m, ms[k]? = some m ∧ h ∈ down t adj (⟨o, fi, j + k⟩ :: c) m
  | [], _, hh => by simp [downList] at hh
  | x :: ms, j, hh => by
    rw [downList, List.mem_append] at hh
    rcases hh with hh | hh
    · exact ⟨0, x, rfl, hh⟩
    · obtain ⟨k, m, h1, h2⟩ := downList_hit t adj o fi c h ms (j + 1) hh
      exact ⟨k + 1, m, by simpa using h1, by rwa [show j + 1 + k = j + (k + 1) by omega] at h2⟩

theorem downFrags_hit (t : List Node) (adj : Bool) (n : Node) (c : List Fr) (h : Hit) : ∀ (fs : List (Option (List Node))) (i : Nat),
    h ∈ downFrags t adj n c i fs → ∃ k f, fs[k]? = some (some f) ∧ h ∈ downList t adj n (i + k) c 0 f
  | [], _, hh => by simp [downFrags] at hh
  | x :: fs, i, hh => by
    rw [downFrags, List.mem_append] at hh
    rcases hh with hh | hh
    · cases x with
      | none => simp [downOpt] at hh
      | some f => exact ⟨0, f, rfl, by simpa [downOpt] using hh⟩
    · obtain ⟨k, m, h1, h2⟩ := downFrags_hit t adj n c h fs (i + 1) hh
      exact ⟨k + 1, m, by simpa using h1, by rwa [show i + 1 + k = i + (k + 1) by omega] at h2⟩

theorem down_step (t : List Node) (adj : Bool) (c : List Fr) (n : Node) (h : Hit) (hh : h ∈ down t adj c n) :
    (h = .el ⟨n, c⟩ ∧ n.isElement = true) ∨ (∃ s, h = .go (.body s) ∧ s ∈ mayRender t n) ∨
    ∃ i f, n.frags[i]? = some (some f) ∧ h ∈ downList t adj n i c 0 f := by
  cases n with
  | el | dyn =>
    rw [down, List.mem_cons] at hh
    rcases hh with hh | hh
    · exact .inl ⟨hh, rfl⟩
    · split at hh
      · simp at hh
      · exact .inr (.inr ⟨0, _, rfl, hh⟩)
  | cond i fs =>
    rw [down] at hh
    obtain ⟨k, f, h1, h2⟩ := downFrags_hit t adj _ c h fs 0 hh
    exact .inr (.inr ⟨k, f, h1, by simpa using h2⟩)
  | each i b a =>
    rw [down, List.mem_append] at hh
    rcases hh with hh | hh
    · exact .inr (.inr ⟨0, b, rfl, hh⟩)
    · cases a with
      | none => simp [downOpt] at hh
      | some a => exact .inr (.inr ⟨1, a, rfl, by simpa [downOpt] using hh⟩)
  | wrap i k ks r =>
    rw [down, List.mem_append] at hh
    rcases hh with hh | hh
    · exact .inr (.inr ⟨0, ks, rfl, hh⟩)
    · split at hh
      · obtain ⟨s, h1, rfl⟩ := List.mem_map.mp hh; exact .inr (.inl ⟨s, rfl, h1⟩)
      · simp at hh
  | snippet | head | root => rw [down] at hh; exact .inr (.inr ⟨0, _, rfl, hh⟩)
  | text => simp [down] at hh

/-- What `down` finds is inside the node (sec-descendantelements). -/
theorem down_hit (t : List Node) (adj : Bool) (n : Node) (c : List Fr) (h : Hit) (hh : h ∈ down t adj c n) :
    (∃ a, h = .el a ∧ Below n c a ∧ a.node.isElement = true) ∨ ∃ s, h = .go (.body s) := by
  rcases down_step t adj c n h hh with ⟨rfl, h1⟩ | ⟨s, rfl, _⟩ | ⟨i, f, h1, h2⟩
  · exact .inl ⟨_, rfl, .self, h1⟩
  · exact .inr ⟨s, rfl⟩
  · obtain ⟨j, m, h3, h4⟩ := downList_hit t adj n i c h f 0 h2
    have := kid_size h1 h3
    rw [Nat.zero_add] at h4
    exact (down_hit t adj m _ h h4).imp (fun ⟨a, k1, k2, k3⟩ => ⟨a, k1, k2.trans (.kid .self h1 h3), k3⟩) id
termination_by sizeOf n

theorem list_hit {t : List Node} {adj : Bool} {n : Node} {c : List Fr} {i : Nat} {f : List Node} {h : Hit} (hf : n.frags[i]? = some (some f))
    (hh : h ∈ downList t adj n i c 0 f) : (∃ a, h = .el a ∧ Below n c a ∧ a.node.isElement = true) ∨ ∃ s, h = .go (.body s) := by
  obtain ⟨j, m, h3, h4⟩ := downList_hit t adj n i c h f 0 hh
  rw [Nat.zero_add] at h4
  exact (down_hit t adj m _ h h4).imp (fun ⟨a, k1, k2, k3⟩ => ⟨a, k1, k2.trans (.kid .self hf h3), k3⟩) id

theorem desc_reached {t : List Node} {e : At} (he : Reached t e) {adj : Bool} {p : At} (hp : p ∈ descendantElements t e adj) : Reached t p := by
  unfold descendantElements at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨x, hx, h⟩ := hp
  simp only [id] at h; subst h
  obtain ⟨en, ec⟩ := e
  obtain ⟨h1, h2, h3⟩ := he
  have hf : en.frags[0]? = some (some (en.frag 0)) := by cases en <;> simp [Node.isElement] at h2 <;> rfl
  have fromBelow : ∀ {n : Node} {c : List Fr} {a : At}, InT t ⟨n, c⟩ → (∀ k, n ≠ .root k) → (∀ k, n ≠ .head k) →
      (HeadApart t → inHead c = false) → Below n c a → a.node.isElement = true → Reached t a :=
    fun h1 h2 h3 h4 h5 h6 => ⟨h5.trans h1, h6, below_head h5 h1 h2 h3 h4⟩
  rcases (mem_follow _ _ _ _).mp hx with ⟨h, h4, h5⟩ | ⟨k, _, h, h4, h5⟩
  · rcases list_hit hf h4 with ⟨a, rfl, k1, k2⟩ | ⟨s, rfl⟩
    · simp only [Hit.Is, Option.some.injEq] at h5
      subst h5
      exact fromBelow h1 (fun k hk => by subst hk; simp [Node.isElement] at h2) (fun k hk => by subst hk; simp [Node.isElement] at h2) h3 k1 k2
    · simp [Hit.Is] at h5
  · cases k with
    | outer s => simp [downStep] at h4
    | body s =>
      rw [downStep, List.mem_flatMap] at h4
      obtain ⟨a, ha, h4⟩ := h4
      obtain ⟨k1, ⟨nm, kk, k2⟩, k3⟩ := decl_head ha
      obtain ⟨an, ac⟩ := a
      simp only at k2; subst k2
      rcases list_hit rfl h4 with ⟨a, rfl, k4, k5⟩ | ⟨s, rfl⟩
      · simp only [Hit.Is, Option.some.injEq] at h5
        subst h5
        exact fromBelow k1 (by simp) (by simp) k3 k4 k5
      · simp [Hit.Is] at h5

/-- The searches from an element of the template, outside `svelte:head` if its content stands apart, find only
    such elements (sec-ancestorelements, sec-descendantelements, sec-possibleelementsiblings). -/
theorem closed_reached (t : List Node) : Closed (searchOf t) (Reached t) where
  anc _ he adj p hp := up_reached ((ancestors_iff t adj he.1 p).mp hp) _ he.1 he.2.2
  path _ he p hp := path_reached _ _ he.1 he.2.2 p hp
  desc _ he _ _ hp := desc_reached he hp
  sib _ he d adj p hp := beyond_reached ((siblings_iff t d adj he.1 _).mp hp) _ he.1 he.2.2 p rfl

theorem subject_reached {t : List Node} {e : At} (he : e ∈ subjects t) : Reached t e :=
  ⟨((subjects_iff t e).mp he).1, ((subjects_iff t e).mp he).2.1, fun _ => ((subjects_iff t e).mp he).2.2⟩

/-- **Only analyzed elements are marked** (sec-css-scoped-elements), and none inside `svelte:head` if its
    content stands apart. -/
theorem els_reached {sheet : List Item} {t : List Node} {i : Nat} (hi : i ∈ (prune sheet t).els) : ∃ e, Reached t e ∧ e.id = i := by
  rcases (mem_prune sheet t .els i).mp hi with ⟨sel, rc, _, c, _, he⟩ | h
  · rcases he with ⟨_, h⟩ | ⟨e, he, h | ⟨_, h⟩⟩
    · simp [Part.of] at h
    · exact ((apply_from (searchOf t) (envOf sheet false) (fun _ => True) (Reached t) (closed_reached t) (fuelOf sheet)).1 _ _ e .bwd 0 _
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) (subject_reached he)).2 i h
    · simp [Part.of] at h
  · simp [Part.of] at h

/-! ## css.analysis.svelte-head -/

/-- The elements of the template have different numbers (sec-css-analysis-template). -/
def DistinctEls (t : List Node) : Prop := ((elements t).map At.id).Nodup

instance (t : List Node) : Decidable (DistinctEls t) := inferInstanceAs (Decidable (List.Nodup _))

theorem DistinctEls.inj {t : List Node} (h : DistinctEls t) {a b : At} (ha : a ∈ elements t) (hb : b ∈ elements t) (hi : a.id = b.id) : a = b := by
  unfold DistinctEls at h
  generalize elements t = l at h ha hb
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with ha' | ha <;> rcases List.mem_cons.mp hb with hb' | hb
    · rw [ha', hb']
    · exact absurd (by rw [← hi, ha']) (h.1 b hb)
    · exact absurd (by rw [hi, hb']) (h.1 a ha)
    · exact ih h.2 ha hb

/-- **css.analysis.svelte-head** (step 2.a.iv of sec-prunestylesheet): no element inside `svelte:head` is compared
    with a selector, so `used_iff` and `unused_reported` do not ask about it: a selector whose last compound
    selector fits only such elements is unused and reported. -/
theorem head_not_compared {t : List Node} {e : At} (h : inHead e.ctx = true) : e ∉ subjects t := fun he => by
  rw [((subjects_iff t e).mp he).2.2] at h; simp at h

/-- **css.analysis.svelte-head**: no element inside `svelte:head` gets the scope class, if the content of
    `svelte:head` stands apart (`HeadApart`). -/
theorem head_unmarked {sheet : List Item} {t : List Node} (ha : HeadApart t) (hd : DistinctEls t) {e : At} (he : e ∈ elements t)
    (h : inHead e.ctx = true) : marked sheet t e = false := by
  refine Bool.eq_false_iff.mpr fun hm => ?_
  obtain ⟨e', h1, h2⟩ := els_reached (List.contains_iff_mem.mp hm)
  have := hd.inj ((elements_iff t e').mpr ⟨h1.1, h1.2.1⟩) he h2
  subst this
  rw [h1.2.2 ha] at h; simp at h

/-! ## Scoped rules -/

/-- The complex selectors of the list have no selectors in arguments of pseudo-classes and pseudo-elements
    (sec-style-sheet-abstract-syntax). -/
def NoArgs (sel : List Cx) : Prop := ∀ c ∈ sel, argIdsRels c.rels = []

/-- The effective selector of a complex selector of a rule that is not nested (sec-effective-style-sheet). -/
abbrev effOf (sheet : List Item) (t : List Node) (sel : List Cx) (c : Cx) : Cx :=
  effCx none (unusedArgs (prune sheet t).used sel) (prune sheet t).rels false c

/-- An effective selector matches exactly the elements that the selector as written matches with each
    relative selector that receives the scope requirement matched by an element that bears the scope
    (sec-scopecomplexselector). -/
theorem eff_matches {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (h : Top sheet sel bl c) (ha : NoArgs sel)
    {α : Type} (o : Opq α) (p : Pos α) :
    matchCx o (effOf sheet t sel c) p = matchesWith o (scopeReqFix (prune sheet t).rels) c p := by
  have hD : unusedArgs (prune sheet t).used sel = [] := by
    unfold unusedArgs
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨c', hc', hi⟩ := List.mem_flatMap.mp hi
    rw [ha c' hc'] at hi; simp at hi
  rw [effOf, hD, effCx, drop_nil_rels, desugar, ← scope_matches_fix o (prune sheet t).rels false c h.plain.frag p]
  rfl

/-- The rule of a used selector is in the effective style sheet, with its effective selector and its
    declarations (sec-effective-style-sheet). -/
theorem eff_rule {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (h : Top sheet sel bl c)
    (hu : c.id ∈ (prune sheet t).used) : ∃ r ∈ effectiveU sheet (prune sheet t), r.props = propsOf bl ∧ effOf sheet t sel c ∈ r.sel := by
  have hmem : c ∈ usedOf (prune sheet t).used sel := List.mem_filter.mpr ⟨h.mem, by simpa using hu⟩
  have hl : isLoneGlobal sel = false := by
    unfold isLoneGlobal
    split
    · rename_i i j k
      have hc := h.mem
      rw [List.mem_singleton] at hc; subst hc
      have := (h.plain.rel (r := ⟨j, k, [.pc "global" none]⟩) (by simp)).2
      simp [plainS] at this
    · rfl
  exact ⟨_, mem_effItemsU (envOf sheet) (prune sheet t) none false sel bl (by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hmem) hl sheet h.rule, rfl, List.mem_map_of_mem hmem⟩

/-- **css.scope.own-elements** (sec-scoped-styles). On every possible page of the component, with any number of
    instances of it, and wherever blocks, render tags and other components put its elements: if a plain
    selector of a rule matches an element instance, each of its compound selectors an element instance of the
    component, then the selector is used, the rule is in the effective style sheet, and it applies to the
    element: its effective selector matches, because every element that takes part in the match bears the scope.
    (`hh`: css.analysis.svelte-head excludes the elements inside `svelte:head`.) -/
theorem own_elements {t : List Node} {O : AttrOracle} {sheet : List Item} {sel : List Cx} {bl : List Item} {c : Cx} (h : Top sheet sel bl c)
    (ha : NoArgs sel) (hS : AttrsHypG possibleValuesFix O (elements t)) {fr : Info At → Prop} (hfr : ∀ i, fr i → i.src = none)
    {D : Tree At} (hD : Page t O (marked sheet t) fr D) (o : Opq At) {p : Pos At} (hp : p ∈ treePos [] D) {e : At}
    (he : p.info.src = some e) (hh : inHead e.ctx = false) (hm : matchesWith o (fun _ q => q.info.src.isSome) c p = true) :
    c.id ∈ (prune sheet t).used ∧ p.info.bears = true ∧
      ∃ r ∈ effectiveU sheet (prune sheet t), r.props = propsOf bl ∧ r.sel.any (fun k => matchCx o k p) = true := by
  have hf := fine_page hfr hD p hp
  have ho := hf.loc.1 e he
  have hsub : e ∈ subjects t := (subjects_iff t e).mpr ⟨ho.inT, ho.isEl, hh⟩
  obtain ⟨n, hn⟩ : ∃ n, c.rels.length = n + 1 := ⟨c.rels.length - 1, by have := List.length_pos_iff.mpr h.plain.1; omega⟩
  unfold matchesWith at hm
  rw [hn] at hm
  have hr := ctxs_of_rules sheet [] sel bl h.rule
  have hfu := (fuel_enough hr h.mem).1
  obtain ⟨hch, hmk⟩ := match_marks o (envOf sheet false) [sel] c.rels h.plain.okRels hS _ (fun _ _ h => h) n p.t p.ctx e hf he hm
  have hx := chain_apply _ _ _ c.rels n e hch (fuelOf sheet)
  rw [← hn] at hx hmk
  have hu := used_of h hsub hx
  have hel : e.id ∈ (prune sheet t).els := by
    refine entry_marked h hsub .els ?_
    obtain ⟨r, hlast⟩ : ∃ r, c.rels.getLast? = some r := by
      cases hl : c.rels.getLast? with
      | none => simp at hl; exact absurd hl h.plain.1
      | some r => exact ⟨r, rfl⟩
    have hrm := List.mem_of_getLast? hlast
    exact (last_step hlast (h.plain.rel hrm).2 (by have := (fuel_enough hr h.mem).2 r hrm; omega) hx).2.1
  refine ⟨hu, by rw [show p.info.bears = marked sheet t e from ho.bears]; exact List.contains_iff_mem.mpr hel, ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := eff_rule h hu
  refine ⟨r, h1, h2, List.any_eq_true.mpr ⟨_, h3, ?_⟩⟩
  rw [eff_matches h ha]
  unfold matchesWith
  refine hmk (fun i => i ∈ (prune sheet t).els) (fuelOf sheet) (by omega) (fun i hi => entry_marked h hsub .els hi) _ ?_
  intro r' q e' _ hq hl hm'
  unfold scopeReqFix
  rw [(hl.1 e' hq).bears, show marked sheet t e' = true from List.contains_iff_mem.mpr hm', Bool.or_true]

mutual

/-- The simple selector matches only elements that bear the scope: the scope requirement itself, or an
    `:is(...)` or `:where(...)` whose arguments all have the requirement in their subject
    (sec-styling-terms). -/
def needsS : Simple → Bool
  | .scope => true
  | .pc n (some a) => (n == "is" || n == "where") && needsL a
  | _ => false

/-- Every complex selector of the list has the scope requirement in its subject compound selector
    (sec-styling-terms). -/
def needsL : List Cx → Bool
  | [] => true
  | ⟨_, rels⟩ :: cs => needsR rels && needsL cs

/-- The last relative selector has the scope requirement (sec-styling-terms). -/
def needsR : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => match rs with
    | [] => needsC sels
    | _ :: _ => needsR rs

/-- The compound selector has the scope requirement (sec-styling-terms). -/
def needsC : List Simple → Bool
  | [] => false
  | s :: ss => needsS s || needsC ss

end

theorem mRels_last {α : Type} {o : Opq α} {req : Rel → Pos α → Bool} {rels : List Rel} {p : Pos α} {a : Option (Pos α)} {r : Rel}
    (hr : rels.getLast? = some r) (h : mRels o req rels rels.length p a = true) : mCmp o p r.sels = true ∧ req r p = true := by
  have hlen : 0 < rels.length := List.length_pos_iff.mpr fun h0 => by simp [h0] at hr
  obtain ⟨n, hn⟩ : ∃ n, rels.length = n + 1 := ⟨rels.length - 1, by omega⟩
  rw [List.getLast?_eq_getElem?, hn, Nat.add_sub_cancel] at hr
  rw [hn, mRels_succ, hr] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

mutual

theorem needsS_bears {α : Type} (o : Opq α) (p : Pos α) : ∀ s : Simple, needsS s = true → mS o p s = true → p.info.bears = true
  | .scope, _, h => by rwa [mS_scope] at h
  | .pc n (some a), hn, h => by
    simp only [needsS, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
    refine needsL_bears o p a hn.2 ?_
    rw [mS] at h
    rcases hn.1 with rfl | rfl <;> simpa using h
  | .pc _ none, hn, _ | .pe _ none, hn, _ | .pe _ (some _), hn, _ | .nest, hn, _ | .type _ _, hn, _ | .id _, hn, _ | .cls _, hn, _
  | .attr _ _ _ _, hn, _ | .nth _, hn, _ | .pct _, hn, _ => by simp [needsS] at hn

theorem needsL_bears {α : Type} (o : Opq α) (p : Pos α) : ∀ l : List Cx, needsL l = true → mAny o p l = true → p.info.bears = true
  | [], _, h => by rw [mAny] at h; simp at h
  | ⟨_, rels⟩ :: cs, hn, h => by
    simp only [needsL, Bool.and_eq_true] at hn
    rw [mAny, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨r, hr, hc⟩ := needsR_last o p rels hn.1
      exact hc (mRels_last hr h).1
    · exact needsL_bears o p cs hn.2 h

theorem needsR_last {α : Type} (o : Opq α) (p : Pos α) : ∀ l : List Rel, needsR l = true →
    ∃ r, l.getLast? = some r ∧ (mCmp o p r.sels = true → p.info.bears = true)
  | [], hn => by simp [needsR] at hn
  | [⟨i, k, sels⟩], hn => ⟨_, rfl, needsC_bears o p sels (by simpa [needsR] using hn)⟩
  | ⟨_, _, _⟩ :: r :: rs, hn => by
    obtain ⟨r', h1, h2⟩ := needsR_last o p (r :: rs) (by simpa [needsR] using hn)
    exact ⟨r', by rw [List.getLast?_cons_cons]; exact h1, h2⟩

theorem needsC_bears {α : Type} (o : Opq α) (p : Pos α) : ∀ l : List Simple, needsC l = true → mCmp o p l = true → p.info.bears = true
  | [], hn, _ => by simp [needsC] at hn
  | s :: ss, hn, h => by
    simp only [needsC, Bool.or_eq_true] at hn
    rw [mCmp_cons, Bool.and_eq_true] at h
    exact hn.elim (fun hn => needsS_bears o p s hn h.1) (fun hn => needsC_bears o p ss hn h.2)

end

/-- **css.scope.only-own-elements** (sec-scoped-styles), for any selector: on every possible page on which the
    elements of other components and those created by `{@html ...}` tags do not bear the scope of the component
    (css.scope.per-component), a selector with the scope requirement in its subject compound selector matches
    only element instances of the component, of elements that the analysis marked. -/
theorem only_own_elements {t : List Node} {O : AttrOracle} {sheet : List Item} {fr : Info At → Prop}
    (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At} (hD : Page t O (marked sheet t) fr D) (o : Opq At) {p : Pos At}
    (hp : p ∈ treePos [] D) {k : Cx} (hk : needsR k.rels = true) (hm : matchCx o k p = true) :
    ∃ e ∈ elements t, p.info.src = some e ∧ marked sheet t e = true := by
  obtain ⟨r, h1, h2⟩ := needsR_last o p k.rels hk
  have hb := h2 (mRels_last h1 hm).1
  rcases page_elements (fun i hi => (hfr i hi).1) hD hp with ⟨e, he, hs, h⟩ | ⟨_, h⟩
  · exact ⟨e, he, hs, by rw [← h]; exact hb⟩
  · rw [(hfr _ h).2] at hb; simp at hb

theorem plain_needs {sc : List Nat} {r : Rel} (h1 : r.sels ≠ []) (h2 : r.sels.all plainS = true) (hr : r.id ∈ sc) : needsScopeFix sc r = true := by
  have hp := List.all_eq_true.mp h2
  have hg := (ok_rel 0 r (plain_okD h1 h2)).2.1
  have h3 : rootHostOnly r.sels = false := by
    unfold rootHostOnly firstRootHost
    cases hs : r.sels with
    | nil => exact absurd hs h1
    | cons s ss =>
      have := hp s (by rw [hs]; simp)
      cases s with
      | pc n a =>
        cases a with
        | none =>
          simp only [plainS, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
          simp [Simple.isRootOrHost, this.1.2, this.2]
        | some a => simp [plainS] at this
      | _ => simp [Simple.isRootOrHost]
  unfold needsScopeFix Rel.getsScope
  rw [hg, h3]
  simp only [Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  refine ⟨⟨List.contains_iff_mem.mpr hr, ?_⟩, fun s hs => ?_⟩
  · split
    · rename_i a he; have := hp (.pc "is" (some a)) (by rw [he]; simp); simp [plainS] at this
    · rename_i a he; have := hp (.pc "where" (some a)) (by rw [he]; simp); simp [plainS] at this
    · rfl
  · have := hp s hs
    cases s <;> simp_all [plainS]

/-- The effective selector of a used plain selector has the scope requirement in its subject compound
    selector (sec-scopecomplexselector): what it matches bears the scope. -/
theorem eff_bears {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (hd : Distinct sheet) (h : Top sheet sel bl c)
    (hn : NoNested sheet sel) (ha : NoArgs sel) (hu : c.id ∈ (prune sheet t).used) {α : Type} (o : Opq α) {p : Pos α}
    (hm : matchCx o (effOf sheet t sel c) p = true) : p.info.bears = true := by
  obtain ⟨e, he, hx⟩ := (used_iff hd h hn).mp hu
  obtain ⟨r, hlast⟩ : ∃ r, c.rels.getLast? = some r := by
    cases hl : c.rels.getLast? with
    | none => simp at hl; exact absurd hl h.plain.1
    | some r => exact ⟨r, rfl⟩
  have hrm := List.mem_of_getLast? hlast
  have hr := entry_marked h he .rels (last_step hlast (h.plain.rel hrm).2
    (by have := (fuel_enough (ctxs_of_rules sheet [] sel bl h.rule) h.mem).2 r hrm; omega) hx).2.2
  rw [eff_matches h ha] at hm
  have := (mRels_last hlast hm).2
  unfold scopeReqFix at this
  rw [show needsScopeFix (prune sheet t).rels r = true from plain_needs (h.plain.rel hrm).1 (h.plain.rel hrm).2 hr] at this
  simpa using this

/-- **css.scope.only-own-elements** for the selectors of the style sheet: the effective selector of a used
    plain selector matches, on every possible page, only element instances of the component. -/
theorem rule_only_own {t : List Node} {O : AttrOracle} {sheet : List Item} {sel : List Cx} {bl : List Item} {c : Cx} (hd : Distinct sheet)
    (h : Top sheet sel bl c) (hn : NoNested sheet sel) (ha : NoArgs sel) (hu : c.id ∈ (prune sheet t).used) {fr : Info At → Prop}
    (hfr : ∀ i, fr i → i.src = none ∧ i.bears = false) {D : Tree At} (hD : Page t O (marked sheet t) fr D) (o : Opq At) {p : Pos At}
    (hp : p ∈ treePos [] D) (hm : matchCx o (effOf sheet t sel c) p = true) :
    ∃ e ∈ elements t, p.info.src = some e ∧ marked sheet t e = true := by
  have hb := eff_bears hd h hn ha hu o hm
  rcases page_elements (fun i hi => (hfr i hi).1) hD hp with ⟨e, he, hs, h⟩ | ⟨_, h⟩
  · exact ⟨e, he, hs, by rw [← h]; exact hb⟩
  · rw [(hfr _ h).2] at hb; simp at hb

/-- **css.analysis.svelte-head** in any document, the head of the page included: the effective selector of a used
    plain selector matches no element instance of an element inside `svelte:head`, if the content of
    `svelte:head` stands apart. -/
theorem head_no_match {t : List Node} {sheet : List Item} {sel : List Cx} {bl : List Item} {c : Cx} (hd : Distinct sheet)
    (h : Top sheet sel bl c) (hn : NoNested sheet sel) (ha : NoArgs sel) (hu : c.id ∈ (prune sheet t).used) (hha : HeadApart t)
    (hde : DistinctEls t) (o : Opq At) {p : Pos At} {e : At} (he : e ∈ elements t) (_hs : p.info.src = some e)
    (hb : p.info.bears = marked sheet t e) (hh : inHead e.ctx = true) : matchCx o (effOf sheet t sel c) p = false := by
  refine Bool.eq_false_iff.mpr fun hm => ?_
  have := eff_bears hd h hn ha hu o hm
  rw [hb, head_unmarked hha hde he hh] at this
  simp at this

/-- **css.nested-style.element** (sec-nested-style-elements): a `style` element nested in the template, at any
    position outside `svelte:head`, is an element of the component: a plain compound selector that fits it (its
    name, its attributes) is used and marks it, and each of its instances on a page bears the scope. -/
theorem nested_style {t : List Node} {O : AttrOracle} {sheet : List Item} {sel : List Cx} {bl : List Item} {j : Nat} {r : Rel}
    (h : Top sheet sel bl ⟨j, [r]⟩) {i : Nat} {as : List Attr} {ks : List Node} {c : List Fr} (hin : InT t ⟨.el i "style" as ks, c⟩)
    (hh : inHead c = false)
    (hr : ∀ s ∈ r.sels, s = .type "style" none ∨ s = .type "*" none ∨ fits possibleValuesFix ⟨.el i "style" as ks, c⟩ s = true) :
    (⟨.el i "style" as ks, c⟩ : At) ∈ elements t ∧ j ∈ (prune sheet t).used ∧ i ∈ (prune sheet t).els ∧
    ∀ (fr : Info At → Prop), (∀ i, fr i → i.src = none) → ∀ D, Page t O (marked sheet t) fr D → ∀ p ∈ treePos [] D,
      p.info.src = some ⟨.el i "style" as ks, c⟩ → p.info.bears = true := by
  have hs : (⟨.el i "style" as ks, c⟩ : At) ∈ subjects t := (subjects_iff t _).mpr ⟨hin, rfl, hh⟩
  obtain ⟨h1, h2⟩ := fit_marked h hs (List.all_eq_true.mpr fun s hs => by
    rcases hr s hs with rfl | rfl | h
    · simp only [fits, At.tagIs, Bool.or_eq_true]; exact .inr (by simp [ciEq])
    · simp [fits]
    · exact h)
  refine ⟨(elements_iff t _).mpr ⟨hin, rfl⟩, h1, h2, fun fr hfr D hD p hp hsrc => ?_⟩
  have hb : p.info.bears = marked sheet t ⟨.el i "style" as ks, c⟩ := ((fine_page hfr hD p hp).loc.1 _ hsrc).bears
  rw [hb]
  exact List.contains_iff_mem.mpr h2

end SvelteStyle.Pkg17Styling06
