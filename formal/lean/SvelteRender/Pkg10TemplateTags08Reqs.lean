/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: the requirements on changes of the callee of a
  render tag, on optional and nullish callees, on the destruction of a rendered snippet, and on the identity
  of a snippet value, for every render tag of every reachable instance of a component.

  * `callee_change` (render.callee-change), `optional_change`, `optional_initial` (render.optional);
  * `nullish_mount`, `nullish_flush`, `nullish_server`, `nullish_never` (render.nullish);
  * `tag_removed`, `gone_forever`, `if_hidden`, `item_removed`, `unmounted` (snippet.destroy);
  * `snippet_identity`, `same_instance` (snippet.value.identity);
  * `invalid_default` (snippet.props.invalid-default).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags08
import SvelteRender.Pkg10TemplateTags08Places

namespace SvelteRender.Pkg10TemplateTags08

open SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06
open SvelteRender.Pkg10TemplateTags06.Cmd (ops ops_lawful)

set_option autoImplicit false

section
variable {V : Type} {O : Ops V}

/-! ## The template of a place -/

/-- The fragment of the template that a place of an instance is an instance of: the children of an element,
    the branch of an if block, the body of an each block, or the body of the snippet that a render tag
    shows. -/
def tmpl (h : Hp V) : List Step → List (Nd V) → Option (List (Nd V))
  | [], ns => some ns
  | .node j :: .kids :: a, ns => match ns[j]? with
    | some (.el _ _ _ kids) => tmpl h a kids
    | _ => none
  | .node j :: .part key _ :: a, ns => match ns[j]? with
    | some (.ifb _ c b) => tmpl h a (if key = 1 then c else b)
    | some (.each _ _ _ body) => tmpl h a body
    | some (.render _ _ _) => match key with
      | 0 => none
      | i + 1 => match h.snips[i]? with
        | some s => tmpl h a s.body
        | none => none
    | _ => none
  | _, _ => none

theorem tmpl_later {h h' : Hp V} (hl : Later h h') : ∀ (a : List Step) {ns N : List (Nd V)},
    tmpl h a ns = some N → tmpl h' a ns = some N
  | [], _, _, h1 => h1
  | .node j :: .kids :: a, ns, N, h1 => by
    simp only [tmpl] at h1 ⊢
    split at h1
    · exact tmpl_later hl a h1
    · cases h1
  | .node j :: .part key _ :: a, ns, N, h1 => by
    simp only [tmpl] at h1 ⊢
    split at h1
    · exact tmpl_later hl a h1
    · exact tmpl_later hl a h1
    · cases key with
      | zero => cases h1
      | succ i =>
        simp only at h1 ⊢
        split at h1
        · rename_i s hs; rw [hl.snip hs]; exact tmpl_later hl a h1
        · cases h1
    · cases h1
  | [.node _], _, _, h1 | .node _ :: .node _ :: _, _, _, h1 | .kids :: _, _, _, h1 | .part _ _ :: _, _, _, h1 => by
    simp [tmpl] at h1

/-- The instance at a place is an instance of the fragment of the template there, and it shows the values of the
    store if the whole instance does. -/
theorem place_shows {h : Hp V} : ∀ (a : List Step) {env : Env V} {ns N : List (Nd V)} {x k : In V},
    ShF O h env ns x → tmpl h a ns = some N → sub a x = some k → ∃ E, ShF O h E N k
  | [], _, _, _, _, _, hs, h1, h2 => by cases h1; cases h2; exact ⟨_, hs⟩
  | .node j :: .kids :: a, _, ns, N, x, k, hs, h1, h2 => by
    cases hs with
    | mk _ hl =>
      simp only [sub] at h2
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      simp only [tmpl] at h1
      split at h1
      · rename_i h5
        cases hl.get h5 h3 with | el _ h6 => exact place_shows a h6 h1 h4
      · cases h1
  | .node j :: .part key m :: a, _, ns, N, x, k, hs, h1, h2 => by
    cases hs with
    | mk _ hl =>
      simp only [sub] at h2
      obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      simp only [tmpl] at h1
      split at h1
      · rename_i h5
        cases hl.get h5 h3 with
        | @ifb _ _ _ _ v z _ h6 =>
          simp only [sub] at h4
          by_cases h7 : key = if O.truthy v then 1 else 0
          · rw [ite_eq_left h7] at h4
            obtain ⟨w, h8, h9⟩ := Option.bind_eq_some_iff.mp h4
            have : w = z := by cases m <;> simp at h8; exact h8.symm
            subst this
            have e : ∀ c b : List (Nd V), (if O.truthy v then c else b) = if key = 1 then c else b := by
              intro c b; rw [h7]; cases O.truthy v <;> simp
            rw [e] at h6
            exact place_shows a h6 h1 h9
          · rw [ite_eq_right h7] at h4; cases h4
      · rename_i h5
        cases hl.get h5 h3 with
        | each _ h6 =>
          simp only [sub] at h4
          split at h4
          · obtain ⟨w, h8, h9⟩ := Option.bind_eq_some_iff.mp h4
            obtain ⟨e, _, h10⟩ := h6.mem (List.mem_of_getElem? h8)
            exact place_shows a h10 h1 h9
          · cases h4
      · rename_i h5
        cases hl.get h5 h3 with
        | @render _ _ _ _ i s z ht h6 =>
          simp only [sub] at h4
          split at h4
          · rename_i h7
            subst h7
            obtain ⟨w, h8, h9⟩ := Option.bind_eq_some_iff.mp h4
            have : w = z := by cases m <;> simp at h8; exact h8.symm
            subst this
            simp only [(target_some ht).1] at h1
            exact place_shows a h6 h1 h9
          · cases h4
        | empty _ =>
          simp only [sub] at h4
          split at h4
          · simp at h4
          · cases h4
      · cases h1
  | [.node _], _, _, _, _, _, _, h1, _ | .node _ :: .node _ :: _, _, _, _, _, _, _, h1, _
  | .kids :: _, _, _, _, _, _, _, h1, _ | .part _ _ :: _, _, _, _, _, _, _, h1, _ => by
    simp [tmpl] at h1

/-- The scope and the nodes of a shown fragment instance
    (sec-instantiatefragment). -/
theorem shown_open {h : Hp V} {E : Env V} {N : List (Nd V)} {E' : Env V} {own : List Nat} {K : List (In V)}
    (hs : ShF O h E N (.fr E' own K)) : Opened E N E' own h ∧ ShL O h E' N K := by
  cases hs with | mk h1 h2 => exact ⟨h1, h2⟩

/-! ## The slot of a render tag -/

/-- What the slot of a render tag shows when its callee evaluates to `v`. -/
theorem slot_shows {h : Hp V} {E : Env V} {N : List (Nd V)} {K : List (In V)} (hs : ShL O h E N K) {j : Nat}
    {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} (hj : N[j]? = some (.render callee opt args)) {v : V}
    (hv : (eval O h.cells E callee).2 = .ok v) :
    (∀ i, O.snip? v = some i → ∃ s k, h.snips[i]? = some s ∧ K[j]? = some (.blk (i + 1) [k]) ∧
      ShF O h (paramScope O E s.params args s.env) s.body k) ∧
    (O.snip? v = none → opt = true ∧ O.nullish v = true ∧ K[j]? = some (.blk 0 [])) := by
  have hlt : j < K.length := by
    rw [← hs.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hk := List.getElem?_eq_getElem hlt
  revert hk
  generalize K[j] = y
  intro hk
  cases hs.get hj hk with
  | render h1 h2 =>
    obtain ⟨h3, w, h4, h5⟩ := target_some h1
    rw [hv] at h4; cases h4
    refine ⟨fun i hi => ?_, fun hi => ?_⟩
    · rw [h5] at hi; cases hi; exact ⟨_, _, h3, hk, h2⟩
    · rw [h5] at hi; cases hi
  | empty h1 =>
    obtain ⟨w, h4, h5, h6, h7⟩ := target_none h1
    rw [hv] at h4; cases h4
    refine ⟨fun i hi => ?_, fun _ => ⟨h6, h7, hk⟩⟩
    rw [h5] at hi; cases hi

/-- The place of what a render tag, the node number `j` of the fragment at `a`, shows for the snippet `i`. -/
def tagPlace (a : List Step) (j i : Nat) : List Step := a ++ [.node j, .part (i + 1) 0]

theorem sub_tag {a : List Step} {x : In V} {E : Env V} {own : List Nat} {K : List (In V)}
    (h : sub a x = some (.fr E own K)) (j i : Nat) : sub (tagPlace a j i) x =
      match K[j]? with
      | some (.blk key ks) => if i + 1 = key then ks[0]? else none
      | _ => none := by
  rw [tagPlace, sub_append, h]
  simp only [Option.bind_some, sub]
  cases K[j]? with
  | none => rfl
  | some y =>
    simp only [Option.bind_some]
    cases y with
    | blk key ks =>
      simp only [sub]
      split
      · cases ks[0]? <;> rfl
      · rfl
    | _ => rfl

/-- A tag that is not in the instance shows nothing. -/
theorem sub_tag_none {a : List Step} {x : In V} (h : sub a x = none) (j i : Nat) : sub (tagPlace a j i) x = none := by
  rw [tagPlace, sub_append, h]; rfl

theorem viewL_at : ∀ (K : List (In V)) (j : Nat) {y : In V}, K[j]? = some y →
    viewL K = viewL (K.take j) ++ (view y ++ viewL (K.drop (j + 1)))
  | [], _, _, h => by simp at h
  | z :: K, 0, y, h => by simp at h; subst h; simp [viewL]
  | z :: K, j + 1, y, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, viewL]
    rw [viewL_at K j h, List.append_assoc]

section
variable [DecidableEq V]

/-! ## A flush at a render tag -/

/-- A flush of a component: `x` is a reachable instance, an event handler or other code performs the
    assignments `ws`, and the flush gives `x'`. At the place `a` both have an instance of the fragment `N` of
    the template, whose node number `j` is a render tag. -/
structure TagFlush (O : Ops V) (ns : List (Nd V)) (x x' : In V) (st st' : St V) (ws : List (Nat × V))
    (a : List Step) (j : Nat) (callee : Rd V V) (opt : Bool) (args : List (Rd V V)) (E : Env V)
    (K K' : List (In V)) : Prop where
  start : ∃ env st0, Wf st0.toHp ∧ Below st0.toHp env ∧ Reach O env ns st0 x st
  flush : ∃ n, uF O n ns x (st.write ws) = .ok (x', st')
  tag : ∃ N, tmpl st.toHp a ns = some N ∧ N[j]? = some (.render callee opt args)
  before : ∃ own, sub a x = some (.fr E own K)
  after : ∃ E' own', sub a x' = some (.fr E' own' K')

/-- Snippets are only added to the store. -/
theorem reach_later {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (hr : Reach O env ns st0 x st) : Later st0.toHp st.toHp := by
  induction hr with
  | mount hm =>
    have h := ((mount_shows _).2.2.1 _ _ _ _ _ hw0 hb0 hm).2.1
    exact ⟨h.le, h.snips⟩
  | @flush n y y' s s' ws hr hu ih =>
    obtain ⟨s1, l1, w1, b1, _⟩ := reach_ready hw0 hb0 hr ws
    have h := l1.ext ((update_shows n s.toHp).2.2.1 _ _ _ _ _ _ s1 l1 w1 b1 hu).2.1
    obtain ⟨c1, l, e1⟩ := ih
    obtain ⟨c2, l', e2⟩ := h
    exact ⟨Nat.le_trans c1 c2, l ++ l', by rw [e2, e1, List.append_assoc]⟩

variable {ns : List (Nd V)} {x x' : In V} {st st' : St V} {ws : List (Nat × V)} {a : List Step} {j : Nat}
  {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {E : Env V} {K K' : List (In V)}

theorem TagFlush.shown (t : TagFlush O ns x x' st st' ws a j callee opt args E K K') :
    ∃ N own, N[j]? = some (.render callee opt args) ∧ ShL O st.toHp E N K ∧ ShL O st'.toHp E N K' ∧
      sub a x = some (.fr E own K) ∧ sub a x' = some (.fr E own K') ∧
      ∀ p, Rel (st.write ws) st' (ids x') (sub p x) (sub p x') := by
  obtain ⟨⟨env, st0, hw0, hb0, hr⟩, ⟨n, hu⟩, ⟨N, h1, h2⟩, ⟨own, h3⟩, ⟨E', own', h4⟩⟩ := t
  obtain ⟨s1, _, _⟩ := reach_shows hw0 hb0 hr
  obtain ⟨s2, _, _⟩ := reach_shows hw0 hb0 (.flush ws hr hu)
  obtain ⟨_, l1, w1, b1, _⟩ := reach_ready hw0 hb0 hr ws
  have hrel := fun p => flush_places hw0 hb0 hr hu p
  have h5 := hrel a
  rw [h3, h4] at h5
  have h6 := h5.2
  simp only [scopeOf, Option.some.injEq, Prod.mk.injEq] at h6
  obtain ⟨rfl, rfl⟩ := h6
  have hl : Later st.toHp st'.toHp := by
    have h := ((update_shows n st.toHp).2.2.1 _ _ _ _ _ _ s1 l1 w1 b1 hu).2.1
    exact l1.ext h
  obtain ⟨_, a1⟩ := place_shows a s1 h1 h3
  obtain ⟨_, a2⟩ := place_shows a s2 (tmpl_later hl a h1) h4
  exact ⟨N, _, h2, (shown_open a1).2, (shown_open a2).2, h3, h4, hrel⟩

/-- **[render.callee-change]**: after a flush, a render tag that showed the snippet `i0` and whose callee now
    evaluates to the snippet `i`:
    * if `i` is the same snippet, the tag keeps its content: the same scope, state cells, DOM nodes and
      effects (`Same`);
    * if it is another one, the previous content is destroyed: none of its DOM nodes and effects is left in
      the whole component, and its effects ran exactly their teardowns (`Gone`); and the tag shows a new
      instance of the body of the snippet `i`, in the snippet scope of its arguments: all its DOM nodes and
      effects are new.
    In both cases the content is in the place of the tag: between the DOM of the nodes before the tag and
    that of the nodes after it. -/
theorem callee_change (t : TagFlush O ns x x' st st' ws a j callee opt args E K K') {v0 v : V} {i0 i : Nat}
    (hv0 : (eval O st.cells E callee).2 = .ok v0) (hi0 : O.snip? v0 = some i0)
    (hv : (eval O st'.cells E callee).2 = .ok v) (hi : O.snip? v = some i) :
    ∃ s k k', st'.snips[i]? = some s ∧ K[j]? = some (.blk (i0 + 1) [k]) ∧ K'[j]? = some (.blk (i + 1) [k']) ∧
      ShF O st'.toHp (paramScope O E s.params args s.env) s.body k' ∧
      viewL K' = viewL (K'.take j) ++ (view k' ++ viewL (K'.drop (j + 1))) ∧
      (i = i0 → Same k k') ∧
      (i ≠ i0 → Gone (st.write ws) st' k (ids x') ∧ ∀ c ∈ ids k', st.next ≤ c) := by
  obtain ⟨N, own, h1, h2, h3, h4, h5, h6⟩ := t.shown
  obtain ⟨_, k, _, b2, _⟩ := (slot_shows h2 h1 hv0).1 i0 hi0
  obtain ⟨s, k', c1, c2, c3⟩ := (slot_shows h3 h1 hv).1 i hi
  refine ⟨s, k, k', c1, b2, c2, c3, by simpa [view, viewL] using viewL_at K' j c2, fun h => ?_, fun h => ?_⟩
  · subst h
    have h7 := h6 (tagPlace a j i)
    rw [sub_tag h4, sub_tag h5, b2, c2] at h7
    simpa [Rel] using h7
  · have h7 := h6 (tagPlace a j i0)
    have h8 := h6 (tagPlace a j i)
    rw [sub_tag h4, sub_tag h5, b2, c2] at h7 h8
    have e1 : i0 + 1 ≠ i + 1 := fun e => h (Nat.succ.inj e).symm
    simp only [ite_true, List.getElem?_cons_zero, e1, e1.symm, ite_false] at h7 h8
    exact ⟨h7, h8⟩

/-- **[render.optional]**, updates of an optional render tag `{@render f?.(...)}`:
    * when its callee evaluates to `undefined` or `null` after a flush, the tag shows nothing, and what it
      showed before is destroyed;
    * when the callee was nullish and now evaluates to a snippet, the snippet is rendered at the place of the
      tag. -/
theorem optional_change (t : TagFlush O ns x x' st st' ws a j callee true args E K K') {v0 v : V}
    (hv0 : (eval O st.cells E callee).2 = .ok v0) (hv : (eval O st'.cells E callee).2 = .ok v) :
    (O.snip? v = none → O.nullish v = true → K'[j]? = some (.blk 0 []) ∧
      viewL K' = viewL (K'.take j) ++ viewL (K'.drop (j + 1)) ∧
      ∀ i0, O.snip? v0 = some i0 → ∃ k, K[j]? = some (.blk (i0 + 1) [k]) ∧ Gone (st.write ws) st' k (ids x')) ∧
    (O.snip? v0 = none → ∀ i, O.snip? v = some i → K[j]? = some (.blk 0 []) ∧
      ∃ s k', st'.snips[i]? = some s ∧ K'[j]? = some (.blk (i + 1) [k']) ∧
        ShF O st'.toHp (paramScope O E s.params args s.env) s.body k' ∧
        viewL K' = viewL (K'.take j) ++ (view k' ++ viewL (K'.drop (j + 1))) ∧
        ∀ c ∈ ids k', st.next ≤ c) := by
  obtain ⟨N, own, h1, h2, h3, h4, h5, h6⟩ := t.shown
  constructor
  · intro hn _
    obtain ⟨_, _, c2⟩ := (slot_shows h3 h1 hv).2 hn
    refine ⟨c2, by simpa [view, viewL] using viewL_at K' j c2, fun i0 hi0 => ?_⟩
    obtain ⟨_, k, _, b2, _⟩ := (slot_shows h2 h1 hv0).1 i0 hi0
    have h7 := h6 (tagPlace a j i0)
    rw [sub_tag h4, sub_tag h5, b2, c2] at h7
    simp only [ite_true, List.getElem?_cons_zero, Nat.add_one_ne_zero, ite_false] at h7
    exact ⟨k, b2, h7⟩
  · intro hn i hi
    obtain ⟨_, _, b2⟩ := (slot_shows h2 h1 hv0).2 hn
    obtain ⟨s, k', c1, c2, c3⟩ := (slot_shows h3 h1 hv).1 i hi
    have h7 := h6 (tagPlace a j i)
    rw [sub_tag h4, sub_tag h5, b2, c2] at h7
    simp only [ite_true, List.getElem?_cons_zero, Nat.add_one_ne_zero, ite_false] at h7
    exact ⟨b2, s, k', c1, c2, c3, by simpa [view, viewL] using viewL_at K' j c2, h7⟩

omit [DecidableEq V] in
/-- **[render.optional]**, instantiation, and server rendering: an optional render tag whose callee evaluates
    to `undefined` or `null` creates nothing, without an exception. -/
theorem optional_initial {E : Env V} {callee : Rd V V} {args : List (Rd V V)} {v : V} (hn : O.snip? v = none)
    (hv' : O.nullish v = true) (n : Nat) :
    (∀ st : St V, (eval O st.cells E callee).2 = .ok v →
      mN O (n + 1) E (.render callee true args) st = .ok (.blk 0 [], st)) ∧
    (∀ h : Hp V, (eval O h.cells E callee).2 = .ok v → sN O (n + 1) E (.render callee true args) h = .ok ([], h)) := by
  constructor
  · intro st hv
    have : target O st.toHp E callee true = .ok none := by simp [target, hv, hn, hv']
    simp [mN, this, bind, Except.bind, pure, Except.pure]
  · intro h hv
    have : target O h E callee true = .ok none := by simp [target, hv, hn, hv']
    simp [sN, this, bind, Except.bind, pure, Except.pure]

/-! ## Destruction -/

/-- What follows a state of a component: any number of steps that each assign values to state cells and
    flush. -/
inductive After (O : Ops V) (ns : List (Nd V)) (x : In V) (st : St V) : In V → St V → Prop
  | refl : After O ns x st x st
  | flush {n : Nat} {y y' : In V} {s s' : St V} (ws : List (Nat × V)) : After O ns x st y s →
      uF O n ns y (s.write ws) = .ok (y', s') → After O ns x st y' s'

theorem After.reach {env : Env V} {st0 : St V} (h : Reach O env ns st0 x st) {y : In V} {s : St V}
    (ha : After O ns x st y s) : Reach O env ns st0 y s := by
  induction ha with
  | refl => exact h
  | flush ws _ hu ih => exact .flush ws ih hu

/-- **What is destroyed stays destroyed**: an effect that is not in a reachable instance and was created before
    does nothing in any later step, and it and a DOM node that is not in the instance never come back. -/
theorem gone_forever {env : Env V} {st0 : St V} (h : Reach O env ns st0 x st) {i : Nat} (hi : i ∉ ids x)
    (hl : i < st.next) {y : In V} {s : St V} (ha : After O ns x st y s) :
    i ∉ ids y ∧ ∃ evs, s.log = st.log ++ evs ∧ ofId i evs = [] := by
  suffices i ∉ ids y ∧ i < s.next ∧ ∃ evs, s.log = st.log ++ evs ∧ ofId i evs = [] from ⟨this.1, this.2.2⟩
  induction ha with
  | refl => exact ⟨hi, hl, [], by simp, rfl⟩
  | @flush n y y' s s' ws hb hu ih =>
    obtain ⟨h1, h2, e1, h3, h4⟩ := ih
    obtain ⟨d1, d2⟩ := reach_distinct (hb.reach h)
    obtain ⟨u, _⟩ := (update_new n).2.2.1 _ _ _ _ _ hu d1 (by rw [write_length]; exact d2)
    obtain ⟨_, e2, h5, h6⟩ := (update_events n).2.2.1 _ _ _ _ _ hu
    have hs : (s.write ws).next = s.next := rfl
    refine ⟨fun hm => ?_, Nat.lt_of_lt_of_le h2 (hs ▸ u.le), e1 ++ e2, ?_, ?_⟩
    · rcases u.mem i hm with hm | hm
      · exact h1 hm
      · omega
    · rw [h5]; simp only [St.write]; rw [h3, List.append_assoc]
    · rw [ofId_append, h4, ofId_none, List.append_nil]
      intro ev he e
      rcases h6 ev he with hm | hm
      · exact h1 (e ▸ hm)
      · omega

/-- **[snippet.destroy]**: `k` is the instance of a snippet body that a render tag, the node number `j` of the
    fragment at the place `a`, shows in a reachable instance. After a flush the tag is removed: there is
    nothing at `a` (`if_hidden`, `item_removed`; or the tag is in a snippet that is itself no longer
    rendered, or in any other part that is destroyed). Then the instance of the body is destroyed:
    * none of its DOM nodes is in the component, and none of its effects;
    * in the flush each of its effects ran its teardown, exactly once, with the value of its last run, and
      did not run;
    * in all later steps none of the DOM nodes and effects comes back or does anything. -/
theorem tag_removed {env : Env V} {st0 : St V} (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env)
    (hr : Reach O env ns st0 x st) {n : Nat} (hu : uF O n ns x (st.write ws) = .ok (x', st')) {i : Nat}
    {k : In V} (hk : sub (tagPlace a j i) x = some k) (hx : sub a x' = none) :
    ∃ evs, st'.log = st.log ++ evs ∧ (∀ c ∈ ids k, c ∉ ids x') ∧
      (∀ p ∈ atts k, ofId p.1 evs = [.stop p.1 p.2]) ∧
      ∀ {y : In V} {s : St V}, After O ns x' st' y s → ∀ c ∈ ids k, c ∉ ids y ∧
        ∃ evs, s.log = st'.log ++ evs ∧ ofId c evs = [] := by
  have h1 := flush_places hw0 hb0 hr hu (tagPlace a j i)
  rw [hk, sub_tag_none hx] at h1
  obtain ⟨evs, h2, h3⟩ := h1
  obtain ⟨d1, _⟩ := reach_distinct hr
  have hs := sub_ids _ hk
  refine ⟨evs, h2, fun c hc => (h3 c hc).1, fun p hp => ?_, fun ha c hc => ?_⟩
  · rw [(h3 p.1 (atts_ids k p hp)).2]
    exact one_stop (hs.nodup d1.1) hp
  · refine gone_forever (.flush ws hr hu) (h3 c hc).1 ?_ ha
    have h4 := d1.2 c (hs.subset hc)
    have h5 : (st.write ws).next ≤ st'.next := ((update_events n).2.2.1 _ _ _ _ _ hu).1
    exact Nat.lt_of_lt_of_le h4 h5

omit [DecidableEq V] in
/-- The unmount of the component destroys its instance (sec-destroyeffect), and with it each rendered snippet:
    each effect of `k` runs its teardown, exactly once. -/
theorem unmounted (hd : (ids x).Nodup) {b : List Step} {k : In V} (hk : sub b x = some k) :
    ∃ evs, (st.destroy [x]).log = st.log ++ evs ∧ ∀ p ∈ atts k, ofId p.1 evs = [.stop p.1 p.2] := by
  refine ⟨stopsL [x], rfl, fun p hp => ?_⟩
  simp only [stopsL, List.append_nil]
  rw [sub_stops b hk hd (atts_ids k p hp)]
  exact one_stop ((sub_ids b hk).nodup hd) hp

omit [DecidableEq V] in
/-- An if block whose test evaluates to a falsy value has nothing at the places in its consequent, and with a
    truthy value nothing at those in its alternative (sec-if-block-runtime). -/
theorem if_hidden {h : Hp V} {E1 : Env V} {N : List (Nd V)} {b : List Step} {y : In V}
    (hs : ShF O h E1 N y) {q : Nat} {t : Rd V V} {c d : List (Nd V)} (hq : N[q]? = some (.ifb t c d)) {v : V} {E : Env V}
    {own : List Nat} {L : List (In V)} (he : y = .fr E own L) (hv : (eval O h.cells E t).2 = .ok v) {key m : Nat}
    (hk : key ≠ if O.truthy v then 1 else 0) : sub (.node q :: .part key m :: b) y = none := by
  subst he
  obtain ⟨_, hl⟩ := shown_open hs
  simp only [sub]
  cases hy : L[q]? with
  | none => rfl
  | some z =>
    cases hl.get hq hy with
    | ifb h1 _ => rw [hv] at h1; cases h1; simp [sub, hk]

omit [DecidableEq V] in
/-- An each block has nothing at the places in the items whose position is not in its collection
    (sec-each-block-runtime). -/
theorem item_removed {h : Hp V} {E1 : Env V} {N : List (Nd V)} {b : List Step} {y : In V}
    (hs : ShF O h E1 N y) {q : Nat} {coll : Rd V V} {ctx : String} {idx : Option String} {body : List (Nd V)}
    (hq : N[q]? = some (.each coll ctx idx body)) {v : V} {E : Env V} {own : List Nat} {L : List (In V)}
    (he : y = .fr E own L) (hv : (eval O h.cells E coll).2 = .ok v) {key m : Nat} (hm : (O.list v).length ≤ m) :
    sub (.node q :: .part key m :: b) y = none := by
  subst he
  obtain ⟨_, hl⟩ := shown_open hs
  simp only [sub]
  cases hy : L[q]? with
  | none => rfl
  | some z =>
    cases hl.get hq hy with
    | @each _ _ _ _ _ w ks h1 h2 =>
      rw [hv] at h1; cases h1
      have len : ∀ {envs : List (Env V)} {ks : List (In V)}, ShFs O h envs body ks → ks.length = envs.length := by
        intro envs
        induction envs with
        | nil => intro ks h; cases h; rfl
        | cons e es ih => intro ks h; cases h with | cons _ h => simp [ih h]
      have : ks[m]? = none := by
        rw [List.getElem?_eq_none_iff, len h2]; simpa [itemEnvs] using hm
      simp only [Option.bind_some, sub, this]
      split <;> rfl

/-! ## Identity of snippet values -/

/-- The instance at the place `a` lives from `(x, st)` to a later state: it is there after each flush in
    between. -/
inductive Lives (O : Ops V) (ns : List (Nd V)) (a : List Step) (x : In V) (st : St V) : In V → St V → Prop
  | refl : Lives O ns a x st x st
  | flush {n : Nat} {y y' : In V} {s s' : St V} (ws : List (Nat × V)) : Lives O ns a x st y s →
      uF O n ns y (s.write ws) = .ok (y', s') → (sub a y').isSome = true → Lives O ns a x st y' s'

theorem Lives.after {y : In V} {s : St V} (h : Lives O ns a x st y s) : After O ns x st y s := by
  induction h with
  | refl => exact .refl
  | flush ws _ hu _ ih => exact .flush ws ih hu

/-- A fragment instance keeps its scope and its state cells as long as it lives (sec-flush). -/
theorem same_instance {env : Env V} {st0 : St V} (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env)
    (hr : Reach O env ns st0 x st) {own : List Nat} (hk : sub a x = some (.fr E own K)) {y : In V} {s : St V}
    (h : Lives O ns a x st y s) : ∃ L, sub a y = some (.fr E own L) := by
  induction h with
  | refl => exact ⟨K, hk⟩
  | @flush n y y' s s' ws hb hu ho ih =>
    obtain ⟨L, h1⟩ := ih
    have h2 := flush_places hw0 hb0 (hb.after.reach hr) hu a
    rw [h1] at h2
    cases h3 : sub a y' with
    | none => rw [h3] at ho; cases ho
    | some k =>
      rw [h3] at h2
      have h4 := h2.2
      cases k with
      | fr E' own' L' =>
        simp only [scopeOf, Option.some.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨L', rfl⟩
      | _ => simp [scopeOf] at h4

/-- **[snippet.value.identity]**: the fragment at the place `a` declares the snippet `nm`. There is one snippet
    value, number `i`, such that in every later state as long as this instance of the fragment lives, whatever
    values the state cells have, every read of the name yields this value, without reading a signal: in the
    scope `E` of the instance, which it keeps, and in every scope `E'` lexically inside it that does not
    declare the name again (attributes, handlers, blocks, and the bodies of snippets, wherever they are
    rendered). -/
theorem snippet_identity {env : Env V} {st0 : St V} (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env)
    (hr : Reach O env ns st0 x st) {N : List (Nd V)} (hN : tmpl st.toHp a ns = some N) {own : List Nat}
    (hk : sub a x = some (.fr E own K)) {nm : String} {ps : List (Param V)} {b : List (Nd V)}
    (hm : Nd.snippet nm ps b ∈ N) (hn : (snipNames N).Nodup) (hd : nm ∉ declNames N) :
    ∃ i, ∀ {y : In V} {s : St V}, Lives O ns a x st y s → (∃ L, sub a y = some (.fr E own L)) ∧
      ∀ {h : Hp V} {E' : Env V} {l : List String}, Within O h E E' l → nm ∉ l →
        ∀ σ, envLook O σ E' nm = ([], .ok (O.ofSnip i)) := by
  obtain ⟨h1, _, _⟩ := reach_shows hw0 hb0 hr
  obtain ⟨_, h2⟩ := place_shows a h1 hN hk
  obtain ⟨i, h3, _⟩ := snippet_read O (shown_open h2).1 hn hm hd
  exact ⟨i, fun hl => ⟨same_instance hw0 hb0 hr hk hl, fun hin hx σ => by rw [within_read hin hx σ, h3]⟩⟩

omit [DecidableEq V] in
/-- **[snippet.value.identity]** for one rendering of a fragment, on the client and on the server: both
    instantiate a fragment with `openF`. In its scope and every scope lexically inside it that does not
    declare the name again, each read of the name of a snippet block gives one value, the snippet with the
    parameters and the body of the block. -/
theorem snippet_identity_once {env E : Env V} {N : List (Nd V)} {own : List Nat} {h h' : Hp V}
    (ho : openF O env N h = .ok (E, own, h')) {nm : String} {ps : List (Param V)} {b : List (Nd V)}
    (hm : Nd.snippet nm ps b ∈ N) (hn : (snipNames N).Nodup) (hd : nm ∉ declNames N) :
    ∃ i, h'.snips[i]? = some ⟨ps, b, E⟩ ∧ ∀ {h1 : Hp V} {E' : Env V} {l : List String}, Within O h1 E E' l →
      nm ∉ l → ∀ σ, envLook O σ E' nm = ([], .ok (O.ofSnip i)) := by
  obtain ⟨i, h3, h4⟩ := snippet_read O (openF_spec O ho).1 hn hm hd
  exact ⟨i, h4, fun hin hx σ => by rw [within_read hin hx σ, h3]⟩

end
end

/-! ## Values as callees -/

section
variable {c : Cfg} {nr opt : Bool} {f : TE} {args : List TE} {E : Env TV}

/-- A snippet is the callee that the machine renders: `tag_renders`, `callee_change` and the other theorems
    apply to the tags of a component (`renderNd`). -/
theorem callee_snippet {σ : List TV} {n : Nat} (h : (eval ops σ E (evalS c f)).2 = .ok (.host n)) :
    (eval ops σ E (calleeRd c nr opt args.length f)).2 = .ok (.host n) := by
  rw [calleeRd, eval_bind ops σ E h, eval_lift]
  rfl

theorem target_error {h : Hp TV} {callee : Rd TV TV} {e : TV} (he : (eval ops h.cells E callee).2 = .error e) :
    target ops h E callee opt = .error (.js e) := by simp [target, he]

/-- A render tag whose callee throws fails: at its creation, in a flush, and on the server. -/
theorem tag_fails {e : TV} (n : Nat) :
    (∀ st : St TV, (eval ops st.cells E (calleeRd c nr opt args.length f)).2 = .error e →
      mN ops (n + 1) E (renderNd c nr opt f args) st = .error (.js e) ∧
      ∀ key ks, uN ops (n + 1) E (renderNd c nr opt f args) (.blk key ks) st = .error (.js e)) ∧
    ∀ h : Hp TV, (eval ops h.cells E (calleeRd c nr opt args.length f)).2 = .error e →
      sN ops (n + 1) E (renderNd c nr opt f args) h = .error (.js e) := by
  refine ⟨fun st h => ⟨?_, fun key ks => ?_⟩, fun h h1 => ?_⟩
  · simp [renderNd, mN, target_error h, bind, Except.bind]
  · simp [renderNd, uN, target_error h, bind, Except.bind]
  · simp [renderNd, sN, target_error h1, bind, Except.bind]

theorem fnOf_nullish {v : TV} (h : nullish v = true) : fnOf v = none := by
  cases v <;> first | rfl | cases h

theorem nullish_callee {σ : List TV} {v : TV} (h : (eval ops σ E (evalS c f)).2 = .ok v) (hn : nullish v = true) :
    (eval ops σ E (calleeRd c nr false args.length f)).2 = .error (nullError c nr) := by
  rw [calleeRd, eval_bind ops σ E h, eval_lift]
  simp [checkCallee, fnOf_nullish hn, hn]

/-- **[render.nullish]**: in development mode on the client, a render tag `{@render f(args)}` that is not optional
    and whose callee evaluates to `undefined` or `null`: the rendering fails with an exception, when the tag
    is created (`mN`) and when a flush updates it (`uN`), whatever it showed before. The code of the exception
    is `invalid_snippet` unless the callee is an identifier that denotes a non-reactive binding (`nr`,
    characterized by `nonReactiveCallee_iff`). -/
theorem nullish_throws (hs : c.side = .client) (hd : c.dev = true) (n : Nat) (st : St TV) {v : TV}
    (h : (eval ops st.cells E (evalS c f)).2 = .ok v) (hn : nullish v = true) :
    ∃ e, mN ops (n + 1) E (renderNd c nr false f args) st = .error (.js e) ∧
      (∀ key ks, uN ops (n + 1) E (renderNd c nr false f args) (.blk key ks) st = .error (.js e)) ∧
      (nr = false → e = code "invalid_snippet") := by
  obtain ⟨h1, h2⟩ := (tag_fails (c := c) (nr := nr) (opt := false) (f := f) (args := args) (E := E) n).1 st
    (nullish_callee h hn)
  exact ⟨_, h1, h2, fun h => by simp [nullError, hd, hs, h]⟩

/-- **[render.nullish]** for a whole component: no reachable instance of a component contains, at any depth, a
    render tag that is not optional and whose callee evaluates to `undefined` or `null`. So the rendering of
    a component with such a tag never completes. -/
theorem nullish_never {env : Env TV} {ns : List (Nd TV)} {st0 : St TV} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In TV} {st : St TV} (hr : Reach ops env ns st0 x st) {a : List Step}
    {N : List (Nd TV)} (hN : tmpl st.toHp a ns = some N) {j : Nat} (hj : N[j]? = some (renderNd c nr false f args))
    {own : List Nat} {K : List (In TV)} (hk : sub a x = some (.fr E own K)) {v : TV}
    (h : (eval ops st.cells E (evalS c f)).2 = .ok v) : nullish v = false := by
  cases hn : nullish v with
  | false => rfl
  | true =>
    obtain ⟨h1, _, _⟩ := reach_shows hw0 hb0 hr
    obtain ⟨_, h2⟩ := place_shows a h1 hN hk
    have h3 := (shown_open h2).2
    have hlt : j < K.length := by rw [← h3.length]; exact (List.getElem?_eq_some_iff.mp hj).1
    have h5 := h3.get hj (List.getElem?_eq_getElem hlt)
    have h6 := target_error (opt := false) (nullish_callee (nr := nr) (args := args) h hn)
    generalize K[j] = y at h5
    unfold renderNd at h5
    cases h5 with
    | render h7 _ => rw [h6] at h7; cases h7
    | empty h7 => rw [h6] at h7; cases h7

/-- **[render.optional]** for the tags of a component: with `undefined` or `null` the callee of an optional tag
    evaluates without an exception to a value for which `optional_initial` and `optional_change` say that
    nothing is rendered. -/
theorem optional_callee {σ : List TV} {v : TV} (h : (eval ops σ E (evalS c f)).2 = .ok v) (hn : nullish v = true) :
    (eval ops σ E (calleeRd c nr true args.length f)).2 = .ok v ∧ ops.snip? v = none ∧ ops.nullish v = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [calleeRd, eval_bind ops σ E h, eval_lift]
    simp [checkCallee, fnOf_nullish hn]
  · cases v <;> first | rfl | cases hn
  · cases v <;> first | rfl | cases hn

/-- **[snippet.props.invalid-default]**, the function: `typeof` of the `children` prop that a `let:` directive
    gives is `"function"`, and a render tag whose callee evaluates to it, optional or not, throws the error
    `invalid_default_snippet`: when it is created, in a flush and on the server, in development mode and
    in production mode, with any arguments. `letChildren` says which component elements pass it. -/
theorem invalid_default (n : Nat) (st : St TV) (h : (eval ops st.cells E (evalS c f)).2 = .ok invalidDefault) :
    typeOf invalidDefault = "function" ∧
      mN ops (n + 1) E (renderNd c nr opt f args) st = .error (.js (code "invalid_default_snippet")) ∧
      (∀ key ks, uN ops (n + 1) E (renderNd c nr opt f args) (.blk key ks) st =
        .error (.js (code "invalid_default_snippet"))) ∧
      sN ops (n + 1) E (renderNd c nr opt f args) st.toHp = .error (.js (code "invalid_default_snippet")) := by
  have h1 : (eval ops st.cells E (calleeRd c nr opt args.length f)).2 = .error (code "invalid_default_snippet") := by
    rw [calleeRd, eval_bind ops _ E h, eval_lift]
    rfl
  obtain ⟨h2, h3⟩ := tag_fails (c := c) (nr := nr) (opt := opt) (f := f) (args := args) (E := E) n
  exact ⟨by decide, (h2 st h1).1, (h2 st h1).2, h3 st.toHp h1⟩

end

end SvelteRender.Pkg10TemplateTags08
