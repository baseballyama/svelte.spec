/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: the requirements on `<svelte:element>`, on
  every page that `run` reaches (a mount and any sequence of updates, assignments and an unmount) and at every
  place of the template: in the content of regular elements, of other `<svelte:element>`s, of `#if` blocks and
  of boundaries and their failed snippets.

  svelte-element.create: `create`; svelte-element.tag-change: `tag_change`, `bind_this_replaced`;
  svelte-element.bind-this-null: `bind_this_null`, `bind_this_current`; svelte-element.intro: `replaced_no_intro`,
  `shown_intro`; svelte-element.attributes: `create`, `create_like_regular`, `keep_like_regular`;
  svelte-element.custom-element-props: `custom_element_props`; svelte-element.invalid-name-client:
  `invalid_name_mount`, `invalid_name_flush`, `invalid_name_innermost`; svelte-element.invalid-this-value:
  `invalid_this_mount`, `invalid_this_reached`, `invalid_this_server`; svelte-element.void-content-warning:
  `void_warning_once`, `void_warning_exact`, `void_warning_mount`, `void_warning_once_server`, `no_void_no_warning`,
  `no_warnings`, `no_warnings_server`.
-/
import SvelteRender.Pkg16SpecialElements09Bind

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore
open SvelteRender.Unify.Spread (EK ElS)
open SvelteRender.BindEventsExt.Markup (Obj)

variable {V : Type} {W : World V}

/-! ## Pages -/

theorem mem_inOrder {l : List (Act V)} {a : Act V} : a ∈ inOrder l ↔ a ∈ l := by
  simp only [inOrder, List.mem_append, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h
    cases a <;> simp [h, Act.phase]

/-- The context of an update: intros run, and no scoping block runs for the first time. -/
def updCx : Cx := ⟨true, false⟩

theorem settle_ok {p : Page V} {r : Res V (List (Inst V))} {is : List (Inst V)} (h : (p.settle r).inst = some is) :
    ∃ m l, r = ⟨.ok is, m, l⟩ ∧ (p.settle r).next = m ∧ (p.settle r).log = p.log ++ inOrder l ∧
      (p.settle r).refs = (inOrder l).foldl Act.run p.refs := by
  obtain ⟨v, m, l⟩ := r
  cases v with
  | error e => cases h
  | ok js => cases h; exact ⟨m, l, rfl, rfl, rfl, rfl⟩

theorem settle_error {p : Page V} {r : Res V (List (Inst V))} {e : Err V} {m : Nat} {l : List (Act V)}
    (h : r = ⟨.error e, m, l⟩) : (p.settle r).inst = none ∧ (p.settle r).err = some e := by
  subst h; exact ⟨rfl, rfl⟩

/-- An update of a mounted page that succeeds. -/
theorem update_ok {t : List Node} {p : Page V} {sc : Scope V} {is is' : List (Inst V)} (hi : p.inst = some is)
    (hu : (step W t p (.update sc)).inst = some is') :
    ∃ m l, stepL W updCx sc t is p.next = ⟨.ok is', m, l⟩ ∧ (step W t p (.update sc)).next = m ∧
      (step W t p (.update sc)).log = p.log ++ inOrder l ∧
      (step W t p (.update sc)).refs = (inOrder l).foldl Act.run p.refs := by
  have hs : step W t p (.update sc) = p.settle (stepL W updCx sc t is p.next) := by
    unfold step; simp only [hi]; rfl
  rw [hs] at hu ⊢
  exact settle_ok hu

/-- What a page shows: the instance of a scope, whose elements all have different numbers, used before. -/
structure Shows (W : World V) (t : List Node) (sc : Scope V) (p : Page V) (is : List (Inst V)) : Prop where
  ok : OkL W sc t is
  lt : ∀ x ∈ idsL is, x < p.next
  once : ∀ x, (idsL is).count x ≤ 1

/-- The scope of the last update. -/
def lastScope (sc : Scope V) (ops : List (Op V)) : Scope V :=
  ops.foldl (fun s op => match op with | .update s' => s' | _ => s) sc

theorem ids_le {n m c x a : Nat} (h : a ≤ cap n m c x) (hnm : n ≤ m) (hc : c ≤ 1) :
    a ≤ 1 ∧ (0 < a → x < m) := by
  unfold cap at h
  by_cases k1 : x < n <;> by_cases k2 : x < m <;> simp only [k1, k2, ite_true, ite_false] at h <;>
    exact ⟨by omega, fun _ => by omega⟩

theorem shows_of_step {t : List Node} {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat} {l : List (Act V)}
    (ho : OldL W t is) (hlt : ∀ x ∈ idsL is, x < n) (h1 : ∀ x, (idsL is).count x ≤ 1)
    (h : stepL W cx sc t is n = ⟨.ok js, m, l⟩) {p : Page V} (hp : p.next = m) : Shows W t sc p js := by
  have hm := mono_ok (mono_stepL t _ _ _) h
  have hc := fun x => ids_le (ids_stepL t hlt h x) hm (h1 x)
  exact ⟨ok_stepL t ho h, fun x hx => by rw [hp]; exact (hc x).2 (List.count_pos_iff.mpr hx), fun x => (hc x).1⟩

theorem mount_shows {t : List Node} {intro : Bool} {sc : Scope V} {is : List (Inst V)}
    (h : (mount W t intro sc).inst = some is) : Shows W t sc (mount W t intro sc) is := by
  obtain ⟨m, l, hs, hn, _⟩ := settle_ok h
  exact shows_of_step (.inl rfl) (fun x hx => by cases hx) (fun x => Nat.zero_le _) hs hn

theorem step_shows {t : List Node} {p : Page V} {sc : Scope V} (hp : ∀ is, p.inst = some is → Shows W t sc p is)
    (op : Op V) : ∀ is, (step W t p op).inst = some is →
      Shows W t (match op with | .update s' => s' | _ => sc) (step W t p op) is := by
  intro is h
  cases op with
  | update sc' =>
    cases hi : p.inst with
    | none => unfold step at h; simp only [hi] at h; cases h
    | some is0 =>
      obtain ⟨m, l, hs, hn, _⟩ := update_ok hi h
      have h0 := hp is0 hi
      exact shows_of_step (.inr ⟨sc, h0.ok⟩) h0.lt h0.once hs hn
  | assign x => have := hp is h; exact ⟨this.ok, this.lt, this.once⟩
  | unmount =>
    cases hi : p.inst with
    | none => unfold step at h; simp only [hi] at h; cases h
    | some is0 => unfold step at h; simp only [hi] at h; cases h

/-- **Every page of a run** shows the instance of the scope of the last update. -/
theorem run_shows {t : List Node} {intro : Bool} : ∀ {ops : List (Op V)} {sc : Scope V} {is : List (Inst V)},
    (run W t intro sc ops).inst = some is → Shows W t (lastScope sc ops) (run W t intro sc ops) is := by
  suffices H : ∀ (ops : List (Op V)) (p : Page V) (sc : Scope V), (∀ is, p.inst = some is → Shows W t sc p is) →
      ∀ is, (ops.foldl (step W t) p).inst = some is → Shows W t (lastScope sc ops) (ops.foldl (step W t) p) is from
    fun {ops sc is} h => H ops _ sc (fun _ => mount_shows) is h
  intro ops
  induction ops with
  | nil => intro p sc h is hi; exact h is hi
  | cons op ops ih => intro p sc h is hi; exact ih _ _ (step_shows h op) is hi

/-- A page that a run of the template reaches. -/
def Reach (W : World V) (t : List Node) (p : Page V) : Prop := ∃ intro sc ops, p = run W t intro sc ops

theorem Reach.shows {t : List Node} {p : Page V} (h : Reach W t p) {is : List (Inst V)} (hi : p.inst = some is) :
    ∃ sc, Shows W t sc p is := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact ⟨_, run_shows hi⟩

/-! ## The element that is shown -/

/-- What a sequence of applications of a start tag leaves is the same for a regular element. -/
theorem Made.regular (L : Laws W) {E : EK} {items : List Item} (H : Agree W E items) {sc : Scope V} {s : ElS V}
    {o : Obj V} {d : EData V} (h : Made W true E items sc s o d) :
    Made W false E items sc s o d ∧ KeysOK W items s o := by
  induction h with
  | @new sc s o d h =>
    have := applyTag_agree L (sc := sc) H KeysOK.init
    rw [this.1] at h
    exact ⟨.new h, this.2 _ _ _ h⟩
  | @again _ sc _ _ _ _ _ _ _ h ih =>
    have := applyTag_agree L (sc := sc) H ih.2
    rw [this.1] at h
    exact ⟨.again ih.1 h, this.2 _ _ _ h⟩

theorem okN_dyn {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {i : Inst V} {v : V} {t : String}
    (h : OkN W sc (.dyn ns te items kids) i) (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t) : ∃ e ks, i = .on t e ks ∧ W.valid t = true ∧ e.ns = creationNs ns t ∧
      e.tag = localName ns t ∧ Made W true (madeFacts W ns t) items sc e.els e.prev e.data ∧ OkL W sc kids ks := by
  rw [OkN] at h
  obtain ⟨v', hv', h⟩ := h
  rw [hv] at hv'; cases hv'
  rcases h with ⟨h, _⟩ | ⟨t', e, ks, _, hs', hvl, rfl, h1, h2, h3, h4⟩
  · rw [ht] at h; cases h
  · rw [hs] at hs'; cases hs'
    exact ⟨e, ks, rfl, hvl, h1, h2, h3, h4⟩

/-- **A `<svelte:element>` renders one element with the name of its tag** (svelte-element.create,
    svelte-element.attributes). After every mount and every update of a run, at every place that is shown: when
    the tag expression gives a non-empty String `t'`, the instance is one element whose local name is `t'`,
    lowercased in the HTML namespace; and when the rules for a spread attribute and for a regular element agree
    on the start tag, that element with its attributes, properties, classes, styles and listeners and with its
    content is an instance, in the same scope, of the regular element of that name with the same start tag and
    content. -/
theorem create {t : List Node} {intro : Bool} {sc sc' : Scope V} {ops : List (Op V)} {is : List (Inst V)}
    (hi : (run W t intro sc ops).inst = some is) {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {i : Inst V}
    (hl : Live (lastScope sc ops) t is sc' (.dyn ns te items kids) i) {v : V} {t' : String}
    (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t') :
    ∃ e ks, i = .on t' e ks ∧ e.tag = (if creationNs ns t' == .html then t'.toLower else t') ∧ OkL W sc' kids ks ∧
      (Laws W → Agree W (madeFacts W ns t') items →
        OkN W sc' (.el (creationNs ns t') (localName ns t') items kids) (.el e ks)) := by
  obtain ⟨e, ks, rfl, _, h1, h2, h3, h4⟩ := okN_dyn (hl.ok (run_shows hi).ok) hv ht hs
  refine ⟨e, ks, rfl, h2, h4, fun L H => ?_⟩
  rw [OkN]
  exact ⟨e, ks, rfl, h1, h2, (h3.regular L H).1, h4⟩

/-- **An attribute whose name is a property of a custom element is set as that property, and as a content
    attribute on an element without such a property** (svelte-element.custom-element-props): after every mount
    and update of a run, on the element that is there for the tag `t'` now, whatever elements were there before.
    `madeFacts W ns t'` are the facts of that element: whether it is a custom element, and its property
    setters. -/
theorem custom_element_props (L : Laws W) (hf : W.O.isFn W.O.undef = false) {t : List Node} {intro : Bool}
    {sc sc' : Scope V} {ops : List (Op V)} {is : List (Inst V)} (hi : (run W t intro sc ops).inst = some is) {ns : Ns}
    {te : Js} {items : List Item} {kids : List Node} {t' : String} {e : Elem V} {ks : List (Inst V)}
    (hl : Live (lastScope sc ops) t is sc' (.dyn ns te items kids) (.on t' e ks)) (hN : Named items)
    (hE : (madeFacts W ns t').custom = true → Custom (madeFacts W ns t') items)
    (hnorm : ∀ k ∈ (general items).map (·.1), (madeFacts W ns t').norm k = k) {k : String} {a : AVal}
    (hm : .tag (.attr k a) ∈ items) (hG : Generic W (madeFacts W ns t') k a) :
    ∃ v, attrValue W.C sc' a = .ok v ∧
      ((madeFacts W ns t').custom = true → (madeFacts W ns t').hasSetter k = true →
        (e.els.props k).getD W.O.undef = v ∧ e.els.attrs k = none) ∧
      ((madeFacts W ns t').hasSetter k = false → e.els.attrs k = if W.O.nullish v then none else some v) := by
  have h := hl.ok (run_shows hi).ok
  rw [OkN] at h
  obtain ⟨v, _, h | ⟨t0, e0, ks0, _, _, _, he, _, _, hM, _⟩⟩ := h
  · cases h.2
  cases he
  have H : ∀ {sc : Scope V} {s : ElS V} {o : Obj V} {d : EData V}, Made W true (madeFacts W ns t') items sc s o d →
      KeysAre W (madeFacts W ns t') items s o ∧ ∀ p ∈ general items, Generic W (madeFacts W ns t') p.1 p.2 →
        ∃ v, attrValue W.C sc p.2 = .ok v ∧ KeyIs W (madeFacts W ns t') s p.1 v := by
    intro sc s o d h
    induction h with
    | new h => exact applyTag_shown L hN hE hnorm (.init L hf) h
    | again _ h ih => exact applyTag_shown L hN hE hnorm ih.1 h
  exact (H hM).2 (k, a) (mem_general.mpr hm) hG

/-! ## A change of the tag -/

/-- What an update does at a place that it keeps. -/
theorem update_place {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {a : Node} {i i' : Inst V}
    (hb : Both sc t is is' sc' a i i') : ∃ l n1 m1 l1, (step W t p (.update sc)).log = p.log ++ inOrder l ∧ p.next ≤ n1 ∧
      stepN W updCx sc' a (some i) n1 = ⟨.ok i', m1, l1⟩ ∧ (∀ b ∈ l1, b ∈ l) ∧
      (∀ x f, x ∈ idsN i' → .intro x f ∈ l → .intro x f ∈ l1) ∧ (∀ x ∈ idsN i, x ∉ idsN i' → x ∉ idsL is') ∧
      (∀ x ∈ idsN i, x < p.next) := by
  obtain ⟨sc0, h0⟩ := hr.shows hi
  obtain ⟨m, l, hs, hn, hl, _⟩ := update_ok hi hu
  have h1 := shows_of_step (.inr ⟨sc0, h0.ok⟩) h0.lt h0.once hs hn
  obtain ⟨n1, m1, l1, h2, h3, h4, h5, h6, h7⟩ := both_step hb hs h0.lt h0.once
  exact ⟨l, n1, m1, l1, hl, h2, h3, h4, fun x f hx => h5 x f hx h1.once, h6, h7⟩

/-- The step at a place whose tag changed from a String to another one. -/
theorem changed {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {t0 t' : String}
    {e : Elem V} {ks : List (Inst V)} {v : V} {i' : Inst V} {n m : Nat} {l : List (Act V)}
    (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t') (hne : t0 ≠ t')
    (h : stepN W cx sc (.dyn ns te items kids) (some (.on t0 e ks)) n = ⟨.ok i', m, l⟩) :
    ∃ r ks' lk, i' = .on t' r.1 ks' ∧
      mkElem W ⟨false, cx.first⟩ sc true (creationNs ns t') (localName ns t') items n = ⟨.ok r, n + 1, []⟩ ∧
      stepL W ⟨false, cx.first⟩ sc kids [] (n + 1) = ⟨.ok ks', m, lk⟩ ∧
      l = endN W (.dyn ns te items kids) (.on t0 e ks) ++ (r.2 ++ lk) := by
  have hk : cx.keep (some (.on t0 e ks)) = ⟨false, cx.first⟩ := by simp [Cx.keep, isOn]
  obtain ⟨v', hv', h⟩ := dyn_cases h
  rw [hv] at hv'; cases hv'
  rcases h with ⟨h, _⟩ | ⟨t1, _, hs', h⟩
  · rw [ht] at h; cases h
  · rw [hs] at hs'; cases hs'
    rcases h with ⟨_, _, _, _, _, hold, _⟩ | ⟨r, ks', lk, _, _, rfl, hu, hk', rfl⟩
    · cases sameTag_some hold; exact absurd rfl hne
    · rw [hk] at hu hk'
      exact ⟨r, ks', lk, rfl, hu, hk', by simp [voidActs, endO]⟩

/-- **When the tag changes to a different String, the element and its content are replaced**
    (svelte-element.tag-change): in every update of every page of a run, at every place around which the nodes
    are kept.
    * The new element has the name of the new tag; its start tag was applied to a new element, and its content was
      instantiated from nothing, in the scope of the update.
    * No element of the new instance was used before (`p.next ≤ x`), and none of the old element and its content
      is anywhere in the page after the update.
    * The teardowns of the old element and its content are among the acts of the update. -/
theorem tag_change {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {ns : Ns} {te : Js} {items : List Item}
    {kids : List Node} {t0 t' : String} {e : Elem V} {ks : List (Inst V)} {i' : Inst V}
    (hb : Both sc t is is' sc' (.dyn ns te items kids) (.on t0 e ks) i') {v : V} (hv : W.C.eval sc' te = .ok v)
    (ht : W.C.truthy v = true) (hs : W.C.string? v = some t') (hne : t0 ≠ t') :
    ∃ e' ks' new, i' = .on t' e' ks' ∧ (step W t p (.update sc)).log = p.log ++ new ∧
      e'.tag = localName ns t' ∧ e'.ns = creationNs ns t' ∧
      applyTag W true (madeFacts W ns t') sc' items ElS.init [] = .ok (e'.els, e'.prev, e'.data) ∧
      (∃ cx n m l, stepL W cx sc' kids [] n = ⟨.ok ks', m, l⟩) ∧
      (∀ x ∈ idsN i', p.next ≤ x) ∧ (∀ x ∈ idsN (.on t0 e ks), x < p.next ∧ x ∉ idsL is') ∧
      ∀ a ∈ endN W (.dyn ns te items kids) (.on t0 e ks), a ∈ new := by
  obtain ⟨l, n1, m1, l1, hl, h1, h2, h3, _, h5, h6⟩ := update_place hr hi hu hb
  obtain ⟨r, ks', lk, rfl, hm, hk, rfl⟩ := changed hv ht hs hne h2
  obtain ⟨_, _, hid, hns, htg, htag, _⟩ := mkElem_ok hm
  have hnew : ∀ x ∈ idsN (.on t' r.1 ks'), p.next ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hid]; exact h1
    · have hc := ids_stepL kids (is := []) (fun _ h => by cases h) hk x
      have hp := List.count_pos_iff.mpr hx
      unfold cap at hc
      by_cases k : x < n1 + 1
      · simp only [k, ite_true, idsL, List.count_nil] at hc; omega
      · omega
  exact ⟨r.1, ks', inOrder l, rfl, hl, htg, hns, htag, ⟨_, _, _, _, hk⟩, hnew,
    fun x hx => ⟨h6 x hx, h5 x hx fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h6 x hx) (hnew x h))⟩,
    fun a ha => mem_inOrder.mpr (h3 a (List.mem_append_left _ ha))⟩

/-! ## `bind:this` -/

theorem cnt_pos {x : String} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} (h : .bindThis x ∈ items) :
    0 < cntN x (.dyn ns te items kids) := by
  rw [cntN]
  have := List.length_pos_of_mem (mem_boundI 0 h)
  omega

/-- The number of the element that a `<svelte:element>` shows. -/
def shownId : Inst V → List Nat
  | .on _ e _ => [e.id]
  | _ => []

/-- The only element with the directive, when the element of a place has it. -/
theorem bound_place {x : String} {t : List Node} {sc sc' : Scope V} {is : List (Inst V)} {ns : Ns} {te : Js}
    {items : List Item} {kids : List Node} {i : Inst V} (hc : cntL x t = 1) (hx : .bindThis x ∈ items)
    (hl : Live sc t is sc' (.dyn ns te items kids) i) :
    boundL x t is = shownId i := by
  obtain ⟨h1, h2⟩ := hl.turn (Nat.le_of_eq hc) (cnt_pos hx)
  rw [h1]
  cases i with
  | on t' e ks =>
    have hi := mem_boundI e.id hx
    have hlen := boundI_length x e.id 0 items
    have hpos := List.length_pos_of_mem hi
    rw [cntN] at h2
    rw [boundN, nil_of_len (boundL_len x kids ks) (by omega), List.append_nil]
    match hb : boundI x e.id items with
    | [] => rw [hb] at hi; cases hi
    | [y] => rw [hb] at hi; simp only [List.mem_singleton] at hi; rw [shownId, hi]
    | y :: z :: l => rw [hb] at hlen; simp only [List.length_cons] at hlen; omega
  | _ => simp [boundN, shownId]

theorem Both.live {sc sc' : Scope V} {t : List Node} {is is' : List (Inst V)} {a : Node} {i i' : Inst V}
    (h : Both sc t is is' sc' a i i') : (∃ sc1 sc2, Live sc1 t is sc2 a i) ∧ Live sc t is' sc' a i' := by
  refine ⟨?_, ?_⟩
  · have : ∀ sc1, ∃ sc2, Live sc1 t is sc2 a i := by
      induction h with
      | head => exact fun sc1 => ⟨_, .head⟩
      | tail _ ih => exact fun sc1 => (ih sc1).imp fun _ h => .tail h
      | el _ ih => exact fun sc1 => (ih sc1).imp fun _ h => .el h
      | dyn _ ih => exact fun sc1 => (ih sc1).imp fun _ h => .dyn h
      | ifb _ ih => exact fun sc1 => (ih sc1).imp fun _ h => .ifb h
      | bound _ ih => exact fun sc1 => (ih sc1).imp fun _ h => .bound h
      | failed _ ih => exact fun sc1 => (ih _).imp fun _ h => .failed h
    exact ⟨[], this []⟩
  · induction h with
    | head => exact .head
    | tail _ ih => exact .tail ih
    | el _ ih => exact .el ih
    | dyn _ ih => exact .dyn ih
    | ifb _ ih => exact .ifb ih
    | bound _ ih => exact .bound ih
    | failed _ ih => exact .failed ih

/-- What an update does to a variable that holds the element of a place. -/
theorem bind_update {t : List Node} {p : Page V} {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {x : String} (hc : cntL x t = 1) {ns : Ns}
    {te : Js} {items : List Item} {kids : List Node} (hx : .bindThis x ∈ items) {t0 : String} {e : Elem V}
    {ks : List (Inst V)} {i' : Inst V} (hb : Both sc t is is' sc' (.dyn ns te items kids) (.on t0 e ks) i')
    (href : p.refs x = .node e.id) :
    (step W t p (.update sc)).refs x = match i' with | .on _ e' _ => .node e'.id | _ => .null := by
  obtain ⟨m, l, hs, _, _, hrf⟩ := update_ok hi hu
  obtain ⟨⟨_, _, h1⟩, h2⟩ := hb.live
  have b1 := bound_place hc hx h1
  have b2 := bound_place hc hx h2
  have := turn_refs (refs := p.refs) (turn_stepL x t (Nat.le_of_eq hc) hs) (by rw [b1]; exact href)
    (by have := boundL_len x t is'; omega)
  rw [hrf]
  rw [b1, b2] at this
  simp only [shownId] at this
  cases i' with
  | on t' e' ks' => exact this.1
  | _ => exact this.2 (by simp) rfl

/-- **`bind:this` becomes null when the element is removed because the tag became falsy**
    (svelte-element.bind-this-null): in every update of a page whose variable `x` holds the element (see
    `bind_this_current`), at every place around which the nodes are kept, for a directive that is the only one
    for its variable. -/
theorem bind_this_null {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {x : String} (hc : cntL x t = 1) {ns : Ns}
    {te : Js} {items : List Item} {kids : List Node} (hx : .bindThis x ∈ items) {t0 : String} {e : Elem V}
    {ks : List (Inst V)} {i' : Inst V} (hb : Both sc t is is' sc' (.dyn ns te items kids) (.on t0 e ks) i')
    (href : p.refs x = .node e.id) {v : V} (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = false) :
    i' = .off ∧ (step W t p (.update sc)).refs x = .null := by
  obtain ⟨_, _, _, _, _, _, h2, _⟩ := update_place hr hi hu hb
  rw [off_eq hv ht] at h2
  cases h2
  exact ⟨rfl, bind_update hi hu hc hx hb href⟩

/-- **`bind:this` holds the new element after the tag changed** (svelte-element.tag-change). -/
theorem bind_this_replaced {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {x : String} (hc : cntL x t = 1) {ns : Ns}
    {te : Js} {items : List Item} {kids : List Node} (hx : .bindThis x ∈ items) {t0 t' : String} {e : Elem V}
    {ks : List (Inst V)} {i' : Inst V} (hb : Both sc t is is' sc' (.dyn ns te items kids) (.on t0 e ks) i')
    (href : p.refs x = .node e.id) {v : V} (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t') (hne : t0 ≠ t') :
    ∃ e' ks', i' = .on t' e' ks' ∧ e'.id ≠ e.id ∧ (step W t p (.update sc)).refs x = .node e'.id := by
  obtain ⟨e', ks', _, rfl, _, _, _, _, _, h1, h2, _⟩ := tag_change hr hi hu hb hv ht hs hne
  refine ⟨e', ks', rfl, fun h => ?_, bind_update hi hu hc hx hb href⟩
  have := h1 e'.id (List.mem_cons_self ..)
  have := (h2 e.id (List.mem_cons_self ..)).1
  omega

/-- **`bind:this` holds the element that is shown** (svelte-element.attributes), on every page of a run in which
    user code does not assign the variable. -/
theorem bind_this_current {t : List Node} {intro : Bool} {sc : Scope V} {ops : List (Op V)} {is : List (Inst V)} {x : String}
    (hc : cntL x t = 1) (hops : ∀ op ∈ ops, op ≠ .assign x) (hi : (run W t intro sc ops).inst = some is)
    {sc0 sc' : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} (hx : .bindThis x ∈ items) {t0 : String}
    {e : Elem V} {ks : List (Inst V)} (hl : Live sc0 t is sc' (.dyn ns te items kids) (.on t0 e ks)) :
    (run W t intro sc ops).refs x = .node e.id := by
  have len : ∀ is : List (Inst V), (boundL x t is).length ≤ 1 := fun is => by have := boundL_len x t is; omega
  have H : ∀ (ops : List (Op V)) (p : Page V), (∀ op ∈ ops, op ≠ .assign x) →
      (∀ is, p.inst = some is → RefIs (boundL x t is) (p.refs x)) →
      ∀ is, (ops.foldl (step W t) p).inst = some is → RefIs (boundL x t is) ((ops.foldl (step W t) p).refs x) := by
    intro ops
    induction ops with
    | nil => intro p _ h is hi; exact h is hi
    | cons op ops ih =>
      intro p ho h
      refine ih _ (fun op h => ho op (List.mem_cons_of_mem _ h)) fun is hi => ?_
      cases op with
      | update sc =>
        cases h0 : p.inst with
        | none => unfold step at hi; simp only [h0] at hi; cases hi
        | some is0 =>
          obtain ⟨m, l, hs, _, _, hrf⟩ := update_ok h0 hi
          rw [hrf]
          exact (turn_refs (turn_stepL x t (Nat.le_of_eq hc) hs) (h is0 h0) (len is)).1
      | assign y =>
        have hne : x ≠ y := fun e => ho (.assign y) (List.mem_cons_self ..) (by rw [e])
        have := h is hi
        show RefIs _ (setRef p.refs y .other x)
        rw [setRef, ite_eq_right hne]
        exact this
      | unmount =>
        cases h0 : p.inst with
        | none => unfold step at hi; simp only [h0] at hi; cases hi
        | some is0 => unfold step at hi; simp only [h0] at hi; cases hi
  have := H ops (mount W t intro sc) hops (fun is hi => by
    obtain ⟨m, l, hs, _, _, hrf⟩ := settle_ok hi
    have hm : (mount W t intro sc).refs = _ := hrf
    rw [hm]
    have ht := turn_stepL x t (Nat.le_of_eq hc) hs
    rw [boundL_nil] at ht
    exact (turn_refs ht (.inl rfl) (len is)).1) is hi
  rw [bound_place hc hx hl] at this
  exact this

/-! ## Intros -/

/-- **No intro runs for an element that replaces another one, nor in its content** (svelte-element.intro). -/
theorem replaced_no_intro {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {ns : Ns} {te : Js} {items : List Item}
    {kids : List Node} {t0 t' : String} {e : Elem V} {ks : List (Inst V)} {i' : Inst V}
    (hb : Both sc t is is' sc' (.dyn ns te items kids) (.on t0 e ks) i') {v : V} (hv : W.C.eval sc' te = .ok v)
    (ht : W.C.truthy v = true) (hs : W.C.string? v = some t') (hne : t0 ≠ t') :
    ∃ new, (step W t p (.update sc)).log = p.log ++ new ∧ ∀ x ∈ idsN i', ∀ f, .intro x f ∉ new := by
  obtain ⟨l, n1, m1, l1, hl, _, h2, _, h4, _⟩ := update_place hr hi hu hb
  obtain ⟨r, ks', lk, rfl, hm, hk, rfl⟩ := changed hv ht hs hne h2
  refine ⟨_, hl, fun x hx f hf => ?_⟩
  have := h4 x f hx (mem_inOrder.mp hf)
  rcases List.mem_append.mp this with h | h
  · cases endN_isEnd _ _ _ h
  · rcases List.mem_append.mp h with h | h
    · cases ((dirNew_intro (mkElem_ok hm).2.2.2.2.2.2).1 x f h).2
    · cases (intro_stepL kids hk x f h).2

/-- **The intros of an element run when it is created after a falsy value** (svelte-element.intro), whether they
    are local or global (`g`): each `transition:` or `in:` directive of the start tag is evaluated in the scope of
    the update and its intro runs on the new element. `block_like` says that the acts are those of an `#if`
    block that begins to show the element. -/
theorem shown_intro {t : List Node} {p : Page V} (hr : Reach W t p) {sc sc' : Scope V} {is is' : List (Inst V)}
    (hi : p.inst = some is) (hu : (step W t p (.update sc)).inst = some is') {ns : Ns} {te : Js} {items : List Item}
    {kids : List Node} {t' : String} {i' : Inst V} (hb : Both sc t is is' sc' (.dyn ns te items kids) .off i') {v : V}
    (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t') :
    ∃ e ks new, i' = .on t' e ks ∧ (step W t p (.update sc)).log = p.log ++ new ∧
      ∀ f g, .intro f g ∈ items → ∃ w, W.C.eval sc' f = .ok w ∧ .intro e.id w ∈ new := by
  obtain ⟨l, n1, m1, l1, hl, _, h2, h3, _⟩ := update_place hr hi hu hb
  obtain ⟨v', hv', h⟩ := dyn_cases h2
  rw [hv] at hv'; cases hv'
  rcases h with ⟨h, _⟩ | ⟨t1, _, hs', h⟩
  · rw [ht] at h; cases h
  · rw [hs] at hs'; cases hs'
    rcases h with ⟨_, _, _, _, _, hold, _⟩ | ⟨r, ks', lk, _, _, rfl, hm, _, rfl⟩
    · cases hold
    · obtain ⟨_, _, hid, _, _, _, hd⟩ := mkElem_ok hm
      refine ⟨r.1, ks', _, rfl, hl, fun f g hfg => ?_⟩
      obtain ⟨w, hw, h⟩ := (dirNew_intro hd).2 f g hfg rfl (.inr rfl)
      exact ⟨w, hw, mem_inOrder.mpr (h3 _ (List.mem_append_right _ (List.mem_append_left _ (by rw [hid]; exact h))))⟩

/-! ## Exceptions -/

/-- **Mounting a template with an invalid name** (svelte-element.invalid-name-client): wherever the element is, the
    page is the one of the same template with an expression tag there that throws the exception of the DOM. -/
theorem invalid_name_mount {sc : Scope V} {ns : Ns} {te f : Js} {items : List Item} {kids : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hvalid : W.valid t = false) (hvoid : SvelteSSR.isVoid t.toList = false)
    (hf : W.C.eval sc f = .error (.js (W.domErr t))) (pre post : List Node) (p : Place) (intro : Bool) :
    mount W (pre ++ p.fill (.dyn ns te items kids) :: post) intro sc =
      mount W (pre ++ p.fill (.text [.expr f]) :: post) intro sc := by
  unfold mount
  rw [alike_list (fun cx n => invalid_name_handled hv ht hs hvalid hvoid hf p cx n) post _ pre]

theorem single_error {cx : Cx} {sc : Scope V} {a : Node} {is : List (Inst V)} {n m : Nat} {e : Err V} {l : List (Act V)}
    (h : stepN W cx sc a is.head? n = ⟨.error e, m, l⟩) (post : List Node) :
    stepL W cx sc (a :: post) is n = ⟨.error e, m, l⟩ := by
  rw [stepL]; exact bind_of_err h

/-- Without a boundary the exception of the DOM leaves the mount, and nothing is mounted. -/
theorem invalid_name_uncaught {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids post : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hvalid : W.valid t = false) (intro : Bool) :
    (mount W (.dyn ns te items kids :: post) intro sc).err = some (.js (W.domErr t)) ∧
      (mount W (.dyn ns te items kids :: post) intro sc).inst = none :=
  (settle_error (single_error (is := []) (invalid_name hv ht hs rfl hvalid 0) post)).symm

/-- An update that changes the tag to an invalid name throws the exception of the DOM. -/
theorem invalid_name_update {p : Page V} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids post : List Node}
    {i : Inst V} {is : List (Inst V)} (hi : p.inst = some (i :: is)) {v : V} {t : String} (hv : W.C.eval sc te = .ok v)
    (ht : W.C.truthy v = true) (hs : W.C.string? v = some t) (hnew : sameTag t (some i) = none)
    (hvalid : W.valid t = false) :
    (step W (.dyn ns te items kids :: post) p (.update sc)).err = some (.js (W.domErr t)) ∧
      (step W (.dyn ns te items kids :: post) p (.update sc)).inst = none := by
  have hs' : step W (.dyn ns te items kids :: post) p (.update sc) =
      p.settle (stepL W updCx sc (.dyn ns te items kids :: post) (i :: is) p.next) := by
    unfold step; simp only [hi]; rfl
  rw [hs']
  exact (settle_error (single_error (is := i :: is) (invalid_name hv ht hs hnew hvalid p.next) post)).symm

/-- A boundary around the element shows its failed snippet with the exception of the DOM, when the element is
    first created and when its tag changes to an invalid name; the content of the boundary is destroyed. -/
theorem invalid_name_boundary {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids post fs : List Node}
    {x : String} {old : Option (Inst V)} {ks : List (Inst V)} (ho : oldBound old = (none, ks)) {v : V} {t : String}
    (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hnew : sameTag t ks.head? = none) (hvalid : W.valid t = false) (n : Nat) :
    stepN W cx sc (.bound (.dyn ns te items kids :: post) (some (x, fs))) old n =
      let q := stepL W cx ((x, .val (W.domErr t)) :: sc) fs [] n
      ⟨q.val.map (.bound (some (W.domErr t))), q.next, voidActs W ks.head?.isNone t kids ++
        endL W (.dyn ns te items kids :: post) ks ++ q.acts⟩ := by
  rw [boundary_handles ho (single_error (invalid_name hv ht hs hnew hvalid n) post)]
  have h1 : (voidActs W ks.head?.isNone t kids).filter Act.isWarn = voidActs W ks.head?.isNone t kids :=
    List.filter_eq_self.mpr voidActs_isWarn
  have h2 : (endO W (.dyn ns te items kids) ks.head?).filter Act.isWarn = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by have := endO_isEnd _ _ a ha; cases a <;> simp_all [Act.isEnd, Act.isWarn]
  rw [List.filter_append, h1, h2, List.append_nil]

/-- `Reaches cx sc t is n cx' sc' a old k`: when the fragment `t` with the instances `is` (none for a mount) is
    instantiated or updated in the scope `sc`, the step gets to the node `a`, whose instance is `old`, in the scope
    `sc'`: the nodes before it and the start tags around it succeed, and the `<svelte:element>`s and `#if` blocks
    around it show their content. Between the fragment and the node there is no boundary with a failed snippet. -/
inductive Reaches (W : World V) : Cx → Scope V → List Node → List (Inst V) → Nat →
    Cx → Scope V → Node → Option (Inst V) → Nat → Prop where
  | head {cx sc a rest is n} : Reaches W cx sc (a :: rest) is n cx sc a is.head? n
  | tail {cx sc c rest is n cx' sc' a old k i m l} : stepN W cx sc c is.head? n = ⟨.ok i, m, l⟩ →
      Reaches W cx sc rest is.tail m cx' sc' a old k → Reaches W cx sc (c :: rest) is n cx' sc' a old k
  | el {cx sc ns tag items kids rest is n cx' sc' a old k r m l} :
      elemStep W cx sc ns tag items (oldEl is.head?) n = ⟨.ok r, m, l⟩ →
      Reaches W cx sc kids (((oldEl is.head?).map (·.2)).getD []) m cx' sc' a old k →
      Reaches W cx sc (.el ns tag items kids :: rest) is n cx' sc' a old k
  | kept {cx sc ns te items kids rest is n cx' sc' a old k v t e ks r m l} : W.C.eval sc te = .ok v →
      W.C.truthy v = true → W.C.string? v = some t → sameTag t is.head? = some (e, ks) →
      updElem W sc true items e n = ⟨.ok r, m, l⟩ → Reaches W cx sc kids ks m cx' sc' a old k →
      Reaches W cx sc (.dyn ns te items kids :: rest) is n cx' sc' a old k
  | made {cx sc ns te items kids rest is n cx' sc' a old k v t r m l} : W.C.eval sc te = .ok v →
      W.C.truthy v = true → W.C.string? v = some t → sameTag t is.head? = none → W.valid t = true →
      mkElem W (cx.keep is.head?) sc true (creationNs ns t) (localName ns t) items n = ⟨.ok r, m, l⟩ →
      Reaches W (cx.keep is.head?) sc kids [] m cx' sc' a old k →
      Reaches W cx sc (.dyn ns te items kids :: rest) is n cx' sc' a old k
  | shown {cx sc test body rest is n cx' sc' a old k v ks} : W.C.eval sc test = .ok v → W.C.truthy v = true →
      oldIf is.head? = some (true, ks) → Reaches W cx sc body ks n cx' sc' a old k →
      Reaches W cx sc (.ifb test body :: rest) is n cx' sc' a old k
  | opened {cx sc test body rest is n cx' sc' a old k v} : W.C.eval sc test = .ok v → W.C.truthy v = true →
      (∀ ks, oldIf is.head? ≠ some (true, ks)) →
      Reaches W { cx with first := (oldIf is.head?).isNone } sc body [] n cx' sc' a old k →
      Reaches W cx sc (.ifb test body :: rest) is n cx' sc' a old k
  | bound {cx sc kids rest is n cx' sc' a old k ks} : oldBound is.head? = (none, ks) →
      Reaches W cx sc kids ks n cx' sc' a old k → Reaches W cx sc (.bound kids none :: rest) is n cx' sc' a old k

theorem single_fails {cx : Cx} {sc : Scope V} {a : Node} {is : List (Inst V)} {n m : Nat} {e : Err V}
    (h : ∃ l, stepN W cx sc a is.head? n = ⟨.error e, m, l⟩) (post : List Node) :
    ∃ l, stepL W cx sc (a :: post) is n = ⟨.error e, m, l⟩ := h.imp fun _ h => single_error h post

/-- An exception at a place that the step gets to ends the step of the whole fragment, wherever the place is. -/
theorem Reaches.throws {cx cx' : Cx} {sc sc' : Scope V} {t : List Node} {is : List (Inst V)} {n k m : Nat} {a : Node}
    {old : Option (Inst V)} {e : V} {l : List (Act V)} (h : Reaches W cx sc t is n cx' sc' a old k)
    (he : stepN W cx' sc' a old k = ⟨.error (.js e), m, l⟩) :
    ∃ l', stepL W cx sc t is n = ⟨.error (.js e), m, l'⟩ := by
  induction h with
  | head => exact ⟨l, single_error he _⟩
  | tail h1 _ ih =>
    obtain ⟨_, h2⟩ := ih he
    rw [stepL, bind_of_ok h1, bind_of_err h2]
    exact ⟨_, rfl⟩
  | el h1 _ ih =>
    obtain ⟨_, h2⟩ := ih he
    refine single_fails ?_ _
    · rw [stepN, bind_of_ok h1, bind_of_err h2]; exact ⟨_, rfl⟩
  | kept hv ht hs ho h1 _ ih =>
    obtain ⟨_, h2⟩ := ih he
    refine single_fails ?_ _
    · rw [keep_eq hv ht hs ho, bind_of_ok h1, emit_run, bind_of_err h2]; exact ⟨_, rfl⟩
  | made hv ht hs ho hvalid h1 _ ih =>
    obtain ⟨_, h2⟩ := ih he
    refine single_fails ?_ _
    · rw [make_eq hv ht hs ho, bind_of_ok (x := checkName W _) (a := ()) (l := []) (by unfold checkName; rw [hvalid]; rfl),
        bind_of_ok h1, emit_run, bind_of_err h2]; exact ⟨_, rfl⟩
  | shown hv ht ho _ ih =>
    obtain ⟨_, h2⟩ := ih he
    refine single_fails ?_ _
    · rw [stepN, lift_run hv]
      simp only [ho, ht]
      rw [bind_of_err h2]
      exact ⟨_, rfl⟩
  | @opened _ _ _ _ _ is _ _ _ _ _ _ _ hv ht ho _ ih =>
    obtain ⟨_, h2⟩ := ih he
    refine single_fails ?_ _
    · rw [stepN, lift_run hv]
      cases h3 : oldIf is.head? with
      | none =>
        rw [h3] at h2
        simp only [ht]
        exact ⟨_, bind_of_err h2⟩
      | some q =>
        obtain ⟨b, ks⟩ := q
        cases b with
        | true => exact absurd h3 (ho ks)
        | false =>
          rw [h3] at h2
          simp only [ht]
          exact ⟨_, bind_of_err h2⟩
  | bound ho _ ih =>
    obtain ⟨_, h2⟩ := ih he
    exact ⟨_, single_error (boundary_rethrows ho h2) _⟩

/-- **The exception of the DOM leaves a flush, from any place** (svelte-element.invalid-name-client): when an update
    gets to a `<svelte:element>`, however deep, whose tag is a new String that the DOM does not accept, and no
    boundary with a failed snippet is around it, the flush throws the exception of the DOM. -/
theorem invalid_name_flush {t : List Node} {p : Page V} {sc sc' : Scope V} {is : List (Inst V)} (hi : p.inst = some is)
    {cx : Cx} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {old : Option (Inst V)} {k : Nat}
    (hr : Reaches W updCx sc t is p.next cx sc' (.dyn ns te items kids) old k) {v : V} {t' : String}
    (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t')
    (hnew : sameTag t' old = none) (hvalid : W.valid t' = false) :
    (step W t p (.update sc)).err = some (.js (W.domErr t')) ∧ (step W t p (.update sc)).inst = none := by
  obtain ⟨_, h⟩ := hr.throws (invalid_name hv ht hs hnew hvalid k)
  have hs' : step W t p (.update sc) = p.settle (stepL W updCx sc t is p.next) := by
    unfold step; simp only [hi]; rfl
  rw [hs']
  exact (settle_error h).symm

/-- **The innermost boundary with a failed snippet handles the exception of the DOM, from any place in its
    content** (svelte-element.invalid-name-client), at the first render and in an update: it shows the snippet with
    the exception, and the content that it had is destroyed. -/
theorem invalid_name_innermost {cx cx' : Cx} {sc sc' : Scope V} {content fs : List Node} {x : String}
    {b : Option (Inst V)} {ks : List (Inst V)} (ho : oldBound b = (none, ks)) {n k : Nat} {ns : Ns} {te : Js}
    {items : List Item} {kids : List Node} {old : Option (Inst V)}
    (hr : Reaches W cx sc content ks n cx' sc' (.dyn ns te items kids) old k) {v : V} {t : String}
    (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hnew : sameTag t old = none) (hvalid : W.valid t = false) :
    ∃ warns, (∀ a ∈ warns, a.isWarn = true) ∧ stepN W cx sc (.bound content (some (x, fs))) b n =
      let q := stepL W cx ((x, .val (W.domErr t)) :: sc) fs [] k
      ⟨q.val.map (.bound (some (W.domErr t))), q.next, warns ++ endL W content ks ++ q.acts⟩ := by
  obtain ⟨l, h⟩ := hr.throws (invalid_name hv ht hs hnew hvalid k)
  exact ⟨l.filter Act.isWarn, fun a ha => (List.mem_filter.mp ha).2, boundary_handles ho h⟩

/-- **A value that is truthy and no String throws from any place that is instantiated** (svelte-element.invalid-this-value),
    in development mode: at the mount, and in an update that shows the place for the first time. -/
theorem invalid_this_reached {cx cx' : Cx} {sc sc' : Scope V} {t : List Node} {is : List (Inst V)} {n k : Nat} {ns : Ns}
    {te : Js} {items : List Item} {kids : List Node}
    (hr : Reaches W cx sc t is n cx' sc' (.dyn ns te items kids) none k) {v : V} (hdev : W.dev = true)
    (hv : W.C.eval sc' te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none) :
    ∃ l, stepL W cx sc t is n = ⟨.error (.js W.thisErr), k, l⟩ :=
  hr.throws (invalid_this hdev hv ht hs k)

/-- **An initial value that is truthy and not a String is an error in development mode**
    (svelte-element.invalid-this-value): the mount throws `svelte_element_invalid_this_value`. `invalid_this` and
    `invalid_this_handled` say it for an element that is instantiated later or elsewhere. -/
theorem invalid_this_mount {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids post : List Node} {v : V}
    (hdev : W.dev = true) (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none)
    (intro : Bool) : (mount W (.dyn ns te items kids :: post) intro sc).err = some (.js W.thisErr) ∧
      (mount W (.dyn ns te items kids :: post) intro sc).inst = none :=
  (settle_error (single_error (is := []) (invalid_this hdev hv ht hs 0) post)).symm

/-- **The same on the server** (svelte-element.invalid-this-value). -/
theorem invalid_this_server {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {v : V}
    (hdev : W.dev = true) (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none)
    (n : Nat) : srvN W sc (.dyn ns te items kids) n = ⟨.error (.js W.thisErr), n, []⟩ := by
  rw [srvN, lift_run hv, bind_of_err (x := checkThis W _ v) (e := .js W.thisErr) (m := n) (l := [])]
  unfold checkThis
  simp [hdev, ht, hs]
  rfl

/-! ## The warning for the content of a void element -/

theorem mem_voidActs {first : Bool} {t : String} {kids : List Node} :
    (.warn "dynamic_void_element_content" ∈ voidActs W first t kids) ↔
      W.dev = true ∧ first = true ∧ SvelteSSR.isVoid t.toList = true ∧ kids ≠ [] := by
  unfold voidActs
  cases W.dev <;> cases first <;> cases SvelteSSR.isVoid t.toList <;> cases kids <;> simp

/-- **The first instantiation of a `<svelte:element>`** (svelte-element.void-content-warning) with a String as its
    tag: its first acts are `voidActs`, which is the warning `dynamic_void_element_content` exactly in development
    mode for a void element name and a non-empty content (`mem_voidActs`), whether the step succeeds or throws. -/
theorem void_warning {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t) (n : Nat) :
    ∃ l, (stepN W cx sc (.dyn ns te items kids) none n).acts = voidActs W true t kids ++ l := by
  rw [make_eq hv ht hs rfl]
  exact ⟨_, by simp only [endO, List.append_nil, Option.isNone_none]; rfl⟩

/-- When it is not the first instantiation, the element gives no warning. -/
theorem void_warning_first {t : String} {kids : List Node} : voidActs W false t kids = [] := by simp [voidActs]

/-- What a mount shows was instantiated by it. -/
theorem Live.born {sc sc' : Scope V} {t : List Node} {js : List (Inst V)} {a : Node} {i : Inst V}
    (h : Live sc t js sc' a i) : ∀ {cx : Cx} {n m : Nat} {l : List (Act V)}, stepL W cx sc t [] n = ⟨.ok js, m, l⟩ →
    ∃ cx' n' m' l', stepN W cx' sc' a none n' = ⟨.ok i, m', l'⟩ ∧ ∀ b ∈ l', b ∈ l := by
  induction h with
  | head =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    exact ⟨_, _, _, _, hs, fun b hb => List.mem_append_left _ hb⟩
  | tail _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, _, hs⟩ := cons_ok h
    cases he
    obtain ⟨_, _, _, _, h1, h2⟩ := ih hs
    exact ⟨_, _, _, _, h1, fun b hb => List.mem_append_right _ (h2 b hb)⟩
  | el _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    obtain ⟨_, _, _, _, he, rfl, ⟨_, _, ho, _⟩ | ⟨_, _, _, hk⟩⟩ := el_ok hs
    · cases ho
    · cases he
      obtain ⟨_, _, _, _, h1, h2⟩ := ih hk
      exact ⟨_, _, _, _, h1, fun b hb => List.mem_append_left _ (List.mem_append_left _ (h2 b hb))⟩
  | dyn _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    obtain ⟨_, _, ⟨_, he, _⟩ | ⟨_, _, _, ⟨_, _, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, he, _, hk, rfl⟩⟩⟩ := dyn_cases hs
    · cases he
    · cases ho
    · cases he
      obtain ⟨_, _, _, _, h1, h2⟩ := ih hk
      exact ⟨_, _, _, _, h1, fun b hb =>
        List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (h2 b hb)))⟩
  | ifb _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    obtain ⟨_, _, ⟨_, he, _⟩ | ⟨_, _, he, ⟨_, ho, _⟩ | ⟨_, _, hk⟩⟩⟩ := ifb_ok hs
    · cases he
    · cases ho
    · cases he
      obtain ⟨_, _, _, _, h1, h2⟩ := ih hk
      exact ⟨_, _, _, _, h1, fun b hb => List.mem_append_left _ (h2 b hb)⟩
  | bound _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    rcases bound_ok hs with ⟨_, _, ho, he, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, he, _⟩
    · cases he; cases ho
      obtain ⟨_, _, _, _, h1, h2⟩ := ih hk
      exact ⟨_, _, _, _, h1, fun b hb => List.mem_append_left _ (h2 b hb)⟩
    · cases he
    · cases he
  | failed _ ih =>
    intro cx n m l h
    obtain ⟨_, _, _, l1, l2, he, rfl, hs, _⟩ := cons_ok h
    cases he
    rcases bound_ok hs with ⟨_, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hf, he, _, hk, rfl⟩ | ⟨_, _, _, _, _, ho, _⟩
    · cases he
    · cases he; cases hf
      obtain ⟨_, _, _, _, h1, h2⟩ := ih hk
      exact ⟨_, _, _, _, h1, fun b hb => List.mem_append_left _ (List.mem_append_right _ (h2 b hb))⟩
    · cases ho

/-- **A mount warns for every void element with content that it shows** (svelte-element.void-content-warning), at
    every place, in development mode. -/
theorem void_warning_mount {t : List Node} {intro : Bool} {sc sc' : Scope V} {is : List (Inst V)}
    (hi : (mount W t intro sc).inst = some is) {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {t' : String}
    {e : Elem V} {ks : List (Inst V)} (hl : Live sc t is sc' (.dyn ns te items kids) (.on t' e ks)) (hdev : W.dev = true)
    (hvoid : SvelteSSR.isVoid t'.toList = true) (hk : kids ≠ []) :
    .warn "dynamic_void_element_content" ∈ (mount W t intro sc).log := by
  obtain ⟨m, l, hs, _, hlog, _⟩ := settle_ok hi
  obtain ⟨_, _, _, l', h1, h2⟩ := hl.born hs
  have : (mount W t intro sc).log = [] ++ inOrder l := hlog
  rw [this, List.nil_append, mem_inOrder]
  refine h2 _ ?_
  obtain ⟨_, _, ⟨_, he, _⟩ | ⟨_, _, _, ⟨_, _, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, he, _, _, rfl⟩⟩⟩ := dyn_cases h1
  · cases he
  · cases ho
  · cases he
    exact List.mem_append_left _ (List.mem_append_left _ (mem_voidActs.mpr ⟨hdev, rfl, hvoid, hk⟩))

/-- **The warning during server rendering** (svelte-element.void-content-warning): the acts of rendering a
    `<svelte:element>` whose tag is a String begin with `voidActs` too. -/
theorem void_warning_server {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {v : V} {t : String}
    (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t) (n : Nat) :
    ∃ l, (srvN W sc (.dyn ns te items kids) n).acts = voidActs W true t kids ++ l := by
  have hc : checkThis W true v = pure () := by unfold checkThis; simp [hs]
  rw [srvN, lift_run hv, hc]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil]
  simp only [ht, ite_true, hs]
  unfold checkVoid
  rw [emit_run]
  exact ⟨_, rfl⟩

/-! ### Production mode -/

/-- A computation that gives no warning, whether it succeeds or throws. -/
def Quiet {α : Type} (x : M V α) : Prop := ∀ n, ∀ a ∈ (x n).acts, a.isWarn = false

theorem Quiet.bind {α β : Type} {x : M V α} {f : α → M V β} (hx : Quiet x) (hf : ∀ a, Quiet (f a)) : Quiet (x >>= f) := by
  intro n a ha
  cases h : x n with
  | mk val m l =>
    have hn := hx n
    rw [h] at hn
    cases val with
    | error e => rw [bind_of_err h] at ha; exact hn a ha
    | ok b =>
      rw [bind_of_ok h] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hn a ha
      · exact hf b m a ha

theorem Quiet.lift {α : Type} (x : R V α) : Quiet (lift x) := fun _ _ h => by cases h
theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : M V α) := fun _ _ h => by cases h
theorem Quiet.emit {l : List (Act V)} (h : ∀ a ∈ l, a.isWarn = false) : Quiet (emit l) := fun _ a ha => h a ha

theorem end_quiet {l : List (Act V)} (h : ∀ a ∈ l, a.isEnd = true) : ∀ a ∈ l, a.isWarn = false := fun a ha => by
  have := h a ha; cases a <;> first | rfl | cases this

theorem dirNew_quiet {cx : Cx} {sc : Scope V} {id : Nat} : ∀ {items : List Item} {r : List (Eff V) × List (Act V)},
    dirNew W cx sc id items = .ok r → ∀ a ∈ r.2, a.isWarn = false
  | [], r, h, a, ha => by cases h; cases ha
  | i :: is, r, h, a, ha => by
    unfold dirNew at h
    replace h := R.bind_ok h
    obtain ⟨b, h1, h⟩ := h
    replace h := R.bind_ok h
    obtain ⟨bs, h2, h⟩ := h
    cases h
    rcases List.mem_append.mp ha with ha | ha
    · cases i with
      | tag _ => cases h1; cases ha
      | bindThis y => cases h1; simp only [List.mem_singleton] at ha; subst ha; rfl
      | use f e =>
        unfold dirNew1 at h1
        replace h1 := R.bind_ok h1
        obtain ⟨_, _, h1⟩ := h1
        replace h1 := R.bind_ok h1
        obtain ⟨_, _, h1⟩ := h1
        cases h1
        simp only at ha
        split at ha
        · cases ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
      | attach e =>
        unfold dirNew1 at h1
        replace h1 := R.bind_ok h1
        obtain ⟨_, _, h1⟩ := h1
        cases h1
        simp only at ha
        split at ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · cases ha
      | intro f g =>
        unfold dirNew1 at h1
        replace h1 := R.bind_ok h1
        obtain ⟨_, _, h1⟩ := h1
        cases h1
        simp only at ha
        split at ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · cases ha
    · exact dirNew_quiet h2 a ha

/-- A computation of an element with its acts, followed by their emission. -/
theorem Quiet.elem {β : Type} {x : M V (Elem V × List (Act V))} (hx : Quiet x)
    (hr : ∀ n r m l, x n = ⟨.ok r, m, l⟩ → ∀ a ∈ r.2, a.isWarn = false) {f : Elem V × List (Act V) → M V β}
    (hf : ∀ r, (∀ a ∈ r.2, a.isWarn = false) → Quiet (f r)) : Quiet (x >>= f) := by
  intro n a ha
  cases h : x n with
  | mk val m l =>
    have hn := hx n
    rw [h] at hn
    cases val with
    | error e => rw [bind_of_err h] at ha; exact hn a ha
    | ok b =>
      rw [bind_of_ok h] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hn a ha
      · exact hf b (hr n b m l h) m a ha

theorem Quiet.mk (cx : Cx) (sc : Scope V) (dyn : Bool) (ns : Ns) (tag : String) (items : List Item) :
    Quiet (mkElem W cx sc dyn ns tag items) :=
  .bind (fun _ _ h => by cases h) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
theorem Quiet.upd (sc : Scope V) (dyn : Bool) (items : List Item) (e : Elem V) : Quiet (updElem W sc dyn items e) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _

theorem updElem_quiet {sc : Scope V} {dyn : Bool} {items : List Item} {e : Elem V} (n : Nat)
    (r : Elem V × List (Act V)) (m : Nat) (l : List (Act V)) (h : updElem W sc dyn items e n = ⟨.ok r, m, l⟩) :
    ∀ a ∈ r.2, a.isWarn = false :=
  dirUpd_acts (P := fun a => a.isWarn = false) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (updElem_ok h).2.2.2.2.2.2

theorem mkElem_quiet {cx : Cx} {sc : Scope V} {dyn : Bool} {ns : Ns} {tag : String} {items : List Item} (n : Nat)
    (r : Elem V × List (Act V)) (m : Nat) (l : List (Act V)) (h : mkElem W cx sc dyn ns tag items n = ⟨.ok r, m, l⟩) :
    ∀ a ∈ r.2, a.isWarn = false := dirNew_quiet (mkElem_ok h).2.2.2.2.2.2

theorem Quiet.guarded {r : M V (List (Inst V))} {ends : List (Act V)} {fail : Option (V → M V (List (Inst V)))}
    (hr : Quiet r) (he : ∀ a ∈ ends, a.isWarn = false) (hf : ∀ f ∈ fail, ∀ e, Quiet (f e)) :
    Quiet (guarded r ends fail) := by
  intro n a ha
  have hn := hr n
  unfold Pkg16SpecialElements09.guarded at ha
  cases h : r n with
  | mk val m l =>
    rw [h] at hn ha
    cases val with
    | ok ks => exact hn a ha
    | error e =>
      cases e with
      | model s => exact hn a ha
      | js e =>
        cases fail with
        | none => exact hn a (List.mem_filter.mp ha).1
        | some f =>
          rcases List.mem_append.mp ha with ha | ha
          · rcases List.mem_append.mp ha with ha | ha
            · exact hn a (List.mem_filter.mp ha).1
            · exact he a ha
          · exact hf f rfl e m a ha

theorem checkThis_quiet (first : Bool) (v : V) : Quiet (checkThis W first v) := by
  unfold checkThis; split
  · exact .lift _
  · exact .pure _

theorem checkVoid_quiet {first : Bool} {t : String} {kids : List Node}
    (h : W.dev = false ∨ kids = [] ∨ SvelteSSR.isVoid t.toList = false) : Quiet (checkVoid W first t kids) := by
  unfold checkVoid; exact .emit (by rcases h with h | h | h <;> simp [h])

theorem Quiet.eval {α β : Type} {x : R V α} {f : α → M V β} (h : ∀ a, x = .ok a → Quiet (f a)) :
    Quiet (Pkg16SpecialElements09.lift x >>= f) := by
  intro n a ha
  cases hx : x with
  | error e => rw [bind_of_err (x := Pkg16SpecialElements09.lift x) (e := e) (m := n) (l := []) (by rw [hx]; rfl)] at ha; cases ha
  | ok b => rw [lift_run hx] at ha; exact h b hx n a ha

mutual
/-- No `<svelte:element>` of a node gives the warning of a void element: the component is compiled in production
    mode, the element has no content, or its tag expression never gives a void element name. -/
def SilentN (W : World V) : Node → Prop
  | .el _ _ _ kids => SilentL W kids
  | .dyn _ te _ kids => (W.dev = false ∨ kids = [] ∨ ∀ sc v t, W.C.eval sc te = .ok v → W.C.string? v = some t →
      SvelteSSR.isVoid t.toList = false) ∧ SilentL W kids
  | .ifb _ body => SilentL W body
  | .bound kids none => SilentL W kids
  | .bound kids (some (_, fs)) => SilentL W kids ∧ SilentL W fs
  | _ => True
/-- The same for a fragment. -/
def SilentL (W : World V) : List Node → Prop
  | [] => True
  | a :: ns => SilentN W a ∧ SilentL W ns
end

mutual
theorem silentN_prod (hd : W.dev = false) : ∀ a : Node, SilentN W a
  | .el _ _ _ kids => by rw [SilentN]; exact silentL_prod hd kids
  | .dyn _ _ _ kids => by rw [SilentN]; exact ⟨.inl hd, silentL_prod hd kids⟩
  | .ifb _ body => by rw [SilentN]; exact silentL_prod hd body
  | .bound kids none => by rw [SilentN]; exact silentL_prod hd kids
  | .bound kids (some (_, fs)) => by rw [SilentN]; exact ⟨silentL_prod hd kids, silentL_prod hd fs⟩
  | .text _ => by simp [SilentN]
  | .blank => by simp [SilentN]
theorem silentL_prod (hd : W.dev = false) : ∀ t : List Node, SilentL W t
  | [] => by simp [SilentL]
  | a :: ns => by rw [SilentL]; exact ⟨silentN_prod hd a, silentL_prod hd ns⟩
end

mutual
theorem quiet_stepN : ∀ (a : Node), SilentN W a → ∀ (cx : Cx) (sc : Scope V) (old : Option (Inst V)),
    Quiet (stepN W cx sc a old)
  | .text ps, _, _, _, _ => by rw [stepN]; exact .bind (.lift _) fun _ => .pure _
  | .blank, _, _, _, _ => by rw [stepN]; exact .pure _
  | .el ns tag items kids, hd, cx, sc, old => by
    rw [SilentN] at hd
    rw [stepN]
    refine .elem ?_ ?_ fun r hr => .bind (quiet_stepL kids hd _ _ _) fun _ => .bind (.emit hr) fun _ => .pure _
    · unfold elemStep; split
      · exact .upd _ _ _ _
      · exact .mk _ _ _ _ _ _
    · unfold elemStep
      cases oldEl old with
      | some p => exact updElem_quiet
      | none => exact mkElem_quiet
  | .dyn ns te items kids, hd, cx, sc, old => by
    rw [SilentN] at hd
    rw [stepN]
    refine .eval fun v hv => .bind (checkThis_quiet _ _) fun _ => ?_
    split
    · split
      · exact .lift _
      · rename_i t ht
        have hq := hd.1.imp_right fun h => h.imp_right fun h => h sc v t hv ht
        split
        · exact .elem (.upd _ _ _ _) updElem_quiet fun r hr => .bind (.emit hr) fun _ =>
            .bind (quiet_stepL kids hd.2 _ _ _) fun _ => .pure _
        · refine .bind (checkVoid_quiet hq) fun _ => .bind (.emit (end_quiet (endO_isEnd _ _))) fun _ => .bind ?_ fun _ =>
            .elem (.mk _ _ _ _ _ _) mkElem_quiet fun r hr => .bind (.emit hr) fun _ =>
              .bind (quiet_stepL kids hd.2 _ _ _) fun _ => .pure _
          unfold checkName; split
          · exact .pure _
          · exact .lift _
    · exact .bind (.emit (end_quiet (endO_isEnd _ _))) fun _ => .pure _
  | .ifb test body, hd, cx, sc, old => by
    rw [SilentN] at hd
    rw [stepN]
    refine .bind (.lift _) fun v => ?_
    split
    · exact .bind (quiet_stepL body hd _ _ _) fun _ => .pure _
    · exact .bind (quiet_stepL body hd _ _ _) fun _ => .pure _
    · exact .bind (quiet_stepL body hd _ _ _) fun _ => .pure _
    · exact .bind (.emit (end_quiet (endO_isEnd _ _))) fun _ => .pure _
  | .bound kids none, hd, cx, sc, old => by
    rw [SilentN] at hd
    rw [stepN.eq_def]
    dsimp only
    split
    · rename_i h; cases h
    · exact .lift _
    · rename_i h; cases h
    · exact .guarded (quiet_stepL kids hd _ _ _) (end_quiet (endL_isEnd _ _)) fun _ h => by cases h
  | .bound kids (some (x, fs)), hd, cx, sc, old => by
    rw [SilentN] at hd
    rw [stepN.eq_def]
    dsimp only
    split
    · rename_i h; cases h; exact .bind (quiet_stepL fs hd.2 _ _ _) fun _ => .pure _
    · exact .lift _
    · rename_i h; cases h
      exact .guarded (quiet_stepL kids hd.1 _ _ _) (end_quiet (endL_isEnd _ _))
        fun _ h e => by cases h; exact quiet_stepL fs hd.2 _ _ _
    · rename_i h; cases h
theorem quiet_stepL : ∀ (t : List Node), SilentL W t → ∀ (cx : Cx) (sc : Scope V) (is : List (Inst V)),
    Quiet (stepL W cx sc t is)
  | [], _, _, _, _ => by rw [stepL]; exact .pure _
  | a :: ns, hd, _, _, _ => by
    rw [SilentL] at hd
    rw [stepL]
    exact .bind (quiet_stepN a hd.1 _ _ _) fun _ => .bind (quiet_stepL ns hd.2 _ _ _) fun _ => .pure _
end

mutual
theorem quiet_srvN : ∀ (a : Node), SilentN W a → ∀ (sc : Scope V), Quiet (srvN W sc a)
  | .text ps, _, _ => by rw [srvN]; exact .bind (.lift _) fun _ => .pure _
  | .blank, _, _ => by rw [srvN]; exact .pure _
  | .el _ tag _ kids, hd, sc => by
    rw [SilentN] at hd
    rw [srvN]; split
    · exact .pure _
    · exact .bind (quiet_srvL kids hd sc) fun _ => .pure _
  | .dyn _ te _ kids, hd, sc => by
    rw [SilentN] at hd
    rw [srvN]
    refine .eval fun v hv => .bind (checkThis_quiet _ _) fun _ => ?_
    split
    · split
      · exact .lift _
      · rename_i t ht
        refine .bind (checkVoid_quiet (hd.1.imp_right fun h => h.imp_right fun h => h sc v t hv ht)) fun _ => ?_
        split
        · split
          · exact .pure _
          · exact .bind (quiet_srvL kids hd.2 sc) fun _ => .pure _
        · exact .lift _
    · exact .pure _
  | .ifb test body, hd, sc => by
    rw [SilentN] at hd
    rw [srvN]
    refine .bind (.lift _) fun v => ?_
    split
    · exact quiet_srvL body hd sc
    · exact .pure _
  | .bound kids none, hd, sc => by rw [SilentN] at hd; rw [srvN]; exact quiet_srvL kids hd sc
  | .bound kids (some (_, _)), hd, sc => by rw [SilentN] at hd; rw [srvN]; exact quiet_srvL kids hd.1 sc
theorem quiet_srvL : ∀ (t : List Node), SilentL W t → ∀ (sc : Scope V), Quiet (srvL W sc t)
  | [], _, _ => by rw [srvL]; exact .pure _
  | a :: ns, hd, sc => by
    rw [SilentL] at hd
    rw [srvL]; exact .bind (quiet_srvN a hd.1 sc) fun _ => .bind (quiet_srvL ns hd.2 sc) fun _ => .pure _
end

/-- **No other element gives the warning** (svelte-element.void-content-warning): no page of any run has a warning
    in its log when the tag expressions of the `<svelte:element>`s with content never give a void element name
    (`SilentL`); regular elements and `<svelte:element>`s without content never cause one. -/
theorem no_void_no_warning {t : List Node} (hd : SilentL W t) (intro : Bool) (sc : Scope V) (ops : List (Op V)) :
    ∀ a ∈ (run W t intro sc ops).log, a.isWarn = false := by
  have settle : ∀ (p : Page V) (r : Res V (List (Inst V))), (∀ a ∈ p.log, a.isWarn = false) →
      (∀ a ∈ r.acts, a.isWarn = false) → ∀ a ∈ (p.settle r).log, a.isWarn = false := by
    intro p r hp hr a ha
    obtain ⟨v, m, l⟩ := r
    cases v with
    | ok is =>
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · exact hr a (mem_inOrder.mp ha)
    | error e =>
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · exact hr a (List.mem_filter.mp (mem_inOrder.mp ha)).1
  have H : ∀ (ops : List (Op V)) (p : Page V), (∀ a ∈ p.log, a.isWarn = false) →
      ∀ a ∈ (ops.foldl (step W t) p).log, a.isWarn = false := by
    intro ops
    induction ops with
    | nil => exact fun p h => h
    | cons op ops ih =>
      intro p h
      refine ih _ ?_
      cases op with
      | update sc =>
        unfold step
        cases p.inst with
        | some is => exact settle _ _ h (quiet_stepL t hd _ _ _ _)
        | none => exact h
      | assign x => exact h
      | unmount =>
        unfold step
        cases p.inst with
        | some is =>
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact h a ha
          · exact end_quiet (endL_isEnd _ _) a (mem_inOrder.mp ha)
        | none => exact h
  exact H ops _ (settle _ _ (fun _ h => by cases h) (quiet_stepL t hd _ _ _ _))

/-- The same for server rendering. -/
theorem no_void_no_warning_server {t : List Node} (hd : SilentL W t) (sc : Scope V) (n : Nat) :
    ∀ a ∈ (srvL W sc t n).acts, a.isWarn = false := quiet_srvL t hd sc n

/-- **The warning is development-only** (svelte-element.void-content-warning): in production no page of any run
    has a warning in its log. -/
theorem no_warnings (hd : W.dev = false) (t : List Node) (intro : Bool) (sc : Scope V) (ops : List (Op V)) :
    ∀ a ∈ (run W t intro sc ops).log, a.isWarn = false := no_void_no_warning (silentL_prod hd t) intro sc ops

/-- Nor does server rendering in production. -/
theorem no_warnings_server (hd : W.dev = false) (t : List Node) (sc : Scope V) (n : Nat) :
    ∀ a ∈ (srvL W sc t n).acts, a.isWarn = false := no_void_no_warning_server (silentL_prod hd t) sc n

/-! ### Exactly one warning -/

/-- The warnings of a computation. -/
def warnings (l : List (Act V)) : List (Act V) := l.filter Act.isWarn

theorem warnings_quiet {l : List (Act V)} (h : ∀ a ∈ l, a.isWarn = false) : warnings l = [] :=
  List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]

theorem warnings_voidActs {first : Bool} {t : String} {kids : List Node} :
    warnings (voidActs W first t kids) = voidActs W first t kids := List.filter_eq_self.mpr voidActs_isWarn

/-- **The warnings of creating the element are its own and those of its content** (svelte-element.void-content-warning):
    the step that creates it, whether it succeeds or throws, warns with `voidActs` once, before anything that its
    content warns of; the content is not instantiated when the name or the start tag throws. -/
theorem void_warning_exact {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {v : V} {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t) (hnew : sameTag t old = none) (n : Nat) :
    ∃ l, warnings (stepN W cx sc (.dyn ns te items kids) old n).acts = voidActs W old.isNone t kids ++ l ∧
      (l = [] ∨ l = warnings (stepL W (cx.keep old) sc kids [] (n + 1)).acts) := by
  rw [make_eq hv ht hs hnew]
  have hpre : ∀ r : Res V (Inst V), warnings (r.pre (voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old)).acts =
      voidActs W old.isNone t kids ++ warnings r.acts := fun r => by
    show warnings ((voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old) ++ r.acts) = _
    unfold warnings
    rw [List.filter_append, List.filter_append]
    rw [show List.filter Act.isWarn (voidActs W old.isNone t kids) = _ from warnings_voidActs,
      show List.filter Act.isWarn (endO W (.dyn ns te items kids) old) = [] from warnings_quiet (end_quiet (endO_isEnd _ _)),
      List.append_nil]
  rw [hpre]
  refine ⟨_, rfl, ?_⟩
  cases hvalid : W.valid t with
  | false =>
    left
    rw [bind_of_err (x := checkName W t) (e := .js (W.domErr t)) (m := n) (l := []) (by unfold checkName; rw [hvalid]; rfl)]
    rfl
  | true =>
    rw [bind_of_ok (x := checkName W t) (a := ()) (m := n) (l := []) (by unfold checkName; rw [hvalid]; rfl), Res.pre_nil]
    cases hm : mkElem W (cx.keep old) sc true (creationNs ns t) (localName ns t) items n with
    | mk val m l =>
      cases val with
      | error e =>
        left
        rw [bind_of_err hm]
        have := Quiet.mk (W := W) (cx.keep old) sc true (creationNs ns t) (localName ns t) items n
        rw [hm] at this
        exact warnings_quiet this
      | ok r =>
        right
        obtain ⟨rfl, rfl, _⟩ := mkElem_ok hm
        rw [bind_of_ok hm, Res.pre_nil, emit_run]
        have hr := warnings_quiet (mkElem_quiet _ _ _ _ hm)
        cases hk : stepL W (cx.keep old) sc kids [] (n + 1) with
        | mk val m2 l2 =>
          cases val with
          | error e =>
            rw [bind_of_err hk]
            show warnings (r.2 ++ l2) = warnings l2
            unfold warnings at hr ⊢
            rw [List.filter_append, hr, List.nil_append]
          | ok ks =>
            rw [bind_of_ok hk]
            show warnings (r.2 ++ (l2 ++ [])) = warnings l2
            unfold warnings at hr ⊢
            rw [List.append_nil, List.filter_append, hr, List.nil_append]

/-- **Exactly one warning, exactly for a void element with content** (svelte-element.void-content-warning): the first
    instantiation of a `<svelte:element>` whose content warns of nothing warns once in development mode when the tag
    is a void element name and there is content, and otherwise not at all. -/
theorem void_warning_once {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hk : SilentL W kids) (n : Nat) :
    warnings (stepN W cx sc (.dyn ns te items kids) none n).acts =
      if W.dev = true ∧ SvelteSSR.isVoid t.toList = true ∧ kids ≠ [] then [.warn "dynamic_void_element_content"] else [] := by
  have hc : ∀ c m, warnings (stepL W c sc kids [] m).acts = [] := fun c m => warnings_quiet (quiet_stepL kids hk _ _ _ m)
  obtain ⟨l, h1, h2⟩ := void_warning_exact (cx := cx) (ns := ns) (items := items) (kids := kids) hv ht hs (old := none) rfl n
  have : l = [] := by rcases h2 with h | h; exact h; rw [h, hc]
  rw [h1, this, List.append_nil]
  unfold voidActs
  cases W.dev <;> cases SvelteSSR.isVoid t.toList <;> cases kids <;> simp

/-- **The same on the server** (svelte-element.void-content-warning). -/
theorem void_warning_once_server {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hk : SilentL W kids) (n : Nat) :
    warnings (srvN W sc (.dyn ns te items kids) n).acts =
      if W.dev = true ∧ SvelteSSR.isVoid t.toList = true ∧ kids ≠ [] then [.warn "dynamic_void_element_content"] else [] := by
  have hc : checkThis W true v = pure () := by unfold checkThis; simp [hs]
  rw [srvN, lift_run hv, hc]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil]
  simp only [ht, ite_true, hs]
  unfold checkVoid
  rw [emit_run]
  have hq : ∀ x : M V String, Quiet x → warnings ((x n).pre (voidActs W true t kids)).acts = voidActs W true t kids := by
    intro x hx
    show warnings (voidActs W true t kids ++ (x n).acts) = _
    have h1 := warnings_quiet (hx n)
    have h2 := warnings_voidActs (W := W) (first := true) (t := t) (kids := kids)
    unfold warnings at h1 h2 ⊢
    rw [List.filter_append, h1, h2, List.append_nil]
  refine (hq _ ?_).trans ?_
  · split
    · split
      · exact .pure _
      · exact .bind (quiet_srvL kids hk sc) fun _ => .pure _
    · exact .lift _
  · unfold voidActs
    cases W.dev <;> cases SvelteSSR.isVoid t.toList <;> cases kids <;> simp

end SvelteRender.Pkg16SpecialElements09
