/-
  Annex D.6 (SvelteRender), events on components (chapter 12: sec-event-callback-props,
  event.component.prop, event.component.no-listener; chapter 15: component.props.names).

  The listeners of the DOM that `render` (`SvelteRender/Semantics.lean`) produces have a
  provenance: every listener of every element of the rendered forest, at any depth, is the value,
  not nullish, of the expression of an event attribute (`RAttr.event`) of an element or
  `svelte:element` of the fragment or of the body of a component or snippet of the program
  (`listener_provenance`). A component element (`RNode.comp`) has attribute props and no event
  attributes, so its attributes, `on`-prefixed or not, add no listener: the listeners of what it
  renders come from the event attributes in the bodies of the program (`comp_listeners_from_bodies`,
  event.component.prop). The scope in which an attribute is evaluated is not tracked here; it is in
  `Rows1112CompScope.lean`, which proves event.component.no-listener.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-events.
-/
import SvelteRender.Semantics

namespace SvelteRender.Rows1112

open SvelteRender SvelteCore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-! ## Sites of event attributes -/

/-- The fragments that are rendered as part of a node in the same template (sec-instantiatefragment):
    the children of an element, the branches of a block, the clauses of an await block, the
    content of a boundary. The bodies of components and snippets are not part of them. -/
def kids : RNode → List RNode
  | .element _ _ _ cs => cs
  | .dynamic _ _ _ cs => cs
  | .ifb _ c a => c ++ a
  | .each _ _ _ _ body fb => body ++ fb
  | .key _ body => body
  | .await _ pend _ tb _ cb _ => pend ++ tb ++ cb
  | .boundary _ cs => cs
  | _ => []

/-- `Occ n m`: `m` is `n` or a node of the fragments of `n`, at any depth (sec-instantiatefragment). -/
inductive Occ : RNode → RNode → Prop
  | refl (n : RNode) : Occ n n
  | kid {n m k : RNode} : k ∈ kids n → Occ k m → Occ n m

/-- The attributes of an element or `svelte:element` (sec-event-attributes); other nodes have
    none, and a component element has attribute props instead (sec-component-elements). -/
def evAttrs : RNode → List RAttr
  | .element _ _ as _ => as
  | .dynamic _ _ as _ => as
  | _ => []

/-- `m` has the event attribute `on{t}={e}` (sec-event-attributes). -/
def HasEv (m : RNode) (t : String) (e : Js) : Prop := RAttr.event t e ∈ evAttrs m

/-- An event attribute of a node of the fragment `ns`, at any depth (sec-event-attributes). -/
def FragSite (ns : List RNode) (t : String) (e : Js) : Prop :=
  ∃ n ∈ ns, ∃ m, Occ n m ∧ HasEv m t e

/-- An event attribute of the body of a component or of a snippet of the program
    (sec-component-instantiation, sec-snippet-block). -/
def ProgSite (P : Prog) (t : String) (e : Js) : Prop :=
  (∃ name d, P.comp name = some d ∧ FragSite d.body t e) ∨
  (∃ sid d, P.snip sid = some d ∧ FragSite d.body t e)

/-- A listener of an element of a tree, at any depth (sec-event-attributes). -/
inductive LisIn : Tree V → String × V → Prop
  | own {ns : Ns} {tag : String} {d : EData V} {ks : List (Tree V)} {p : String × V} :
      p ∈ d.listeners → LisIn (.elem ns tag d ks) p
  | kid {ns : Ns} {tag : String} {d : EData V} {ks : List (Tree V)} {p : String × V} {t : Tree V} :
      t ∈ ks → LisIn t p → LisIn (.elem ns tag d ks) p

/-- The provenance of a listener: the value, not nullish, of the expression of an event attribute
    of a site in `S`, in some scope (sec-event-attributes, event.handler.nullish). -/
def Prov (C : RCtx V) (S : String → Js → Prop) (p : String × V) : Prop :=
  ∃ e, S p.1 e ∧ (∃ sc, C.eval sc e = .ok p.2) ∧ C.nullish p.2 = false

/-- Every listener of a forest has its provenance in `S`. -/
def Good (C : RCtx V) (S : String → Js → Prop) (ts : List (Tree V)) : Prop :=
  ∀ t ∈ ts, ∀ p, LisIn t p → Prov C S p

/-- A property of the result of a computation when it succeeds. -/
def OkP {α : Type} (r : R V α) (Q : α → Prop) : Prop := ∀ a, r = .ok a → Q a

theorem okp_bind {α β : Type} {x : R V α} {f : α → R V β} {Q : β → Prop}
    (h : ∀ a, x = .ok a → OkP (f a) Q) : OkP (x >>= f) Q := by
  intro b hb
  cases hx : x with
  | error e => rw [hx] at hb; exact nomatch hb
  | ok a => rw [hx] at hb; exact h a hx b hb

theorem okp_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : OkP (pure a : R V α) Q := by
  intro b hb; cases hb; exact h

theorem okp_throw {α : Type} {e : Err V} {Q : α → Prop} : OkP (throw e : R V α) Q := by
  intro b hb; exact nomatch hb

theorem good_nil (C : RCtx V) (S : String → Js → Prop) : Good C S [] := by
  intro t ht; cases ht

theorem good_append (C : RCtx V) (S : String → Js → Prop) {a b : List (Tree V)}
    (ha : Good C S a) (hb : Good C S b) : Good C S (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

theorem good_flatten (C : RCtx V) (S : String → Js → Prop) :
    ∀ (parts : List (List (Tree V))), (∀ x ∈ parts, Good C S x) → Good C S parts.flatten
  | [], _ => good_nil C S
  | x :: xs, h => by
    rw [List.flatten_cons]
    exact good_append C S (h x (List.mem_cons_self ..))
      (good_flatten C S xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem good_leaf (C : RCtx V) (S : String → Js → Prop) (t : Tree V)
    (ht : ∀ p, ¬ LisIn t p) : Good C S [t] := by
  intro t' h p hp
  simp only [List.mem_singleton] at h
  subst h
  exact absurd hp (ht p)

theorem okp_mapR {α β : Type} {f : α → R V β} {Q : β → Prop} (h : ∀ a, OkP (f a) Q) :
    ∀ l : List α, OkP (mapR f l) (fun bs => ∀ b ∈ bs, Q b)
  | [] => okp_pure (by simp)
  | a :: l => by
    simp only [mapR]
    exact okp_bind (fun b hb => okp_bind (fun bs hbs => okp_pure (by
      intro x hx
      rcases List.mem_cons.mp hx with h1 | hx
      · rw [h1]; exact h a b hb
      · exact okp_mapR h l bs hbs x hx)))

/-! ## The listeners of an element -/

/-- Steps through a computation that keeps the listeners of `acc`. -/
macro "okp_keep" : tactic => `(tactic| repeat (first
  | (refine okp_bind (fun _ _ => ?_))
  | (dsimp only)
  | (refine okp_pure ?_; intro p hp; exact Or.inl hp)
  | split
  | exact okp_throw))

section attrs
variable (C : RCtx V)

/-- One item of a start tag adds a listener only when it is an event attribute whose handler is not
    nullish (sec-event-attributes, event.handler.nullish). -/
theorem attrStep_lis (spread : Bool) (sc : Scope V) (acc : AttrAcc V) (a : RAttr) :
    OkP (attrStep C spread sc acc a) (fun r => ∀ p ∈ r.listeners, p ∈ acc.listeners ∨
      ∃ e, a = .event p.1 e ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false) := by
  cases a with
  | attr name v => simp only [attrStep]; okp_keep
  | classAttr v clsx => simp only [attrStep]; okp_keep
  | styleAttr v => simp only [attrStep]; okp_keep
  | classDir name e => simp only [attrStep]; okp_keep
  | styleDir name v imp => simp only [attrStep]; okp_keep
  | event type e =>
    simp only [attrStep]
    refine okp_bind (fun v hv => ?_)
    try dsimp only
    split
    · exact okp_pure (fun p hp => Or.inl hp)
    · rename_i hn
      refine okp_pure (fun p hp => ?_)
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact .inl hp
      · exact .inr ⟨e, rfl, hv, by simpa using hn⟩

/-- Every listener of an element is the value, not nullish, of one of its event attributes
    (sec-attribute-runtime-client, sec-event-attributes). -/
theorem attrsOf_lis (spread : Bool) (sc : Scope V) (as : List RAttr) :
    OkP (attrsOf C spread sc as) (fun d => ∀ p ∈ d.listeners,
      ∃ e, RAttr.event p.1 e ∈ as ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false) := by
  have key : ∀ (l : List RAttr), (∀ a ∈ l, a ∈ as) → ∀ (acc : AttrAcc V),
      (∀ p ∈ acc.listeners, ∃ e, RAttr.event p.1 e ∈ as ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false) →
      OkP (l.foldlM (attrStep C spread sc) acc) (fun r => ∀ p ∈ r.listeners,
        ∃ e, RAttr.event p.1 e ∈ as ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false) := by
    intro l
    induction l with
    | nil => intro _ acc h; exact okp_pure h
    | cons a l ih =>
      intro hl acc h
      rw [List.foldlM_cons]
      refine okp_bind (fun r hr => ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) r ?_)
      intro p hp
      rcases attrStep_lis C spread sc acc a r hr p hp with h1 | ⟨e, rfl, h2, h3⟩
      · exact h p h1
      · exact ⟨e, hl _ (List.mem_cons_self ..), h2, h3⟩
  simp only [attrsOf]
  exact okp_bind (fun acc hacc => okp_pure (key as (fun _ h => h) {} (by simp) acc hacc))

end attrs

/-! ## Rendering -/

theorem frag_kid {S : String → Js → Prop} {n : RNode}
    (h : ∀ m t e, Occ n m → HasEv m t e → S t e) (cs : List RNode) (hc : ∀ k ∈ cs, k ∈ kids n) :
    ∀ t e, FragSite cs t e → S t e := by
  rintro t e ⟨k, hk, m, hm, he⟩
  exact h m t e (.kid (hc k hk) hm) he

theorem comp_body_sites (P : Prog) (S : String → Js → Prop) (hP : ∀ t e, ProgSite P t e → S t e)
    (name : String) (d : CompDef) (h : P.comp name = some d) :
    ∀ t e, FragSite d.body t e → S t e :=
  fun t e hs => hP t e (.inl ⟨name, d, h, hs⟩)

theorem snip_body_sites (P : Prog) (S : String → Js → Prop) (hP : ∀ t e, ProgSite P t e → S t e)
    (sid : Nat) (d : SnipDef) (h : P.snip sid = some d) :
    ∀ t e, FragSite d.body t e → S t e :=
  fun t e hs => hP t e (.inr ⟨sid, d, h, hs⟩)

theorem good_elem (C : RCtx V) (S : String → Js → Prop) (ns : Ns) (tag : String) (d : EData V) (ks : List (Tree V)) (n : RNode)
    (as : List RAttr) (sc : Scope V) (hn : evAttrs n = as)
    (h : ∀ m t e, Occ n m → HasEv m t e → S t e)
    (hd : ∀ p ∈ d.listeners, ∃ e, RAttr.event p.1 e ∈ as ∧ C.eval sc e = .ok p.2 ∧ C.nullish p.2 = false)
    (hk : Good C S ks) : Good C S [.elem ns tag d ks] := by
  intro t ht p hp
  simp only [List.mem_singleton] at ht
  subst ht
  cases hp with
  | own hp =>
    obtain ⟨e, he, h1, h2⟩ := hd p hp
    exact ⟨e, h n p.1 e (.refl n) (by unfold HasEv; rw [hn]; exact he), ⟨sc, h1⟩, h2⟩
  | kid ht hp => exact hk _ ht p hp

section render
variable (P : Prog) (C : RCtx V) (S : String → Js → Prop)
  (hP : ∀ t e, ProgSite P t e → S t e)
  (call : Scope V → List RNode → R V (List (Tree V)))
  (hc : ∀ sc ns, (∀ t e, FragSite ns t e → S t e) → OkP (call sc ns) (Good C S))
include hP hc

mutual
theorem rList_good : ∀ (sc : Scope V) (ns : List RNode), (∀ t e, FragSite ns t e → S t e) →
    OkP (rList P C call sc ns) (Good C S)
  | _, [], _ => okp_pure (good_nil C S)
  | sc, n :: ns, h => by
    simp only [rList]
    refine okp_bind (fun a ha => okp_bind (fun b hb => okp_pure ?_))
    have h1 := rNode_good sc n (fun m t e hm he => h t e ⟨n, List.mem_cons_self .., m, hm, he⟩) a ha
    have h2 := rList_good sc ns (fun t e ⟨k, hk, m, hm, he⟩ =>
      h t e ⟨k, List.mem_cons_of_mem _ hk, m, hm, he⟩) b hb
    exact good_append C S h1 h2

theorem rNode_good : ∀ (sc : Scope V) (n : RNode), (∀ m t e, Occ n m → HasEv m t e → S t e) →
    OkP (rNode P C call sc n) (Good C S)
  | sc, .text parts, _ => by
    simp only [rNode]
    exact okp_bind (fun _ _ => okp_pure (good_leaf C S _ (fun p hp => nomatch hp)))
  | sc, .html e, _ => by
    simp only [rNode]
    exact okp_bind (fun _ _ => okp_bind (fun _ _ => okp_pure (good_leaf C S _ (fun p hp => nomatch hp))))
  | sc, .element ns tag as cs, h => by
    simp only [rNode]
    refine okp_bind (fun d hd => okp_bind (fun s _ => okp_bind (fun ks hks => okp_pure ?_)))
    exact good_elem C S ns tag d ks (.element ns tag as cs) as sc rfl h (attrsOf_lis C false sc as d hd)
      (rList_good s cs (frag_kid h cs (fun k hk => hk)) ks hks)
  | sc, .dynamic ns te as cs, h => by
    simp only [rNode]
    refine okp_bind (fun v _ => ?_)
    split
    · split
      · rename_i t _
        refine okp_bind (fun d hd => okp_bind (fun s _ => okp_bind (fun ks hks => okp_pure ?_)))
        exact good_elem C S _ _ d ks (.dynamic ns te as cs) as sc rfl h (attrsOf_lis C true sc as d hd)
          (rList_good s cs (frag_kid h cs (fun k hk => hk)) ks hks)
      · exact okp_throw
    · exact okp_pure (good_nil C S)
  | sc, .ifb t c a, h => by
    simp only [rNode]
    refine okp_bind (fun v _ => ?_)
    split
    · exact okp_bind (fun s _ => rList_good s c (frag_kid h c (fun k hk => by simp [kids, hk])))
    · exact okp_bind (fun s _ => rList_good s a (frag_kid h a (fun k hk => by simp [kids, hk])))
  | sc, .each coll ctx idx key body fb, h => by
    simp only [rNode]
    refine okp_bind (fun v _ => okp_bind (fun xs _ => okp_bind (fun scs _ => okp_bind (fun keys _ => ?_))))
    split
    · exact okp_throw
    · split
      · exact okp_bind (fun s _ => rList_good s fb (frag_kid h fb (fun k hk => by simp [kids, hk])))
      · refine okp_bind (fun parts hparts => okp_pure ?_)
        refine good_flatten C S parts (okp_mapR (fun s0 => okp_bind (fun s _ =>
          rList_good s body (frag_kid h body (fun k hk => by simp [kids, hk])))) scs parts hparts)
  | sc, .key e body, h => by
    simp only [rNode]
    refine okp_bind (fun _ _ => ?_)
    exact okp_bind (fun s _ => rList_good s body (frag_kid h body (fun k hk => by simp [kids, hk])))
  | sc, .await e pend tp tb cp cb hasCatch, h => by
    simp only [rNode]
    refine okp_bind (fun v _ => okp_bind (fun st _ => ?_))
    cases st with
    | pending =>
      try dsimp only
      exact okp_bind (fun s _ => rList_good s pend (frag_kid h pend (fun k hk => by simp [kids, hk])))
    | value w =>
      cases tp <;> exact okp_bind (fun bs _ => okp_bind (fun s _ =>
        rList_good s tb (frag_kid h tb (fun k hk => by simp [kids, hk]))))
    | rejected w =>
      try dsimp only
      split
      · cases cp <;> exact okp_bind (fun bs _ => okp_bind (fun s _ =>
          rList_good s cb (frag_kid h cb (fun k hk => by simp [kids, hk]))))
      · exact okp_throw
  | sc, .snippet _ _, _ => okp_pure (good_nil C S)
  | sc, .constTag _ _, _ => okp_pure (good_nil C S)
  | sc, .render f args opt, _ => by
    simp only [rNode]
    split
    · refine okp_bind (fun vs _ => ?_)
      try dsimp only
      split
      · rename_i d hd
        exact okp_bind (fun s _ => hc s d.body (snip_body_sites P S hP _ d hd))
      · exact okp_throw
    · split
      · exact okp_pure (good_nil C S)
      · exact okp_throw
    · split
      · exact okp_pure (good_nil C S)
      · exact okp_throw
  | sc, .comp name props snips, _ => by
    simp only [rNode]
    refine okp_bind (fun vals _ => ?_)
    try dsimp only
    split
    · rename_i d hd
      exact okp_bind (fun s _ => hc s d.body (comp_body_sites P S hP _ d hd))
    · exact okp_throw
  | sc, .boundary failed cs, h => by
    simp only [rNode]
    have hin : OkP (do let s ← fragScope C sc cs; rList P C call s cs) (Good C S) :=
      okp_bind (fun s _ => rList_good s cs (frag_kid h cs (fun k hk => hk)))
    split
    · rename_i f hf
      exact okp_pure (hin f hf)
    · split
      · split
        · rename_i d hd
          exact okp_bind (fun s _ => hc s d.body (snip_body_sites P S hP _ d hd))
        · exact okp_throw
      · exact okp_throw
    · exact okp_throw
end

end render

theorem render_good (P : Prog) (C : RCtx V) (S : String → Js → Prop)
    (hP : ∀ t e, ProgSite P t e → S t e) :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode), (∀ t e, FragSite ns t e → S t e) →
      OkP (render P C n sc ns) (Good C S)
  | 0, _, _, _ => okp_throw
  | n + 1, sc, ns, h => by
    simp only [render]
    exact okp_bind (fun s _ => rList_good P C S hP (render P C n)
      (fun sc' ns' h' => render_good P C S hP n sc' ns' h') s ns h)

/-- **The provenance of listeners** (sec-event-attributes, sec-instantiatefragment,
    sec-component-instantiation, event.handler.nullish): every listener of every element of the
    forest that `render` produces, at any depth, is the value, not nullish, of the expression of an
    event attribute of an element or `svelte:element` of the fragment or of the body of a component
    or snippet of the program, evaluated in some scope. -/
theorem listener_provenance (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) (ns : List RNode)
    {ts : List (Tree V)} (h : render P C n sc ns = .ok ts) :
    ∀ t ∈ ts, ∀ p, LisIn t p → ∃ e, (FragSite ns p.1 e ∨ ProgSite P p.1 e) ∧
      (∃ sc', C.eval sc' e = .ok p.2) ∧ C.nullish p.2 = false :=
  render_good P C (fun t e => FragSite ns t e ∨ ProgSite P t e) (fun _ _ h => .inr h) n sc ns
    (fun _ _ h => .inl h) ts h

theorem occ_comp (name : String) (props : List (String × AVal)) (snips : List (String × Nat))
    (m : RNode) (h : Occ (.comp name props snips) m) : m = .comp name props snips := by
  cases h with
  | refl => rfl
  | kid hk _ => simp [kids] at hk

/-- **The attributes of a component element add no listener** (event.component.prop,
    component.props.names, sec-event-callback-props): every listener of the forest that a component
    element renders, whatever its attributes (`on`-prefixed or not), is the value of an event
    attribute in the body of a component or snippet of the program: none comes from the
    component element's own attributes. -/
theorem comp_listeners_from_bodies (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) (name : String)
    (props : List (String × AVal)) (snips : List (String × Nat)) {ts : List (Tree V)}
    (h : render P C n sc [.comp name props snips] = .ok ts) :
    ∀ t ∈ ts, ∀ p, LisIn t p → ∃ e, ProgSite P p.1 e ∧
      (∃ sc', C.eval sc' e = .ok p.2) ∧ C.nullish p.2 = false := by
  intro t ht p hp
  obtain ⟨e, hs, h1, h2⟩ := listener_provenance P C n sc _ h t ht p hp
  refine ⟨e, ?_, h1, h2⟩
  rcases hs with ⟨k, hk, m, hm, he⟩ | hs
  · simp only [List.mem_singleton] at hk
    subst hk
    have := occ_comp name props snips m hm
    subst this
    simp [HasEv, evAttrs] at he
  · exact hs

end SvelteRender.Rows1112
