/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": theorems on the elements of the
  classes that a program of modules defines: ce.class.shadow-none, ce.class.shadow-init and the
  members of ce.class.extend. They hold for every JavaScript oracle, every program of modules and
  every sequence of operations on the element.
-/
import SvelteElements.Pkg19CustomElements01El
import SvelteElements.Pkg19CustomElements01Runs

namespace SvelteElements.Pkg19CustomElements01

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V W E S : Type}

/-! ## The class of a tag -/

theorem hostChain_grow {cs ds : List (ClassRec V W)} :
    ∀ (f g k : Nat) (r : List (UserClass W) × Nat × CompClass V W),
      hostChain cs f k = some r → hostChain (cs ++ ds) (f + g) k = some r
  | 0, _, _, _, h => by cases h
  | f + 1, g, k, r, h => by
    rw [show f + 1 + g = (f + g) + 1 by omega]
    unfold hostChain at h ⊢
    cases hk : cs[k]? with
    | none => rw [hk] at h; cases h
    | some x =>
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.getElem?_append_left hlt, hk]
      rw [hk] at h
      cases x with
      | comp c => exact h
      | user u =>
        simp only at h ⊢
        cases hb : u.base with
        | object => rw [hb] at h; cases h
        | html => rw [hb] at h; cases h
        | cls p =>
          rw [hb] at h
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨r', h1, h2⟩ := h
          exact ⟨r', hostChain_grow f g p r' h1, h2⟩

/-- The chain of a class does not change when a program goes on. -/
theorem host_grow {w w' : World V W S} (h : Grow w w') {k : Nat}
    {r : List (UserClass W) × Nat × CompClass V W} (hk : w.host k = some r) :
    w'.host k = some r := by
  obtain ⟨ds, hd⟩ := h.classes
  unfold World.host at hk ⊢
  have := hostChain_grow (ds := ds) _ ds.length _ _ hk
  rw [hd, List.length_append, show w.classes.length + ds.length + 1 =
    w.classes.length + 1 + ds.length by omega]
  exact this

theorem hostChain_rec {cs : List (ClassRec V W)} :
    ∀ (f k : Nat) (us : List (UserClass W)) (c : Nat) (r : CompClass V W),
      hostChain cs f k = some (us, c, r) → cs[c]? = some (.comp r)
  | 0, _, _, _, _, h => by cases h
  | f + 1, k, us, c, r, h => by
    unfold hostChain at h
    cases hk : cs[k]? with
    | none => rw [hk] at h; cases h
    | some x =>
      rw [hk] at h
      cases x with
      | comp c' => cases h; exact hk
      | user u =>
        simp only at h
        cases hb : u.base with
        | object => rw [hb] at h; cases h
        | html => rw [hb] at h; cases h
        | cls p =>
          rw [hb] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨us', c', r'⟩, h1, h2⟩ := h
          cases h2
          exact hostChain_rec f p us' c r h1

/-- `c` is the class C that the module `m` created, with the shadowInit `sv`, and `k` the class of
    `component.element`: C itself without `extend` (or with a falsy value), and otherwise what the value of `extend`
    returned for `c` (`ElementValue`). This fixes `c` in the theorems below, also when `extend` is present. -/
structure IsClassC (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) (o : Outcome V)
    (w' : World V W S) (cfg : Config E) (sv : Option V) (c k : Nat) : Prop where
  isNew : (afterScript O w m).classes.length ≤ c
  record : w'.classes[c]? = some (.comp (recOf m cfg sv))
  element : ∃ v b, o.element = some v ∧ O.toClass v = some k ∧
    ElementValue O (scopeOf w m)
      (evalShadow O (scopeOf w m) m.id (afterScript O w m) cfg.shadow).1 cfg.extend c b v

/-- The elements of the tag of a module: in every program, when the module of a component with the
    tag `t` defines its class C, `document.createElement(t)` at the end of the program constructs
    an element of the class registered for `t` with the record of C, whose shadowInit is the value
    of `shadow` in the scope of the module and the state that its script left. Without `extend`
    the class is C itself; with `extend`, this is so for every class that derives from C, through
    the user classes `us`. -/
theorem module_element {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String}
    (hc : m.config = some cfg) (htag : cfg.tag = some t) (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none) :
    ∃ c sv k, getAttr t w'.registry = some k ∧ IsClassC O w m o w' cfg sv c k ∧
      ShadowValue O (scopeOf w m) (afterScript O w m) cfg.shadow sv ∧
      (cfg.extend = none → w'.host k = some ([], c, recOf m cfg sv)) ∧
      ∀ us r, w'.host k = some (us, c, r) →
        createElement O w' t = construct O us (recOf m cfg sv) := by
  have hs : skips m.hmr cfg.tag (afterScript O w m).registry = false := by
    cases h : skips m.hmr cfg.tag (afterScript O w m).registry with
    | false => rfl
    | true =>
      obtain ⟨hh, t', e1, hd⟩ := (skips_iff _ _ _).mp h
      rw [htag] at e1; cases e1; rw [hhmr hh] at hd; cases hd
  obtain ⟨c, sv, v, n, b, hnew, hel, hrec, _, hcc, hsv, hv, _⟩ := element_class a hc hthrew hs
  obtain ⟨v', k, hel', hk, _, hreg⟩ := define_tag a hc htag hthrew hhmr
  rw [hel] at hel'; cases hel'
  refine ⟨c, sv, k, hreg, ⟨hnew, hrec, v, b, hel, hk, hv⟩, hsv, fun he => ?_, fun us r hr => ?_⟩
  · rw [he] at hv
    have hv : v = O.ofClass c := hv.2
    rw [hv, hcc] at hk; cases hk
    unfold World.host hostChain
    rw [hrec]
  · have := hostChain_rec _ _ _ _ _ hr
    rw [hrec] at this; cases this
    simp [createElement, hreg, hr]

/-! ## The nodes of an element -/

/-- Whether a node belongs to an instance. -/
def Node.isInst : Node → Bool
  | .inst _ => true
  | .light _ => false

theorem renderNodes_inst (t : Place) (g g' : Option Nat) (kids : Place → List Node)
    (h : ∀ q, (kids q).filter Node.isInst = if q = t then (g.map Node.inst).toList else []) (q : Place) :
    (renderNodes t g g' kids q).filter Node.isInst =
      if q = t then (g'.map Node.inst).toList else [] := by
  unfold renderNodes
  split
  · rename_i e; rw [← e]; exact h q
  · rename_i e
    rw [List.filter_append]
    have h1 : (List.filter Node.isInst (List.filter (Node.notOf g) (kids q))) = [] := by
      rw [List.filter_filter, List.filter_eq_nil_iff]
      intro n hn hc
      cases n with
      | light => simp [Node.isInst] at hc
      | inst k =>
        have hm : Node.inst k ∈ (kids q).filter Node.isInst :=
          List.mem_filter.mpr ⟨hn, rfl⟩
        rw [h q] at hm
        split at hm
        · cases g with
          | none => simp at hm
          | some g => simp at hm; subst hm; simp [Node.notOf] at hc
        · cases hm
    rw [h1, List.nil_append]
    split
    · cases g' <;> simp [Node.isInst]
    · rfl

theorem renderNodes_light (t : Place) (g g' : Option Nat) (kids : Place → List Node) (q : Place) :
    (renderNodes t g g' kids q).filter (fun n => !n.isInst) =
      (kids q).filter (fun n => !n.isInst) := by
  unfold renderNodes
  split
  · rfl
  · rw [List.filter_append, List.filter_filter]
    have h2 : (List.filter (fun n => !n.isInst)
        (if q = t then (g'.map Node.inst).toList else [])) = [] := by
      split
      · cases g' <;> simp [Node.isInst]
      · rfl
    rw [h2, List.append_nil]
    apply List.filter_congr
    intro n _
    cases n <;> simp [Node.isInst, Node.notOf]

/-- What stays the same or holds in every state of an element: its class, the calls of
    `attachShadow`, the shadow root and [[ShadowRoot]] are those of its construction; the nodes of
    the current instance, if there is one, are in the target and nowhere else, and no nodes of
    another instance are left; the nodes of the light DOM are in the element. -/
structure Placed (el0 el : El V W) : Prop where
  users : el.users = el0.users
  cls : el.cls = el0.cls
  ctorCalls : el.ctorCalls = el0.ctorCalls
  calls : el.calls = el0.calls
  attached : el.attached = el0.attached
  root : el.root = el0.root
  inst : ∀ q, (el.kids q).filter Node.isInst =
    if q = el.target then ((genOf el.h).map Node.inst).toList else []
  light : ∀ q, q ≠ .element → (el.kids q).filter (fun n => !n.isInst) = []

theorem filter_erase_light (n : Nat) :
    ∀ l : List Node, (l.erase (.light n)).filter Node.isInst = l.filter Node.isInst
  | [] => rfl
  | x :: l => by
    rw [List.erase_cons]
    split
    · rename_i e
      have : x = .light n := by simpa using e
      subst this; simp [Node.isInst]
    · simp only [List.filter_cons, filter_erase_light n l]

theorem eStep_placed {HO : Oracle W} {el0 el el' : El V W} {op : EOp W} (h : Placed el0 el)
    (hs : eStep HO el op = .ok el') : Placed el0 el' := by
  cases op with
  | host op =>
    obtain ⟨h', _, h2⟩ := except_bind_ok hs
    cases h2
    exact ⟨h.users, h.cls, h.ctorCalls, h.calls, h.attached, h.root,
      fun q => renderNodes_inst _ _ _ _ h.inst q,
      fun q hq => (renderNodes_light _ _ _ _ q).trans (h.light q hq)⟩
  | append n =>
    cases hs
    refine ⟨h.users, h.cls, h.ctorCalls, h.calls, h.attached, h.root, fun q => ?_,
      fun q hq => ?_⟩
    · refine Eq.trans ?_ (h.inst q)
      simp only
      split
      · rw [List.filter_append]; simp [Node.isInst]
      · rfl
    · simp only [hq, ite_false]; exact h.light q hq
  | remove n =>
    cases hs
    refine ⟨h.users, h.cls, h.ctorCalls, h.calls, h.attached, h.root, fun q => ?_,
      fun q hq => ?_⟩
    · refine Eq.trans ?_ (h.inst q)
      simp only
      split
      · exact filter_erase_light n _
      · rfl
    · simp only [hq, ite_false]; exact h.light q hq

theorem eRun_placed {HO : Oracle W} {el0 : El V W} :
    ∀ (ops : List (EOp W)) (el el' : El V W), Placed el0 el → eRun HO el ops = .ok el' →
      Placed el0 el'
  | [], el, el', h, hr => by cases hr; exact h
  | op :: ops, el, el', h, hr => by
    obtain ⟨el1, h1, h2⟩ := except_bind_ok hr
    exact eRun_placed ops el1 el' (eStep_placed h h1) h2

/-- What a construction gives besides the shadow root. -/
theorem construct_spec {O : ModOracle V W E S} {us : List (UserClass W)} {c : CompClass V W}
    {el : El V W} (h : construct O us c = some el) :
    el.users = us ∧ el.cls = c ∧ el.h = { (Host.new : Host W) with own := fieldProps us } ∧
      el.kids = fun _ => [] := by
  unfold construct at h
  simp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem construct_placed {O : ModOracle V W E S} {us : List (UserClass W)} {c : CompClass V W}
    {el : El V W} (h : construct O us c = some el) : Placed el el := by
  obtain ⟨_, _, h3, h4⟩ := construct_spec h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q => ?_, fun q _ => by rw [h4]; rfl⟩
  rw [h4, h3]; simp [genOf, Host.new]

/-- ce.lifecycle.target, for the target of `ce.class.shadow-none` and `ce.class.shadow-init`: when
    an operation creates the instance of an element that had none, the nodes of the instance come
    after the existing child nodes of the target, and nothing else changes. -/
theorem creation_appends {HO : Oracle W} {el el' : El V W} {op : XOp W}
    (hs : eStep HO el (.host op) = .ok el') (hn : genOf el.h = none) {g : Nat}
    (hg : genOf el'.h = some g) :
    ∀ q, el'.kids q = if q = el.target then el.kids q ++ [.inst g] else el.kids q := by
  obtain ⟨h', _, h2⟩ := except_bind_ok hs
  cases h2
  intro q
  have hall : (el.kids q).filter (Node.notOf none) = el.kids q := by
    rw [List.filter_eq_self]; intro n _; cases n <;> simp [Node.notOf]
  simp only at hg
  simp only [renderNodes, hn, hg, hall]
  split
  · rename_i e; cases e
  · split <;> simp

/-! ## Requirements: the shadow root -/

/-- ce.class.shadow-none: in every program of modules, when a component with `shadow: "none"` and
    the tag `t` is defined, the elements of the tag can be constructed, and the constructor calls
    `attachShadow` neither on the element's class nor on `HTMLElement`. In every state that any
    operations on such an element reach, `element.shadowRoot` is null, there are no nodes in a
    shadow root or anywhere outside the element, and the nodes of the instance, whenever there is
    one, are child nodes of the element itself. With `extend` this holds for every class that
    derives from C, also when it defines an `attachShadow`. -/
theorem shadow_none_run {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String}
    (hc : m.config = some cfg) (htag : cfg.tag = some t) (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none)
    (hshadow : cfg.shadow = .none) :
    ∃ c k, getAttr t w'.registry = some k ∧ IsClassC O w m o w' cfg none c k ∧
      (cfg.extend = none → w'.host k = some ([], c, recOf m cfg none)) ∧
      ∀ us r, w'.host k = some (us, c, r) → ∃ el, createElement O w' t = some el ∧
        ∀ (HO : Oracle W) (ops : List (EOp W)) (el' : El V W), eRun HO el ops = .ok el' →
          el'.ctorCalls = [] ∧ el'.calls = [] ∧ el'.shadowRoot = none ∧
          (∀ q, q ≠ .element → el'.kids q = []) ∧
          (el'.kids .element).filter Node.isInst = ((genOf el'.h).map Node.inst).toList := by
  obtain ⟨c, sv, k, h1, hC, h2, h3, h4⟩ := module_element a hc htag hthrew hhmr
  rw [hshadow] at h2
  have h2 : sv = none := h2
  subst h2
  refine ⟨c, k, h1, hC, h3, fun us r hr => ?_⟩
  have h5 := h4 us r hr
  refine ⟨_, h5.trans rfl, fun HO ops el' he => ?_⟩
  have p := eRun_placed ops _ el' (construct_placed (O := O) (us := us) (c := recOf m cfg none) rfl) he
  have hroot : el'.target = .element := by unfold El.target; rw [p.root]; rfl
  refine ⟨p.ctorCalls, p.calls, by unfold El.shadowRoot; rw [p.attached]; rfl, fun q hq => ?_, ?_⟩
  · have i := p.inst q
    rw [hroot] at i
    simp only [hq, ite_false] at i
    have l := p.light q hq
    rw [List.filter_eq_nil_iff] at i l
    cases hk : el'.kids q with
    | nil => rfl
    | cons n ns =>
      have i' := i n (by rw [hk]; simp)
      have l' := l n (by rw [hk]; simp)
      cases n <;> simp [Node.isInst] at i' l'
  · have i := p.inst .element
    rw [hroot] at i; simpa using i

/-- The `attachShadow` that the constructor calls is the one that a lookup on the element finds
    (OrdinaryGet, `lookup` of `ExtExtend.lean`): the member of the most derived user class that has
    one, and that of `HTMLElement.prototype` when none has. -/
theorem attachers_head (us : List (UserClass W)) :
    (attachers us).head? = (us.flatMap UserClass.proto).lookup "attachShadow" := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    unfold attachers at ih ⊢
    rw [List.flatMap_cons, List.lookup_append, List.filterMap_cons]
    cases h : u.proto.lookup "attachShadow" with
    | none => simpa using ih
    | some i => simp

/-- What `callAttach` calls first is the member found, with the argument it is given. -/
theorem callAttach_first (O : ModOracle V W E S) (is : List Nat) (v : V) (a : Attached V)
    (h : callAttach O is v = some a) : a.calls.head? = some (is.head?, v) := by
  cases is with
  | nil =>
    simp only [callAttach] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; rfl
  | cons i is =>
    simp only [callAttach] at h
    split at h
    · cases h; rfl
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; rfl

/-- ce.class.shadow-init: in every program of modules, when a component with an object literal as
    `shadow` and the tag `t` is defined, the literal has a value `x`, evaluated in the scope of the
    module and the state that its script left; the constructor of each element of the tag calls
    `attachShadow` once, with `x`, on the member found on the element: that of `HTMLElement`, or
    the one that the class returned by `extend` defines. An element can be constructed exactly when
    that call does not throw, and in every state that any operations on it reach, the constructor
    has made no other call; the nodes of the instance, whenever there is one, are in the node `a`
    that the call returned (the element when it returned null) and nowhere else, whatever the
    mode. Without an `attachShadow` of user code, the call succeeds when Web IDL accepts the value,
    and returns a shadow root with the mode of the value, which `element.shadowRoot` gives only
    when the mode is `"open"`. -/
theorem shadow_init_run {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') {cfg : Config E} {t : String} {e : E}
    (hc : m.config = some cfg) (htag : cfg.tag = some t) (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none)
    (hshadow : cfg.shadow = .obj e) :
    ∃ c k x, getAttr t w'.registry = some k ∧ IsClassC O w m o w' cfg (some x) c k ∧
      (O.evaluate (resolveIn (scopeOf w m)) (afterScript O w m).classes.length
        (afterScript O w m).st e).res = .ok x ∧
      (cfg.extend = none → w'.host k = some ([], c, recOf m cfg (some x))) ∧
      ∀ us r, w'.host k = some (us, c, r) →
        ((createElement O w' t).isSome = (callAttach O (attachers us) x).isSome) ∧
        ∀ el, createElement O w' t = some el → ∃ a, callAttach O (attachers us) x = some a ∧
          ∀ (HO : Oracle W) (ops : List (EOp W)) (el' : El V W), eRun HO el ops = .ok el' →
            el'.ctorCalls = [((us.flatMap UserClass.proto).lookup "attachShadow", x)] ∧
            el'.calls = a.calls ∧ el'.root = a.returned ∧ el'.attached = a.attached ∧
            (∀ q, (el'.kids q).filter Node.isInst =
              if q = a.returned.getD .element then ((genOf el'.h).map Node.inst).toList else []) ∧
            ((us.flatMap UserClass.proto).lookup "attachShadow" = none →
              ∃ md, O.shadowMode x = some md ∧ a = ⟨[(none, x)], some md, some .shadow⟩ ∧
                el'.shadowRoot = if md = .open then some .open else none) := by
  obtain ⟨c, sv, k, h1, hC, h2, h3, h4⟩ := module_element a hc htag hthrew hhmr
  rw [hshadow] at h2
  obtain ⟨x, rfl, hx⟩ := h2
  refine ⟨c, k, x, h1, hC, hx, h3, fun us r hr => ?_⟩
  have h5 := h4 us r hr
  rw [h5]
  refine ⟨by simp [construct, recOf], fun el hel => ?_⟩
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp
    (show (callAttach O (attachers us) x).map _ = some el from hel)
  refine ⟨a, ha, fun HO ops el' hrun => ?_⟩
  have p := eRun_placed ops el el' (construct_placed hel) hrun
  have hroot : el'.root = a.returned := by rw [p.root, ← he]
  have hatt : el'.attached = a.attached := by rw [p.attached, ← he]
  have hi := p.inst
  unfold El.target at hi
  rw [hroot] at hi
  refine ⟨by rw [p.ctorCalls, ← he, ← attachers_head], by rw [p.calls, ← he], hroot, hatt, hi,
    fun hf => ?_⟩
  rw [← attachers_head] at hf
  cases hl : attachers us with
  | cons i is => rw [hl] at hf; cases hf
  | nil =>
    rw [hl] at ha
    obtain ⟨md, hmd, rfl⟩ := Option.map_eq_some_iff.mp ha
    refine ⟨md, hmd, rfl, ?_⟩
    unfold El.shadowRoot; rw [hatt]; cases md <;> rfl

/-- ce.class.shadow-init, "render into the shadow root it returns" for an `attachShadow` defined by
    the class that `extend` returned: the target is what the first member returned: another node, or
    the shadow root when it returns what `super.attachShadow` gave and no member below changes
    that. -/
theorem returned_target (O : ModOracle V W E S) (i : Nat) (is : List Nat) (v : V) (a : Attached V)
    (h : callAttach O (i :: is) v = some a) :
    ((O.attach i v).returns = .other → a.returned = some .other) ∧
    ((O.attach i v).returns = .null → a.returned = none) ∧
    ((O.attach i v).returns = .super → ∀ v', (O.attach i v).superInit = some v' →
      ∃ a', callAttach O is v' = some a' ∧ a.returned = a'.returned) := by
  simp only [callAttach] at h
  split at h
  · rename_i hs
    cases h
    refine ⟨fun e => by simp [e], fun e => by simp [e], fun _ v' e => by rw [hs] at e; cases e⟩
  · rename_i v' hs
    obtain ⟨a', h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    refine ⟨fun e => by simp [e], fun e => by simp [e], fun e v'' e' => ?_⟩
    rw [hs] at e'; cases e'
    exact ⟨a', h1, by simp [e]⟩

/-! ## Requirements: the members of a class returned by `extend` -/

/-- What an operation that does not assign the property `n` does to the own property `n` of a host:
    nothing, except that the creation of an instance can take it as the value of the prop `n`
    (sec-host-connected step 9). -/
def KeepOwn (C : Comp W) (n : String) (h h' : Host W) : Prop :=
  h.nextGen ≤ h'.nextGen ∧ (getAttr n h'.own = getAttr n h.own ∨
    (h.nextGen < h'.nextGen ∧ (∃ d ∈ C.defs, d.name = n) ∧ getAttr n h'.own = none))

theorem KeepOwn.same {C : Comp W} {n : String} {h h' : Host W} (h1 : h'.nextGen = h.nextGen)
    (h2 : h'.own = h.own) : KeepOwn C n h h' :=
  ⟨by omega, .inl (by rw [h2])⟩

theorem KeepOwn.trans {C : Comp W} {n : String} {a b c : Host W} (h1 : KeepOwn C n a b)
    (h2 : KeepOwn C n b c) : KeepOwn C n a c := by
  obtain ⟨g1, h1⟩ := h1
  obtain ⟨g2, h2⟩ := h2
  refine ⟨by omega, ?_⟩
  rcases h2 with h2 | ⟨l2, d2, h2⟩
  · rcases h1 with h1 | ⟨l1, d1, h1⟩
    · exact .inl (h2.trans h1)
    · exact .inr ⟨by omega, d1, h2.trans h1⟩
  · exact .inr ⟨by omega, d2, h2⟩

theorem schedule_same (h : Host W) :
    (schedule h).nextGen = h.nextGen ∧ (schedule h).own = h.own := by
  unfold schedule; split <;> exact ⟨rfl, rfl⟩

theorem writeProp_same (C : Comp W) (O : Oracle W) (h : Host W) (i : Inst W) (n : String) (v : W) :
    (writeProp C O h i n v).nextGen = h.nextGen ∧ (writeProp C O h i n v).own = h.own := by
  unfold writeProp; simp only; split
  · exact schedule_same _
  · exact ⟨rfl, rfl⟩

theorem reflect_same {C : Comp W} {O : Oracle W} {h h' : Host W} (hr : reflect C O h = .ok h') :
    h'.nextGen = h.nextGen ∧ h'.own = h.own := by
  unfold reflect at hr
  split at hr
  · cases hr; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨as, ds⟩, _, h2⟩ := except_bind_ok hr
    cases h2; exact ⟨rfl, rfl⟩

theorem flush_same {C : Comp W} {O : Oracle W} {h h' : Host W} (hr : flush C O h = .ok h') :
    h'.nextGen = h.nextGen ∧ h'.own = h.own := by
  unfold flush at hr
  split at hr
  · cases hr; exact ⟨rfl, rfl⟩
  · simp only at hr
    split at hr
    · have r := reflect_same hr; exact r
    · cases hr; exact ⟨rfl, rfl⟩

theorem flushSync_same {C : Comp W} {O : Oracle W} {h h' : Host W}
    (hr : flushSync C O h = .ok h') : h'.nextGen = h.nextGen ∧ h'.own = h.own :=
  flush_same (h := { h with queue := h.queue.filter (· != .flush) }) hr

theorem attributeChanged_same {C : Comp W} {O : Oracle W} {h h' : Host W} {a : String}
    {x : Option String} (hr : attributeChanged C O h a x = .ok h') :
    h'.nextGen = h.nextGen ∧ h'.own = h.own := by
  unfold attributeChanged at hr
  obtain ⟨v, _, hr⟩ := except_bind_ok hr
  simp only at hr
  split at hr
  · cases hr; exact ⟨rfl, rfl⟩
  · cases hr
    exact writeProp_same C O _ _ _ _

theorem adopt_own (O : Oracle W) (n : String) :
    ∀ (ds : List PropDef) (h : Host W), getAttr n (adopt O ds h).own = getAttr n h.own ∨
      ((∃ d ∈ ds, d.name = n) ∧ getAttr n (adopt O ds h).own = none)
  | [], _ => .inl rfl
  | d :: ds, h => by
    have lift : ∀ h1 : Host W, getAttr n h1.own = getAttr n h.own →
        getAttr n (adopt O ds h1).own = getAttr n h.own ∨
          ((∃ d' ∈ d :: ds, d'.name = n) ∧ getAttr n (adopt O ds h1).own = none) := by
      intro h1 e
      rcases adopt_own O n ds h1 with r | ⟨⟨d', h2, h3⟩, r⟩
      · exact .inl (r.trans e)
      · exact .inr ⟨⟨d', by simp [h2], h3⟩, r⟩
    unfold adopt
    split
    · rename_i v _ _
      split
      · exact lift h rfl
      · by_cases e : n = d.name
        · subst e
          have h0 : getAttr d.name (remAttr d.name h.own) = none := getAttr_remAttr_same _ _
          rcases adopt_own O d.name ds
            { h with data := setAttr d.name v h.data, own := remAttr d.name h.own } with r | ⟨_, r⟩
          · exact .inr ⟨⟨d, by simp, rfl⟩, r.trans h0⟩
          · exact .inr ⟨⟨d, by simp, rfl⟩, r⟩
        · exact lift _ (getAttr_remAttr_ne e _)
    · exact lift h rfl

theorem createU_keep {C : Comp W} {O : Oracle W} {h h' : Host W} (n : String)
    (hr : createU C O h = .ok h') : KeepOwn C n h h' := by
  unfold createU at hr
  split at hr
  · obtain ⟨ds, _, hr⟩ := except_bind_ok hr
    obtain ⟨h2, h3, hr⟩ := except_bind_ok hr
    cases hr
    obtain ⟨s1, s2⟩ := schedule_same h2
    obtain ⟨r1, r2⟩ := reflect_same h3
    have f := (adopt_frame O C.defs { h with data := ds }).2.2.2.2
    simp only at r1 r2 f
    have hg : (schedule h2).nextGen = h.nextGen + 1 := by rw [s1, r1, f]
    refine ⟨by omega, ?_⟩
    rw [s2, r2]
    rcases adopt_own O n C.defs { h with data := ds } with e | ⟨d, e⟩
    · exact .inl e
    · exact .inr ⟨by omega, d, e⟩
  · cases hr; exact .same rfl rfl

theorem hstep_keep {C : Comp W} {O : Oracle W} {h h' : Host W} {op : XOp W} (n : String)
    (hn : ∀ v, op ≠ .setProp n v) (hr : hstep C O h op = .ok h') : KeepOwn C n h h' := by
  cases op with
  | setAttribute a s =>
    simp only [hstep, setAttribute] at hr
    split at hr
    · obtain ⟨h1, h2⟩ := attributeChanged_same hr; exact .same h1 h2
    · cases hr; exact .same rfl rfl
  | removeAttribute a =>
    simp only [hstep, removeAttribute] at hr
    split at hr
    · split at hr
      · obtain ⟨h1, h2⟩ := attributeChanged_same hr; exact .same h1 h2
      · cases hr; exact .same rfl rfl
    · cases hr; exact .same rfl rfl
  | setProp a v =>
    have hne : n ≠ a := by intro e; exact hn v (by rw [e])
    simp only [hstep, setPropU] at hr
    split at hr
    · cases hr; exact ⟨Nat.le_refl _, .inl (getAttr_setAttr_ne v hne _)⟩
    · unfold setProp at hr
      split at hr
      · simp only at hr
        split at hr
        · cases hr; exact .same rfl rfl
        · split at hr
          · obtain ⟨h1, h2⟩ := flushSync_same hr; exact .same h1 h2
          · cases hr
            obtain ⟨h1, h2⟩ := writeProp_same C O _ _ _ _
            exact .same h1 h2
      · cases hr; exact ⟨Nat.le_refl _, .inl (getAttr_setAttr_ne v hne _)⟩
  | selfAssign a v =>
    simp only [hstep] at hr
    cases hr
    unfold selfAssign
    split
    · exact .same rfl rfl
    · simp only
      split
      · exact .same rfl rfl
      · obtain ⟨h1, h2⟩ := schedule_same (W := W) _; exact .same h1 h2
  | connect =>
    cases hr; unfold connect; simp only; split <;> exact .same rfl rfl
  | disconnect => cases hr; exact .same rfl rfl
  | microtask =>
    simp only [hstep] at hr
    split at hr
    · cases hr; exact .same rfl rfl
    · rename_i t ts _
      cases t with
      | create => exact createU_keep (h := { h with queue := ts }) n hr
      | destroy =>
        cases hr; unfold destroy; split <;> exact .same rfl rfl
      | flush =>
        obtain ⟨h1, h2⟩ := flush_same (h := { h with queue := ts }) hr; exact .same h1 h2
  | flushSync => obtain ⟨h1, h2⟩ := flushSync_same hr; exact .same h1 h2
  | add => cases hr; exact .same rfl rfl
  | remove => cases hr; exact .same rfl rfl
  | append => cases hr; exact .same rfl rfl
  | removeChild => cases hr; exact .same rfl rfl

theorem eRun_keep {HO : Oracle W} (n : String) :
    ∀ (ops : List (EOp W)) (el el' : El V W), (∀ v, EOp.host (.setProp n v) ∉ ops) →
      eRun HO el ops = .ok el' → KeepOwn el.cls.comp n el.h el'.h
  | [], el, el', _, hr => by cases hr; exact .same rfl rfl
  | op :: ops, el, el', hn, hr => by
    obtain ⟨el1, h1, h2⟩ := except_bind_ok hr
    have ih := eRun_keep n ops el1 el' (fun v hv => hn v (by simp [hv])) h2
    cases op with
    | host op =>
      obtain ⟨h', h3, h4⟩ := except_bind_ok h1
      cases h4
      exact (hstep_keep n (fun v e => hn v (by simp [e])) h3).trans ih
    | append => cases h1; exact ih
    | remove => cases h1; exact ih

theorem getAttr_foldl_set (n : String) (v : W) :
    ∀ (fs own : List (String × W)), getAttr n fs.reverse = some v →
      getAttr n (fs.foldl (fun own (n, v) => setAttr n v own) own) = some v
  | [], _, h => by cases h
  | (x, y) :: fs, own, h => by
    rw [List.reverse_cons, getAttr_append] at h
    simp only [List.foldl_cons]
    cases h1 : getAttr n fs.reverse with
    | some u =>
      rw [h1] at h; simp at h; subst h
      exact getAttr_foldl_set n u fs _ h1
    | none =>
      rw [h1] at h
      simp only [Option.none_or, getAttr] at h
      split at h
      · rename_i e; cases h; subst e
        have keep : ∀ (fs own : List (String × W)), getAttr x fs.reverse = none →
            getAttr x (fs.foldl (fun own (n, v) => setAttr n v own) own) = getAttr x own := by
          intro fs
          induction fs with
          | nil => intros; rfl
          | cons p fs ih =>
            intro own hh
            rw [List.reverse_cons, getAttr_append] at hh
            cases hp : getAttr x fs.reverse with
            | some _ => rw [hp] at hh; cases hh
            | none =>
              rw [hp] at hh; simp only [Option.none_or, getAttr] at hh
              split at hh
              · cases hh
              · rename_i hne
                simp only [List.foldl_cons]
                rw [ih _ hp]; exact getAttr_setAttr_ne _ (Ne.symm hne) _
        rw [keep fs _ h1]; exact getAttr_setAttr_same _ _ _
      · cases h

/-- An instance field of the class registered for the tag is an own property of a new element, with
    the value of the last field of that name; it wins over the fields of the classes below. -/
theorem fieldProps_head (u : UserClass W) (us : List (UserClass W)) (n : String) (v : W)
    (h : getAttr n u.fields.reverse = some v) : getAttr n (fieldProps (u :: us)) = some v :=
  getAttr_foldl_set n v u.fields _ h

/-- ce.class.extend, "members added by the returned class are available on every element,
    including before the component instance exists": let `el` be a new element of a class with the
    user classes `us` above C, and `el'` any state that operations on it reach (attribute and
    property changes, connections, microtasks, flushes, child nodes), before, during or after the
    life of an instance, without assigning `n` itself. Then

    1. a prototype member `n` (method, accessor) that no field shadows is found on it;
    2. an instance field `n` is found on it with its initial value, as an own property, when `n`
       is not the name of a prop of the component, and for every `n` as long as no instance has
       been created (a field with the name of a prop is then taken as the initial value of the
       prop, sec-host-connected step 9, `CE.Full.upgrade_own_property`);
    3. a static member `n` is found on its class. -/
theorem extend_available {O : ModOracle V W E S} {us : List (UserClass W)} {c : CompClass V W}
    {el el' : El V W} (hel : construct O us c = some el) (HO : Oracle W) (ops : List (EOp W))
    (hr : eRun HO el ops = .ok el') (n : String) (hn : ∀ v, EOp.host (.setProp n v) ∉ ops)
    (html : List String) :
    (∀ i, (us.flatMap UserClass.proto).lookup n = some i → getAttr n (fieldProps us) = none →
      el'.member html n = some (.user i)) ∧
    (∀ v, getAttr n (fieldProps us) = some v →
      ((∀ d ∈ c.comp.defs, d.name ≠ n) ∨ el'.h.nextGen = 0) →
      el'.member html n = some (.own v)) ∧
    (∀ i, (us.flatMap UserClass.statics).lookup n = some i →
      staticOf el'.users n = some (some i)) := by
  obtain ⟨h1, h2, h3, _⟩ := construct_spec hel
  have p := eRun_placed ops el el' (construct_placed hel) hr
  obtain ⟨g, k⟩ := eRun_keep n ops el el' hn hr
  have hown : el.h.own = fieldProps us := by rw [h3]
  rw [hown, h2] at k
  refine ⟨fun i hi hf => ?_, fun v hv hd => ?_, fun i hi => ?_⟩
  · have ho : getAttr n el'.h.own = none := by
      rcases k with k | ⟨_, _, k⟩
      · rw [k]; exact hf
      · exact k
    exact extend_member _ _ html (dOf el'.users) n i (by rw [p.users, h1]; exact hi) rfl el'.h ho
  · have ho : getAttr n el'.h.own = some v := by
      rcases k with k | ⟨l, ⟨d, h4, h5⟩, _⟩
      · rw [k]; exact hv
      · rcases hd with hd | hd
        · exact absurd h5 (hd d h4)
        · omega
    simp [El.member, lookup, ho]
  · rw [p.users, h1]
    exact (extend_static (dOf us) n i hi).1

/-- The chain of a class that extends C directly, and of C itself: the hypothesis on `World.host` of
    the theorems on elements holds when `extend` returns C or `class extends C`. -/
theorem host_direct {w : World V W S} {c : Nat} {r : CompClass V W}
    (hc : w.classes[c]? = some (.comp r)) :
    w.host c = some ([], c, r) ∧
      ∀ k u, w.classes[k]? = some (.user u) → u.base = .cls c → w.host k = some ([u], c, r) := by
  have hl := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨f, hf⟩ : ∃ f, w.classes.length = f + 1 := ⟨w.classes.length - 1, by omega⟩
  refine ⟨by simp [World.host, hostChain, hc], fun k u hk hb => ?_⟩
  unfold World.host
  rw [hf]
  simp [hostChain, hk, hb, hc]

/-- The most derived class of a chain of user classes is the class it starts from. -/
theorem hostChain_head (cs : List (ClassRec V W)) :
    ∀ (f k : Nat) (us : List (UserClass W)) (c : Nat) (r : CompClass V W) (u : UserClass W),
      hostChain cs f k = some (us, c, r) → cs[k]? = some (.user u) → ∃ rest, us = u :: rest
  | 0, _, _, _, _, _, h, _ => by cases h
  | f + 1, k, us, c, r, u, h, hk => by
    simp only [hostChain, hk] at h
    split at h
    · obtain ⟨⟨us', x⟩, _, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2; exact ⟨us', rfl⟩
    · cases h

/-- ce.class.extend, from the module to its elements: in every program, when a component with the
    tag `t` and an `extend` is defined, the class `k` that `extend` returned for C is that of the
    tag, and when `k` is a class of user code that derives from C, its members are available on
    every element of the tag, new or in any state that operations reach that do not assign the
    name: its prototype members (unless an instance field has the name), its instance fields (with
    the name of a prop: until the first instance takes the value), and its static members. -/
theorem extend_members_run {O : ModOracle V W E S} {w0 w w1 w' : World V W S}
    {ms : List (Mod W E)} {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w')
    {cfg : Config E} {t : String} (hc : m.config = some cfg) (htag : cfg.tag = some t)
    (hthrew : o.threw = none)
    (hhmr : m.hmr = true → getAttr t (afterScript O w m).registry = none) :
    ∃ c sv k, getAttr t w'.registry = some k ∧ IsClassC O w m o w' cfg sv c k ∧
      ∀ u us r el, w'.classes[k]? = some (.user u) → w'.host k = some (us, c, r) →
        createElement O w' t = some el →
        ∀ (HO : Oracle W) (ops : List (EOp W)) (el' : El V W), eRun HO el ops = .ok el' →
        ∀ (n : String), (∀ v, EOp.host (.setProp n v) ∉ ops) → ∀ (html : List String),
          (∀ i, u.proto.lookup n = some i → getAttr n (fieldProps us) = none →
            el'.member html n = some (.user i)) ∧
          (∀ v, getAttr n u.fields.reverse = some v →
            ((∀ d ∈ (m.comp cfg).defs, d.name ≠ n) ∨ el'.h.nextGen = 0) →
            el'.member html n = some (.own v)) ∧
          (∀ i, u.statics.lookup n = some i → staticOf el'.users n = some (some i)) := by
  obtain ⟨c, sv, k, h1, hC, _, _, h4⟩ := module_element a hc htag hthrew hhmr
  refine ⟨c, sv, k, h1, hC, fun u us r el hu hr hel HO ops el' hrun n hn html => ?_⟩
  rw [h4 us r hr] at hel
  obtain ⟨rest, rfl⟩ := hostChain_head _ _ _ _ _ _ _ hr hu
  obtain ⟨g1, g2, g3⟩ := extend_available hel HO ops hrun n hn html
  refine ⟨fun i hi => g1 i ?_, fun v hv => g2 v (fieldProps_head u rest n v hv), fun i hi => g3 i ?_⟩
  · rw [List.flatMap_cons, List.lookup_append, hi]; rfl
  · rw [List.flatMap_cons, List.lookup_append, hi]; rfl

end SvelteElements.Pkg19CustomElements01
