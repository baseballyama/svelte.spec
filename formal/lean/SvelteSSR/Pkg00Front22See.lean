/-
  Annex D.7 (SvelteSSR), work package 00-front-22: what the document shows (conformance.runtime.client).

  `Means S e x` says what the value of an expression is for the values of the `$state` variables, without versions, caches or
  marks: a derived has the value of its expression, but an array that the expression makes has an identity of its own
  there. `seeA` is the meaning of a component for a state: its DOM and its effects, and that every value in it is one that
  `Means` allows. `see_ok`: a good tree in which nothing waits shows this DOM and has these effects.
-/
import SvelteSSR.Pkg00Front22Steps

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Values -/

/-- **The value of an expression** for the values of the `$state` variables (sec-updatederived): the value of a derived is that of
    its expression; an array that the expression makes gets an identity when the derived holds it. The variable of an item
    is the item. -/
inductive Means (S : Sto) : CE → V → Prop
  | lit {v : Val} : Means S (.lit v) ⟨v, none⟩
  | get {s : Src} : Means S (.get s) (S.val (.get s))
  | memo {s : Src} {e : CE} {x y : V} : Means S e y → x.v = y.v → (y.v.isArr = true → y.id = none ∨ x.id = y.id) → Means S (.memo s e) x
  | prop {e : CE} {x : V} : Means S e x → Means S (.prop e) x
  | nth {e : CE} {i : Nat} {x : V} : Means S e x → Means S (.nth e i) ⟨x.v.nth i, none⟩
  | un {f : Un} {e : CE} {x : V} {m : Nat} : Means S e x → Means S (.un f e) (unV f m x)
  | add {a b : CE} {x y : V} : Means S a x → Means S b y → Means S (.add a b) ⟨x.v.add y.v, none⟩
  | cat {a b : CE} {x y : V} : Means S a x → Means S b y → Means S (.cat a b) ⟨.str (x.v.text ++ y.v.text), none⟩
  | eq {a b : CE} {x y : V} : Means S a x → Means S b y → Means S (.eq a b) ⟨.bool (x.same y), none⟩
  | cond {c a b : CE} {x y : V} : Means S c x → Means S (if x.v.truthy then a else b) y → Means S (.cond c a b) y

/-- Every item variable in the expression has the item for the current value of its collection. -/
def VarsOk (S : Sto) : CE → Prop
  | .lit _ | .get _ => True
  | .memo s e => VarsOk S e ∧ (isSrc (.memo s e) = true → (S.val (.memo s e)).v = (pv S e).v ∧ ∀ c ∈ sigs S e, Fresh S c)
  | .prop e | .nth e _ | .un _ e => VarsOk S e
  | .add a b | .cat a b | .eq a b => VarsOk S a ∧ VarsOk S b
  | .cond c a b => VarsOk S c ∧ VarsOk S a ∧ VarsOk S b

theorem not_arr {v : Val} {i : Nat} : (v.nth i).isArr = false := by unfold Val.nth; split <;> rfl

theorem means_ok {S : Sto} (hw : Wf S) : ∀ {e : CE}, VarsOk S e → (∀ c ∈ sigs S e, Fresh S c) → Means S e (pv S e)
  | .lit _, _, _ => .lit
  | .get _, _, _ => .get
  | .memo s e, h, hf => by
    by_cases hs : isSrc (.memo s e) = true
    · obtain ⟨h1, h2⟩ := h.2 hs
      refine .memo (means_ok hw h.1 h2) h1 fun ha => ?_
      cases e with
      | nth e i => simp [pv, not_arr] at ha
      | _ => simp [isSrc] at hs
    · cases hf (.memo s e) (by simp [sigs]) with
      | src h => exact absurd h hs
      | der _ hd h1 h2 =>
        obtain ⟨a, b, c⟩ := (hw.der _ _ hd).2.now h1
        exact .memo (means_ok hw h.1 fun c hc => by obtain ⟨n, hn⟩ := a c hc; exact h2 _ hn) b c
  | .prop e, h, hf => .prop (means_ok (e := e) hw h hf)
  | .nth e _, h, hf => .nth (means_ok (e := e) hw h hf)
  | .un _ e, h, hf => .un (means_ok (e := e) hw h hf)
  | .add a b, h, hf => by simp only [sigs, List.mem_append] at hf; exact .add (means_ok hw h.1 fun c hc => hf c (.inl hc)) (means_ok hw h.2 fun c hc => hf c (.inr hc))
  | .cat a b, h, hf => by simp only [sigs, List.mem_append] at hf; exact .cat (means_ok hw h.1 fun c hc => hf c (.inl hc)) (means_ok hw h.2 fun c hc => hf c (.inr hc))
  | .eq a b, h, hf => by simp only [sigs, List.mem_append] at hf; exact .eq (means_ok hw h.1 fun c hc => hf c (.inl hc)) (means_ok hw h.2 fun c hc => hf c (.inr hc))
  | .cond c a b, h, hf => by
    simp only [sigs, List.mem_append] at hf
    refine .cond (means_ok hw h.1 fun c hc => hf c (.inl hc)) ?_
    simp only [pv]
    split
    · rename_i ht; exact means_ok hw h.2.1 fun c hc => hf c (.inr (by simpa [ht] using hc))
    · rename_i ht; exact means_ok hw h.2.2 fun c hc => hf c (.inr (by simpa [ht] using hc))

/-- The expression is the item of a collection, without a variable for it. -/
def isNth : CE → Bool
  | .nth _ _ => true
  | _ => false

/-- What a scope has: the item variables have the current items, and a derived is never taken for one of them. -/
def EnvV (S : Sto) (env : Env) : Prop := ∀ e ∈ env, VarsOk S e ∧ isNth e = false

theorem close_ok {S : Sto} {env : Env} (h : EnvV S env) : ∀ e : Exp, VarsOk S (e.close env) ∧ isNth (e.close env) = false
  | .lit _ => ⟨trivial, rfl⟩
  | .var i => by
    simp only [Exp.close]
    cases hi : env[i]? with
    | none => exact ⟨trivial, rfl⟩
    | some e => exact h e (List.mem_of_getElem? hi)
  | .add a b | .cat a b | .eq a b => ⟨⟨(close_ok h a).1, (close_ok h b).1⟩, rfl⟩
  | .cond c a b => ⟨⟨(close_ok h c).1, (close_ok h a).1, (close_ok h b).1⟩, rfl⟩
  | .un _ e => ⟨(close_ok h e).1, rfl⟩

theorem env_snoc {S : Sto} {env : Env} (h : EnvV S env) {e : CE} (he : VarsOk S e ∧ isNth e = false) : EnvV S (env ++ [e]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases List.mem_singleton.mp hx; exact he

theorem env_prop {S : Sto} {env : Env} (h : EnvV S env) (ps : List (Exp × Bool)) : EnvV S (propEnv env ps) := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact close_ok h p.1
  · exact ⟨(close_ok h p.1).1, rfl⟩

theorem env_script {S : Sto} (L : Path) : ∀ (ss : List Stmt) {env : Env}, EnvV S env → EnvV S (scriptEnv L env ss)
  | [], _, h => h
  | s :: ss, env, h => by
    refine env_script L ss (env := s.bind L env) ?_
    cases s with
    | state e => exact env_snoc h ⟨trivial, rfl⟩
    | derived e =>
      obtain ⟨h1, h2⟩ := close_ok h e
      refine env_snoc h ⟨⟨h1, fun hs => ?_⟩, rfl⟩
      generalize e.close env = c at hs h2
      cases c <;> first | (simp [isSrc] at hs; done) | (simp [isNth] at h2; done)
    | log _ _ => exact h
    | eff _ _ _ _ => exact h

/-! ## The meaning of a component for a state -/

/-- What a template means for a state. -/
structure See where
  /-- the DOM -/
  dom : List (DNode Unit)
  /-- the effects, in the order of the effect tree -/
  effs : List Spec
  /-- the elements in document order, each with its handlers, from the inside out, below the ancestors of the argument
      (sec-event-attributes-client); `dispatch` says which of them an event calls -/
  hands : Row (List CAct) → List (Row (List CAct))
  /-- the values that the DOM shows are those of the expressions -/
  cur : Prop

/-- The meaning of the constructs for the state `S` (sec-instantiatefragment). -/
def seeA (S : Sto) : Alg See where
  nil := ⟨[], [], fun _ => [], True⟩
  cons a b := ⟨a.dom ++ b.dom, a.effs ++ b.effs, fun up => a.hands up ++ b.hands up, a.cur ∧ b.cur⟩
  text e := ⟨stripList (leaf e (pv S e).v.text), [], fun up => rowsL up (leaf e (pv S e).v.text), Means S e (pv S e)⟩
  el name as click r := ⟨[.element name.ns name.name.toList (attrsDom (as.map fun a => (a.1, (pv S a.2).v))) [] r.dom], r.effs,
    fun up => ((name, click) :: up) :: r.hands ((name, click) :: up),
    (∀ a ∈ as, Means S a.2 (pv S a.2)) ∧ r.cur⟩
  ifb c a b :=
    let x := if (pv S c).v.truthy then a else b
    ⟨x.dom, x.effs, x.hands, Means S c (pv S c) ∧ x.cur⟩
  each keyed e f :=
    let ks := keysOf keyed (pv S e).v
    ⟨ks.flatMap fun k => (f k).dom, ks.flatMap fun k => (f k).effs, fun up => ks.flatMap fun k => (f k).hands up, Means S e (pv S e) ∧ ∀ k ∈ ks, (f k).cur⟩
  comp L env script r := ⟨r.dom, scriptEffs true L 0 env script ++ r.effs ++ scriptEffs false L 0 env script, r.hands, r.cur⟩

/-! ## The document of a good tree -/

mutual
/-- The effects of a node, in the order of the effect tree. -/
def Nd.ends : Nd → List ENd
  | .text _ => []
  | .el _ _ _ kids => endsL kids
  | .blk _ _ _ _ _ _ items => endsL items
  | .item _ _ _ _ kids => endsL kids
  | .inst _ _ pres tpl lates => pres ++ endsL tpl ++ lates

/-- `Nd.ends` of a list. -/
def endsL : List Nd → List ENd
  | [] => []
  | n :: ns => n.ends ++ endsL ns
end

theorem comL_map : ∀ ns : List Nd, (comL ns).2 = ns.map fun n => (comN n).2
  | [] => rfl
  | n :: ns => by simp only [comL, comL_map ns, List.map_cons]

theorem waitTL_any {ns : List Nd} (h : waitTL ns = false) : ∀ n ∈ ns, n.waitT = false := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [waitTL, Bool.or_eq_false_iff] at h
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 m hm

theorem busy_clean {x : Eff} (h : x.busy = false) : x.st = .clean := by simpa [Eff.busy] using h

/-- A clean effect has the current value of its expression. -/
theorem ri_now {S : Sto} (hw : Wf S) {e : CE} {r : Rec} (h : RI false S e r) (hc : r.x.busy = false) (hv : VarsOk S e) :
    r.v = pv S e ∧ Means S e (pv S e) ∧ ∀ c ∈ sigs S e, Fresh S c := by
  have hh := h.held ⟨busy_clean hc, by simp⟩
  obtain ⟨h1, h2⟩ := h.hist.now fun d hd => (hh d hd).1
  have hf : ∀ c ∈ sigs S e, Fresh S c := fun c hc => by obtain ⟨n, hn⟩ := h1 c hc; exact (hh _ hn).2
  exact ⟨h2.symm, means_ok hw hv hf, hf⟩

/-- What a list of nodes shows, for a meaning. -/
def Shows (ns : List Nd) (x : See) : Prop := domL ns = x.dom ∧ (endsL ns).map (·.spec) = x.effs ∧ (∀ up, handlersL up ns = x.hands up) ∧ x.cur

theorem items_show {F : Nat → See} : ∀ {ks : List Nat} {items : List Nd}, items.map Nd.hd = ks.map (fun k => (k, true, false)) →
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ Shows kids (F k)) →
    domL items = ks.flatMap (fun k => (F k).dom) ∧ (endsL items).map (·.spec) = ks.flatMap (fun k => (F k).effs) ∧
      (∀ up, handlersL up items = ks.flatMap fun k => (F k).hands up) ∧ ∀ k ∈ ks, (F k).cur
  | [], [], _, _ => ⟨rfl, rfl, fun _ => rfl, by simp⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | k :: ks, n :: ns, h, hi => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨g1, g2, g4, g3⟩ := items_show h.2 fun n hn => hi n (List.mem_cons_of_mem _ hn)
    obtain ⟨k', born, s, h0, kids, rfl, a, b, d, c⟩ := hi n List.mem_cons_self
    have h1 := h.1
    simp only [Nd.hd, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    refine ⟨?_, ?_, fun up => ?_, fun j hj => ?_⟩
    · simp only [domL, Nd.dom, ite_true, List.flatMap_cons, g1, a]
    · simp only [endsL, Nd.ends, List.map_append, List.flatMap_cons, g2, b]
    · simp only [handlersL, Nd.handlers, List.flatMap_cons, g4, d]
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact c
      · exact g3 j hj

/-- A block in which nothing waits shows the branches that its value selects. -/
theorem see_blk {S : Sto} (hw : Wf S) {b : Blk} {L : Path} {env : Env} {e : CE} {G : Nat → List Nd → Prop} {F : Nat → See} {born : Nat} {p : Bool}
    {r : Rec} {items : List Nd} (h : BI false S b L e G p r items) (hc : ∀ k ns, G k ns → G k (comL ns).2)
    (hn : (Nd.blk b L env born p r items).waitT = false) (hv : VarsOk S e)
    (hF : ∀ k kids, k ∈ b.keys (pv S e).v → G k kids → waitTL kids = false → Shows (comL kids).2 (F k)) :
    ∃ items', (comN (.blk b L env born p r items)).2 = .blk b L env born false r items' ∧
      domL items' = (b.keys (pv S e).v).flatMap (fun k => (F k).dom) ∧
      (endsL items').map (·.spec) = (b.keys (pv S e).v).flatMap (fun k => (F k).effs) ∧
      (∀ up, handlersL up items' = (b.keys (pv S e).v).flatMap fun k => (F k).hands up) ∧ ∀ k ∈ b.keys (pv S e).v, (F k).cur := by
  simp only [Nd.waitT, Bool.or_eq_false_iff] at hn
  obtain ⟨hv1, _, _⟩ := ri_now hw h.own hn.1 hv
  obtain ⟨items', g1, g2, g3⟩ := com_blk (env := env) (born := born) hc h
  refine ⟨items', g1, ?_⟩
  rw [← hv1] at hF ⊢
  have hin : ∀ m ∈ items', m.key ∈ b.keys r.v.v := by
    intro m hm
    have : m.hd ∈ items'.map Nd.hd := List.mem_map.mpr ⟨m, hm, rfl⟩
    rw [g2.sel.done rfl] at this
    obtain ⟨k, hk, he⟩ := List.mem_map.mp this
    rw [← key_hd, ← he]; exact hk
  -- each of them comes from a branch that is not skipped
  have hfrom : ∀ m ∈ (comL items).2, m.key ∈ b.keys r.v.v → ∃ k bo s h kids, m = .item k bo s h (comL kids).2 ∧ k ∈ b.keys r.v.v ∧ G k kids ∧ waitTL kids = false := by
    intro m hm hk
    rw [comL_map] at hm
    obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, bo, s, h0, kids, rfl, hG⟩ := h.each n0 hn0
    have hk' : k ∈ b.keys r.v.v := by simp only [comN] at hk; split at hk <;> exact hk
    have hs := h.sel.skip _ (List.mem_map.mpr ⟨_, hn0, rfl⟩)
    have h00 : h0 = false := by simpa [Nd.hd, hk'] using hs
    subst h00
    have hw0 := waitTL_any hn.2 _ hn0
    simp only [Nd.waitT, Bool.not_false, Bool.true_and] at hw0
    exact ⟨k, bo, s, false, kids, by simp [comN], hk', hG, hw0⟩
  refine items_show (g2.sel.done rfl) fun m hm => ?_
  have hk := hin m hm
  have hshow : ∃ m0 ∈ (comL items).2, m0.key ∈ b.keys r.v.v ∧ (m = m0 ∨ m = m0.show) := by
    cases p with
    | false => simp only [Bool.false_eq_true, ite_false] at g3; subst g3; exact ⟨m, hm, hk, .inl rfl⟩
    | true =>
      simp only [ite_true] at g3
      subst g3
      obtain ⟨_, i2⟩ := comL_items hc items h.each
      obtain ⟨_, p2⟩ := pick_ok i2 (b.keys r.v.v) (by rw [← keys_hd, (comL_items hc items h.each).1]; exact h.sel.has)
      obtain ⟨m0, a, c, d⟩ := p2 m hm
      exact ⟨m0, a, c, .inr d⟩
  obtain ⟨m0, a, c, d⟩ := hshow
  obtain ⟨k, bo, s, h, kids, rfl, hk1, hG, hw0⟩ := hfrom m0 a c
  rcases d with rfl | rfl
  · exact ⟨k, bo, s, h, _, rfl, hF k kids hk1 hG hw0⟩
  · exact ⟨k, bo, true, false, _, rfl, hF k kids hk1 hG hw0⟩

theorem attrs_now {S : Sto} (hw : Wf S) {env : Env} (he : EnvV S env) {as : List (String × Exp)} {rs : List Rec} (h : All2 (AI false S env) as rs)
    (hc : (rs.any fun r => r.x.busy) = false) : rs.map (fun r => (r.name, r.v.v)) = (closeAttrs env as).map (fun a => (a.1, (pv S a.2).v)) ∧
      ∀ a ∈ closeAttrs env as, Means S a.2 (pv S a.2) := by
  induction h with
  | nil => exact ⟨rfl, by simp [closeAttrs]⟩
  | @cons a r as rs h _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hc
    obtain ⟨g1, g2⟩ := ih hc.2
    obtain ⟨h1, h2, _⟩ := ri_now hw h.2 hc.1 (close_ok he a.2).1
    refine ⟨by simp only [closeAttrs, List.map_cons, h1, h.1] at g1 ⊢; rw [g1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    · exact g2 x hx

mutual
/-- **What the document shows** (reactivity.inv.no-lost-updates): when no effect of a good tree waits, the commit makes the DOM of
    the component for the current values. -/
theorem see_ok {S : Sto} (hw : Wf S) : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), EnvV S env → Good false S t L env n → n.waitT = false →
    (comN n).2.dom = ((seeA S).tm t L env).dom ∧ (comN n).2.ends.map (·.spec) = ((seeA S).tm t L env).effs ∧
      (∀ up, (comN n).2.handlers up = ((seeA S).tm t L env).hands up) ∧ ((seeA S).tm t L env).cur
  | .text e, L, env, n, he, h, hn => by
    obtain ⟨r, rfl, h⟩ := h
    obtain ⟨h1, h2, _⟩ := ri_now hw h hn (close_ok he e).1
    exact ⟨by simp only [comN, Nd.dom, Alg.tm, seeA, h1, h.same], rfl, fun _ => by simp only [comN, Nd.handlers, Alg.tm, seeA, h1, h.same], h2⟩
  | .el tag as click kids, L, env, n, he, h, hn => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    simp only [Nd.waitT, Bool.or_eq_false_iff] at hn
    obtain ⟨g1, g2, g4, g3⟩ := see_okL hw kids L 0 env ns he h2 hn.2
    obtain ⟨a1, a2⟩ := attrs_now hw he h1 hn.1
    exact ⟨by simp only [comN, Nd.dom, Alg.tm, seeA, a1, g1], g2,
      fun up => by simp only [comN, Nd.handlers, Alg.tm, seeA, g4], a2, g3⟩
  | .ifb c a b, L, env, n, he, h, hn => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    have hv := (close_ok he c).1
    have hn' := hn
    simp only [Nd.waitT, Bool.or_eq_false_iff] at hn'
    obtain ⟨items', g1, g2, g3, g5, g4⟩ := see_blk hw (F := fun k => if k = 0 then (seeA S).tms a (L ++ [0]) 0 env else (seeA S).tms b (L ++ [1]) 0 env) h
      (fun k ns hk => by
        by_cases h0 : k = 0
        · simp only [h0, ite_true] at hk ⊢; exact com_goodL a _ 0 env ns hk
        · simp only [h0, ite_false] at hk ⊢; exact com_goodL b _ 0 env ns hk) hn hv
      (fun k kids hk hG hw0 => by
        by_cases h0 : k = 0
        · simp only [h0, ite_true] at hG ⊢; exact see_okL hw a _ 0 env kids he hG hw0
        · have h1 : k = 1 := by simp only [Blk.keys, List.mem_singleton] at hk; split at hk <;> omega
          subst h1
          simp only [h0, ite_false] at hG ⊢; exact see_okL hw b _ 0 env kids he hG hw0)
    rw [g1]
    obtain ⟨_, h2, _⟩ := ri_now hw h.own hn'.1 hv
    simp only [Nd.dom, Nd.ends, Nd.handlers, g2, g3, g5, Alg.tm, seeA, Blk.keys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [Blk.keys, List.mem_singleton, forall_eq] at g4
    cases ht : (pv S (c.close env)).v.truthy <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false, Nat.one_ne_zero] at g4 ⊢ <;>
      exact ⟨trivial, trivial, fun _ => trivial, h2, g4⟩
  | .each keyed c body, L, env, n, he, h, hn => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    have hv := (close_ok he c).1
    have hn' := hn
    simp only [Nd.waitT, Bool.or_eq_false_iff] at hn'
    obtain ⟨h1, h2, h3⟩ := ri_now hw h.own hn'.1 hv
    obtain ⟨items', g1, g2, g3, g5, g4⟩ := see_blk hw
      (F := fun k => (seeA S).tms body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])) h
      (fun k ns hk => com_goodL body _ 0 _ ns hk) hn hv
      (fun k kids hk hG hw0 => by
        refine see_okL hw body _ 0 _ kids (env_snoc he ?_) hG hw0
        cases keyed with
        | true => exact ⟨trivial, rfl⟩
        | false =>
          refine ⟨⟨hv, fun _ => ⟨?_, h3⟩⟩, rfl⟩
          have := h.var k (h1 ▸ hk) _ rfl
          rw [h1] at this
          exact this)
    rw [g1]
    simp only [Nd.dom, Nd.ends, Nd.handlers, g2, g3, g5, Alg.tm, seeA]
    exact ⟨rfl, rfl, fun _ => rfl, h2, g4⟩
  | .comp props script body, L, env, n, he, h, hn => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    simp only [Nd.waitT, Bool.or_eq_false_iff] at hn
    obtain ⟨g1, g2, g4, g3⟩ := see_okL hw body L 0 _ ns (env_script L script (env_prop he props)) h5 hn.2
    refine ⟨g1, ?_, g4, g3⟩
    simp only [comN, Nd.ends, List.map_append, h1, h2, g2, Alg.tm, seeA]

theorem see_okL {S : Sto} (hw : Wf S) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), EnvV S env → GoodL false S ts L i env ns →
    waitTL ns = false → Shows (comL ns).2 ((seeA S).tms ts L i env)
  | [], _, _, _, ns, _, h, _ => by subst h; exact ⟨rfl, rfl, fun _ => rfl, trivial⟩
  | t :: ts, L, i, env, ns, he, h, hn => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [waitTL, Bool.or_eq_false_iff] at hn
    obtain ⟨a1, a2, a4, a3⟩ := see_ok hw t _ env n he h1 hn.1
    obtain ⟨b1, b2, b4, b3⟩ := see_okL hw ts L (i + 1) env ns' he h2 hn.2
    refine ⟨?_, ?_, fun up => ?_, a3, b3⟩
    · simp only [comL, domL, a1, b1, Alg.tms]; rfl
    · simp only [comL, endsL, List.map_append, a2, b2, Alg.tms]; rfl
    · simp only [comL, handlersL, a4, b4, Alg.tms]; rfl
end

mutual
/-- Every effect of a good tree is one that the machine makes. -/
theorem good_ends {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → ∀ x ∈ n.ends, ∃ pre, EI u pre S x
  | .text e, L, env, n, h => by obtain ⟨r, rfl, h⟩ := h; simp [Nd.ends]
  | .el tag as click kids, L, env, n, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h; exact good_endsL kids L 0 env ns h2
  | .ifb c a b, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ends_items items fun n hn => ?_
    obtain ⟨k, bo, s, h0, kids, rfl, hG⟩ := h.each n hn
    refine ⟨k, bo, s, h0, kids, rfl, ?_⟩
    by_cases h0 : k = 0
    · simp only [h0, ite_true] at hG; exact good_endsL a _ 0 env kids hG
    · simp only [h0, ite_false] at hG; exact good_endsL b _ 0 env kids hG
  | .each keyed c body, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ends_items items fun n hn => ?_
    obtain ⟨k, bo, s, h0, kids, rfl, hG⟩ := h.each n hn
    exact ⟨k, bo, s, h0, kids, rfl, good_endsL body _ 0 _ kids hG⟩
  | .comp props script body, L, env, n, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact ⟨_, h3 x hx⟩
      · exact good_endsL body L 0 _ ns h5 x hx
    · exact ⟨_, h4 x hx⟩

theorem good_endsL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns →
    ∀ x ∈ endsL ns, ∃ pre, EI u pre S x
  | [], _, _, _, ns, h => by subst h; simp [endsL]
  | t :: ts, L, i, env, ns, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact good_ends t _ env n h1 x hx
    · exact good_endsL ts L (i + 1) env ns' h2 x hx

theorem ends_items {u : Bool} {S : Sto} : ∀ (items : List Nd), (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧
    ∀ x ∈ endsL kids, ∃ pre, EI u pre S x) → ∀ x ∈ endsL items, ∃ pre, EI u pre S x
  | [], _, x, hx => by cases hx
  | n :: ns, h, x, hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, bo, s, h0, kids, rfl, g⟩ := h n List.mem_cons_self; exact g x hx
    · exact ends_items ns (fun n hn => h n (List.mem_cons_of_mem _ hn)) x hx
end

end SvelteSSR.Pkg00Front22
