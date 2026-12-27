/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: what holds in every state of a page.

  * `Adv`: a part of a run keeps the invariant of the machine (`WInv`), and versions, objects and declarations only grow;
  * `bound_wins`: the props object of a component element has the accessors of a `bind:` directive, whatever the other items are;
  * `Made`: the prop references of an instance are those that InitializeProp gave for the props object of the element;
  * `run_ok`: both for every state that a page reaches.
-/
import SvelteRender.Pkg11Bindings10

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg11Bindings10

open SvelteReactivity (Sig Dep)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg06Props05 (typeError assignC PRef Binding initRef after)

variable {P : Type} [DecidableEq P]

/-! ### Steps of the machine -/

/-- `b` is a later state than `a`: versions, objects and declarations only grow; and no abort signal of a derived was aborted in between by a
  disconnection. -/
structure Fwd (a b : St P) : Prop where
  grows : Grows a b
  cuts : b.cuts = a.cuts

theorem Fwd.refl (a : St P) : Fwd a a := ⟨Grows.refl a, rfl⟩

theorem Fwd.trans {a b c : St P} (h1 : Fwd a b) (h2 : Fwd b c) : Fwd a c := ⟨h1.grows.trans h2.grows, h2.cuts.trans h1.cuts⟩

/-- A part of a run from `a` to `b`: it keeps the invariant of the machine, and `b` is a later state. -/
def Adv (N : Ora P) (a b : W P) : Prop := WInv N a → WInv N b ∧ Fwd a.st b.st

theorem Adv.refl (N : Ora P) (a : W P) : Adv N a a := fun h => ⟨h, Fwd.refl _⟩

theorem Adv.trans {N : Ora P} {a b c : W P} (h1 : Adv N a b) (h2 : Adv N b c) : Adv N a c := fun h =>
  let ⟨x, y⟩ := h1 h
  let ⟨z, t⟩ := h2 x
  ⟨z, y.trans t⟩

theorem Adv.ofSt {N : Ora P} {w : W P} {s : St P} (h : Inv N w.st → Inv N s ∧ Fwd w.st s) : Adv N w { w with st := s } := fun hw =>
  let ⟨a, b⟩ := h hw.st
  ⟨(Later.ofSt hw b.grows a).1, b⟩

theorem after_adv (g : Graph P) (m : Mode) (c : Code P) (w : W P) : Adv g.N w (after g m c w {}) :=
  Adv.ofSt fun h => let ⟨a, b, _⟩ := prog_ok g (m := m) c w.st h; ⟨b, a, (SvelteReactivity.Pkg06Props05.prog_keep g c (Pre.start m h (Nat.le_refl _))).cuts⟩

theorem flush_adv (g : Graph P) (n : Nat) (w : W P) : Adv g.N w (flush g n w) := fun h =>
  let ⟨a, b⟩ := flush_ok g n h
  ⟨a, b.st, (SvelteReactivity.Pkg06Props05.flush_keep g n h).cuts⟩

theorem renew_adv (N : Ora P) (n : Nat) (w : W P) : Adv N w (renew n w) := fun h =>
  ⟨⟨h.st, fun e => by
    show RecOK w.st (if n ≤ e then [] else w.edeps e)
    split
    · exact fun _ hd => absurd hd List.not_mem_nil
    · exact h.recs e⟩, Fwd.refl _⟩

theorem newObj_ok (N : Ora P) (st : St P) (h : Inv N st) : Inv N (newObj st) ∧ Fwd st (newObj st) := by
  have := throwErr_ok (m := .none) (Pre.start .none h (Nat.le_refl _)) "component instance"
  exact ⟨this.inv, this.grows, rfl⟩

/-! ### InitializeProp -/

section init
variable {g : Graph P} {m : Mode} {n : Nat}

/-- A part of an initialization: a later state, with the invariant of a running program. -/
def IOK (g : Graph P) (m : Mode) (n : Nat) (a b : St P) (rb : Run P) : Prop := Fwd a b ∧ Pre g.N m n b rb

theorem IOK.trans {a b c : St P} {rb rc : Run P} (h1 : IOK g m n a b rb) (h2 : IOK g m n b c rc) : IOK g m n a c rc := ⟨h1.1.trans h2.1, h2.2⟩

theorem exec_iok {st : St P} {r : Run P} (hp : Pre g.N m n st r) (c : Code P) :
    IOK g m n st (exec g.N (upd g) m c st r).st (exec g.N (upd g) m c st r).run :=
  let h := exec_ok (fun j _ => upd_ok g j) c st r hp
  ⟨⟨h.grows, (SvelteReactivity.Pkg06Props05.prog_keep g c hp).cuts⟩, h.pre hp⟩

theorem makeD_iok (d : Nat) {st : St P} {r : Run P} (hp : Pre g.N m n st r) : IOK g m n st (makeD d st) r := by
  obtain ⟨a, b, _⟩ := makeD_ok (g := g) (n0 := 0) (D := fun _ => false) d hp.inv
  exact ⟨⟨a, rfl⟩, b, hp.recs.mono a, Nat.le_trans hp.src a.nsrc, hp.own⟩

theorem boundL_iok (u : P) (key : String) : ∀ (ls : List (Layer P)) (st : St P) (r : Run P), Pre g.N m n st r →
    IOK g m n st (boundL g.N (upd g) m u key ls st r).2.1 (boundL g.N (upd g) m u key ls st r).2.2
  | [], st, _, hp => ⟨Fwd.refl st, hp⟩
  | .static ds :: ls, st, r, hp => by
    unfold boundL; split
    · exact ⟨Fwd.refl st, hp⟩
    · exact ⟨Fwd.refl st, hp⟩
    · exact boundL_iok u key ls st r hp
  | .spread look :: ls, st, r, hp => by
    unfold boundL
    have h1 := exec_iok hp (look key)
    dsimp only
    split
    · exact h1
    · split
      · exact h1.trans (boundL_iok u key ls _ _ h1.2)
      · exact h1

theorem boundOf_iok (u : P) (R : Ref P) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    IOK g m n st (boundOf g.N (upd g) m u R st r).2.1 (boundOf g.N (upd g) m u R st r).2.2 := by
  unfold boundOf; split
  · unfold isBound; split
    · exact boundL_iok u R.key _ st r hp
    · exact exec_iok hp _
  · exact ⟨Fwd.refl st, hp⟩

theorem makeLocal_iok (R : Ref P) (b : Bool) {st : St P} {r : Run P} (hp : Pre g.N m n st r) : IOK g m n st (makeLocal R b st) r := by
  unfold makeLocal; split
  · split
    · exact makeD_iok _ hp
    · exact ⟨Fwd.refl st, hp⟩
  · exact ⟨Fwd.refl st, hp⟩

/-- InitializeProp is a part of a run of the machine. -/
theorem initProp_iok (u : P) (R : Ref P) (written : Bool) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    IOK g m n st (initProp g.N (upd g) m u R written st r).out.st (initProp g.N (upd g) m u R written st r).out.run := by
  have h1 := makeD_iok R.fd hp
  have h2 := h1.trans (boundOf_iok u R h1.2)
  unfold initProp
  dsimp only
  split
  · exact h2
  · refine h2.trans ?_
    have h3 := exec_iok h2.2 (R.get u)
    unfold initRest
    dsimp only
    split
    · exact h3
    · split
      · have h4 := h3.trans (exec_iok h3.2 (fallbackRead R))
        split
        · exact h4
        · split
          · have h5 := throwErr_ok h4.2 "props_invalid_value"
            exact h4.trans ⟨⟨h5.grows, rfl⟩, h5.pre h4.2⟩
          · exact h4.trans (makeLocal_iok R _ h4.2)
      · exact h3.trans (makeLocal_iok R _ h3.2)

theorem initAll_ok (u : P) : ∀ (rs : List (Ref P × Bool)) (st : St P), Inv g.N st → Inv g.N (initAll g u rs st).2.1 ∧ Fwd st (initAll g u rs st).2.1
  | [], st, h => ⟨h, Fwd.refl st⟩
  | (R, w) :: rs, st, h => by
    obtain ⟨a, b⟩ := initProp_iok (g := g) (m := .effect) u R w (Pre.start .effect h (Nat.le_refl _))
    unfold initAll
    dsimp only
    split
    · exact ⟨b.inv, a⟩
    · obtain ⟨c, d⟩ := initAll_ok u rs _ b.inv
      exact ⟨c, a.trans d⟩

end init

/-! ### The props object of a component element -/

/-- The item is no `bind:` directive with the name `n`. A second one would be an early error (bind.early.duplicate). -/
def Item.NoBind (n : String) : Item P → Prop
  | .bind m _ => m ≠ n
  | _ => True

/-- In reverse order: the last layer is static, and its last definition of `n` is `d`. -/
def Last (n : String) (d : Def P) (ls : List (Layer P)) : Prop := ∃ ds rest, ls = .static ds :: rest ∧ lastDef ds n = some d

omit [DecidableEq P] in
theorem lastDef_snoc (ds : List (String × Def P)) (m n : String) (d : Def P) :
    lastDef (ds ++ [(m, d)]) n = if m = n then some d else lastDef ds n := by
  unfold lastDef
  rw [List.reverse_append]
  show List.lookup n ((m, d) :: ds.reverse) = _
  rw [List.lookup_cons]
  by_cases h : m = n
  · subst h; simp
  · have : (n == m) = false := by simpa using fun e : n = m => h e.symm
    simp [h, this]

omit [DecidableEq P] in
theorem addDef_last (n : String) (d : Def P) (ls : List (Layer P)) : Last n d (addDef n d ls) := by
  unfold addDef; split
  · exact ⟨_, _, rfl, by rw [lastDef_snoc]; simp⟩
  · exact ⟨_, _, rfl, by simp [lastDef]⟩

omit [DecidableEq P] in
theorem addBind_last (K : JV P → String) {n : String} {d : Def P} {ls : List (Layer P)} (h : Last n d ls) {x : Item P} (hx : x.NoBind n) :
    Last n d (addBind K ls x) := by
  obtain ⟨ds, rest, rfl, hd⟩ := h
  cases x with
  | attr _ _ => exact ⟨ds, rest, rfl, hd⟩
  | spread _ => exact ⟨ds, rest, rfl, hd⟩
  | bind m t => exact ⟨_, rest, rfl, by rw [lastDef_snoc]; simp only [show m ≠ n from hx, ite_false]; exact hd⟩

omit [DecidableEq P] in
/-- The last layer of the props object has the accessors of a directive, whatever the items before and after it are. -/
theorem bound_layer (K : JV P → String) (pre post : List (Item P)) (n : String) (t : Target P) (hpost : ∀ x ∈ post, x.NoBind n) :
    ∃ ls ds, propsObj K (pre ++ .bind n t :: post) = .layers (ls ++ [.static ds]) ∧
      lastDef ds n = some (.accessor (t.accessors K).get (t.accessors K).set) := by
  have key : ∀ (post : List (Item P)) (ls : List (Layer P)), (∀ x ∈ post, x.NoBind n) → Last n (.accessor (t.accessors K).get (t.accessors K).set) ls →
      Last n (.accessor (t.accessors K).get (t.accessors K).set) (post.foldl (addBind K) ls) := by
    intro post
    induction post with
    | nil => exact fun _ _ h => h
    | cons x post ih =>
      exact fun ls hp h => ih _ (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (addBind_last K h (hp x (List.mem_cons_self ..)))
  obtain ⟨ds, rest, h1, h2⟩ := key post _ hpost (addDef_last n (.accessor (t.accessors K).get (t.accessors K).set)
    (pre.foldl (addBind K) ((pre ++ .bind n t :: post).foldl addItem [])))
  refine ⟨rest.reverse, ds, ?_, h2⟩
  have h3 : (pre ++ .bind n t :: post).foldl (addBind K) ((pre ++ .bind n t :: post).foldl addItem []) = .static ds :: rest := by
    rw [← h1, List.foldl_append (f := addBind K)]; rfl
  unfold propsObj
  rw [h3, List.reverse_cons]

/-! ### Instances -/

/-- The directive that binds the prop `n` of a component element: the element has a directive `bind:n={...}` with the target `t`, and no other one with this name. -/
def Binds (items : List (Item P)) (n : String) (t : Target P) : Prop :=
  ∃ pre post, items = pre ++ .bind n t :: post ∧ ∀ x ∈ post, x.NoBind n

/-- The prop reference `q` is what InitializeProp gives for the property `d` of the pattern of a child of the element `c`. -/
def MadeRef (p : Page P) (c : CompEl P) (d : Decl' P) (q : PRef P) : Prop :=
  ∃ (g : Graph P) (R : Ref P) (st : St P), g.N = p.N ∧ q = (initRef g .effect p.u R d.written st {}).1 ∧ R.props = propsObj p.K c.items ∧ R.key = d.key ∧
    R.bindable = d.bindable ∧ R.fallback = d.fallback

/-- The instance `i` is one of a component `C` of the element, with a prop reference for each property of its pattern. -/
def Made (p : Page P) (c : CompEl P) (i : Inst P) : Prop :=
  ∃ C, c.table i.comp = some C ∧ i.refs.length = C.decls.length ∧ ∀ (k : Nat) (d : Decl' P) (q : PRef P), C.decls[k]? = some d → i.refs[k]? = some q → MadeRef p c d q

theorem initAll_made {g : Graph P} (p : Page P) (c : CompEl P) (hg : g.N = p.N) : ∀ (ds : List (Decl' P)) (n : Nat) (st : St P),
    (initAll g p.u ((rawRefs (propsObj p.K c.items) n ds).zip (ds.map (·.written))) st).2.2 = true →
    let refs := (initAll g p.u ((rawRefs (propsObj p.K c.items) n ds).zip (ds.map (·.written))) st).1
    refs.length = ds.length ∧ ∀ (k : Nat) (d : Decl' P) (q : PRef P), ds[k]? = some d → refs[k]? = some q → MadeRef p c d q
  | [], n, st, _ => ⟨rfl, fun k d q h => by simp at h⟩
  | d :: ds, n, st, h => by
    revert h
    simp only [rawRefs, List.map_cons, List.zip_cons_cons]
    unfold initAll
    dsimp only
    split
    · intro h; cases h
    · intro h
      obtain ⟨h1, h2⟩ := initAll_made p c hg ds (n + 2) _ h
      refine ⟨by simp only [List.length_cons]; rw [h1], fun k d' q hd hq => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hq
        subst hd; subst hq
        exact ⟨g, _, st, hg, rfl, rfl, rfl, rfl, rfl⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hd hq
        exact h2 k d' q hd hq

/-! ### Runs of a page -/

/-- What holds in every state: the invariant of the machine, the instance object of the current instance exists, and
  this instance is made for the component element. -/
structure PInv (p : Page P) (s : PSt P) : Prop where
  winv : WInv p.N s.w
  self : ∀ i, s.cur = some i → ∃ a x, i.self = .obj a ∧ s.w.st.heap[a]? = some x
  made : ∀ i, s.cur = some i → ∃ c, p.comp = some c ∧ Made p c i

/-- A part of a run of a page. -/
def PAdv (p : Page P) (s t : PSt P) : Prop := PInv p s → PInv p t ∧ Fwd s.w.st t.w.st

theorem PAdv.refl (p : Page P) (s : PSt P) : PAdv p s s := fun h => ⟨h, Fwd.refl _⟩

theorem PAdv.trans {p : Page P} {a b c : PSt P} (h1 : PAdv p a b) (h2 : PAdv p b c) : PAdv p a c := fun h =>
  let ⟨x, y⟩ := h1 h
  let ⟨z, t⟩ := h2 x
  ⟨z, y.trans t⟩

/-- A part of a run in which the instance stays. -/
theorem PAdv.ofW {p : Page P} {s : PSt P} {w : W P} (h : Adv p.N s.w w) : PAdv p s { s with w := w } := fun hs =>
  let ⟨a, b⟩ := h hs.winv
  ⟨⟨a, fun i hi => let ⟨x, _, h1, h2⟩ := hs.self i hi; let ⟨y, h3, _⟩ := b.grows.heap x _ h2; ⟨x, y, h1, h3⟩, hs.made⟩, b⟩

theorem graph_N (p : Page P) (s : PSt P) : (s.graph p).N = p.N := by unfold PSt.graph; split <;> rfl

theorem outside_adv (p : Page P) (s : PSt P) (c : Code P) (w : W P) : Adv p.N w (outside (s.graph p) c w) := by
  have := after_adv (s.graph p) .none c w; rwa [graph_N] at this

theorem newInit_ok (p : Page P) (c : CompEl P) (C : Comp P) (s : PSt P) (h : Inv p.N s.w.st) :
    Inv p.N (newInit p c C s).2.1 ∧ Fwd s.w.st (newInit p c C s).2.1 :=
  initAll_ok (g := p.graph (newRefs p c C s) []) p.u _ _ h

theorem mounted_adv (p : Page P) (c : CompEl P) (C : Comp P) (s : PSt P) : Adv p.N s.w (mounted p c C s) :=
  (Adv.ofSt fun h =>
    let ⟨x, y⟩ := newInit_ok p c C s h
    let ⟨a, b⟩ := newObj_ok p.N _ x
    ⟨a, y.trans b⟩).trans (renew_adv p.N p.pageEffs.length _)

theorem mounted_self (p : Page P) (c : CompEl P) (v : JV P) (C : Comp P) (s : PSt P) :
    (newInst p c v C s).self = .obj (newInit p c C s).2.1.heap.length ∧
      (mounted p c C s).st.heap[(newInit p c C s).2.1.heap.length]? = some (.err "component instance") :=
  ⟨rfl, by simp [mounted, renew, newObj]⟩

theorem mountInst_adv (p : Page P) {c : CompEl P} (hc : p.comp = some c) {v : JV P} {C : Comp P} (hC : c.table v = some C) (s : PSt P) :
    PAdv p s (mountInst p c v C s) := by
  intro h
  unfold mountInst
  split
  · rename_i hok
    have hm : Made p c (newInst p c v C s) := by
      obtain ⟨a, b⟩ := initAll_made (g := p.graph (newRefs p c C s) []) p c rfl C.decls s.next s.w.st hok
      exact ⟨C, hC, a, b⟩
    obtain ⟨hs1, hs2⟩ := mounted_self p c v C s
    have h1 := mounted_adv p c C s h.winv
    have key : ∀ w, Adv p.N (mounted p c C s) w → PInv p ⟨w, s.next + 2 * C.decls.length, some (newInst p c v C s)⟩ ∧ Fwd s.w.st w.st := by
      intro w hw
      obtain ⟨a, b⟩ := hw h1.1
      obtain ⟨y, hy, _⟩ := b.grows.heap _ _ hs2
      exact ⟨⟨a, fun i hi => by cases hi; exact ⟨_, y, hs1, hy⟩, fun i hi => by cases hi; exact ⟨c, hc, hm⟩⟩, h1.2.trans b⟩
    split
    · exact key _ (after_adv (p.graph (newRefs p c C s) []) .none _ _)
    · exact key _ (Adv.refl _ _)
  · obtain ⟨a, b⟩ := (Adv.ofSt (N := p.N) (w := s.w) (newInit_ok p c C s)) h.winv
    exact ⟨⟨a, fun i hi => (by cases hi), fun i hi => (by cases hi)⟩, b⟩

theorem leave_adv (p : Page P) (nul : JV P) (c : CompEl P) (old : Option (Inst P)) (s : PSt P) : PAdv p s (leave p nul c old s) := by
  unfold leave; split
  · exact .ofW (outside_adv p s _ _)
  · exact PAdv.refl p s

theorem create_adv (p : Page P) (nul : JV P) {c : CompEl P} (hc : p.comp = some c) (v : JV P) (s : PSt P) : PAdv p s (create p nul c v s) := by
  unfold create
  refine PAdv.trans ?_ (leave_adv p nul c s.cur _)
  split
  · rename_i C hC; exact mountInst_adv p hc hC s
  · exact fun h => ⟨⟨h.winv, fun i hi => (by cases hi), fun i hi => (by cases hi)⟩, Fwd.refl _⟩

theorem which_adv (p : Page P) (c : CompEl P) (s : PSt P) : PAdv p s { s with w := { s.w with st := (evalWhich p c s).st } } := by
  have := after_adv (s.graph p) .effect c.which s.w
  rw [graph_N] at this
  refine .ofW ?_
  have h : (after (s.graph p) .effect c.which s.w {}) = { s.w with st := (evalWhich p c s).st } := by unfold evalWhich after; rw [graph_N]
  rwa [h] at this

theorem switch_adv (p : Page P) (nul : JV P) {c : CompEl P} (hc : p.comp = some c) (s : PSt P) : PAdv p s (switch p nul c s) := by
  unfold switch
  dsimp only
  split
  · exact which_adv p c s
  · split
    · exact which_adv p c s
    · exact (which_adv p c s).trans (create_adv p nul hc _ _)

theorem showComp_adv (p : Page P) (nul : JV P) (s : PSt P) : PAdv p s (showComp p nul s) := by
  unfold showComp; split
  · rename_i c hc; exact switch_adv p nul hc s
  · exact PAdv.refl p s

theorem round_adv (p : Page P) (nul : JV P) (s : PSt P) : PAdv p s (round p nul s) :=
  (showComp_adv p nul s).trans (.ofW (by
    have := flush_adv ((showComp p nul s).graph p) 100 (showComp p nul s).w; rwa [graph_N] at this))

theorem flushP_adv (p : Page P) (nul : JV P) : ∀ (n : Nat) (s : PSt P), PAdv p s (s.flush p nul n)
  | 0, s => PAdv.refl p s
  | n + 1, s => by
    unfold PSt.flush
    split
    · exact round_adv p nul s
    · exact (round_adv p nul s).trans (flushP_adv p nul n _)

theorem step_adv (p : Page P) (nul : JV P) (s : PSt P) (o : POp P) : PAdv p s (s.step p nul o) := by
  cases o with
  | flush => exact flushP_adv p nul 20 s
  | _ => exact .ofW (outside_adv p s _ _)

theorem steps_adv (p : Page P) (nul : JV P) : ∀ (ops : List (POp P)) (s : PSt P), PAdv p s (s.steps p nul ops)
  | [], s => PAdv.refl p s
  | o :: ops, s => (step_adv p nul s o).trans (steps_adv p nul ops _)

theorem blank_ok (p : Page P) : PInv p p.blank := by
  have h := (init_winv p.N p.vals).st
  refine ⟨⟨⟨h.sverLe, h.dverLe, h.depLe, h.below, h.seen, h.none_iff, h.why, h.last, fun a ver keys ha => ?_⟩, fun _ _ h => absurd h List.not_mem_nil⟩, fun i hi => (by cases hi), fun i hi => by cases hi⟩
  have ha : (p.els.map (fun el => Obj.plain [(el.prop, el.init)]) ++ .plain [] :: p.objs.map .plain)[a]? = some (.proxy ver keys) := ha
  have := List.mem_of_getElem? ha
  simp at this

theorem start_adv (p : Page P) (nul : JV P) : PAdv p p.blank (p.start nul) := by
  have hn : ∀ (cs : List (Code P)) (w : W P), Adv p.N w (cs.foldl (fun w c => outside (p.blank.graph p) c w) w) := by
    intro cs
    induction cs with
    | nil => exact fun w => Adv.refl _ w
    | cons c cs ih => exact fun w => (outside_adv p p.blank c w).trans (ih _)
  have h1 : Adv p.N p.blank.w (after (p.blank.graph p) .effect p.script p.blank.w {}) := after_adv (p.blank.graph p) .effect p.script p.blank.w
  exact (PAdv.ofW (p := p) (s := p.blank) (h1.trans (hn (p.els.zipIdx.map (fun x => (p.setup x.2 x.1).now)) _))).trans (showComp_adv p nul _)

/-- **Every state that a page reaches has the invariants**, and the elements are still ordinary objects of the heap. -/
theorem run_ok (p : Page P) (nul : JV P) (ops : List (POp P)) : PInv p (p.run nul ops) ∧ Fwd p.blank.w.st (p.run nul ops).w.st :=
  ((start_adv p nul).trans (steps_adv p nul ops _)) (blank_ok p)

theorem element_plain (p : Page P) {st : St P} (h : Fwd p.blank.w.st st) {e : Nat} {el : El P} (he : p.els[e]? = some el) :
    ∃ ps, st.heap[e]? = some (.plain ps) := by
  have h0 : p.blank.w.st.heap[e]? = some (.plain [(el.prop, el.init)]) := by
    show (p.els.map (fun el => Obj.plain [(el.prop, el.init)]) ++ .plain [] :: p.objs.map .plain)[e]? = _
    have hl : e < p.els.length := (List.getElem?_eq_some_iff.mp he).1
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, he]; rfl
  obtain ⟨y, hy, hk⟩ := h.grows.heap e _ h0
  cases y with
  | plain ps => exact ⟨ps, hy⟩
  | _ => simp [SameKind] at hk

end SvelteRender.Pkg11Bindings10
