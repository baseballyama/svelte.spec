/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": contexts in a tree of components with crossings.

  `Right E i` says what `getContext` returned in every component instance of `i`, when `E` are the entries around it: the value of
  the last `setContext` of the same script before the call, else the entry of the nearest ancestor, else that of `E`. The machine
  works with `Map` objects that are made when a component first uses the context functions; `Held` is the invariant that
  connects its pointers with the entries. `mk_ctx` and `upd_ctx` prove it for every template, renderer and exception, and that no
  `Map` object that existed before is changed (`Grow`).
-/
import SvelteElements.Pkg22CustomRenderers09Store

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill)

set_option autoImplicit false

variable {P : Answers} {F : Refuses}

/-! ## What contexts are to be -/

/-- The entries that are visible after the calls of a script, the newest first. -/
def after (E : List (String × Val)) : List CEv → List (String × Val)
  | [] => E
  | .set k v :: l => after ((k, v) :: E) l
  | .get _ _ :: l => after E l

/-- Every `getContext` returned the value of the newest visible entry, or undefined. -/
def Reads (E : List (String × Val)) : List CEv → Prop
  | [] => True
  | .set k v :: l => Reads ((k, v) :: E) l
  | .get k v :: l => v = (E.lookup k).getD none ∧ Reads E l

/-- **The contexts of an instance are right**, when `E` are the entries that are visible around it: in every component, whether it is
    in place or across a crossing, the calls returned what is visible, and the components in it see its entries before `E`. -/
def Right : List (String × Val) → Inst → Prop
  | E, .seq a b => Right E a ∧ Right E b
  | E, .elem _ _ _ k => Right E k
  | E, .cond _ _ _ _ _ _ k => Right E k
  | E, .comp _ cx k => Reads E cx.tr ∧ Right (after E cx.tr) k
  | _, _ => True

theorem after_append (l l' : List CEv) : ∀ E, after E (l ++ l') = after (after E l) l' := by
  induction l with
  | nil => intro E; rfl
  | cons x l ih => intro E; cases x <;> exact ih _

theorem reads_append (l l' : List CEv) : ∀ E, Reads E (l ++ l') ↔ Reads E l ∧ Reads (after E l) l' := by
  induction l with
  | nil => intro E; simp [Reads, after]
  | cons x l ih =>
    intro E
    cases x with
    | set k v => exact ih _
    | get k v => simp only [List.cons_append, Reads, after, ih, and_assoc]

/-! ## The pointers of the machine -/

/-- Every pointer of a component context is to a `Map` object that exists. -/
def WF (p : PS) : Prop := ∀ (i m : Nat), p.boxes[i]? = some (some m) → m < p.maps.length

/-- The component contexts of a chain exist. -/
def Exists (p : PS) (ch : List Nat) : Prop := ∀ i ∈ ch, i < p.boxes.length

/-- `p'` comes after `p`: all `Map` objects and pointers of `p` are unchanged. -/
def Grow (p p' : PS) : Prop := (∃ l, p'.maps = p.maps ++ l) ∧ ∃ l, p'.boxes = p.boxes ++ l

theorem Grow.same {p p' : PS} (h : p'.maps = p.maps) (h' : p'.boxes = p.boxes) : Grow p p' := ⟨⟨[], by simp [h]⟩, ⟨[], by simp [h']⟩⟩

theorem Grow.trans {p p' p'' : PS} (h : Grow p p') (h' : Grow p' p'') : Grow p p'' := by
  obtain ⟨⟨l, h1⟩, ⟨m, h2⟩⟩ := h
  obtain ⟨⟨l', h1'⟩, ⟨m', h2'⟩⟩ := h'
  exact ⟨⟨l ++ l', by rw [h1', h1, List.append_assoc]⟩, ⟨m ++ m', by rw [h2', h2, List.append_assoc]⟩⟩

theorem Grow.exists {p p' : PS} (h : Grow p p') {ch : List Nat} (hc : Exists p ch) : Exists p' ch := fun i hi => by
  obtain ⟨_, ⟨l, h2⟩⟩ := h
  have := hc i hi
  rw [h2, List.length_append]; omega

theorem findSome_congr {α β : Type} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.findSome?, h x List.mem_cons_self]
    cases g x with
    | some y => rfl
    | none => exact findSome_congr l fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- What a chain of component contexts sees does not change. -/
theorem Grow.visible {p p' : PS} (h : Grow p p') (hw : WF p) {ch : List Nat} (hc : Exists p ch) : p'.visible ch = p.visible ch := by
  obtain ⟨⟨l, h1⟩, ⟨m, h2⟩⟩ := h
  have hn : p'.near ch = p.near ch := findSome_congr ch fun i hi => by rw [h2, List.getElem?_append_left (hc i hi)]
  unfold PS.visible
  rw [hn]
  cases e : p.near ch with
  | none => rfl
  | some k =>
    obtain ⟨i, _, hk⟩ := List.exists_of_findSome?_eq_some e
    have : p.boxes[i]? = some (some k) := by
      cases hb : p.boxes[i]? with
      | none => rw [hb] at hk; cases hk
      | some b => rw [hb] at hk; exact congrArg some hk
    unfold PS.entries
    dsimp only
    rw [h1, List.getElem?_append_left (hw i k this)]

/-- The pointers of an instance are right: an if block, which can create components later, keeps the component context in which the entries
    `E` around it are visible. -/
def Held (p : PS) : List (String × Val) → Inst → Prop
  | E, .seq a b => Held p E a ∧ Held p E b
  | E, .elem _ _ _ k => Held p E k
  | E, .cond _ _ _ _ _ ctx k => (Exists p ctx ∧ p.visible ctx = E) ∧ Held p E k
  | E, .comp _ cx k => Reads E cx.tr ∧ Held p (after E cx.tr) k
  | _, _ => True

theorem Held.right {p : PS} : ∀ (i : Inst) (E : List (String × Val)), Held p E i → Right E i := by
  intro i
  induction i with
  | nil | text => intro E _; trivial
  | seq a b iha ihb => intro E h; exact ⟨iha E h.1, ihb E h.2⟩
  | elem n m name k ih => intro E h; exact ih E h
  | cond m b x t σ ctx k ih => intro E h; exact ih E h.2
  | comp c cx k ih => intro E h; exact ⟨h.1, ih _ h.2⟩

theorem Held.grow {p p' : PS} (h : Grow p p') (hw : WF p) : ∀ (i : Inst) (E : List (String × Val)), Held p E i → Held p' E i := by
  intro i
  induction i with
  | nil | text => intro E _; trivial
  | seq a b iha ihb => intro E h; exact ⟨iha E h.1, ihb E h.2⟩
  | elem n m name k ih => intro E h; exact ih E h
  | cond m b x t σ ctx k ih => intro E hh; exact ⟨⟨h.exists hh.1.1, (h.visible hw hh.1.1).trans hh.1.2⟩, ih E hh.2⟩
  | comp c cx k ih => intro E h; exact ⟨h.1, ih _ h.2⟩

theorem Held.same {p p' : PS} {i : Inst} {E : List (String × Val)} (h : Held p E i) (hw : WF p) (h1 : p'.maps = p.maps)
    (h2 : p'.boxes = p.boxes) : Held p' E i := Held.grow (.same h1 h2) hw i E h

/-! ## Scripts -/

/-- A script that runs in the component context that `enter` made in the state `p0`, with the entries `E` around it. -/
structure Runs (p0 : PS) (E : List (String × Val)) (a : Run) : Prop where
  ctx : a.p.ctx = p0.boxes.length :: p0.ctx
  wf : WF a.p
  grow : Grow p0 a.p
  box : ∃ b, a.p.boxes[p0.boxes.length]? = some b ∧ ∀ m, b = some m → p0.maps.length ≤ m
  vis : a.p.visible a.p.ctx = after E a.cx.tr
  ok : Reads E a.cx.tr

theorem visible_none {p : PS} {i : Nat} {up : List Nat} (h : (p.boxes[i]?).join = none) : p.visible (i :: up) = p.visible up := by
  unfold PS.visible PS.near
  rw [List.findSome?_cons, h]

theorem visible_some {p : PS} {i m : Nat} {up : List Nat} (h : (p.boxes[i]?).join = some m) : p.visible (i :: up) = p.entries (some m) := by
  unfold PS.visible PS.near
  rw [List.findSome?_cons, h]

/-- The `Map` object of the component: it is new since `p0`, it has the visible entries, and nothing of `p0` changes. -/
theorem own_spec {p0 p : PS} (hc : p.ctx = p0.boxes.length :: p0.ctx) (hw : WF p) (hg : Grow p0 p)
    (hb : ∃ b, p.boxes[p0.boxes.length]? = some b ∧ ∀ m, b = some m → p0.maps.length ≤ m) :
    ∃ m, (p.own p.ctx).1 = some m ∧ (p.own p.ctx).2.boxes[p0.boxes.length]? = some (some m) ∧ p0.maps.length ≤ m ∧
      (p.own p.ctx).2.entries (some m) = p.visible p.ctx ∧ (p.own p.ctx).2.ctx = p.ctx ∧ WF (p.own p.ctx).2 ∧ Grow p0 (p.own p.ctx).2 := by
  obtain ⟨b, hb, hm⟩ := hb
  rw [hc]
  have hlen : p0.boxes.length < p.boxes.length := by
    rcases Nat.lt_or_ge p0.boxes.length p.boxes.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hb; cases hb
  cases b with
  | some m =>
    have e : (p.boxes[p0.boxes.length]?).join = some m := by rw [hb]; rfl
    unfold PS.own
    dsimp only
    rw [e]
    exact ⟨m, rfl, hb, hm m rfl, (visible_some e).symm, hc, hw, hg⟩
  | none =>
    have e : (p.boxes[p0.boxes.length]?).join = none := by rw [hb]; rfl
    unfold PS.own
    dsimp only
    rw [e]
    obtain ⟨⟨l, h1⟩, ⟨l', h2⟩⟩ := hg
    refine ⟨p.maps.length, rfl, ?_, ?_, ?_, hc, ?_, ⟨l ++ [p.visible p0.ctx], ?_⟩, ⟨l'.set 0 (some p.maps.length), ?_⟩⟩
    · dsimp only; rw [List.getElem?_set_self hlen]
    · rw [h1, List.length_append]; omega
    · unfold PS.entries
      dsimp only
      rw [List.getElem?_append_right (Nat.le_refl _), visible_none e]
      simp
    · intro i m hi
      dsimp only at hi ⊢
      rw [List.length_append]
      by_cases hx : p0.boxes.length = i
      · subst hx
        rw [List.getElem?_set_self hlen] at hi
        cases hi
        simp
      · rw [List.getElem?_set_ne hx] at hi
        have := hw i m hi
        omega
    · dsimp only; rw [h1, List.append_assoc]
    · dsimp only; rw [h2, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]

/-- A statement that uses no context function changes nothing here. -/
theorem Runs.keep {p0 : PS} {E : List (String × Val)} {a b : Run} (h : Runs p0 E a) (h1 : b.p.maps = a.p.maps) (h2 : b.p.boxes = a.p.boxes)
    (h3 : b.p.ctx = a.p.ctx) (h4 : b.cx.tr = a.cx.tr) : Runs p0 E b where
  ctx := h3.trans h.ctx
  wf i m hi := by rw [h1]; exact h.wf i m (by rw [← h2]; exact hi)
  grow := h.grow.trans (.same h1 h2)
  box := by rw [h2]; exact h.box
  vis := by
    have : b.p.visible b.p.ctx = a.p.visible a.p.ctx := by simp only [PS.visible, PS.near, h2, h3]; cases List.findSome? _ _ <;> simp only [PS.entries, h1]
    rw [this, h4]; exact h.vis
  ok := by rw [h4]; exact h.ok

theorem step_runs {p0 : PS} {E : List (String × Val)} {a b : Run} (s : Stmt) (h : Runs p0 E a) (e : a.step s = .ok b) : Runs p0 E b := by
  cases s with
  | get x k =>
    cases e
    obtain ⟨m, h1, h2, h3, h4, h5, h6, h7⟩ := own_spec h.ctx h.wf h.grow h.box
    have hv : (a.p.own a.p.ctx).2.visible (a.p.own a.p.ctx).2.ctx = after E a.cx.tr := by
      rw [h5, h.ctx, visible_some (m := m) (by rw [← h.ctx, h2]; rfl), ← h.ctx, h4, h.vis]
    have ho : ((after E a.cx.tr).lookup k).getD none = (a.p.get k).1 := by unfold PS.get; dsimp only; rw [h1, h4, h.vis]
    refine ⟨h5.trans h.ctx, h6, h7, ⟨_, h2, fun n hn => by cases hn; exact h3⟩, ?_, ?_⟩
    · dsimp only; rw [after_append]; exact hv
    · dsimp only; rw [reads_append]; exact ⟨h.ok, ho.symm, trivial⟩
  | set k e' =>
    cases e
    obtain ⟨m, h1, h2, h3, h4, h5, h6, h7⟩ := own_spec h.ctx h.wf h.grow h.box
    have hm := h6 _ _ h2
    generalize hv : (e'.close a.σ).eval a.p.cells = v
    have hp : a.p.put k v = { (a.p.own a.p.ctx).2 with maps := (a.p.own a.p.ctx).2.maps.set m ((k, v) :: after E a.cx.tr) } := by
      unfold PS.put; dsimp only; rw [h1]; dsimp only; rw [h4, h.vis]
    dsimp only [Run.step] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> (try rw [hp])
    · exact h5.trans h.ctx
    · intro i n hi; dsimp only at hi ⊢; rw [List.length_set]; exact h6 i n hi
    · obtain ⟨⟨l, g1⟩, g2⟩ := h7
      refine ⟨⟨l.set (m - p0.maps.length) ((k, v) :: after E a.cx.tr), ?_⟩, g2⟩
      dsimp only
      rw [g1, List.set_append_right _ _ h3]
    · exact ⟨_, h2, fun n hn => by cases hn; exact h3⟩
    · rw [h5, h.ctx, visible_some (m := m) (by dsimp only; rw [← h.ctx, h2]; rfl), after_append]
      unfold PS.entries
      dsimp only
      rw [List.getElem?_set_self (by rw [← h.ctx]; exact hm)]
      rfl
    · rw [reads_append]; exact ⟨h.ok, trivial⟩
  | fail m => cases e
  | exSet n x e' =>
    unfold Run.step at e
    dsimp only at e
    split at e <;> cases e
    · exact h.keep rfl rfl rfl rfl
    · exact h
  | state | log | effect | exVal | exGet | exFire => cases e; exact h.keep rfl rfl rfl rfl

theorem script_runs {p0 : PS} {E : List (String × Val)} : ∀ (l : List Stmt) (a : Run), Runs p0 E a → Runs p0 E (script l a).1
  | [], _, h => h
  | s :: l, a, h => by
    unfold script
    cases e : a.step s with
    | error m => exact h
    | ok b => exact script_runs l b (step_runs s h e)

/-- The script of a component in the state `p`, where the entries `E` are visible. -/
theorem enter_runs {p : PS} {E : List (String × Val)} (hw : WF p) (hv : p.visible p.ctx = E) (hc : Exists p p.ctx) (σ : Scope) (sc : List Stmt) :
    Runs p E (enter p σ sc).1 := by
  refine script_runs sc _ ⟨rfl, ?_, ⟨⟨[], by simp⟩, ⟨[none], rfl⟩⟩, ⟨none, by simp, fun m h => by cases h⟩, ?_, trivial⟩
  · intro i m hi
    dsimp only at hi ⊢
    rcases Nat.lt_trichotomy i p.boxes.length with h | h | h
    · rw [List.getElem?_append_left h] at hi; exact hw i m hi
    · subst h; simp at hi
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  · have g : Grow p { p with boxes := p.boxes ++ [none], ctx := p.boxes.length :: p.ctx } := ⟨⟨[], by simp⟩, ⟨[none], rfl⟩⟩
    dsimp only [after]
    rw [visible_none (by simp), ← hv]
    exact g.visible hw hc

/-! ## The machine -/

theorem wf_same {p p' : PS} (h : WF p) (h1 : p'.maps = p.maps) (h2 : p'.boxes = p.boxes) : WF p' := fun i m hi => by
  rw [h1]; exact h i m (by rw [← h2]; exact hi)

/-- What an instantiation or an update does with the contexts: nothing that existed changes, and the pointers of the content are right. -/
structure CtxOk (p : PS) (E : List (String × Val)) (o : Out) : Prop where
  wf : WF o.s.p
  grow : Grow p o.s.p
  held : Held o.s.p E o.i

theorem inside_ctxOk {c : Option Cr} {sc : List Stmt} {σ : Scope} {go : Scope → St → Out} {s : St} {E : List (String × Val)}
    (hw : WF s.p) (hc : Exists s.p s.p.ctx) (hv : s.p.visible s.p.ctx = E)
    (h : ∀ σ p E, WF p → Exists p p.ctx → p.visible p.ctx = E → CtxOk p E (go σ { s with p := p })) : CtxOk s.p E (inside c sc σ go s) := by
  have r := enter_runs hw hv hc σ sc
  unfold inside
  dsimp only
  split
  · exact ⟨wf_same r.wf rfl rfl, r.grow.trans (.same rfl rfl), r.ok, trivial⟩
  · have hc' : Exists (enter s.p σ sc).1.p (enter s.p σ sc).1.p.ctx := by
      rw [r.ctx]
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨b, hb, _⟩ := r.box
        rcases Nat.lt_or_ge s.p.boxes.length (enter s.p σ sc).1.p.boxes.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hb; cases hb
      · exact r.grow.exists hc i hi
    obtain ⟨k1, k2, k3⟩ := h (enter s.p σ sc).1.σ _ _ r.wf hc' r.vis
    exact ⟨wf_same k1 rfl rfl, (r.grow.trans k2).trans (.same rfl rfl), r.ok, k3.same k1 rfl rfl⟩

theorem at_ctxOk {s : St} {a : Nat} {go : St → Out} {E : List (String × Val)} (hw : WF s.p) (h : ∀ u, CtxOk s.p E (go { s with uses := u })) :
    CtxOk s.p E (s.at F a go) := by
  unfold St.at
  dsimp only
  split
  · exact ⟨hw, .same rfl rfl, trivial⟩
  · exact h _

/-- **Instantiation keeps the contexts right**, for every template, whatever renderers its components have and whatever the renderers
    do. -/
theorem mk_ctx (P : Answers) (F : Refuses) (t : Tpl) : ∀ (σ : Scope) (a : Nat) (s : St) (E : List (String × Val)),
    WF s.p → Exists s.p s.p.ctx → s.p.visible s.p.ctx = E → CtxOk s.p E (mk P F t σ a s) := by
  induction t with
  | nil => intro σ a s E hw _ _; exact ⟨hw, .same rfl rfl, trivial⟩
  | seq x y ihx ihy =>
    intro σ a s E hw hc hv
    obtain ⟨h1, h2, h3⟩ := ihx σ a s E hw hc hv
    unfold mk
    dsimp only
    split
    · exact ⟨h1, h2, h3, trivial⟩
    · have e := (mk_same P F x σ a s).2
      obtain ⟨k1, k2, k3⟩ := ihy σ a (mk P F x σ a s).s E h1 (by rw [e]; exact h2.exists hc) (by rw [e, h2.visible hw hc, hv])
      exact ⟨k1, h2.trans k2, h3.grow k2 h1, k3⟩
  | text e => intro σ a s E hw _ _; unfold mk; exact at_ctxOk hw fun u => ⟨hw, .same rfl rfl, trivial⟩
  | elem name k ih =>
    intro σ a s E hw hc hv
    unfold mk
    refine at_ctxOk hw fun u => ?_
    obtain ⟨h1, h2, h3⟩ := ih σ (s.w.next + 1) { s with w := s.w.openElem s.cur name a, uses := u } E hw hc hv
    exact ⟨h1, h2, h3⟩
  | cond e k ih =>
    intro σ a s E hw hc hv
    unfold mk
    refine at_ctxOk hw fun u => ?_
    dsimp only
    split
    · obtain ⟨h1, h2, h3⟩ := ih σ s.w.next { s with w := s.w.add s.cur cm a, uses := u } E hw hc hv
      exact ⟨h1, h2, ⟨h2.exists hc, (h2.visible hw hc).trans hv⟩, h3⟩
    · exact ⟨hw, .same rfl rfl, ⟨hc, hv⟩, trivial⟩
  | comp g sc ats k ih =>
    intro σ a s E hw hc hv
    unfold mk
    split
    · obtain ⟨h1, h2, h3⟩ := inside_ctxOk (c := none) (sc := sc) (σ := props σ ats) (go := fun σ s => mk P F k σ a s) (s := { s with cur := g }) hw hc hv
        fun σ p E w c v => ih σ a { s with cur := g, p := p } E w c v
      exact ⟨h1, h2, h3⟩
    · exact ⟨hw, .same rfl rfl, trivial⟩
    · refine at_ctxOk hw fun u => ?_
      dsimp only
      split
      · exact ⟨hw, .same rfl rfl, trivial⟩
      · rename_i c _
        obtain ⟨h1, h2, h3⟩ := inside_ctxOk (c := some (crOf s.w s.cur g c)) (sc := sc) (σ := props σ ats) (go := fun σ s' => mk P F k σ (crOf s.w s.cur g c).stop s')
          (s := { s with cur := g, w := s.w.cross s.cur g c a, uses := u }) hw hc hv
          fun σ p E w c' v => ih σ _ { s with cur := g, w := s.w.cross s.cur g c a, uses := u, p := p } E w c' v
        exact ⟨h1, h2, h3⟩

/-- **Updates keep the contexts right**: what an if block creates later is created in its component context. -/
theorem upd_ctx (P : Answers) (F : Refuses) (i : Inst) : ∀ (s : St) (E : List (String × Val)), WF s.p → Held s.p E i → CtxOk s.p E (upd P F i s) := by
  induction i with
  | nil | text => intro s E hw _; exact ⟨hw, .same rfl rfl, trivial⟩
  | seq a b iha ihb =>
    intro s E hw h
    obtain ⟨h1, h2, h3⟩ := iha s E hw h.1
    unfold upd
    dsimp only
    split
    · exact ⟨h1, h2, h3, h.2.grow h2 hw⟩
    · obtain ⟨k1, k2, k3⟩ := ihb (upd P F a s).s E h1 (h.2.grow h2 hw)
      exact ⟨k1, h2.trans k2, h3.grow k2 h1, k3⟩
  | elem n m name k ih => intro s E hw h; obtain ⟨h1, h2, h3⟩ := ih s E hw h; exact ⟨h1, h2, h3⟩
  | cond m b x t σ ctx k ih =>
    intro s E hw h
    unfold upd
    dsimp only
    split
    · obtain ⟨h1, h2, h3⟩ := ih s E hw h.2
      exact ⟨h1, h2, ⟨h2.exists h.1.1, (h2.visible hw h.1.1).trans h.1.2⟩, h3⟩
    · split
      · obtain ⟨h1, h2, h3⟩ := mk_ctx P F t σ m { s with w := kill (trI k id) s.cur s.w, p := { s.p with ctx := ctx } } E (wf_same hw rfl rfl) h.1.1 h.1.2
        have h2 : Grow s.p _ := (Grow.same (p := s.p) rfl rfl).trans h2
        exact ⟨wf_same h1 rfl rfl, h2.trans (.same rfl rfl), ⟨h2.exists h.1.1, (h2.visible hw h.1.1).trans h.1.2⟩, h3.same h1 rfl rfl⟩
      · exact ⟨hw, .same rfl rfl, h.1, trivial⟩
  | comp c cx k ih =>
    intro s E hw h
    cases c with
    | none => obtain ⟨h1, h2, h3⟩ := ih s _ hw h.2; exact ⟨h1, h2, h.1, h3⟩
    | some c => obtain ⟨h1, h2, h3⟩ := ih { s with cur := c.guest } _ hw h.2; exact ⟨h1, h2, h.1, h3⟩

theorem reactL_maps : ∀ (l : List (RX × Option (List Nat))) (p : PS), (reactL l p).2.maps = p.maps ∧ (reactL l p).2.boxes = p.boxes
  | [], _ => ⟨rfl, rfl⟩
  | (x, seen) :: l, p => by
    unfold reactL
    dsimp only
    split
    · exact reactL_maps l p
    · exact reactL_maps l { p with out := _ }

theorem react_maps (i : Inst) : ∀ p : PS, (react i p).2.maps = p.maps ∧ (react i p).2.boxes = p.boxes := by
  induction i with
  | nil | text => intro p; exact ⟨rfl, rfl⟩
  | seq a b iha ihb => intro p; exact ⟨(ihb _).1.trans (iha p).1, (ihb _).2.trans (iha p).2⟩
  | elem n m name k ih => intro p; exact ih p
  | cond m b x t σ ctx k ih => intro p; exact ih p
  | comp c cx k ih => intro p; exact ⟨(reactL_maps _ _).1.trans (ih p).1, (reactL_maps _ _).2.trans (ih p).2⟩

theorem react_held (q : PS) (i : Inst) : ∀ (p : PS) (E : List (String × Val)), Held q E i → Held q E (react i p).1 := by
  induction i with
  | nil | text => intro p E _; trivial
  | seq a b iha ihb => intro p E h; exact ⟨iha p E h.1, ihb _ E h.2⟩
  | elem n m name k ih => intro p E h; exact ih p E h
  | cond m b x t σ ctx k ih => intro p E h; exact ⟨h.1, ih p E h.2⟩
  | comp c cx k ih => intro p E h; exact ⟨h.1, ih p _ h.2⟩

/-- The contexts of a root instance are right, in the state `s`, with the entries `E` around it. -/
def Seen (s : St) (R : Root) (E : List (String × Val)) : Prop := WF s.p ∧ Held s.p E R.i

theorem flush_seen {s : St} {R : Root} {E : List (String × Val)} (h : Seen s R E) :
    Seen (flush P F s R).1 (flush P F s R).2.1 E ∧ Grow s.p (flush P F s R).1.p := by
  unfold flush
  split
  · obtain ⟨h1, h2, h3⟩ := upd_ctx P F R.i { s with cur := R.r } E h.1 h.2
    dsimp only [under]
    split
    · exact ⟨⟨h1, h3⟩, h2⟩
    · have m := react_maps (upd P F R.i { s with cur := R.r }).i (upd P F R.i { s with cur := R.r }).s.p
      exact ⟨⟨wf_same h1 m.1 m.2, (react_held _ _ _ _ h3).grow (.same m.1 m.2) h1⟩, h2.trans (.same m.1 m.2)⟩
  · exact ⟨h, .same rfl rfl⟩

theorem op_seen {s : St} {R : Root} {E : List (String × Val)} (x : Op) (h : Seen s R E) :
    Seen (op P F s R x).1 (op P F s R x).2.1 E ∧ Grow s.p (op P F s R x).1.p := by
  have keep : ∀ p : PS, p.maps = s.p.maps → p.boxes = s.p.boxes → (WF p ∧ Held p E R.i) ∧ Grow s.p p := fun p h1 h2 =>
    ⟨⟨wf_same h.1 h1 h2, h.2.same h.1 h1 h2⟩, .same h1 h2⟩
  cases x with
  | read n => unfold op; dsimp only; split <;> exact keep _ rfl rfl
  | call n =>
    unfold op
    dsimp only
    split
    · exact keep _ rfl rfl
    · exact keep _ rfl rfl
    · exact keep _ rfl rfl
    · exact ⟨h, .same rfl rfl⟩
  | set kv => exact keep _ rfl rfl
  | on t ty => exact ⟨h, .same rfl rfl⟩
  | off t => exact ⟨h, .same rfl rfl⟩
  | flush => exact flush_seen h
  | destroy =>
    unfold op
    dsimp only
    split
    · exact ⟨h, .same rfl rfl⟩
    · exact ⟨h, .same rfl rfl⟩

theorem ops_seen {E : List (String × Val)} : ∀ (l : List Op) (s : St) (R : Root), Seen s R E →
    Seen (ops P F l s R).1 (ops P F l s R).2.1 E ∧ Grow s.p (ops P F l s R).1.p
  | [], _, _, h => ⟨h, .same rfl rfl⟩
  | x :: l, s, R, h => by
    have k := op_seen (P := P) (F := F) x h
    unfold ops
    rcases e : op P F s R x with ⟨s1, R1, _ | m⟩ <;> rw [e] at k
    · obtain ⟨k1, k2⟩ := ops_seen l s1 R1 k.1
      exact ⟨k1, k.2.trans k2⟩
    · exact k

/-- The entries that a root instance inherits: those of the `Map` of the `context` option, and without the option those of the component context
    that is current at the call of `mount`. -/
def inherited (s : St) (o : Opts) : List (String × Val) := match o.context with
  | some m => s.p.entries (some m)
  | none => s.p.visible s.p.ctx

/-- The component context that is current, if there is one, and the `Map` of the option exist. -/
structure Sound (s : St) (o : Opts) : Prop where
  wf : WF s.p
  ctx : Exists s.p s.p.ctx
  given : ∀ m, o.context = some m → m < s.p.maps.length

theorem mountW_seen {r : Rd} {C : Comp} {o : Opts} {s : St} (h : Sound s o) :
    Grow s.p (mountW P F r C o s).1.p ∧ WF (mountW P F r C o s).1.p ∧
      ∀ R, (mountW P F r C o s).2 = .ok R → Seen (mountW P F r C o s).1 R (inherited s o) := by
  have g : Grow s.p (rooted C o s.p) := ⟨⟨[], by simp [rooted]⟩, ⟨[o.context], rfl⟩⟩
  have w : WF (rooted C o s.p) := by
    intro i m hi
    dsimp only [rooted] at hi ⊢
    rcases Nat.lt_trichotomy i s.p.boxes.length with h' | h' | h'
    · rw [List.getElem?_append_left h'] at hi; exact h.wf i m hi
    · subst h'; simp at hi; exact h.given m hi
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  have c : Exists (rooted C o s.p) (rooted C o s.p).ctx := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [rooted]
    · exact g.exists h.ctx i hi
  have v : (rooted C o s.p).visible (rooted C o s.p).ctx = inherited s o := by
    unfold inherited
    cases e : o.context with
    | some m => exact visible_some (by simp [rooted, e])
    | none => exact (visible_none (by simp [rooted, e])).trans (g.visible h.wf h.ctx)
  have k : CtxOk (rooted C o s.p) (inherited s o)
      (create P F C o ((C.cells s.p.cells.length).map fun x => (x.1, .cell x.2)) { s with p := rooted C o s.p, cur := r }) := by
    unfold create
    split
    · exact mk_ctx P F _ _ _ { s with p := rooted C o s.p, cur := r } _ w c v
    · exact at_ctxOk (s := { s with p := rooted C o s.p, cur := r }) w fun u =>
        mk_ctx P F _ _ _ { s with p := rooted C o s.p, cur := r, w := (s.w.new r cm).app r o.target s.w.next, uses := u } _ w c v
  unfold mountW
  dsimp only [under]
  split
  · exact ⟨(g.trans k.grow).trans (.same rfl rfl), wf_same k.wf rfl rfl, fun R hR => by cases hR⟩
  · refine ⟨(g.trans k.grow).trans (.same rfl rfl), wf_same k.wf rfl rfl, fun R hR => ?_⟩
    cases hR
    exact ⟨wf_same k.wf rfl rfl, k.held.same k.wf rfl rfl⟩

end SvelteElements.Pkg22CustomRenderers09
