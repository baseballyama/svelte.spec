/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the invariant of a run.

  `Good p σ` says what every state of a run of the program `p` satisfies: the store and the recorded
  writes agree; every activation has the variables of its bindings; each component has one
  activation of its module scope, and each instance its own activations of the template and instance
  scopes; every function and snippet value has an environment whose activations are, scope by scope,
  the scope chain of the place of its code in the static model; and so has every recorded read.

  `Tri p σ x y Q` says that the computations `x` and `y` do the same from the state `σ`, and that the
  invariant holds afterwards, with the property `Q` of the result. The computations are those with
  and without generated names, so that one induction proves the invariant and that generated names are
  not observable (scope.hygiene, scope.hygiene-globals).

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Render
import SvelteStatic.Pkg03Scoping01Blocks

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore
open SvelteStatic.Pkg03Scoping01 (InTemplate Opens rootScoped)

/-! ## Well-formed environments and values -/

/-- The value that the recorded events, the last one first, wrote last to a cell. -/
def lastWrite : List Event → Loc → Option Value
  | [], _ => none
  | .write l v :: t, l' => if l = l' then some v else lastWrite t l'
  | .read .. :: t, l' | .global .. :: t, l' => lastWrite t l'

/-- Every binding of an activation has a cell, which is the variable of this binding in the instance
    of the activation. -/
def ActOk (σ : St) (a : Act) : Prop :=
  a.cells.length = a.frame.bindings.length ∧
  ∀ x ∈ a.slots, ∃ c, σ.heap[x.2]? = some c ∧ c.var.m = a.key.comp ∧ c.var.inst = a.inst ∧
    c.var.name = x.1.name ∧ c.var.span = x.1.span

/-- A chain of activations of the component `m`: it ends with the activation of the module scope;
    for the instance `i`, the activation of its instance scope comes before; before that comes the
    activation of its template scope, or, for the instance script, the snippets of it that the script
    sees; and the activations of the other scopes of the template belong to the instance too. -/
def ChainOk (p : Program) (σ : St) (m : Nat) (inst : Option Nat) (ch : List Act) : Prop :=
  ∃ mod, σ.mods[m]? = some mod ∧
    match inst with
    | none => ch = [mod]
    | some i => ∃ x pre r, σ.insts[i]? = some x ∧ x.m = m ∧ ch = pre ++ [r, x.script, mod] ∧
        (r = x.root ∨ pre = [] ∧ ∃ u, p[m]? = some u ∧ r = snippetView u.comp x.root) ∧
        ∀ a ∈ pre, ActOk σ a ∧ a.inst = some i ∧ a.key.comp = m

/-- A site: the fragment occurs in the component with the scope chain of the activations. -/
def SiteOk (p : Program) (σ : St) (s : Site) : Prop :=
  ∃ u, p[s.m]? = some u ∧ (∃ o ∈ occs u.st u.comp, o.js = s.js ∧ o.env = frames s.chain) ∧
    ChainOk p σ s.m s.inst s.chain

/-- The names occur in the code of the site. -/
def NamesOk (p : Program) (s : Site) (ns : List String) : Prop :=
  ∀ u, p[s.m]? = some u → ∀ n ∈ ns, n ∈ u.codes.names s.js

/-- An environment: its site, and the variables of functions of the fragment. -/
def EnvOk (p : Program) (σ : St) (env : REnv) : Prop :=
  SiteOk p σ env.site ∧ NamesOk p env.site (env.locals.map (·.1)) ∧
    ∀ x ∈ env.locals, ∃ c, σ.heap[x.2]? = some c

/-- A fragment of the template of the component `u` in the scope chain of its activations; `ns` are
    some of its nodes. -/
def FragOk (p : Program) (σ : St) (u : CompUnit) (ctx : Ctx) (ns : List Node) : Prop :=
  p[ctx.m]? = some u ∧ ChainOk p σ ctx.m ctx.inst ctx.chain ∧
    ∃ all, InTemplate u.st u.comp ⟨frames ctx.chain, all⟩ ∧ ∀ n ∈ ns, n ∈ all

/-- A value: the environments of functions and snippets are well-formed. -/
def VOk (p : Program) (σ : St) : Value → Prop
  | .clo env ps b => EnvOk p σ env ∧ NamesOk p env.site (ps ++ b.names)
  | .snip ctx b => ∃ u ns, FragOk p σ u ctx ns ∧ Node.snippetBlock b ∈ ns
  | _ => True

/-- A recorded event, after the events `t`: a read found the variable of the name in the scope chain
    of its place, and the value that was written last; a global reference found no variable. -/
def EvOk (p : Program) (σ : St) (t : List Event) : Event → Prop
  | .read s n l v => SiteOk p σ s ∧ NamesOk p s [n] ∧ chainLook noGen s.chain n = .cell l ∧
      lastWrite t l = some v
  | .global s n _ => SiteOk p σ s ∧ NamesOk p s [n] ∧ chainLook noGen s.chain n = .unresolved
  | .write .. => True

/-- Every recorded event is well-formed. -/
def TraceOk (p : Program) (σ : St) : List Event → Prop
  | [] => True
  | e :: t => EvOk p σ t e ∧ TraceOk p σ t

/-- The activation of the module scope of a component. -/
structure ModOk (p : Program) (σ : St) (m : Nat) (a : Act) : Prop where
  act : ActOk σ a
  key : a.key = .module m
  inst : a.inst = none
  frame : ∃ u, p[m]? = some u ∧ a.frame = moduleFrame u.comp

/-- An instance: the activations of its template scope and of its instance scope. -/
structure InstOk (p : Program) (σ : St) (i : Nat) (x : Instance) : Prop where
  root : ActOk σ x.root
  script : ActOk σ x.script
  rootKey : x.root.key = .root x.m
  scriptKey : x.script.key = .instance x.m
  rootInst : x.root.inst = some i
  scriptInst : x.script.inst = some i
  frame : ∃ u, p[x.m]? = some u ∧ x.root.frame = rootFrame u.st u.comp ∧
    x.script.frame = instanceFrame u.st u.comp

/-- The invariant of a run. -/
structure Good (p : Program) (σ : St) : Prop where
  heap : ∀ (l : Loc) (c : Cell) (v : Value), σ.heap[l]? = some c → c.val = some v → VOk p σ v
  globals : ∀ x ∈ σ.globals, VOk p σ x.2
  writes : ∀ l, (σ.heap[l]?).bind (·.val) = lastWrite σ.trace l
  acts : ∀ a ∈ σ.acts, ActOk σ a
  apart : (σ.acts.flatMap (·.cells)).Nodup
  mods : ∀ (m : Nat) (a : Act), σ.mods[m]? = some a → ModOk p σ m a
  insts : ∀ (i : Nat) (x : Instance), σ.insts[i]? = some x → InstOk p σ i x
  handlers : ∀ s ∈ σ.handlers, SiteOk p σ s
  trace : TraceOk p σ σ.trace

/-- The state `σ'` comes after `σ`: variables, activations, modules and instances stay. -/
structure Ext (σ σ' : St) : Prop where
  heap : ∀ (l : Loc) (c : Cell), σ.heap[l]? = some c → ∃ c', σ'.heap[l]? = some c' ∧ c'.var = c.var
  mods : ∀ (m : Nat) (a : Act), σ.mods[m]? = some a → σ'.mods[m]? = some a
  insts : ∀ (i : Nat) (x : Instance), σ.insts[i]? = some x → σ'.insts[i]? = some x

theorem Ext.refl (σ : St) : Ext σ σ := ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩

theorem Ext.trans {σ₁ σ₂ σ₃ : St} (h : Ext σ₁ σ₂) (h' : Ext σ₂ σ₃) : Ext σ₁ σ₃ where
  heap l c hc := by
    obtain ⟨c', h1, h2⟩ := h.heap l c hc
    obtain ⟨c'', h3, h4⟩ := h'.heap l c' h1
    exact ⟨c'', h3, h4.trans h2⟩
  mods m a hm := h'.mods m a (h.mods m a hm)
  insts i x hx := h'.insts i x (h.insts i x hx)

section
variable {p : Program} {σ σ' : St}

theorem ActOk.mono {a : Act} (h : ActOk σ a) (e : Ext σ σ') : ActOk σ' a := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨c, h1, h2⟩ := h.2 x hx
  obtain ⟨c', h3, h4⟩ := e.heap _ _ h1
  exact ⟨c', h3, by rw [h4]; exact h2⟩

theorem ChainOk.mono {m : Nat} {inst : Option Nat} {ch : List Act} (h : ChainOk p σ m inst ch)
    (e : Ext σ σ') : ChainOk p σ' m inst ch := by
  obtain ⟨mod, h1, h2⟩ := h
  refine ⟨mod, e.mods _ _ h1, ?_⟩
  cases inst with
  | none => exact h2
  | some i =>
    obtain ⟨x, pre, r, h3, h4, h5, h7, h6⟩ := h2
    exact ⟨x, pre, r, e.insts _ _ h3, h4, h5, h7, fun a ha => ⟨(h6 a ha).1.mono e, (h6 a ha).2⟩⟩

theorem SiteOk.mono {s : Site} (h : SiteOk p σ s) (e : Ext σ σ') : SiteOk p σ' s := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, h2, h3.mono e⟩

theorem EnvOk.mono {env : REnv} (h : EnvOk p σ env) (e : Ext σ σ') : EnvOk p σ' env := by
  refine ⟨h.1.mono e, h.2.1, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := h.2.2 x hx
  obtain ⟨c', hc', _⟩ := e.heap _ _ hc
  exact ⟨c', hc'⟩

theorem FragOk.mono {u : CompUnit} {ctx : Ctx} {ns : List Node} (h : FragOk p σ u ctx ns)
    (e : Ext σ σ') : FragOk p σ' u ctx ns := ⟨h.1, h.2.1.mono e, h.2.2⟩

theorem VOk.mono {v : Value} (h : VOk p σ v) (e : Ext σ σ') : VOk p σ' v := by
  cases v with
  | clo env ps b => exact ⟨h.1.mono e, h.2⟩
  | snip ctx b =>
    obtain ⟨u, ns, h1, h2⟩ := h
    exact ⟨u, ns, h1.mono e, h2⟩
  | _ => trivial

theorem EvOk.mono {t : List Event} {ev : Event} (h : EvOk p σ t ev) (e : Ext σ σ') :
    EvOk p σ' t ev := by
  cases ev with
  | read s n l v => exact ⟨h.1.mono e, h.2⟩
  | global s n v => exact ⟨h.1.mono e, h.2⟩
  | write => trivial

theorem TraceOk.mono {t : List Event} (h : TraceOk p σ t) (e : Ext σ σ') : TraceOk p σ' t := by
  induction t with
  | nil => trivial
  | cons ev t ih => exact ⟨h.1.mono e, ih h.2⟩

theorem ModOk.mono {m : Nat} {a : Act} (h : ModOk p σ m a) (e : Ext σ σ') : ModOk p σ' m a :=
  ⟨h.act.mono e, h.key, h.inst, h.frame⟩

theorem InstOk.mono {i : Nat} {x : Instance} (h : InstOk p σ i x) (e : Ext σ σ') : InstOk p σ' i x :=
  ⟨h.root.mono e, h.script.mono e, h.rootKey, h.scriptKey, h.rootInst, h.scriptInst, h.frame⟩

/-- The slot of an activation at a position. -/
theorem slots_get {a : Act} {x : Binding × Loc} (h : x ∈ a.slots) :
    ∃ k : Nat, a.frame.bindings[k]? = some x.1 ∧ a.cells[k]? = some x.2 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  exact ⟨k, (List.getElem?_zip_eq_some.mp hk)⟩

/-- A snippet of the root fragment that the instance script sees is the variable of the template scope. -/
theorem view_cell {u : CompUnit} {r : Act} (hr : ActOk σ r) (hf : r.frame = rootFrame u.st u.comp) :
    ∀ b ∈ (topSnippetFrame u.comp).bindings, ∃ l x, r.cellAt (Binding.ident b) = some l ∧ (x, l) ∈ r.slots ∧
      x.name = b.name ∧ x.span = b.span := by
  intro b hb
  simp only [topSnippetFrame, List.mem_filterMap] at hb
  obtain ⟨n, hn, hb⟩ := hb
  cases n with
  | snippetBlock s =>
    simp only at hb
    split at hb
    · cases hb
    · cases hb
      have h1 : ({ name := s.name.name, span := s.name.span, form := .snippet, scope := .template } : Binding) ∈
          r.frame.bindings := by
        rw [hf]
        simp only [rootFrame, plainFrame, fragDecls, List.nil_append]
        exact List.mem_flatMap.mpr ⟨_, hn, List.mem_singleton.mpr rfl⟩
      obtain ⟨k, hk1, hk2⟩ := List.getElem_of_mem h1
      have hk3 : k < r.cells.length := by rw [hr.1]; exact hk1
      have h2 : (r.frame.bindings[k], r.cells[k]) ∈ r.slots :=
        List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk3⟩⟩
      cases hc : r.slots.find? (fun x => x.1.name == s.name.name && x.1.span == s.name.span) with
      | none =>
        have := List.find?_eq_none.mp hc _ h2
        rw [hk2] at this
        simp at this
      | some y =>
        have h3 := List.find?_some hc
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        exact ⟨y.2, y.1, by simp only [Act.cellAt, Binding.ident, hc, Option.map_some], List.mem_of_find?_eq_some hc, h3.1, h3.2⟩
  | _ => cases hb

theorem view_act {u : CompUnit} {r : Act} (hr : ActOk σ r) (hf : r.frame = rootFrame u.st u.comp) :
    ActOk σ (snippetView u.comp r) := by
  refine ⟨by simp [snippetView], fun x hx => ?_⟩
  obtain ⟨k, h1, h2⟩ := slots_get hx
  simp only [snippetView, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
  obtain ⟨b, h3, h4⟩ := h2
  rw [h1] at h3; cases h3
  obtain ⟨l, y, h5, h6, h7, h8⟩ := view_cell hr hf x.1 (List.mem_of_getElem? h1)
  rw [h5] at h4
  simp only [Option.getD_some] at h4
  obtain ⟨c, hc, h9, h10, h11, h12⟩ := hr.2 _ h6
  exact ⟨c, by rw [← h4]; exact hc, h9, h10, h11.trans h7, h12.trans h8⟩

/-- Each activation of a chain, with its instance: that of the chain, or none for the module scope. -/
theorem ChainOk.mem (g : Good p σ) {m : Nat} {inst : Option Nat} {ch : List Act}
    (h : ChainOk p σ m inst ch) : ∀ a ∈ ch, ActOk σ a ∧ a.key.comp = m ∧
      (a.inst = inst ∨ a.inst = none ∧ σ.mods[m]? = some a) := by
  obtain ⟨mod, h1, h2⟩ := h
  have hm := g.mods _ _ h1
  have hmod : ActOk σ mod ∧ mod.key.comp = m ∧ (mod.inst = inst ∨ mod.inst = none ∧ σ.mods[m]? = some mod) :=
    ⟨hm.act, by rw [hm.key]; rfl, .inr ⟨hm.inst, h1⟩⟩
  cases inst with
  | none => subst h2; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hmod
  | some i =>
    obtain ⟨x, pre, r, h3, h4, rfl, h7, h6⟩ := h2
    have hx := g.insts _ _ h3
    intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl | rfl
    · exact ⟨(h6 a ha).1, (h6 a ha).2.2, .inl (h6 a ha).2.1⟩
    · rcases h7 with rfl | ⟨_, u, hu, rfl⟩
      · exact ⟨hx.root, by rw [hx.rootKey]; exact h4, .inl hx.rootInst⟩
      · obtain ⟨u', h1, h2, _⟩ := hx.frame
        rw [h4, hu] at h1; cases h1
        exact ⟨view_act hx.root h2, by simp only [snippetView]; rw [hx.rootKey]; exact h4, .inl hx.rootInst⟩
    · exact ⟨hx.script, by rw [hx.scriptKey]; exact h4, .inl hx.scriptInst⟩
    · exact hmod

end

/-! ## Two computations that do the same and keep the invariant -/

/-- From the state `σ` the computations `x` and `y` have the same result and the same state, which
    satisfies the invariant and comes after `σ`; a value of the result satisfies `Q`. -/
def Tri (p : Program) (σ : St) {α : Type} (x y : M α) (Q : α → St → Prop) : Prop :=
  x σ = y σ ∧ Good p (x σ).2 ∧ Ext σ (x σ).2 ∧ ∀ a, (x σ).1 = .ok a → Q a (x σ).2

/-- No property of the result. -/
abbrev Any {α : Type} : α → St → Prop := fun _ _ => True

section
variable {p : Program} {σ : St} {α β : Type}

theorem Tri.weaken {x y : M α} {Q R : α → St → Prop} (h : Tri p σ x y Q)
    (hr : ∀ a σ', Good p σ' → Ext σ σ' → Q a σ' → R a σ') : Tri p σ x y R :=
  ⟨h.1, h.2.1, h.2.2.1, fun a ha => hr a _ h.2.1 h.2.2.1 (h.2.2.2 a ha)⟩

theorem Tri.pure (g : Good p σ) {a : α} {Q : α → St → Prop} (h : Q a σ) :
    Tri p σ (M.pure a) (M.pure a) Q :=
  ⟨rfl, g, .refl _, fun b hb => by cases hb; exact h⟩

theorem Tri.fail (g : Good p σ) {e : Err} {Q : α → St → Prop} :
    Tri p σ (fail e) (fail e) Q :=
  ⟨rfl, g, .refl _, fun b hb => by cases hb⟩

theorem Tri.bind {x y : M α} {f h : α → M β} {Q : α → St → Prop} {R : β → St → Prop}
    (hx : Tri p σ x y Q)
    (hf : ∀ a σ', Good p σ' → Ext σ σ' → Q a σ' → Tri p σ' (f a) (h a) R) :
    Tri p σ (M.bind x f) (M.bind y h) R := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold Tri M.bind
  rw [← h1]
  cases hr : x σ with
  | mk r σ' =>
    rw [hr] at h2 h3 h4
    cases r with
    | err e => exact ⟨rfl, h2, h3, fun b hb => by cases hb⟩
    | ok a =>
      obtain ⟨k1, k2, k3, k4⟩ := hf a σ' h2 h3 (h4 a rfl)
      exact ⟨k1, k2, h3.trans k3, k4⟩

theorem Tri.get {f h : St → M β} {R : β → St → Prop} (hf : Tri p σ (f σ) (h σ) R) :
    Tri p σ (M.bind get f) (M.bind get h) R := hf

theorem Tri.orFail (g : Good p σ) {e : Err} {o : Option α} {Q : α → St → Prop}
    (h : ∀ a, o = some a → Q a σ) : Tri p σ (orFail e o) (orFail e o) Q := by
  cases o with
  | none => exact .fail g
  | some a => exact .pure g (h a rfl)

theorem Tri.forEach {f h : α → M Unit} : ∀ {l : List α} {σ : St}, Good p σ →
    (∀ a ∈ l, ∀ σ', Good p σ' → Ext σ σ' → Tri p σ' (f a) (h a) Any) →
    Tri p σ (forEach l f) (forEach l h) Any
  | [], _, g, _ => .pure g trivial
  | a :: _, σ, g, hf =>
    .bind (hf a List.mem_cons_self σ g (.refl _)) fun _ _ g' e _ =>
      Tri.forEach g' fun b hb σ' g'' e' => hf b (List.mem_cons_of_mem _ hb) σ' g'' (e.trans e')

theorem Tri.ite {c : Prop} [Decidable c] {x y x' y' : M α} {Q : α → St → Prop}
    (h1 : c → Tri p σ x y Q) (h2 : ¬c → Tri p σ x' y' Q) :
    Tri p σ (if c then x else x') (if c then y else y') Q := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right h]; exact h2 h

/-! ## The operations on the state -/

/-- The invariant after a change that leaves the store and the recorded events as they are. -/
theorem Good.rest (g : Good p σ) {σ' : St} (hh : σ'.heap = σ.heap) (ht : σ'.trace = σ.trace)
    (e : Ext σ σ') (h1 : ∀ x ∈ σ'.globals, VOk p σ' x.2) (h2 : ∀ a ∈ σ'.acts, ActOk σ' a)
    (h2' : (σ'.acts.flatMap (·.cells)).Nodup)
    (h3 : ∀ (m : Nat) (a : Act), σ'.mods[m]? = some a → ModOk p σ' m a)
    (h4 : ∀ (i : Nat) (x : Instance), σ'.insts[i]? = some x → InstOk p σ' i x)
    (h5 : ∀ s ∈ σ'.handlers, SiteOk p σ' s) : Good p σ' where
  heap l c v hc hv := by rw [hh] at hc; exact (g.heap l c v hc hv).mono e
  globals := h1
  writes l := by rw [hh, ht]; exact g.writes l
  acts := h2
  apart := h2'
  mods := h3
  insts := h4
  handlers := h5
  trace := by rw [ht]; exact g.trace.mono e

theorem tri_cellVal (g : Good p σ) (l : Loc) :
    Tri p σ (cellVal l) (cellVal l)
      (fun v σ' => σ' = σ ∧ VOk p σ v ∧ lastWrite σ.trace l = some v) := by
  have hw := g.writes l
  unfold Tri cellVal
  cases h : (σ.heap[l]?).bind (·.val) with
  | none => exact ⟨rfl, g, .refl _, fun a ha => by cases ha⟩
  | some v =>
    refine ⟨rfl, g, .refl _, fun a ha => ?_⟩
    cases ha
    obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨rfl, g.heap l c v h1 h2, by rw [← hw, h]⟩

theorem tri_put (g : Good p σ) {l : Loc} {v : Value} {c : Cell} (hc : σ.heap[l]? = some c)
    (hv : VOk p σ v) : Tri p σ (put l v) (put l v) Any := by
  have hget : ∀ l', (σ.heap.modify l (fun c => { c with val := some v }))[l']? =
      if l = l' then some { c with val := some v } else σ.heap[l']? := by
    intro l'
    rw [List.getElem?_modify]
    split
    · rename_i h; subst h; simp [hc]
    · simp
  have e : Ext σ (put l v σ).2 := by
    refine ⟨fun l' c' h => ?_, fun _ _ h => h, fun _ _ h => h⟩
    simp only [put, hget]
    split
    · rename_i h'; subst h'; rw [hc] at h; cases h; exact ⟨_, rfl, rfl⟩
    · exact ⟨c', h, rfl⟩
  refine ⟨rfl, ?_, e, fun _ _ => trivial⟩
  exact {
    heap := fun l' c' v' h h' => by
      simp only [put, hget] at h
      split at h
      · cases h; cases h'; exact hv.mono e
      · exact (g.heap l' c' v' h h').mono e
    globals := fun x hx => (g.globals x hx).mono e
    writes := fun l' => by
      simp only [put, hget, lastWrite]
      split
      · rfl
      · exact g.writes l'
    acts := fun a ha => (g.acts a ha).mono e
    apart := g.apart
    mods := fun m a h => (g.mods m a h).mono e
    insts := fun i x h => (g.insts i x h).mono e
    handlers := fun s h => (g.handlers s h).mono e
    trace := ⟨trivial, g.trace.mono e⟩ }

theorem tri_record (g : Good p σ) {ev : Event} (hw : ∀ l v, ev ≠ .write l v)
    (h : EvOk p σ σ.trace ev) : Tri p σ (record ev) (record ev) Any := by
  have e : Ext σ (record ev σ).2 := ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨rfl, ?_, e, fun _ _ => trivial⟩
  exact {
    heap := fun l' c' v' h h' => (g.heap l' c' v' h h').mono e
    globals := fun x hx => (g.globals x hx).mono e
    writes := fun l' => by
      have := g.writes l'
      cases ev with
      | write l v => exact (hw l v rfl).elim
      | read | global => simpa only [record, lastWrite] using this
    acts := fun a ha => (g.acts a ha).mono e
    apart := g.apart
    mods := fun m a h => (g.mods m a h).mono e
    insts := fun i x h => (g.insts i x h).mono e
    handlers := fun s h => (g.handlers s h).mono e
    trace := ⟨h.mono e, g.trace.mono e⟩ }

theorem tri_out (g : Good p σ) (o : List Value) {α : Type} (r : Res α) {Q : α → St → Prop}
    (hq : ∀ a, r = .ok a → Q a { σ with out := o }) :
    Tri p σ (fun σ => (r, { σ with out := o })) (fun σ => (r, { σ with out := o })) Q := by
  have e : Ext σ { σ with out := o } := ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rfl, g.rest rfl rfl e (fun x hx => (g.globals x hx).mono e) (fun a ha => (g.acts a ha).mono e)
    g.apart (fun m a h => (g.mods m a h).mono e) (fun i x h => (g.insts i x h).mono e)
    (fun s h => (g.handlers s h).mono e), e, hq⟩

theorem tri_say (g : Good p σ) (v : Value) : Tri p σ (say v) (say v) Any :=
  tri_out g (σ.out ++ [v]) (.ok ()) fun _ _ => trivial

theorem tri_attempt {x y : M α} {Q : α → St → Prop} {a : α} (h : Tri p σ x y Q)
    (hq : ∀ σ', Q a σ') : Tri p σ (attempt a x) (attempt a y) Q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Tri attempt
  rw [← h1]
  cases hr : x σ with
  | mk r σ' =>
    rw [hr] at h2 h3 h4
    cases r with
    | ok b => exact ⟨rfl, h2, h3, h4⟩
    | err er =>
      cases er with
      | js n =>
        obtain ⟨_, k2, k3, _⟩ := tri_out (Q := Any) h2 (σ'.out ++ [.lit (.str n)]) (.ok a) fun _ _ => trivial
        exact ⟨rfl, k2, h3.trans k3, fun b hb => by cases hb; exact hq _⟩
      | _ => exact ⟨rfl, h2, h3, fun b hb => by cases hb⟩

theorem tri_setGlobal (g : Good p σ) {n : String} {v : Value} (hv : VOk p σ v) :
    Good p { σ with globals := (n, v) :: σ.globals } ∧
      Ext σ { σ with globals := (n, v) :: σ.globals } := by
  have e : Ext σ { σ with globals := (n, v) :: σ.globals } :=
    ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨g.rest rfl rfl e ?_ (fun a ha => (g.acts a ha).mono e)
    g.apart (fun m a h => (g.mods m a h).mono e) (fun i x h => (g.insts i x h).mono e)
    (fun s h => (g.handlers s h).mono e), e⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hv.mono e
  · exact (g.globals x hx).mono e

theorem tri_handlers (g : Good p σ) (hs : List Site) (h : ∀ s ∈ hs, SiteOk p σ s) :
    Tri p σ (fun σ => (.ok (), { σ with handlers := hs })) (fun σ => (.ok (), { σ with handlers := hs }))
      Any := by
  have e : Ext σ { σ with handlers := hs } := ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rfl, g.rest rfl rfl e (fun x hx => (g.globals x hx).mono e) (fun a ha => (g.acts a ha).mono e)
    g.apart (fun m a h => (g.mods m a h).mono e) (fun i x h => (g.insts i x h).mono e)
    (fun s hs => (h s hs).mono e), e, fun _ _ => trivial⟩

theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- New cells: the variables of the identifiers, in order. -/
theorem tri_newCells (g : Good p σ) (m : Nat) (inst : Option Nat) (ids : List Ident) :
    Tri p σ (newCells m inst ids) (newCells m inst ids) (fun ls σ' =>
      σ'.acts = σ.acts ∧ σ'.mods = σ.mods ∧ σ'.insts = σ.insts ∧
      ls = List.range' σ.heap.length ids.length ∧
      ∀ (k : Nat) (i : Ident), ids[k]? = some i → ∃ c, σ'.heap[σ.heap.length + k]? = some c ∧
        c.var.m = m ∧ c.var.inst = inst ∧ c.var.name = i.name ∧ c.var.span = i.span) := by
  have hold : ∀ (l : Loc) (c : Cell), σ.heap[l]? = some c → (newCells m inst ids σ).2.heap[l]? = some c := by
    intro l c h
    simp only [newCells]
    rw [List.getElem?_append_left (lt_of_getElem? h)]
    exact h
  have hnew : ∀ (l : Loc) (c : Cell), (newCells m inst ids σ).2.heap[l]? = some c → σ.heap[l]? = some c ∨ c.val = none := by
    intro l c h
    simp only [newCells] at h
    rcases Nat.lt_or_ge l σ.heap.length with hl | hl
    · rw [List.getElem?_append_left hl] at h; exact .inl h
    · rw [List.getElem?_append_right hl] at h
      right
      have := List.mem_of_getElem? h
      simp only [newVars, List.mem_map] at this
      obtain ⟨x, _, rfl⟩ := this
      rfl
  have e : Ext σ (newCells m inst ids σ).2 :=
    ⟨fun l c h => ⟨c, hold l c h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  refine ⟨rfl, ?_, e, ?_⟩
  · exact {
      heap := fun l c v hc hv => by
        rcases hnew l c hc with h | h
        · exact (g.heap l c v h hv).mono e
        · rw [h] at hv; cases hv
      globals := fun x hx => (g.globals x hx).mono e
      writes := fun l => by
        rw [show (newCells m inst ids σ).2.trace = σ.trace from rfl, ← g.writes l]
        cases h : (newCells m inst ids σ).2.heap[l]? with
        | none =>
          cases h' : σ.heap[l]? with
          | none => rfl
          | some c => rw [hold l c h'] at h; cases h
        | some c =>
          rcases hnew l c h with h' | h'
          · rw [h']
          · cases h'' : σ.heap[l]? with
            | none => exact h'
            | some c' => rw [hold l c' h''] at h; cases h; rfl
      acts := fun a ha => (g.acts a ha).mono e
      apart := g.apart
      mods := fun m a h => (g.mods m a h).mono e
      insts := fun i x h => (g.insts i x h).mono e
      handlers := fun s h => (g.handlers s h).mono e
      trace := g.trace.mono e }
  · intro ls hls
    cases hls
    refine ⟨rfl, rfl, rfl, rfl, fun k i hk => ?_⟩
    simp only [newCells]
    rw [List.getElem?_append_right (by omega)]
    refine ⟨⟨⟨m, inst, σ.serial, k, i.name, i.span⟩, none⟩, ?_, rfl, rfl, rfl, rfl⟩
    simp only [newVars, List.getElem?_map, List.getElem?_zipIdx, Nat.add_sub_cancel_left, hk]
    simp

/-- A new activation has new variables, of the instance, for its bindings (scope.per-instance). -/
theorem tri_activate (g : Good p σ) (key : ScopeKey) (inst : Option Nat) (fr : Frame) :
    Tri p σ (activate key inst fr) (activate key inst fr) (fun a σ' =>
      ActOk σ' a ∧ a.key = key ∧ a.inst = inst ∧ a.frame = fr ∧ σ'.mods = σ.mods ∧
      σ'.insts = σ.insts ∧ σ'.acts = σ.acts ++ [a] ∧ ∀ l ∈ a.cells, σ.heap[l]? = none) := by
  refine .bind (tri_newCells g key.comp inst _) fun ls σ₁ g₁ e₁ h₁ => ?_
  obtain ⟨ha, hm, hi, rfl, hc⟩ := h₁
  have hact : ActOk σ₁ ⟨key, inst, fr, List.range' σ.heap.length (fr.bindings.map Binding.ident).length⟩ := by
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨k, h1, h2⟩ := slots_get hx
    simp only at h1 h2
    obtain ⟨c, h3, h4⟩ := hc k (Binding.ident x.1) (by simp [h1])
    have : x.2 = σ.heap.length + k := by
      rw [List.getElem?_range'] at h2
      · simpa using h2.symm
      · have := lt_of_getElem? h2; simpa using this
    exact ⟨c, by rw [this]; exact h3, h4⟩
  have e : Ext σ₁ { σ₁ with acts := σ₁.acts ++ [⟨key, inst, fr, List.range' σ.heap.length (fr.bindings.map Binding.ident).length⟩] } :=
    ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
  have hnew : ∀ l ∈ List.range' σ.heap.length (fr.bindings.map Binding.ident).length, σ.heap[l]? = none := by
    intro l hl
    rw [List.mem_range'] at hl
    obtain ⟨k, _, rfl⟩ := hl
    exact List.getElem?_eq_none (by omega)
  refine ⟨rfl, g₁.rest rfl rfl e (fun x hx => (g₁.globals x hx).mono e) ?_ ?_
    (fun m a h => (g₁.mods m a h).mono e) (fun i x h => (g₁.insts i x h).mono e)
    (fun s h => (g₁.handlers s h).mono e), e, ?_⟩
  · intro a h
    rcases List.mem_append.mp h with h | h
    · exact (g₁.acts a h).mono e
    · rw [List.mem_singleton] at h; subst h; exact hact.mono e
  · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨g₁.apart, List.nodup_range', ?_⟩
    rintro l hl _ hl' rfl
    obtain ⟨a, h1, h2⟩ := List.mem_flatMap.mp hl
    rw [ha] at h1
    have hk := hnew l hl'
    obtain ⟨k, hk1, hk2⟩ := List.getElem_of_mem h2
    have hlen := (g.acts a h1).1
    obtain ⟨c, h3, _⟩ := (g.acts a h1).2 (a.frame.bindings[k]'(by omega), l) (by
      refine List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨?_, ?_⟩⟩
      · exact List.getElem?_eq_getElem _
      · rw [List.getElem?_eq_getElem hk1, hk2])
    rw [hk] at h3; cases h3
  · intro a h
    cases h
    exact ⟨hact.mono e, rfl, rfl, rfl, hm, hi, by rw [← ha], hnew⟩

end

end SvelteStatic.Pkg03Scoping07
