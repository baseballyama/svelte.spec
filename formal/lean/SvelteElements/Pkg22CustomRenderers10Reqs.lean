/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the requirements.

  A program is the source of a component element (`Src`). It is mounted with any renderer into any target, before any anchor or without one, and a caller does
  any operations: calls of exported functions, flushes and `unmount`.

  * `program_as_dom`: everything that a program does except with nodes is what the same program does in the DOM when all of its components are DOM
    components (renderer.construct.bind-component, renderer.construct.legacy, renderer.construct.effects);
  * `bound_prop`, `function_prop`, `bound_assign`, `bind_this_effect`, `bind_this_set`, `bind_this_null`: what a component binding is (renderer.construct.bind-component);
  * `program_rendered`: the nodes that show it belong to the renderers and are current (renderer.construct.legacy);
  * `use_attach`: actions and attachments get the element that the renderer created (renderer.construct.use-attach);
  * `effects_run`: after a flush all effects have run (renderer.construct.effects);
  * `slot_content`, `slot_crossing`: the renderer of slot content (renderer.snippet.slots).
-/
import SvelteElements.Pkg22CustomRenderers10Elems

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn crOf cm kill At)

set_option autoImplicit false

variable {P P' : Conns}

/-! ## The same program in the DOM -/

/-- The same program with DOM components only. -/
def Src.dom : Src → Src
  | .seq a b => .seq a.dom b.dom
  | .elem name ats us k => .elem name ats us k.dom
  | .cond e k => .cond e k.dom
  | .comp _ ps sc ats this content k => .comp .dom ps sc ats this content.dom k.dom
  | .slot name ps fallback => .slot name ps fallback.dom
  | .fill name lets k => .fill name lets k.dom
  | s => s

def Fill.dom (c : Fill) : Fill := { c with g := .dom, t := strip c.t }

theorem elab_dom (s : Src) : ∀ (g : Rd) (E : Fills),
    elab' s.dom .dom (fun n => (E n).map Fill.dom) = (strip (elab' s g E).1, fun n => ((elab' s g E).2 n).map Fill.dom) := by
  induction s with
  | nil | text => intro g E; rfl
  | seq a b iha ihb =>
    intro g E
    simp only [Src.dom, elab', iha g E, ihb g E, strip]
    refine congrArg _ (funext fun n => ?_)
    cases (elab' a g E).2 n <;> rfl
  | elem name ats us k ih => intro g E; simp only [Src.dom, elab', ih g E, strip]; rfl
  | cond e k ih => intro g E; simp only [Src.dom, elab', ih g E, strip]; rfl
  | comp g' ps sc ats this content k ihc ihk => intro g E; simp only [Src.dom, elab', ihc g E, ihk g', strip]; rfl
  | slot name ps k ih =>
    intro g E
    simp only [Src.dom, elab', ih g E]
    cases E name <;> rfl
  | fill name lets k ih =>
    intro g E
    simp only [Src.dom, elab', ih g E, strip]
    refine congrArg _ (funext fun n => ?_)
    split <;> rfl

theorem dom_tpl (s : Src) : s.dom.tpl = strip s.tpl := by
  have := elab_dom s .dom fun _ => none
  exact congrArg Prod.fst this

theorem strip_linked (t : Tpl) : Linked .dom (strip t) := by
  induction t with
  | nil | text => trivial
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | elem name ats us k ih => exact ih
  | cond e k ih => exact ih
  | comp g f k ih => exact ⟨by simp [(place_inPlace_iff Rd.dom Rd.dom).mpr rfl], ih⟩

/-- A mount and operations of a caller. The third result says whether the bound `N` was enough for all calls and flushes. -/
def life (P : Conns) (N : Nat) (r : Rd) (t : Tpl) (tg : Nat) (anchor : Option Nat) (l : List Op) (s : St) : St × Root × Bool :=
  ops P N l (mount P r t tg anchor s).1 (mount P r t tg anchor s).2

/-- **A program does with renderers what it does in the DOM** (renderer.construct.bind-component, renderer.construct.legacy, renderer.construct.effects).
    The left side is a program whose components have any renderers, mounted with any renderer; the right side the same
    program with DOM components, mounted in the DOM. After the same operations, whatever they are, the state without nodes is the same: the console,
    so the order in which scripts, `$effect`, `$effect.pre`, `onMount`, `onDestroy`, reactive statements, actions, attachments and all teardowns
    ran, and the results of the exported functions; the signals, so the variables, props and bindings; and the exports objects. The content is
    the same except for its nodes and crossings: the texts, the elements with their attributes, the blocks and component instances. -/
theorem program_as_dom {r : Rd} {prog : Src} (hl : Linked r prog.tpl) (N : Nat) (l : List Op) (tg tg' : Nat) (an an' : Option Nat) {s s' : St} (hp : s'.p = s.p) :
    (life P N r prog.tpl tg an l s).1.p = (life P' N .dom prog.dom.tpl tg' an' l s').1.p ∧
      norm (life P N r prog.tpl tg an l s).2.1.i = norm (life P' N .dom prog.dom.tpl tg' an' l s').2.1.i ∧
      (life P N r prog.tpl tg an l s).2.2 = (life P' N .dom prog.dom.tpl tg' an' l s').2.2 := by
  have h := mount_alike (P := P) (P' := P') (t := prog.tpl) (t' := prog.dom.tpl) (by rw [dom_tpl, strip_strip]) hl
    (by rw [dom_tpl]; exact strip_linked _) tg tg' an an' hp
  obtain ⟨h1, h2⟩ := ops_alike (N := N) l h
  exact ⟨h1.p.symm, h1.content.symm, h2.symm⟩

/-- The console is that of the DOM program after every operation, not only at the end. -/
theorem console_as_dom {r : Rd} {prog : Src} (hl : Linked r prog.tpl) (N : Nat) (l : List Op) (tg tg' : Nat) (an an' : Option Nat) {s s' : St} (hp : s'.p = s.p) :
    ∀ k, (life P N r prog.tpl tg an (l.take k) s).1.p.out = (life P' N .dom prog.dom.tpl tg' an' (l.take k) s').1.p.out :=
  fun k => congrArg PS.out (program_as_dom hl N (l.take k) tg tg' an an' hp).1

/-! ## Component bindings -/

theorem props_given {σ : Scope} {ats : Atts} {x : String} {a : Arg} (hb : ats.lookup x = some a) : ∀ (ps : List (String × String)) (c : Cells),
    x ∈ ps.map (·.1) → (props σ ats ps c).2.lookup x = some (a.entry σ)
  | [], _, h => (List.not_mem_nil h).elim
  | (z, d) :: ps, c, h => by
    by_cases e : z = x
    · subst e
      unfold props
      rw [hb]
      simp
    · have h' : x ∈ ps.map (·.1) := (List.mem_cons.mp h).elim (fun h => absurd h.symm e) id
      have e' : (x == z) = false := by simpa using fun h => e h.symm
      unfold props
      split <;> simp only [List.lookup_cons, e'] <;> exact props_given hb ps _ h'

/-- Whether a script declares a variable with this name. A script cannot declare a prop again. -/
def declares (sc : List Stmt) (x : String) : Prop := ∃ e, Stmt.state x e ∈ sc

theorem fold_lookup {f : Run → Stmt → Run} {x : String} : ∀ (l : List Stmt) (a : Run),
    (∀ a, ∀ s ∈ l, (f a s).σ.lookup x = a.σ.lookup x) → (l.foldl f a).σ.lookup x = a.σ.lookup x
  | [], _, _ => rfl
  | s :: l, a, h => (fold_lookup l (f a s) fun a s hs => h a s (List.mem_cons_of_mem _ hs)).trans (h a s (List.mem_cons_self ..))

theorem script_lookup {sc : List Stmt} {x : String} (h : ¬declares sc x) (a : Run) : (script sc a).σ.lookup x = a.σ.lookup x := by
  have h1 : (sc.foldl Run.step a).σ.lookup x = a.σ.lookup x := fold_lookup sc a fun a s hs => by
    cases s with
    | state y e =>
      have e' : (x == y) = false := by simpa using fun hxy : x = y => h ⟨e, hxy ▸ hs⟩
      simp [Run.step, List.lookup_cons, e']
    | exSet n y e => unfold Run.step; dsimp only; split <;> rfl
    | _ => rfl
  have h2 := fold_lookup (f := Run.react) (x := x) (reactives sc) (sc.foldl Run.step a) fun a s _ => by
    cases s with
    | assign y e => unfold Run.react; dsimp only; split <;> rfl
    | _ => rfl
  exact h2.trans h1

/-- A prop that is given is in the scope of the component what the element says. -/
theorem prop_given {ps : List (String × String)} {sc : List Stmt} {ats : Atts} {this : Option Arg} {x : String} {a : Arg} (E : Env) (p : PS)
    (hx : x ∈ ps.map (·.1)) (hb : ats.lookup x = some a) (hd : ¬declares sc x) : (enter (.comp ps sc ats this) E p).1.top.lookup x = some (a.entry E.top) :=
  (script_lookup hd _).trans (props_given hb ps p.cells hx)

theorem bind_entry (σ : Scope) (y : String) : (Arg.bind y).entry σ = (σ.lookup y).getD (none, .val .undef) := rfl

/-- **`bind:x={y}` on a component makes the prop `x` of the component the variable `y`** of the component that contains the element
    (sec-bind-component-props), whatever their renderers: an expression with `x` in the component has at any time the value of `y`, and an assignment to
    `x` in the component is the assignment to `y`. -/
theorem bound_prop {ps : List (String × String)} {sc : List Stmt} {ats : Atts} {this : Option Arg} {x y : String} (E : Env) (p : PS)
    (hx : x ∈ ps.map (·.1)) (hb : ats.lookup x = some (.bind y)) (hd : ¬declares sc x) :
    let E' := (enter (.comp ps sc ats this) E p).1
    (∀ e, assigned E'.top x e = assigned E.top y e) ∧ ∀ c, ((Ex.var x).close E'.top).eval c = ((Ex.var y).close E.top).eval c := by
  have h1 := prop_given (this := this) E p hx hb hd
  dsimp only
  constructor
  · intro e
    unfold assigned target
    rw [h1, bind_entry]
    cases E.top.lookup y <;> rfl
  · intro c
    unfold Ex.close
    rw [h1, bind_entry]
    cases E.top.lookup y <;> rfl

theorem fill_fill (w a e : RX) : (w.fill a).fill e = w.fill (a.fill e) := by
  induction w <;> simp_all [RX.fill]

/-- A setter depends on the value of its argument only. -/
theorem fill_eval (w e : RX) (c : Cells) : (w.fill e).eval c = (w.fill (.val (e.eval c))).eval c := by
  induction w <;> simp_all [RX.fill, RX.eval]

/-- **A function binding `bind:x={() => get, (v) => { y = set }}` on a component** (bind.component.function), whatever the renderers: an expression with `x`
    in the component has at any time the value of `get` around it, and an assignment `x = e` in the component is the assignment `y = set` around it
    with the value of `e` for `v`. -/
theorem function_prop {ps : List (String × String)} {sc : List Stmt} {ats : Atts} {this : Option Arg} {x y : String} {g st : Ex} (E : Env) (p : PS)
    (hx : x ∈ ps.map (·.1)) (hb : ats.lookup x = some (.fn g y st)) (hd : ¬declares sc x) :
    let E' := (enter (.comp ps sc ats this) E p).1
    let body := st.close (("v", none, .arg) :: E.top)
    (∀ e, assigned E'.top x e = assigned E.top y (body.fill e)) ∧ (∀ e c, (body.fill e).eval c = (body.fill (.val (e.eval c))).eval c) ∧
      ∀ c, ((Ex.var x).close E'.top).eval c = (g.close E.top).eval c := by
  have h1 := prop_given (this := this) E p hx hb hd
  refine ⟨fun e => ?_, fun e c => fill_eval _ e c, fun c => ?_⟩
  · unfold assigned target
    rw [h1]
    simp only [Arg.entry, assigned, target, Option.bind_some]
    cases (E.top.lookup y).bind (·.1) with
    | none => rfl
    | some w => simp only [Option.map_some, fill_fill]
  · show RX.eval c ((((enter (.comp ps sc ats this) E p).1.top.lookup x).map fun z => z.2).getD (RX.val .undef)) = _
    rw [h1]
    rfl

theorem cellOf_write {c : Cells} {n : Nat} (v : Val) (h : n < c.length) : cellOf (write c n v) n = v := by
  unfold write
  rw [List.getElem?_eq_getElem h]
  dsimp only
  split
  · rename_i e
    simp [cellOf, h, e]
  · simp [cellOf, h]

/-- `y` is a state variable, or a prop that is one: the signal `n`. -/
def IsState (σ : Scope) (y : String) (n : Nat) : Prop := σ.lookup y = some (some (n, .arg), .cell n)

/-- **An assignment on one side of a binding is seen on both sides**: after `x = e` in the component, and after `y = e` around it, both have the
    value of `e`. -/
theorem bound_assign {ps : List (String × String)} {sc : List Stmt} {ats : Atts} {this : Option Arg} {x y : String} (E : Env) (p : PS)
    (hx : x ∈ ps.map (·.1)) (hb : ats.lookup x = some (.bind y)) (hd : ¬declares sc x) {n : Nat} (hn : IsState E.top y n) (e : RX) {c : Cells} (hc : n < c.length) :
    let E' := (enter (.comp ps sc ats this) E p).1
    assigned E'.top x e = some (n, e) ∧ assigned E.top y e = some (n, e) ∧
      ((Ex.var x).close E'.top).eval (write c n (e.eval c)) = e.eval c ∧ ((Ex.var y).close E.top).eval (write c n (e.eval c)) = e.eval c := by
  obtain ⟨h1, h2⟩ := bound_prop (this := this) E p hx hb hd
  have hy : assigned E.top y e = some (n, e) := by
    unfold assigned target
    rw [hn]
    rfl
  have hv : ((Ex.var y).close E.top).eval (write c n (e.eval c)) = e.eval c := by
    unfold Ex.close
    rw [hn]
    exact cellOf_write _ hc
  exact ⟨(h1 e).trans hy, hy, (h2 _).trans hv, hv⟩

/-- **`bind:this` on a component**: the instance has an effect that is going to assign its instance exports object, by the assignment of the
    variable, or by the setter of a function binding; `g` is how the bound value is read. -/
theorem bind_this_effect {ps : List (String × String)} {sc : List Stmt} {ats : Atts} {z : Arg} {E : Env} {n : Nat} {w g : RX} (p : PS)
    (hz : z.entry E.top = (some (n, w), g)) :
    ∃ o, (enter (.comp ps sc ats (some z)) E p).2.2.obj = some o ∧
      (enter (.comp ps sc ats (some z)) E p).2.2.effs.getLast? = some { k := .this n g w o } ∧
      o < (enter (.comp ps sc ats (some z)) E p).2.1.objs.length := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [enter, script, thisEff, Option.map_some, hz, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  · simp [enter, script]

/-- **When the effect of `bind:this` runs, the exports object is assigned**, unless the bound value is this object already. The setter gets the
    object. The bound variable is the object afterwards. -/
theorem bind_this_set {e : Eff} {n o : Nat} {g w : RX} (hk : e.k = .this n g w o) (hd : e.due = true) (r : Rd) (m : Nat) (el : String) (p : PS) :
    (e.fire r m el p).1.cells = (if g.eval p.cells = .obj o then p.cells else write p.cells n ((w.fill (.val (.obj o))).eval p.cells)) ∧
      (g = .cell n → w = .arg → n < p.cells.length → cellOf (e.fire r m el p).1.cells n = .obj o) := by
  have h : (e.fire r m el p).1.cells = if g.eval p.cells = .obj o then p.cells else write p.cells n ((w.fill (.val (.obj o))).eval p.cells) := by
    unfold Eff.fire
    simp only [hd, hk, ite_true]
    split <;> rfl
  refine ⟨h, fun hg hw hn => ?_⟩
  subst hg hw
  rw [h]
  split
  · assumption
  · exact cellOf_write _ hn

/-- **When the component is destroyed, null is assigned** if the bound value is still this object, and else it is left alone. The bound variable
    is null afterwards. -/
theorem bind_this_null {e : Eff} {n o : Nat} {g w : RX} (hk : e.k = .this n g w o) (hl : e.live = true) (p : PS) :
    (e.tear p).cells = (if g.eval p.cells = .obj o then write p.cells n ((w.fill (.val .null)).eval p.cells) else p.cells) ∧
      (g = .cell n → w = .arg → n < p.cells.length → cellOf (e.tear p).cells n = if cellOf p.cells n = .obj o then .null else cellOf p.cells n) := by
  have h : (e.tear p).cells = if g.eval p.cells = .obj o then write p.cells n ((w.fill (.val .null)).eval p.cells) else p.cells := by
    unfold Eff.tear
    simp only [hk, hl, Bool.true_and, beq_iff_eq]
    split <;> rfl
  refine ⟨h, fun hg hw hn => ?_⟩
  subst hg hw
  rw [h]
  by_cases h1 : cellOf p.cells n = .obj o
  · simp only [RX.eval, h1, ite_true]
    exact cellOf_write _ hn
  · simp only [RX.eval, h1, ite_false]

/-! ## The nodes -/

/-- The store of its renderer has every element: it is an element with this name. -/
theorem els_store {st : Rd → Pkg22CustomRenderers06.S} (i : Inst) : ∀ (r : Rd) (π : Inst → Inst) (o : Option Nat), Pkg22CustomRenderers07.Good st r o (trI i π) →
    ∀ x ∈ els r i, ∃ kids parent, st x.r x.n = some ⟨.element x.name [], kids, parent⟩ := by
  induction i with
  | nil | text => intro r π o _ x hx; cases hx
  | seq a b iha ihb => intro r π o h x hx; exact (List.mem_append.mp hx).elim (iha r _ o h.1 x) (ihb r _ o h.2 x)
  | elem n m name ats us k ih =>
    intro r π o h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, _, h.1⟩
    · exact ih r _ _ h.2.2 x hx
  | cond m b y t E k ih => intro r π o h x hx; exact ih r (fun z => (π z).kid) o (by first | exact h.2 | exact h.1) x hx
  | comp c cx k ih =>
    intro r π o h x hx
    cases c with
    | none => exact ih r (fun z => (π z).kid) o h x hx
    | some c =>
      obtain ⟨_, _, _, _, _, _, _, h8⟩ := h
      exact ih c.guest _ _ h8 x hx

theorem shows_els {c : Cells} (i : Inst) : ∀ r, Shows c i → ∀ x ∈ els r i, ∀ a ∈ x.ats, a.2.1 = a.2.2.eval c := by
  induction i with
  | nil | text => intro r _ x hx; cases hx
  | seq a b iha ihb => intro r h x hx; exact (List.mem_append.mp hx).elim (iha r h.1 x) (ihb r h.2 x)
  | elem n m name ats us k ih =>
    intro r h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih r h.2 x hx
  | cond m b y t E k ih => intro r h x hx; exact ih r h.2.2 x hx
  | comp d cx k ih => intro r h x hx; cases d <;> exact ih _ h x hx

theorem life_flush {N : Nat} {r : Rd} {t : Tpl} {tg : Nat} {an : Option Nat} {s : St} : ∀ {l : List Op},
    (life P N r t tg an (l ++ [.flush]) s).2.2 = true →
      life P N r t tg an (l ++ [.flush]) s = op P N (life P N r t tg an l s).1 (life P N r t tg an l s).2.1 .flush ∧ (life P N r t tg an l s).2.2 = true := by
  intro l
  unfold life
  generalize (mount P r t tg an s).1 = s1
  generalize (mount P r t tg an s).2 = R1
  induction l generalizing s1 R1 with
  | nil =>
    intro _
    refine ⟨?_, rfl⟩
    simp only [List.nil_append, ops]
    split
    · rename_i h
      rw [← h]
    · rfl
  | cons x l ih =>
    intro h
    simp only [List.cons_append, ops] at h ⊢
    split at h
    · rename_i h1
      simp only [h1, ite_true]
      exact ih _ _ h
    · rename_i h1
      exact absurd h h1

/-- What a mounted program is after a flush. -/
structure Rendered (s : St) (R : Root) (tg : Nat) (pre post : List Nat) : Prop where
  /-- The nodes of the content are children of the target, between `pre` and `post`, and each is in the store of its renderer, in crossings those of
      the guest in the container (`Reg`, `Good` of package 07). -/
  placed : Placed s R tg pre post
  /-- Every text, attribute value and if block shows the values of the signals. -/
  shows' : Shows s.p.cells R.i
  /-- Every element is an element with this name of the renderer in whose tree it is. -/
  element : ∀ x ∈ els R.r R.i, ∃ kids parent, s.w.st x.r x.n = some ⟨.element x.name [], kids, parent⟩
  /-- The last call of this renderer for each attribute, whatever its name, has the current value of the expression; a nullish one is removed or was
      never set. -/
  attributes : ∀ x ∈ els R.r R.i, (x.ats.map (·.1)).Nodup → ∀ a ∈ x.ats, attrNow s.atts x.r x.n a.1 = (a.2.2.eval s.p.cells).attr

/-- **A program is rendered through the renderers, and it is current after every flush** (renderer.construct.legacy,
    renderer.construct.bind-component). The program may have any components of both modes, with `export let`, reactive statements, slots and
    bindings. It is mounted at a place of a tree (`At`), and any operations that do not unmount it follow, with a flush at the end. An
    attribute with the name `slot` is one of the attributes. -/
theorem program_rendered {N : Nat} {r : Rd} {prog : Src} {tg : Nat} {an : Option Nat} {pre post : List Nat} {s : St} (hl : Linked r prog.tpl)
    (hA : At s.w r tg pre an post) (hs : ∀ c ∈ s.atts, c.2.1 < s.w.next) {l : List Op} (hd : .destroy ∉ l)
    (hf : (life P N r prog.tpl tg an (l ++ [.flush]) s).2.2 = true) :
    Rendered (life P N r prog.tpl tg an (l ++ [.flush]) s).1 (life P N r prog.tpl tg an (l ++ [.flush]) s).2.1 tg pre (anchorOf an s :: post) := by
  have hd' : .destroy ∉ l ++ [.flush] := by simp [hd]
  have h1 : Placed (life P N r prog.tpl tg an (l ++ [.flush]) s).1 (life P N r prog.tpl tg an (l ++ [.flush]) s).2.1 tg pre (anchorOf an s :: post) :=
    ops_placed _ _ _ hd' (mount_placed hl hA)
  have h2 : Shows (life P N r prog.tpl tg an (l ++ [.flush]) s).1.p.cells (life P N r prog.tpl tg an (l ++ [.flush]) s).2.1.i := by
    obtain ⟨e, _⟩ := life_flush hf
    rw [e] at hf ⊢
    exact flush_shows (ops_sound l _ _ (mount_sound hl)) (ops_live l _ _ hd) hf
  have h3 := ops_named (P := P) (N := N) (l ++ [.flush]) _ (mount P r prog.tpl tg an s).2 hd' (mount_named (P := P) (t := prog.tpl) (tg := tg) (anchor := an) hs)
  refine ⟨h1, h2, els_store _ _ _ _ h1.1.good, fun x hx hn a ha => ?_⟩
  rw [← shows_els _ _ h2 x hx a ha]
  exact attsOk_els _ _ h3.ok x hx hn a ha

theorem all_true (t : Tpl) : ∀ r, EveryT (fun _ _ => True) r t := by
  induction t with
  | nil | text => intro r; trivial
  | seq a b iha ihb => intro r; exact ⟨iha r, ihb r⟩
  | elem name ats us k ih => intro r; exact ⟨trivial, ih r⟩
  | cond e k ih => intro r; exact ih r
  | comp g f k ih => intro r; exact ih g

/-- The content of a program after any operations: the invariant of its elements. -/
theorem life_inv {q : Rd → String → Prop} {N : Nat} {r : Rd} {t : Tpl} {tg : Nat} {an : Option Nat} {s : St} (h : EveryT q r t) (l : List Op) :
    Inv q (life P N r t tg an l s).2.1.r (life P N r t tg an l s).2.1.i :=
  ops_inv l _ _ (mount_inv P tg an s h)

theorem life_done {q : Rd → String → Prop} {N : Nat} {r : Rd} {t : Tpl} {tg : Nat} {an : Option Nat} {s : St} (h : EveryT q r t) {l : List Op}
    (hd : .destroy ∉ l) (hf : (life P N r t tg an (l ++ [.flush]) s).2.2 = true) :
    Done q (life P N r t tg an (l ++ [.flush]) s).2.1.r (life P N r t tg an (l ++ [.flush]) s).2.1.i := by
  obtain ⟨e, _⟩ := life_flush hf
  rw [e] at hf ⊢
  rw [(op_root P N _ _ .flush).1]
  exact flush_done (life_inv h l) (ops_live l _ _ hd) hf

/-- **Actions and attachments are called with the element that the renderer created** (renderer.construct.use-attach). Take any program after any operations
    that do not unmount it. For every element in it: the store of its renderer has the node, an element with its name; and every action and attachment of the
    element was called with this renderer's node only (`UseOk`). After a flush each action was called exactly once and each attachment at least
    once with it, and they are live (`UseDone`). -/
theorem use_attach {N : Nat} {r : Rd} {prog : Src} {tg : Nat} {an : Option Nat} {pre post : List Nat} {s : St} (hl : Linked r prog.tpl)
    (hA : At s.w r tg pre an post) {l : List Op} (hd : .destroy ∉ l) :
    (let L := life P N r prog.tpl tg an l s
     ∀ x ∈ els L.2.1.r L.2.1.i, (∃ kids parent, L.1.w.st x.r x.n = some ⟨.element x.name [], kids, parent⟩) ∧ ∀ u ∈ x.us, UseOk x.r x.n u) ∧
    let L := life P N r prog.tpl tg an (l ++ [.flush]) s
    L.2.2 = true → ∀ x ∈ els L.2.1.r L.2.1.i, (∃ kids parent, L.1.w.st x.r x.n = some ⟨.element x.name [], kids, parent⟩) ∧ ∀ u ∈ x.us, UseDone x.r x.n u := by
  have hd' : .destroy ∉ l ++ [.flush] := by simp [hd]
  dsimp only
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun hf x hx => ⟨?_, ?_⟩⟩
  · exact els_store _ _ _ _ (ops_placed (P := P) (N := N) l _ _ hd (mount_placed hl hA)).1.good x hx
  · exact (every_els _ _ (life_inv (all_true _ _) l) x hx).2
  · exact els_store _ _ _ _ (ops_placed (P := P) (N := N) _ _ _ hd' (mount_placed hl hA)).1.good x hx
  · exact (every_els _ _ (life_done (all_true _ _) hd hf) x hx).2

/-- **After a flush every `$effect`, `onMount`, `onDestroy` and `bind:this` of every component instance has run and is not torn down**
    (renderer.construct.effects). `program_as_dom` has the order. -/
theorem effects_run {N : Nat} {r : Rd} {t : Tpl} {tg : Nat} {an : Option Nat} {s : St} {l : List Op} (hd : .destroy ∉ l)
    (hf : (life P N r t tg an (l ++ [.flush]) s).2.2 = true) :
    ∀ cx ∈ comps (life P N r t tg an (l ++ [.flush]) s).2.1.i, ∀ e ∈ cx.effs, e.due = false ∧ e.live = true :=
  every_comps _ _ (life_done (all_true _ _) hd hf)

/-! ## Slots -/

/-- **The content of a slot belongs to the renderer of the component that contains the component element, wherever it is rendered** (renderer.snippet.slots).
    The names of the elements in the source say in which component they are written: `own` gives the renderer of the component in whose
    template an element is, also when it is between the tags of a component element, in a named slot, in content with `let:` directives or in the
    fallback content of a `<slot>` element. `label_own` gives every program such names. Then after any operations every element that is rendered is a
    node of this renderer, and wherever the renderer changes there is a crossing from the current one to the other. -/
theorem slot_content {own : String → Rd} {N : Nat} {r : Rd} {prog : Src} {tg : Nat} {an : Option Nat} {pre post : List Nat} {s : St}
    (ho : prog.Own own .dom) (hc : ∃ g ps sc ats this content k, prog = .comp g ps sc ats this content k) (hl : Linked r prog.tpl)
    (hA : At s.w r tg pre an post) {l : List Op} (hd : .destroy ∉ l) :
    let L := life P N r prog.tpl tg an l s
    (∀ x ∈ els L.2.1.r L.2.1.i, x.r = own x.name ∧ ∃ kids parent, L.1.w.st (own x.name) x.n = some ⟨.element x.name [], kids, parent⟩) ∧
      ∀ y ∈ crossings L.2.1.r L.2.1.i, y.2.host = y.1 ∧ y.2.guest ≠ y.1 := by
  dsimp only
  have ht : EveryT (owns own) r prog.tpl := by
    obtain ⟨g, ps, sc, ats, this, content, k, rfl⟩ := hc
    exact tpl_own ho
  have h1 := life_inv (P := P) (N := N) (tg := tg) (an := an) (s := s) ht l
  refine ⟨fun x hx => ?_, every_crossings _ _ h1⟩
  have h2 : own x.name = x.r := (every_els _ _ h1 x hx).1
  rw [h2]
  exact ⟨rfl, els_store _ _ _ _ (ops_placed (P := P) (N := N) l _ _ hd (mount_placed hl hA)).1.good x hx⟩

/-- **A `<slot>` element that has content renders it across a crossing exactly when the renderer of the content is not the current one**
    (renderer.snippet.slots, renderer.snippet.cross). `c` is the content that the component gets for the slot, with the renderer `c.g` of the component
    that contains the component element. The template of the `<slot>` element is instantiated in any state: when `c.g` is current, in place;
    else in a new crossing from the current renderer to `c.g`. -/
theorem slot_crossing (P : Conns) {name : String} {ps : List (String × Ex)} {fallback : Src} {g : Rd} {F : Fills} {c : Fill} (hF : F name = some c)
    (E : Env) (a : Nat) (s : St) (hl : place s.cur c.g ≠ .cannotCross) :
    ∃ x cx k, (mk P (elab' (.slot name ps fallback) g F).1 E a s).2 = .comp x cx k ∧
      (c.g = s.cur → x = none) ∧ (c.g ≠ s.cur → ∃ cr, x = some cr ∧ cr.host = s.cur ∧ cr.guest = c.g) := by
  have e : (elab' (.slot name ps fallback) g F).1 = .comp c.g (.slot (c.lets.map fun l => (l.2, (ps.lookup l.1).getD .undef))) c.t := by
    simp only [elab', hF]
  rw [e]
  unfold mk
  split
  · rename_i h
    have hg := (place_inPlace_iff _ _).mp h
    exact ⟨_, _, _, rfl, fun _ => rfl, fun h => absurd hg h⟩
  · rename_i h; exact absurd h hl
  · rename_i h _
    exact ⟨_, _, _, rfl, fun hg => absurd ((place_inPlace_iff _ _).mpr hg) h, fun _ => ⟨_, rfl, rfl, rfl⟩⟩

/-- **The content that a component element gives to a slot has the renderer of the component in which the element is** (renderer.snippet.slots): for the default
    slot, named slots and content with `let:` directives. -/
theorem fill_renderer (s : Src) : ∀ (g : Rd) (F : Fills) (n : String) (c : Fill), (elab' s g F).2 n = some c → c.g = g := by
  induction s with
  | seq a b iha ihb =>
    intro g F n c h
    simp only [elab', Option.or_eq_some_iff] at h
    exact h.elim (iha g F n c) fun h => ihb g F n c h.2
  | fill name lets k _ =>
    intro g F n c h
    simp only [elab', Option.ite_none_right_eq_some, Option.some.injEq] at h
    rw [← h.2]
  | _ => intro g F n c h; simp [elab'] at h

end SvelteElements.Pkg22CustomRenderers10
