/-
  Annex D.6 (SvelteRender), package 15-components-03: component elements in the fragments of blocks,
  which are created, destroyed and created again while the component runs ("when the element is
  instantiated", component.name.evaluation, sec-instantiatecomponentelement).

  * `Frag`: the component elements of one fragment (a `Program`) with the `gate` of the fragment: a
    program that tells whether the blocks around it render it (`{#if}`), and with which keys
    (`{#key}`). The root fragment of a component has a gate that is always open.
  * `Frag.render`: a flush. A fragment that the gate opens, or whose keys change, is created
    (`mount` with the values that the variables have then); one that it closes is destroyed; another
    is flushed. `Frag.performAll`: assignments and flushes, from `Frag.start`.

  component.name.evaluation, component.dynamic.static: `static_at_instantiation`, `static_kept`,
  `static_reached`; component.dynamic.reactive: `fragment_dynamic`. `flush_completes`,
  `render_completes`: the flushes that the theorems speak of complete when no evaluation throws.
-/
import SvelteRender.Pkg15Components03Machine

namespace SvelteRender.Pkg15Components03

open SvelteCore
open SvelteReactivity (Sig Src St Dep Graph Event trueVal fset)

set_option linter.unusedSectionVars false

/-! ## Flushes complete -/

/-- Every result that the program can have, whatever it reads, satisfies `ok`
    (sec-algorithm-completions). -/
def RP.AllOk {V α : Type} (ok : α → Bool) : RP V α → Prop
  | .pure a => ok a = true
  | .read _ k => ∀ v, AllOk ok (k v)
  | .plain _ k => ∀ v, AllOk ok (k v)

theorem RP.AllOk.noWrite {V α : Type} {ok : α → Bool} : ∀ {p : RP V α}, p.AllOk ok →
    (p.toEff ok).NoWrite
  | .pure a, h => by
    unfold RP.AllOk at h; unfold RP.toEff; rw [ite_eq_left h]; trivial
  | .read _ k, h => fun v => RP.AllOk.noWrite (h v)
  | .plain _ k, h => fun v => RP.AllOk.noWrite (h v)

theorem RP.AllOk.run_ok {V α : Type} {ok : α → Bool} (o : Sig → V) (u : Nat → V) :
    ∀ (p : RP V α), RP.AllOk ok p → ok (p.run o u) = true
  | .pure _, h => h
  | .read s k, h => RP.AllOk.run_ok o u (k (o s)) (h (o s))
  | .plain i k, h => RP.AllOk.run_ok o u (k (u i)) (h (u i))

variable {V H : Type}

/-- The expression of an element whose name has no `.` and denotes a binding never throws
    (component.name.capitalized). -/
theorem expr_allOk (O : JsOracle V H) (W : World V H) (el : Elem) (hd : '.' ∉ el.name.toList)
    {b : SvelteStatic.Binding} (hb : SvelteStatic.resolve el.env el.name = some b) :
    (el.expr O W).AllOk isOk := by
  obtain ⟨h1, h2⟩ := SvelteStatic.Pkg15Components03.name_plain (name := el.name)
    (by simpa [SvelteStatic.Pkg15Components03.isDotted] using hd)
  have hf := scopeOf_find el.cell el.name el.env
  rw [hb] at hf
  obtain ⟨l, h3, h4⟩ := hf
  have hr : evalRoot (el.host W) el.name = ((el.cell b).get : PM V H V) := by
    unfold evalRoot
    show (match (scopeOf el.cell el.env).findIdx? _ with | some l => _ | none => _) = _
    rw [h3]
    show (match (scopeOf el.cell el.env)[l]? with | some (_, c) => _ | none => _) = _
    rw [h4]
  unfold Elem.expr evalName
  rw [h1, h2, hr]
  cases el.cell b with
  | signal s => exact fun v => rfl
  | plain i => exact fun v => rfl

section
variable (P : Program V H) [Inhabited V] [DecidableEq V]

/-- No evaluation of a dynamic element of the program can throw (sec-algorithm-completions). By
    `expr_allOk`, elements whose names have no `.` satisfy it. -/
def Program.NoThrow : Prop :=
  ∀ e el, P.els[e]? = some el → dyn P e = true → (el.expr P.O P.W).AllOk isOk

/-- **Flushes complete** when no expression throws: the hypotheses `flush .. = .ok ..` of the
    theorems about dynamic elements are then satisfied by every state that operations reach
    (batch.inv.flush-completeness). -/
theorem flush_completes_calm (hP : P.Ordered) (hn : P.NoThrow) {S : State V}
    (hc : Calm (graph P) S.st) : ∃ S', flush P S = .ok S' := by
  have hB := graph_blocks P hP
  have hall : ∀ e, (blockProg P e).AllOk isOk := by
    intro e
    unfold blockProg
    split
    · rename_i el he
      split
      · rename_i hd; exact hn e el he hd
      · rfl
    · rfl
  obtain ⟨st', hf, -⟩ := SvelteReactivity.flush_terminates_no_writes hB.acyclic hB.std
    hB.flat (fun e => (hall e).noWrite) (fun e acc p h => by rw [hB.teardown] at h; cases h)
    hc.reach 999
  have he : ∀ es : List Nat, firstError P st'.src (es.filter (fun e => dyn P e &&
      ranIn (st'.ev.drop S.st.ev.length) e)) = none := by
    refine fun es => List.findSome?_eq_none_iff.mpr (fun e he => ?_)
    have hd : dyn P e = true := by
      have := (List.mem_filter.mp he).2; rw [Bool.and_eq_true] at this; exact this.1
    unfold valueAt
    cases hel : P.els[e]? with
    | none => rfl
    | some el =>
      have := RP.AllOk.run_ok (trueVal (graph P) st'.src) st'.src.val _ (hn e el hel hd)
      dsimp only
      cases hx : el.value P.O P.W (trueVal (graph P) st'.src) st'.src.val with
      | ok v => rfl
      | error x =>
        rw [show (el.expr P.O P.W).run _ _ = _ from hx] at this
        cases this
  unfold flush
  rw [show limit = 999 + 1 from rfl, hf]
  dsimp only
  rw [he]
  exact ⟨_, rfl⟩

/-- `flush_completes_calm` for the states that operations reach (`performAll_good`). -/
theorem flush_completes (hP : P.Ordered) (hn : P.NoThrow) {S : State V} (hg : Good P S) :
    ∃ S', flush P S = .ok S' := flush_completes_calm P hP hn hg.calm

/-! ## The state of a program -/

theorem set_val (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set (graph P) st i v).src.val = fset st.src.val i v := by
  by_cases h : (graph P).srcEquals i v (st.src.val i) = true
  · rw [SvelteReactivity.set_eq_self _ st i v h]
    have hv : v = st.src.val i := by
      simpa [SvelteReactivity.Graph.srcEquals, graph] using h
    funext x
    by_cases hx : x = i
    · subst hx; rw [SvelteReactivity.fset_same]; exact hv.symm
    · rw [SvelteReactivity.fset_ne _ _ hx]
  · rw [SvelteReactivity.set_ne _ st i v h]; rfl

theorem flush_src (hP : P.Ordered) {S S' : State V} (hc : Calm (graph P) S.st)
    (h : flush P S = .ok S') : S'.st.src = S.st.src :=
  (flush_runs (graph_blocks P hP) hc _ (flush_eq P h).1).2.src

theorem mount_src (hP : P.Ordered) {vals : Nat → V} {S : State V} (h : mount P vals = .ok S) :
    S.st.src.val = vals := by
  unfold mount at h
  dsimp only at h
  split at h
  · cases h
  · rw [flush_src P hP (Calm.init (graph_blocks P hP) vals) h]; rfl

theorem trueVal_vals (g : Graph V) {a b : Src V} (h : a.val = b.val) : trueVal g a = trueVal g b := by
  have hd : ∀ j, SvelteReactivity.trueDer g a j = SvelteReactivity.trueDer g b j := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      rw [SvelteReactivity.trueDer, SvelteReactivity.trueDer]
      congr 1
      funext s
      cases s with
      | src i => simp only [h]
      | der k =>
        by_cases hk : k < j
        · simp only [hk, dite_true]; exact ih k hk
        · simp only [hk, dite_false]
  funext s
  cases s with
  | src i => show a.val i = b.val i; rw [h]
  | der k => exact hd k
end

/-! ## Fragments -/

/-- A fragment of the template with component elements (sec-instantiatefragment): its elements, and
    the gate, evaluated in every flush: `none` when a block around it does not render it, otherwise
    the values of the keys of the `{#key}` blocks around it (sec-if-block, sec-key-block). -/
structure Frag (V H : Type) where
  prog : Program V H
  gate : RP V (Option (List V))

/-- The current instance of a fragment: the keys and the values of all variables when it was created
    (`born`), and what its elements show (sec-instantiatefragment). -/
structure Live (V : Type) where
  key : List V
  born : Nat → V
  state : State V

/-- The state of a fragment: the current values of the variables, the current instance, and the
    number of instances created so far (sec-instantiatefragment). -/
structure FState (V : Type) where
  vals : Nat → V
  live : Option (Live V)
  made : Nat

namespace Frag
variable (F : Frag V H) [Inhabited V] [DecidableEq V]

/-- The keys are SameValueZero, one by one (sec-key-block). -/
def sameKeys (a b : List V) : Bool :=
  a.length == b.length && (a.zip b).all (fun p => F.prog.O.sameValueZero p.1 p.2)

/-- What the gate gives for these values of the variables (sec-if-block, sec-key-block). -/
def gateAt (vals : Nat → V) : Option (List V) :=
  F.gate.run (trueVal (graph F.prog) ⟨vals, fun _ => 0⟩) vals

/-- The instance that a flush with these values keeps, if any: the gate is open and the keys are the
    same (sec-updatebranchslot). -/
def keeps (f : FState V) : Option (Live V) := match F.gateAt f.vals, f.live with
  | some k, some L => if F.sameKeys L.key k then some L else none
  | _, _ => none

/-- A flush of the fragment: the instance that it keeps is flushed; otherwise the old instance is
    destroyed and, if the gate is open, a new one is created, whose elements are instantiated with
    the current values of the variables (sec-instantiatecomponentelement). -/
def render (f : FState V) : Except (Err V) (FState V) :=
  match F.keeps f with
  | some L => (flush F.prog L.state).map (fun S => { f with live := some { L with state := S } })
  | none => match F.gateAt f.vals with
    | none => .ok { f with live := none }
    | some k => (mount F.prog f.vals).map
        (fun S => { f with live := some ⟨k, f.vals, S⟩, made := f.made + 1 })

/-- One operation: an assignment (Set in the current instance), or a flush (sec-set, sec-flush). -/
def perform (f : FState V) : Op V → Except (Err V) (FState V)
  | .set i v => .ok { f with
      vals := fset f.vals i v
      live := f.live.map (fun L => { L with state :=
        { L.state with st := SvelteReactivity.set (graph F.prog) L.state.st i v } }) }
  | .flush => F.render f

/-- Operations in order (sec-set, sec-flush). -/
def performAll (f : FState V) : List (Op V) → Except (Err V) (FState V)
  | [] => .ok f
  | op :: ops => match F.perform f op with
    | .ok f' => performAll f' ops
    | .error e => .error e

/-- Before the component is instantiated (sec-mount). -/
def start (vals : Nat → V) : FState V := ⟨vals, none, 0⟩

/-- What a static element shows: the value `v` that its expression had with the values `born`, in
    one instance (component.name.evaluation). -/
def ShowsAt (born : Nat → V) (el : Elem) (sh : Shown V) : Prop :=
  ∃ v, el.value F.prog.O F.prog.W (trueVal (graph F.prog) ⟨born, fun _ => 0⟩) born = .ok v ∧
    sh.cur = some v ∧ sh.insts = 1

/-- The states that operations reach (component.name.evaluation, component.dynamic.reactive). -/
def Inv (f : FState V) : Prop := ∀ L, f.live = some L → Good F.prog L.state ∧
  L.state.st.src.val = f.vals ∧
  ∀ e el, F.prog.els[e]? = some el → dyn F.prog e = false → F.ShowsAt L.born el (L.state.shown e)

theorem map_ok {ε α β : Type} {g : α → β} {x : Except ε α} {y : β} (h : x.map g = .ok y) :
    ∃ a, x = .ok a ∧ g a = y := by
  cases x with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | error e => cases h

/-- A flush keeps the instance, and then flushes it; or it creates one; or none is shown
    (sec-updatebranchslot). -/
theorem render_cases {f f' : FState V} (h : F.render f = .ok f') :
    f'.vals = f.vals ∧
    ((∃ L S, F.keeps f = some L ∧ flush F.prog L.state = .ok S ∧
        f'.live = some { L with state := S } ∧ f'.made = f.made) ∨
     (∃ k S, F.keeps f = none ∧ F.gateAt f.vals = some k ∧ mount F.prog f.vals = .ok S ∧
        f'.live = some ⟨k, f.vals, S⟩ ∧ f'.made = f.made + 1) ∨
     (F.gateAt f.vals = none ∧ f'.live = none ∧ f'.made = f.made)) := by
  unfold render at h
  split at h
  · rename_i L hk
    obtain ⟨S, h1, rfl⟩ := map_ok h
    exact ⟨rfl, .inl ⟨L, S, hk, h1, rfl, rfl⟩⟩
  · rename_i hk
    split at h
    · rename_i hg; cases h; exact ⟨rfl, .inr (.inr ⟨hg, rfl, rfl⟩)⟩
    · rename_i k hg
      obtain ⟨S, h1, rfl⟩ := map_ok h
      exact ⟨rfl, .inr (.inl ⟨k, S, hk, hg, h1, rfl, rfl⟩)⟩

theorem keeps_live {f : FState V} {L : Live V} (h : F.keeps f = some L) : f.live = some L := by
  unfold keeps at h
  split at h
  · rename_i k L' _ hl
    split at h
    · cases h; exact hl
    · cases h
  · cases h

theorem mount_shows (F : Frag V H) {vals : Nat → V} {S : State V} (h : mount F.prog vals = .ok S)
    {e : Nat} {el : Elem} (he : F.prog.els[e]? = some el) (hd : dyn F.prog e = false) :
    F.ShowsAt vals el (S.shown e) := by
  obtain ⟨v, h1, h2, h3⟩ := static_component F.prog h he hd
  exact ⟨v, h1, h2, h3⟩

theorem render_inv (hP : F.prog.Ordered) {f f' : FState V} (hi : F.Inv f)
    (h : F.render f = .ok f') : F.Inv f' := by
  obtain ⟨hv, ⟨L, S, hk, hf, hl, -⟩ | ⟨k, S, -, -, hm, hl, -⟩ | ⟨-, hl, -⟩⟩ := F.render_cases h
  · intro L' hL'
    rw [hl] at hL'; cases hL'
    obtain ⟨h1, h2, h3⟩ := hi L (F.keeps_live hk)
    refine ⟨perform_good F.prog hP h1 .flush hf, ?_, fun e el he hd => ?_⟩
    · show S.st.src.val = _
      rw [flush_src F.prog hP h1.calm hf, hv]; exact h2
    · show F.ShowsAt L.born el (S.shown e)
      rw [static_never_switches F.prog hd [.flush] L.state S (by
        show (match flush F.prog L.state with
          | .ok S' => Pkg15Components03.performAll F.prog S' []
          | .error e => .error e) = _
        rw [hf]; rfl)]
      exact h3 e el he hd
  · intro L' hL'
    rw [hl] at hL'; cases hL'
    exact ⟨mount_good F.prog hP hm, by rw [hv]; exact mount_src F.prog hP hm,
      fun e el he hd => F.mount_shows hm he hd⟩
  · intro L' hL'; rw [hl] at hL'; cases hL'

theorem perform_inv (hP : F.prog.Ordered) {f f' : FState V} (hi : F.Inv f) (op : Op V)
    (h : F.perform f op = .ok f') : F.Inv f' := by
  cases op with
  | flush => exact F.render_inv hP hi h
  | set i v =>
    cases h
    intro L' hL'
    obtain ⟨L, hl, rfl⟩ := Option.map_eq_some_iff.mp hL'
    obtain ⟨h1, h2, h3⟩ := hi L hl
    refine ⟨perform_good F.prog hP h1 (.set i v) rfl, ?_, h3⟩
    show (SvelteReactivity.set (graph F.prog) L.state.st i v).src.val = _
    rw [set_val, h2]

theorem performAll_inv (hP : F.prog.Ordered) : ∀ (ops : List (Op V)) (f f' : FState V), F.Inv f →
    F.performAll f ops = .ok f' → F.Inv f'
  | [], f, f', hi, h => by cases h; exact hi
  | op :: ops, f, f', hi, h => by
    unfold performAll at h
    split at h
    · rename_i f1 h1; exact performAll_inv hP ops f1 f' (F.perform_inv hP hi op h1) h
    · cases h

theorem reached_inv (hP : F.prog.Ordered) {vals : Nat → V} {ops : List (Op V)} {f : FState V}
    (h : F.performAll (start vals) ops = .ok f) : F.Inv f :=
  F.performAll_inv hP ops _ _ (fun _ h => by cases h) h

/-- **component.name.evaluation, "when the element is instantiated"**: after any operations, a flush
    that creates an instance of the fragment (its block is rendered for the first time or again, or a
    key changed: `keeps` is `none` and the gate is open) shows in each static element the value
    that its expression has with the values that the variables have then, not with those that they
    had when the component was instantiated. -/
theorem static_at_instantiation {f f' : FState V} (hk : F.keeps f = none)
    (hg : F.gateAt f.vals ≠ none) (h : F.render f = .ok f') :
    f'.made = f.made + 1 ∧ ∃ L, f'.live = some L ∧ L.born = f.vals ∧
      ∀ e el, F.prog.els[e]? = some el → dyn F.prog e = false →
        F.ShowsAt f.vals el (L.state.shown e) := by
  obtain ⟨-, ⟨L, S, hk', -⟩ | ⟨k, S, -, -, hm, hl, hn⟩ | ⟨hg', -⟩⟩ := F.render_cases h
  · rw [hk] at hk'; cases hk'
  · exact ⟨hn, _, hl, rfl, fun e el he hd => F.mount_shows hm he hd⟩
  · exact absurd hg' hg

/-- **component.dynamic.static, in a fragment**: while the instance of the fragment is kept (every
    assignment, and every flush for which `keeps` gives it), its static elements keep what they
    show, whatever is assigned. -/
theorem static_kept {f f' : FState V} {L : Live V} (hl : f.live = some L) (op : Op V)
    (hk : op = .flush → F.keeps f = some L) (h : F.perform f op = .ok f') :
    f'.made = f.made ∧ ∃ L', f'.live = some L' ∧ L'.born = L.born ∧
      ∀ e, dyn F.prog e = false → L'.state.shown e = L.state.shown e := by
  cases op with
  | set i v =>
    cases h
    refine ⟨rfl, { L with state :=
      { L.state with st := SvelteReactivity.set (graph F.prog) L.state.st i v } }, ?_, rfl,
      fun _ _ => rfl⟩
    dsimp only
    rw [hl, Option.map_some]
  | flush =>
    obtain ⟨-, ⟨L1, S, hk', hf, hl', hn⟩ | ⟨k, S, hk', -⟩ | ⟨hg', -⟩⟩ := F.render_cases h
    · rw [hk rfl] at hk'; cases hk'
      refine ⟨hn, _, hl', rfl, fun e hd => ?_⟩
      show S.shown e = _
      rw [(flush_eq F.prog hf).2.1]; unfold refresh; rw [hd]; rfl
    · rw [hk rfl] at hk'; cases hk'
    · have := hk rfl
      unfold keeps at this; rw [hg'] at this; cases this

/-- **component.name.evaluation, component.dynamic.static**: in every state that operations reach, a
    static element of the current instance of a fragment shows the value that its expression had
    when that instance was created. -/
theorem static_reached (hP : F.prog.Ordered) {vals : Nat → V} {ops : List (Op V)} {f : FState V}
    (h : F.performAll (start vals) ops = .ok f) {L : Live V} (hl : f.live = some L) {e : Nat}
    {el : Elem} (he : F.prog.els[e]? = some el) (hd : dyn F.prog e = false) :
    F.ShowsAt L.born el (L.state.shown e) :=
  (F.reached_inv hP h L hl).2.2 e el he hd

/-- **component.dynamic.reactive, component.name.evaluation, in a fragment**: after any operations
    and a completed flush, a dynamic element of the current instance of a fragment, whether the
    flush created the instance or kept it, shows the value of its expression for the current values
    of all signals (and, for the variables that are no signals, the values at its last
    evaluation). -/
theorem fragment_dynamic (hP : F.prog.Ordered) {vals : Nat → V} {ops : List (Op V)}
    {f f' : FState V} (h : F.performAll (start vals) ops = .ok f) (hr : F.render f = .ok f')
    {L : Live V} (hl : f'.live = some L) {e : Nat} {el : Elem} (he : F.prog.els[e]? = some el)
    (hd : dyn F.prog e = true) :
    ∃ v, el.value F.prog.O F.prog.W (trueVal (graph F.prog) ⟨f'.vals, fun _ => 0⟩)
        (L.state.shown e).at_.val = .ok v ∧
      (L.state.shown e).val = some v ∧ Shows F.prog.O (L.state.shown e) v := by
  have hi := F.reached_inv hP h
  have hs := (F.render_inv hP hi hr L hl).2.1
  rw [← trueVal_vals (graph F.prog) (a := L.state.st.src) (b := ⟨f'.vals, fun _ => 0⟩) hs]
  have hlt : e < F.prog.els.length := by
    rcases Nat.lt_or_ge e F.prog.els.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  have key : ∀ (S0 S : State V), Calm (graph F.prog) S0.st → flush F.prog S0 = .ok S →
      Good F.prog S → ∃ v, el.value F.prog.O F.prog.W (trueVal (graph F.prog) S.st.src)
        (S.shown e).at_.val = .ok v ∧ (S.shown e).val = some v ∧ Shows F.prog.O (S.shown e) v := by
    intro S0 S hc hf hg
    obtain ⟨v, h1, h2, h3, h4⟩ := hg.follows e hlt hd
    refine ⟨v, ?_, h2, h3⟩
    have hc := output_current (graph_blocks F.prog hP) hc _ (flush_eq F.prog hf).1 hlt h4
    rw [blockProg_dyn F.prog he hd] at hc
    unfold valueAt at h1
    rw [he] at h1
    exact hc.symm.trans h1
  obtain ⟨-, ⟨L1, S, hk, hf, hl', -⟩ | ⟨k, S, -, -, hm, hl', -⟩ | ⟨-, hl', -⟩⟩ := F.render_cases hr
  · rw [hl'] at hl; cases hl
    have hg := (hi L1 (F.keeps_live hk)).1
    exact key _ _ hg.calm hf (perform_good F.prog hP hg .flush hf)
  · rw [hl'] at hl; cases hl
    have hg := mount_good F.prog hP hm
    unfold mount at hm
    dsimp only at hm
    split at hm
    · cases hm
    · exact key _ _ (Calm.init (graph_blocks F.prog hP) f.vals) hm hg
  · rw [hl'] at hl; cases hl

/-- The flush of a fragment completes when no expression of its elements throws: that of a static
    element with the current values, that of a dynamic one with any (`flush_completes`). -/
theorem render_completes (hP : F.prog.Ordered) (hn : F.prog.NoThrow) {f : FState V} (hi : F.Inv f)
    (hs : firstError F.prog ⟨f.vals, fun _ => 0⟩
      ((List.range F.prog.els.length).filter (fun e => !dyn F.prog e)) = none) :
    ∃ f', F.render f = .ok f' := by
  unfold render
  split
  · rename_i L hk
    obtain ⟨S, h⟩ := flush_completes F.prog hP hn (hi L (F.keeps_live hk)).1
    rw [h]; exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · have : ∃ S, mount F.prog f.vals = .ok S := by
        unfold mount
        dsimp only
        rw [show firstError F.prog (SvelteReactivity.init (graph F.prog) f.vals).src _ = none from hs]
        dsimp only
        exact flush_completes_calm F.prog hP hn (Calm.init (graph_blocks F.prog hP) f.vals)
      obtain ⟨S, h⟩ := this
      rw [h]; exact ⟨_, rfl⟩

end Frag

end SvelteRender.Pkg15Components03
