/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: declaration tags whose initializers contain `await`
  (sec-declaration-tag-runtime, `experimental.async`).

  * `Ini`: the evaluation of an initializer, given by what it reads and awaits; what it does after a read or an
    `await` is an arbitrary function of the result, since JavaScript itself is not modelled. `$derived(e)` has the
    code of `e`;
  * `Inst`: an instance of a fragment with declaration tags, whose declarators are evaluated one after the other. It
    belongs to a component, whose contexts it sees;
  * `Der`: a derived that a declarator creates (sec-async-derived), with the reads of its latest evaluation;
  * `W.amb`: the global variable of the runtime for the component context and the active effect: the instance to which they
    belong, or nothing. An `await` leaves it to other code (the event `other`), and the resumption sets it to what it was
    before the `await`;
  * `step`: what can happen: an instance is created or destroyed, a promise is fulfilled, a suspended evaluation goes on,
    state changes. The events come in any order; `Reach` contains the states after any of them.

  Simplifications: a promise is given by its request (the same request gives the same promise) and is not rejected; the
  texts of a derived change when its value arrives, not together with the other changes of its batch (sec-async-batches);
  a binding of `$state(await e)` is one of `await e`, since nothing assigns to it here.
-/
import SvelteAsync.Basic

namespace SvelteAsync.Pkg10TemplateTags12

set_option autoImplicit false

/-- The evaluation of an initializer: `ret v`: its value; `sig i`: the read of the state variable `i` of the component;
    `var x`: the read of the binding of the declarator number `x` of the fragment; `ctx key`: `getContext(key)`;
    `await q`: `await load(q)`, the suspension until the promise of the request `q` is fulfilled. -/
inductive Ini (V : Type) where
  | ret (v : V)
  | sig (i : Nat) (k : V → Ini V)
  | var (x : Nat) (k : V → Ini V)
  | ctx (key : Nat) (k : Option V → Ini V)
  | await (q : V) (k : V → Ini V)

/-- A declarator: without a rune (decl.await.once), or with `$derived` (decl.await.derived). -/
inductive Decl (V : Type) where
  | plain (c : Ini V)
  | derived (c : Ini V)

/-- The errors of an evaluation: a read of a binding that is not initialized (decl.tdz); `getContext` without a component
    context (`lifecycle_outside_component`); an async derived without an active effect (`async_derived_orphan`). -/
inductive Er where
  | tdz
  | outside
  | orphan
  deriving DecidableEq, Repr

/-- What an evaluation does: `start q` is the call `load(q)` of an `await`, `got q v` the resumption with its value. -/
inductive Act (V : Type) where
  | begin
  | sig (i : Nat) (v : V)
  | var (x : Nat) (v : V)
  | ctx (key : Nat) (r : Option V)
  | start (q : V)
  | got (q v : V)
  deriving DecidableEq, Repr

/-- Whose evaluation: the declarator `x` without a rune of the instance `i`, or the derived `j`. -/
inductive Who where
  | ini (i x : Nat)
  | der (j : Nat)
  deriving DecidableEq, Repr

/-- Where an evaluation is: at a code, or suspended at an `await`. -/
inductive Pos (V : Type) where
  | at (c : Ini V)
  | wait (q : V) (k : V → Ini V)

/-- How a synchronous part of an evaluation ends: with the value, at an `await`, or with an error. -/
inductive End (V : Type) where
  | ret (v : V)
  | wait (q : V) (k : V → Ini V)
  | fail (e : Er)

section
variable {V : Type}

/-- The synchronous execution of a code until its end or an `await`: `S` are the state variables, `B` the bindings of the
    fragment, and `G` the contexts of the component to which the current component context belongs, if there is one. -/
def exec (S : Nat → V) (B : Nat → Option V) (G : Option (Nat → Option V)) : Ini V → List (Act V) × End V
  | .ret v => ([], .ret v)
  | .sig i k => let r := exec S B G (k (S i)); (.sig i (S i) :: r.1, r.2)
  | .var x k => match B x with
    | none => ([], .fail .tdz)
    | some v => let r := exec S B G (k v); (.var x v :: r.1, r.2)
  | .ctx key k => match G with
    | none => ([], .fail .outside)
    | some m => let r := exec S B G (k (m key)); (.ctx key (m key) :: r.1, r.2)
  | .await q k => ([.start q], .wait q k)
end

/-- What a name is bound to: a value, or a derived. -/
inductive Bnd (V : Type) where
  | val (v : V)
  | der (j : Nat)

/-- What an instance is doing: its evaluation is suspended at an `await` of a declarator without a rune, or until the
    derived `j` has its first value; it has evaluated all its declarators; it has stopped, since it was destroyed while it
    was suspended; or an evaluation has thrown. `saved` is the
    context and the effect before the `await`. -/
inductive Cur (V : Type) where
  | wait (q : V) (k : V → Ini V) (saved : Option Nat)
  | waitD (j : Nat) (saved : Option Nat)
  | fin
  | stop
  | fail (e : Er)

/-- An instance of a fragment: its declarators; the contexts of its component; whether it is not destroyed; the bindings
    that are initialized, in order; the texts of the document that show them; and what it is doing. -/
structure Inst (V : Type) where
  decls : List (Decl V)
  map : Nat → Option V
  alive : Bool := true
  binds : List (Bnd V) := []
  dom : List V := []
  cur : Cur V

/-- The state of the latest evaluation of a derived: it has to start; it is suspended; it has given a value; or it has
    thrown. -/
inductive Stage (V : Type) where
  | ready
  | wait (q : V) (k : V → Ini V)
  | done (v : V)
  | fail (e : Er)

/-- A derived: the instance whose effect owns it; the instance in whose scope its code is, and the number of its declarator
    there; its code; what its latest evaluation has done; and its value, if it has had one. -/
structure Der (V : Type) where
  own : Nat
  inst : Nat
  idx : Nat
  code : Ini V
  acts : List (Act V) := []
  stage : Stage V := .ready
  val : Option V := none

/-- The state of the runtime. `tbl` has the values of the fulfilled promises. -/
structure W (V : Type) where
  src : Nat → V
  tbl : V → Option V
  insts : Nat → Option (Inst V)
  ders : Nat → Option (Der V)
  ni : Nat
  nd : Nat
  amb : Option Nat
  log : List (Who × Act V)

section
variable {V : Type} [DecidableEq V]

/-- The state before anything has happened. -/
def init (src : Nat → V) : W V := ⟨src, fun _ => none, fun _ => none, fun _ => none, 0, 0, none, []⟩

/-- Change the instance `i`. -/
def W.upd (w : W V) (i : Nat) (f : Inst V → Inst V) : W V :=
  { w with insts := fun a => if a = i then (w.insts a).map f else w.insts a }

/-- Put the derived `j`. -/
def W.putD (w : W V) (j : Nat) (D : Der V) : W V := { w with ders := fun a => if a = j then some D else w.ders a }

/-- Create an instance. -/
def W.newI (w : W V) (I : Inst V) : W V :=
  { w with ni := w.ni + 1, insts := fun a => if a = w.ni then some I else w.insts a }

/-- Create a derived. -/
def W.newD (w : W V) (D : Der V) : W V :=
  { w with nd := w.nd + 1, ders := fun a => if a = w.nd then some D else w.ders a }

/-- Write what an evaluation does to the log. -/
def W.acts (w : W V) (o : Who) (as : List (Act V)) : W V := { w with log := w.log ++ as.map fun a => (o, a) }

/-- The current value of the binding `x` of the instance `i`, if it is initialized. -/
def W.bindVal (w : W V) (i x : Nat) : Option V := match (w.insts i).bind (·.binds[x]?) with
  | some (.val v) => some v
  | some (.der j) => (w.ders j).bind (·.val)
  | none => none

/-- The contexts that `getContext` sees. -/
def W.ctxs (w : W V) : Option (Nat → Option V) := (w.amb.bind w.insts).map (·.map)

/-- Set the component context and the active effect. -/
def W.enter (w : W V) (a : Option Nat) : W V := { w with amb := a }

/-- Execute a code in the scope of the instance `i`. -/
def W.exec (w : W V) (i : Nat) (c : Ini V) : List (Act V) × End V :=
  Pkg10TemplateTags12.exec w.src (w.bindVal i) w.ctxs c

/-- Initialize the next binding of the instance `i`; the text that shows it is created with its value `v`. -/
def W.bindNext (w : W V) (i : Nat) (b : Bnd V) (v : V) : W V :=
  w.upd i fun I => { I with binds := I.binds ++ [b], dom := I.dom ++ [v] }

/-- The derived for a synchronous part `r` of its evaluation, after the actions `as`. -/
def Der.after (D : Der V) (as : List (Act V)) (r : List (Act V) × End V) : Der V := match r.2 with
  | .ret v => { D with acts := as ++ r.1, stage := .done v, val := some v }
  | .wait q k => { D with acts := as ++ r.1, stage := .wait q k }
  | .fail e => { D with acts := as ++ r.1, stage := .fail e }

/-- Evaluate the declarators `ds` of the instance `i`, the next of which has the number `x`, in order, until one of them
    suspends (decl.await.context: the context and the effect are those of `w.amb`). A derived is created in the active
    effect, evaluated at once, and awaited until its first value (sec-async-derived-runtime). -/
def go (i : Nat) : Nat → List (Decl V) → W V → W V
  | _, [], w => w.upd i ({ · with cur := .fin })
  | x, .plain c :: ds, w =>
    let r := w.exec i c
    let w1 := w.acts (.ini i x) (.begin :: r.1)
    match r.2 with
    | .ret v => go i (x + 1) ds (w1.bindNext i (.val v) v)
    | .wait q k => w1.upd i ({ · with cur := .wait q k w.amb })
    | .fail e => w1.upd i ({ · with cur := .fail e })
  | x, .derived c :: ds, w => match w.amb with
    | none => w.upd i ({ · with cur := .fail .orphan })
    | some o =>
      let r := w.exec i c
      let w1 := (w.acts (.der w.nd) (.begin :: r.1)).newD (Der.after ⟨o, i, x, c, [], .ready, none⟩ [] r)
      match r.2 with
      | .ret v => go i (x + 1) ds (w1.bindNext i (.der w.nd) v)
      | .wait _ _ => w1.upd i ({ · with cur := .waitD w.nd w.amb })
      | .fail e => w1.upd i ({ · with cur := .fail e })

/-- The declarators that remain. -/
def Inst.rest (I : Inst V) : List (Decl V) := I.decls.drop (I.binds.length + 1)

/-- The following declarators of the instance `i`, which was `I` when it was suspended, are evaluated, unless it has been
    destroyed (decl.await.destroyed). A declarator is a tag of its own here: this machine also leaves out the remaining
    declarators of the suspended tag, which is implementation-defined. -/
def cont (i : Nat) (I : Inst V) (w : W V) : W V :=
  if I.alive then go i (I.binds.length + 1) I.rest w else w.upd i ({ · with cur := .stop })

/-- A suspended instance goes on, if what it awaits has a value: the context and the effect are restored
    (decl.await.context), then the rest of the initializer and the following declarators are evaluated. In an
    instance that has been destroyed only the rest of the initializer is: nothing stops a suspended function. -/
def resume (i : Nat) (w : W V) : W V := match w.insts i with
  | none => w
  | some I =>
    match I.cur with
      | .wait q k saved => match w.tbl q with
        | none => w
        | some v =>
          let w0 := w.enter saved
          let r := w0.exec i (k v)
          let w1 := w0.acts (.ini i I.binds.length) (.got q v :: r.1)
          let w2 := match r.2 with
            | .ret v => cont i I (w1.bindNext i (.val v) v)
            | .wait q k => w1.upd i ({ · with cur := .wait q k saved })
            | .fail e => w1.upd i ({ · with cur := .fail e })
          w2.enter none
      | .waitD j saved => match (w.ders j).bind (·.val) with
        | none => w
        | some v => (cont i I ((w.enter saved).bindNext i (.der j) v)).enter none
      | _ => w

/-- Whether the latest evaluation of the derived `D` read what `p` says. -/
def Der.reads (D : Der V) (p : Act V → Bool) : Bool := D.acts.any p

/-- The deriveds that read what `p` says have to be evaluated again (sec-async-derived). -/
def W.invalidate (w : W V) (p : Der V → Act V → Bool) : W V :=
  { w with ders := fun j => (w.ders j).map fun D => if D.reads (p D) then { D with acts := [], stage := .ready } else D }

/-- Whether the act of a derived is a read of the derived `j`. -/
def W.readsDer (w : W V) (j : Nat) (D : Der V) : Act V → Bool
  | .var x _ => match (w.insts D.inst).bind (·.binds[x]?) with
    | some (.der j') => j' = j
    | _ => false
  | _ => false

/-- The texts that show the derived `j` get the value `v`. -/
def W.texts (w : W V) (j : Nat) (v : V) : W V :=
  { w with insts := fun i => (w.insts i).map fun I => { I with
      dom := List.zipWith (fun b u => match b with
        | .der j' => if j' = j then v else u
        | .val _ => u) I.binds I.dom } }

/-- The derived `j` has the new value `v`: the texts that show it are updated, and the deriveds that read it have to be
    evaluated again. -/
def W.deliver (w : W V) (j : Nat) (v : V) : W V := (w.texts j v).invalidate (w.readsDer j)

/-- A synchronous part of the evaluation of the derived `D`, number `j`, that starts with the code `c` after the actions
    `as`: it runs in the context and the effect to which the derived belongs. -/
def runD (j : Nat) (D : Der V) (as : List (Act V)) (a : Act V) (c : Ini V) (w : W V) : W V :=
  let r := (w.enter (some D.own)).exec D.inst c
  let w1 := (w.acts (.der j) (a :: r.1)).putD j (D.after as r)
  match r.2 with
  | .ret v => if D.val = some v then w1 else w1.deliver j v
  | _ => w1

/-- The evaluation of the derived `j` starts again or goes on, if it can. -/
def resumeD (j : Nat) (w : W V) : W V := match w.ders j with
  | none => w
  | some D =>
    if ((w.insts D.own).map (·.alive)).getD false then match D.stage with
      | .ready => (runD j D [] .begin D.code w).enter none
      | .wait q k => match w.tbl q with
        | some v => (runD j D (D.acts ++ [.got q v]) (.got q v) (k v) w).enter none
        | none => w
      | _ => w
    else w

/-- What can happen: an instance of a fragment with the declarators `ds` is created in a component with the contexts `m`; the
    promise of the request `q` is fulfilled with `v`; an instance or a derived goes on; a state variable changes; an instance
    is destroyed; other code runs, which leaves any context and effect. -/
inductive Ev (V : Type) where
  | create (ds : List (Decl V)) (m : Nat → Option V)
  | settle (q v : V)
  | resume (i : Nat)
  | resumeD (j : Nat)
  | write (s : Nat) (v : V)
  | destroy (i : Nat)
  | other (a : Option Nat)

/-- One event. -/
def step (w : W V) : Ev V → W V
  | .create ds m =>
    (go w.ni 0 ds ((w.newI ⟨ds, m, true, [], [], .fin⟩).enter (some w.ni))).enter none
  | .settle q v => if (w.tbl q).isSome then w else { w with tbl := fun p => if p = q then some v else w.tbl p }
  | .resume i => resume i w
  | .resumeD j => resumeD j w
  | .write s v => if w.src s = v then w else
      W.invalidate { w with src := fun a => if a = s then v else w.src a } fun _ a => match a with
        | .sig i _ => i = s
        | _ => false
  | .destroy i => w.upd i ({ · with alive := false })
  | .other a => { w with amb := a }

/-- The states after any events, in any order. -/
inductive Reach (src : Nat → V) : W V → Prop where
  | init : Reach src (Pkg10TemplateTags12.init src)
  | step {w : W V} (e : Ev V) : Reach src w → Reach src (step w e)

/-! ## The schedule of the executable -/

/-- Whether the instance `i` can go on. -/
def W.canResume (w : W V) (i : Nat) : Bool := match w.insts i with
  | some I => match I.cur with
    | .wait q _ _ => (w.tbl q).isSome
    | .waitD j _ => ((w.ders j).bind (·.val)).isSome
    | _ => false
  | none => false

/-- Whether the derived `j` can go on. -/
def W.canResumeD (w : W V) (j : Nat) : Bool := match w.ders j with
  | some D => ((w.insts D.own).map (·.alive)).getD false && match D.stage with
    | .ready => true
    | .wait q _ => (w.tbl q).isSome
    | _ => false
  | none => false

/-- The next event that needs no input: deriveds in the order of their creation, then instances. -/
def W.next (w : W V) : Option (Ev V) := match (List.range w.nd).find? w.canResumeD with
  | some j => some (.resumeD j)
  | none => ((List.range w.ni).find? w.canResume).map .resume

/-- Everything that follows without an input. -/
def drain : Nat → W V → W V
  | 0, w => w
  | n + 1, w => match w.next with
    | some e => drain n (step w e)
    | none => w

theorem drain_reach {src : Nat → V} : ∀ (n : Nat) {w : W V}, Reach src w → Reach src (drain n w)
  | 0, _, h => h
  | n + 1, w, h => by
    unfold drain
    split
    · exact drain_reach n (.step _ h)
    · exact h
end

end SvelteAsync.Pkg10TemplateTags12
