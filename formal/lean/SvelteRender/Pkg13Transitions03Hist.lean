/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: what a history says (sec-transition-functions).

  A history is newest first. `Ok C h e` says when the event `e` may follow the history `h`, only in terms of `h`
  and of the program, and `Next h e` says what must follow a request of a transition or a call of a transition
  function. `Valid C h` says both for every event of `h`. `Pkg13Transitions03Inv.lean` and
  `Pkg13Transitions03Reach.lean` prove it for the history of every reachable state.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions03

open SvelteRender.MotionU (Val UDir)

/-- The value of variable `v`: that of its last write (sec-get). -/
def valOf : List Ev → Nat → Val
  | [], _ => []
  | .write w x :: h, v => if w = v then x else valOf h v
  | _ :: h, v => valOf h v

/-- [[Config]] of manager `m` (sec-transition-config-reuse), as the number of the call that it was obtained
    from: it is set by a call, and emptied by the end of an intro and by TransitionOut of a manager without
    outro. -/
def cfgOf : List Ev → Nat → Option Nat
  | [], _ => none
  | .call m' c :: h, m => if m' = m then (if c.ret = .throws then none else some c.cid) else cfgOf h m
  | .introEnd m' _ :: h, m => if m' = m then none else cfgOf h m
  | .request m' _ d i :: h, m => if m' = m ∧ i = false ∧ d.isOut = false then none else cfgOf h m
  | _ :: h, m => cfgOf h m

/-- The last run of manager `m`, with its direction. -/
def lastRun : List Ev → Nat → Option (Nat × Bool)
  | [], _ => none
  | .run r m' i _ :: h, m => if m' = m then some (r, i) else lastRun h m
  | _ :: h, m => lastRun h m

/-- The number of calls of transition functions. -/
def ncalls : List Ev → Nat
  | [] => 0
  | .call _ _ :: h => ncalls h + 1
  | _ :: h => ncalls h

/-- The number of calls of the deferred configuration of run `r`. -/
def ndef : List Ev → Nat → Nat
  | [], _ => 0
  | .deferred r' _ _ :: h, r => if r' = r then ndef h r + 1 else ndef h r
  | _ :: h, r => ndef h r

/-- The events of the current flush (sec-flush). -/
def seg : List Ev → List Ev
  | [] => []
  | .flushStart :: _ => []
  | e :: h => e :: seg h

/-- The events since the flush started to drain the microtask queue. -/
def sinceDrain : List Ev → List Ev
  | [] => []
  | .drain :: _ => []
  | e :: h => e :: sinceDrain h

/-- Whether a directive has a transition in the direction (sec-transition-manager: [[Intro]], [[Outro]]). -/
def app (d : UDir) (intro : Bool) : Bool := if intro then d.isIn else d.isOut

/-- The current flush has inserted or selected again (`intro`), or is removing, content with element `el`. -/
def Marker (h : List Ev) (el : Nat) : Bool → Prop
  | true => ∃ es ms, el ∈ es ∧ (.insert es ms ∈ seg h ∨ .resume es ms ∈ seg h)
  | false => ∃ es ms, el ∈ es ∧ .pause es ms ∈ seg h

/-- No transition function has thrown. -/
def NoThrow (h : List Ev) : Prop := ∀ m c, .call m c ∈ h → c.ret ≠ .throws

/-! ## The meaning of a parameters expression -/

/-- The value of a derived function when the state variables have the values `env`
    (sec-annex-d-lean-values: `trueVal` of the reactivity machine for a derived of the root component). -/
def denD (globs : List DExp) (env : Nat → Val) : DExp → Val
  | .lit v => v
  | .src v => env v
  | .der d => SvelteReactivity.trueVal (graphOf globs) ⟨env, fun _ => 0⟩ (.der d)
  | .add a b => addV (denD globs env a) (denD globs env b)

/-- The value of a parameters expression when the state variables have the values `env`. -/
def denP (globs locs : List DExp) (env : Nat → Val) : PExp → Val
  | .lit v => v
  | .src v => env v
  | .der d => denD globs env (.der d)
  | .loc d => denD globs env (locs.getD d (.lit []))
  | .add a b => addV (denP globs locs env a) (denP globs locs env b)

variable {F : Type}

/-- The value of a parameters expression when the state variables have the values `env` and the deriveds of the
    element's component the values `σ`. -/
def denPW (globs : List DExp) (env : Nat → Val) (σ : Nat → Val) : PExp → Val
  | .lit v => v
  | .src v => env v
  | .der d => denD globs env (.der d)
  | .loc d => σ d
  | .add a b => addV (denPW globs env σ a) (denPW globs env σ b)

theorem denPW_congr {globs locs : List DExp} {env σ : Nat → Val} : ∀ (e : PExp),
    (∀ l ∈ e.locs, σ l = denD globs env (locs.getD l (.lit []))) → denPW globs env σ e = denP globs locs env e
  | .lit _, _ => rfl
  | .src _, _ => rfl
  | .der _, _ => rfl
  | .loc d, h => h d (by simp [PExp.locs])
  | .add a b, h => by
    simp only [denPW, denP]
    rw [denPW_congr a (fun l hl => h l (by simp [PExp.locs, hl])), denPW_congr b (fun l hl => h l (by simp [PExp.locs, hl]))]

/-- The last value of the derived `l` of the component of element `el` (derived.inert.paused): the value that it had
    in the last call of a transition function for `el` whose parameters expression reads it. An intro evaluates it;
    an outro, which pauses its owner, evaluates it only if nothing has read it before. -/
def lastLoc (C : Ctx F) : List Ev → Nat → Nat → Option Val
  | [], _, _ => none
  | .call m _ :: h, el, l =>
    match h.head? with
    | some (.request m' el' dir i) =>
      if (m' = m ∧ el' = el) ∧ l ∈ (C.par dir).locs then
        some ((if i then none else lastLoc C h el l).getD (denD C.globs (valOf h) (C.locs.getD l (.lit []))))
      else lastLoc C h el l
    | _ => lastLoc C h el l
  | _ :: h, el, l => lastLoc C h el l

/-- The value of the derived `l` of the component of element `el` for a request after the history `h`: its current
    value, but for an outro its last value, if it has one. -/
def locVal (C : Ctx F) (h : List Ev) (el : Nat) (i : Bool) (l : Nat) : Val :=
  (if i then none else lastLoc C h el l).getD (denD C.globs (valOf h) (C.locs.getD l (.lit [])))

/-- A transition function was called before for element `el`, by a request of a directive whose parameters
    expression reads the derived `d` of the element's component, and the derived had the value `v` then. -/
def ReadBefore (C : Ctx F) (h : List Ev) (el d : Nat) (v : Val) : Prop :=
  ∃ h1 h2 m c dir i, h = h1 ++ .call m c :: .request m el dir i :: h2 ∧ d ∈ (C.par dir).locs ∧
    v = denD C.globs (valOf h2) (C.locs.getD d (.lit []))

theorem ReadBefore.cons {C : Ctx F} {h : List Ev} {el d : Nat} {v : Val} (r : ReadBefore C h el d v) (e : Ev) :
    ReadBefore C (e :: h) el d v := by
  obtain ⟨h1, h2, m, c, dir, i, e1, e2⟩ := r
  exact ⟨e :: h1, h2, m, c, dir, i, by rw [e1]; rfl, e2⟩

/-- A last value was read by an earlier call. -/
theorem lastLoc_read {C : Ctx F} : ∀ {h : List Ev} {el l : Nat} {v : Val}, lastLoc C h el l = some v → ReadBefore C h el l v
  | [], _, _, _, e => by cases e
  | .call m c :: h, el, l, v, e => by
    unfold lastLoc at e
    split at e
    · rename_i m' el' dir i hh
      obtain ⟨h', rfl⟩ : ∃ h', h = .request m' el' dir i :: h' := by
        cases h with
        | nil => cases hh
        | cons a h' => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨h', by rw [hh]⟩
      split at e
      · rename_i hc
        obtain ⟨⟨rfl, rfl⟩, hl⟩ := hc
        cases hq : (if i then none else lastLoc C (.request m' el' dir i :: h') el' l) with
        | none => rw [hq] at e; cases e; exact ⟨[], h', _, c, dir, i, rfl, hl, rfl⟩
        | some w =>
          rw [hq] at e; cases e
          split at hq
          · cases hq
          · exact (lastLoc_read hq).cons _
      · exact (lastLoc_read e).cons _
    · exact (lastLoc_read e).cons _
  | .flushStart :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .flushEnd :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .write _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .insert _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .pause _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .resume _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .request _ _ _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .run _ _ _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .drain :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .deferred _ _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _
  | .introEnd _ _ :: h, _, _, _, e => (lastLoc_read (h := h) e).cons _

/-- The second argument `c.arg` for the value `c.raw` of the parameters expression
    (sec-gettransitionconfiguration step 3.c): a new object without properties for `undefined` and `null`. -/
def ArgOk (h : List Ev) (c : Call) : Prop :=
  (nullish c.raw = false → c.arg = .val c.raw) ∧
  (nullish c.raw = true → ∃ id, c.arg = .obj id ∧ c.props = [] ∧ ∀ m' c', .call m' c' ∈ h → c'.arg ≠ .obj id)

/-- What a call of the transition function of manager `m`, requested by `request m el d i` after the history
    `h`, must be (sec-gettransitionconfiguration). The value of the parameters expression is its meaning for
    the current values; an outro reads the last value of a derived of the content that has one (`locVal`,
    derived.inert.paused). -/
def CallOk (C : Ctx F) (h : List Ev) (el : Nat) (d : UDir) (i : Bool) (c : Call) : Prop :=
  c.el = el ∧ c.fn = (valOf h d.fnVar).headD 0 ∧ c.dir = dirOf d ∧ c.inDoc = true ∧
  c.raw = denPW C.globs (valOf h) (locVal C h el i) (C.par d) ∧
  ArgOk h c ∧ c.cid = ncalls h ∧ c.ret = C.ret c.fn c.arg

/-- What a flush has done when it ends, unless a transition function has thrown: every scheduled intro and every
    outro of removed content has been requested. -/
def Live (h : List Ev) : Prop :=
  NoThrow h → (∀ es ms, .insert es ms ∈ seg h → ∀ m ∈ ms, ∃ el d, .request m el d true ∈ seg h) ∧
    (∀ es ms, .pause es ms ∈ seg h → ∀ m ∈ ms, ∃ el d, .request m el d false ∈ seg h)

/-- When the event may follow the history (see the head of the file). -/
def Ok (C : Ctx F) (h : List Ev) : Ev → Prop
  | .request _ el _ i => Marker h el i ∧ NoThrow h
  | .call m c => ∃ el d i h', h = .request m el d i :: h' ∧ app d i = true ∧ cfgOf h' m = none ∧
      CallOk C h' el d i c
  | .run r m i cid => cfgOf h m = some cid ∧ (∀ r' m' i' c', .run r' m' i' c' ∈ h → r' < r) ∧
      ∃ el d h', app d i = true ∧ (h = .request m el d i :: h' ∨ ∃ c, h = .call m c :: .request m el d i :: h')
  | .deferred r i k => .drain ∈ seg h ∧
      (∀ e ∈ sinceDrain h, (∀ m el d i, e ≠ .request m el d i) ∧ (∀ r m i c, e ≠ .run r m i c) ∧ e ≠ .flushEnd) ∧
      ndef h r = 0 ∧
      ∃ m cid a b, .run r m i cid ∈ seg h ∧ (∃ m' c, .call m' c ∈ h ∧ c.cid = cid ∧ c.ret = .deferred a b) ∧
        k = if i then a else b
  | .introEnd m r => lastRun h m = some (r, true)
  | .flushEnd => Live h
  | _ => True

/-- What must follow a request and a call (sec-transitionin, sec-transitionout,
    sec-gettransitionconfiguration). -/
def Next : List Ev → Ev → Prop
  | .request m _ d i :: h, e => app d i = true → (cfgOf h m = none → ∃ c, e = .call m c) ∧
      (∀ cid, cfgOf h m = some cid → ∃ r, e = .run r m i cid)
  | .call m c :: h, e => c.ret ≠ .throws → ∃ r el d i h', h = .request m el d i :: h' ∧ e = .run r m i c.cid
  | _, _ => True

/-- Every event of the history was allowed, and what had to follow did. -/
def Valid (C : Ctx F) : List Ev → Prop
  | [] => True
  | e :: h => Ok C h e ∧ Next h e ∧ Valid C h

/-- Nothing is outstanding: the last event is not a request or a call that something must follow. -/
def Ready (h : List Ev) : Prop := ∀ e, Next h e

/-! ## Facts about histories -/

theorem Valid.split {C : Ctx F} : ∀ {post : List Ev} {e : Ev} {pre : List Ev}, Valid C (post ++ e :: pre) →
    Ok C pre e ∧ Next pre e ∧ Valid C pre
  | [], _, _, h => h
  | _ :: post, _, _, h => Valid.split (post := post) h.2.2

/-- What follows an event. -/
theorem Valid.next {C : Ctx F} {post : List Ev} {e e' : Ev} {pre : List Ev}
    (h : Valid C (post ++ e' :: e :: pre)) : Next (e :: pre) e' := h.split.2.1

theorem seg_sub {h : List Ev} {e : Ev} (he : e ∈ seg h) : e ∈ h := by
  induction h with
  | nil => exact he
  | cons a h ih =>
    cases a <;> simp only [seg, List.mem_cons, List.not_mem_nil] at he ⊢ <;>
      first | exact he.elim (Or.inl) (fun x => .inr (ih x)) | exact he.elim

theorem seg_append (p h : List Ev) (hp : .flushStart ∉ p) : seg (p ++ h) = p ++ seg h := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at hp
    cases a <;> simp_all [seg]

end SvelteRender.Pkg13Transitions03
