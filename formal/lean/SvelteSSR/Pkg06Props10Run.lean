/-
  Annex D.7 (SvelteSSR), package 06-props-10: what every part of a server render does to the state
  (sec-server-rendering). `Go pre p X s Δ s'` relates two states and the events `Δ` between them: the trace
  determines the variables (`replay`), the identifiers that instances get have consecutive numbers, every event satisfies `X`,
  and the flag that asks for another rendering of the instance `p` says whether a binding of `p` was
  assigned. `runs_node` and `runs_comp` prove it for every template and component, for every `X` that the
  events of their code satisfy, so that each theorem chooses its own `X`.
-/
import SvelteSSR.Pkg06Props10

namespace SvelteSSR.Pkg06Props10

/-- What an event does to the variables. -/
def Ev.cells (c : List Val) : Ev → List Val
  | .alloc v => c ++ [v]
  | .write _ a v => c.set a v
  | _ => c

/-- The variables after some events. -/
def replay (c : List Val) (Δ : List Ev) : List Val := Δ.foldl Ev.cells c

theorem replay_append (c : List Val) (a b : List Ev) : replay c (a ++ b) = replay (replay c a) b := by
  simp [replay, List.foldl_append]

theorem replay_cons (c : List Val) (e : Ev) (b : List Ev) : replay c (e :: b) = replay (e.cells c) b := rfl

theorem replay_length (c : List Val) (Δ : List Ev) : c.length ≤ (replay c Δ).length := by
  induction Δ generalizing c with
  | nil => exact Nat.le_refl _
  | cons e Δ ih =>
    rw [replay_cons]
    refine Nat.le_trans ?_ (ih _)
    cases e <;> simp [Ev.cells]

/-- A variable that no event writes keeps its value. -/
theorem replay_get {a : Nat} : ∀ (Δ : List Ev) (c : List Val), a < c.length → (∀ q v, .write q a v ∉ Δ) →
    (replay c Δ)[a]? = c[a]?
  | [], _, _, _ => rfl
  | e :: Δ, c, h, hw => by
    rw [replay_cons, replay_get Δ _ ?_ fun q v hm => hw q v (List.mem_cons_of_mem _ hm)]
    · cases e with
      | alloc v => simp only [Ev.cells]; exact List.getElem?_append_left h
      | write q b v =>
        have : b ≠ a := by rintro rfl; exact hw q v (by simp)
        simp only [Ev.cells]; exact List.getElem?_set_ne this
      | _ => rfl
    · refine Nat.lt_of_lt_of_le h ?_
      have := replay_length c [e]
      exact this

/-- Whether an event asks for another rendering of the instance `p`: a binding of `p` is assigned. -/
def again (p : IPath) : Ev → Bool
  | .wb q _ _ r => r && decide (q = p)
  | _ => false

/-- An event that is not an assignment of a variable, an assignment to a binding, or the start of a
    rendering. -/
def Ev.plain : Ev → Prop
  | .write _ _ _ => False
  | .wb _ _ _ _ => False
  | .render _ => False
  | _ => True

/-- The identifiers that instances get (`$props.id()`), in order. -/
def uids (Δ : List Ev) : List Str := Δ.filterMap fun e => match e with | .uid _ u => some u | _ => none

theorem uids_append (a b : List Ev) : uids (a ++ b) = uids a ++ uids b := List.filterMap_append

/-- What the code of the instance `p`, or of an instance in it, does from the state `s` to the state `s'`
    with the events `Δ`: see the header. -/
structure Go (pre : Option Str) (p : IPath) (X : Ev → Prop) (s : St) (Δ : List Ev) (s' : St) : Prop where
  trace : s'.trace = s.trace ++ Δ
  cells : s'.cells = replay s.cells Δ
  next : s'.nextId = s.nextId + (uids Δ).length
  uids : uids Δ = (List.range' (s.nextId + 1) (uids Δ).length).map (uidOf pre)
  ok : ∀ e ∈ Δ, X e
  wbs : ∀ q k v r, .wb q k v r ∈ Δ → p <:+ q
  settled : .render p ∈ Δ ∨ s'.settled = (s.settled && !Δ.any (again p))

variable {pre : Option Str} {p : IPath} {X : Ev → Prop} {b0 : Nat}

theorem Go.length {s s' : St} {Δ : List Ev} (h : Go pre p X s Δ s') : s.cells.length ≤ s'.cells.length := by
  rw [h.cells]; exact replay_length _ _

theorem Go.refl (s : St) : Go pre p X s [] s :=
  ⟨by simp, rfl, rfl, rfl, by simp, by simp, .inr (by simp)⟩

theorem Go.trans {s s1 s2 : St} {Δ Δ' : List Ev} (h1 : Go pre p X s Δ s1) (h2 : Go pre p X s1 Δ' s2) :
    Go pre p X s (Δ ++ Δ') s2 := by
  refine ⟨by rw [h2.trace, h1.trace, List.append_assoc], by rw [h2.cells, h1.cells, replay_append],
    by rw [h2.next, h1.next, uids_append, List.length_append, Nat.add_assoc], ?_, ?_, ?_, ?_⟩
  · have e := h2.uids
    rw [h1.next, Nat.add_right_comm] at e
    rw [uids_append, List.length_append, ← List.range'_append_1, List.map_append, ← h1.uids, ← e]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h1.ok e he
    · exact h2.ok e he
  · intro q k v r he
    rcases List.mem_append.mp he with he | he
    · exact h1.wbs q k v r he
    · exact h2.wbs q k v r he
  · rcases h1.settled with a | a
    · exact .inl (List.mem_append_left _ a)
    · rcases h2.settled with b | b
      · exact .inl (List.mem_append_right _ b)
      · exact .inr (by rw [b, a, List.any_append, Bool.not_or, Bool.and_assoc])

/-- The events satisfy more. -/
theorem Go.mono {Y : Ev → Prop} {s s' : St} {Δ : List Ev} (h : Go pre p X s Δ s') (hy : ∀ e ∈ Δ, X e → Y e) :
    Go pre p Y s Δ s' := ⟨h.trace, h.cells, h.next, h.uids, fun e he => hy e he (h.ok e he), h.wbs, h.settled⟩

/-- `m` does what `Go` says from every state with at least `b0` variables, whether or not it throws, and its
    result satisfies `Q`. -/
def Runs (pre : Option Str) (b0 : Nat) (p : IPath) (X : Ev → Prop) {α : Type} (Q : α → Prop) (m : M α) : Prop :=
  ∀ s, b0 ≤ s.cells.length → ∃ Δ, Go pre p X s Δ (m s).2 ∧ ∀ a, (m s).1 = .ok a → Q a

/-- No condition on the result. -/
abbrev Any {α : Type} : α → Prop := fun _ => True

theorem Runs.weaken {α : Type} {Q Q' : α → Prop} {m : M α} (h : Runs pre b0 p X Q m) (hq : ∀ a, Q a → Q' a) :
    Runs pre b0 p X Q' m := fun s hs =>
  let ⟨Δ, h1, h2⟩ := h s hs
  ⟨Δ, h1, fun a ha => hq a (h2 a ha)⟩

theorem runs_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Runs pre b0 p X Q (M.pure a) := fun s _ => by
  refine ⟨[], by rw [pure_apply]; exact Go.refl s, fun b hb => ?_⟩
  rw [pure_apply] at hb
  cases hb; exact h

theorem runs_raise {α : Type} {Q : α → Prop} (e : Err) : Runs pre b0 p X Q (raise e : M α) := fun s _ =>
  ⟨[], Go.refl s, by intro a h; cases h⟩

theorem runs_bind {α β : Type} {Q : α → Prop} {R : β → Prop} {m : M α} {f : α → M β} (h1 : Runs pre b0 p X Q m)
    (h2 : ∀ a, Q a → Runs pre b0 p X R (f a)) : Runs pre b0 p X R (M.bind m f) := fun s hs => by
  obtain ⟨Δ, g1, q1⟩ := h1 s hs
  rw [bind_apply]
  rcases hm : m s with ⟨e | a, s1⟩
  · rw [hm] at g1
    exact ⟨Δ, g1, by intro a h; cases h⟩
  · rw [hm] at g1 q1
    obtain ⟨Δ', g2, q2⟩ := h2 a (q1 a rfl) s1 (Nat.le_trans hs g1.length)
    exact ⟨Δ ++ Δ', g1.trans g2, q2⟩

/-- A step that changes neither the trace, nor the variables, nor the flag. -/
theorem runs_quiet {α : Type} {m : M α} {Q : α → Prop} (h : ∀ s, (m s).2.trace = s.trace ∧ (m s).2.cells = s.cells ∧
    (m s).2.nextId = s.nextId ∧ (m s).2.settled = s.settled) (hq : ∀ s a, (m s).1 = .ok a → Q a) :
    Runs pre b0 p X Q m := fun s _ => by
  obtain ⟨h1, h2, h3, h4⟩ := h s
  exact ⟨[], ⟨by simp [h1], by simp [h2, replay], by simp [h3, uids], rfl, by simp, by simp, .inr (by simp [h4])⟩, hq s⟩

/-- A step that adds one plain event. -/
theorem go_one {s s' : St} {e : Ev} (hx : X e) (hp : e.plain ∨ ∃ q a v, e = .write q a v) (h1 : s'.trace = s.trace ++ [e])
    (h2 : s'.cells = e.cells s.cells) (h3 : s'.nextId = s.nextId + (uids [e]).length)
    (h5 : ∀ q u, e = .uid q u → u = uidOf pre (s.nextId + 1)) (h4 : s'.settled = s.settled) : Go pre p X s [e] s' := by
  refine ⟨h1, by rw [h2]; rfl, h3, ?_, by simpa using hx, ?_, .inr ?_⟩
  · cases e with
    | uid q u => simp [uids, h5 q u rfl]
    | _ => rfl
  · intro q k v r h
    simp only [List.mem_singleton] at h
    subst h
    rcases hp with hp | ⟨_, _, _, hp⟩
    · exact hp.elim
    · cases hp
  · rw [h4]
    rcases hp with hp | ⟨_, _, _, rfl⟩
    · cases e <;> first | exact hp.elim | simp [again]
    · simp [again]

theorem runs_emit {e : Ev} (hx : X e) (hp : e.plain) (hu : uids [e] = []) (hc : ∀ c, e.cells c = c) : Runs pre b0 p X Any (emit e) :=
  fun _ _ => ⟨[e], go_one hx (.inl hp) rfl (hc _).symm (by rw [hu]; rfl) (by rintro q u rfl; cases hu) rfl, fun _ _ => trivial⟩

theorem runs_alloc {v : Val} (hx : X (.alloc v)) : Runs pre b0 p X (fun a => b0 ≤ a) (alloc v) :=
  fun s hs => ⟨[.alloc v], go_one hx (.inl trivial) rfl rfl rfl nofun rfl, by intro a h; cases h; exact hs⟩

theorem runs_read (a : Option Nat) : Runs pre b0 p X Any (readCell a) :=
  runs_quiet (fun _ => by unfold readCell; cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => trivial

theorem runs_write {q : IPath} {a : Option Nat} {v : Val} (hx : ∀ i, a = some i → X (.write q i v)) :
    Runs pre b0 p X Any (writeCell q a v) := fun s _ => by
  cases a with
  | none => exact ⟨[], Go.refl s, fun _ _ => trivial⟩
  | some i => exact ⟨[.write q i v], go_one (hx i rfl) (.inr ⟨_, _, _, rfl⟩) rfl rfl rfl nofun rfl, fun _ _ => trivial⟩

theorem runs_fields (v : Val) : Runs pre b0 p X Any (fields v) := by
  refine runs_quiet (fun s => ?_) fun _ _ _ => trivial
  unfold fields; cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem runs_newObj (o : Obj) : Runs pre b0 p X Any (newObj o) :=
  runs_quiet (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => trivial

theorem runs_putProp (v : Val) (k : String) (w : Val) : Runs pre b0 p X Any (putProp v k w) := by
  refine runs_quiet (fun s => ?_) fun _ _ _ => trivial
  unfold putProp; cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem runs_getProp (v : Val) (k : String) : Runs pre b0 p X Any (getProp v k) := by
  unfold getProp
  cases v
  case undef => exact runs_raise _
  case null => exact runs_raise _
  all_goals exact runs_bind (runs_fields _) fun _ _ => runs_pure trivial

/-! ## Code -/

/-- The events that the code in the scope `env` can cause satisfy `X`: plain events, and assignments, by the
    instance of the scope, to its variables or to variables with an address from `b0` on. -/
structure Code (b0 : Nat) (env : Env) (X : Ev → Prop) : Prop where
  plain : ∀ e : Ev, e.plain → X e
  write : ∀ a v, a ∈ env.vars ∨ b0 ≤ a → X (.write env.path a v)

theorem Code.add {env : Env} (h : Code b0 env X) {a : Nat} (ha : b0 ≤ a) : Code b0 (env.add a) X := by
  refine ⟨h.plain, fun i v hi => h.write i v ?_⟩
  rcases hi with hi | hi
  · simp only [Env.add, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact .inl hi
    · exact .inr ha
  · exact .inr hi

/-- `env'` is the scope `env` with more variables, of which the addresses are at least `b0`. -/
structure Env.Ext (b0 : Nat) (env env' : Env) : Prop where
  path : env'.path = env.path
  dev : env'.dev = env.dev
  vars : ∃ l, env'.vars = env.vars ++ l ∧ ∀ a ∈ l, b0 ≤ a

theorem Env.Ext.refl (env : Env) : Env.Ext b0 env env := ⟨rfl, rfl, [], by simp, by simp⟩

theorem Env.Ext.add {env : Env} {a : Nat} (h : b0 ≤ a) : Env.Ext b0 env (env.add a) :=
  ⟨rfl, rfl, [a], rfl, by simpa using h⟩

theorem Env.Ext.trans {a b c : Env} (h1 : Env.Ext b0 a b) (h2 : Env.Ext b0 b c) : Env.Ext b0 a c := by
  obtain ⟨p1, d1, l1, v1, k1⟩ := h1
  obtain ⟨p2, d2, l2, v2, k2⟩ := h2
  refine ⟨p2.trans p1, d2.trans d1, l1 ++ l2, by rw [v2, v1, List.append_assoc], fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact k1 a ha
  · exact k2 a ha

theorem Code.ext {env env' : Env} (h : Code b0 env X) (he : Env.Ext b0 env env') : Code b0 env' X := by
  obtain ⟨p1, -, l, v1, k⟩ := he
  refine ⟨h.plain, fun i v hi => p1 ▸ h.write i v ?_⟩
  rcases hi with hi | hi
  · rw [v1] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact .inl hi
    · exact .inr (k _ hi)
  · exact .inr hi

theorem runs_allocs {env : Env} (h : Code b0 env X) : ∀ (vs : List Val) (env : Env), Code b0 env X →
    Runs pre b0 p X (fun env' => Env.Ext b0 env env') (allocs env vs)
  | [], env, _ => runs_pure (Env.Ext.refl env)
  | v :: vs, env, h' => by
    unfold allocs
    refine runs_bind (runs_alloc (h.plain _ trivial)) fun a ha => ?_
    exact (runs_allocs h vs _ (h'.add ha)).weaken fun e he => (Env.Ext.add ha).trans he

mutual
theorem runs_ev : ∀ (e : Expr) (env : Env), Code b0 env X → Runs pre b0 p X Any (ev env e)
  | .lit v, _, _ => by unfold ev; exact runs_pure trivial
  | .var i, _, _ => by unfold ev; exact runs_read _
  | .set i e, env, h => by
    unfold ev
    refine runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_write fun a ha => ?_) fun _ _ => runs_pure trivial
    exact h.write a v (.inl (List.mem_of_getElem? ha))
  | .get e k, env, h => by unfold ev; exact runs_bind (runs_ev e env h) fun v _ => runs_getProp v k
  | .put e k w, env, h => by
    unfold ev
    exact runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_ev w env h) fun w _ =>
      runs_bind (runs_putProp v k w) fun _ _ => runs_pure trivial
  | .new, _, _ => by unfold ev; exact runs_newObj _
  | .ext e k w, env, h => by
    unfold ev
    exact runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_fields v) fun _ _ =>
      runs_bind (runs_ev w env h) fun w _ => runs_newObj _
  | .keys e, env, h => by
    unfold ev
    exact runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_fields v) fun _ _ => runs_pure trivial
  | .typeof e, env, h => by unfold ev; exact runs_bind (runs_ev e env h) fun v _ => runs_pure trivial
  | .same a b, env, h => by
    unfold ev; exact runs_bind (runs_ev a env h) fun _ _ => runs_bind (runs_ev b env h) fun _ _ => runs_pure trivial
  | .log l e, env, h => by
    unfold ev
    exact runs_bind (runs_ev e env h) fun _ _ =>
      runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_pure trivial
  | .seq a b, env, h => by unfold ev; exact runs_bind (runs_ev a env h) fun _ _ => runs_ev b env h
  | .cat a b, env, h => by
    unfold ev; exact runs_bind (runs_ev a env h) fun _ _ => runs_bind (runs_ev b env h) fun _ _ => runs_pure trivial
  | .fail l, _, _ => by unfold ev; exact runs_raise _
  | .inspect es, env, h => by
    unfold ev
    split
    · exact runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_evs es env h) fun _ _ =>
        runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_pure trivial
    · exact runs_pure trivial
  | .inspectW es pre body, env, h => by
    unfold ev
    split
    · exact runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_ev pre env h) fun _ _ =>
        runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_evs es env h) fun _ _ =>
        runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_allocs h _ env h) fun env' he =>
        runs_bind (runs_ev body env' (h.ext he)) fun _ _ => runs_pure trivial
    · exact runs_pure trivial
theorem runs_evs : ∀ (es : Exprs) (env : Env), Code b0 env X → Runs pre b0 p X Any (evs env es)
  | .nil, _, _ => by unfold evs; exact runs_pure trivial
  | .cons e es, env, h => by
    unfold evs
    exact runs_bind (runs_ev e env h) fun _ _ => runs_bind (runs_evs es env h) fun _ _ => runs_pure trivial
end

/-! ## Bindings and props objects -/

/-- A binding expression whose value is read without any effect: a variable `x`, or a member `x.k`. -/
def Bnd.quiet : Bnd → Bool
  | .var _ => true
  | .mem (.var _) _ => true
  | _ => false

/-- What reading a binding can cause satisfies `X`. -/
def GetOK (b0 : Nat) (X : Ev → Prop) (env : Env) (b : Bnd) : Prop := b.quiet = true ∨ Code b0 env X

theorem runs_getB {env : Env} {b : Bnd} (h : GetOK b0 X env b) : Runs pre b0 p X Any (getB env b) := by
  rcases h with h | h
  · unfold Bnd.quiet at h
    split at h
    · unfold getB ev; exact runs_read _
    · unfold getB ev ev; exact runs_bind (runs_read _) fun v _ => runs_getProp v _
    · cases h
  · cases b <;> unfold getB <;> exact runs_ev _ env h

theorem runs_setB {env : Env} (b : Bnd) (v : Val) (h : Code b0 env X) : Runs pre b0 p X Any (setB env b v) := by
  cases b with
  | var i => unfold setB; exact runs_write fun a ha => h.write a v (.inl (List.mem_of_getElem? ha))
  | mem e k => unfold setB; exact runs_bind (runs_ev e env h) fun o _ => runs_putProp o k v
  | fn g body =>
    unfold setB
    exact runs_bind (runs_alloc (h.plain _ trivial)) fun a ha => runs_bind (runs_ev body _ (h.add ha)) fun _ _ => runs_pure trivial

/-- What reading any property of a props object can cause satisfies `X`. -/
def SlotsOK (b0 : Nat) (X : Ev → Prop) (P : PObj) : Prop := ∀ k env b, (k, Slot.acc env b) ∈ P → GetOK b0 X env b

theorem slotOf_mem {P : PObj} {k : String} {x : Slot} (h : slotOf P k = some x) : (k, x) ∈ P := by
  have : ∀ (l : PObj), l.lookup k = some x → (k, x) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨j, y⟩ := a
      intro h
      simp only [List.lookup] at h
      split at h
      · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)
  exact List.mem_reverse.mp (this _ h)

theorem runs_pget {P : PObj} (h : SlotsOK b0 X P) (k : String) : Runs pre b0 p X Any (pget P k) := by
  unfold pget
  split
  · exact runs_pure trivial
  · rename_i env b hs; exact runs_getB (h k env b (slotOf_mem hs))
  · exact runs_pure trivial

theorem runs_orFallback {env : Env} (h : Code b0 env X) (i : Nat) (v : Val) (fb : Option Expr) :
    Runs pre b0 p X Any (orFallback env i v fb) := by
  unfold orFallback
  split
  · split
    · exact runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_ev _ env h
    · exact runs_pure trivial
  · exact runs_pure trivial

theorem runs_rParams {P : PObj} (hP : SlotsOK b0 X P) : ∀ (ds : List Param) (env : Env) (i : Nat), Code b0 env X →
    Runs pre b0 p X (Env.Ext b0 env) (rParams P env i ds)
  | [], env, _, _ => by unfold rParams; exact runs_pure (Env.Ext.refl env)
  | d :: ds, env, i, h => by
    unfold rParams
    exact runs_bind (runs_emit (h.plain _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_pget hP _) fun v _ =>
      runs_bind (runs_orFallback h i v _) fun w _ => runs_bind (runs_alloc (h.plain _ trivial)) fun a ha =>
      (runs_rParams hP ds _ (i + 1) (h.add ha)).weaken fun e he => (Env.Ext.add ha).trans he

theorem runs_rGets {P : PObj} (hX : ∀ e : Ev, e.plain → X e) (hP : SlotsOK b0 X P) (q : IPath) : ∀ (ks : List String),
    Runs pre b0 p X Any (rGets q P ks)
  | [] => by unfold rGets; exact runs_pure trivial
  | k :: ks => by
    unfold rGets
    exact runs_bind (runs_emit (hX _ trivial) trivial rfl fun _ => rfl) fun _ _ => runs_bind (runs_pget hP _) fun _ _ =>
      runs_bind (runs_rGets hX hP q ks) fun _ _ => runs_pure trivial

theorem runs_rRest {P : PObj} (hP : SlotsOK b0 X P) {env : Env} (h : Code b0 env X) (hidden : List String) :
    Runs pre b0 p X (Env.Ext b0 env) (rRest env P hidden) := by
  unfold rRest
  exact runs_bind (runs_rGets h.plain hP _ _) fun _ _ => runs_bind (runs_newObj _) fun _ _ =>
    runs_bind (runs_alloc (h.plain _ trivial)) fun a ha => runs_pure (Env.Ext.add ha)

theorem runs_rDecl (C : Cfg) {P : PObj} (hP : SlotsOK b0 X P) {env : Env} (h : Code b0 env X) (d : Decl) :
    Runs pre b0 p X (fun r => Env.Ext b0 env r.1) (rDecl C P env d) := by
  cases d with
  | none => unfold rDecl; exact runs_pure (Env.Ext.refl env)
  | pattern ps rest =>
    unfold rDecl
    refine runs_bind (runs_rParams hP ps env 0 h) fun env1 he => ?_
    split
    · exact runs_bind (runs_rRest hP (h.ext he) _) fun env2 h2 => runs_pure (he.trans h2)
    · exact runs_pure he
  | ident => unfold rDecl; exact runs_bind (runs_rRest hP h _) fun env2 h2 => runs_pure h2

theorem runs_rId (C : Cfg) {env : Env} (h : Code b0 env X) (usesId : Bool) :
    Runs C.pre b0 p X (fun r => Env.Ext b0 env r.1) (rId C env usesId) := by
  unfold rId
  split
  · refine runs_bind (Q := Any) (fun s _ => ⟨[.uid env.path _], go_one (h.plain _ trivial) (.inl trivial) rfl rfl
      rfl (by intro q u h; cases h; rfl) rfl, fun _ _ => trivial⟩) fun u _ => ?_
    exact runs_bind (runs_alloc (h.plain _ trivial)) fun a ha => runs_pure (Env.Ext.add ha)
  · exact runs_pure (Env.Ext.refl env)

theorem runs_rScript : ∀ (ss : List Stmt) (env : Env), Code b0 env X → Runs pre b0 p X (Env.Ext b0 env) (rScript env ss)
  | [], env, _ => by unfold rScript; exact runs_pure (Env.Ext.refl env)
  | .letv e :: ss, env, h => by
    unfold rScript
    exact runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_alloc (h.plain _ trivial)) fun a ha =>
      (runs_rScript ss _ (h.add ha)).weaken fun e he => (Env.Ext.add ha).trans he
  | .expr e :: ss, env, h => by
    unfold rScript; exact runs_bind (runs_ev e env h) fun v _ => runs_rScript ss env h

theorem runs_rArgs {env : Env} (h : Code b0 env X) : ∀ (as : List Arg), Runs pre b0 p X
    (fun r => ∀ x ∈ r, ∃ v, x.2 = Slot.val v) (rArgs env as)
  | [] => by unfold rArgs; exact runs_pure (by simp)
  | .prop n e :: as => by
    unfold rArgs
    refine runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_rArgs h as) fun r hr => runs_pure ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v, rfl⟩
    · exact hr x hx
  | .spread e :: as => by
    unfold rArgs
    refine runs_bind (runs_ev e env h) fun v _ => runs_bind (runs_fields v) fun fs _ => runs_bind (runs_rArgs h as) fun r hr =>
      runs_pure ?_
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact ⟨f.2, rfl⟩
    · exact hr x hx
  | .bind _ _ :: as => by unfold rArgs; exact runs_rArgs h as

/-- The accessors of a props object that a component element makes are those of its `bind:` directives. -/
theorem propsOf_acc {C : Cfg} {env : Env} {args : List Arg} {content : Bool} {r : PObj}
    (hr : ∀ x ∈ r, ∃ v, x.2 = Slot.val v) {k : String} {env' : Env} {b : Bnd}
    (h : (k, Slot.acc env' b) ∈ propsOf C env args content r) : env' = env ∧ Arg.bind k b ∈ args := by
  unfold propsOf at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ((h | h) | h) | ⟨_, _, h⟩
  · obtain ⟨v, hv⟩ := hr _ h; cases hv
  · induction args with
    | nil => cases h
    | cons a as ih =>
      cases a with
      | bind n b' =>
        rcases List.mem_cons.mp h with h | h
        · cases h; exact ⟨rfl, List.mem_cons_self ..⟩
        · have := ih h; exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
      | prop n e => have := ih h; exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
      | spread e => have := ih h; exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact absurd h.2 nofun
    · cases h
  · cases h

theorem runs_writeBack1 (C : Cfg) (q : IPath) (hq : p = q) {P : PObj} {k : String} {v : Val}
    (hP : ∀ env b, (k, Slot.acc env b) ∈ P → Code b0 env X) (hw : ∀ k v b, X (.wb q k v (C.again b))) :
    Runs pre b0 p X Any (writeBack1 C q P k v) := by
  subst hq
  unfold writeBack1
  split
  · rename_i env b hs
    have hc := hP env b (slotOf_mem hs)
    refine runs_bind (runs_getB (.inr hc)) fun u _ => ?_
    split
    · refine runs_bind (Q := Any) (fun s _ => ⟨[.wb p k v (C.again b)], ?_, fun _ _ => trivial⟩) fun _ _ => runs_setB b v hc
      refine ⟨rfl, rfl, rfl, rfl, by simpa using hw k v b, ?_, .inr ?_⟩
      · intro q' k' v' r' h; simp only [List.mem_singleton] at h; cases h; exact List.suffix_refl _
      · simp [assigned, again]
    · exact runs_pure trivial
  · exact runs_pure trivial

theorem runs_writeBack (C : Cfg) {P : PObj} (hP : ∀ k env b, (k, Slot.acc env b) ∈ P → Code b0 env X)
    (hw : ∀ k v b, X (.wb p k v (C.again b))) : ∀ fs, Runs pre b0 p X Any (writeBack C p P fs)
  | [] => by unfold writeBack; exact runs_pure trivial
  | (k, v) :: fs => by
    unfold writeBack
    exact runs_bind (runs_writeBack1 C p rfl (hP k) hw) fun _ _ => runs_writeBack C hP hw fs

/-! ## Templates and components -/

/-- What the instances in the instance `path` can cause satisfies `X`: plain events, assignments to variables
    with an address from `b0` on, assignments to their bindings, and renderings of their templates. -/
structure Sub (C : Cfg) (b0 : Nat) (path : IPath) (X : Ev → Prop) : Prop where
  plain : ∀ e : Ev, e.plain → X e
  write : ∀ n q a v, (n :: path) <:+ q → b0 ≤ a → X (.write q a v)
  wb : ∀ n q k v b, (n :: path) <:+ q → X (.wb q k v (C.again b))
  render : ∀ n q, (n :: path) <:+ q → X (.render q)

/-- What a template in the scope `env` can cause satisfies `X`. -/
structure Tpl (C : Cfg) (b0 : Nat) (env : Env) (X : Ev → Prop) : Prop where
  code : Code b0 env X
  sub : Sub C b0 env.path X
  wb : ∀ k v b, X (.wb env.path k v (C.again b))

/-- The scope of an instance in the instance `path`. -/
theorem Sub.tpl {C : Cfg} {path : IPath} (h : Sub C b0 path X) {env : Env} {n : Nat} (hp : env.path = n :: path)
    (hv : ∀ a ∈ env.vars, b0 ≤ a) : Tpl C b0 env X := by
  refine ⟨⟨h.plain, fun a v ha => ?_⟩, ⟨h.plain, fun m q a v hq ha => ?_, fun m q k v r hq => ?_, fun m q hq => ?_⟩, fun k v r => ?_⟩
  · refine h.write n _ a v (hp ▸ List.suffix_refl _) ?_
    rcases ha with ha | ha
    · exact hv a ha
    · exact ha
  · exact h.write n q a v ((List.suffix_cons ..).trans (hp ▸ hq)) ha
  · exact h.wb n q k v r ((List.suffix_cons ..).trans (hp ▸ hq))
  · exact h.render n q ((List.suffix_cons ..).trans (hp ▸ hq))
  · exact h.wb n _ k v r (hp ▸ List.suffix_refl _)

theorem not_suffix_cons (n : Nat) (p : IPath) : ¬ (n :: p) <:+ p := fun h => by
  have := h.length_le; simp at this; omega

theorem runs_settle {q : IPath} {body : M (List OT)} (hb : Runs pre b0 q X Any body) (hr : X (.render q)) :
    ∀ n, Runs pre b0 q X Any (settle q body n)
  | 0 => by unfold settle; exact runs_raise _
  | n + 1 => by
    unfold settle
    refine runs_bind (Q := Any) (fun s _ => ⟨[.render q], ?_, fun _ _ => trivial⟩) fun _ _ => runs_bind hb fun o _ =>
      runs_bind (Q := Any) (runs_quiet (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => trivial) fun d _ => ?_
    · exact ⟨rfl, rfl, rfl, rfl, by simpa using hr, by simp, .inl (by simp)⟩
    · split
      · exact runs_pure trivial
      · exact runs_settle hb hr n

theorem runs_withInst {α : Type} {Q : α → Prop} {path : IPath} {f : Nat → M α} (h : ∀ n, Runs pre b0 (n :: path) X Q (f n)) :
    Runs pre b0 path X Q (withInst f) := fun s hs => by
  obtain ⟨Δ, g, q⟩ := h s.nInst { s with nInst := s.nInst + 1, settled := true } hs
  refine ⟨Δ, ⟨g.trace, g.cells, g.next, g.uids, g.ok, fun q k v r he => (List.suffix_cons ..).trans (g.wbs q k v r he), .inr ?_⟩, q⟩
  have : Δ.any (again path) = false := by
    rw [List.any_eq_false]
    intro e he
    cases e <;> simp only [again, Bool.false_eq_true, not_false_eq_true]
    rename_i q' k v r
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    rintro - rfl
    exact not_suffix_cons _ _ (g.wbs _ k v r he)
  simp [withInst, this]

mutual
theorem runs_node (C : Cfg) : ∀ (n : Node) (env : Env), Tpl C b0 env X → Runs C.pre b0 env.path X Any (rNode C env n)
  | .text e, env, h => by unfold rNode; exact runs_bind (runs_ev e env h.code) fun _ _ => runs_pure trivial
  | .el tag kids, env, h => by unfold rNode; exact runs_bind (runs_frag C kids env h) fun _ _ => runs_pure trivial
  | .ifc e a b, env, h => by
    unfold rNode
    refine runs_bind (runs_ev e env h.code) fun v _ => ?_
    split
    · exact runs_bind (runs_frag C a env h) fun _ _ => runs_pure trivial
    · exact runs_bind (runs_frag C b env h) fun _ _ => runs_pure trivial
  | .comp args content c, env, h => by
    unfold rNode
    refine runs_bind (runs_rArgs h.code args) fun r hr => ?_
    refine runs_bind (runs_comp C c env.path _ h.sub fun k env' b hm => ?_) fun x _ => ?_
    · obtain ⟨rfl, _⟩ := propsOf_acc hr hm; exact .inr h.code
    · refine runs_bind (runs_writeBack C (fun k env' b hm => ?_) h.wb _) fun _ _ => runs_pure trivial
      obtain ⟨rfl, _⟩ := propsOf_acc hr hm; exact h.code
theorem runs_frag (C : Cfg) : ∀ (f : Frag) (env : Env), Tpl C b0 env X → Runs C.pre b0 env.path X Any (rFrag C env f)
  | .nil, _, _ => by unfold rFrag; exact runs_pure trivial
  | .cons n rest, env, h => by
    unfold rFrag
    exact runs_bind (runs_node C n env h) fun _ _ => runs_bind (runs_frag C rest env h) fun _ _ => runs_pure trivial
theorem runs_comp (C : Cfg) : ∀ (c : Comp) (path : IPath) (P : PObj), Sub C b0 path X → SlotsOK b0 X P →
    Runs C.pre b0 path X Any (rComp C path P c)
  | .mk usesId decl script body, path, P, h, hP => by
    unfold rComp
    refine runs_withInst fun n => ?_
    have h0 : Tpl C b0 { path := n :: path, dev := C.dev } X := h.tpl (n := n) rfl (by simp)
    have key : ∀ env : Env, Env.Ext b0 { path := n :: path, dev := C.dev } env → env.path = n :: path ∧ Tpl C b0 env X := by
      intro env he
      obtain ⟨h1, _, l, h2, h3⟩ := he
      exact ⟨h1, h.tpl h1 (by rw [h2]; simpa using h3)⟩
    refine runs_bind (runs_rId C h0.code usesId) fun x hx => ?_
    refine runs_bind (runs_rDecl C hP (key _ hx).2.code decl) fun y hy => ?_
    have hy' := hx.trans hy
    refine runs_bind (runs_rScript script _ (key _ hy').2.code) fun env2 h2 => ?_
    have h2' := hy'.trans h2
    obtain ⟨hp, ht⟩ := key _ h2'
    refine runs_bind (runs_settle (hp ▸ runs_frag C body env2 ht) (h.render n _ (List.suffix_refl _)) _) fun o _ => ?_
    exact runs_bind (Q := Any) (runs_quiet (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => trivial) fun _ _ => runs_pure trivial
end

/-! ## Runs that complete -/

/-- A computation that satisfies `Runs`, from a given state. -/
theorem Runs.at {α : Type} {Q : α → Prop} {m : M α} (h : Runs pre b0 p X Q m) {s s' : St} {r : Except Err α} (hs : b0 ≤ s.cells.length)
    (hm : m s = (r, s')) : ∃ Δ, Go pre p X s Δ s' ∧ ∀ a, r = .ok a → Q a := by
  obtain ⟨Δ, h1, h2⟩ := h s hs
  rw [hm] at h1 h2
  exact ⟨Δ, h1, h2⟩

/-- **The renderings of a template** (sec-server-bind-rerender): if `settle` completes, its output is that of a
    last complete rendering, during which no binding of the instance is assigned (`again`). -/
theorem settle_last {q : IPath} {body : M (List OT)} (hb : Runs pre b0 q (fun e => X e ∧ e ≠ .render q) Any body)
    (hr : X (.render q)) : ∀ (n : Nat) (s s' : St) (o : List OT), b0 ≤ s.cells.length → settle q body n s = (.ok o, s') →
    ∃ s0 Δ0 Δ1, Go pre q X s (Δ0 ++ [.render q]) s0 ∧ s0.settled = true ∧ body s0 = (.ok o, s') ∧
      Go pre q (fun e => X e ∧ e ≠ .render q) s0 Δ1 s' ∧ Δ1.any (again q) = false
  | 0, s, s', o, _, h => by unfold settle at h; cases h
  | n + 1, s, s', o, hs, h => by
    unfold settle at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨_, s0, h0, h⟩ := bind_ok_inv h
    obtain ⟨o1, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨d, s2, h2, h⟩ := bind_ok_inv h
    have e0 : s0 = { s with settled := true, trace := s.trace ++ [.render q] } := by
      have := congrArg Prod.snd h0; exact this.symm
    have e2 : d = s1.settled ∧ s2 = s1 := by
      have := h2; simp only [readSettled, Prod.mk.injEq, Except.ok.injEq] at this; exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e2
    have g0 : Go pre q X s [.render q] s0 := by
      subst e0
      exact ⟨rfl, rfl, rfl, rfl, by simpa using hr, by simp, .inl (by simp)⟩
    have hs0 : s0.settled = true := by subst e0; rfl
    obtain ⟨Δ1, g1, -⟩ := hb.at (Nat.le_trans hs g0.length) h1
    have hset : s2.settled = !Δ1.any (again q) := by
      rcases g1.settled with a | a
      · exact absurd rfl (g1.ok _ a).2
      · rw [a, hs0, Bool.true_and]
    split at h
    · rename_i hd
      rw [pure_apply] at h
      cases h
      exact ⟨s0, [], Δ1, g0, hs0, h1, g1, by rw [hd] at hset; simpa using hset.symm⟩
    · have g01 := g0.trans (g1.mono fun e _ he => he.1)
      obtain ⟨s0', Δ0, Δ2, k1, k2, k3, k4, k5⟩ := settle_last hb hr n s2 s' o (Nat.le_trans hs g01.length) h
      refine ⟨s0', [.render q] ++ Δ1 ++ Δ0, Δ2, ?_, k2, k3, k4, k5⟩
      rw [List.append_assoc]
      exact g01.trans k1

end SvelteSSR.Pkg06Props10
