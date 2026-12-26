/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): the calls of a dispatch. `Direct` are the calls
  that a part of an execution makes itself, without those of the functions that it calls, and `Seg`
  is what the requirements say about one listener: which function it calls, with which this value and
  event. `dce_calls` and `host_calls` go through the listeners of a dispatch in order.
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Rule

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-! ## What only grows -/

/-- An entry logged by a command of level `L` or by a function that it calls. -/
def Entry.atLeast (L : Nat) : Entry → Prop
  | .call l _ _ | .read l _ | .result l _ | .reported l _ => L ≤ l
  | .later _ | .threw _ => False

/-- What an event object keeps: everything but the three flags, which are never reset. -/
structure Ev.Le (e e' : Ev) : Prop where
  ty : e'.ty = e.ty
  detail : e'.detail = e.detail
  bubbles : e'.bubbles = e.bubbles
  cancelable : e'.cancelable = e.cancelable
  custom : e'.custom = e.custom
  target : e'.target = e.target
  prevented : e.prevented = true → e'.prevented = true
  stopped : e.stopped = true → e'.stopped = true
  stops : e.stops ≤ e'.stops
  /-- `preventDefault()` has an effect only if the event is cancelable. -/
  cancel : e'.prevented = true → e.prevented = true ∨ e.cancelable = true

theorem Ev.Le.refl (e : Ev) : Ev.Le e e := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id, Nat.le_refl _, .inl⟩

theorem Ev.Le.trans {a b c : Ev} (h : Ev.Le a b) (h' : Ev.Le b c) : Ev.Le a c :=
  ⟨h'.ty.trans h.ty, h'.detail.trans h.detail, h'.bubbles.trans h.bubbles, h'.cancelable.trans h.cancelable,
    h'.custom.trans h.custom, h'.target.trans h.target, h'.prevented ∘ h.prevented, h'.stopped ∘ h.stopped,
    Nat.le_trans h.stops h'.stops, fun x => (h'.cancel x).elim h.cancel fun y => .inr (h.cancelable ▸ y)⟩

theorem Method.on_le (m : Method) (e : Ev) : Ev.Le e (m.on e) := by
  cases m <;> constructor <;> simp [Method.on]
  all_goals (intro h; simp [h])

/-- What every part of an execution that starts at level `L` keeps. -/
structure Grow (L : Nat) (st st' : St) : Prop where
  log : ∃ new, st'.log = st.log ++ new ∧ ∀ e ∈ new, e.atLeast L
  nev : st.nev ≤ st'.nev
  evs : ∀ v, v < st.nev → Ev.Le (st.evs v) (st'.evs v)
  fired : ∀ k ∈ st.fired, k ∈ st'.fired
  next : st.next ≤ st'.next
  micro : ∃ es, st'.micro = st.micro ++ es
  live : ∀ k, st.live k = true → st'.live k = true
  ready : ∀ k, st.ready k = true → st'.ready k = true
  removed : ∀ h ∈ st.removed, h ∈ st'.removed
  added : ∀ p ∈ st.added, p ∈ st'.added

theorem Grow.refl (L : Nat) (st : St) : Grow L st st :=
  ⟨⟨[], by simp, by simp⟩, Nat.le_refl _, fun _ _ => .refl _, fun _ h => h, Nat.le_refl _, ⟨[], by simp⟩, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h⟩

theorem Grow.trans {L : Nat} {a b c : St} (h : Grow L a b) (h' : Grow L b c) : Grow L a c := by
  obtain ⟨n1, e1, l1⟩ := h.log
  obtain ⟨n2, e2, l2⟩ := h'.log
  obtain ⟨m1, f1⟩ := h.micro
  obtain ⟨m2, f2⟩ := h'.micro
  refine ⟨⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], ?_⟩, Nat.le_trans h.nev h'.nev,
    fun v hv => (h.evs v hv).trans (h'.evs v (Nat.lt_of_lt_of_le hv h.nev)), fun k hk => h'.fired k (h.fired k hk),
    Nat.le_trans h.next h'.next, ⟨m1 ++ m2, by rw [f2, f1, List.append_assoc]⟩, fun k hk => h'.live k (h.live k hk),
    fun k hk => h'.ready k (h.ready k hk), fun k hk => h'.removed k (h.removed k hk), fun k hk => h'.added k (h.added k hk)⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact l1 e h
  · exact l2 e h

theorem Entry.atLeast_mono {L : Nat} {e : Entry} (h : e.atLeast (L + 1)) : e.atLeast L := by
  cases e <;> simp only [Entry.atLeast] at h ⊢ <;> omega

theorem Grow.mono {L : Nat} {a b : St} (h : Grow (L + 1) a b) : Grow L a b := by
  obtain ⟨n, e, l⟩ := h.log
  exact { h with log := ⟨n, e, fun x hx => Entry.atLeast_mono (l x hx)⟩ }

theorem Grow.push {L : Nat} (st : St) (e : Entry) (h : e.atLeast L) : Grow L st (st.push e) :=
  { Grow.refl L st with log := ⟨[e], rfl, by simpa using h⟩ }

theorem grow_meth (L : Nat) (st : St) (v : Nat) (m : Method) : Grow L st (st.meth v m) :=
  { Grow.refl L st with
    evs := fun w _ => by
      simp only [St.meth, upd]
      split
      · rename_i h; subst h; exact m.on_le _
      · exact .refl _ }

theorem grow_fire (L : Nat) (st : St) (key : Key) : Grow L st (st.fire key) :=
  { Grow.refl L st with fired := fun _ h => List.mem_cons_of_mem _ h }

theorem grow_enter (P : Prog) (L : Nat) (st : St) (k : Nat) : Grow L st (st.enter P k) :=
  { Grow.refl L st with live := fun j h => by simp only [St.enter, upd]; split <;> simp [h] }

/-- **Every execution only grows the state**, in the sense of `Grow`, whatever the program. -/
theorem grow_rule (P : Prog) : Rule P (fun _ => True) (fun _ => True) Grow (fun _ => Grow) where
  refl := Grow.refl
  trans := Grow.trans
  mono := Grow.mono
  guard := fun h => h fun _ _ _ => trivial
  els := fun _ _ _ _ => trivial
  meth := grow_meth
  create := fun L st e =>
    { Grow.refl L st with
      nev := Nat.le_succ _
      evs := fun w hw => by
        simp only [St.create, upd, Nat.ne_of_lt hw, ite_false]
        exact .refl _ }
  push := fun L st e h => Grow.push st e (by cases e <;> simp_all [Entry.plain, Entry.atLeast])
  queue := fun L st es => { Grow.refl L st with micro := ⟨es, rfl⟩ }
  disp := fun L st _ _ => { Grow.refl L st with }
  bub := fun L st _ _ => { Grow.refl L st with }
  on := fun L st _ _ _ _ _ _ =>
    { Grow.refl L st with next := Nat.le_succ _, added := fun _ h => List.mem_cons_of_mem _ h }
  off := fun L st _ _ _ _ => { Grow.refl L st with removed := fun _ h => List.mem_cons_of_mem _ h }
  mountOn := fun L st _ _ _ _ _ => { Grow.refl L st with next := Nat.le_succ _ }
  setVar := fun L st _ _ _ => { Grow.refl L st with }
  enter := fun L st k _ _ => grow_enter P L st k
  ready := fun L st st' k _ _ h => ((grow_enter P L st k).trans h).trans
    { Grow.refl L st' with ready := fun j h => by simp only [upd]; split <;> simp [h] }
  call0 := fun _ => Grow.refl
  call := fun c L st st' h => (Grow.push st (.call L c (st.evs c.ev)) (Nat.le_refl L)).trans h.mono
  fn := fun _ _ _ _ _ _ _ h => h
  use := fun _ _ _ _ _ _ _ _ h => h
  fire := fun key L st st' _ h =>
    (grow_fire L st key).trans h
  once := fun key mods tgt c L st s1 st' _ _ _ _ h1 h2 =>
    (grow_fire L st key).trans (h1.trans h2)

theorem only_true (P : Prog) : P.Only fun _ => True := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem run_grow (P : Prog) (n : Nat) (task : Task) (ctx : Ctx) (L : Nat) (st : St) :
    Grow L st (run P n task ctx L st).2 := by
  have := run_rule (grow_rule P) (only_true P) n task ctx L st
  cases task with
  | listen l t v => exact this trivial
  | call c => exact this
  | inst k => exact this ⟨0, trivial⟩

theorem cmd_grow (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (c : Cmd) (st : St) :
    Grow L st (cmd (run P n) P ctx L cur c st).2 :=
  run_cmd_rule (grow_rule P) (only_true P) n ctx L cur c st trivial

/-! ## Programs that leave the listener maps alone -/

/-- A command that does not add or remove listeners, assign variables or mount instances. -/
def still : Cmd → Prop
  | .on .. | .off _ | .mountOn .. | .setVar .. | .mount _ => False
  | _ => True

structure Still (L : Nat) (st st' : St) : Prop where
  maps : st'.maps = st.maps
  vars : st'.vars = st.vars

/-- **A dispatch in which no function adds or removes listeners** changes no listener map. -/
theorem still_rule (P : Prog) : Rule P still (fun _ => True) Still (fun _ => Still) := by
  have trans : ∀ {L a b c}, Still L a b → Still L b c → Still L a c := fun h h' =>
    ⟨h'.maps.trans h.maps, h'.vars.trans h.vars⟩
  exact {
    refl := fun _ _ => ⟨rfl, rfl⟩
    trans := trans
    mono := fun h => ⟨h.maps, h.vars⟩
    guard := fun h => h fun _ _ _ => trivial
    els := fun _ _ _ _ => trivial
    meth := fun _ _ _ _ => ⟨rfl, rfl⟩
    create := fun _ _ _ => ⟨rfl, rfl⟩
    push := fun _ _ _ _ => ⟨rfl, rfl⟩
    queue := fun _ _ _ => ⟨rfl, rfl⟩
    disp := fun _ _ _ _ => ⟨rfl, rfl⟩
    bub := fun _ _ _ _ => ⟨rfl, rfl⟩
    on := fun _ _ _ _ _ _ h => h.elim
    off := fun _ _ _ _ h => h.elim
    mountOn := fun _ _ _ _ _ h => h.elim
    setVar := fun _ _ _ _ h => h.elim
    enter := fun _ _ _ h => h.elim fun _ h => h.elim
    ready := fun _ _ _ _ h => h.elim fun _ h => h.elim
    call0 := fun _ _ _ => ⟨rfl, rfl⟩
    call := fun _ _ _ _ h => ⟨h.maps, h.vars⟩
    fn := fun _ _ _ _ _ _ _ h => h
    use := fun _ _ _ _ _ _ _ _ h => h
    fire := fun _ _ _ _ _ h => ⟨h.maps, h.vars⟩
    once := fun _ _ _ _ L _ _ _ _ _ _ _ h1 h2 => trans (L := L) ⟨h1.maps, h1.vars⟩ h2 }

/-! ## The calls that a part of an execution makes itself -/

def Entry.callAt (L : Nat) : Entry → Option Call
  | .call l c _ => if l = L then some c else none
  | _ => none

/-- The part of an execution from `st` to `st'` makes the calls `cs`, in this order, at level `L`: the calls
    that the functions called by it make in turn are not among them. -/
def Direct (L : Nat) (st st' : St) (cs : List Call) : Prop :=
  ∃ new, st'.log = st.log ++ new ∧ new.filterMap (Entry.callAt L) = cs

theorem Direct.refl (L : Nat) (st : St) : Direct L st st [] := ⟨[], by simp, rfl⟩

theorem Direct.trans {L : Nat} {a b c : St} {x y : List Call} (h : Direct L a b x) (h' : Direct L b c y) : Direct L a c (x ++ y) := by
  obtain ⟨n, e, rfl⟩ := h
  obtain ⟨m, f, rfl⟩ := h'
  exact ⟨n ++ m, by rw [f, e, List.append_assoc], List.filterMap_append ..⟩

/-- The calls of a part of an execution are determined by it. -/
theorem Direct.unique {L : Nat} {a b : St} {x y : List Call} (h : Direct L a b x) (h' : Direct L a b y) : x = y := by
  obtain ⟨n, e, rfl⟩ := h
  obtain ⟨m, f, rfl⟩ := h'
  rw [List.append_cancel_left (e.symm.trans f)]

theorem Direct.of_grow {L : Nat} {a b : St} (h : Grow (L + 1) a b) : Direct L a b [] := by
  obtain ⟨n, e, hl⟩ := h.log
  refine ⟨n, e, List.filterMap_eq_nil_iff.mpr fun x hx => ?_⟩
  have := hl x hx
  cases x <;> simp only [Entry.atLeast] at this <;> simp only [Entry.callAt]
  split
  · omega
  · rfl

theorem Direct.of_log {L : Nat} {a b : St} (h : b.log = a.log) : Direct L a b [] := ⟨[], by simp [h], rfl⟩

theorem Direct.push {L : Nat} (st : St) (e : Entry) (h : e.callAt L = none) : Direct L st (st.push e) [] :=
  ⟨[e], rfl, by simp [h]⟩

theorem meths_log (v : Nat) : ∀ (ms : List Method) (st : St), (st.meths v ms).log = st.log ∧
    (st.meths v ms).maps = st.maps ∧ (st.meths v ms).vars = st.vars ∧ (st.meths v ms).nev = st.nev ∧
    (st.meths v ms).fired = st.fired
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | m :: ms, st => meths_log v ms (st.meth v m)

theorem meths_ev (v : Nat) : ∀ (ms : List Method) (st : St), Ev.Le (st.evs v) ((st.meths v ms).evs v)
  | [], _ => .refl _
  | m :: ms, st => by
    refine Ev.Le.trans ?_ (meths_ev v ms (st.meth v m))
    simp only [St.meth, upd, ite_true]
    exact m.on_le _

/-- **One call of a function.** The function is called once, with its this value and event; what its
    commands call has a higher level. -/
theorem run_call_dir (P : Prog) (n : Nat) (c : Call) (ctx : Ctx) (L : Nat) (st st' : St) (o : Out)
    (h : run P n (.call c) ctx L st = (o, st')) (ho : o ≠ .fuel) : Direct L st st' [c] := by
  cases n with
  | zero => simp only [run, Prod.mk.injEq] at h; exact absurd h.1.symm ho
  | succ n =>
    have hg := cmds_rule (grow_rule P) (run P n) (run_rule (grow_rule P) (only_true P) n) ctx (L + 1)
      (some (c.this, c.ev)) (P.body c.f) (st.push (.call L c (st.evs c.ev))) fun _ _ => trivial
    simp only [run] at h
    rw [h] at hg
    exact Direct.trans (x := [c]) ⟨[_], rfl, by simp [Entry.callAt]⟩ (Direct.of_grow hg)

/-! ## The listeners of a dispatch -/

/-- What the requirements say about one listener that is called in state `st` with this value `t` and event `v`,
    where `cs` are the calls that this makes and `o` is its completion: a function added with `$on` or by the `events` option
    is called once; the function of a directive with a handler calls the value of the expression, unless
    `once` or another modifier prevents it or there is no function; a forwarding directive performs
    DispatchComponentEvent on the instance that contains the directive, for the type of the event, with the
    same this value and event. -/
def Seg (P : Prog) (L : Nat) (t : This) (v : Nat) (l : Listener) (st : St) (cs : List Call)
    (o : Out) : Prop :=
  match l with
  | .raw f key => cs = [⟨key, f, t, v⟩]
  | .wrap f r key => cs = [⟨key, f, .inst r, v⟩]
  | .dir key mods tgt =>
    if (Modifier.once ∈ mods ∧ key ∈ st.fired) ∨ innerHandler mods (st.facts t v) = [] then cs = []
    else
      match tgt with
      | .handler h => cs = ((st.hval h).map fun f => ⟨key, f, t, v⟩).toList
      | .fwd p => ∃ n ctx s s', s.maps = st.maps ∧ s.vars = st.vars ∧ s.log = st.log ∧
          s.nev = st.nev ∧ (s.evs v).ty = (st.evs v).ty ∧
          dce (run P n) ctx L p (st.evs v).ty v t s = (o, s') ∧ o ≠ .fuel ∧ Direct L s s' cs

/-- The listeners `ls` are called one after the other, from state `st` to `st'`; the lists are the calls of
    each, and their completions. Each listener runs in the state that the one before it left (after the
    report of its exception, if it threw at a DOM node). -/
inductive Calls (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) : St → List Listener → List (List Call) →
    List Out → St → Prop where
  | nil (st : St) : Calls P n ctx L t v st [] [] [] st
  | cons {st s s' st' : St} {l : Listener} {ls : List Listener} {c : List Call} {cs : List (List Call)}
      {o : Out} {os : List Out} :
      Seg P L t v l st c o → o ≠ .fuel → Direct L st s c → Grow L st s → (P.Only still → Still L st s) → s'.maps = s.maps → s'.vars = s.vars → s'.evs = s.evs →
      s'.fired = s.fired → s'.nev = s.nev → Direct L s s' [] →
      run P n (.listen l t v) ctx L st = (o, s) → (s' = s ∨ ∃ e, o = .thrown e ∧ s' = s.push (.reported L e)) →
      Calls P n ctx L t v s' ls cs os st' →
      Calls P n ctx L t v st (l :: ls) (c :: cs) (o :: os) st'

theorem Calls.dir {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener} {cs : List (List Call)}
    {os : List Out} (h : Calls P n ctx L t v st ls cs os st') : Direct L st st' cs.flatten := by
  induction h with
  | nil st => exact .refl L st
  | cons _ _ h1 _ _ _ _ _ _ _ h2 _ _ _ ih =>
    have := (h1.trans h2).trans ih
    simpa using this

theorem Calls.length {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener} {cs : List (List Call)}
    {os : List Out} (h : Calls P n ctx L t v st ls cs os st') : cs.length = ls.length ∧ os.length = ls.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

/-- **Each listener of a dispatch**: the state in which it is called, and what it calls. -/
theorem Calls.get {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener} {cs : List (List Call)}
    {os : List Out} (h : Calls P n ctx L t v st ls cs os st') : ∀ (i : Nat) (l : Listener), ls[i]? = some l →
      ∃ s c o, cs[i]? = some c ∧ os[i]? = some o ∧ Seg P L t v l s c o ∧ o ≠ .fuel ∧
        (∀ k ∈ st.fired, k ∈ s.fired) ∧ st.nev ≤ s.nev ∧ (∀ w, w < st.nev → Ev.Le (st.evs w) (s.evs w)) ∧
        (P.Only still → s.maps = st.maps ∧ s.vars = st.vars) := by
  induction h with
  | nil => intro i l h; simp at h
  | @cons st s s' st' l ls c cs o os h1 ho h2 hg hs m1 m2 m3 m4 m5 h3 _ _ h4 ih =>
    intro i l' hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨st, c, o, rfl, rfl, h1, ho, fun _ h => h, Nat.le_refl _, fun _ _ => .refl _, fun _ => ⟨rfl, rfl⟩⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨s2, c2, o2, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih i l' hi
      refine ⟨s2, c2, o2, by simpa using a1, by simpa using a2, a3, a4, fun k hk => a5 k (m4 ▸ hg.fired k hk),
        Nat.le_trans hg.nev (m5 ▸ a6), fun w hw => ?_, fun hp => ?_⟩
      · have := a7 w (m5 ▸ Nat.lt_of_lt_of_le hw hg.nev)
        rw [m3] at this
        exact (hg.evs w hw).trans this
      · obtain ⟨b1, b2⟩ := a8 hp
        exact ⟨b1.trans (m1.trans (hs hp).maps), b2.trans (m2.trans (hs hp).vars)⟩

/-- **The state in which a listener is called**, if none throws: the one that the listeners before it left. -/
theorem Calls.at {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener}
    {cs : List (List Call)} {os : List Out} (h : Calls P n ctx L t v st ls cs os st') (hok : ∀ o ∈ os, o = .ok) :
    ∀ (i : Nat) (l : Listener), ls[i]? = some l → ∃ s c,
      each (fun l => run P n (.listen l t v) ctx L) (ls.take i) st = (.ok, s) ∧ cs[i]? = some c ∧ Seg P L t v l s c .ok ∧
        (P.Only still → s.vars = st.vars) := by
  induction h with
  | nil => intro i l h; simp at h
  | @cons st s s' st' l ls c cs o os h1 _ _ _ hs _ m2 _ _ _ _ hrun hs' _ ih =>
    intro i l' hi
    have ho : o = .ok := hok o List.mem_cons_self
    subst ho
    have hs' : s' = s := by rcases hs' with h | ⟨e, h, _⟩; exact h; cases h
    subst hs'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨st, c, rfl, rfl, h1, fun _ => rfl⟩
    | succ i =>
      obtain ⟨s2, c2, a1, a2, a3, a4⟩ := ih (fun o ho => hok o (List.mem_cons_of_mem _ ho)) i l' (by simpa using hi)
      exact ⟨s2, c2, by simpa only [List.take_succ_cons, each, hrun, andThen] using a1, by simpa using a2, a3,
        fun hp => (a4 hp).trans (hs hp).vars⟩

theorem target_seg (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) (key : Key) (mods : List Modifier)
    (tgt : Target) (st s s' : St) (o : Out) (hl : s.log = st.log) (hm : s.maps = st.maps) (hv : s.vars = st.vars)
    (he : (s.evs v).ty = (st.evs v).ty) (hn : s.nev = st.nev)
    (hc : ¬ ((Modifier.once ∈ mods ∧ key ∈ st.fired) ∨ innerHandler mods (st.facts t v) = []))
    (hdce : ∀ k ty, ∀ s0 : St, ∀ o' s1, dce (run P n) ctx L k ty v t s0 = (o', s1) → ∃ c, Direct L s0 s1 c)
    (h : handlerStep (run P n) ctx L key tgt t v .call s = (o, s')) (ho : o ≠ .fuel) :
    ∃ c, Seg P L t v (.dir key mods tgt) st c o ∧ Direct L st s' c := by
  have back : ∀ {x}, Direct L s s' x → Direct L st s' x := fun ⟨new, e, f⟩ => ⟨new, by rw [e, hl], f⟩
  simp only [handlerStep] at h
  cases tgt with
  | fwd p =>
    obtain ⟨c, hd⟩ := hdce _ _ _ _ _ h
    exact ⟨c, by simp only [Seg, ite_eq_right hc]; exact ⟨n, ctx, s, s', hm, hv, hl, hn, he, he ▸ h, ho, hd⟩, back hd⟩
  | handler e =>
    have hh : s.hval e = st.hval e := by cases e <;> simp [St.hval, hv]
    simp only at h
    rw [hh] at h
    cases hf : st.hval e with
    | none =>
      simp only [hf] at h
      cases h
      exact ⟨[], by simp only [Seg, ite_eq_right hc, hf]; rfl, back (.refl L s)⟩
    | some f =>
      simp only [hf] at h
      exact ⟨[⟨key, f, t, v⟩], by simp only [Seg, ite_eq_right hc, hf]; rfl, back (run_call_dir P n _ ctx L s s' o h ho)⟩

theorem grow_dir_exists {L : Nat} {st st' : St} (h : Grow L st st') : ∃ c, Direct L st st' c := by
  obtain ⟨new, e, _⟩ := h.log
  exact ⟨_, new, e, rfl⟩

theorem dce_grow (P : Prog) (n : Nat) (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (t : This) (st : St) :
    Grow L st (dce (run P n) ctx L k ty v t st).2 :=
  dce_rule0 (grow_rule P) (run P n) (run_rule (grow_rule P) (only_true P) n) ctx L k ty v t st _ rfl

/-- **One listener.** -/
theorem run_listen_seg (P : Prog) (n : Nat) (l : Listener) (t : This) (v : Nat) (ctx : Ctx) (L : Nat)
    (st st' : St) (o : Out) (h : run P n (.listen l t v) ctx L st = (o, st')) (ho : o ≠ .fuel) :
    ∃ c, Seg P L t v l st c o ∧ Direct L st st' c := by
  cases n with
  | zero => simp only [run, Prod.mk.injEq] at h; exact absurd h.1.symm ho
  | succ n =>
    simp only [run] at h
    cases l with
    | raw f key => exact ⟨_, rfl, run_call_dir P n _ ctx L st st' o h ho⟩
    | wrap f r key => exact ⟨_, rfl, run_call_dir P n _ ctx L st st' o h ho⟩
    | dir key mods tgt =>
      simp only [listen] at h
      have hd : ∀ k ty, ∀ s0 : St, ∀ o' s1, dce (run P n) ctx L k ty v t s0 = (o', s1) → ∃ c, Direct L s0 s1 c :=
        fun k ty s0 o' s1 h => grow_dir_exists (by have := dce_grow P n ctx L k ty v t s0; rwa [h] at this)
      split at h
      · rename_i hon
        split at h
        · rename_i hf
          cases h
          exact ⟨[], by simp only [Seg, hon, hf, true_and, true_or, ite_true], .refl L st⟩
        · rename_i hf
          rcases steps_eq (run P n) ctx L key tgt t v mods (st.facts t v) (st.fire key) with hs | ⟨ms, hs⟩
          · rw [hs.2] at h
            cases h
            exact ⟨[], by simp only [Seg, hs.1, or_true, ite_true], .of_log rfl⟩
          · rw [hs.2] at h
            obtain ⟨m1, m2, m3, m4, m5⟩ := meths_log v ms (st.fire key)
            exact target_seg P n ctx L t v key mods tgt st _ st' o m1 m2 m3 (meths_ev v ms (st.fire key)).ty m4
              (by simp [hf, hs.1]) hd h ho
      · rename_i hon
        rcases steps_eq (run P n) ctx L key tgt t v mods (st.facts t v) st with hs | ⟨ms, hs⟩
        · rw [hs.2] at h
          cases h
          exact ⟨[], by simp only [Seg, hs.1, or_true, ite_true], .refl L st⟩
        · rw [hs.2] at h
          obtain ⟨m1, m2, m3, m4, m5⟩ := meths_log v ms st
          exact target_seg P n ctx L t v key mods tgt st _ st' o m1 m2 m3 (meths_ev v ms st).ty m4
            (by simp [hon, hs.1]) hd h ho

theorem listen_still (P : Prog) (n : Nat) (l : Listener) (t : This) (v : Nat) (ctx : Ctx) (L : Nat) (st : St)
    (h : P.Only still) : Still L st (run P n (.listen l t v) ctx L st).2 :=
  run_rule (still_rule P) h n (.listen l t v) ctx L st trivial

/-- **DispatchComponentEvent calls the listeners in order** (sec-dispatchcomponentevent). `done` are the listeners
    that were called: all of them if no listener throws, and otherwise those up to the one that threw.
    The list is the one of the state before the first call, whatever the calls do to the listener map. The dispatch
    throws only what the last listener called has thrown, and no listener before it has thrown. -/
theorem dce_calls (P : Prog) (n : Nat) (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (t : This) (st st' : St)
    (o : Out) (h : dce (run P n) ctx L k ty v t st = (o, st')) (ho : o ≠ .fuel) :
    ∃ done rest cs os, st.listeners k ty = done ++ rest ∧ (o = .ok → rest = [] ∧ ∀ x ∈ os, x = .ok) ∧
      Calls P n ctx L t v st done cs os st' ∧ Direct L st st' cs.flatten ∧
      (∀ e, o = .thrown e → ∃ os0, os = os0 ++ [.thrown e] ∧ ∀ x ∈ os0, x = .ok) := by
  suffices ∀ (ls : List Listener) (st : St), each (fun l => run P n (.listen l t v) ctx L) ls st = (o, st') →
      ∃ done rest cs os, ls = done ++ rest ∧ (o = .ok → rest = [] ∧ ∀ x ∈ os, x = .ok) ∧ Calls P n ctx L t v st done cs os st' ∧
        (∀ e, o = .thrown e → ∃ os0, os = os0 ++ [.thrown e] ∧ ∀ x ∈ os0, x = .ok) by
    obtain ⟨d, r, cs, os, h1, h2, h3, h4⟩ := this _ st h
    exact ⟨d, r, cs, os, h1, h2, h3, h3.dir, h4⟩
  intro ls
  induction ls with
  | nil => intro st h; cases h; exact ⟨[], [], [], [], rfl, fun _ => ⟨rfl, by simp⟩, .nil _, by simp⟩
  | cons l ls ih =>
    intro st h
    simp only [each] at h
    have hg := run_grow P n (.listen l t v) ctx L st
    have hst := listen_still P n l t v ctx L st
    generalize hr : run P n (.listen l t v) ctx L st = r at h hg hst
    obtain ⟨o1, s⟩ := r
    cases o1 with
    | ok =>
      simp only [andThen] at h
      obtain ⟨c, h1, h2⟩ := run_listen_seg P n l t v ctx L st s _ hr (by simp)
      obtain ⟨d, r, cs, os, h3, h4, h5, h6⟩ := ih s h
      exact ⟨l :: d, r, c :: cs, .ok :: os, by simp [h3], fun ho => ⟨(h4 ho).1, by simpa using (h4 ho).2⟩,
        .cons h1 (by simp) h2 hg hst rfl rfl rfl rfl rfl (.refl L s) hr (.inl rfl) h5,
        fun e he => by
          obtain ⟨os0, a, b⟩ := h6 e he
          exact ⟨.ok :: os0, by rw [a]; rfl, by simpa using b⟩⟩
    | thrown e =>
      simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, h1, h2⟩ := run_listen_seg P n l t v ctx L st s _ hr (by simp)
      exact ⟨[l], ls, [c], [.thrown e], rfl, by simp, .cons h1 (by simp) h2 hg hst rfl rfl rfl rfl rfl (.refl L s) hr (.inl rfl) (.nil _),
        fun e' he => ⟨[], by cases he; rfl, by simp⟩⟩
    | fuel =>
      simp only [andThen, Prod.mk.injEq] at h
      exact absurd h.1.symm ho

/-- **The listeners of an element for a DOM event** (sec-on-directive-element): they are called in order, also after
    one that throws, until one of them has called `stopImmediatePropagation()`. -/
theorem host_calls (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) :
    ∀ (ls : List Listener) (st st' : St) (o : Out), host (run P n) ctx L t v ls st = (o, st') → o ≠ .fuel →
      o = .ok ∧ ∃ done rest cs os, ls = done ++ rest ∧ (rest = [] ∨ 0 < (st'.evs v).stops) ∧
        Calls P n ctx L t v st done cs os st'
  | [], st, st', o, h, _ => by cases h; exact ⟨rfl, [], [], [], [], rfl, .inl rfl, .nil _⟩
  | l :: ls, st, st', o, h, ho => by
    simp only [host] at h
    split at h
    · rename_i hs; cases h; exact ⟨rfl, [], l :: ls, [], [], rfl, .inr hs, .nil _⟩
    · have hg := run_grow P n (.listen l t v) ctx L st
      have hst := listen_still P n l t v ctx L st
      split at h
      · rename_i s hr
        rw [hr] at hg hst
        obtain ⟨c, h1, h2⟩ := run_listen_seg P n l t v ctx L st s _ hr (by simp)
        obtain ⟨h0, d, r, cs, os, h3, h4, h5⟩ := host_calls P n ctx L t v ls s st' o h ho
        exact ⟨h0, l :: d, r, c :: cs, _ :: os, by simp [h3], h4, .cons h1 (by simp) h2 hg hst rfl rfl rfl rfl rfl (.refl L s) hr (.inl rfl) h5⟩
      · rename_i e s hr
        rw [hr] at hg hst
        obtain ⟨c, h1, h2⟩ := run_listen_seg P n l t v ctx L st s _ hr (by simp)
        obtain ⟨h0, d, r, cs, os, h3, h4, h5⟩ := host_calls P n ctx L t v ls _ st' o h ho
        exact ⟨h0, l :: d, r, c :: cs, _ :: os, by simp [h3], h4, .cons (s' := s.push (.reported L e)) h1 (by simp) h2 hg hst rfl rfl rfl rfl rfl (.push s _ rfl) hr (.inr ⟨e, rfl, rfl⟩) h5⟩
      · cases h; exact absurd rfl ho

end SvelteLegacy.Pkg91AnnexBLegacy10
