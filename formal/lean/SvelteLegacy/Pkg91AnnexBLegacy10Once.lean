/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): the listener of a directive with `once` on a component
  element (legacy.on.component-once) is also called: exactly once, by the first event (`component_once_called`).
  `component_once` alone would hold for an implementation that never calls it. `once_dir` is about every directive
  with `once`, also a forwarding one, whose function makes no call of its own.
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Forward

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-! ## Every directive with `once` -/

theorem steps_grow (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (key : Key) (tgt : Target) (t : This) (v : Nat)
    (as : List SvelteLegacy.Act) (st : St) :
    Grow L st (each (handlerStep (run P n) ctx L key tgt t v) as st).2 := by
  refine each_ind (Grow L) (.refl L) .trans _ _ _ fun a _ s => ?_
  cases a with
  | preventDefault => exact grow_meth L s v _
  | stopPropagation => exact grow_meth L s v _
  | stopImmediatePropagation => exact grow_meth L s v _
  | call =>
    simp only [handlerStep]
    split
    · exact dce_grow ..
    · split
      · exact .refl L s
      · exact run_grow ..

/-- **The function of a directive with `once`** (legacy.on.component-once), with a handler expression or
    forwarding: after it has been called, it has fired, which no execution undoes (`Grow.fired`), and a function that has
    fired does nothing when it is called again. -/
theorem once_dir (P : Prog) (n : Nat) (key : Key) (mods : List Modifier) (tgt : Target) (t : This) (v : Nat) (ctx : Ctx)
    (L : Nat) (st : St) (ho : Modifier.once ∈ mods) :
    (key ∈ st.fired → run P (n + 1) (.listen (.dir key mods tgt) t v) ctx L st = (.ok, st)) ∧
      key ∈ (run P (n + 1) (.listen (.dir key mods tgt) t v) ctx L st).2.fired := by
  have h1 : key ∈ st.fired → run P (n + 1) (.listen (.dir key mods tgt) t v) ctx L st = (.ok, st) := by
    intro h; simp [run, listen, ho, h]
  refine ⟨h1, ?_⟩
  by_cases h : key ∈ st.fired
  · rw [h1 h]; exact h
  · simp only [run, listen, ho, h, ite_true, ite_false]
    exact (steps_grow P n ctx L key tgt t v _ (st.fire key)).fired key List.mem_cons_self

/-! ## A directive that has fired has called its function -/

section
variable (key : Key) (l0 : Listener)

/-- The only listener with this key is `l0`. -/
def Held (st : St) : Prop := ∀ k, ∀ p ∈ st.maps k, p.2.key = key → p.2 = l0

/-- If the directive fires between `st` and `st'`, its function is called. -/
def Fires (st st' : St) : Prop :=
  Held key l0 st → Held key l0 st' ∧ callsVia key st.log ≤ callsVia key st'.log ∧
    (key ∈ st'.fired → key ∈ st.fired ∨ callsVia key st.log < callsVia key st'.log)

/-- `Fires`, for an execution that does not run out of fuel. -/
def FiresR (st : St) (r : R) : Prop := r.1 ≠ .fuel → Fires key l0 st r.2

variable {key l0}

theorem Fires.refl (st : St) : Fires key l0 st st := fun h => ⟨h, Nat.le_refl _, .inl⟩

theorem Fires.trans {a b c : St} (h : Fires key l0 a b) (h' : Fires key l0 b c) : Fires key l0 a c := by
  intro ha
  obtain ⟨h1, h2, h3⟩ := h ha
  obtain ⟨g1, g2, g3⟩ := h' h1
  refine ⟨g1, by omega, fun hk => ?_⟩
  rcases g3 hk with hk | hk
  · rcases h3 hk with hk | hk
    · exact .inl hk
    · exact .inr (by omega)
  · exact .inr (by omega)

theorem Fires.same {st st' : St} (hm : st'.maps = st.maps) (hf : st'.fired = st.fired) (hl : ∃ x, st'.log = st.log ++ x) :
    Fires key l0 st st' := by
  obtain ⟨x, hx⟩ := hl
  exact fun h => ⟨by simpa only [Held, hm] using h, by rw [hx, callsVia_append]; omega, by rw [hf]; exact .inl⟩

theorem Fires.push (st : St) (e : Entry) : Fires key l0 st (st.push e) := .same rfl rfl ⟨[e], rfl⟩

theorem Fires.add {st st' : St} {r : Nat} {e : String × Listener} (hm : st'.maps = upd st.maps r (st.maps r ++ [e]))
    (hf : st'.fired = st.fired) (hl : st'.log = st.log) (he : e.2.key ≠ key) : Fires key l0 st st' := by
  refine fun h => ⟨fun k p hp hk => ?_, by rw [hl]; exact Nat.le_refl _, by rw [hf]; exact .inl⟩
  rw [hm] at hp
  simp only [upd] at hp
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact h _ p hp hk
    · simp only [List.mem_singleton] at hp
      subst hp
      exact absurd hk he
  · exact h _ p hp hk

theorem andThen_fires {st : St} {r : R} {k : St → R} (h : FiresR key l0 st r) (hk : ∀ s, FiresR key l0 s (k s)) :
    FiresR key l0 st (andThen r k) := by
  obtain ⟨o, s⟩ := r
  cases o with
  | ok => exact fun ho => (h (by simp)).trans (hk s ho)
  | thrown e => exact h
  | fuel => exact h

theorem each_fires {α : Type} (g : α → St → R) : ∀ (l : List α) (st : St), (∀ a ∈ l, ∀ s, FiresR key l0 s (g a s)) →
    FiresR key l0 st (each g l st)
  | [], st, _ => fun _ => .refl st
  | a :: as, st, h => andThen_fires (h a List.mem_cons_self st) fun s =>
      each_fires g as s fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The statement about a task. -/
def FiresT (key : Key) (l0 : Listener) (st : St) (r : R) : Task → Prop
  | .listen l _ _ => (l.key = key → l = l0) → FiresR key l0 st r
  | _ => FiresR key l0 st r

theorem dce_fires {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task) (ctx : Ctx) (L k : Nat)
    (ty : String) (v : Nat) (t : This) (st : St) : FiresR key l0 st (dce rec ctx L k ty v t st) := by
  intro ho hh
  refine each_fires _ _ st (fun l hl s => ?_) ho hh
  obtain ⟨p, hp, rfl⟩ := mem_listeners hl
  exact hrec (.listen p.2 t v) ctx L s (hh k p hp)

theorem handlerStep_fires {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task) (ctx : Ctx) (L : Nat)
    (key' : Key) (tgt : Target) (t : This) (v : Nat) (a : SvelteLegacy.Act) (st : St) :
    FiresR key l0 st (handlerStep rec ctx L key' tgt t v a st) := by
  cases a with
  | call =>
    simp only [handlerStep]
    split
    · exact dce_fires hrec ctx L _ _ v t st
    · split
      · exact fun _ => .refl st
      · exact hrec (.call _) ctx L st
  | _ => exact fun _ => .same (st' := st.meth v _) rfl rfl ⟨[], (List.append_nil _).symm⟩

theorem host_fires {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task) (ctx : Ctx) (L : Nat)
    (t : This) (v : Nat) : ∀ (ls : List Listener) (st : St), (∀ l ∈ ls, l.key = key → l = l0) →
      FiresR key l0 st (host rec ctx L t v ls st)
  | [], st, _ => fun _ => .refl st
  | l :: ls, st, hT => by
    have h1 := hrec (.listen l t v) ctx L st (hT l List.mem_cons_self)
    have ih := host_fires hrec ctx L t v ls
    have hT' : ∀ l' ∈ ls, l'.key = key → l' = l0 := fun l' h => hT l' (List.mem_cons_of_mem _ h)
    simp only [host]
    split
    · exact fun _ => .refl st
    · split
      · rename_i s heq; rw [heq] at h1; exact fun ho => (h1 (by simp)).trans (ih s hT' ho)
      · rename_i e s heq; rw [heq] at h1
        exact fun ho => (Fires.trans (b := s) (h1 (by simp)) (.push s (.reported L e))).trans (ih _ hT' ho)
      · exact fun ho => absurd rfl ho

theorem path_fires {P : Prog} {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task)
    (hels : ∀ e ty, ∀ l ∈ P.elListeners e ty, l.key = key → l = l0) (ctx : Ctx) (L : Nat) (ty : String) (v : Nat) :
    ∀ (es : List Nat) (st : St), FiresR key l0 st (path rec P ctx L ty v es st)
  | [], st => fun _ => .refl st
  | e :: es, st => by
    simp only [path]
    split
    · exact fun _ => .refl st
    · exact andThen_fires (host_fires hrec ctx L _ v _ st (hels e ty)) fun s => path_fires hrec hels ctx L ty v es s

theorem loop_fires {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task) (ctx : Ctx) (L : Nat)
    (t : This) (v base : Nat) : ∀ (fs : List (Option Nat)) (i : Nat) (st : St),
      (loop rec ctx L t v base i fs st).1 ≠ .fuel → Fires key l0 st (loop rec ctx L t v base i fs st).2.2
  | [], _, st => fun _ => .refl st
  | none :: fs, i, st => loop_fires hrec ctx L t v base fs (i + 1) st
  | some f :: fs, i, st => by
    have h1 : FiresR key l0 st _ := hrec (.call ⟨.fn i, f, t, v⟩) ctx L st
    simp only [loop]
    split
    · exact fun ho => absurd rfl ho
    · rename_i hne
      split
      · exact fun _ => h1 hne
      · exact fun ho => (h1 hne).trans (loop_fires hrec ctx L t v base fs (i + 1) _ ho)

theorem cmd_fires {P : Prog} {rec : Rec} (hrec : ∀ task ctx L st, FiresT key l0 st (rec task ctx L st) task)
    (hels : ∀ e ty, ∀ l ∈ P.elListeners e ty, l.key = key → l = l0) (hh : ∀ h, key ≠ .handle h)
    (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (c : Cmd) (st : St) :
    FiresR key l0 st (cmd rec P ctx L cur c st) := by
  have eq : ∀ {st'}, st'.maps = st.maps → st'.fired = st.fired → st'.log = st.log → Fires key l0 st st' :=
    fun a b c => .same a b ⟨[], by simp [c]⟩
  have push : ∀ s e, Fires key l0 s (s.push e) := fun s e => .same rfl rfl ⟨[e], rfl⟩
  cases c with
  | prevent => intro _; cases cur <;> exact eq rfl rfl rfl
  | stopP => intro _; cases cur <;> exact eq rfl rfl rfl
  | stopI => intro _; cases cur <;> exact eq rfl rfl rfl
  | throw n => exact fun _ => .refl st
  | mkDisp s =>
    simp only [cmd]
    split
    · exact fun _ => eq rfl rfl rfl
    · split
      · exact fun _ => .refl st
      · exact fun _ => eq rfl rfl rfl
  | mkBub s =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · split
      · exact fun _ => .refl st
      · exact fun _ => eq rfl rfl rfl
  | dispatch s ty detail o =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun _ => push st _
    · simp only [dispatchFrom]
      split
      · exact fun _ => push st _
      · split
        · exact fun _ => .refl st
        · refine andThen_fires (fun ho => ?_) fun s _ => push s _
          exact (Fires.same (st := readOpts L o st) (st' := (readOpts L o st).create _) rfl rfl ⟨[], (List.append_nil _).symm⟩).trans
            ((dce_fires hrec ctx L _ ty _ _ _ ho)) |> Fires.trans (Fires.same (st := st) (st' := readOpts L o st)
              (readOpts_log L o st).2.2.1 (readOpts_log L o st).2.2.2.2.1 ⟨_, (readOpts_log L o st).1⟩)
  | bubble s ty =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · split
      · exact fun _ => .refl st
      · simp only [bubbleFrom]
        split
        · exact fun _ => push st _
        · exact andThen_fires (dce_fires hrec ctx L _ ty _ _ st) fun s _ => push s _
  | handlers fs =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun ho => (loop_fires hrec ctx L _ _ _ fs 0 st ho).trans (.same rfl rfl ⟨[], by simp [St.queue]⟩)
  | dom e ty b c =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun ho => (eq rfl rfl rfl).trans (path_fires hrec hels ctx L ty _ _ _ ho)
  | on r ty f s =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun _ => .add (r := r) (e := (ty, .wrap f r (.handle st.next))) rfl rfl rfl (hh _).symm
  | off s =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun _ h => ⟨fun k p hp => h k p (List.mem_filter.mp hp).1, Nat.le_refl _, .inl⟩
  | mountOn r ty f =>
    simp only [cmd]
    split
    · exact fun _ => .refl st
    · exact fun _ => .add (r := r) (e := (ty, .raw f (.handle st.next))) rfl rfl rfl (hh _).symm
  | setVar x f => exact fun _ => eq rfl rfl rfl
  | mount r => exact hrec (.inst r) ctx L st

theorem direct_count {L : Nat} {a b : St} {c : Call} {cs : List Call} (h : Direct L a b cs) (hc : c ∈ cs) (hk : c.via = key) :
    callsVia key a.log < callsVia key b.log := by
  obtain ⟨new, e, rfl⟩ := h
  obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.mp hc
  have : 0 < callsVia key new := by
    refine List.countP_pos_iff.mpr ⟨x, hx, ?_⟩
    cases x <;> simp only [Entry.callAt, reduceCtorEq] at hxc
    split at hxc
    · cases hxc; simpa using hk
    · cases hxc
  rw [e, callsVia_append]
  omega

/-- **Every execution of every program**: if a directive with the only modifier `once` and a handler expression that is a
    function fires, this function is called. -/
theorem run_fires {P : Prog} {mods : List Modifier} {f : Nat} (hm : ∀ m ∈ mods, m = .once)
    (hels : ∀ e ty, ∀ l ∈ P.elListeners e ty, l.key = key → l = .dir key mods (.handler (.const f)))
    (hmap : ∀ k, ∀ p ∈ P.initMap k, p.2.key = key → p.2 = .dir key mods (.handler (.const f)))
    (hh : ∀ h, key ≠ .handle h) : ∀ n task ctx L st,
      FiresT key (.dir key mods (.handler (.const f))) st (run P n task ctx L st) task := by
  intro n
  induction n with
  | zero =>
    intro task ctx L st
    cases task with
    | listen l t v => exact fun _ ho => absurd rfl ho
    | call c => exact fun ho => absurd rfl ho
    | inst k => exact fun ho => absurd rfl ho
  | succ n ih =>
    intro task ctx L st
    cases task with
    | call c =>
      intro ho
      exact (Fires.push st (.call L c (st.evs c.ev))).trans
        (each_fires _ _ _ (fun c' _ s => cmd_fires ih hels hh ctx (L + 1) _ c' s) ho)
    | inst k =>
      simp only [FiresT, run]
      split
      · exact fun _ => .refl st
      · have he : Fires key (.dir key mods (.handler (.const f))) st (st.enter P k) := by
          refine fun h => ⟨fun j p hp hk => ?_, Nat.le_refl _, .inl⟩
          simp only [St.enter, upd] at hp
          split at hp
          · exact hmap k p hp hk
          · exact h j p hp hk
        refine andThen_fires (fun ho => he.trans (each_fires _ _ _ (fun c' _ s => cmd_fires ih hels hh _ _ _ c' s) ho)) fun s1 => ?_
        exact andThen_fires (each_fires _ _ _ fun j _ s => ih (.inst j) _ _ s) fun s2 _ => .same rfl rfl ⟨[], by simp⟩
    | listen l t v =>
      intro hT
      cases l with
      | raw g key' => exact ih (.call _) ctx L st
      | wrap g r key' => exact ih (.call _) ctx L st
      | dir key' mods' tgt =>
        by_cases hk : key' = key
        · have := hT hk
          simp only [Listener.dir.injEq] at this
          obtain ⟨rfl, rfl, rfl⟩ := this
          simp only [run, listen, inner_component hm]
          split
          · split
            · exact fun _ => .refl st
            · intro ho
              simp only [each, handlerStep, St.hval] at ho ⊢
              have hc : FiresR key' _ (st.fire key') _ := ih (.call ⟨key', f, t, v⟩) ctx L (st.fire key')
              generalize hr : run P n (.call ⟨key', f, t, v⟩) ctx L (st.fire key') = r at ho hc ⊢
              obtain ⟨o, s⟩ := r
              have ho1 : o ≠ .fuel := by rintro rfl; exact ho rfl
              have he : (andThen (o, s) fun st => (.ok, st)).2 = s := by cases o <;> rfl
              rw [he]
              have hd := direct_count (key := key') (run_call_dir P n _ ctx L _ s o hr ho1) List.mem_cons_self rfl
              intro hst
              obtain ⟨a, b, _⟩ := hc ho1 hst
              exact ⟨a, b, fun _ => .inr hd⟩
          · exact each_fires _ _ _ fun a _ s => handlerStep_fires ih ctx L _ _ t v a s
        · simp only [run, listen]
          have hfire : Fires key (.dir key mods (.handler (.const f))) st (st.fire key') :=
            fun h => ⟨h, Nat.le_refl _, fun h => (List.mem_cons.mp h).elim (fun e => absurd e.symm hk) .inl⟩
          split
          · split
            · exact fun _ => .refl st
            · exact fun ho => hfire.trans (each_fires _ _ _ (fun a _ s => handlerStep_fires ih ctx L _ _ t v a s) ho)
          · exact each_fires _ _ _ fun a _ s => handlerStep_fires ih ctx L _ _ t v a s

end

/-! ## Exactly once -/

theorem step_ok {P : Prog} {n : Nat} {st st' : St} {c : Cmd} (h : step P n st c = (.ok, st')) :
    (cmd (run P n) P none 0 none c st).1 ≠ .fuel := by
  intro hf
  simp only [step, hf, Prod.mk.injEq, reduceCtorEq, false_and] at h

theorem Calls.fired {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener}
    {cs : List (List Call)} {os : List Out} (h : Calls P n ctx L t v st ls cs os st') : ∀ k ∈ st.fired, k ∈ st'.fired := by
  induction h with
  | nil => exact fun _ h => h
  | cons _ _ _ hg _ _ _ _ m4 _ _ _ _ _ ih => exact fun k hk => ih k (by rw [m4]; exact hg.fired k hk)

theorem dispatch_fires (P : Prog) (n : Nat) (ctx : Ctx) (L k : Nat) (ty : String) (detail : Val) (o : Opts) (st st' : St)
    (key : Key) (mods : List Modifier) (tgt : Target) (ho : Modifier.once ∈ mods) (hl : .dir key mods tgt ∈ st.listeners k ty)
    (h : dispatchFrom (run P n) P ctx L k ty detail o st = (.ok, st')) : key ∈ st'.fired := by
  obtain ⟨_, h2, h3⟩ := dispatch_spec P n ctx L k ty detail o st st' .ok h (by simp)
  have hne : st.listeners k ty ≠ [] := List.ne_nil_of_mem hl
  by_cases hn : o = .null
  · exact absurd (h2 hne hn).1 (by simp)
  obtain ⟨done, rest, cs, os, s1, c1, c2, c3, c4, _, c6, c5⟩ := h3 hne hn
  rw [(c2 rfl).1, List.append_nil] at c1
  rw [c1] at hl
  rw [c6 rfl]
  show key ∈ s1.fired
  clear c1 c2 c6 c4 c5 h h2 h3
  generalize dispatched L ty detail o st = s0 at c3
  induction c3 with
  | nil => simp at hl
  | @cons a s s' b l ls c cs o os _ hno _ _ _ _ _ _ m4 _ _ hr _ hrest ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · have hf : key ∈ s'.fired := by
        rw [m4]
        cases n with
        | zero => simp only [run, Prod.mk.injEq] at hr; exact absurd hr.1.symm hno
        | succ n => have := (once_dir P n key mods tgt (P.thisOf st k) st.nev ctx L a ho).2; rwa [hr] at this
      exact hrest.fired key hf
    · exact ih hl

/-- **`once` on a component element: exactly once** (legacy.on.component-once, legacy.on.component). Whatever a program has done
    before, and also if the function dispatches the event again: when a dispatch of the type from the instance has
    completed, the function of a directive with `once` has been called exactly once since the start of the
    program. -/
theorem component_once_called {P : Prog} (hP : P.Only (rooted P)) (n k i p f : Nat) (d : Dir) (hd : (P.insts k).dirs[i]? = some d)
    (hp : (P.insts k).parent = some p) (hh : d.h = some (.const f)) (ho : Modifier.once ∈ d.mods)
    (hm : ∀ m ∈ d.mods, m = .once) (cs : List Cmd) (hcs : ∀ c ∈ cs, rooted P c) (st st' : St) (he : exec P n cs = (.ok, st))
    (hl : st.live k = true) (m : Nat) (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (s : Nat) (detail : Val) (o : Opts)
    (hs : st.disps s = some (.client k)) (h : cmd (run P m) P ctx L cur (.dispatch s d.ty detail o) st = (.ok, st')) :
    callsVia (.comp k i) st'.log = 1 := by
  have hels : ∀ e ty, ∀ l ∈ P.elListeners e ty, l.key = .comp k i → l = .dir (.comp k i) d.mods (.handler (.const f)) := by
    intro e ty l hl hk
    simp only [Prog.elListeners, List.mem_map] at hl
    obtain ⟨⟨_, _⟩, _, rfl⟩ := hl
    simp [Dir.listener, Listener.key] at hk
  have hmap : ∀ j, ∀ q ∈ P.initMap j, q.2.key = .comp k i → q.2 = .dir (.comp k i) d.mods (.handler (.const f)) := by
    intro j q hq hk
    simp only [Prog.initMap] at hq
    split at hq <;> simp only [List.mem_map] at hq <;> obtain ⟨⟨x, y⟩, hx, rfl⟩ := hq
    · simp only [Dir.listener, Listener.key, Key.comp.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      have := (List.mem_zipIdx_iff_getElem?).mp hx
      rw [hd] at this
      cases this
      simp only [Dir.listener, show x.h = _ from hh]
    · simp [Listener.key] at hk
  have hrun := run_fires hm hels hmap (by simp)
  let l0 := Listener.dir (.comp k i) d.mods (.handler (.const f))
  -- in the state after the program, a directive that has fired has called its function
  have inv : ∀ (cs : List Cmd) (a b : St), Held (.comp k i) l0 a → ((.comp k i) ∈ a.fired → 0 < callsVia (.comp k i) a.log) →
      each (fun c st => step P n st c) cs a = (.ok, b) →
      Held (.comp k i) l0 b ∧ ((.comp k i) ∈ b.fired → 0 < callsVia (.comp k i) b.log) := by
    intro cs
    induction cs with
    | nil => intro a b h1 h2 h; cases h; exact ⟨h1, h2⟩
    | cons c cs ih =>
      intro a b h1 h2 h
      simp only [each] at h
      have hok : ∀ s1, step P n a c = (.ok, s1) → Held (.comp k i) l0 s1 ∧ ((.comp k i) ∈ s1.fired → 0 < callsVia (.comp k i) s1.log) := by
        intro s1 hs1
        obtain ⟨x, y, z⟩ := cmd_fires (hrun n) hels (by simp) none 0 none c a (step_ok hs1) h1
        obtain ⟨pre, e1, _⟩ := step_eq P n a c
        rw [hs1] at e1
        simp only at e1
        rw [e1]
        refine ⟨x, fun hf => ?_⟩
        simp only [callsVia_append]
        rcases z hf with hf | hf
        · have := h2 hf; omega
        · omega
      generalize hr : step P n a c = r at h hok
      obtain ⟨o1, s1⟩ := r
      cases o1 with
      | ok => exact ih s1 b (hok s1 rfl).1 (hok s1 rfl).2 h
      | _ => simp [andThen] at h
  obtain ⟨i1, i2⟩ := inv cs P.start st (by simp [Held, Prog.start]) (by simp [Prog.start]) he
  obtain ⟨_, _, j3⟩ := cmd_fires (hrun m) hels (by simp) ctx L cur (.dispatch s d.ty detail o) st (by rw [h]; simp) i1
  rw [h] at j3
  simp only at j3
  have hg : Good P st := by have := exec_good hP n cs P.start (good_start P) hcs; rwa [show each _ cs P.start = _ from he] at this
  have hfired : (.comp k i) ∈ st'.fired := by
    simp only [cmd, hs] at h
    refine dispatch_fires P m ctx L k d.ty detail o st st' (.comp k i) d.mods (.handler (.const f)) ho ?_ h
    rw [child_listeners hg hp hl]
    simp only [Prog.compListeners, List.mem_map, List.mem_filter]
    exact ⟨(d, i), ⟨List.mem_zipIdx_iff_getElem?.mpr hd, by simp⟩, by simp [Dir.listener, hh]⟩
  have hge : 0 < callsVia (.comp k i) st'.log := by
    rcases j3 hfired with hf | hf
    · have := i2 hf
      have hgr := cmd_grow P m ctx L cur (.dispatch s d.ty detail o) st
      rw [h] at hgr
      obtain ⟨x, hx, _⟩ := hgr.log
      simp only at hx
      rw [hx, callsVia_append]
      omega
    · omega
  have hle : callsVia (.comp k i) st'.log ≤ 1 := by
    have hst := once_state P n k i d hd ho cs
    rw [he] at hst
    have := (once_state_cmd P m k i d hd ho ctx L cur (.dispatch s d.ty detail o) st hst).2.2
    rwa [h] at this
  omega

end SvelteLegacy.Pkg91AnnexBLegacy10
