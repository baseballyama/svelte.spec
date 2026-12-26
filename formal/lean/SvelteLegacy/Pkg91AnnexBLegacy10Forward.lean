/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): `on:` directives of component elements and
  forwarding directives (sec-component-events), DOM events, `createBubbler`, `handlers`, creation
  outside of a component, and server rendering.
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-! ## Directives of a component element -/

theorem inner_component {mods : List Modifier} (h : ∀ m ∈ mods, m = .once) (e : SvelteLegacy.Ev) :
    innerHandler mods e = [.call] := by
  have no : ∀ m, m ≠ Modifier.once → m ∉ mods := fun m hm hmem => hm (h m hmem)
  simp [innerHandler, no]

/-- **An `on:` directive with a handler on a component element** (legacy.on.component,
    legacy.on.component-once). A dispatch of `ty` from instance `k` that completes performs, for the directives for
    `ty` of its element, in source order, the calls `cs`, and no others; for one with a handler
    expression this is one call of the value that the expression has at its turn (none if it is null
    or undefined), with the event, except that with `once` there is no call if the directive has been called
    before. `s` is the state at its turn: the one that the listeners before it left. The hypothesis on the modifiers is legacy.on.early.component-modifier. -/
theorem component_on {P : Prog} {st st' : St} (hg : Good P st) {k p : Nat} (hp : (P.insts k).parent = some p)
    (hl : st.live k = true) (n : Nat) (ctx : Ctx) (L : Nat) (ty : String) (detail : Val) (o : Opts)
    (h : dispatchFrom (run P n) P ctx L k ty detail o st = (.ok, st')) :
    ∃ cs : List (List Call), Direct L st st' cs.flatten ∧ cs.length = (P.compListeners p k ty).length ∧
      ∀ (i : Nat) (key : Key) (mods : List Modifier) (e : HExp), (P.compListeners p k ty)[i]? = some (.dir key mods (.handler e)) → (∀ m ∈ mods, m = .once) →
        ∃ s : St, each (fun l => run P n (.listen l (P.thisOf st k) st.nev) ctx L) ((P.compListeners p k ty).take i)
            (dispatched L ty detail o st) = (.ok, s) ∧ (P.Only still → s.vars = st.vars) ∧
          cs[i]? = some (if Modifier.once ∈ mods ∧ key ∈ s.fired then []
            else ((s.hval e).map fun f => ⟨key, f, P.thisOf st k, st.nev⟩).toList) := by
  rw [← child_listeners hg hp hl ty]
  obtain ⟨h1, h2, h3⟩ := dispatch_spec P n ctx L k ty detail o st st' .ok h (by simp)
  by_cases he : st.listeners k ty = []
  · refine ⟨[], by rw [(h1 he).2]; exact .push st _ rfl, by rw [he]; rfl, fun i _ _ _ hi => ?_⟩
    rw [he] at hi
    simp at hi
  · by_cases hn : o = .null
    · exact absurd (h2 he hn).1 (by simp)
    · obtain ⟨done, rest, cs, os, s1, c1, c2, c3, c4, _⟩ := h3 he hn
      rw [(c2 rfl).1, List.append_nil] at c1
      rw [c1]
      refine ⟨cs, c4, c3.length.1, fun i key mods e hi hm => ?_⟩
      obtain ⟨s, c, a0, a1, a3, a8⟩ := c3.at (c2 rfl).2 i _ hi
      obtain ⟨_, _, _, _, _, r6⟩ := readOpts_log L o st
      refine ⟨s, a0, fun hp => ?_, ?_⟩
      · exact (a8 hp).trans r6
      · rw [a1]
        simp only [Seg, inner_component hm, List.cons_ne_nil, or_false] at a3
        split at a3 <;> rename_i hx <;> rw [a3]
        · rw [ite_eq_left hx]
        · rw [ite_eq_right hx]

/-- What holds for the directive `i` of the component element of `k`, if it has `once`, in every state of an execution: the
    listener with its key is the one of a directive with `once`; its function has not been called before the
    directive has fired, and not more than once after. -/
def OnceState (k i : Nat) (st : St) : Prop :=
  (∀ k', ∀ p ∈ st.maps k', OnceKey (.comp k i) p.2) ∧
    ((.comp k i) ∉ st.fired → callsVia (.comp k i) st.log = 0) ∧ callsVia (.comp k i) st.log ≤ 1

theorem once_state_cmd (P : Prog) (n k i : Nat) (d : Dir) (hd : (P.insts k).dirs[i]? = some d)
    (ho : Modifier.once ∈ d.mods) (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (c : Cmd) (st : St)
    (h : OnceState k i st) : OnceState k i (cmd (run P n) P ctx L cur c st).2 := by
  have hR := once_rule P (.comp k i) (by simp) (by simp)
    (fun e ty l hl hk => by
      simp only [Prog.elListeners, List.mem_map] at hl
      obtain ⟨⟨_, _⟩, _, rfl⟩ := hl
      simp [Dir.listener, Listener.key] at hk)
    (fun j p hp hk => by
      simp only [Prog.initMap] at hp
      split at hp <;> simp only [List.mem_map] at hp <;> obtain ⟨⟨x, m⟩, hx, rfl⟩ := hp
      · simp only [Dir.listener, Listener.key, Key.comp.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        have := (List.mem_zipIdx_iff_getElem?).mp hx
        rw [hd] at this
        cases this
        exact ho
      · simp [Listener.key] at hk)
  obtain ⟨m, a, b⟩ := h
  obtain ⟨m', y⟩ := run_cmd_rule hR (only_true P) n ctx L cur c st trivial m
  refine ⟨m', ?_⟩
  by_cases hf : (.comp k i) ∈ st.fired
  · obtain ⟨z, w⟩ := y.1 hf
    exact ⟨fun h => absurd z h, by omega⟩
  · have := a hf
    rcases y.2 hf with ⟨z, w⟩ | ⟨z, w⟩
    · exact ⟨fun _ => by omega, by omega⟩
    · exact ⟨fun h => absurd z h, by omega⟩

theorem once_state (P : Prog) (n k i : Nat) (d : Dir) (hd : (P.insts k).dirs[i]? = some d)
    (ho : Modifier.once ∈ d.mods) (cs : List Cmd) : OnceState k i (exec P n cs).2 := by
  suffices ∀ cs st, OnceState k i st → OnceState k i (each (fun c st => step P n st c) cs st).2 from
    this cs P.start ⟨by simp [Prog.start], fun _ => rfl, Nat.zero_le _⟩
  intro cs
  induction cs with
  | nil => exact fun st h => h
  | cons c cs ih =>
    intro st h
    have key : OnceState k i (step P n st c).2 := by
      obtain ⟨m, a, b⟩ := once_state_cmd P n k i d hd ho none 0 none c st h
      obtain ⟨pre, h1, h2⟩ := step_eq P n st c
      have e1 : callsVia (.comp k i) pre = 0 := by rw [h2]; split <;> simp [callsVia]
      have e2 : ∀ es : List Err, callsVia (.comp k i) (es.map .later) = 0 := by
        intro es
        simp only [callsVia, List.countP_eq_zero, List.mem_map]
        rintro _ ⟨_, _, rfl⟩
        simp
      rw [h1]
      refine ⟨m, ?_⟩
      simp only [callsVia_append, e1, e2, Nat.add_zero]
      exact ⟨a, b⟩
    simp only [each, andThen]
    split
    · rename_i s heq; rw [heq] at key; exact ih s key
    · exact key

/-- **`once` on a component element** (legacy.on.component-once). In every execution of every program, whatever is
    dispatched from wherever, the listener of a directive with `once` on a component element is called at
    most once. -/
theorem component_once (P : Prog) (n k i : Nat) (d : Dir) (hd : (P.insts k).dirs[i]? = some d)
    (ho : Modifier.once ∈ d.mods) (cs : List Cmd) : callsVia (.comp k i) (exec P n cs).2.log ≤ 1 :=
  (once_state P n k i d hd ho cs).2.2

/-! ## Forwarding -/

/-- The calls that the listeners of instance `k` for `ty` make, when an event of type `ety` is dispatched with this
    value `t` and event `v`: a forwarding directive makes those of the listeners for `ety` of the instance
    that contains it. `b` bounds the number of instances on the way (`expect_eq`). -/
def expect (st : St) (ety : String) (t : This) (v : Nat) : Nat → String → Nat → List Call
  | 0, _, _ => []
  | b + 1, ty, k => (st.listeners k ty).flatMap fun
    | .dir key _ (.handler e) => ((st.hval e).map fun f => ⟨key, f, t, v⟩).toList
    | .dir _ _ (.fwd p) => expect st ety t v b ety p
    | l => [l.callAs t v]

/-- The directives of component elements have no modifiers, and an instance is created after the one that contains
    its element. -/
structure Plain (P : Prog) : Prop where
  mods : ∀ k, ∀ d ∈ (P.insts k).dirs, d.mods = []
  parent : ∀ k p, (P.insts k).parent = some p → p < k

theorem listener_cases {P : Prog} {st : St} (hg : Good P st) {k : Nat} {ty : String} {l : Listener}
    (h : l ∈ st.listeners k ty) :
    (∃ p d i, (P.insts k).parent = some p ∧ d ∈ (P.insts k).dirs ∧ l = d.listener p (.comp k i)) ∨
      ∀ key mods tgt, l ≠ .dir key mods tgt := by
  by_cases hl : st.live k = true
  · cases hp : (P.insts k).parent with
    | none => exact .inr (root_no_dir hg hp hl ty l h)
    | some p =>
      rw [child_listeners hg hp hl] at h
      simp only [Prog.compListeners, List.mem_map, List.mem_filter] at h
      obtain ⟨⟨d, i⟩, ⟨hd, _⟩, rfl⟩ := h
      exact .inl ⟨p, d, i, rfl, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hd), rfl⟩
  · simp [St.listeners, hg.dead k (by simpa using hl)] at h

/-- The bound does not matter. -/
theorem expect_bound {P : Prog} {st : St} (hg : Good P st) (hP : Plain P) (ety : String) (t : This) (v : Nat) :
    ∀ b b' k ty, k < b → k < b' → expect st ety t v b ty k = expect st ety t v b' ty k := by
  intro b
  induction b with
  | zero => intro _ k ty h; omega
  | succ b ih =>
    intro b' k ty hk hk'
    cases b' with
    | zero => omega
    | succ b' =>
      simp only [expect, List.flatMap]
      congr 1
      refine List.map_congr_left fun l hl => ?_
      rcases listener_cases hg hl with ⟨p, d, i, h1, _, rfl⟩ | h
      · have hpk := hP.parent k p h1
        simp only [Dir.listener]
        cases d.h with
        | none => exact ih b' p ety (by omega) (by omega)
        | some e => rfl
      · cases l with
        | dir key mods tgt => exact absurd rfl (h key mods tgt)
        | _ => rfl

/-- The calls of one listener, by its kind. -/
def expectOne (st : St) (ety : String) (t : This) (v : Nat) : Listener → List Call
  | .dir key _ (.handler e) => ((st.hval e).map fun f => ⟨key, f, t, v⟩).toList
  | .dir _ _ (.fwd p) => expect st ety t v (p + 1) ety p
  | l => [l.callAs t v]

/-- **What `expect` says** (legacy.on.forward-component): the calls of the listeners of `k` for `ty`, in order, where
    a forwarding directive stands for the calls of the listeners of the enclosing instance `p` for the type of the
    event, in its place. -/
theorem expect_eq {P : Prog} {st : St} (hg : Good P st) (hP : Plain P) (ety : String) (t : This) (v k : Nat) (ty : String) :
    expect st ety t v (k + 1) ty k = (st.listeners k ty).flatMap (expectOne st ety t v) := by
  simp only [expect, List.flatMap]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  rcases listener_cases hg hl with ⟨p, d, i, h1, _, rfl⟩ | h
  · have hpk := hP.parent k p h1
    simp only [Dir.listener]
    cases d.h with
    | none => exact expect_bound hg hP ety t v _ _ p ety (by omega) (by omega)
    | some e => rfl
  · cases l with
    | dir key mods tgt => exact absurd rfl (h key mods tgt)
    | _ => rfl

theorem list_eq_map {α β : Type} {ls : List α} {cs : List β} {g : α → β} (hn : cs.length = ls.length)
    (h : ∀ (i : Nat) (l : α), ls[i]? = some l → cs[i]? = some (g l)) : cs = ls.map g := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  cases hl : ls[i]? with
  | some l => rw [h i l hl]; rfl
  | none =>
    rw [List.getElem?_eq_none_iff] at hl
    exact List.getElem?_eq_none (by omega)

theorem expect_congr {st st' : St} (hm : st'.maps = st.maps) (hv : st'.vars = st.vars) (ety : String) (t : This) (v : Nat) :
    ∀ b ty k, expect st' ety t v b ty k = expect st ety t v b ty k := by
  have hh : ∀ e, st'.hval e = st.hval e := by intro e; cases e <;> simp [St.hval, hv]
  intro b
  induction b with
  | zero => intros; rfl
  | succ b ih =>
    intro ty k
    simp only [expect, St.listeners, hm, ih, hh]

/-- **The exact calls of DispatchComponentEvent** (sec-dispatchcomponentevent, legacy.on.component,
    legacy.on.forward-component), through any number of instances that forward the event, in a program whose
    functions add and remove no listeners and assign no handler variables while they are called
    (they can do everything else, for example dispatch other events). -/
theorem dce_exact {P : Prog} (hs : P.Only still) (hP : Plain P) {st0 : St} (hg : Good P st0) (ety : String) (t : This)
    (v : Nat) : ∀ b k, k < b → ∀ (n : Nat) (ctx : Ctx) (L : Nat) (ty : String) (st st' : St), st.maps = st0.maps →
      st.vars = st0.vars → v < st.nev → (st.evs v).ty = ety → dce (run P n) ctx L k ty v t st = (.ok, st') →
      Direct L st st' (expect st0 ety t v b ty k) := by
  intro b
  induction b with
  | zero => intro k h; omega
  | succ b ih =>
    intro k hk n ctx L ty st st' hm hv hlt hty h
    obtain ⟨done, rest, cs, os, h1, h2, h3, h4, _⟩ := dce_calls P n ctx L k ty v t st st' .ok h (by simp)
    obtain ⟨rfl, hok⟩ := h2 rfl
    rw [List.append_nil] at h1
    have hls : st.listeners k ty = st0.listeners k ty := by simp only [St.listeners, hm]
    simp only [expect, List.flatMap]
    rw [← list_eq_map (cs := cs) (by rw [← hls, h1]; exact h3.length.1) fun i l hi => ?_]
    · exact h4
    rw [← hls, h1] at hi
    obtain ⟨s, c, o, a1, a2, a3, _, _, a6, a7, a8⟩ := h3.get i l hi
    obtain ⟨m1, m2⟩ := a8 hs
    have hmem : l ∈ st0.listeners k ty := by rw [← hls, h1]; exact List.mem_of_getElem? hi
    rw [a1]
    congr 1
    rcases listener_cases hg hmem with ⟨p, d, j, b1, b2, rfl⟩ | hnd
    · have hpk := hP.parent k p b1
      have hno := hP.mods k d b2
      simp only [Dir.listener, Seg, hno, List.not_mem_nil, false_and, false_or,
        inner_component (mods := []) (by simp), List.cons_ne_nil, ite_false] at a3
      simp only [Dir.listener]
      cases hh : d.h with
      | some e =>
        simp only [hh] at a3 ⊢
        have : s.hval e = st0.hval e := by cases e <;> simp [St.hval, m2, hv]
        rw [a3, this]
      | none =>
        simp only [hh] at a3 ⊢
        obtain ⟨n', ctx', s1, s2, c1, c2, _, c3, c4, c5, _, c6⟩ := a3
        have ho : o = .ok := hok o (List.mem_of_getElem? a2)
        subst ho
        have hty' : (s.evs v).ty = ety := (a7 v hlt).ty.trans hty
        rw [hty'] at c4 c5
        exact c6.unique (ih p (by omega) n' ctx' L ety s1 s2 (c1.trans (m1.trans hm)) (c2.trans (m2.trans hv))
          (c3 ▸ Nat.lt_of_lt_of_le hlt a6) c4 c5)
    · cases l with
      | dir key mods tgt => exact absurd rfl (hnd key mods tgt)
      | _ => exact a3

/-- **The exact calls of a dispatcher** (legacy.on.component, legacy.on.forward-component,
    legacy.dispatcher.dispatch), in such a program: those of `expect`, with the new event. -/
theorem dispatch_exact {P : Prog} (hs : P.Only still) (hP : Plain P) {st st' : St} (hg : Good P st) (n : Nat)
    (ctx : Ctx) (L k : Nat) (ty : String) (detail : Val) (o : Opts)
    (h : dispatchFrom (run P n) P ctx L k ty detail o st = (.ok, st')) :
    Direct L st st' ((st.listeners k ty).flatMap (expectOne st ty (P.thisOf st k) st.nev)) := by
  rw [← expect_eq hg hP]
  simp only [dispatchFrom] at h
  split at h
  · rename_i he
    cases h
    simp only [expect, he, List.flatMap_nil]
    exact .push st _ rfl
  · split at h
    · cases h
    · change andThen (dce (run P n) ctx L k ty st.nev (P.thisOf st k) (dispatched L ty detail o st)) _ = _ at h
      obtain ⟨r1, r2, r3, r4, _, r6⟩ := readOpts_log L o st
      have hd0 : Direct L st (dispatched L ty detail o st) [] := ⟨_, r1, by cases o <;> rfl⟩
      generalize hr : dce (run P n) ctx L k ty st.nev (P.thisOf st k) (dispatched L ty detail o st) = r at h
      obtain ⟨o1, s1⟩ := r
      cases o1 with
      | ok =>
        simp only [andThen, Prod.mk.injEq, true_and] at h
        subst h
        have := dce_exact hs hP hg ty (P.thisOf st k) st.nev (k + 1) k (Nat.lt_succ_self k) n ctx L ty
          (dispatched L ty detail o st) s1 r3 r6 (by simp [dispatched, St.create, r2])
          (by simp [dispatched, St.create, r2, upd, newEvent]) hr
        simpa using (hd0.trans this).trans (.push s1 (.result L (.bool !(s1.evs st.nev).prevented)) rfl)
      | thrown e => simp [andThen] at h
      | fuel => simp [andThen] at h

/-! ## Executions that complete -/

/-- A command that only calls methods of the event. -/
def quiet : Cmd → Prop
  | .prevent | .stopP | .stopI => True
  | _ => False

/-- **A dispatch completes** if the functions of the program call only methods of the event: the hypothesis of the theorems
    that a dispatch completes, without an exception and with the fuel that it has, is not the reason why
    listeners are called. -/
theorem dce_completes {P : Prog} (hb : ∀ f, ∀ c ∈ P.body f, quiet c) (hP : Plain P) {st0 : St} (hg : Good P st0) (t : This)
    (v : Nat) : ∀ n k, k + 2 ≤ n → ∀ (ctx : Ctx) (L : Nat) (ty : String) (st : St), st.maps = st0.maps →
      ∃ st', dce (run P n) ctx L k ty v t st = (.ok, st') ∧ st'.maps = st0.maps := by
  have callok : ∀ n c ctx L (st : St), ∃ st', run P (n + 1) (.call c) ctx L st = (.ok, st') ∧ st'.maps = st.maps := by
    intro n c ctx L st
    simp only [run]
    suffices ∀ cs : List Cmd, (∀ c ∈ cs, quiet c) → ∀ s : St, ∃ st',
        each (cmd (run P n) P ctx (L + 1) (some (c.this, c.ev))) cs s = (.ok, st') ∧ st'.maps = s.maps from
      this _ (hb c.f) (st.push (.call L c (st.evs c.ev)))
    intro cs
    induction cs with
    | nil => exact fun _ s => ⟨s, rfl, rfl⟩
    | cons a as ih =>
      intro hq s
      have ha := hq a List.mem_cons_self
      have ih := ih fun c hc => hq c (List.mem_cons_of_mem _ hc)
      cases a with
      | prevent => exact ih (s.meth c.ev .prevent)
      | stopP => exact ih (s.meth c.ev .stopP)
      | stopI => exact ih (s.meth c.ev .stopI)
      | _ => exact ha.elim
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k hk ctx L ty st hm
    suffices ∀ ls : List Listener, (∀ l ∈ ls, l ∈ st0.listeners k ty) → ∀ s : St, s.maps = st0.maps → ∃ st',
        each (fun l => run P (n + 1) (.listen l t v) ctx L) ls s = (.ok, st') ∧ st'.maps = st0.maps from
      this _ (fun l hl => by simpa only [St.listeners, hm] using hl) st hm
    intro ls
    induction ls with
    | nil => exact fun _ s hs => ⟨s, rfl, hs⟩
    | cons l ls ihl =>
      intro hl s hs
      have ihl := ihl fun l hl' => hl l (List.mem_cons_of_mem _ hl')
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have one : ∃ s1, run P (m + 1 + 1) (.listen l t v) ctx L s = (.ok, s1) ∧ s1.maps = st0.maps := by
        have viaCall : ∀ c, ∃ s1, run P (m + 1) (.call c) ctx L s = (.ok, s1) ∧ s1.maps = st0.maps := fun c => by
          obtain ⟨s1, h1, h2⟩ := callok m c ctx L s
          exact ⟨s1, h1, h2.trans hs⟩
        rcases listener_cases hg (hl l List.mem_cons_self) with ⟨p, d, i, h1, h2, rfl⟩ | h
        · have hpk := hP.parent k p h1
          have key : ∀ tgt, run P (m + 1 + 1) (.listen (.dir (.comp k i) d.mods tgt) t v) ctx L s =
              andThen (handlerStep (run P (m + 1)) ctx L (.comp k i) tgt t v .call s) fun s => (.ok, s) := by
            intro tgt
            simp [run, listen, hP.mods k d h2, inner_component (mods := []), each]
          simp only [Dir.listener, key, handlerStep]
          cases d.h with
          | none =>
            obtain ⟨s1, a, b⟩ := ih p (by omega) ctx L (s.evs v).ty s hs
            simp only [a, andThen]
            exact ⟨s1, rfl, b⟩
          | some e =>
            cases hv : s.hval e with
            | none => exact ⟨s, by simp only [hv, andThen], hs⟩
            | some f =>
              obtain ⟨s1, a, b⟩ := viaCall ⟨.comp k i, f, t, v⟩
              exact ⟨s1, by simp only [hv, a, andThen], b⟩
        · cases l with
          | dir key mods tgt => exact absurd rfl (h key mods tgt)
          | raw f key => exact viaCall ⟨key, f, t, v⟩
          | wrap f r key => exact viaCall ⟨key, f, .inst r, v⟩
      obtain ⟨s1, a, b⟩ := one
      simp only [each, a, andThen]
      exact ihl s1 b

/-! ## Forwarding directives of elements -/

/-- **A forwarding directive of an element** (legacy.on.forward). When its function is called with a DOM event `v` and
    the element as this value and completes, it has called the component event listeners of the enclosing instance
    `p` for the type of the event, with this event. -/
theorem forward_element {P : Prog} (hs : P.Only still) (hP : Plain P) {st st' : St} (hg : Good P st) (n : Nat)
    (ctx : Ctx) (L p v e : Nat) (key : Key) (hlt : v < st.nev)
    (h : run P n (.listen (.dir key [] (.fwd p)) (.elem e) v) ctx L st = (.ok, st')) :
    Direct L st st' ((st.listeners p (st.evs v).ty).flatMap (expectOne st (st.evs v).ty (.elem e) v)) := by
  obtain ⟨c, h1, h2⟩ := run_listen_seg P n _ _ v ctx L st st' .ok h (by simp)
  simp only [Seg, List.not_mem_nil, false_and, false_or, inner_component (mods := []) (by simp),
    List.cons_ne_nil, ite_false] at h1
  obtain ⟨n', ctx', s1, s2, c1, c2, c3, c4, c5, c6, _, c7⟩ := h1
  have := dce_exact hs hP hg (st.evs v).ty (.elem e) v (p + 1) p (Nat.lt_succ_self p) n' ctx' L _ s1 s2 c1 c2
    (c4 ▸ hlt) c5 c6
  rw [← expect_eq hg hP, ← c7.unique this]
  exact h2

/-- **The forwarding directives in the visit of an element** (legacy.on.forward). Among the listeners `ls` that are called
    one after the other for event `v` (at a node of the event path, `Visit`), each forwarding directive that completes
    makes the calls of the component event listeners of the enclosing instance for the type of the event, with
    this event. -/
theorem calls_forward {P : Prog} (hs : P.Only still) (hP : Plain P) {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St}
    {ls : List Listener} {cs : List (List Call)} {os : List Out} (h : Calls P n ctx L t v st ls cs os st') (hg : Good P st)
    (hlt : v < st.nev) (i p : Nat) (key : Key) (hi : ls[i]? = some (.dir key [] (.fwd p))) (ho : os[i]? = some .ok) :
    cs[i]? = some ((st.listeners p (st.evs v).ty).flatMap (expectOne st (st.evs v).ty t v)) := by
  obtain ⟨s, c, o, a1, a2, a3, _, _, a6, a7, a8⟩ := h.get i _ hi
  obtain ⟨m1, m2⟩ := a8 hs
  rw [ho] at a2
  cases a2
  simp only [Seg, List.not_mem_nil, false_and, false_or, inner_component (mods := []) (by simp),
    List.cons_ne_nil, ite_false] at a3
  obtain ⟨n', ctx', s1, s2, c1, c2, _, c4, c5, c6, _, c7⟩ := a3
  rw [(a7 v hlt).ty] at c5 c6
  have := dce_exact hs hP hg (st.evs v).ty t v (p + 1) p (Nat.lt_succ_self p) n' ctx' L _ s1 s2 (c1.trans m1)
    (c2.trans m2) (c4 ▸ Nat.lt_of_lt_of_le hlt a6) c5 c6
  rw [a1, c7.unique this, expect_eq hg hP]

/-- **Without listeners a forwarding directive does nothing** (legacy.on.forward), in every program and state. -/
theorem forward_none {P : Prog} {st : St} (n : Nat) (ctx : Ctx) (L p v : Nat) (key : Key) (t : This)
    (h : st.listeners p (st.evs v).ty = []) :
    run P (n + 1) (.listen (.dir key [] (.fwd p)) t v) ctx L st = (.ok, st) := by
  simp [run, listen, inner_component (mods := []), each, handlerStep, dce, h, andThen]

/-- The visit of the nodes `es` of the path of event `v`, from state `st` to `st'`, with the calls that it makes. At each
    node the listeners of its directives for `ty` are called in source order, until one has called
    `stopImmediatePropagation()`; the visit ends after a node at which the propagation was stopped. -/
inductive Visit (P : Prog) (n : Nat) (ctx : Ctx) (L v : Nat) (ty : String) : St → List Nat → List Call → St → Prop where
  | stop (st : St) (es : List Nat) : es = [] ∨ (st.evs v).stopped = true → Visit P n ctx L v ty st es [] st
  | node {st s st' : St} {e : Nat} {es : List Nat} {done rest : List Listener} {cs : List (List Call)} {os : List Out}
      {x : List Call} :
      (st.evs v).stopped = false → P.elListeners e ty = done ++ rest → (rest = [] ∨ 0 < (s.evs v).stops) →
      Calls P n ctx L (.elem e) v st done cs os s → Visit P n ctx L v ty s es x st' →
      Visit P n ctx L v ty st (e :: es) (cs.flatten ++ x) st'

theorem path_visit (P : Prog) (n : Nat) (ctx : Ctx) (L v : Nat) (ty : String) : ∀ (es : List Nat) (st st' : St) (o : Out),
    path (run P n) P ctx L ty v es st = (o, st') → o ≠ .fuel →
      o = .ok ∧ ∃ x, Visit P n ctx L v ty st es x st' ∧ Direct L st st' x
  | [], st, st', o, h, _ => by cases h; exact ⟨rfl, [], .stop _ _ (.inl rfl), .refl L st⟩
  | e :: es, st, st', o, h, ho => by
    simp only [path] at h
    split at h
    · rename_i hs; cases h; exact ⟨rfl, [], .stop _ _ (.inr hs), .refl L st⟩
    · rename_i hs
      generalize hr : host (run P n) ctx L (.elem e) v (P.elListeners e ty) st = r at h
      obtain ⟨o1, s⟩ := r
      have ho1 : o1 ≠ .fuel := by rintro rfl; simp only [andThen, Prod.mk.injEq] at h; exact ho h.1.symm
      obtain ⟨rfl, done, rest, cs, os, h1, h2, h3⟩ := host_calls P n ctx L _ v _ st s o1 hr ho1
      simp only [andThen] at h
      obtain ⟨h4, x, h5, h6⟩ := path_visit P n ctx L v ty es s st' o h ho
      exact ⟨h4, _, .node (by simpa using hs) h1 h2 h3 h5, h3.dir.trans h6⟩

/-- **A DOM event** (legacy.on.forward, sec-on-directive-element) calls the functions of the directives for its type of
    the elements of its path, and an exception of one of them is not thrown to the code that dispatched it. -/
theorem dom_event (P : Prog) (n : Nat) (ctx : Ctx) (L e : Nat) (ty : String) (b c : Bool) (cur : Option (This × Nat))
    (st st' : St) (o : Out) (hs : P.server = false) (hl : st.live (P.els e).inst = true)
    (h : cmd (run P n) P ctx L cur (.dom e ty b c) st = (o, st')) (ho : o ≠ .fuel) :
    o = .ok ∧ ∃ x, Visit P n ctx L st.nev ty (st.create { ty, bubbles := b, cancelable := c, target := some e })
      (e :: if b then (P.els e).up else []) x st' ∧ Direct L st st' x := by
  simp only [cmd, hs, hl, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false] at h
  obtain ⟨h1, x, h2, h3⟩ := path_visit P n ctx L st.nev ty _ _ st' o h ho
  exact ⟨h1, x, h2, h3⟩

/-- **DOM events that are not forwarded are no component events** (legacy.on.component). If no directive for the
    type on an element of the path is a forwarding directive, then every call is that of a directive of such
    an element, with the element as this value: no component event listener is called for the event. -/
theorem dom_not_component {P : Prog} {n : Nat} {ctx : Ctx} {L v : Nat} {ty : String} {st st' : St} {es : List Nat} {x : List Call}
    (h : Visit P n ctx L v ty st es x st') (hf : ∀ e ∈ es, ∀ d ∈ (P.els e).dirs, d.ty = ty → d.h ≠ none) :
    ∀ c ∈ x, ∃ e ∈ es, ∃ i, c.via = .elem e i ∧ c.this = .elem e ∧ c.ev = v := by
  induction h with
  | stop => simp
  | @node st s st' e es done rest cs os x h1 h2 h3 h4 _ ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c1, hc1, hc2⟩ := List.mem_flatten.mp hc
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hc1
      have hilt : i < done.length := by
        rw [← h4.length.1]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨s2, c', o, a1, _, a3, _⟩ := h4.get i _ (List.getElem?_eq_getElem hilt)
      rw [hi] at a1
      cases a1
      have hm : done[i] ∈ P.elListeners e ty := by
        rw [h2]; exact List.mem_append_left _ (List.getElem_mem hilt)
      simp only [Prog.elListeners, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
      obtain ⟨⟨d, j⟩, ⟨hd, hty⟩, hdl⟩ := hm
      have hdm : d ∈ (P.els e).dirs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hd)
      rw [← hdl] at a3
      cases hh : d.h with
      | none => exact absurd hh (hf e List.mem_cons_self d hdm hty)
      | some g =>
        simp only [Dir.listener, hh, Seg] at a3
        split at a3
        · subst a3; simp at hc2
        · subst a3
          simp only [Option.mem_toList, Option.map_eq_some_iff] at hc2
          obtain ⟨f, _, rfl⟩ := hc2
          exact ⟨e, List.mem_cons_self, j, rfl, rfl, rfl⟩
    · obtain ⟨e', he, h⟩ := ih (fun e he => hf e (List.mem_cons_of_mem _ he)) c hc
      exact ⟨e', List.mem_cons_of_mem _ he, h⟩

/-! ## createBubbler -/

/-- **The handler of `bubble(ty)`** (legacy.api.create-bubbler). `k` is the instance whose context was current when
    `createBubbler` was called. Without listeners for `ty` it returns true, whatever the event is, unless `$on` had
    added one (all of them are removed then): the value is implementation-defined. Otherwise the listeners are
    called in order with the event and the exports of `k`, and the value is whether the event is not
    canceled then. -/
theorem bubble_spec (P : Prog) (n : Nat) (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (st st' : St) (out : Out)
    (h : bubbleFrom (run P n) P ctx L k ty v st = (out, st')) (ho : out ≠ .fuel) :
    (st.listeners k ty = [] → (k, ty) ∉ st.added → out = .ok ∧ st' = st.push (.result L (.bool true))) ∧
    (st.listeners k ty = [] → (k, ty) ∈ st.added → out = .ok ∧ st' = st.push (.result L .unspec)) ∧
    (st.listeners k ty ≠ [] → ∃ done rest cs os s1,
      st.listeners k ty = done ++ rest ∧ (out = .ok → rest = [] ∧ ∀ x ∈ os, x = .ok) ∧
      Calls P n ctx L (P.thisOf st k) v st done cs os s1 ∧ Direct L st st' cs.flatten ∧
      (out = .ok → st' = s1.push (.result L (.bool !(st'.evs v).prevented))) ∧
      (∀ e, out = .thrown e → ∃ os0, os = os0 ++ [.thrown e] ∧ ∀ x ∈ os0, x = .ok)) := by
  simp only [bubbleFrom] at h
  refine ⟨fun hl ha => ?_, fun hl ha => ?_, fun hl => ?_⟩
  · rw [ite_eq_left hl, ite_eq_right ha] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_left hl, ite_eq_left ha] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl] at h
    generalize hr : dce (run P n) ctx L k ty v (P.thisOf st k) st = r at h
    obtain ⟨o1, s1⟩ := r
    have ho1 : o1 ≠ .fuel := by rintro rfl; simp only [andThen, Prod.mk.injEq] at h; exact ho h.1.symm
    obtain ⟨done, rest, cs, os, c1, c2, c3, c4, c5⟩ := dce_calls P n ctx L k ty _ _ _ s1 o1 hr ho1
    cases o1 with
    | ok =>
      simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨done, rest, cs, os, s1, c1, fun _ => c2 rfl, c3,
        by simpa using c4.trans (.push s1 (.result L (.bool !(s1.evs v).prevented)) rfl), fun _ => rfl, by simp⟩
    | thrown e =>
      simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨done, rest, cs, os, s1, c1, by simp, c3, c4, by simp, c5⟩
    | fuel => exact absurd rfl ho1

/-! ## Creation -/

/-- **`createEventDispatcher` and `createBubbler` outside of a component** (legacy.dispatcher.outside,
    legacy.api.create-bubbler). On the client each of them throws `lifecycle_outside_component` exactly when there
    is no current component context, and then changes nothing; otherwise the result belongs to the instance
    whose context is current. -/
theorem create_spec (rec : Rec) (P : Prog) (hs : P.server = false) (ctx : Ctx) (L : Nat) (cur : Option (This × Nat))
    (s : Nat) (st : St) :
    ((cmd rec P ctx L cur (.mkDisp s) st).1 = .thrown .outside ↔ ctx = none) ∧
    ((cmd rec P ctx L cur (.mkBub s) st).1 = .thrown .outside ↔ ctx = none) ∧
    (ctx = none → (cmd rec P ctx L cur (.mkDisp s) st).2 = st ∧ (cmd rec P ctx L cur (.mkBub s) st).2 = st) ∧
    ∀ k, ctx = some k → (cmd rec P ctx L cur (.mkDisp s) st).1 = .ok ∧
      (cmd rec P ctx L cur (.mkDisp s) st).2.disps s = some (.client k) ∧
      (cmd rec P ctx L cur (.mkBub s) st).1 = .ok ∧ (cmd rec P ctx L cur (.mkBub s) st).2.bubs s = some k := by
  cases ctx <;> simp [cmd, hs, upd]

/-- **In a function called from outside** (legacy.dispatcher.outside, legacy.api.create-bubbler). A function that is
    called by an event, a listener or `handlers` while no component is initialized, and that reaches a call of
    `createEventDispatcher` or `createBubbler`, throws `lifecycle_outside_component`, and none of its later
    commands run. -/
theorem create_in_function (P : Prog) (hs : P.server = false) (n L : Nat) (c : Call) (pre post : List Cmd) (create : Cmd)
    (hc : (∃ s, create = .mkDisp s) ∨ ∃ s, create = .mkBub s) (hb : P.body c.f = pre ++ create :: post) (st s1 : St)
    (h : each (cmd (run P n) P none (L + 1) (some (c.this, c.ev))) pre (st.push (.call L c (st.evs c.ev))) = (.ok, s1)) :
    run P (n + 1) (.call c) none L st = (.thrown .outside, s1) := by
  simp only [run, hb, each_append, h, andThen, each]
  rcases hc with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> simp [cmd, hs]

/-- **At the top level** (legacy.dispatcher.outside, legacy.api.create-bubbler): the caller gets the exception. -/
theorem create_outside (P : Prog) (hs : P.server = false) (n s : Nat) (st : St) (hm : st.micro = []) :
    step P n st (.mkDisp s) = (.ok, st.push (.threw .outside)) ∧
      step P n st (.mkBub s) = (.ok, st.push (.threw .outside)) := by
  simp [step, cmd, hs, St.push, ← hm]

/-! ## Server rendering -/

/-- What server rendering does: every dispatcher is the function that does nothing, no event object is created, and
    the only entries of the log are the results `undefined` of calls of dispatchers. -/
def Server (st st' : St) : Prop :=
  (∀ s d, st.disps s = some d → d = .noop) → (∀ s d, st'.disps s = some d → d = .noop) ∧ st'.nev = st.nev ∧
    st'.micro = st.micro ∧ ∃ new, st'.log = st.log ++ new ∧ ∀ e ∈ new, ∃ l, e = .result l .undef

/-- **Dispatchers during server rendering** (legacy.dispatcher.server). Rendering an instance on the server calls
    no function of user code and no listener, reads no options and throws nothing because of a dispatcher,
    whatever the scripts of the instances do with dispatchers. -/
theorem server_render (P : Prog) (hs : P.server = true) : ∀ n k ctx L st, Server st (run P n (.inst k) ctx L st).2 := by
  have refl : ∀ st, Server st st := fun st h => ⟨h, rfl, rfl, [], by simp, by simp⟩
  have trans : ∀ {a b c}, Server a b → Server b c → Server a c := by
    intro a b c h h' ha
    obtain ⟨a1, a2, a3, x, a4, a5⟩ := h ha
    obtain ⟨b1, b2, b3, y, b4, b5⟩ := h' a1
    refine ⟨b1, b2.trans a2, b3.trans a3, x ++ y, by rw [b4, a4, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact a5 e he
    · exact b5 e he
  intro n
  induction n with
  | zero => intro k ctx L st; exact refl st
  | succ n ih =>
    intro k ctx L st
    simp only [run]
    split
    · exact refl st
    · refine andThen_ind Server trans (trans (b := st.enter P k) (fun h => ⟨h, rfl, rfl, [], by simp [St.enter], by simp⟩)
        (each_ind Server refl trans _ _ _ fun c _ s => ?_)) fun s1 _ => ?_
      · cases c with
        | mkDisp i =>
          intro h
          have he : (cmd (run P n) P (some k) (L + 1) none (.mkDisp i) s).2 =
              { s with disps := upd s.disps i (some .noop) } := by simp [cmd, hs]
          rw [he]
          refine ⟨fun j d hd => ?_, rfl, rfl, [], by simp, by simp⟩
          simp only [upd] at hd
          split at hd
          · exact (Option.some.inj hd).symm
          · exact h j d hd
        | dispatch i ty detail o =>
          intro h
          simp only [cmd]
          split
          · exact refl s h
          · exact ⟨h, rfl, rfl, [_], rfl, by simp⟩
          · rename_i k' hk; exact absurd (h i _ hk) (by simp)
        | mkBub i => simp only [cmd, hs, ite_true]; exact refl s
        | dom e ty b c => simp only [cmd, hs, Bool.true_or, ite_true]; exact refl s
        | on r ty f i => simp only [cmd, hs, Bool.true_or, ite_true]; exact refl s
        | mountOn r ty f => simp only [cmd, hs, Bool.true_or, ite_true]; exact refl s
        | off i =>
          simp only [cmd]
          split
          · exact refl s
          · exact fun h => ⟨h, rfl, rfl, [], by simp [St.remove], by simp⟩
        | setVar x f => exact fun h => ⟨h, rfl, rfl, [], by simp [cmd], by simp⟩
        | mount r => exact ih r _ _ s
        | _ => exact refl s
      · refine andThen_ind Server trans (each_ind Server refl trans _ _ _ fun c _ s => ih c _ _ s) fun s2 _ => ?_
        exact fun h => ⟨h, rfl, rfl, [], by simp, by simp⟩

/-- **A dispatcher created on the server does nothing** (legacy.dispatcher.server): `createEventDispatcher` never
    throws, and every call of the function that it returns, with any type, detail and options, also null, has no
    effect on the state other than the entry that says that it returned undefined. -/
theorem server_dispatcher (P : Prog) (hs : P.server = true) (rec : Rec) (ctx ctx' : Ctx) (L L' : Nat)
    (cur cur' : Option (This × Nat)) (s : Nat) (st : St) (ty : String) (detail : Val) (o : Opts) :
    (cmd rec P ctx L cur (.mkDisp s) st).1 = .ok ∧
    cmd rec P ctx' L' cur' (.dispatch s ty detail o) (cmd rec P ctx L cur (.mkDisp s) st).2 =
      (.ok, (cmd rec P ctx L cur (.mkDisp s) st).2.push (.result L' .undef)) := by
  simp [cmd, hs, upd]

/-! ## handlers -/

/-- The arguments of `handlers` that are not null or undefined, with their positions. -/
def present (i : Nat) (fs : List (Option Nat)) : List (Nat × Nat) :=
  (fs.zipIdx i).filterMap fun p => p.1.map fun f => (p.2, f)

/-- The functions `ls` are called one after the other, each with this value `t` and event `v`; `es` are the exceptions
    that they throw. After each but the last one the event has no more than `base` calls of
    `stopImmediatePropagation()`. -/
inductive Fns (P : Prog) (L : Nat) (t : This) (v base : Nat) : St → List (Nat × Nat) → List (Option Err) → St → Prop where
  | nil (st : St) : Fns P L t v base st [] [] st
  | cons {st s st' : St} {i f n : Nat} {ctx : Ctx} {o : Out} {ls : List (Nat × Nat)} {es : List (Option Err)} :
      run P n (.call ⟨.fn i, f, t, v⟩) ctx L st = (o, s) → o ≠ .fuel → (ls ≠ [] → (s.evs v).stops ≤ base) →
      Fns P L t v base s ls es st' →
      Fns P L t v base st ((i, f) :: ls) (o.err :: es) st'

theorem Fns.dir {P : Prog} {L : Nat} {t : This} {v base : Nat} {st st' : St} {ls : List (Nat × Nat)} {es : List (Option Err)}
    (h : Fns P L t v base st ls es st') : Direct L st st' (ls.map fun p => ⟨.fn p.1, p.2, t, v⟩) := by
  induction h with
  | nil st => exact .refl L st
  | cons h1 h2 _ _ ih => exact (run_call_dir P _ _ _ L _ _ _ h1 h2).trans ih

theorem loop_spec (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (t : This) (v base : Nat) :
    ∀ (fs : List (Option Nat)) (i : Nat) (st st' : St) (out : Out) (es : List Err),
      loop (run P n) ctx L t v base i fs st = (out, es, st') → out ≠ .fuel →
      out = .ok ∧ ∃ done rest ts, present i fs = done ++ rest ∧ Fns P L t v base st done ts st' ∧
        es = ts.filterMap id ∧ (rest = [] ∨ base < (st'.evs v).stops)
  | [], i, st, st', out, es, h, _ => by cases h; exact ⟨rfl, [], [], [], rfl, .nil _, rfl, .inl rfl⟩
  | none :: fs, i, st, st', out, es, h, ho => by
    simpa [present] using loop_spec P n ctx L t v base fs (i + 1) st st' out es h ho
  | some f :: fs, i, st, st', out, es, h, ho => by
    have hp : present i (some f :: fs) = (i, f) :: present (i + 1) fs := by simp [present]
    simp only [loop] at h
    generalize hr : run P n (.call ⟨.fn i, f, t, v⟩) ctx L st = r at h
    obtain ⟨o, s⟩ := r
    split at h
    · cases h; exact absurd rfl ho
    · rename_i ho1
      have he : o.err.toList = [o.err].filterMap id := by cases o <;> rfl
      split at h
      · rename_i hstop
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, [(i, f)], present (i + 1) fs, _, hp, .cons hr ho1 (by simp) (.nil _), he, .inr hstop⟩
      · rename_i hstop
        generalize hq : loop (run P n) ctx L t v base (i + 1) fs s = q at h
        obtain ⟨o2, es2, s2⟩ := q
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, d, r, ts, h2, h3, h4, h5⟩ := loop_spec P n ctx L t v base fs (i + 1) s s2 o2 es2 hq ho
        refine ⟨h1, (i, f) :: d, r, _ :: ts, by rw [hp, h2]; rfl, .cons hr ho1 (fun _ => Nat.le_of_not_lt hstop) h3, ?_, h5⟩
        rw [he, h4]
        exact (List.filterMap_append (l := [o.err])).symm

/-- **`handlers`** (legacy.api.handlers). A call of the function returned by `handlers(...fs)` with this value `t` and event
    `v` throws nothing. It calls, in order, the functions that are not null or undefined, each once and with `t`
    and the event, whatever the others throw; it calls all of them, unless one calls
    `stopImmediatePropagation()` on the event, which is then the last one called. For each function that threw,
    one microtask that throws its exception is queued, in order, after what the functions themselves queued. -/
theorem handlers_spec (P : Prog) (n : Nat) (ctx : Ctx) (L : Nat) (t : This) (v : Nat) (fs : List (Option Nat))
    (st st' : St) (out : Out) (h : cmd (run P n) P ctx L (some (t, v)) (.handlers fs) st = (out, st'))
    (ho : out ≠ .fuel) :
    out = .ok ∧ ∃ done rest ts s1, present 0 fs = done ++ rest ∧
      Direct L st st' (done.map fun p => ⟨.fn p.1, p.2, t, v⟩) ∧ Fns P L t v (st.evs v).stops st done ts s1 ∧
      st' = s1.queue (ts.filterMap id) ∧ (rest = [] ∨ (st.evs v).stops < (st'.evs v).stops) := by
  simp only [cmd] at h
  generalize hq : loop (run P n) ctx L t v (st.evs v).stops 0 fs st = q at h
  obtain ⟨o2, es, s1⟩ := q
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, d, r, ts, h2, h3, h4, h5⟩ := loop_spec P n ctx L t v _ fs 0 st s1 o2 es hq ho
  subst h4
  exact ⟨h1, d, r, ts, s1, h2, by simpa using h3.dir.trans (Direct.of_log (b := s1.queue (ts.filterMap id)) rfl), h3, rfl, h5⟩

/-- **The microtasks** (legacy.api.handlers). After a command outside of all functions, every queued exception has been
    thrown in a microtask of its own, in the order of the queue, after everything that the command itself did,
    and the queue is empty. -/
theorem microtasks (P : Prog) (n : Nat) (st : St) (c : Cmd) :
    let r := cmd (run P n) P none 0 none c st
    (step P n st c).2.micro = [] ∧
      ∃ pre, (step P n st c).2.log = r.2.log ++ pre ++ r.2.micro.map .later ∧ pre.length ≤ 1 := by
  obtain ⟨pre, h1, h2⟩ := step_eq P n st c
  refine ⟨by rw [h1], pre, by rw [h1], ?_⟩
  rw [h2]
  split <;> simp

end SvelteLegacy.Pkg91AnnexBLegacy10
