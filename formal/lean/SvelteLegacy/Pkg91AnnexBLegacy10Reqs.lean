/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): the requirements on component events
  (sec-component-events, sec-createeventdispatcher), `$on` (legacy.api.v4.on, legacy.api.v4.mount-on),
  `createBubbler` and `handlers` for every program, every state that satisfies the invariant `Good`
  (which holds in every state of every execution: `good_start`, `cmd_good`, `step_good`) and every
  execution that does not run out of fuel.
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Maps

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-! ## Commands outside of all functions -/

theorem step_eq (P : Prog) (n : Nat) (st : St) (c : Cmd) :
    ∃ pre, (step P n st c).2 = { (cmd (run P n) P none 0 none c st).2 with
      micro := []
      log := ((cmd (run P n) P none 0 none c st).2.log ++ pre) ++
        (cmd (run P n) P none 0 none c st).2.micro.map .later } ∧
      pre = (match (cmd (run P n) P none 0 none c st).1 with | .thrown e => [.threw e] | _ => []) := by
  refine ⟨_, ?_, rfl⟩
  simp only [step]
  cases (cmd (run P n) P none 0 none c st).1 <;> simp [St.push]

theorem step_good {P : Prog} (hP : P.Only (rooted P)) {st : St} (h : Good P st) (n : Nat) (c : Cmd)
    (hc : rooted P c) : Good P (step P n st c).2 := by
  have := cmd_good hP h n none 0 none c hc
  obtain ⟨pre, h1, _⟩ := step_eq P n st c
  rw [h1]
  exact this.congr rfl rfl this.ready rfl rfl rfl

/-- **The invariant holds after every program.** -/
theorem exec_good {P : Prog} (hP : P.Only (rooted P)) (n : Nat) : ∀ (cs : List Cmd) (st : St), Good P st →
    (∀ c ∈ cs, rooted P c) → Good P (each (fun c st => step P n st c) cs st).2
  | [], _, h, _ => h
  | c :: cs, st, h, hc => by
    have h1 := step_good hP h n c (hc c List.mem_cons_self)
    simp only [each, andThen]
    split
    · rename_i s heq
      rw [heq] at h1
      exact exec_good hP n cs s h1 fun d hd => hc d (List.mem_cons_of_mem _ hd)
    · exact h1

/-! ## The listeners of an instance -/

/-- The functions that the directives for `ty` of the component element of `k` add, in source order; `p` is the
    instance whose template contains the element. -/
def Prog.compListeners (P : Prog) (p k : Nat) (ty : String) : List Listener :=
  ((P.insts k).dirs.zipIdx.filter fun d => d.1.ty = ty).map fun d => d.1.listener p (.comp k d.2)

/-- **The listener map of a component element** (sec-component-events, legacy.on.component): the
    listeners of an instance for `ty` are the functions of the `on:` directives for `ty` of its element,
    in source order, in every state of an execution. -/
theorem child_listeners {P : Prog} {st : St} (h : Good P st) {k p : Nat} (hp : (P.insts k).parent = some p)
    (hl : st.live k = true) (ty : String) : st.listeners k ty = P.compListeners p k ty := by
  obtain ⟨extra, e1, _, _, e4⟩ := h.live k hl
  rw [e4 (by simp [hp]), List.append_nil] at e1
  simp only [St.listeners, e1, Prog.initMap, hp, Prog.compListeners, List.filter_map, List.map_map]
  rfl

/-- **The listener map of a root** (legacy.on.mount-events, legacy.api.v4.on, legacy.api.v4.mount-on): the
    functions of the `events` option, and then those that `$on` added. -/
theorem root_listeners {P : Prog} {st : St} (h : Good P st) {r : Nat} (hr : (P.insts r).parent = none)
    (hl : st.live r = true) (ty : String) : ∃ extra,
      st.listeners r ty = ((P.insts r).events.zipIdx.filter fun e => e.1.1 = ty).map
        (fun e => .raw e.1.2 (.event r e.2)) ++ extra ∧ (extra.map Listener.key).Nodup ∧
      ∀ l ∈ extra, ∃ x f, x < st.next ∧ x ∉ st.removed ∧ (l = .wrap f r (.handle x) ∨ l = .raw f (.handle x)) := by
  obtain ⟨extra, e1, e2, e3, _⟩ := h.live r hl
  refine ⟨(extra.filter fun p => p.1 = ty).map Prod.snd, ?_, ?_, ?_⟩
  · simp only [St.listeners, e1, Prog.initMap, hr, List.filter_append, List.map_append, List.filter_map, List.map_map]
    rfl
  · rw [List.map_map]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) e3
  · intro l hm
    simp only [List.mem_map, List.mem_filter] at hm
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hm
    obtain ⟨x, f, a, b, c⟩ := e2 p hp
    exact ⟨x, f, a, b, c⟩

/-! ## Dispatchers -/

/-- The state in which the first listener is called: the options have been read, and event `st.nev` is new. -/
def dispatched (L : Nat) (ty : String) (detail : Val) (o : Opts) (st : St) : St :=
  (readOpts L o st).create (newEvent ty detail o)

theorem readOpts_log (L : Nat) (o : Opts) (st : St) : (readOpts L o st).log = st.log ++
    (match o with | .obj _ _ => [.read L "bubbles", .read L "cancelable"] | _ => []) ∧
    (readOpts L o st).nev = st.nev ∧ (readOpts L o st).maps = st.maps ∧ (readOpts L o st).evs = st.evs ∧
    (readOpts L o st).fired = st.fired ∧ (readOpts L o st).vars = st.vars := by
  cases o <;> simp [readOpts, St.push]

/-- **Calling a dispatcher** (legacy.dispatcher.dispatch, legacy.dispatcher.options, sec-createeventdispatcher
    step 3). Without listeners for the type the dispatcher returns true and nothing else happens: the options
    are not read and there is no event. With listeners and null options it throws a TypeError and nothing else
    happens. Otherwise the listeners for the type are called in order, with one event, which is a new
    CustomEvent with the type, the detail and the options, and which keeps them; the dispatcher
    returns whether the event is not canceled, and throws only what the last listener called has thrown. -/
theorem dispatch_spec (P : Prog) (n : Nat) (ctx : Ctx) (L k : Nat) (ty : String) (detail : Val) (o : Opts)
    (st st' : St) (out : Out) (h : dispatchFrom (run P n) P ctx L k ty detail o st = (out, st')) (ho : out ≠ .fuel) :
    (st.listeners k ty = [] → out = .ok ∧ st' = st.push (.result L (.bool true))) ∧
    (st.listeners k ty ≠ [] → o = .null → out = .thrown .typeError ∧ st' = st) ∧
    (st.listeners k ty ≠ [] → o ≠ .null → ∃ done rest cs os s1,
      st.listeners k ty = done ++ rest ∧ (out = .ok → rest = [] ∧ ∀ x ∈ os, x = .ok) ∧
      Calls P n ctx L (P.thisOf st k) st.nev (dispatched L ty detail o st) done cs os s1 ∧
      Direct L st st' cs.flatten ∧
      Ev.Le (newEvent ty detail o) (st'.evs st.nev) ∧
      (out = .ok → st' = s1.push (.result L (.bool !(st'.evs st.nev).prevented))) ∧
      (∀ e, out = .thrown e → ∃ os0, os = os0 ++ [.thrown e] ∧ ∀ x ∈ os0, x = .ok)) := by
  simp only [dispatchFrom] at h
  refine ⟨fun hl => ?_, fun hl hn => ?_, fun hl hn => ?_⟩
  · rw [ite_eq_left hl] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl, ite_eq_left hn] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hl, ite_eq_right hn] at h
    change andThen (dce (run P n) ctx L k ty st.nev (P.thisOf st k) (dispatched L ty detail o st)) _ = _ at h
    obtain ⟨r1, r2, r3, r4, _, _⟩ := readOpts_log L o st
    have hls : (dispatched L ty detail o st).listeners k ty = st.listeners k ty := by
      show ((((readOpts L o st).maps k).filter _).map _) = _
      rw [r3]; rfl
    have hd0 : Direct L st (dispatched L ty detail o st) [] :=
      ⟨_, r1, by cases o <;> rfl⟩
    have hev : (dispatched L ty detail o st).evs st.nev = newEvent ty detail o := by
      simp [dispatched, St.create, r2, upd]
    have hg := dce_grow P n ctx L k ty st.nev (P.thisOf st k) (dispatched L ty detail o st)
    generalize hr : dce (run P n) ctx L k ty st.nev (P.thisOf st k) (dispatched L ty detail o st) = r at h hg
    obtain ⟨o1, s1⟩ := r
    have hlt : st.nev < (dispatched L ty detail o st).nev := by simp [dispatched, St.create, r2]
    have hle := hg.evs st.nev hlt
    rw [hev] at hle
    have ho1 : o1 ≠ .fuel := by rintro rfl; simp only [andThen, Prod.mk.injEq] at h; exact ho h.1.symm
    obtain ⟨done, rest, cs, os, c1, c2, c3, c4, c5⟩ := dce_calls P n ctx L k ty _ _ _ s1 o1 hr ho1
    rw [hls] at c1
    cases o1 with
    | ok =>
      simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨done, rest, cs, os, s1, c1, fun _ => c2 rfl, c3,
        by simpa using (hd0.trans c4).trans (.push s1 (.result L (.bool !(s1.evs st.nev).prevented)) rfl), hle, fun _ => rfl, by simp⟩
    | thrown e =>
      simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨done, rest, cs, os, s1, c1, by simp, c3, by simpa using hd0.trans c4, hle, by simp, c5⟩
    | fuel => exact absurd rfl ho1

/-- The call that a function added with `$on` or by the `events` option gives. -/
def Listener.callAs (t : This) (v : Nat) : Listener → Call
  | .raw f key => ⟨key, f, t, v⟩
  | .wrap f r key => ⟨key, f, .inst r, v⟩
  | .dir key _ _ => ⟨key, 0, t, v⟩

theorem calls_direct {P : Prog} {n : Nat} {ctx : Ctx} {L : Nat} {t : This} {v : Nat} {st st' : St} {ls : List Listener} {cs : List (List Call)}
    {os : List Out} (h : Calls P n ctx L t v st ls cs os st') (hd : ∀ l ∈ ls, ∀ key mods tgt, l ≠ .dir key mods tgt) :
    cs.flatten = ls.map (Listener.callAs t v) := by
  induction h with
  | nil => rfl
  | @cons st s s' st' l ls c cs o os h1 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [List.flatten_cons, ih fun l h => hd l (List.mem_cons_of_mem _ h)]
    have := hd l List.mem_cons_self
    cases l with
    | dir key mods tgt => exact absurd rfl (this key mods tgt)
    | raw f key => simp only [Seg] at h1; subst h1; rfl
    | wrap f r key => simp only [Seg] at h1; subst h1; rfl

theorem root_no_dir {P : Prog} {st : St} (h : Good P st) {r : Nat} (hr : (P.insts r).parent = none)
    (hl : st.live r = true) (ty : String) : ∀ l ∈ st.listeners r ty, ∀ key mods tgt, l ≠ .dir key mods tgt := by
  obtain ⟨extra, e1, _, e3⟩ := root_listeners h hr hl ty
  intro l hm key mods tgt hd
  subst hd
  rw [e1] at hm
  rcases List.mem_append.mp hm with hm | hm
  · simp at hm
  · obtain ⟨x, f, _, _, h | h⟩ := e3 _ hm <;> cases h

/-- **The exact calls of a dispatch from a root instance** (legacy.on.mount-events, legacy.api.v4.on,
    legacy.api.v4.mount-on, legacy.dispatcher.dispatch). Whatever the functions do, also if they add or remove
    listeners or dispatch other events, a dispatch that completes calls each listener for the type
    exactly once, in order, with the new event: a function of the `events` option or of `$on` of the object of
    `mount` with the this value of the dispatch, and one of `$on` of an instance of
    `createClassComponent` with the instance. -/
theorem root_dispatch {P : Prog} {st st' : St} (hg : Good P st) {r : Nat} (hr : (P.insts r).parent = none)
    (hl : st.live r = true) (n : Nat) (ctx : Ctx) (L : Nat) (ty : String) (detail : Val) (o : Opts)
    (h : dispatchFrom (run P n) P ctx L r ty detail o st = (.ok, st')) :
    Direct L st st' ((st.listeners r ty).map (Listener.callAs (P.thisOf st r) st.nev)) := by
  obtain ⟨h1, h2, h3⟩ := dispatch_spec P n ctx L r ty detail o st st' .ok h (by simp)
  by_cases he : st.listeners r ty = []
  · rw [(h1 he).2, he]; exact .push st _ rfl
  · by_cases hn : o = .null
    · exact absurd (h2 he hn).1 (by simp)
    · obtain ⟨done, rest, cs, os, s1, c1, c2, c3, c4, _⟩ := h3 he hn
      rw [(c2 rfl).1, List.append_nil] at c1
      rwa [calls_direct c3 (c1 ▸ root_no_dir hg hr hl ty), ← c1] at c4

/-- **`events`** (legacy.on.mount-events). Every dispatch of `ty` from a root instance that completes calls the
    function that the `events` option has for `ty` with the event, before the listeners that `$on` added. -/
theorem mount_events {P : Prog} {st st' : St} (hg : Good P st) {r : Nat} (hr : (P.insts r).parent = none)
    (hl : st.live r = true) (n : Nat) (ctx : Ctx) (L : Nat) (ty : String) (detail : Val) (o : Opts) (i f : Nat)
    (hi : (P.insts r).events[i]? = some (ty, f)) (hu : ∀ j g, (P.insts r).events[j]? = some (ty, g) → j = i)
    (h : dispatchFrom (run P n) P ctx L r ty detail o st = (.ok, st')) :
    ∃ more, Direct L st st' (⟨.event r i, f, P.thisOf st r, st.nev⟩ :: more) := by
  have hd := root_dispatch hg hr hl n ctx L ty detail o h
  obtain ⟨extra, e1, _, _⟩ := root_listeners hg hr hl ty
  have key : ∀ (es : List (String × Nat)) (b : Nat), ∀ i, es[i]? = some (ty, f) →
      (∀ j g, es[j]? = some (ty, g) → j = i) → (es.zipIdx b).filter (fun e => e.1.1 = ty) = [((ty, f), b + i)] := by
    intro es
    induction es with
    | nil => intro b i h; simp at h
    | cons e es ih =>
      intro b i hi hu
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have : (es.zipIdx (b + 1)).filter (fun e => e.1.1 = ty) = [] := by
          refine List.filter_eq_nil_iff.mpr fun x hx => ?_
          obtain ⟨⟨t, g⟩, j⟩ := x
          have hj := List.mem_zipIdx_iff_le_and_getElem?_sub.mp hx
          intro ht
          simp only [decide_eq_true_eq] at ht
          subst ht
          have := hu (j - (b + 1) + 1) g (by simpa using hj.2)
          omega
        simp [this]
      | succ i =>
        have hne : e.1 ≠ ty := fun ht => by
          have := hu 0 e.2 (by simp [← ht])
          omega
        have := ih (b + 1) i (by simpa using hi) fun j g hj => by
          have := hu (j + 1) g (by simpa using hj); omega
        simp only [List.zipIdx_cons, List.filter_cons, hne, decide_false, Bool.false_eq_true, ite_false, this]
        rw [show b + 1 + i = b + (i + 1) by omega]
  rw [e1, key _ 0 i hi hu] at hd
  exact ⟨_, by simpa [Listener.callAs] using hd⟩

/-! ## $on -/

/-- The entry that `$on` added is in the listener map until its remover is called. -/
def Kept (r x : Nat) (e : String × Listener) (_ : Nat) (st st' : St) : Prop :=
  st.live r = true ∧ (e ∈ st.maps r ∨ x ∈ st.removed) → st'.live r = true ∧ (e ∈ st'.maps r ∨ x ∈ st'.removed)

theorem kept_rule (P : Prog) (r x : Nat) (e : String × Listener) (he : e.2.key = .handle x) :
    Rule P (fun _ => True) (fun _ => True) (Kept r x e) (fun _ => Kept r x e) := by
  have trans : ∀ {L a b c}, Kept r x e L a b → Kept r x e L b c → Kept r x e L a c := fun h h' ha => h' (h ha)
  have enter : ∀ L st k, st.live k = false → Kept r x e L st (st.enter P k) := by
    intro L st k hk ⟨h1, h2⟩
    have : r ≠ k := by rintro rfl; rw [h1] at hk; cases hk
    exact ⟨by simpa [St.enter, upd, this] using h1, by simpa [St.enter, upd, this] using h2⟩
  have add : ∀ {L} {st st' : St} k p, st'.live = st.live → st'.removed = st.removed →
      st'.maps = upd st.maps k (st.maps k ++ [p]) → Kept r x e L st st' := by
    intro L st st' k p a b c ⟨h1, h2⟩
    refine ⟨a ▸ h1, h2.imp (fun h => ?_) fun h => b ▸ h⟩
    rw [c]
    simp only [upd]
    split
    · rename_i e; subst e; exact List.mem_append_left _ h
    · exact h
  exact {
    refl := fun _ _ h => h
    trans := trans
    mono := fun h => h
    guard := fun h => h fun _ _ _ => trivial
    els := fun _ _ _ _ => trivial
    meth := fun _ _ _ _ h => h
    create := fun _ _ _ h => h
    push := fun _ _ _ _ h => h
    queue := fun _ _ _ h => h
    disp := fun _ _ _ _ h => h
    bub := fun _ _ _ _ h => h
    on := fun _ _ _ _ _ _ _ _ => add _ _ rfl rfl rfl
    off := fun L st s y _ _ ⟨h1, h2⟩ => by
      refine ⟨h1, ?_⟩
      by_cases hy : y = x
      · exact .inr (hy ▸ List.mem_cons_self)
      · refine h2.imp (fun h => ?_) (List.mem_cons_of_mem _)
        exact List.mem_filter.mpr ⟨h, by simp [he, Ne.symm hy]⟩
    mountOn := fun _ _ _ _ _ _ _ => add _ _ rfl rfl rfl
    setVar := fun _ _ _ _ _ h => h
    enter := fun L st k _ hk => enter L st k hk
    ready := fun L st st' k _ hk h ha => h (enter L st k hk ha)
    call0 := fun _ _ _ h => h
    call := fun _ _ _ _ h => h
    fn := fun _ _ _ _ _ _ _ h => h
    use := fun _ _ _ _ _ _ _ _ h => h
    fire := fun _ _ _ _ _ h => h
    once := fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ha => h2 (h1 ha) }

/-- `st'` is a later state than `st`: commands ran, outside of all functions. -/
inductive Later (P : Prog) (n : Nat) : St → St → Prop where
  | refl (st : St) : Later P n st st
  | step {st s : St} (c : Cmd) : rooted P c → Later P n (step P n st c).2 s → Later P n st s

theorem later_good {P : Prog} (hP : P.Only (rooted P)) {n : Nat} {st st' : St} (h : Later P n st st')
    (hg : Good P st) : Good P st' := by
  induction h with
  | refl => exact hg
  | step c hc _ ih => exact ih (step_good hP hg n c hc)

theorem later_kept {P : Prog} {n : Nat} {st st' : St} (h : Later P n st st') (r x : Nat)
    (e : String × Listener) (he : e.2.key = .handle x) : Kept r x e 0 st st' := by
  induction h with
  | refl => exact id
  | step c _ _ ih =>
    intro ha
    refine ih ?_
    obtain ⟨pre, h1, _⟩ := step_eq P n _ c
    rw [h1]
    exact run_cmd_rule (kept_rule P r x e he) (only_true P) n none 0 none c _ trivial ha

/-- Listener `x` was not added by an `$on` that returns a remover. -/
def Fixed (x : Nat) (_ : Nat) (st st' : St) : Prop :=
  (x < st.next ∧ x ∉ st.removed ∧ ∀ s, st.removers s ≠ some x) →
    (x < st'.next ∧ x ∉ st'.removed ∧ ∀ s, st'.removers s ≠ some x)

/-- The object that `mount` returns has no remover: such a listener is never removed. -/
theorem fixed_rule (P : Prog) (x : Nat) : Rule P (fun _ => True) (fun _ => True) (Fixed x) (fun _ => Fixed x) where
  refl := fun _ _ h => h
  trans := fun h h' ha => h' (h ha)
  mono := fun h => h
  guard := fun h => h fun _ _ _ => trivial
  els := fun _ _ _ _ => trivial
  meth := fun _ _ _ _ h => h
  create := fun _ _ _ h => h
  push := fun _ _ _ _ h => h
  queue := fun _ _ _ h => h
  disp := fun _ _ _ _ h => h
  bub := fun _ _ _ _ h => h
  on := fun L st r ty f s _ _ ⟨h1, h2, h3⟩ => ⟨Nat.lt_succ_of_lt h1, h2, fun s' => by
    simp only [St.addOn, upd]
    split
    · intro e; cases e; exact absurd h1 (Nat.lt_irrefl _)
    · exact h3 s'⟩
  off := fun L st s y _ hy ⟨h1, h2, h3⟩ => ⟨h1, fun h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h3 s hy
    · exact h2 h, h3⟩
  mountOn := fun _ _ _ _ _ _ _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
  setVar := fun _ _ _ _ _ h => h
  enter := fun _ _ _ _ _ h => h
  ready := fun _ _ _ _ _ _ h ha => h ha
  call0 := fun _ _ _ h => h
  call := fun _ _ _ _ h => h
  fn := fun _ _ _ _ _ _ _ h => h
  use := fun _ _ _ _ _ _ _ _ h => h
  fire := fun _ _ _ _ _ h => h
  once := fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ha => h2 (h1 ha)

theorem later_fixed {P : Prog} {n : Nat} {st st' : St} (h : Later P n st st') (x : Nat) : Fixed x 0 st st' := by
  induction h with
  | refl => exact id
  | step c _ _ ih =>
    intro ha
    refine ih ?_
    obtain ⟨pre, h1, _⟩ := step_eq P n _ c
    rw [h1]
    exact run_cmd_rule (fixed_rule P x) (only_true P) n none 0 none c _ trivial ha

/-- The calls for the listener with number `x` in a dispatch from `r`. -/
theorem calls_for {P : Prog} {st : St} (hg : Good P st) {r : Nat} (hr : (P.insts r).parent = none)
    (hl : st.live r = true) (ty : String) (l : Listener) (x : Nat) (hk : l.key = .handle x) (hm : (ty, l) ∈ st.maps r)
    (t : This) (v : Nat) :
    ((st.listeners r ty).map (Listener.callAs t v)).filter (fun c => c.via = .handle x) = [l.callAs t v] := by
  obtain ⟨extra, e1, e2, e3⟩ := root_listeners hg hr hl ty
  have hmem : l ∈ st.listeners r ty := by
    simp only [St.listeners, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨_, ⟨hm, rfl⟩, rfl⟩
  have hvia : ∀ l' : Listener, (l'.callAs t v).via = l'.key := by intro l'; cases l' <;> rfl
  rw [e1] at hmem ⊢
  have hin : l ∈ extra := by
    rcases List.mem_append.mp hmem with h | h
    · simp only [List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h
      simp [Listener.key] at hk
    · exact h
  rw [List.map_append, List.filter_append]
  have h0 : (List.map (Listener.callAs t v) (((P.insts r).events.zipIdx.filter fun e => e.1.1 = ty).map
      (fun e => Listener.raw e.1.2 (.event r e.2)))).filter (fun c => c.via = .handle x) = [] := by
    refine List.filter_eq_nil_iff.mpr fun c hc => ?_
    simp only [List.mem_map] at hc
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hc
    simp [Listener.callAs]
  rw [h0, List.nil_append]
  clear h0 hmem e1 e3
  induction extra with
  | nil => simp at hin
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at e2
    simp only [List.map_cons, List.filter_cons, hvia]
    rcases List.mem_cons.mp hin with rfl | hin
    · simp only [hk, decide_true, ite_true, List.cons.injEq, true_and]
      refine List.filter_eq_nil_iff.mpr fun c hc => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      rw [hvia]
      intro h
      exact e2.1 (List.mem_map.mpr ⟨b, hb, by rw [hk]; simpa using h⟩)
    · have : a.key ≠ .handle x := fun h => e2.1 (List.mem_map.mpr ⟨l, hin, by rw [hk, h]⟩)
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
      exact ih e2.2 hin

/-- **`$on` of a component instance** (legacy.api.v4.on). After `R[s] = I.$on(ty, f)` for the instance `I` of root
    `r`, in every later state in which the remover has not been called, whatever ran in the
    meantime, each dispatch of `ty` from the instance that completes calls `f` for this listener exactly
    once, with `I` as this value and the event. -/
theorem on_called {P : Prog} (hP : P.Only (rooted P)) {st st1 st' : St} (hg : Good P st) (r : Nat) (ty : String) (f s n : Nat)
    (hr : (P.insts r).parent = none) (hready : st.ready r = true) (hs : P.server = false)
    (hlater : Later P n (step P n st (.on r ty f s)).2 st1) (hrem : st.next ∉ st1.removed)
    (m : Nat) (ctx : Ctx) (L : Nat) (detail : Val) (o : Opts)
    (h : dispatchFrom (run P m) P ctx L r ty detail o st1 = (.ok, st')) :
    ∃ cs, Direct L st1 st' cs ∧ cs.filter (fun c => c.via = .handle st.next) = [⟨.handle st.next, f, .inst r, st1.nev⟩] := by
  have hg0 := step_good hP hg n (.on r ty f s) hr
  have hg1 := later_good hP hlater hg0
  obtain ⟨pre, h1, _⟩ := step_eq P n st (.on r ty f s)
  have hcmd : cmd (run P n) P none 0 none (.on r ty f s) st = (.ok, st.addOn r ty f s) := by
    simp [cmd, hready, hs]
  have hk := later_kept hlater r st.next (ty, .wrap f r (.handle st.next)) rfl (by
    rw [h1, hcmd]
    exact ⟨hg.ready r hready, .inl (by simp [St.addOn, upd])⟩)
  refine ⟨_, root_dispatch hg1 hr hk.1 m ctx L ty detail o h, ?_⟩
  exact calls_for hg1 hr hk.1 ty (.wrap f r (.handle st.next)) st.next rfl (hk.2.resolve_right hrem) _ _

/-- **What `$on` returns** (legacy.api.v4.on): the function that removes the listener that this call of `$on` added. -/
theorem on_remover {P : Prog} (st : St) (r : Nat) (ty : String) (f s n : Nat) (hready : st.ready r = true)
    (hs : P.server = false) : (step P n st (.on r ty f s)).2.removers s = some st.next := by
  obtain ⟨pre, h1, _⟩ := step_eq P n st (.on r ty f s)
  have hcmd : cmd (run P n) P none 0 none (.on r ty f s) st = (.ok, st.addOn r ty f s) := by
    simp [cmd, hready, hs]
  rw [h1, hcmd]
  simp [St.addOn, upd]

/-- **The remover** (legacy.api.v4.on). After `R[s]()`, in every later execution, whatever the commands and the
    functions do (also if they call `$on` again), no call is made for the listener that `$on` added. -/
theorem off_not_called {P : Prog} {st st1 : St} (hg : Good P st) (s x n : Nat) (hx : st.removers s = some x)
    (hlater : Later P n (step P n st (.off s)).2 st1) :
    callsVia (.handle x) st1.log = callsVia (.handle x) st.log := by
  have aux : ∀ s c, DeadS x 0 s (step P n s c).2 := by
    intro s c hd
    obtain ⟨pre, h1, h2⟩ := step_eq P n s c
    have h3 := run_cmd_rule (dead_rule P x) (only_true P) n none 0 none c s trivial hd
    rw [h1]
    refine ⟨h3.1, ?_⟩
    simp only [callsVia_append]
    have e1 : callsVia (.handle x) pre = 0 := by rw [h2]; split <;> simp [callsVia]
    have e2 : ∀ es : List Err, callsVia (.handle x) (es.map .later) = 0 := by
      intro es
      simp only [callsVia, List.countP_eq_zero, List.mem_map]
      rintro _ ⟨_, _, rfl⟩
      simp
    rw [e1, e2, h3.2]
    rfl
  have hlat : ∀ {a b}, Later P n a b → DeadS x 0 a b := by
    intro a b h
    induction h with
    | refl => exact fun h => ⟨h, rfl⟩
    | step c _ _ ih => exact fun h => ⟨(ih (aux _ c h).1).1, (ih (aux _ c h).1).2.trans (aux _ c h).2⟩
  have hcmd : cmd (run P n) P none 0 none (.off s) st = (.ok, st.remove x) := by simp [cmd, hx]
  obtain ⟨pre, h1, h2⟩ := step_eq P n st (.off s)
  rw [hcmd] at h1 h2
  have hd : Dead x (step P n st (.off s)).2 := by
    rw [h1]
    exact ⟨hg.removers s x hx, fun k p hp => by simpa using (List.mem_filter.mp hp).2⟩
  have hmic : callsVia (.handle x) (step P n st (.off s)).2.log = callsVia (.handle x) st.log := by
    rw [h1, h2]
    simp only [List.append_nil, callsVia_append]
    have : callsVia (.handle x) ((st.remove x).micro.map .later) = 0 := by
      simp only [callsVia, List.countP_eq_zero, List.mem_map]
      rintro _ ⟨_, _, rfl⟩
      simp
    rw [this]; rfl
  exact (hlat hlater hd).2.trans hmic

/-- **`$on` of the object that `mount` returns** (legacy.api.v4.mount-on). After `$on(ty, f)`, in every later state,
    each dispatch of `ty` from the instance that completes calls `f` for this listener exactly once, with the event
    (and the this value of the dispatch). -/
theorem mount_on_called {P : Prog} (hP : P.Only (rooted P)) {st st1 st' : St} (hg : Good P st) (r : Nat) (ty : String)
    (f n : Nat) (hr : (P.insts r).parent = none) (hready : st.ready r = true) (hs : P.server = false)
    (hlater : Later P n (step P n st (.mountOn r ty f)).2 st1)
    (m : Nat) (ctx : Ctx) (L : Nat) (detail : Val) (o : Opts)
    (h : dispatchFrom (run P m) P ctx L r ty detail o st1 = (.ok, st')) :
    ∃ cs, Direct L st1 st' cs ∧
      cs.filter (fun c => c.via = .handle st.next) = [⟨.handle st.next, f, P.thisOf st1 r, st1.nev⟩] := by
  have hg0 := step_good hP hg n (.mountOn r ty f) hr
  have hg1 := later_good hP hlater hg0
  obtain ⟨pre, h1, _⟩ := step_eq P n st (.mountOn r ty f)
  have hcmd : cmd (run P n) P none 0 none (.mountOn r ty f) st = (.ok, st.addRaw r ty f) := by
    simp [cmd, hready, hs]
  have hk := later_kept hlater r st.next (ty, .raw f (.handle st.next)) rfl (by
    rw [h1, hcmd]
    exact ⟨hg.ready r hready, .inl (by simp [St.addRaw, upd])⟩)
  have hrem := (later_fixed hlater st.next (by
    rw [h1, hcmd]
    exact ⟨Nat.lt_succ_self _, fun h => Nat.lt_irrefl _ (hg.removed _ h),
      fun s h => Nat.lt_irrefl _ (hg.removers s _ h)⟩)).2.1
  refine ⟨_, root_dispatch hg1 hr hk.1 m ctx L ty detail o h, ?_⟩
  exact calls_for hg1 hr hk.1 ty (.raw f (.handle st.next)) st.next rfl (hk.2.resolve_right hrem) _ _

end SvelteLegacy.Pkg91AnnexBLegacy10
