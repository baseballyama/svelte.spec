/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: the requirements of `MediaQuery` (sec-mediaquery) and
  lib.window.value and lib.window.server, for every program that the command `media-query` runs. lib.reactivity.mediaquery.normalize is
  `normalize_spec` of Pkg20StdlibReactivity07Query.lean together with `constructed`.

  In a trace, `.subscribed pre s inner r post` with s = `mqRecord l` is a read of `current` of the `MediaQuery` object whose [[List]] is
  the list `l`, in the state `pre` (`current_matches`), and `.hosted pre (.fire (.list l))` is the dispatch of `change` at that list.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Rel

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

variable {P : Prog}

/-! ### The calls of `window.matchMedia` -/

/-- lib.reactivity.mediaquery.construct. In every program, whatever it reads, dispatches and destroys, the calls of `matchMedia` are
    these: one for each call of the constructor of the client variant, made by it, with the normalized query; none in the
    server variant; and one for each performance of WatchResolution (the module `svelte/reactivity/window`). -/
theorem matchMedia_calls (P : Prog) (p : List UStmt) : ∃ cs : List Caller, (runP P p).tr.filterMap Ev.mark = cs.flatMap (·.marks P.variant) := by
  obtain ⟨t, e, h, _⟩ := (runP_run P p).seg
  rw [e]; exact h

theorem marks_split {v : Variant} : ∀ (cs : List Caller) (a b : List Mark) (q : List Nat) (fb : Val),
    cs.flatMap (·.marks v) = a ++ .construct q fb :: b → ∃ cs' : List Caller, b = (match v with | .client => [.matchMedia (normalize q)] | .server => []) ++ cs'.flatMap (·.marks v)
  | [], a, b, q, fb, h => by simp at h
  | c :: cs, a, b, q, fb, h => by
    rw [List.flatMap_cons] at h
    have one : ∀ (m : List Mark), (∀ x ∈ m, ∀ q fb, x ≠ .construct q fb) → ∀ a, m ++ cs.flatMap (·.marks v) = a ++ .construct q fb :: b →
        ∃ a', cs.flatMap (·.marks v) = a' ++ .construct q fb :: b := by
      intro m
      induction m with
      | nil => intro _ a h; exact ⟨a, h⟩
      | cons x m ih =>
        intro hm a h
        cases a with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact absurd h.1 (hm x List.mem_cons_self q fb)
        | cons y a =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) a h.2
    cases c with
    | construct q' fb' =>
      cases a with
      | nil => cases h; exact ⟨cs, by cases v <;> rfl⟩
      | cons y a =>
        simp only [Caller.marks, List.cons_append, List.cons.injEq] at h
        obtain ⟨a', h'⟩ := one _ (by cases v <;> simp) a h.2
        exact marks_split cs a' b q fb h'
    | watch r =>
      obtain ⟨a', h'⟩ := one [.watch r, .matchMedia (resolutionQuery r)] (by simp) a h
      exact marks_split cs a' b q fb h'

/-- lib.reactivity.mediaquery.construct, for one call of the constructor: the next thing that happens to `matchMedia` is the call with
    the normalized query, and no second call follows it: what comes then is another constructor or WatchResolution (or nothing). -/
theorem construct_once (P : Prog) (p : List UStmt) (hv : P.variant = .client) {a b : List Mark} {q : List Nat} {fb : Val}
    (h : (runP P p).tr.filterMap Ev.mark = a ++ .construct q fb :: b) :
    ∃ b', b = .matchMedia (normalize q) :: b' ∧ ∀ m b'', b' ≠ .matchMedia m :: b'' := by
  obtain ⟨cs, e⟩ := matchMedia_calls P p
  obtain ⟨cs', e'⟩ := marks_split cs a b q fb (e.symm.trans h)
  rw [hv] at e'
  refine ⟨_, e', fun m b'' h' => ?_⟩
  cases cs' with
  | nil => cases h'
  | cons c cs' => cases c <;> cases h'

/-- lib.reactivity.mediaquery.normalize, lib.reactivity.mediaquery.construct: after every program, the `i`-th call of the constructor, with the query
    `q`, has made the `i`-th object, and [[List]] of it is a list that `matchMedia` returned for the normalized query. -/
theorem constructed (P : Prog) (p : List UStmt) (hv : P.variant = .client) {i : Nat} {q : List Nat} {fb : Val}
    (h : ((runP P p).tr.filterMap Ev.ctor)[i]? = some (q, fb)) :
    ∃ l m, (runP P p).c.host.objs[i]? = some (.list l) ∧ (runP P p).c.host.lists[l]? = some m ∧ m.media = normalize q := by
  obtain ⟨t, e, _, _, _, o⟩ := (runP_run P p).seg
  have e : (runP P p).tr = t := e
  rw [e] at h
  have o : (runP P p).c.host.objs.map (desc (runP P p).c.host) = (t.filterMap Ev.ctor).map (expected P.variant) := o
  have h1 := congrArg (·[i]?) o
  simp only [List.getElem?_map, h, Option.map_some] at h1
  obtain ⟨x, hx, h2⟩ := Option.map_eq_some_iff.mp h1
  cases x with
  | own a => simp [desc, expected, hv] at h2
  | list l =>
    simp only [desc, expected, hv, Desc.media.injEq] at h2
    obtain ⟨m, hm, h3⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨l, m, hx, hm, h3⟩

/-! ### Reads of `current` -/

theorem listens_fields {h h' : Host Val} {ws : List (Target × Callback)} (e : h' = listens { h with last := h'.last } ws) :
    h'.props = h.props ∧ h'.lists = h.lists ∧ h'.objs = h.objs := by
  obtain ⟨rs, e4, _⟩ := listens_eq ws { h with last := h'.last }
  have e := e.trans e4
  exact ⟨by rw [e], by rw [e], by rw [e]⟩

/-- *subscribe* with a call stack that is not full ends normally and does not change what the getters read. -/
theorem subscribe_ok (n s : Nat) (w : St) : (subscribe P.env (lvl P.env (n + 1)) s w).1 = .ok .undef ∧
    (subscribe P.env (lvl P.env (n + 1)) s w).2.c.host.props = w.c.host.props ∧ (subscribe P.env (lvl P.env (n + 1)) s w).2.c.host.lists = w.c.host.lists ∧
    (subscribe P.env (lvl P.env (n + 1)) s w).2.c.host.objs = w.c.host.objs := by
  unfold subscribe
  split
  · next x _ _ =>
    have hr : (w.on (·.record (.ver s))).c.host = w.c.host := (record_eqs w.c (.ver s)).1
    unfold effectFn
    split
    · obtain ⟨t, h', e1, _, e3⟩ := start_exec (E := P.env) (lvl P.env n) s ((w.on (·.record (.ver s))).on ({ · with untracking := true }))
      have e1 : (lvl P.env (n + 1)).call (P.env.start s [.update s]) ((w.on (·.record (.ver s))).on ({ · with untracking := true })) = _ := e1
      rw [e1]
      obtain ⟨a1, a2, a3⟩ := listens_fields e3
      exact ⟨rfl, a1.trans (congrArg _ hr), a2.trans (congrArg _ hr), a3.trans (congrArg _ hr)⟩
    · exact ⟨rfl, congrArg _ hr, congrArg _ hr, congrArg _ hr⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A getter calls *subscribe* and then returns what it reads at that time. -/
theorem getter_exec (n s : Nat) (read : Host Val → Val) (hread : ∀ h h' : Host Val, h'.props = h.props → h'.lists = h.lists → read h' = read h) (k : Res → Code) (w : St) :
    ∃ w', exec P.env (lvl P.env (n + 1)) (getter s read k) w = exec P.env (lvl P.env (n + 1)) (k (.ok (read w.c.host))) w' ∧
      w'.c.host.props = w.c.host.props ∧ w'.c.host.lists = w.c.host.lists ∧ w'.c.host.objs = w.c.host.objs ∧
      ∃ t inner post, w'.tr = w.tr ++ t ∧ .subscribed w.c s inner (.ok .undef) post ∈ t := by
  obtain ⟨h1, h2, h3, h4⟩ := subscribe_ok (P := P) n s w
  obtain ⟨t, ht⟩ := (subscribe_good (E := P.env) (n := n + 1) rfl (lvl_ok _) s w).1.steps.prefix
  have e0 : exec P.env (lvl P.env (n + 1)) (getter s read k) w = exec P.env (lvl P.env (n + 1)) (match (subscribe P.env (lvl P.env (n + 1)) s w).1 with
      | .error e => k (.error e)
      | .ok _ => .host .look fun h => k (.ok (read h))) ((subscribe P.env (lvl P.env (n + 1)) s w).2.emit
        (.subscribed w.c s ((subscribe P.env (lvl P.env (n + 1)) s w).2.tr.drop w.tr.length) (subscribe P.env (lvl P.env (n + 1)) s w).1
          (subscribe P.env (lvl P.env (n + 1)) s w).2.c)) := rfl
  rw [e0, h1]
  generalize (subscribe P.env (lvl P.env (n + 1)) s w).2 = w1 at h2 h3 h4 ht
  let w2 := w1.emit (.subscribed w.c s (w1.tr.drop w.tr.length) (.ok .undef) w1.c)
  refine ⟨w2.browser .look, ?_, h2, h3, h4, t ++ [.subscribed w.c s (w1.tr.drop w.tr.length) (.ok .undef) w1.c, .hosted w2.c .look],
    w1.tr.drop w.tr.length, w1.c, ?_, List.mem_append_right _ List.mem_cons_self⟩
  · show exec P.env (lvl P.env (n + 1)) (k (.ok (read w1.c.host))) _ = _
    rw [hread _ _ h2 h3]
  · simp [w2, St.browser, St.on, St.emit, ← ht]

/-- lib.reactivity.mediaquery.current. In every state, in a run of a reaction, in `untrack` or outside every reaction, a read of `current` of an object
    with the list `l` returns `matches` of the list at that time, and it calls *subscribe* of the record of the list. The call stack has
    room for the call of the start function (`n + 1`); otherwise the read throws a RangeError. -/
theorem current_matches (P : Prog) (n : Nat) (w : St) {i l : Nat} {m : MediaList} (ho : w.c.host.objs[i]? = some (.list l))
    (hm : w.c.host.lists[l]? = some m) (k : Res → UCode) :
    ∃ w', exec P.env (lvl P.env (n + 1)) ((UCode.current (.mq i) k).code P.variant) w =
        exec P.env (lvl P.env (n + 1)) ((k (.ok (.bool m.isMatch))).code P.variant) w' ∧ w'.c.host.lists = w.c.host.lists ∧
      ∃ t inner post, w'.tr = w.tr ++ t ∧ .subscribed w.c (mqRecord l) inner (.ok .undef) post ∈ t := by
  obtain ⟨w', h1, _, h3, _, t, inner, post, h4, h5⟩ := getter_exec (P := P) n (mqRecord l) (matchesOf l) (fun h h' _ e => by simp only [matchesOf, e])
    (fun r => (k r).code P.variant) (w.browser .look)
  refine ⟨w', ?_, h3, .hosted w.c .look :: t, inner, post, by rw [h4]; simp [St.browser, St.on, St.emit], List.mem_cons_of_mem _ h5⟩
  have hr : matchesOf l (w.browser .look).c.host = .bool m.isMatch := by
    show matchesOf l w.c.host = _
    simp [matchesOf, hm]
  rw [hr] at h1
  rw [← h1]
  simp only [UCode.code, currentCode, exec, ho]

/-- lib.window.value, for the ten exports. In every state of a browser, in a run of a reaction, in `untrack` or outside every reaction, a read of
    `current` returns the value that the property of the table has at that time. -/
theorem window_value (P : Prog) (hv : P.variant = .client) (n : Nat) (w : St) (e : Export) (k : Res → UCode) :
    ∃ w', exec P.env (lvl P.env (n + 1)) ((UCode.current (.win e) k).code P.variant) w =
        exec P.env (lvl P.env (n + 1)) ((k (.ok (w.c.host.props e.row))).code P.variant) w' ∧ w'.c.host.props = w.c.host.props := by
  have h : ∀ e' : Export, ∃ w', exec P.env (lvl P.env (n + 1)) (getter e'.row (fun h => h.props e'.row) fun r => (k r).code P.variant) w =
        exec P.env (lvl P.env (n + 1)) ((k (.ok (w.c.host.props e'.row))).code P.variant) w' ∧ w'.c.host.props = w.c.host.props := fun e' => by
    obtain ⟨w', h1, h2, _⟩ := getter_exec (P := P) n e'.row (fun h => h.props e'.row) (fun h h' e _ => by simp only [e]) (fun r => (k r).code P.variant) w
    exact ⟨w', h1, h2⟩
  cases e
  case devicePixelRatio =>
    have hr : (w.on (·.record (.st 0))).c.host = w.c.host := (record_eqs w.c (.st 0)).1
    refine ⟨(w.on (·.record (.st 0))).browser .look, ?_, congrArg _ hr⟩
    simp only [UCode.code, currentCode, hv, exec, hr]
  all_goals
    simp only [UCode.code, currentCode, hv]
    simpa only [hv] using h _

/-! ### The server -/

/-- lib.window.server, `current`: when the module does not run in a browser, a read of `current` of each export returns undefined, and it
    changes nothing in the browser. -/
theorem window_server (P : Prog) (hv : P.variant = .server) (L : Lvl) (w : St) (e : Export) (k : Res → UCode) :
    ∃ w', exec P.env L ((UCode.current (.win e) k).code P.variant) w = exec P.env L ((k (.ok .undef)).code P.variant) w' ∧ w'.c.host = w.c.host := by
  have hs : ∀ s w, subscribe P.env L s w = (.ok .undef, w) := by
    intro s w; unfold subscribe
    split
    · next h _ => have h : P.variant = .client := h; rw [hv] at h; cases h
    · rfl
  cases e
  case devicePixelRatio =>
    refine ⟨(w.on (·.record (.st 0))).browser .look, ?_, (record_eqs w.c (.st 0)).1⟩
    simp only [UCode.code, currentCode, hv, exec]
  all_goals exact ⟨(w.emit _).browser .look, by simp only [UCode.code, currentCode, hv, getter, exec, hs]; rfl, rfl⟩

/-- lib.window.server, the listeners; and `matchMedia` is not called (sec-mediaquery-current). In every program that does not run in a browser, nothing is
    ever registered, neither a listener nor an animation frame, by the module, by a read or by a constructor, and `matchMedia` is not called. -/
theorem server_no_listener (P : Prog) (p : List UStmt) (hv : P.variant = .server) :
    (∀ pre t cb, .hosted pre (.listen t cb) ∉ (runP P p).tr) ∧ (∀ pre m, .hosted pre (.matchMedia m) ∉ (runP P p).tr) ∧ (runP P p).c.host.regs = [] := by
  have hr := runP_run P p
  obtain ⟨t, e, _, h, _⟩ := hr.seg
  have e : (runP P p).tr = t := e
  rw [e]
  refine ⟨fun pre tg cb hm => ?_, fun pre m hm => ?_, hr.wi.server hv⟩
  · have h : P.variant = .client := h _ hm
    rw [hv] at h; cases h
  · have h : P.variant = .client := h _ hm
    rw [hv] at h; cases h

/-- lib.reactivity.mediaquery.server. After every program of the server variant, a read of `current` of the object that the `i`-th call of the constructor
    made returns the fallback argument of that call, or false if that is undefined. -/
theorem mediaquery_server (P : Prog) (p : List UStmt) (hv : P.variant = .server) {i : Nat} {q : List Nat} {fb : Val}
    (h : ((runP P p).tr.filterMap Ev.ctor)[i]? = some (q, fb)) (L : Lvl) (k : Res → UCode) :
    ∃ w', exec P.env L ((UCode.current (.mq i) k).code P.variant) (runP P p) =
      exec P.env L ((k (.ok (if fb = .undef then .bool false else fb))).code P.variant) w' ∧ w'.c.host = (runP P p).c.host := by
  obtain ⟨t, e, _, _, _, o⟩ := (runP_run P p).seg
  have e : (runP P p).tr = t := e
  rw [e] at h
  have o : (runP P p).c.host.objs.map (desc (runP P p).c.host) = (t.filterMap Ev.ctor).map (expected P.variant) := o
  have h1 := congrArg (·[i]?) o
  simp only [List.getElem?_map, h, Option.map_some] at h1
  obtain ⟨x, hx, h2⟩ := Option.map_eq_some_iff.mp h1
  cases x with
  | list l => simp [desc, expected, hv] at h2
  | own a =>
    simp only [desc, expected, hv, Desc.own.injEq, ownCurrent] at h2
    subst h2
    exact ⟨(runP P p).browser .look, by simp only [UCode.code, currentCode, exec, hx], rfl⟩

/-! ### The listener -/

/-- The callbacks for `change` events of a media query list. -/
def listeners (h : Host Val) (l : Nat) : List Callback := (h.regs.filter (·.target = .list l)).map (·.cb)

theorem wants_list {s l : Nat} {cb : Callback} (h : (.list l, cb) ∈ wants s) : s = mqRecord l ∧ cb = .update s := by
  unfold wants at h
  split at h
  · simp at h; exact ⟨by unfold mqRecord; omega, h.2⟩
  · split at h <;> simp at h

theorem wants_mq (l : Nat) : wants (mqRecord l) = [(.list l, .update (mqRecord l))] := by simp [wants, mqRecord]

theorem owned_wants {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) {r : Reg} (hr : r ∈ h.regs) {s : Nat} (hs : r.cb.owner = some s) :
    0 < n s ∧ (r.target, r.cb) ∈ wants s := by
  have hm : (r.target, r.cb) ∈ (owned h s).map (fun r => (r.target, r.cb)) := List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hs⟩, rfl⟩
  rw [H.regs s] at hm
  split at hm
  · next h => exact ⟨h, hm⟩
  · cases hm

/-- The list of a `MediaQuery` object has exactly one listener while [[Count]] of its record is positive, and none otherwise. -/
theorem listeners_count {h : Host Val} {n : Nat → Nat} {st : Nat → Option Val} (H : HostOK h n st) {l : Nat} (hl : l ∈ objLists h) :
    listeners h l = if 0 < n (mqRecord l) then [.update (mqRecord l)] else [] := by
  have hf : h.regs.filter (·.target = .list l) = owned h (mqRecord l) := by
    refine List.filter_congr fun r hr => ?_
    rw [decide_eq_decide]
    constructor
    · intro ht
      cases hc : r.cb.owner with
      | none =>
        have hc : r.cb = .resolution := by cases h : r.cb <;> rw [h] at hc <;> first | rfl | cases hc
        obtain ⟨l', e, _, hn⟩ := H.res r hr hc
        rw [ht] at e; cases e; exact absurd hl hn
      | some s =>
        have := (owned_wants H hr hc).2
        rw [ht] at this
        rw [(wants_list this).1]
    · intro hs
      have := (owned_wants H hr hs).2
      rw [wants_mq] at this
      simp at this; exact this.1
  unfold listeners
  rw [hf]
  have := congrArg (List.map (·.2)) (H.regs (mqRecord l))
  rw [List.map_map] at this
  refine Eq.trans this ?_
  split
  · rw [wants_mq]; rfl
  · rfl

/-- lib.reactivity.mediaquery.listener, at every time: after any program, the list of a `MediaQuery` object has one listener if a subscription is active
    (a render effect of createSubscriber is alive, or its teardown task is still queued), and none otherwise. -/
theorem one_listener (P : Prog) (p : List UStmt) {l : Nat} (hl : l ∈ objLists (runP P p).c.host) :
    ((runP P p).c.idle (mqRecord l) → listeners (runP P p).c.host l = []) ∧
    (¬ (runP P p).c.idle (mqRecord l) → listeners (runP P p).c.host l = [.update (mqRecord l)]) := by
  have hw := (runP_run P p).wi
  have h := listeners_count hw.host hl
  have hi := idle_count hw.inv (mqRecord l)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h, hi.mpr h0]; rfl
  · have : 0 < (runP P p).c.count (mqRecord l) := Nat.pos_of_ne_zero fun h => h0 (hi.mp h)
    rw [h]; simp only [this, ite_true]

/-- lib.reactivity.mediaquery.listener, "added when the first reaction reads `current`". In every program, a read of `current` in a reaction, while no
    subscription is active, finds no `change` listener and has added one when *subscribe* returns. -/
theorem listener_added (P : Prog) (p : List UStmt) (hv : P.variant = .client) {pre post : Core} {l : Nat} {inner : List Ev} {a : Val} {x : Rx}
    (h : .subscribed pre (mqRecord l) inner (.ok a) post ∈ (runP P p).tr) (hx : pre.active = some x) (hl : l ∈ objLists pre.host) (hi : pre.idle (mqRecord l)) :
    listeners pre.host l = [] ∧ listeners post.host l = [.update (mqRecord l)] := by
  obtain ⟨t, e, _, hev, _⟩ := (runP_run P p).seg
  have e : (runP P p).tr = t := e
  rw [e] at h
  obtain ⟨h1, h2, h3, h4⟩ : EvW P.variant _ _ := hev _ h
  have h3 := h3 hv (by rw [hx]; simp) ⟨a, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [listeners_count h1.host hl, (idle_count h1.inv _).mpr hi]; rfl
  · rw [listeners_count h2.host (show l ∈ objLists post.host by unfold objLists; rw [h4]; exact hl)]; simp only [h3, ite_true]

/-- The reaction depends on [[VersionSource]] of the record: an effect that has not been destroyed and whose last run read it, or a
    derived whose last evaluation did. -/
def DependsOn (c : Core) (s : Nat) : Rx → Prop
  | .eff e => ∃ y, c.effs[e]? = some y ∧ y.alive = true ∧ .ver s ∈ y.deps.map (·.1)
  | .der d => .ver s ∈ (c.ders d).deps.map (·.1)

theorem flushed_run {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) : Run P init w ∧ w.c.frames = [] ∧ Settled w.c ∧ w.c.tasks = [] := by
  have h1 := flush_settled P.env.limit _ w (run_steps P.env (P.stmts p)).2 h.2
  rw [flushed_eq h] at h1 ⊢
  exact ⟨runP_run P _, (run_steps P.env (P.stmts _)).2, h1⟩

/-- lib.reactivity.mediaquery.listener, "removed when no reaction depends on `current` any longer": a program has ended with a flush. If no reaction
    depends on `current` of the object (each effect that read it was destroyed or ran again without reading it), the list has no listener. -/
theorem listener_removed {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {l : Nat} (hl : l ∈ objLists w.c.host)
    (hn : ∀ x, ¬ DependsOn w.c (mqRecord l) x) : listeners w.c.host l = [] := by
  obtain ⟨hr, hf, _, ht⟩ := flushed_run h
  have hw := hr.wi
  rw [listeners_count hw.host hl]
  have : w.c.idle (mqRecord l) := by
    refine ⟨fun x hx => hn x ?_, by simp [ht]⟩
    rcases hw.live _ hx with ⟨b, hb, _⟩ | ⟨_, hd⟩
    · simp [Core.runs, hf] at hb
    · cases x with
      | der d => exact hd
      | eff e =>
        obtain ⟨b, hb⟩ := hw.alive.1 _ hx
        simp only [shape, List.getElem?_map] at hb
        obtain ⟨y, hy, e1⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at e1
        exact ⟨y, hy, e1.2, by simpa [Core.depsOf, hy] using hd⟩
  rw [(idle_count hw.inv _).mpr this]; rfl

theorem mem_dep {l : List (Sig × Nat)} {x : Sig} (h : x ∈ l.map (·.1)) : ∃ u, (x, u) ∈ l := by
  obtain ⟨⟨_, u⟩, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, hu⟩

/-- lib.reactivity.mediaquery.listener, the converse: a program without a stack overflow has ended with a flush. While an effect depends on `current` of the
    object, directly or through deriveds, the list has its one listener. -/
theorem listener_kept {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {l : Nat} (hl : l ∈ objLists w.c.host)
    {x : Rx} (hx : DependsOn w.c (mqRecord l) x) (hc : ∀ d, x = .der d → Connected w.c d) : listeners w.c.host l = [.update (mqRecord l)] := by
  obtain ⟨hr, _, hset, _⟩ := flushed_run h
  have hw := hr.wi
  have : 0 < w.c.count (mqRecord l) := by
    cases x with
    | eff e =>
      obtain ⟨y, hy, ha, hd⟩ := hx
      obtain ⟨u, hu⟩ := mem_dep hd
      have := ((hset y (List.mem_of_getElem? hy) ha).2 _ hu).1
      exact hw.deps.resolve_left ho (.eff e) _ u (by simpa [Core.depsOf, hy] using hu) (Nat.le_of_eq this)
    | der d =>
      obtain ⟨u, hu⟩ := mem_dep hx
      cases hset.connected (hc d rfl) with
      | der _ _ h1 _ => exact hw.deps.resolve_left ho (.der d) _ u hu (Nat.le_of_eq (h1 _ hu))
  rw [listeners_count hw.host hl]; simp only [this, ite_true]

/-! ### Events -/

/-- The dependencies of a reaction change only at the end of a run of it. -/
theorem deps_keep {E : Env} {a b : St} (h : Steps E a b) (hi : Inv a.c) (x : Rx) (hr : a.c.running x = false) : ∀ t, b.tr = a.tr ++ t → .began x ∉ t →
    b.c.running x = false ∧ b.c.depsOf x = a.c.depsOf x := by
  have snoc : ∀ {a' b' : List Ev} {t : List Ev} {ev : Ev}, a' <+: b' → b' ++ [ev] = a' ++ t → .began x ∉ t →
      ∃ t', b' = a' ++ t' ∧ .began x ∉ t' ∧ .began x ≠ ev := by
    rintro a' b' t ev ⟨t', rfl⟩ h hn
    have : t = t' ++ [ev] := by rw [List.append_assoc] at h; exact (List.append_cancel_left h).symm
    subst this
    simp only [List.mem_append, List.mem_singleton, not_or] at hn
    exact ⟨t', rfl, hn.1, hn.2⟩
  have same : ∀ {c c' : Core}, c'.runs = c.runs → c'.depsOf x = c.depsOf x → c.running x = false ∧ c.depsOf x = a.c.depsOf x →
      c'.running x = false ∧ c'.depsOf x = a.c.depsOf x := fun e1 e2 h => ⟨(running_congr' e1 x).trans h.1, e2.trans h.2⟩
  induction h with
  | refl => exact fun _ _ _ => ⟨hr, rfl⟩
  | quiet g _ q ih => exact fun t h1 h2 => same q.runs (q.depsOf x) (ih t h1 h2)
  | @record w y _ ih =>
    intro t h1 h2
    obtain ⟨h3, h4⟩ := ih t h1 h2
    exact ⟨(record_running w.c y x).trans h3, (record_depsOf w.c y x).trans h4⟩
  | @push w y b hs _ _ ih =>
    intro t h1 h2
    obtain ⟨t', e, h3, h4⟩ := snoc hs.prefix h1 h2
    obtain ⟨h5, h6⟩ := ih t' e h3
    refine ⟨?_, Eq.trans (by cases x <;> rfl) h6⟩
    show ((y :: w.c.frames.map (·.rx)).contains x) = false
    have h7 : x ≠ y := fun e => h4 (by rw [e])
    have h5 : (w.c.frames.map (·.rx)).contains x = false := h5
    simp only [List.contains_cons, h5, Bool.or_false]; simpa using h7
  | @commitEff w f fs e r u hs h1 h2 ih =>
    intro t h3 h4
    obtain ⟨t', e', h5, _⟩ := snoc hs.prefix h3 h4
    obtain ⟨h6, h7⟩ := ih t' e' h5
    have hx : x ≠ .eff e := by
      rintro rfl
      exact (running_false _ _).mp h6 f.bare (by simp [Core.runs, h1]) h2
    have hv := (inv_steps hs hi).valid f.bare (by simp [Core.runs, h1]) e h2
    obtain ⟨e1, _, _, e4⟩ := commitEff_eq e u h1 hv
    refine ⟨?_, (e4 x hx).trans h7⟩
    rw [running_false] at h6 ⊢
    intro b hb; exact h6 b (by rw [show w.c.runs = f.bare :: fs.map Frame.bare by simp [Core.runs, h1]]; exact List.mem_cons_of_mem _ (e1 ▸ hb))
  | @commitDer w f fs d r u hs h1 h2 ih =>
    intro t h3 h4
    obtain ⟨t', e', h5, _⟩ := snoc hs.prefix h3 h4
    obtain ⟨h6, h7⟩ := ih t' e' h5
    have hx : x ≠ .der d := by
      rintro rfl
      exact (running_false _ _).mp h6 f.bare (by simp [Core.runs, h1]) h2
    obtain ⟨e1, _, _, _, e5, _⟩ := commitDer_eq d r u h1
    refine ⟨?_, (e5 x hx).trans h7⟩
    rw [running_false] at h6 ⊢
    intro b hb; exact h6 b (by rw [show w.c.runs = f.bare :: fs.map Frame.bare by simp [Core.runs, h1]]; exact List.mem_cons_of_mem _ (e1 ▸ hb))
  | wrote y v hs ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2
    exact same rfl (by cases x <;> rfl) (ih t' e h3)
  | updated s hs _ ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2
    exact same rfl (by cases x <;> rfl) (ih t' e h3)
  | refused s hs _ ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2; exact ih t' e h3
  | subscribed s i r _ hs _ _ _ ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2; exact ih t' e h3
  | started s i r hs _ _ ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2; exact ih t' e h3
  | released s f hs ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2
    exact same rfl (by cases x <;> rfl) (ih t' e h3)
  | plain ev hs _ ih =>
    intro t h1 h2; obtain ⟨t', e, h3, _⟩ := snoc hs.prefix h1 h2; exact ih t' e h3
  | @create w b _ ih => exact fun t h1 h2 => same (c := w.c) rfl (create_depsOf w.c b x) (ih t h1 h2)
  | @kill w e _ ih => exact fun t h1 h2 => same (c := w.c) rfl (kill_depsOf w.c e x) (ih t h1 h2)

/-- The heart of the matter. A reaction called *subscribe* of the record `s`, which registers `s` for the event, and has not run again when the event is
    dispatched. Then either the event calls *update* of `s`, or the reaction had recorded an old version before, and still has. -/
theorem fire_reaches {w : St} (hr : Run P init w) (hv : P.variant = .client) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core} {s : Nat}
    {inner : List Ev} {r : Res} {x : Rx} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some x) (h1 : .began x ∉ t1) :
    (∃ y pre'' post'' z, t2 = y ++ .updated pre'' s (.ok .undef) post'' :: z ∧ .began x ∉ y) ∨
    (.began x ∉ t2 → ∃ u, (.ver s, u) ∈ w.c.depsOf x ∧ u < w.c.sver s) := by
  obtain ⟨t, e, _, _, f, _⟩ := hr.seg
  have e : w.tr = t := e
  obtain ⟨⟨m, m1, m2, m3, m4⟩, f2, f3⟩ := f (t0 ++ .subscribed pre s inner r post :: t1) pre' tgt t2 (e ▸ ht)
  have m4 : m.tr = t0 ++ .subscribed pre s inner r post :: t1 := m4
  subst m3
  have hph : phase P.env x s m.tr ≠ .out := by
    rw [m4]
    simp only [phase, List.foldl_append, List.foldl_cons]
    refine (fold_keeps (E := P.env) t1 _ h1).1 ?_
    have hv : P.env.variant = .client := hv
    simp only [next, hv, hx, true_and]
    split
    · decide
    · next h => exact h
  obtain ⟨p1, p2⟩ := (ph_steps m1 inv_init x s (by exact PhInv.out _ _ _)).has hph
  by_cases hc : 0 < m.c.count s
  · left
    have hm : (tgt, Callback.update s) ∈ (owned m.c.host s).map (fun r => (r.target, r.cb)) := by
      rw [f2.host.regs s]; simp only [hc, ite_true]; exact hs
    obtain ⟨g, hg, he⟩ := List.mem_map.mp hm
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨y, a, b, z, h2, h3⟩ := f3 g (List.mem_filter.mp hg).1 he1 s he2
    exact ⟨y, a, b, z, h2, h3 x⟩
  · right
    intro h2
    cases hrun : m.c.running x with
    | true =>
      obtain ⟨b, hb', hbx⟩ := (running_iff _ _).mp hrun
      exact absurd ((f2.runs.resolve_left ho b hb' s (p1 b hb' hbx)).resolve_right (by simp)) hc
    | false =>
      obtain ⟨u, hu⟩ := mem_dep (p2 hrun)
      have hlt : u < m.c.sver s := Nat.lt_of_not_le fun hle => hc (f2.deps.resolve_left ho x s u hu hle)
      have htr : w.tr = m.tr ++ .hosted m.c (.fire tgt) :: t2 := by rw [ht, m4]
      obtain ⟨_, h4⟩ := deps_keep m2 (inv_steps m1 inv_init) x hrun _ htr (by simpa using h2)
      exact ⟨u, by rw [h4]; exact hu, Nat.lt_of_lt_of_le hlt (sver_mono m2 s)⟩

/-- An event reaches the effects that called *subscribe* of a record that is registered for it: with `change_reruns_effect`, also the exports of
    `svelte/reactivity/window`. -/
theorem event_reruns_effect {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {s e : Nat} {inner : List Ev} {r : Res} {y : EffR} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.eff e)) (h1 : .began (.eff e) ∉ t1) (hy : w.c.effs[e]? = some y) (ha : y.alive = true) :
    .began (.eff e) ∈ t2 := by
  obtain ⟨hr, _, hset, _⟩ := flushed_run h
  apply Classical.byContradiction
  intro h2
  rcases fire_reaches hr h.1 ho ht hs hx h1 with ⟨a, p1, p2, z, rfl, h3⟩ | h3
  · have := update_reruns_effect h (t0 := t0) (post := post) (s := s) (inner := inner) (r := r) (t1 := t1 ++ .hosted pre' (.fire tgt) :: a) (t2 := z) (pre' := p1) (post' := p2) (v := .undef)
      (by rw [ht]; simp [List.append_assoc]) hx (by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by simp, h3⟩) hy ha
    exact h2 (List.mem_append_right _ (List.mem_cons_of_mem _ this))
  · obtain ⟨u, hu, hlt⟩ := h3 h2
    have := ((hset y (List.mem_of_getElem? hy) ha).2 _ (by simpa [Core.depsOf, hy] using hu)).1
    simp only [Core.verOf] at this; omega

/-- `event_reruns_derived` without its hypothesis on evaluations in progress: a fact about the model, as `updated_evaluated_again`. -/
theorem fired_evaluated_again {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {s d : Nat} {inner : List Ev} {r r' : Res} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (hd : Connected w.c d) :
    .began (.der d) ∈ t2 := by
  obtain ⟨hr, _, hset, _⟩ := flushed_run h
  apply Classical.byContradiction
  intro h2
  rcases fire_reaches hr h.1 ho ht hs hx h1 with ⟨a, p1, p2, z, rfl, h3⟩ | h3
  · have := updated_evaluated_again h (t0 := t0) (post := post) (s := s) (inner := inner) (r := r) (t1 := t1 ++ .hosted pre' (.fire tgt) :: a) (t2 := z) (pre' := p1) (post' := p2) (v := .undef)
      (by rw [ht]; simp [List.append_assoc]) hx (by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by simp, h3⟩) (List.mem_append_left _ he) hd
    exact h2 (List.mem_append_right _ (List.mem_cons_of_mem _ this))
  · obtain ⟨u, hu, hlt⟩ := h3 h2
    cases hset.connected hd with
    | der _ _ h4 _ =>
      have := h4 _ hu
      simp only [Core.verOf] at this; omega

/-- The same for a derived whose evaluation has ended, if no evaluation in progress had read it, directly or through deriveds, when the event was dispatched. -/
theorem event_reruns_derived {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {s d : Nat} {inner : List Ev} {r r' : Res} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (_hn : ¬ InProgressAbove pre' d) (hd : Connected w.c d) :
    .began (.der d) ∈ t2 :=
  fired_evaluated_again h ho ht hs hx h1 he hd

/-- lib.reactivity.mediaquery.reactive, for effects. A program (without a stack overflow) ends with a flush. If an effect read `current` of the object with the list
    `l`, and then, before any other run of the effect began, the list fires `change` (from code outside every reaction, another reaction, or the effect itself
    while it is still running), and the effect is alive at the end, then it began to run again after the event. -/
theorem change_reruns_effect {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {l e : Nat} {inner : List Ev} {r : Res} {y : EffR}
    (ht : w.tr = t0 ++ .subscribed pre (mqRecord l) inner r post :: t1 ++ .hosted pre' (.fire (.list l)) :: t2) (hx : pre.active = some (.eff e))
    (h1 : .began (.eff e) ∉ t1) (hy : w.c.effs[e]? = some y) (ha : y.alive = true) : .began (.eff e) ∈ t2 :=
  event_reruns_effect h ho ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 hy ha

/-- lib.reactivity.mediaquery.reactive, for deriveds: if a derived read `current` and that evaluation has ended when the list fires `change`, no evaluation in progress has then read the derived, directly or through deriveds, and an effect depends on
    the derived at the end, directly or through deriveds, then the derived began to be evaluated again after the event. (The other events are the
    exception of the requirement; `change_reread_derived` and `event_reread_derived` are about the next read.) -/
theorem change_reruns_derived {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core}
    {l d : Nat} {inner : List Ev} {r r' : Res}
    (ht : w.tr = t0 ++ .subscribed pre (mqRecord l) inner r post :: t1 ++ .hosted pre' (.fire (.list l)) :: t2) (hx : pre.active = some (.der d))
    (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1)
    (hn : ¬ InProgressAbove pre' d) (hd : Connected w.c d) : .began (.der d) ∈ t2 :=
  event_reruns_derived h ho ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 he hn hd

end Pkg20StdlibReactivity07
end SvelteStdlib
