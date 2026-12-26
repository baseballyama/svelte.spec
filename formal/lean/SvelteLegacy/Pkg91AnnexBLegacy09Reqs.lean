/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the requirements of sec-on-directive-element about
  the listeners of `on:` directives, as theorems about every state that operations can produce (`Reach`)
  and every event:

  * `on_added`, `on_called`, `on_element` (legacy.on.element);
  * `listeners_source_order`, `on_before_binding`, `on_after_binding` (legacy.on.binding-order);
  * `on_multiple` (legacy.on.multiple); `handler_dynamic`, `handler_current` (legacy.on.handler-dynamic);
  * `media_removed` (legacy.on.teardown-media); `special_added`, `special_called`, `special_removed`
    (legacy.on.special-elements);
  * `capture_option`, `capture_first`, `not_capture_target` (legacy.on.modifier.capture);
    `passive_option`, `passive_no_effect`, `passive_dispatch` (legacy.on.modifier.passive);
    `nonpassive_option`, `nonpassive_prevents` (legacy.on.modifier.nonpassive);
    `trusted_only`, `trusted_accepts` (legacy.on.modifier.trusted);
    `duplicate_same`, `duplicate_once` (legacy.on.modifier.duplicate);
  * `runes_same` (legacy.on.runes-mode).

  See SvelteLegacy/Pkg91AnnexBLegacy09.lean.
-/
import SvelteLegacy.Pkg91AnnexBLegacy09Listeners

namespace SvelteLegacy.Pkg91AnnexBLegacy09

/-! ## The listener of a directive -/

/-- The listener of an `on:` directive (`lowerDir`). -/
def onLis (P : Prog) (vars0 : Nat → Val) (id : Lid) (t : Tgt) (tear : Bool) (ty : String)
    (mods : List Modifier) (h : HE) : Lis :=
  { id, tgt := t, type := ty, capture := decide (Modifier.capture ∈ mods), passive := passiveOf mods, tear
    body := .on (innerHandler mods) (decide (Modifier.once ∈ mods))
      (if P.fresh h then none else some (h.eval vars0)) h }

/-- The listener of a binding (`lowerDir`). -/
def bindLis (id : Lid) (t : Tgt) (tear : Bool) (ty : String) (x : Nat) : Lis :=
  { id, tgt := t, type := ty, capture := false, passive := none, tear, body := .bind x }

/-- The value that the handler calls: that of the handler expression for the current values of the variables,
    except for an expression that the implementation evaluates only once (`Prog.fresh`). -/
def handlerValue (P : Prog) (vars0 : Nat → Val) (h : HE) (vars : Nat → Val) : Val :=
  if P.fresh h then h.eval vars else h.eval vars0

/-- The event reaches the listeners that a directive with these modifiers adds to the target `t`: `t` is on the
    event path, and the listener is one of the capture phase, or the event bubbles, or `t` is its target. -/
structure Reaches (P : Prog) (st : St) (ev : Event) (t : Tgt) (ty : String) (mods : List Modifier) :
    Prop where
  type : ev.type = ty
  path : t ∈ path P st ev.target
  phase : Modifier.capture ∈ mods ∨ ev.bubbles = true ∨ t = ev.target

/-- **An `on:` directive adds one listener** for its event type to its target (legacy.on.element,
    legacy.on.special-elements), with the options of its modifiers. -/
theorem on_added {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String} {mods : List Modifier}
    {he : HE} (hd : ds[n]? = some (.on ty mods he)) :
    onLis P vars0 (.dir i h n) t tear ty mods he ∈ st.lis ∧
      ∀ l ∈ st.lis, l.id = .dir i h n → l = onLis P vars0 (.dir i h n) t tear ty mods he := by
  have hI := reach_inv hr
  have hm : onLis P vars0 (.dir i h n) t tear ty mods he ∈ st.lis := directive_listener hI hh hd rfl
  exact ⟨hm, fun l hl e => id_inj hI.ids hl hm e⟩

/-- **What a dispatch does with the listener of an `on:` directive** (legacy.on.element, sec-ondirectivehandler).
    When the event reaches the target and nothing stops it before, the handler is called at the turn of the
    listener, once: if the modifiers accept the event, the value of the handler expression is called with
    the target as this value and the event as the only argument, and otherwise nothing is called. -/
theorem on_called {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String} {mods : List Modifier}
    {he : HE} (hd : ds[n]? = some (.on ty mods he)) {ev : Event} (hv : Reaches P st ev t ty mods)
    {same later : List Lis}
    (hn : atNode st ev (decide (Modifier.capture ∈ mods)) t =
      same ++ onLis P vars0 (.dir i h n) t tear ty mods he :: later) :
    ∃ before after, Turn P st ev (onLis P vars0 (.dir i h n) t tear ty mods he) before same later after ∧
      (NotStopped P st ev before same →
        (Accepts mods ev (onLis P vars0 (.dir i h n) t tear ty mods he) (turnSt P st ev before same) →
          callsOf (.dir i h n) (step P st (.fire ev)).log = callsOf (.dir i h n) st.log ++
            callObs ev (onLis P vars0 (.dir i h n) t tear ty mods he)
              (handlerValue P vars0 he (turnSt P st ev before same).st.vars)) ∧
        (¬Accepts mods ev (onLis P vars0 (.dir i h n) t tear ty mods he) (turnSt P st ev before same) →
          callsOf (.dir i h n) (step P st (.fire ev)).log = callsOf (.dir i h n) st.log)) := by
  have hI := reach_inv hr
  obtain ⟨hm, _⟩ := on_added hr hh hd
  have hp : onLis P vars0 (.dir i h n) t tear ty mods he ∈ plan P st ev :=
    plan_mem.mpr ⟨hm, hv.type.symm, hv.path, by simpa [onLis] using hv.phase⟩
  obtain ⟨before, after, ht, hx⟩ := reach_turn hI.ids hp hn
  refine ⟨before, after, ht, fun hns => ?_⟩
  obtain ⟨ran, h1, h2⟩ := hx hns
  obtain ⟨c1, c2⟩ := fire_calls ht h1 h2
  constructor
  · intro ha
    obtain ⟨d', hd', e⟩ := run_accepts P ev _ _ mods _ he rfl ha
    rw [e, callVal_log, hd'.log, c2] at c1
    refine c1.trans ?_
    congr 2
    unfold handlerValue
    split <;> simp [*]
  · intro ha
    have := (run_rejects P ev _ _ mods _ he rfl ha).1
    rw [this, c2] at c1
    exact c1

theorem atNode_split {st : St} {ev : Event} {l : Lis} (hl : l ∈ st.lis) (ht : l.type = ev.type) :
    ∃ same later, atNode st ev l.capture l.tgt = same ++ l :: later :=
  List.append_of_mem (mem_atNode.mpr ⟨hl, rfl, ht, rfl⟩)

theorem hostOf_el {P : Prog} {st : St} {i k : Nat} {vars0 : Nat → Val} {t : Tgt} {tear : Bool}
    {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) : t = .el i k := by
  obtain ⟨u, n, _, _, h3⟩ := hh.ex
  simp only [Unt.host, Option.map_eq_some_iff, Prod.mk.injEq] at h3
  obtain ⟨_, _, h3, _⟩ := h3
  exact h3.symm

/-- The event path of an element of a live instance begins with the element and contains the body element, the
    document and the Window. -/
theorem element_path {P : Prog} {st : St} {i k : Nat} {vars0 : Nat → Val} {t : Tgt} {tear : Bool}
    {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) :
    ∃ inner, path P st (.el i k) = .el i k :: inner ++ outer := by
  obtain ⟨u, n, h1, h2, h3⟩ := hh.ex
  simp only [Unt.host, Option.map_eq_some_iff] at h3
  obtain ⟨_, h3, _⟩ := h3
  have hk := (List.getElem?_eq_some_iff.mp h3).1
  simp only [path, h1, h2, hk, ite_true, chain]
  exact ⟨_, rfl⟩

/-- **legacy.on.element.** An `on:` directive with a handler expression on an element of a live instance:
    when an event of its type is dispatched on the element and nothing stops it before, the handler is
    called once, with the event as its only argument and the element as this value. (Without `once`, `self`
    and `trusted`; `on_called` has them.) -/
theorem on_element {P : Prog} {st : St} (hr : Reach P st) {i k n : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he))
    (hm : Modifier.once ∉ mods ∧ Modifier.trusted ∉ mods) {ev : Event} (h1 : ev.type = ty)
    (h2 : ev.target = .el i k) :
    ∃ l before same later after, l.id = .dir i (.el k) n ∧ Turn P st ev l before same later after ∧
      (NotStopped P st ev before same → ∀ u,
        handlerValue P vars0 he (turnSt P st ev before same).st.vars = .fn u →
        callsOf (.dir i (.el k) n) (step P st (.fire ev)).log = callsOf (.dir i (.el k) n) st.log ++
          [.call (.dir i (.el k) n) u (.el i k) [.event] 2]) := by
  have := hostOf_el hh; subst this
  obtain ⟨same, later, hn⟩ := atNode_split (on_added hr hh hd).1 h1.symm
  obtain ⟨inner, hp⟩ := element_path hh
  obtain ⟨before, after, ht, hx⟩ := on_called hr hh hd
    ⟨h1, by rw [h2, hp]; exact .head _, .inr (.inr h2.symm)⟩ hn
  refine ⟨_, before, same, later, after, rfl, ht, fun hns u hu => ?_⟩
  have := (hx hns).1 ⟨fun h => (hm.1 h).elim, fun _ => h2, fun h => (hm.2 h).elim⟩
  rw [this, hu]
  simp [callObs, phaseOf, onLis, h2]

/-! ## The order of the listeners of an element -/

/-- Two directives of an element whose listeners an event reaches in the same phase: the listener of the one that
    is written first has its turn first. -/
theorem turn_order {P : Prog} {st : St} (hr : Reach P st) {i k n m : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) {d1 d2 : Dir} {l1 l2 : Lis}
    (hnm : n < m) (hd1 : ds[n]? = some d1) (hd2 : ds[m]? = some d2)
    (hl1 : lowerDir P vars0 (.dir i (.el k) n) t tear d1 = some l1)
    (hl2 : lowerDir P vars0 (.dir i (.el k) m) t tear d2 = some l2) {ev : Event}
    (ht1 : l1.type = ev.type) (ht2 : l2.type = ev.type) (hc : l2.capture = l1.capture)
    (hp : l1 ∈ plan P st ev) :
    ∃ before same mid later after, Turn P st ev l1 before same (mid ++ l2 :: later) after ∧
      Turn P st ev l2 before (same ++ l1 :: mid) later after ∧
      (NotStopped P st ev before (same ++ l1 :: mid) →
        NotStopped P st ev before same ∧
        ∃ ran : List Lis, ran.Sublist (later ++ after) ∧ dispatch P st ev =
          ran.foldl (run P ev) (run P ev (turnSt P st ev before (same ++ l1 :: mid)) l2)) := by
  have hI := reach_inv hr
  have := hostOf_el hh; subst this
  obtain ⟨us, hus, _⟩ := element_listeners hI hh
  obtain ⟨A, B', e1, hA⟩ := split_at hd1
  have hd2' : B'[m - n - 1]? = some d2 := by
    rw [e1, List.getElem?_append_right (by omega), hA, show m - n = (m - n - 1) + 1 by omega] at hd2
    simpa using hd2
  obtain ⟨B, C, e2, hB⟩ := split_at hd2'
  subst e2
  have hL : lowerDirs P vars0 i (.el k) (.el i k) tear 0 ds =
      lowerDirs P vars0 i (.el k) (.el i k) tear 0 A ++ l1 ::
        (lowerDirs P vars0 i (.el k) (.el i k) tear (n + 1) B ++ l2 ::
          lowerDirs P vars0 i (.el k) (.el i k) tear (m + 1) C) := by
    rw [e1, lowerDirs_append, hA, lowerDirs, lowerDirs_append, hB, lowerDirs]
    simp only [Nat.zero_add]
    rw [show n + 1 + (m - n - 1) = m by omega, hl1, hl2]
    simp
  have t1 := (lowerDir_facts hl1).2.1
  have t2 := (lowerDir_facts hl2).2.1
  have hat : ∀ c, atNode st ev c (.el i k) = (st.lis.filter (fun l => decide (l.tgt = .el i k))).filter
      fun l => decide (l.type = ev.type ∧ l.capture = c) := by
    intro c
    rw [List.filter_filter]
    unfold atNode
    congr 1; funext a
    by_cases x : a.tgt = .el i k <;> by_cases y : a.type = ev.type <;> by_cases z : a.capture = c <;>
      simp [x, y, z]
  generalize hq : (fun l : Lis => decide (l.type = ev.type ∧ l.capture = l1.capture)) = q at hat
  have q1 : q l1 = true := by subst hq; simp [ht1]
  have q2 : q l2 = true := by subst hq; simp [ht2, hc]
  have hsplit : atNode st ev l1.capture l1.tgt =
      (lowerDirs P vars0 i (.el k) (.el i k) tear 0 A).filter q ++ l1 ::
        ((lowerDirs P vars0 i (.el k) (.el i k) tear (n + 1) B).filter q ++ l2 ::
          ((lowerDirs P vars0 i (.el k) (.el i k) tear (m + 1) C).filter q ++ us.filter q)) := by
    rw [t1, hat, hq, hus, hL]
    simp [List.filter_append, List.filter_cons_of_pos q1, List.filter_cons_of_pos q2]
  generalize (lowerDirs P vars0 i (.el k) (.el i k) tear 0 A).filter q = same at hsplit
  generalize (lowerDirs P vars0 i (.el k) (.el i k) tear (n + 1) B).filter q = mid at hsplit
  generalize ((lowerDirs P vars0 i (.el k) (.el i k) tear (m + 1) C).filter q ++ us.filter q) = later at hsplit
  obtain ⟨before, after, T, _⟩ := reach_turn hI.ids hp hsplit
  have hids := plan_ids P st ev hI.ids
  have T2 : Turn P st ev l2 before (same ++ l1 :: mid) later after := by
    refine ⟨by rw [T.plan]; simp, by rw [t2, hc, ← t1, hsplit]; simp, ?_, ?_⟩
    · intro l' hl'
      rw [t2, hc, ← t1]; exact T.other l' hl'
    · intro l' hl'
      have e : plan P st ev = (before ++ (same ++ l1 :: mid)) ++ l2 :: (later ++ after) := by
        rw [T.plan]; simp
      rw [e, List.pairwise_append, List.pairwise_cons] at hids
      rw [List.append_assoc, List.mem_append] at hl'
      rcases hl' with a | a
      · exact hids.2.2 l' a l2 (.head _)
      · exact (hids.2.1.1 l' a).symm
  refine ⟨before, same, mid, later, after, T, T2, fun hns => ⟨⟨hns.stop, ?_⟩, ?_⟩⟩
  · cases e : (turnSt P st ev before same).imm with
    | false => rfl
    | true =>
      have := hns.imm
      unfold turnSt at this e
      rw [← List.append_assoc, List.foldl_append, runs_imm P ev _ _ e] at this
      cases this
  · have hp2 : l2 ∈ plan P st ev := by rw [T2.plan]; simp
    obtain ⟨b', a', T', hx⟩ := reach_turn hI.ids hp2 T2.node
    -- the position of a listener in the plan is unique
    have huniq : b' = before ∧ a' = after := by
      have hd : (plan P st ev).Pairwise fun a b => a.id ≠ b.id := hids
      have e := T'.plan.symm.trans T2.plan
      have e' : (b' ++ (same ++ l1 :: mid)) ++ l2 :: (later ++ a') =
          (before ++ (same ++ l1 :: mid)) ++ l2 :: (later ++ after) := by simpa using e
      have n1 : ∀ x ∈ b' ++ (same ++ l1 :: mid), x ≠ l2 := by
        intro x hx e; refine T'.once x ?_ (by rw [e])
        simp only [List.mem_append] at hx ⊢; exact .inl (.inl hx)
      have n2 : ∀ x ∈ before ++ (same ++ l1 :: mid), x ≠ l2 := by
        intro x hx e; refine T2.once x ?_ (by rw [e])
        simp only [List.mem_append] at hx ⊢; exact .inl (.inl hx)
      have key : ∀ (a b c d : List Lis), (∀ x ∈ a, x ≠ l2) → (∀ x ∈ b, x ≠ l2) →
          a ++ l2 :: c = b ++ l2 :: d → a = b ∧ c = d := by
        intro a
        induction a with
        | nil =>
          intro b c d _ hb h
          cases b with
          | nil => simpa using h
          | cons y b => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                        exact (hb y (.head _) h.1.symm).elim
        | cons x a ih =>
          intro b c d ha hb h
          cases b with
          | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
                   exact (ha x (.head _) h.1).elim
          | cons y b =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨p, q⟩ := ih b c d (fun z hz => ha z (.tail _ hz)) (fun z hz => hb z (.tail _ hz)) h.2
            exact ⟨by rw [h.1, p], q⟩
      obtain ⟨p, q⟩ := key _ _ _ _ n1 n2 e'
      exact ⟨List.append_cancel_right p, List.append_cancel_left q⟩
    obtain ⟨rfl, rfl⟩ := huniq
    exact hx hns

/-- **legacy.on.binding-order**, the listeners: those of the `on:` directives and of the bindings of an element
    are added in the source order of the directives, whether or not the element has actions (`Dir.use`
    anywhere in `ds`), and before any listener that user code adds to the element. -/
theorem listeners_source_order {P : Prog} {st : St} (hr : Reach P st) {i k : Nat} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) :
    ∃ us, st.lis.filter (fun l => decide (l.tgt = .el i k)) =
        lowerDirs P vars0 i (.el k) (.el i k) tear 0 ds ++ us ∧ ∀ l ∈ us, ∃ n, l.id = .user n :=
  element_listeners (reach_inv hr) hh

/-- The listeners `ls` do not change the variable `x`. -/
def Keeps (P : Prog) (ev : Event) (x : Nat) (ls : List Lis) : Prop :=
  ∀ d, (ls.foldl (run P ev) d).st.vars x = d.st.vars x

theorem stmts_keep {P : Prog} {ev : Event} {l : Lis} {x : Nat} : ∀ (ss : List Stmt) (d : DSt),
    (∀ v, Stmt.set x v ∉ ss) → (ss.foldl (stmt P ev l) d).st.vars x = d.st.vars x
  | [], _, _ => rfl
  | s :: ss, d, h => by
    rw [List.foldl_cons, stmts_keep ss _ fun v hv => h v (.tail _ hv)]
    cases s with
    | set y v =>
      have : x ≠ y := fun e => h v (e ▸ .head _)
      simp [stmt, this]
    | _ => simp [stmt, prevent, DSt.out]

/-- Listeners of which no function assigns `x`, and that are no bindings of `x`, do not change it. -/
theorem keeps_of {P : Prog} {ev : Event} {x : Nat} (hf : ∀ u v, Stmt.set x v ∉ P.fns u) :
    ∀ ls : List Lis, (∀ l ∈ ls, ∀ y, l.body = .bind y → y ≠ x) → Keeps P ev x ls
  | [], _, _ => rfl
  | l :: ls, hb, d => by
    rw [List.foldl_cons, keeps_of hf ls (fun l hl => hb l (.tail _ hl))]
    have hfn : ∀ u d, (callFn P ev l u d).st.vars x = d.st.vars x := fun u d =>
      stmts_keep (P.fns u) _ (hf u)
    have hv : ∀ v d, (callVal P ev l v d).st.vars x = d.st.vars x := by
      intro v d; cases v <;> first | rfl | exact hfn _ d
    have ha : ∀ fr he (as : List Act) d, (as.foldl (act P ev l fr he) d).st.vars x = d.st.vars x := by
      intro fr he as
      induction as with
      | nil => intro d; rfl
      | cons a as ih =>
        intro d
        rw [List.foldl_cons, ih]
        cases a with
        | call => exact hv _ d
        | _ => rfl
    unfold run
    split
    · split
      · rfl
      · rw [ha]; split <;> rfl
    · rename_i y hy
      have : x ≠ y := (hb l (.head _) y hy).symm
      simp [this]
    · exact hfn _ d

/-- **legacy.on.binding-order**, an `on:` directive before a binding that listens for its type: the
    handler has its turn before the binding, and sees the old value of the bound variable; then the binding
    assigns the value of the property of the element. -/
theorem on_before_binding {P : Prog} {st : St} (hr : Reach P st) {i k n m : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} {x : Nat} (hd : ds[n]? = some (.on ty mods he))
    (hb : ds[m]? = some (.bind ty x)) (hnm : n < m) (hc : Modifier.capture ∉ mods) {ev : Event}
    (h1 : ev.type = ty) (h2 : ev.target = .el i k) :
    ∃ before same mid later after,
      Turn P st ev (onLis P vars0 (.dir i (.el k) n) t tear ty mods he) before same
        (mid ++ bindLis (.dir i (.el k) m) t tear ty x :: later) after ∧
      Turn P st ev (bindLis (.dir i (.el k) m) t tear ty x) before
        (same ++ onLis P vars0 (.dir i (.el k) n) t tear ty mods he :: mid) later after ∧
      (Keeps P ev x (before ++ same) → (turnSt P st ev before same).st.vars x = st.vars x) ∧
      ∀ d, (run P ev d (bindLis (.dir i (.el k) m) t tear ty x)).st.vars x = ev.prop (.el i k) := by
  have hadd := (on_added hr hh hd).1
  have := hostOf_el hh; subst this
  obtain ⟨inner, hp⟩ := element_path hh
  obtain ⟨before, same, mid, later, after, T1, T2, _⟩ := turn_order hr hh (ev := ev) hnm hd hb rfl rfl
    h1.symm h1.symm (by simp [hc]) (plan_mem.mpr ⟨hadd, h1.symm, by
      rw [h2, hp]; exact .head _, .inr (.inr h2.symm)⟩)
  exact ⟨before, same, mid, later, after, T1, T2, fun hk => hk (start st), fun d => by simp [run, bindLis]⟩

/-- **legacy.on.binding-order**, an `on:` directive after a binding that listens for its type: when the
    handler has its turn, the bound variable has the value of the property of the element (unless a listener between
    them assigned it). -/
theorem on_after_binding {P : Prog} {st : St} (hr : Reach P st) {i k n m : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} {x : Nat} (hd : ds[n]? = some (.on ty mods he))
    (hb : ds[m]? = some (.bind ty x)) (hnm : m < n) (hc : Modifier.capture ∉ mods) {ev : Event}
    (h1 : ev.type = ty) (h2 : ev.target = .el i k) :
    ∃ before same mid later after,
      Turn P st ev (onLis P vars0 (.dir i (.el k) n) t tear ty mods he) before
        (same ++ bindLis (.dir i (.el k) m) t tear ty x :: mid) later after ∧
      (Keeps P ev x mid →
        (turnSt P st ev before (same ++ bindLis (.dir i (.el k) m) t tear ty x :: mid)).st.vars x =
          ev.prop (.el i k)) := by
  have hadd : bindLis (.dir i (.el k) m) t tear ty x ∈ st.lis :=
    directive_listener (reach_inv hr) hh hb rfl
  have := hostOf_el hh; subst this
  obtain ⟨inner, hp⟩ := element_path hh
  obtain ⟨before, same, mid, later, after, _, T2, _⟩ := turn_order hr hh (ev := ev) hnm hb hd rfl rfl
    h1.symm h1.symm (by simp [hc]) (plan_mem.mpr ⟨hadd, h1.symm, by
      rw [h2, hp]; exact .head _, .inr (.inr h2.symm)⟩)
  refine ⟨before, same, mid, later, after, T2, fun hk => ?_⟩
  unfold turnSt
  rw [← List.append_assoc, List.foldl_append, List.foldl_cons, hk]
  simp [run, bindLis]

/-- **legacy.on.multiple.** Two `on:` directives of an element for the event type, of the same phase: both
    listeners exist (`listeners_source_order`), and when nothing keeps the event from the second one, both
    handlers are called, once each, and the call of the first one is made before the turn of the second.
    (Listeners of the capture phase are called before the others, legacy.on.modifier.capture.) -/
theorem on_multiple {P : Prog} {st : St} (hr : Reach P st) {i k n m : Nat} {vars0 : Nat → Val} {t : Tgt}
    {tear : Bool} {ds : List Dir} (hh : HostOf P st i (.el k) vars0 t tear ds) {ty : String}
    {mods1 mods2 : List Modifier} {he1 he2 : HE} (hd1 : ds[n]? = some (.on ty mods1 he1))
    (hd2 : ds[m]? = some (.on ty mods2 he2)) (hnm : n < m)
    (hc : Modifier.capture ∈ mods2 ↔ Modifier.capture ∈ mods1)
    (hm1 : Modifier.once ∉ mods1 ∧ Modifier.trusted ∉ mods1)
    (hm2 : Modifier.once ∉ mods2 ∧ Modifier.trusted ∉ mods2) {ev : Event}
    (h1 : ev.type = ty) (h2 : ev.target = .el i k) :
    ∃ before same mid later after,
      Turn P st ev (onLis P vars0 (.dir i (.el k) m) t tear ty mods2 he2) before
        (same ++ onLis P vars0 (.dir i (.el k) n) t tear ty mods1 he1 :: mid) later after ∧
      ∀ d1 d2, d1 = turnSt P st ev before same →
        d2 = turnSt P st ev before (same ++ onLis P vars0 (.dir i (.el k) n) t tear ty mods1 he1 :: mid) →
        NotStopped P st ev before
          (same ++ onLis P vars0 (.dir i (.el k) n) t tear ty mods1 he1 :: mid) →
        ∀ u1 u2, handlerValue P vars0 he1 d1.st.vars = .fn u1 → handlerValue P vars0 he2 d2.st.vars = .fn u2 →
          callsOf (.dir i (.el k) n) d2.st.log = callsOf (.dir i (.el k) n) st.log ++
            [.call (.dir i (.el k) n) u1 (.el i k) [.event] 2] ∧
          callsOf (.dir i (.el k) m) d2.st.log = callsOf (.dir i (.el k) m) st.log ∧
          callsOf (.dir i (.el k) n) (step P st (.fire ev)).log = callsOf (.dir i (.el k) n) st.log ++
            [.call (.dir i (.el k) n) u1 (.el i k) [.event] 2] ∧
          callsOf (.dir i (.el k) m) (step P st (.fire ev)).log = callsOf (.dir i (.el k) m) st.log ++
            [.call (.dir i (.el k) m) u2 (.el i k) [.event] 2] := by
  have hadd := (on_added hr hh hd1).1
  have := hostOf_el hh; subst this
  obtain ⟨inner, hp⟩ := element_path hh
  obtain ⟨before, same, mid, later, after, T1, T2, hx⟩ := turn_order hr hh (ev := ev)
    (l1 := onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1)
    (l2 := onLis P vars0 (.dir i (.el k) m) (.el i k) tear ty mods2 he2) hnm hd1 hd2 rfl rfl
    h1.symm h1.symm (by simp [onLis, hc]) (plan_mem.mpr ⟨hadd, h1.symm, by
      rw [h2, hp]; exact .head _, .inr (.inr h2.symm)⟩)
  refine ⟨before, same, mid, later, after, T2, ?_⟩
  rintro d1 d2 rfl rfl hns u1 u2 hu1 hu2
  obtain ⟨_, ran, hr1, hr2⟩ := hx hns
  obtain ⟨c1, c2⟩ := fire_calls T2 hr1 hr2
  -- the call of the first handler
  have a1 : Accepts mods1 ev (onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1)
      (turnSt P st ev before same) := ⟨fun h => (hm1.1 h).elim, fun _ => h2, fun h => (hm1.2 h).elim⟩
  have a2 : Accepts mods2 ev (onLis P vars0 (.dir i (.el k) m) (.el i k) tear ty mods2 he2)
      (turnSt P st ev before (same ++ onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1 :: mid)) :=
    ⟨fun h => (hm2.1 h).elim, fun _ => h2, fun h => (hm2.2 h).elim⟩
  obtain ⟨d1', hd1', e1⟩ := run_accepts P ev _ _ mods1 _ he1 rfl a1
  obtain ⟨d2', hd2', e2⟩ := run_accepts P ev _ _ mods2 _ he2 rfl a2
  have v1 : ((if P.fresh he1 = true then none else some (he1.eval vars0)) : Option Val).getD
      (he1.eval (turnSt P st ev before same).st.vars) = .fn u1 := by
    rw [← hu1]; unfold handlerValue; split <;> simp [*]
  have v2 : ((if P.fresh he2 = true then none else some (he2.eval vars0)) : Option Val).getD (he2.eval
      (turnSt P st ev before (same ++ onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1 ::
        mid)).st.vars) = .fn u2 := by
    rw [← hu2]; unfold handlerValue; split <;> simp [*]
  have o1 : ∀ l' ∈ before ++ same ++ (mid ++ onLis P vars0 (.dir i (.el k) m) (.el i k) tear ty mods2 he2 ::
      later) ++ after, l'.id ≠ .dir i (.el k) n := T1.once
  have f0 : callsOf (.dir i (.el k) n) (turnSt P st ev before same).st.log =
      callsOf (.dir i (.el k) n) st.log := by
    refine runs_other P ev _ _ (start st) fun x hx => o1 x ?_
    simp only [List.mem_append] at hx ⊢; exact .inl (.inl hx)
  have f1 : callsOf (.dir i (.el k) n) (turnSt P st ev before
      (same ++ onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1 :: mid)).st.log =
      callsOf (.dir i (.el k) n) st.log ++ [.call (.dir i (.el k) n) u1 (.el i k) [.event] 2] := by
    unfold turnSt
    rw [← List.append_assoc, List.foldl_append, List.foldl_cons,
      runs_other P ev _ mid _ fun x hx => o1 x (by simp [hx])]
    have := callVal_log P ev (onLis P vars0 (.dir i (.el k) n) (.el i k) tear ty mods1 he1) (.fn u1) d1'
    change callsOf (.dir i (.el k) n) (run P ev (turnSt P st ev before same) _).st.log = _
    rw [e1, v1]
    refine this.trans ?_
    rw [hd1'.log]
    change callsOf (.dir i (.el k) n) (turnSt P st ev before same).st.log ++ _ = _
    rw [f0]
    simp [callObs, phaseOf, onLis, h2]
  refine ⟨f1, c2, ?_, ?_⟩
  · have : callsOf (.dir i (.el k) n) (step P st (.fire ev)).log =
        callsOf (.dir i (.el k) n) (dispatch P st ev).st.log := by
      simp [step, DSt.out, callsOf, Obs.caller]
    rw [this, hr2, runs_other P ev _ ran _ fun x hx => o1 x (by
      have := hr1.subset hx
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with a | a <;> simp [a])]
    have hne : ∀ l' ∈ [onLis P vars0 (.dir i (.el k) m) (.el i k) tear ty mods2 he2],
        l'.id ≠ .dir i (.el k) n := fun l' hl' => o1 l' (by simp at hl' ⊢; simp [hl'])
    exact (runs_other P ev _ [_] _ hne).trans f1
  · refine c1.trans ?_
    rw [e2, v2]
    refine (callVal_log P ev _ (.fn u2) d2').trans ?_
    rw [hd2'.log, c2]
    simp [callObs, phaseOf, onLis, h2]

/-! ## The current value of the handler expression -/

/-- **legacy.on.handler-dynamic.** The function that a dispatch calls is the value of the handler expression for
    the values that the variables have when the handler is called, whatever they were when the element was
    created: a variable, a conditional expression, or an expression with a call. The exceptions are
    implementation-defined: an identifier of a variable that is not reactive (not state in runes mode, or
    of the module script in legacy mode), and an expression with a call that reads one
    (`Prog.fresh`, event.handler.reevaluated). -/
theorem handler_dynamic {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he)) (hf : P.fresh he = true)
    {ev : Event} (hv : Reaches P st ev t ty mods) :
    ∃ l before same later after, l.id = .dir i h n ∧ l.tgt = t ∧ Turn P st ev l before same later after ∧
      (NotStopped P st ev before same → Accepts mods ev l (turnSt P st ev before same) →
        callsOf (.dir i h n) (step P st (.fire ev)).log = callsOf (.dir i h n) st.log ++
          callObs ev l (he.eval (turnSt P st ev before same).st.vars)) := by
  obtain ⟨same, later, hn⟩ := atNode_split (on_added hr hh hd).1 hv.type.symm
  obtain ⟨before, after, ht, hx⟩ := on_called hr hh hd hv hn
  refine ⟨_, before, same, later, after, rfl, rfl, ht, fun hns ha => ?_⟩
  have := (hx hns).1 ha
  simpa [handlerValue, hf] using this

/-- **legacy.on.handler-dynamic**, a reassigned variable: after the program assigned the function `u` to `x`, the
    next dispatch calls `u` for `on:type={x}` (unless an earlier listener of the same dispatch assigns `x`),
    whatever happened before. -/
theorem handler_current {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {x : Nat} (hd : ds[n]? = some (.on ty mods (.var x)))
    (hf : P.fresh (.var x) = true) (u : Nat) {ev : Event}
    (hv : Reaches P (step P st (.assign x (.fn u))) ev t ty mods) :
    ∃ l before same later after, l.id = .dir i h n ∧
      Turn P (step P st (.assign x (.fn u))) ev l before same later after ∧
      (NotStopped P (step P st (.assign x (.fn u))) ev before same → Keeps P ev x (before ++ same) →
        Accepts mods ev l (turnSt P (step P st (.assign x (.fn u))) ev before same) →
        callsOf (.dir i h n) (steps P st [.assign x (.fn u), .fire ev]).log = callsOf (.dir i h n) st.log ++
          [.call (.dir i h n) u t [.event] (phaseOf ev l)]) := by
  have hr' : Reach P (step P st (.assign x (.fn u))) := reach_steps hr [.assign x (.fn u)]
  have hh' : HostOf P (step P st (.assign x (.fn u))) i h vars0 t tear ds := ⟨hh.ex⟩
  obtain ⟨l, before, same, later, after, h1, h2, ht, hx⟩ := handler_dynamic hr' hh' hd hf hv
  refine ⟨l, before, same, later, after, h1, ht, fun hns hk ha => ?_⟩
  have e := hx hns ha
  have hval : (HE.var x).eval (turnSt P (step P st (.assign x (.fn u))) ev before same).st.vars = .fn u := by
    simp only [HE.eval, turnSt, hk (start _)]
    simp [start, step]
  rw [hval] at e
  simp only [callObs, h1, h2] at e
  exact e

/-! ## Removal -/

/-- After the destruction of the effect that created it, a host whose listeners must be removed has none, and
    whatever happens afterwards its handlers are not called. -/
theorem removed {P : Prog} {st : St} (hr : Reach P st) {i : Nat} {h : Host} {vars0 : Nat → Val} {t : Tgt}
    {ds : List Dir} (hh : HostOf P st i h vars0 t true ds) (n : Nat) (ops : List Op) :
    (∀ l ∈ (steps P (step P st (.destroy i)) ops).lis, l.id ≠ .dir i h n) ∧
      callsOf (.dir i h n) (steps P (step P st (.destroy i)) ops).log = callsOf (.dir i h n) st.log := by
  have hI := reach_inv hr
  obtain ⟨u, m, h1, h2, h3⟩ := hh.ex
  have hi := (List.getElem?_eq_some_iff.mp h1).1
  refine absent_silent ops (st := step P st (.destroy i)) (by simp [step, hi]) ?_
  intro l hl e
  obtain ⟨a, b⟩ := List.mem_filter.mp hl
  obtain ⟨ins, u', c1, c2, c3, _⟩ := hI.dir_mem a e
  rw [h1] at c1; cases c1
  rw [h2] at c2; cases c2
  obtain ⟨h', t', tear', ds', n', d, d1, _, d3⟩ := mem_unit.mp c3
  obtain ⟨f1, _, f3⟩ := lowerDir_facts d3
  rw [e] at f1; cases f1
  rw [h3] at d1; cases d1
  rw [ofInst_iff.mpr ⟨h, n, e⟩] at b
  simp [stays, f3] at b

/-- **legacy.on.teardown-media.** The listeners that the `on:` directives of an `audio` or `video` element add
    are removed when the effect that created the element is destroyed; no event dispatched afterwards calls
    their handlers. Hypotheses: the element `k` of the unit of the live instance `i` is a media element. -/
theorem media_removed {P : Prog} {st : St} (hr : Reach P st) {i k : Nat} {ins : Inst} {u : Unt} {e : El}
    (h1 : st.insts[i]? = some ins) (hlive : ins.live = true) (h2 : P.units[ins.unit]? = some u)
    (h3 : u.els[k]? = some e) (hm : e.tag = "audio" ∨ e.tag = "video") (n : Nat) (ops : List Op) :
    (∀ l ∈ (steps P (step P st (.destroy i)) ops).lis, l.id ≠ .dir i (.el k) n) ∧
      callsOf (.dir i (.el k) n) (steps P (step P st (.destroy i)) ops).log =
        callsOf (.dir i (.el k) n) st.log := by
  obtain ⟨m, lv, v0⟩ := ins
  simp only at hlive h2; subst hlive
  have hh : HostOf P st i (.el k) v0 (.el i k) true e.dirs :=
    ⟨u, m, h1, h2, by rcases hm with hm | hm <;> simp [Unt.host, h3, isMedia, hm]⟩
  exact removed hr hh n ops

/-- **legacy.on.special-elements**, the target: an `on:` directive of the special element `s` of a live instance
    has one listener, on the window, the document or the body element. -/
theorem special_added {P : Prog} {st : St} (hr : Reach P st) {i j n : Nat} {ins : Inst} {u : Unt}
    {s : Special} {ds : List Dir} (h1 : st.insts[i]? = some ins) (hlive : ins.live = true)
    (h2 : P.units[ins.unit]? = some u) (h3 : u.specials[j]? = some (s, ds)) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he)) :
    HostOf P st i (.special j) ins.vars0 s.tgt true ds ∧
      onLis P ins.vars0 (.dir i (.special j) n) s.tgt true ty mods he ∈ st.lis ∧
      ∀ l ∈ st.lis, l.id = .dir i (.special j) n →
        l = onLis P ins.vars0 (.dir i (.special j) n) s.tgt true ty mods he := by
  obtain ⟨m, lv, v0⟩ := ins
  simp only at hlive h2; subst hlive
  have hh : HostOf P st i (.special j) v0 s.tgt true ds := ⟨u, m, h1, h2, by simp [Unt.host, h3]⟩
  exact ⟨hh, on_added hr hh hd⟩

/-- **legacy.on.special-elements**, the calls: a bubbling event of the type that is dispatched on an element of a
    live instance reaches the listener, as does an event dispatched on the target itself; the handler is called with
    the window, the document or the body element as this value (`on_called`). -/
theorem special_called {P : Prog} {st : St} (hr : Reach P st) {i j n : Nat} {vars0 : Nat → Val} {s : Special}
    {ds : List Dir} (hh : HostOf P st i (.special j) vars0 s.tgt true ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he)) {ev : Event} (h1 : ev.type = ty)
    (h2 : ev.target = s.tgt ∨ ev.bubbles = true ∧ ∃ i' k' v' t' tear' ds',
      HostOf P st i' (.el k') v' t' tear' ds' ∧ ev.target = .el i' k')
    (hm : Modifier.once ∉ mods ∧ Modifier.self ∉ mods ∧ Modifier.trusted ∉ mods) :
    ∃ l before same later after, l.id = .dir i (.special j) n ∧ Turn P st ev l before same later after ∧
      (NotStopped P st ev before same → ∀ u,
        handlerValue P vars0 he (turnSt P st ev before same).st.vars = .fn u →
        callsOf (.dir i (.special j) n) (step P st (.fire ev)).log =
          callsOf (.dir i (.special j) n) st.log ++
            [.call (.dir i (.special j) n) u s.tgt [.event] (phaseOf ev l)]) := by
  have hv : Reaches P st ev s.tgt ty mods := by
    refine ⟨h1, ?_, ?_⟩
    · rcases h2 with h2 | ⟨_, i', k', v', t', tear', ds', hx, h2⟩
      · rw [h2]; cases s <;> simp [Special.tgt, path]
      · obtain ⟨inner, hp⟩ := element_path hx
        rw [h2, hp]
        exact List.mem_append_right _ (by cases s <;> simp [Special.tgt, outer])
    · rcases h2 with h2 | ⟨h2, _⟩
      · exact .inr (.inr h2.symm)
      · exact .inr (.inl h2)
  obtain ⟨same, later, hn⟩ := atNode_split (on_added hr hh hd).1 h1.symm
  obtain ⟨before, after, ht, hx⟩ := on_called hr hh hd hv hn
  refine ⟨_, before, same, later, after, rfl, ht, fun hns u hu => ?_⟩
  have := (hx hns).1 ⟨fun h => (hm.1 h).elim, fun h => (hm.2.1 h).elim, fun h => (hm.2.2 h).elim⟩
  rw [this, hu]
  rfl

/-- **legacy.on.special-elements**, the removal: when the component is destroyed, the listener is removed, and no
    later event calls the handler. -/
theorem special_removed {P : Prog} {st : St} (hr : Reach P st) {i j : Nat} {ins : Inst} {u : Unt}
    {s : Special} {ds : List Dir} (h1 : st.insts[i]? = some ins) (hlive : ins.live = true)
    (h2 : P.units[ins.unit]? = some u) (h3 : u.specials[j]? = some (s, ds)) (n : Nat) (ops : List Op) :
    (∀ l ∈ (steps P (step P st (.destroy i)) ops).lis, l.id ≠ .dir i (.special j) n) ∧
      callsOf (.dir i (.special j) n) (steps P (step P st (.destroy i)) ops).log =
        callsOf (.dir i (.special j) n) st.log := by
  obtain ⟨m, lv, v0⟩ := ins
  simp only at hlive h2; subst hlive
  have hh : HostOf P st i (.special j) v0 s.tgt true ds := ⟨u, m, h1, h2, by simp [Unt.host, h3]⟩
  exact removed hr hh n ops

/-! ## The options -/

/-- **legacy.on.modifier.capture**, the option: the listener is one of the capture phase exactly when the
    modifiers contain `capture`. -/
theorem capture_option {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he)) :
    ∀ l ∈ st.lis, l.id = .dir i h n → (l.capture = true ↔ Modifier.capture ∈ mods) := by
  intro l hl e
  rw [(on_added hr hh hd).2 l hl e]
  simp [onLis]

/-- **legacy.on.modifier.capture**, the phase: a listener with `capture` is invoked for every event of its type
    whose path contains its target, also when the event does not bubble, and everything that is invoked before
    it is a capture listener of the same node or of a node outside it. So it precedes all listeners of the nodes
    inside its target and all listeners that are not capture listeners. -/
theorem capture_first {P : Prog} {st : St} {ev : Event} {l : Lis} (hl : l ∈ st.lis) (hc : l.capture = true)
    (h1 : l.type = ev.type) (h2 : l.tgt ∈ path P st ev.target) :
    l ∈ plan P st ev ∧ ∀ before same later after, Turn P st ev l before same later after →
      ∀ l' ∈ before ++ same, l'.capture = true ∧ Outside (path P st ev.target) l'.tgt l.tgt := by
  refine ⟨plan_mem.mpr ⟨hl, h1, h2, .inl hc⟩, ?_⟩
  intro before same later after ht l' hl'
  have := plan_capture P st ev
  rw [show plan P st ev = (before ++ same) ++ l :: (later ++ after) by rw [ht.plan]; simp,
    List.pairwise_append] at this
  exact this.2.2 l' hl' l (.head _) hc

/-- **legacy.on.modifier.capture**, without it: an event that does not bubble invokes the listener only at its
    target. -/
theorem not_capture_target {P : Prog} {st : St} {ev : Event} {l : Lis} (hc : l.capture = false)
    (hb : ev.bubbles = false) (hl : l ∈ plan P st ev) : l.tgt = ev.target := by
  obtain ⟨_, _, _, h⟩ := plan_mem.mp hl
  simpa [hc, hb] using h

/-- **legacy.on.modifier.passive**, the option: the listener is passive, for every type, target and user agent. -/
theorem passive_option {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he))
    (hp : Modifier.passive ∈ mods) :
    ∀ l ∈ st.lis, l.id = .dir i h n → l.passive = some true ∧ l.isPassive P = true := by
  intro l hl e
  rw [(on_added hr hh hd).2 l hl e]
  simp [onLis, passiveOf, Lis.isPassive, hp]

/-- **legacy.on.modifier.passive**: no `preventDefault()`, of a modifier or of the functions that it
    calls, has an effect in a passive listener that is not a binding. -/
theorem passive_no_effect (P : Prog) (ev : Event) (d : DSt) (l : Lis) (h : l.isPassive P = true) :
    (run P ev d l).canceled = d.canceled := by
  have hs : ∀ (ss : List Stmt) (d : DSt), (ss.foldl (stmt P ev l) d).canceled = d.canceled := by
    intro ss
    induction ss with
    | nil => intro d; rfl
    | cons s ss ih =>
      intro d; rw [List.foldl_cons, ih]; cases s <;> simp [stmt, prevent, DSt.out, h]
  have hv : ∀ v (d : DSt), (callVal P ev l v d).canceled = d.canceled := by
    intro v d; cases v <;> first | rfl | exact hs _ _
  have ha : ∀ fr he (as : List Act) (d : DSt), (as.foldl (act P ev l fr he) d).canceled = d.canceled := by
    intro fr he as
    induction as with
    | nil => intro d; rfl
    | cons a as ih =>
      intro d; rw [List.foldl_cons, ih]
      cases a with
      | call => exact hv _ d
      | _ => simp [act, prevent, h]
  unfold run
  split
  · split
    · rfl
    · rw [ha]; split <;> rfl
  · rfl
  · exact hs _ _

/-- **legacy.on.modifier.passive**, a whole dispatch: when the listeners that an event reaches are passive, its
    `defaultPrevented` is false afterwards, whatever their handlers do. -/
theorem passive_dispatch {P : Prog} {st : St} {ev : Event} (h : ∀ l ∈ plan P st ev, l.isPassive P = true) :
    (dispatch P st ev).canceled = false ∧ (step P st (.fire ev)).log.getLast? = some (.done false) := by
  have key : (dispatch P st ev).canceled = false := by
    obtain ⟨ran, h1, h2⟩ := nodes_some P ev (groups P st ev) (start st)
    have : ∀ (ls : List Lis) (d : DSt), (∀ l ∈ ls, l.isPassive P = true) →
        (ls.foldl (run P ev) d).canceled = d.canceled := by
      intro ls
      induction ls with
      | nil => intro d _; rfl
      | cons l ls ih =>
        intro d hd
        rw [List.foldl_cons, ih _ fun l hl => hd l (.tail _ hl), passive_no_effect P ev d l (hd l (.head _))]
    have e := this ran (start st) fun l hl => h l (h1.subset hl)
    unfold dispatch
    exact (congrArg DSt.canceled h2).trans e
  exact ⟨key, by simp [step, DSt.out, key]⟩

/-- **legacy.on.modifier.nonpassive**, the option: it is false, and the listener is not passive, also for the event
    types and targets for which the user agent defaults to passive listeners (`uaPassive` is arbitrary).
    The compiler rejects `passive` together with `nonpassive` on elements (legacy.on.early.passive). -/
theorem nonpassive_option {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he))
    (hn : Modifier.nonpassive ∈ mods) (hp : Modifier.passive ∉ mods) :
    ∀ l ∈ st.lis, l.id = .dir i h n → l.passive = some false ∧ l.isPassive P = false := by
  intro l hl e
  rw [(on_added hr hh hd).2 l hl e]
  simp [onLis, passiveOf, Lis.isPassive, hn, hp]

theorem stmts_canceled {P : Prog} {ev : Event} {l : Lis} : ∀ (ss : List Stmt) (d : DSt),
    d.canceled = true ∨ (Stmt.preventDefault ∈ ss ∧ ev.cancelable = true ∧ l.isPassive P = false) →
      (ss.foldl (stmt P ev l) d).canceled = true
  | [], d, h => by simpa using h
  | s :: ss, d, h => by
    refine stmts_canceled ss _ ?_
    rcases h with h | ⟨h, h2, h3⟩
    · left; cases s <;> simp [stmt, prevent, DSt.out, h]
    · rcases List.mem_cons.mp h with h | h
      · subst h; left; simp [stmt, prevent, h2, h3]
      · exact .inr ⟨h, h2, h3⟩

/-- **legacy.on.modifier.nonpassive**, the effect: `preventDefault()` in the handler cancels a cancelable
    event. -/
theorem nonpassive_prevents {P : Prog} {ev : Event} {d : DSt} {vars0 : Nat → Val} {id : Lid} {t : Tgt}
    {tear : Bool} {ty : String} {mods : List Modifier} {he : HE} {u : Nat} (hn : Modifier.nonpassive ∈ mods)
    (hp : Modifier.passive ∉ mods) (hc : ev.cancelable = true)
    (ha : Accepts mods ev (onLis P vars0 id t tear ty mods he) d)
    (hu : handlerValue P vars0 he d.st.vars = .fn u) (hs : Stmt.preventDefault ∈ P.fns u) :
    (run P ev d (onLis P vars0 id t tear ty mods he)).canceled = true := by
  obtain ⟨d', _, e⟩ := run_accepts P ev d _ mods _ he rfl ha
  have v : ((if P.fresh he = true then none else some (he.eval vars0)) : Option Val).getD
      (he.eval d.st.vars) = .fn u := by
    rw [← hu]; unfold handlerValue; split <;> simp [*]
  rw [e, v]
  exact stmts_canceled (P.fns u) _ (.inr ⟨hs, hc, by simp [Lis.isPassive, onLis, passiveOf, hn, hp]⟩)

/-- **legacy.on.modifier.trusted**, the rejection: with `trusted`, whatever the other modifiers and listeners
    do, an event whose `isTrusted` is false calls nothing, and it does not run the event methods of the other
    modifiers. -/
theorem trusted_only {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he))
    (hm : Modifier.trusted ∈ mods) {ev : Event} (hu : ev.trusted = false) :
    callsOf (.dir i h n) (step P st (.fire ev)).log = callsOf (.dir i h n) st.log ∧
      ∀ d, let d' := run P ev d (onLis P vars0 (.dir i h n) t tear ty mods he)
        d'.st.log = d.st.log ∧ d'.st.vars = d.st.vars ∧ d'.stop = d.stop ∧ d'.imm = d.imm ∧
          d'.canceled = d.canceled := by
  have hrej : ∀ d, ¬Accepts mods ev (onLis P vars0 (.dir i h n) t tear ty mods he) d := by
    intro d ha; rw [ha.trusted hm] at hu; cases hu
  refine ⟨?_, fun d => run_rejects P ev d _ mods _ he rfl (hrej d)⟩
  obtain ⟨ran, h1, h2⟩ := dispatch_grows P st ev
  have key : ∀ (ls : List Lis) (d : DSt), (∀ l ∈ ls, l ∈ st.lis) →
      callsOf (.dir i h n) (ls.foldl (run P ev) d).st.log = callsOf (.dir i h n) d.st.log := by
    intro ls
    induction ls with
    | nil => intro d _; rfl
    | cons l ls ih =>
      intro d hl
      rw [List.foldl_cons, ih _ fun x hx => hl x (.tail _ hx)]
      by_cases e : l.id = .dir i h n
      · rw [(on_added hr hh hd).2 l (hl l (.head _)) e]
        rw [(run_rejects P ev d _ mods _ he rfl (hrej d)).1]
      · exact runs_other P ev _ [l] d (by simpa using e)
  have := key ran (start st) h1
  rw [← h2] at this
  simp only [step, DSt.out]
  rw [callsOf_append, this]
  simp [callsOf, Obs.caller, start]

/-- **legacy.on.modifier.trusted**, the acceptance: a trusted event that reaches the listener and that `once` and
    `self` accept calls the handler. -/
theorem trusted_accepts {P : Prog} {st : St} (hr : Reach P st) {i n : Nat} {h : Host} {vars0 : Nat → Val}
    {t : Tgt} {tear : Bool} {ds : List Dir} (hh : HostOf P st i h vars0 t tear ds) {ty : String}
    {mods : List Modifier} {he : HE} (hd : ds[n]? = some (.on ty mods he)) {ev : Event}
    (hv : Reaches P st ev t ty mods) (htr : ev.trusted = true) (hs : Modifier.self ∈ mods → ev.target = t) :
    ∃ l before same later after, l.id = .dir i h n ∧ Turn P st ev l before same later after ∧
      (NotStopped P st ev before same →
        (Modifier.once ∈ mods → .dir i h n ∉ (turnSt P st ev before same).st.used) → ∀ u,
        handlerValue P vars0 he (turnSt P st ev before same).st.vars = .fn u →
        callsOf (.dir i h n) (step P st (.fire ev)).log = callsOf (.dir i h n) st.log ++
          [.call (.dir i h n) u t [.event] (phaseOf ev l)]) := by
  obtain ⟨same, later, hn⟩ := atNode_split (on_added hr hh hd).1 hv.type.symm
  obtain ⟨before, after, ht, hx⟩ := on_called hr hh hd hv hn
  refine ⟨_, before, same, later, after, rfl, ht, fun hns ho u hu => ?_⟩
  rw [(hx hns).1 ⟨ho, hs, fun _ => htr⟩, hu]
  rfl

/-! ## Programs with the same behavior -/

theorem lowerDirs_congr {P P' : Prog} {vars : Nat → Val} {i : Nat} {h : Host} {t : Tgt} {tear : Bool}
    (f : Dir → Dir) : ∀ (ds : List Dir) (n : Nat),
    (∀ d ∈ ds, ∀ id, lowerDir P' vars id t tear (f d) = lowerDir P vars id t tear d) →
    lowerDirs P' vars i h t tear n (ds.map f) = lowerDirs P vars i h t tear n ds
  | [], _, _ => rfl
  | d :: ds, n, hd => by
    rw [List.map_cons, lowerDirs, lowerDirs, hd d (.head _),
      lowerDirs_congr f ds (n + 1) fun x hx => hd x (.tail _ hx)]

/-- Changes the directives of a unit. -/
def Unt.mapDirs (f : Dir → Dir) (u : Unt) : Unt :=
  ⟨u.specials.map fun p => (p.1, p.2.map f), u.els.map fun e => { e with dirs := e.dirs.map f }⟩

/-- The directives of a unit. -/
def Unt.dirs (u : Unt) : List Dir := u.specials.flatMap (·.2) ++ u.els.flatMap (·.dirs)

theorem unit_congr {P P' : Prog} {vars : Nat → Val} (f : Dir → Dir) (hu : ∀ d, f d = .use ↔ d = .use)
    (i : Nat) (u : Unt) (hd : ∀ d ∈ u.dirs, ∀ id t tear,
      lowerDir P' vars id t tear (f d) = lowerDir P vars id t tear d) :
    (u.mapDirs f).lis P' vars i = u.lis P vars i := by
  have h1 : ∀ (ss : List (Special × List Dir)) (j : Nat), (∀ p ∈ ss, ∀ d ∈ p.2, d ∈ u.dirs) →
      specialsLis P' vars i j (ss.map fun p => (p.1, p.2.map f)) = specialsLis P vars i j ss := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons p ss ih =>
      intro j hp
      rw [List.map_cons, specialsLis, specialsLis, ih _ fun q hq => hp q (.tail _ hq),
        lowerDirs_congr f p.2 0 fun d hd' id => hd d (hp p (.head _) d hd') id _ _]
  have huse : ∀ ds : List Dir, (ds.map f).contains .use = ds.contains .use := by
    intro ds
    rw [Bool.eq_iff_iff]
    simp [List.mem_map, hu]
  have h2 : ∀ (late : Bool) (es : List El) (j : Nat), (∀ e ∈ es, ∀ d ∈ e.dirs, d ∈ u.dirs) →
      elsLis P' vars i late j (es.map fun e => { e with dirs := e.dirs.map f }) =
        elsLis P vars i late j es := by
    intro late es
    induction es with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j he
      rw [List.map_cons, elsLis, elsLis, ih _ fun q hq => he q (.tail _ hq)]
      have hq : El.hasUse { e with dirs := e.dirs.map f } = e.hasUse := huse e.dirs
      rw [hq, lowerDirs_congr f e.dirs 0 fun d hd' id => hd d (he e (.head _) d hd') id _ _]
  simp only [Unt.lis, Unt.mapDirs]
  rw [h1 _ _ fun p hp d hd' => ?_, h2 _ _ _ fun e he d hd' => ?_, h2 _ _ _ fun e he d hd' => ?_]
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hd'⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hd'⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hd'⟩)

theorem chain_congr (g : El → El) (hg : ∀ e, (g e).parent = e.parent) (els : List El) (i : Nat) :
    ∀ fuel k, chain (els.map g) i fuel k = chain els i fuel k
  | 0, _ => rfl
  | fuel + 1, k => by
    have : ((els.map g)[k]?).bind (·.parent) = (els[k]?).bind (·.parent) := by
      rw [List.getElem?_map]; cases els[k]? <;> simp [hg]
    rw [chain, chain, this]
    congr 1
    split
    · rw [chain_congr g hg els i fuel]
    · rfl

/-- Two programs that differ in their mode and their directives only, where each directive of the one adds the
    listener of the corresponding directive of the other, make the same steps. -/
theorem steps_congr (P : Prog) (b : Bool) (f : Dir → Dir) (hu : ∀ d, f d = .use ↔ d = .use)
    (hd : ∀ u ∈ P.units, ∀ d ∈ u.dirs, ∀ vars id t tear,
      lowerDir { P with runes := b, units := P.units.map (Unt.mapDirs f) } vars id t tear (f d) =
        lowerDir P vars id t tear d) :
    ∀ (ops : List Op) (st : St),
      steps { P with runes := b, units := P.units.map (Unt.mapDirs f) } st ops = steps P st ops
  | [], _ => rfl
  | o :: ops, st => by
    have key : step { P with runes := b, units := P.units.map (Unt.mapDirs f) } st o = step P st o := by
      cases o with
      | create n =>
        simp only [step, List.getElem?_map]
        cases hn : P.units[n]? with
        | none => rfl
        | some u =>
          simp only [Option.map_some]
          rw [unit_congr f hu _ u fun d h id t tear => hd u (List.mem_of_getElem? hn) d h _ id t tear]
      | fire ev =>
        have hp : ∀ t, path { P with runes := b, units := P.units.map (Unt.mapDirs f) } st t = path P st t := by
          intro t
          cases t with
          | el i k =>
            simp only [path, List.getElem?_map]
            cases st.insts[i]? with
            | none => rfl
            | some ins =>
              simp only
              cases P.units[ins.unit]? with
              | none => rfl
              | some u =>
                simp only [Option.map_some, Unt.mapDirs, List.length_map]
                rw [chain_congr (fun e => { e with dirs := e.dirs.map f }) fun _ => rfl]
          | _ => rfl
        have hg : groups { P with runes := b, units := P.units.map (Unt.mapDirs f) } st ev = groups P st ev := by
          simp only [groups, bubbleNodes, hp]
        have hq : dispatch { P with runes := b, units := P.units.map (Unt.mapDirs f) } st ev =
            dispatch P st ev := by
          simp only [dispatch, hg]
          rfl
        simp only [step, hq]
      | _ => rfl
    rw [steps, steps, List.foldl_cons, List.foldl_cons, key]
    exact steps_congr P b f hu hd ops _

/-- Changes the modifiers of an `on:` directive. -/
def Dir.mapMods (f : List Modifier → List Modifier) : Dir → Dir
  | .on ty mods h => .on ty (f mods) h
  | d => d

/-- The listener of an `on:` directive depends only on which modifiers the directive has. -/
theorem lowerDir_mods (P : Prog) (vars : Nat → Val) (id : Lid) (t : Tgt) (tear : Bool)
    (f : List Modifier → List Modifier) (hf : ∀ ms m, m ∈ f ms ↔ m ∈ ms) (d : Dir) :
    lowerDir P vars id t tear (d.mapMods f) = lowerDir P vars id t tear d := by
  cases d with
  | on ty mods h =>
    have hd : ∀ m, decide (m ∈ f mods) = decide (m ∈ mods) := fun m => by
      simp only [decide_eq_decide]; exact hf mods m
    have hi : innerHandler (f mods) = innerHandler mods := by simp only [innerHandler, hd]
    simp only [Dir.mapMods, lowerDir, passiveOf, hd, hi]
  | _ => rfl

/-- **legacy.on.modifier.duplicate** (and legacy.on.modifier.order). A program in which the modifiers of every
    `on:` directive are replaced by a list with the same members, repeated and in any order, gives the same
    execution for every sequence of operations: the same calls, the same listeners with the same options, the
    same variables. -/
theorem duplicate_same (P : Prog) (f : List Modifier → List Modifier) (hf : ∀ ms m, m ∈ f ms ↔ m ∈ ms)
    (st : St) (ops : List Op) :
    steps { P with units := P.units.map (Unt.mapDirs (Dir.mapMods f)) } st ops = steps P st ops :=
  steps_congr P P.runes (Dir.mapMods f) (fun d => by cases d <;> simp [Dir.mapMods])
    (fun _ _ d _ vars id t tear => lowerDir_mods P vars id t tear f hf d) ops st

/-- **legacy.on.modifier.duplicate**: giving each modifier once is enough. -/
theorem duplicate_once (P : Prog) (st : St) (ops : List Op) :
    steps { P with units := P.units.map (Unt.mapDirs (Dir.mapMods List.eraseDups)) } st ops =
      steps P st ops :=
  duplicate_same P List.eraseDups (fun _ _ => List.mem_eraseDups) st ops

theorem mapDirs_id (us : List Unt) : us.map (Unt.mapDirs id) = us := by
  have : Unt.mapDirs id = id := by funext u; simp [Unt.mapDirs]
  rw [this, List.map_id]

/-- **legacy.on.runes-mode.** A program gives the same execution in runes mode and in legacy mode, for every
    sequence of operations: the listeners of the `on:` directives, their targets, order and options, and the
    calls. The hypothesis excludes the only expressions whose evaluation the mode changes, those that depend on
    variables that are not reactive in one of the modes, for an implementation that reads them once
    (`HE.steady`; event.handler.reevaluated, sec-annex-e-legacy). Component elements and forwarding directives:
    `Component.run_spec`. -/
theorem runes_same (P : Prog)
    (hs : ∀ u ∈ P.units, ∀ ty mods he, Dir.on ty mods he ∈ u.dirs → P.impl.rereads = true ∨
      he.steady P.isState P.inModule = true) (b : Bool) (st : St) (ops : List Op) :
    steps { P with runes := b } st ops = steps P st ops := by
  have h := steps_congr P b id (fun _ => Iff.rfl) (fun u hu d hd vars i t tear => by
    cases d with
    | on ty mods he =>
      have hf : ∀ b', ({ P with runes := b' } : Prog).fresh he = true := by
        intro b'
        rcases hs u hu ty mods he hd with h | h
        · simp [Prog.fresh, freshIn, h]
        · exact freshIn_steady h _ _
      have h1 : ({ P with runes := b, units := P.units.map (Unt.mapDirs id) } : Prog).fresh he = true := hf b
      have h2 : P.fresh he = true := hf P.runes
      simp only [id, lowerDir, h1, h2]
    | _ => rfl) ops st
  rwa [mapDirs_id] at h

end SvelteLegacy.Pkg91AnnexBLegacy09
