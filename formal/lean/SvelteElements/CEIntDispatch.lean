/-
  Annex D.12 (SvelteElements), area "ce-int": DOM events through several nested custom element hosts
  and their ancestors, with `stopPropagation()` and `stopImmediatePropagation()`
  (ce.event.dom-listener, ce.event.dispatcher-not-dom, sec-annex-d-elements-ce-int).

  [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) is an external standard; it
  is transcribed, not derived. `dispatchS` is its capturing and bubbling passes over any event
  path, for any type of node, with the stop propagation and stop immediate propagation flags
  ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.11,
  [DOM invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke) step 2): a listener is a
  number, and what it does with the event is `act` (nothing, `stopPropagation()` or
  `stopImmediatePropagation()`). Without stopping listeners it is `dispatchDOM` of `ExtDom.lean`
  (`dispatchS_none_eq`).

  `nestPath` is the event path of an event dispatched inside the innermost of several nested
  shadow trees: each tree has nodes (its ancestors of the next host, its root among them), and
  every host is a shadow-adjusted target of a composed event. The theorems:

  * `dispatchS_prefix`, `dispatchS_imm`, `dispatchS_stop`: a stopping listener only removes later
    calls; after `stopImmediatePropagation()` nothing is called; after `stopPropagation()` only
    the other listeners of the same node in the same pass are;
  * `nested_host_called`: without stopping listeners, a composed event calls the listeners of
    every host of the chain once each, capture listeners first, whether it bubbles or not;
    `nested_not_composed`: an event that is not composed reaches no host;
  * `drun_dom`, `doc_dom_host`: in a document of composed hosts (`CEIntDoc.lean`), the listeners of
    each host node are those that DOM keeps for the operations of that element alone, whatever
    the operations on the other elements;

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ce-int).
-/
import SvelteElements.CEIntDoc
import SvelteElements.ExtDom

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SvelteElements.CE.CEInt

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## Dispatch with stop flags -/

/-- What a listener does with the event when it is called (DOM): nothing, `stopPropagation()`
    (sets the stop propagation flag), or `stopImmediatePropagation()` (sets both flags). -/
inductive Act where
  | none
  | stop
  | imm
deriving DecidableEq, Repr

/-- A struct of an event path over nodes of type `N`: the node and whether its shadow-adjusted
    target is non-null ([DOM](https://dom.spec.whatwg.org/#concept-event-path-append)). -/
structure GS (N : Type) where
  node : N
  atTarget : Bool
deriving DecidableEq, Repr

section
variable {N : Type} [DecidableEq N]

/-- The listeners of node `n` for type `t` and the pass `c` (true: capturing), in order
    ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    steps 2.3 and 2.4). -/
def lsG (L : N → List (String × Nat × Bool)) (n : N) (t : String) (c : Bool) : List Nat :=
  ((L n).filter fun x => x.1 == t && x.2.2 == c).map (·.2.1)

/-- The struct invocations of a dispatch, in order ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)
    steps 5.13 and 5.14): the capturing pass over the path from its last struct, then the bubbling
    pass from its first one, skipping the structs that are not shadow-adjusted targets when the
    event does not bubble. -/
def invocations (bubbles : Bool) (path : List (GS N)) : List (N × Bool) :=
  path.reverse.map (fun s => (s.node, true)) ++
    (path.filter fun s => s.atTarget || bubbles).map (fun s => (s.node, false))

/-- Inner invoke of the listeners `ls` of node `n`: each is called in order; after a listener
    that calls `stopImmediatePropagation()` the others are not
    ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    step 2.11). Returns the calls and the stop propagation flag. -/
def invokeS (act : Nat → Act) (n : N) : List Nat → Bool → List (N × Nat) × Bool
  | [], sp => ([], sp)
  | l :: ls, sp =>
    match act l with
    | .imm => ([(n, l)], true)
    | .stop => let r := invokeS act n ls true; ((n, l) :: r.1, r.2)
    | .none => let r := invokeS act n ls sp; ((n, l) :: r.1, r.2)

/-- The struct invocations with the stop propagation flag: a struct is not invoked once the
    flag is set ([DOM invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke)
    step 2). -/
def goS (L : N → List (String × Nat × Bool)) (act : Nat → Act) (t : String) :
    Bool → List (N × Bool) → List (N × Nat)
  | _, [] => []
  | true, _ :: _ => []
  | false, (n, c) :: rest =>
    let r := invokeS act n (lsG L n t c) false
    r.1 ++ goS L act t r.2 rest

/-- The listeners a DOM event of type `t` calls, in order, with the stop flags (DOM dispatch). -/
def dispatchS (L : N → List (String × Nat × Bool)) (act : Nat → Act) (t : String) (bubbles : Bool)
    (path : List (GS N)) : List (N × Nat) :=
  goS L act t false (invocations bubbles path)

/-- The listeners a DOM event calls when no listener stops it. -/
def fullS (L : N → List (String × Nat × Bool)) (t : String) (bubbles : Bool) (path : List (GS N)) :
    List (N × Nat) :=
  (invocations bubbles path).flatMap fun p => (lsG L p.1 t p.2).map fun l => (p.1, l)

theorem invokeS_none (act : Nat → Act) (hact : ∀ l, act l = .none) (n : N) :
    ∀ (ls : List Nat), invokeS act n ls false = (ls.map fun l => (n, l), false)
  | [] => rfl
  | l :: ls => by simp [invokeS, hact l, invokeS_none act hact n ls]

theorem dispatchS_none (L : N → List (String × Nat × Bool)) (act : Nat → Act)
    (hact : ∀ l, act l = .none) (t : String) (bubbles : Bool) (path : List (GS N)) :
    dispatchS L act t bubbles path = fullS L t bubbles path := by
  unfold dispatchS fullS
  generalize invocations bubbles path = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n, c⟩ := p
    simp only [goS, invokeS_none act hact, List.flatMap_cons, ih]

theorem invokeS_prefix (act : Nat → Act) (n : N) :
    ∀ (ls : List Nat) (sp : Bool), (invokeS act n ls sp).1 <+: ls.map fun l => (n, l)
  | [], _ => List.prefix_refl _
  | l :: ls, sp => by
    unfold invokeS
    cases act l with
    | imm => simp
    | stop => simpa using invokeS_prefix act n ls true
    | none => simpa using invokeS_prefix act n ls sp

theorem invokeS_full (act : Nat → Act) (n : N) :
    ∀ (ls : List Nat) (sp : Bool), (invokeS act n ls sp).2 = false →
      (invokeS act n ls sp).1 = ls.map fun l => (n, l)
  | [], _, _ => rfl
  | l :: ls, sp, h => by
    unfold invokeS at h ⊢
    cases hl : act l with
    | imm => rw [hl] at h; simp at h
    | stop => rw [hl] at h; simp only at h ⊢; rw [invokeS_full act n ls true h]; simp
    | none => rw [hl] at h; simp only at h ⊢; rw [invokeS_full act n ls sp h]; simp

/-- A stopping listener only removes calls: the calls of a dispatch are a prefix of those of the
    dispatch in which no listener stops the event (DOM dispatch). -/
theorem dispatchS_prefix (L : N → List (String × Nat × Bool)) (act : Nat → Act) (t : String)
    (bubbles : Bool) (path : List (GS N)) :
    dispatchS L act t bubbles path <+: fullS L t bubbles path := by
  unfold dispatchS fullS
  generalize invocations bubbles path = ps
  suffices ∀ b, goS L act t b ps <+: ps.flatMap fun p => (lsG L p.1 t p.2).map fun l => (p.1, l) from
    this false
  induction ps with
  | nil => intro b; cases b <;> exact List.prefix_refl _
  | cons p ps ih =>
    intro b
    obtain ⟨n, c⟩ := p
    cases b with
    | true => exact List.nil_prefix
    | false =>
      simp only [goS, List.flatMap_cons]
      cases h2 : (invokeS act n (lsG L n t c) false).2 with
      | false =>
        rw [invokeS_full act n _ false h2]
        exact (List.prefix_append_right_inj _).mpr (ih false)
      | true =>
        have hp := invokeS_prefix act n (lsG L n t c) false
        cases ps with
        | nil => simpa [goS] using hp
        | cons q qs =>
          simp only [goS, List.append_nil]
          exact hp.trans (List.prefix_append _ _)

theorem invokeS_imm (act : Nat → Act) (n : N) :
    ∀ (ls : List Nat) (sp : Bool) (A B : List (N × Nat)) (m : N) (l : Nat),
      (invokeS act n ls sp).1 = A ++ (m, l) :: B → act l = .imm → B = [] ∧ (invokeS act n ls sp).2 = true
  | [], _, A, B, m, l, h, _ => by simp [invokeS] at h
  | l' :: ls, sp, A, B, m, l, h, hl => by
    unfold invokeS at h ⊢
    cases hl' : act l' with
    | imm =>
      rw [hl'] at h
      simp only at h ⊢
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at h; exact ⟨h.2.symm, trivial⟩
      · simp at h
    | stop =>
      rw [hl'] at h
      simp only at h ⊢
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, rfl⟩, _⟩ := h; rw [hl'] at hl; cases hl
      · simp only [List.cons_append, List.cons.injEq] at h
        exact invokeS_imm act n ls true A B m l h.2 hl
    | none =>
      rw [hl'] at h
      simp only at h ⊢
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, rfl⟩, _⟩ := h; rw [hl'] at hl; cases hl
      · simp only [List.cons_append, List.cons.injEq] at h
        exact invokeS_imm act n ls sp A B m l h.2 hl

theorem invokeS_stop (act : Nat → Act) (n : N) :
    ∀ (ls : List Nat) (sp : Bool) (A B : List (N × Nat)) (m : N) (l : Nat),
      (invokeS act n ls sp).1 = A ++ (m, l) :: B → act l = .stop → (invokeS act n ls sp).2 = true
  | [], _, A, B, m, l, h, _ => by simp [invokeS] at h
  | l' :: ls, sp, A, B, m, l, h, hl => by
    have keep : ∀ ls sp, sp = true → (invokeS act n ls sp).2 = true := by
      intro ls; induction ls with
      | nil => intro sp h; simp [invokeS, h]
      | cons x xs ih =>
        intro sp h
        unfold invokeS
        cases act x with
        | imm => rfl
        | stop => exact ih true rfl
        | none => exact ih sp h
    unfold invokeS at h ⊢
    cases hl' : act l' with
    | imm => rfl
    | stop => exact keep ls true rfl
    | none =>
      rw [hl'] at h
      simp only at h ⊢
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, rfl⟩, _⟩ := h; rw [hl'] at hl; cases hl
      · simp only [List.cons_append, List.cons.injEq] at h
        exact invokeS_stop act n ls sp A B m l h.2 hl

theorem invokeS_node (act : Nat → Act) (n : N) :
    ∀ (ls : List Nat) (sp : Bool), ∀ x ∈ (invokeS act n ls sp).1, x.1 = n := by
  intro ls sp x hx
  have := (invokeS_prefix act n ls sp).subset hx
  simp only [List.mem_map] at this
  obtain ⟨_, _, rfl⟩ := this; rfl

/-- `stopImmediatePropagation()` (DOM inner invoke step 2.11 and invoke step 2): no listener is
    called after a listener that calls it, on any node. -/
theorem dispatchS_imm (L : N → List (String × Nat × Bool)) (act : Nat → Act) (t : String)
    (bubbles : Bool) (path : List (GS N)) (A B : List (N × Nat)) (m : N) (l : Nat)
    (h : dispatchS L act t bubbles path = A ++ (m, l) :: B) (hl : act l = .imm) : B = [] := by
  unfold dispatchS at h
  generalize invocations bubbles path = ps at h
  suffices ∀ (b : Bool) (A : List (N × Nat)), goS L act t b ps = A ++ (m, l) :: B → B = [] from
    this false A h
  clear h
  induction ps with
  | nil => intro b A h; cases b <;> simp [goS] at h
  | cons p ps ih =>
    intro b A h
    obtain ⟨n, c⟩ := p
    cases b with
    | true => simp [goS] at h
    | false =>
      simp only [goS] at h
      rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · exact ih _ a' h2
      · -- the call is in this invocation
        rcases c' with _ | ⟨x, c'⟩
        · simp only [List.nil_append, List.append_nil] at h1 h2
          exact ih _ [] (by simpa using h2.symm)
        · simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hB, hsp⟩ := invokeS_imm act n _ false A c' m l h1 hl
          subst hB
          rw [hsp]
          cases ps <;> simp [goS]

/-- `stopPropagation()` (DOM invoke step 2): after a listener that calls it, only the other
    listeners of the same node in the same pass are called; no listener of another node, and none
    of the same node in the other pass. -/
theorem dispatchS_stop (L : N → List (String × Nat × Bool)) (act : Nat → Act) (t : String)
    (bubbles : Bool) (path : List (GS N)) (A B : List (N × Nat)) (m : N) (l : Nat)
    (h : dispatchS L act t bubbles path = A ++ (m, l) :: B) (hl : act l = .stop) :
    ∀ x ∈ B, x.1 = m := by
  unfold dispatchS at h
  generalize invocations bubbles path = ps at h
  suffices ∀ (b : Bool) (A : List (N × Nat)), goS L act t b ps = A ++ (m, l) :: B →
      ∀ x ∈ B, x.1 = m from this false A h
  clear h
  induction ps with
  | nil => intro b A h; cases b <;> simp [goS] at h
  | cons p ps ih =>
    intro b A h
    obtain ⟨n, c⟩ := p
    cases b with
    | true => simp [goS] at h
    | false =>
      simp only [goS] at h
      rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · exact ih _ a' h2
      · rcases c' with _ | ⟨x, c'⟩
        · simp only [List.nil_append, List.append_nil] at h1 h2
          exact ih _ [] (by simpa using h2.symm)
        · simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have hsp := invokeS_stop act n _ false A c' m l h1 hl
          have hm : m = n := by
            have := invokeS_node act n (lsG L n t c) false (m, l) (by rw [h1]; simp)
            exact this
          subst hm
          rw [hsp]
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact invokeS_node act m (lsG L m t c) false y (by rw [h1]; simp [hy])
          · cases ps <;> simp [goS] at hy

end

/-- Without stopping listeners, `dispatchS` over the event path of `ExtDom.lean` is `dispatchDOM`. -/
theorem dispatchS_none_eq (L : DNode → List (String × Nat × Bool)) (act : Nat → Act)
    (hact : ∀ l, act l = .none) (t : String) (bubbles : Bool) (path : List PStruct) :
    dispatchS L act t bubbles (path.map fun s => ⟨s.node, s.atTarget⟩) =
      dispatchDOM L t bubbles path := by
  rw [dispatchS_none L act hact]
  unfold fullS invocations dispatchDOM invokeAt lsG
  simp only [List.map_reverse, List.map_map, List.flatMap_append, List.filter_map]
  congr 1
  · rw [← List.map_reverse, List.flatMap_map]
    simp [Function.comp_def]
  · simp [List.flatMap_map, Function.comp_def]

/-! ## Nested hosts -/

/-- A node of an event path through nested shadow trees (sec-annex-d-elements-ce-int): node `k` of
    tree `lvl` (the document is tree 0, the shadow tree of host `j` is tree `j`; a tree's root is
    one of its nodes), the host `j` (an element of tree `j - 1`), or the target. -/
inductive NNode where
  | anc (lvl k : Nat)
  | host (j : Nat)
  | tgt
deriving DecidableEq, Repr

/-- The structs of the nodes `ks` of tree `lvl`, innermost first (`ks` from the outermost). -/
def treeUp (lvl : Nat) (ks : List Nat) : List (GS NNode) := ks.reverse.map fun k => ⟨.anc lvl k, false⟩

/-- The rest of a composed event path above the innermost tree: for the trees outside it,
    innermost first (`ts`), each host as a shadow-adjusted target, then the nodes of the tree that
    contains it ([DOM get the parent](https://dom.spec.whatwg.org/#get-the-parent) of a shadow
    root is its host for a composed event). -/
def outPath : List (List Nat) → List (GS NNode)
  | [] => []
  | ks :: ts => ⟨.host (ts.length + 1), true⟩ :: treeUp ts.length ks ++ outPath ts

/-- The event path of an event dispatched on the target in the innermost of the nested trees:
    the target and the nodes `inner` of its tree (innermost tree number `ts.length`), then, for a
    composed event, `outPath ts`. -/
def nestPath (ts : List (List Nat)) (inner : List Nat) (composed : Bool) : List (GS NNode) :=
  ⟨.tgt, true⟩ :: treeUp ts.length inner ++ (if composed then outPath ts else [])

theorem treeUp_nohost (lvl : Nat) (ks : List Nat) (j : Nat) :
    (treeUp lvl ks).filter (fun s => s.node = .host j) = [] := by
  simp [treeUp, List.filter_map, Function.comp_def]

theorem outPath_host : ∀ (ts : List (List Nat)) (j : Nat), 1 ≤ j → j ≤ ts.length →
    (outPath ts).filter (fun s => s.node = .host j) = [⟨.host j, true⟩]
  | [], j, h1, h2 => by simp at h2; omega
  | ks :: ts, j, h1, h2 => by
    simp only [outPath, List.filter_cons, List.filter_append, treeUp_nohost, List.nil_append]
    by_cases hj : j = ts.length + 1
    · subst hj
      have : (outPath ts).filter (fun s => s.node = .host (ts.length + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs e
        have : ∀ (ts : List (List Nat)) (s : GS NNode), s ∈ outPath ts → ∀ j, s.node = .host j →
            j ≤ ts.length := by
          intro ts; induction ts with
          | nil => intro s hs; simp [outPath] at hs
          | cons a ts ih =>
            intro s hs j e
            have hs : s = ⟨.host (ts.length + 1), true⟩ ∨ s ∈ treeUp ts.length a ∨ s ∈ outPath ts := by
              simpa [outPath, or_assoc] using hs
            rcases hs with rfl | hs | hs
            · simp only [NNode.host.injEq] at e; simp [e]
            · simp [treeUp] at hs; obtain ⟨k, _, rfl⟩ := hs; cases e
            · have := ih s hs j e; simp; omega
        have := this ts s hs _ (by simpa using e)
        omega
      simp [this]
    · have hne : (decide (NNode.host (ts.length + 1) = NNode.host j)) = false := by
        simp only [NNode.host.injEq, decide_eq_false_iff_not]; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact outPath_host ts j h1 (by simp at h2; omega)

theorem outPath_nohost_none (ts : List (List Nat)) (j : Nat) (hj : j = 0 ∨ ts.length < j) :
    (outPath ts).filter (fun s => s.node = .host j) = [] := by
  induction ts with
  | nil => rfl
  | cons ks ts ih =>
    simp only [outPath, List.filter_cons, List.filter_append, treeUp_nohost, List.nil_append]
    have hne : (decide (NNode.host (ts.length + 1) = NNode.host j)) = false := by
      simp only [NNode.host.injEq, decide_eq_false_iff_not]; simp at hj; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (by simp at hj; omega)

/-- The calls at one node of the calls without stopping listeners. -/
theorem callsAt_fullS (L : NNode → List (String × Nat × Bool)) (t : String) (bubbles : Bool)
    (path : List (GS NNode)) (n : NNode) :
    ((fullS L t bubbles path).filter (·.1 == n)).map (·.2) =
      ((path.reverse.filter (·.node = n)).flatMap fun _ => lsG L n t true) ++
      (((path.filter fun s => s.atTarget || bubbles).filter (·.node = n)).flatMap
        fun _ => lsG L n t false) := by
  unfold fullS invocations
  rw [List.flatMap_append, List.filter_append, List.map_append]
  have gen : ∀ (c : Bool) (ps : List (GS NNode)),
      (((ps.map fun s => (s.node, c)).flatMap fun p => (lsG L p.1 t p.2).map fun l => (p.1, l)).filter
        (·.1 == n)).map (·.2) = (ps.filter (·.node = n)).flatMap fun _ => lsG L n t c := by
    intro c ps
    induction ps with
    | nil => rfl
    | cons s ps ih =>
      simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.map_append, ih,
        List.filter_cons]
      by_cases hs : s.node = n
      · subst hs
        simp [List.filter_map, Function.comp_def]
      · have : ((lsG L s.node t c).map fun l => (s.node, l)).filter (·.1 == n) = [] := by
          simp [List.filter_map, Function.comp_def, hs]
        simp [this, hs]
  rw [gen, gen]

/-- ce.event.dom-listener for several nested hosts, with [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch):
    when no listener stops the event, a composed event dispatched inside the innermost shadow tree
    calls the listeners of every host `j` of the chain once each, its capture listeners in the
    capturing pass and its other listeners in the bubbling pass, whether the event bubbles or not:
    every host is a shadow-adjusted target. -/
theorem nested_host_called (L : NNode → List (String × Nat × Bool)) (act : Nat → Act)
    (hact : ∀ l, act l = .none) (t : String) (bubbles : Bool) (ts : List (List Nat))
    (inner : List Nat) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ ts.length) :
    ((dispatchS L act t bubbles (nestPath ts inner true)).filter (·.1 == .host j)).map (·.2) =
      lsG L (.host j) t true ++ lsG L (.host j) t false := by
  rw [dispatchS_none L act hact, callsAt_fullS]
  have hf : (nestPath ts inner true).filter (fun s => s.node = .host j) = [⟨.host j, true⟩] := by
    simp only [nestPath, ↓reduceIte, List.filter_cons, List.filter_append, treeUp_nohost,
      outPath_host ts j h1 h2]
    simp
  have hr : (nestPath ts inner true).reverse.filter (fun s => s.node = .host j) = [⟨.host j, true⟩] := by
    rw [List.filter_reverse, hf]; rfl
  have hb : ((nestPath ts inner true).filter fun s => s.atTarget || bubbles).filter
      (fun s => s.node = .host j) = [⟨.host j, true⟩] := by
    rw [List.filter_filter]
    have : ((nestPath ts inner true).filter fun s => decide (s.node = .host j) && (s.atTarget || bubbles)) =
        ((nestPath ts inner true).filter fun s => decide (s.node = .host j)) := by
      apply List.filter_congr
      intro s hs
      by_cases e : s.node = .host j
      · have : s ∈ (nestPath ts inner true).filter (fun s => s.node = .host j) := by
          simp [List.mem_filter, hs, e]
        rw [hf] at this
        simp at this; subst this; simp
      · simp [e]
    rw [this]; exact hf
  rw [hr, hb]
  simp

/-- An event that is not composed stays in the innermost shadow tree: no host of the chain is
    called (DOM get the parent of a shadow root is null for it). -/
theorem mem_fullS_node {N : Type} [DecidableEq N] (L : N → List (String × Nat × Bool)) (t : String)
    (bubbles : Bool) (path : List (GS N)) (x : N × Nat) (hx : x ∈ fullS L t bubbles path) :
    ∃ s ∈ path, x.1 = s.node := by
  unfold fullS invocations at hx
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_reverse, List.mem_filter] at hx
  obtain ⟨p, hp, l, _, rfl⟩ := hx
  rcases hp with ⟨s, hs, rfl⟩ | ⟨s, ⟨hs, _⟩, rfl⟩
  · exact ⟨s, hs, rfl⟩
  · exact ⟨s, hs, rfl⟩

theorem nested_not_composed (L : NNode → List (String × Nat × Bool)) (act : Nat → Act)
    (t : String) (bubbles : Bool) (ts : List (List Nat)) (inner : List Nat) (j : Nat) :
    ∀ x ∈ dispatchS L act t bubbles (nestPath ts inner false), x.1 ≠ .host j := by
  intro x hx e
  obtain ⟨s, hs, hsx⟩ := mem_fullS_node L t bubbles _ x
    ((dispatchS_prefix L act t bubbles (nestPath ts inner false)).subset hx)
  have hs : s = ⟨.tgt, true⟩ ∨ ∃ k ∈ inner, s = ⟨.anc ts.length k, false⟩ := by
    simp only [nestPath, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons, treeUp,
      List.mem_map, List.mem_reverse] at hs
    rcases hs with h | ⟨k, hk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, h.symm⟩
  rcases hs with rfl | ⟨k, _, rfl⟩ <;> rw [e] at hsx <;> cases hsx

/-! ## The listeners of host nodes in a document -/

/-- The operations of a document program on element `i`. -/
def opsOf (i : Nat) (ops : List (Nat × XOp V)) : List (XOp V) :=
  (ops.filter (·.1 == i)).map (·.2)

theorem xactiveDom_cons (d : List (String × Nat × Bool)) (op : XOp V) (ops : List (XOp V)) :
    xactiveDom d (op :: ops) = xactiveDom (xactiveDom d [op]) ops := by
  cases op <;> rfl

theorem dstep1_dom (cls : Nat → Cls V) (d d' : Doc V) (i : Nat) (op : XOp V)
    (h : dstep1 cls d i op = .ok d') (j : Nat) :
    (d'.hosts[j]?).map (·.2.dom) =
      (d.hosts[j]?).map fun p => if j = i then xactiveDom p.2.dom [op] else p.2.dom := by
  unfold dstep1 at h
  cases hh : d.hosts[i]? with
  | none =>
    rw [hh] at h; cases h
    by_cases hj : j = i
    · subst hj; simp [hh]
    · simp [hj]
  | some p =>
    obtain ⟨k, xs⟩ := p
    rw [hh] at h
    simp only [bind, Except.bind] at h
    generalize d.styled.contains (rootOf i xs (contOf d i), k) = b at h
    cases hx : xstep (cls k).C (cls k).O (cls k).tpl (cls k).css { xs with styled := b } op with
    | error e => rw [hx] at h; cases h
    | ok xs' =>
      rw [hx] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h', _, rfl⟩ := xstep_ok hx
      by_cases hj : j = i
      · subst hj
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hh
        simp only [List.getElem?_set, hlt, ↓reduceIte, Option.map_some, hh]
        cases op <;> simp [xpost, xmid, xactiveDom]
      · simp only [List.getElem?_set_ne (Ne.symm hj), hj, ↓reduceIte]

/-- Insertions and removals run only connectedCallback and disconnectedCallback, which change
    no DOM listener. -/
theorem dfold_dom (cls : Nat → Cls V) (op : XOp V) (hop : ∀ dm, xactiveDom dm [op] = dm) :
    ∀ (ks : List Nat) (d d' : Doc V), dfold cls op d ks = .ok d' → ∀ j : Nat,
      (d'.hosts[j]?).map (fun p : Nat × XHost V => p.2.dom) =
        (d.hosts[j]?).map (fun p : Nat × XHost V => p.2.dom)
  | [], d, d', h, j => by
    simp only [dfold, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | k :: ks, d, d', h, j => by
    simp only [dfold] at h
    obtain ⟨d1, h1, h2⟩ := except_bind_ok h
    rw [dfold_dom cls op hop ks d1 d' h2 j, dstep1_dom cls d d1 k op h1 j]
    cases d.hosts[j]? with
    | none => rfl
    | some p => simp only [Option.map_some]; split <;> simp [hop]

theorem dstep_dom (cls : Nat → Cls V) (d d' : Doc V) (i : Nat) (op : XOp V)
    (h : dstep cls d i op = .ok d') (j : Nat) :
    (d'.hosts[j]?).map (·.2.dom) =
      (d.hosts[j]?).map fun p => if j = i then xactiveDom p.2.dom [op] else p.2.dom := by
  cases op with
  | connect =>
    simp only [dstep] at h
    split at h
    · rw [dfold_dom cls .connect (fun _ => rfl) _ _ _ h j]
      cases d.hosts[j]? <;> simp [xactiveDom]
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      cases d.hosts[j]? <;> simp [xactiveDom]
  | disconnect =>
    simp only [dstep] at h
    split at h
    · rw [dfold_dom cls .disconnect (fun _ => rfl) _ _ _ h j]
      cases d.hosts[j]? <;> simp [xactiveDom]
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      cases d.hosts[j]? <;> simp [xactiveDom]
  | _ => exact dstep1_dom cls d d' i _ h j

/-- In a document of composed hosts, the DOM listeners of each element are those that DOM keeps
    for the additions and removals made on that element (sec-host-addeventlistener step 3,
    sec-host-removeeventlistener step 1), whatever the operations on the other elements and in
    whatever interleaving. -/
theorem drun_dom (cls : Nat → Cls V) :
    ∀ (ops : List (Nat × XOp V)) (d d' : Doc V), drun cls d ops = .ok d' → ∀ j,
      (d'.hosts[j]?).map (·.2.dom) = (d.hosts[j]?).map fun p => xactiveDom p.2.dom (opsOf j ops)
  | [], d, d', h, j => by
    simp only [drun, pure, Except.pure, Except.ok.injEq] at h; subst h
    cases d.hosts[j]? <;> rfl
  | (i, op) :: ops, d, d', h, j => by
    simp only [drun, bind, Except.bind] at h
    cases h1 : dstep cls d i op with
    | error e => rw [h1] at h; cases h
    | ok d1 =>
      rw [h1] at h
      rw [drun_dom cls ops d1 d' h j]
      have := dstep_dom cls d d1 i op h1 j
      cases e1 : d1.hosts[j]? with
      | none => rw [e1] at this; cases e : d.hosts[j]? <;> simp_all
      | some q =>
        rw [e1] at this
        cases e : d.hosts[j]? with
        | none => rw [e] at this; cases this
        | some p =>
          rw [e] at this
          simp only [Option.map_some, Option.some.injEq] at this ⊢
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte] at this
            rw [this]
            simp only [opsOf, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons]
            exact (xactiveDom_cons _ _ _).symm
          · simp only [hj, ↓reduceIte] at this
            rw [this]
            have hij : ¬ i = j := fun e => hj e.symm
            simp [opsOf, List.filter_cons, hij]

/-- ce.event.dom-listener with several hosts: a composed event dispatched inside the innermost of
    nested shadow trees, whose hosts are elements `e 1`, ..., `e m` of a document run by a program,
    nested in the document as the path says (`e 1` is inserted in the document, `e (j + 1)` in the
    shadow root of `e j`; insertions and removals of an element also run the callbacks of the
    elements inside it, `dstep`), calls on host `j`, when no listener stops it, the capture
    listeners and then the other listeners that DOM keeps for the additions and removals that the
    program made on that element, whatever the operations on the other elements. -/
theorem doc_dom_host (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
    (ops : List (Nat × XOp V)) (d : Doc V) (hd : drun cls (Doc.new hs) ops = .ok d) (e : Nat → Nat)
    (ts : List (List Nat))
    (_hnest : contOf (Doc.new hs : Doc V) (e 1) = .doc ∧
      ∀ j, 1 ≤ j → j < ts.length → contOf (Doc.new hs : Doc V) (e (j + 1)) = .own (e j))
    (L : NNode → List (String × Nat × Bool))
    (hL : ∀ j, L (.host j) = ((d.hosts[e j]?).map (·.2.dom)).getD [])
    (act : Nat → Act) (hact : ∀ l, act l = .none) (t : String) (bubbles : Bool)
    (inner : List Nat) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ ts.length)
    (hj : e j < hs.length) :
    ((dispatchS L act t bubbles (nestPath ts inner true)).filter (·.1 == .host j)).map (·.2) =
      lsG (fun _ => xactiveDom [] (opsOf (e j) ops)) (NNode.host j) t true ++
        lsG (fun _ => xactiveDom [] (opsOf (e j) ops)) (NNode.host j) t false := by
  rw [nested_host_called L act hact t bubbles ts inner j h1 h2]
  have := drun_dom cls ops _ d hd (e j)
  have hnew : (Doc.new hs : Doc V).hosts[e j]?.map (fun p => xactiveDom p.2.dom (opsOf (e j) ops)) =
      some (xactiveDom [] (opsOf (e j) ops)) := by
    simp [Doc.new, hj, XHost.new]
  rw [hnew] at this
  unfold lsG
  rw [hL j, this]
  rfl

end SvelteElements.CE.CEInt
