/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: one step of a `<svelte:element>`
  (`stepN`), from any state.

  * `make_eq`, `keep_eq`, `off_eq`: the step that creates, keeps or removes the element, as an equation.
  * `create_like_regular`, `keep_like_regular`: the element, its content, its directives and an exception are
    those of a regular element with the same start tag and content (svelte-element.create,
    svelte-element.attributes); `block_like`: an element that is created after a falsy value is that of an
    `#if` block that shows it (svelte-element.intro).
  * `invalid_name`, `invalid_this`: the exceptions; `fails_alike`: a node that fails is, wherever it is
    instantiated, the same as an expression that throws its exception.
-/
import SvelteRender.Pkg16SpecialElements09Attrs

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore
open SvelteRender.Unify.Spread (EK ElS)

variable {V : Type}

/-! ## Computations -/

/-- A result with acts before it. -/
def Res.pre {α : Type} (l : List (Act V)) (r : Res V α) : Res V α := ⟨r.val, r.next, l ++ r.acts⟩

@[simp] theorem Res.pre_nil {α : Type} (r : Res V α) : r.pre [] = r := rfl

theorem Res.pre_pre {α : Type} (l l' : List (Act V)) (r : Res V α) : (r.pre l').pre l = r.pre (l ++ l') := by
  simp [Res.pre]

theorem pure_run {α : Type} (a : α) (n : Nat) : (pure a : M V α) n = ⟨.ok a, n, []⟩ := rfl

theorem bind_of_ok {α β : Type} {x : M V α} {f : α → M V β} {n m : Nat} {a : α} {l : List (Act V)}
    (h : x n = ⟨.ok a, m, l⟩) : (x >>= f) n = (f a m).pre l := by
  show (match x n with | ⟨.ok a, m, l⟩ => _ | ⟨.error e, m, l⟩ => _) = _
  rw [h]; rfl

theorem bind_of_err {α β : Type} {x : M V α} {f : α → M V β} {n m : Nat} {e : Err V} {l : List (Act V)}
    (h : x n = ⟨.error e, m, l⟩) : (x >>= f) n = ⟨.error e, m, l⟩ := by
  show (match x n with | ⟨.ok a, m, l⟩ => _ | ⟨.error e, m, l⟩ => _) = _
  rw [h]

theorem bind_ok {α β : Type} {x : M V α} {f : α → M V β} {n m : Nat} {b : β} {l : List (Act V)}
    (h : (x >>= f) n = ⟨.ok b, m, l⟩) :
    ∃ a m1 l1 l2, x n = ⟨.ok a, m1, l1⟩ ∧ f a m1 = ⟨.ok b, m, l2⟩ ∧ l = l1 ++ l2 := by
  cases hx : x n with
  | mk val m1 l1 =>
    cases val with
    | error e => rw [bind_of_err hx] at h; cases h
    | ok a =>
      rw [bind_of_ok hx] at h
      cases hf : f a m1 with
      | mk v2 m2 l2 =>
        rw [hf] at h
        simp only [Res.pre, Res.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨a, m1, l1, l2, rfl, hf, rfl⟩

theorem pre_ok {α : Type} {r : Res V α} {a : α} {m : Nat} {l l' : List (Act V)} (h : r.pre l = ⟨.ok a, m, l'⟩) :
    ∃ l2, r = ⟨.ok a, m, l2⟩ ∧ l' = l ++ l2 := by
  obtain ⟨v, n, l2⟩ := r
  simp only [Res.pre, Res.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨l2, rfl, rfl⟩

theorem lift_ok {α : Type} {x : R V α} {n m : Nat} {a : α} {l : List (Act V)} (h : lift x n = ⟨.ok a, m, l⟩) :
    x = .ok a ∧ m = n ∧ l = [] := by
  simp only [lift, Res.mk.injEq] at h
  exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩

theorem emit_ok {n m : Nat} {l l' : List (Act V)} {u : Unit} (h : emit l n = ⟨.ok u, m, l'⟩) : m = n ∧ l' = l := by
  simp only [emit, Res.mk.injEq] at h
  exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem pure_ok {α : Type} {n m : Nat} {a b : α} {l : List (Act V)}
    (h : (pure a : M V α) n = ⟨.ok b, m, l⟩) : a = b ∧ m = n ∧ l = [] := by
  have h : (⟨.ok a, n, []⟩ : Res V α) = _ := h
  simp only [Res.mk.injEq, Except.ok.injEq] at h
  exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩

theorem lift_run {α β : Type} {x : R V α} {a : α} (h : x = .ok a) (f : α → M V β) (n : Nat) :
    (lift x >>= f) n = f a n := by
  subst h
  exact (bind_of_ok (x := lift _) rfl).trans (Res.pre_nil _)

theorem emit_run {β : Type} (l : List (Act V)) (f : Unit → M V β) (n : Nat) :
    (emit l >>= f) n = (f () n).pre l := bind_of_ok rfl

variable (W : World V)

/-! ## Boundaries -/

/-- The instantiation of the failed snippet of a boundary (sec-createboundary). -/
def failStep (cx : Cx) (sc : Scope V) (failed : Option (String × List Node)) : Option (V → M V (List (Inst V))) :=
  failed.map fun p e => stepL W cx ((p.1, .val e) :: sc) p.2 []

/-- A boundary that shows its content, or none yet. -/
theorem bound_eq {cx : Cx} {sc : Scope V} {kids : List Node} {failed : Option (String × List Node)}
    {old : Option (Inst V)} {ks : List (Inst V)} (ho : oldBound old = (none, ks)) :
    stepN W cx sc (.bound kids failed) old =
      guarded (stepL W cx sc kids ks) (endL W kids ks) (failStep W cx sc failed) := by
  rw [stepN.eq_def]
  cases failed with
  | none => simp only [ho]; rfl
  | some p => simp only [ho]; rfl

/-! ## New elements -/

/-- The local name of the element of a `<svelte:element>` with the static namespace `ns` and the tag `t`
    (sec-createdynamicelement steps 1 and 2). -/
def localName (ns : Ns) (t : String) : String := normTag (creationNs ns t) t

/-- The facts of the element that is created for a tag. -/
def madeFacts (ns : Ns) (t : String) : EK := W.facts (creationNs ns t) (localName ns t)

variable {W}

/-- A new element, regular (`dyn` is false) or of a `<svelte:element>`, whose creation succeeds. -/
theorem mkElem_ok {cx : Cx} {sc : Scope V} {dyn : Bool} {ns : Ns} {tag : String} {items : List Item}
    {n m : Nat} {r : Elem V × List (Act V)} {l : List (Act V)}
    (h : mkElem W cx sc dyn ns tag items n = ⟨.ok r, m, l⟩) :
    m = n + 1 ∧ l = [] ∧ r.1.id = n ∧ r.1.ns = ns ∧ r.1.tag = tag ∧
      applyTag W dyn (W.facts ns tag) sc items ElS.init [] = .ok (r.1.els, r.1.prev, r.1.data) ∧
      dirNew W cx sc n items = .ok (r.1.effs, r.2) := by
  replace h := bind_ok h
  obtain ⟨id, m1, l1, l2, h1, h, rfl⟩ := h
  cases h1
  replace h := bind_ok h
  obtain ⟨a, m2, l3, l4, h2, h, rfl⟩ := h
  replace h2 := lift_ok h2
  obtain ⟨h2, rfl, rfl⟩ := h2
  replace h := bind_ok h
  obtain ⟨q, m3, l5, l6, h3, h, rfl⟩ := h
  replace h3 := lift_ok h3
  obtain ⟨h3, rfl, rfl⟩ := h3
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, h2, h3⟩

/-- An element that is kept, after an update that succeeds. -/
theorem updElem_ok {sc : Scope V} {dyn : Bool} {items : List Item} {e : Elem V} {n m : Nat}
    {r : Elem V × List (Act V)} {l : List (Act V)} (h : updElem W sc dyn items e n = ⟨.ok r, m, l⟩) :
    m = n ∧ l = [] ∧ r.1.id = e.id ∧ r.1.ns = e.ns ∧ r.1.tag = e.tag ∧
      applyTag W dyn (W.facts e.ns e.tag) sc items e.els e.prev = .ok (r.1.els, r.1.prev, r.1.data) ∧
      dirUpd W sc e.id items e.effs = .ok (r.1.effs, r.2) := by
  replace h := bind_ok h
  obtain ⟨a, m2, l3, l4, h2, h, rfl⟩ := h
  replace h2 := lift_ok h2
  obtain ⟨h2, rfl, rfl⟩ := h2
  replace h := bind_ok h
  obtain ⟨q, m3, l5, l6, h3, h, rfl⟩ := h
  replace h3 := lift_ok h3
  obtain ⟨h3, rfl, rfl⟩ := h3
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, h2, h3⟩

/-! ## The three steps of `<svelte:element>` -/

/-- The warning of step 1.c (sec-createsvelteelement). -/
def voidActs (W : World V) (first : Bool) (t : String) (kids : List Node) : List (Act V) :=
  if W.dev && first && SvelteSSR.isVoid t.toList && !kids.isEmpty then [Act.warn "dynamic_void_element_content"] else []

/-- The element for the tag `t` is created: `<svelte:element>` had no element, or one of another tag. -/
theorem make_eq {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {v : V} {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t) (hnew : sameTag t old = none) (n : Nat) :
    stepN W cx sc (.dyn ns te items kids) old n =
      ((do
        checkName W t
        let r ← mkElem W (cx.keep old) sc true (creationNs ns t) (localName ns t) items
        emit r.2
        let ks ← stepL W (cx.keep old) sc kids []
        pure (Inst.on t r.1 ks) : M V (Inst V)) n).pre (voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old) := by
  have hc : checkThis W old.isNone v = pure () := by unfold checkThis; simp [hs]
  rw [stepN, lift_run hv, hc]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil]
  simp only [ht, ite_true, hs, hnew]
  unfold checkVoid
  rw [emit_run, emit_run, Res.pre_pre]
  rfl

/-- The element is kept: the tag expression gives the String for which it was created. -/
theorem keep_eq {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {e : Elem V} {ks : List (Inst V)} {v : V} {t : String} (hv : W.C.eval sc te = .ok v)
    (ht : W.C.truthy v = true) (hs : W.C.string? v = some t) (hold : sameTag t old = some (e, ks)) (n : Nat) :
    stepN W cx sc (.dyn ns te items kids) old n =
      (do
        let r ← updElem W sc true items e
        emit r.2
        let ks' ← stepL W cx sc kids ks
        pure (.on t r.1 ks') : M V (Inst V)) n := by
  have hc : checkThis W old.isNone v = pure () := by unfold checkThis; simp [hs]
  rw [stepN, lift_run hv, hc]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil]
  simp only [ht, ite_true, hs, hold]

/-- A falsy value: nothing is shown, and an element that was shown is destroyed. -/
theorem off_eq {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {v : V} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = false) (n : Nat) :
    stepN W cx sc (.dyn ns te items kids) old n = ⟨.ok .off, n, endO W (.dyn ns te items kids) old⟩ := by
  have hc : checkThis W old.isNone v = pure () := by unfold checkThis; simp [ht]
  rw [stepN, lift_run hv, hc]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil]
  simp only [ht, Bool.false_eq_true, ite_false]
  rw [emit_run]
  show (⟨.ok .off, n, endO W _ old ++ []⟩ : Res V (Inst V)) = _
  rw [List.append_nil]

/-- What a step that succeeds did, by the value of the tag expression: nothing is shown; the element was kept;
    or a new element was made for a valid name. -/
theorem dyn_cases {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {n m : Nat} {i : Inst V} {l : List (Act V)}
    (h : stepN W cx sc (.dyn ns te items kids) old n = ⟨.ok i, m, l⟩) :
    ∃ v, W.C.eval sc te = .ok v ∧
      ((W.C.truthy v = false ∧ i = .off ∧ m = n ∧ l = endO W (.dyn ns te items kids) old) ∨
      ∃ t, W.C.truthy v = true ∧ W.C.string? v = some t ∧
        ((∃ e ks r ks' lk, sameTag t old = some (e, ks) ∧ i = .on t r.1 ks' ∧
            updElem W sc true items e n = ⟨.ok r, n, []⟩ ∧ stepL W cx sc kids ks n = ⟨.ok ks', m, lk⟩ ∧ l = r.2 ++ lk) ∨
        (∃ r ks' lk, sameTag t old = none ∧ W.valid t = true ∧ i = .on t r.1 ks' ∧
            mkElem W (cx.keep old) sc true (creationNs ns t) (localName ns t) items n = ⟨.ok r, n + 1, []⟩ ∧
            stepL W (cx.keep old) sc kids [] (n + 1) = ⟨.ok ks', m, lk⟩ ∧
            l = voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old ++ (r.2 ++ lk)))) := by
  have h0 := h
  rw [stepN] at h0
  replace h0 := bind_ok h0
  obtain ⟨v, m1, l1, l2, h1, h2, rfl⟩ := h0
  replace h1 := lift_ok h1
  obtain ⟨hv, rfl, rfl⟩ := h1
  refine ⟨v, hv, ?_⟩
  cases ht : W.C.truthy v with
  | false =>
    rw [off_eq hv ht] at h
    simp only [Res.mk.injEq, Except.ok.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | true =>
    right
    cases hs : W.C.string? v with
    | none =>
      replace h2 := bind_ok h2
      obtain ⟨_, _, _, _, _, h3, _⟩ := h2
      simp only [ht, ite_true, hs] at h3
      cases h3
    | some t =>
      refine ⟨t, rfl, rfl, ?_⟩
      cases hk : sameTag t old with
      | some p =>
        obtain ⟨e, ks⟩ := p
        left
        rw [keep_eq hv ht hs hk] at h
        replace h := bind_ok h
        obtain ⟨r, m2, l3, l4, h3, h, hl⟩ := h
        obtain ⟨rfl, rfl, _⟩ := updElem_ok h3
        replace h := bind_ok h
        obtain ⟨u, m3, l5, l6, h4, h, rfl⟩ := h
        replace h4 := emit_ok h4
        obtain ⟨rfl, rfl⟩ := h4
        replace h := bind_ok h
        obtain ⟨ks', m4, l7, l8, h5, h, rfl⟩ := h
        replace h := pure_ok h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨e, ks, r, ks', l7, rfl, rfl, h3, h5, by simpa using hl⟩
      | none =>
        right
        rw [make_eq hv ht hs hk] at h
        obtain ⟨l0, hb, h5⟩ := pre_ok h
        replace hb := bind_ok hb
        clear h
        obtain ⟨u, m2, l3, l4, h6, h, hl⟩ := hb
        have hval : W.valid t = true ∧ m2 = m1 ∧ l3 = [] := by
          unfold checkName at h6
          split at h6
          · rename_i hvl; obtain ⟨_, a, b⟩ := pure_ok h6; exact ⟨hvl, a, b⟩
          · cases h6
        obtain ⟨hvl, rfl, rfl⟩ := hval
        replace h := bind_ok h
        obtain ⟨r, m3, l5, l6, h7, h, rfl⟩ := h
        obtain ⟨rfl, rfl, _⟩ := mkElem_ok h7
        replace h := bind_ok h
        obtain ⟨u, m4, l7, l8, h8, h, rfl⟩ := h
        replace h8 := emit_ok h8
        obtain ⟨rfl, rfl⟩ := h8
        replace h := bind_ok h
        obtain ⟨ks', m5, l9, l10, h9, h, rfl⟩ := h
        replace h := pure_ok h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨r, ks', l9, rfl, hvl, rfl, h7, h9, ?_⟩
        simp only [List.nil_append] at h5 hl ⊢
        rw [h5, hl, List.append_nil]

/-! ## Like a regular element -/

theorem mkElem_agree (L : Laws W) {ns : Ns} {tag : String} {items : List Item} (H : Agree W (W.facts ns tag) items)
    (cx : Cx) (sc : Scope V) : mkElem W cx sc true ns tag items = mkElem W cx sc false ns tag items := by
  unfold mkElem
  rw [(applyTag_agree L H KeysOK.init).1]

theorem updElem_agree (L : Laws W) {items : List Item} {e : Elem V} (H : Agree W (W.facts e.ns e.tag) items)
    (hk : KeysOK W items e.els e.prev) (sc : Scope V) :
    updElem W sc true items e = updElem W sc false items e := by
  unfold updElem
  rw [(applyTag_agree L H hk).1]

/-- **A `<svelte:element>` creates the element that a regular element with its name creates**
    (svelte-element.create, svelte-element.attributes): when the tag expression gives a non-empty String that
    the DOM accepts and there is no element for it yet, the step succeeds exactly when that of the regular
    element `<name>` with the same start tag and content does, where the name is the tag, lowercased in the
    HTML namespace. It gives the same element (attributes, properties, classes, styles, listeners, what the
    directives keep) with the same content, and the same acts of its directives (`own`) and its content (`lk`);
    those of the directives come before those of the content (use.order.svelte-element), and the teardowns of
    the element before come first. An exception of the start tag or of the content is the same exception. -/
theorem create_like_regular (L : Laws W) {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item}
    {kids : List Node} {old : Option (Inst V)} {v : V} {t : String} (hv : W.C.eval sc te = .ok v)
    (ht : W.C.truthy v = true) (hs : W.C.string? v = some t) (hnew : sameTag t old = none) (hvalid : W.valid t = true)
    (H : Agree W (madeFacts W ns t) items) (n : Nat) :
    match stepN W (cx.keep old) sc (.el (creationNs ns t) (localName ns t) items kids) none n with
    | ⟨.ok i, m, l⟩ => ∃ e ks own lk, i = .el e ks ∧ e.id = n ∧ e.ns = creationNs ns t ∧ e.tag = localName ns t ∧
        l = lk ++ own ∧ stepN W cx sc (.dyn ns te items kids) old n =
          ⟨.ok (.on t e ks), m, voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old ++ (own ++ lk)⟩
    | ⟨.error err, m, _⟩ => ∃ l, stepN W cx sc (.dyn ns te items kids) old n = ⟨.error err, m, l⟩ := by
  have hch : checkName W t = pure () := by unfold checkName; simp [hvalid]
  rw [make_eq hv ht hs hnew, stepN]
  unfold elemStep
  simp only [oldEl, hch, Option.map_none, Option.getD_none]
  rw [bind_of_ok (l := []) (x := (pure () : M V Unit)) (a := ()) (m := n) rfl, Res.pre_nil,
    mkElem_agree L H]
  cases hm : mkElem W (cx.keep old) sc false (creationNs ns t) (localName ns t) items n with
  | mk val m1 l1 =>
    cases val with
    | error e =>
      rw [bind_of_err hm, bind_of_err hm]
      exact ⟨_, rfl⟩
    | ok r =>
      obtain ⟨rfl, rfl, hid, hns, htg, _⟩ := mkElem_ok hm
      rw [bind_of_ok hm, bind_of_ok hm, Res.pre_nil, Res.pre_nil, emit_run]
      cases hk : stepL W (cx.keep old) sc kids [] (n + 1) with
      | mk val m2 l2 =>
        cases val with
        | error e =>
          rw [bind_of_err hk, bind_of_err hk]
          exact ⟨_, rfl⟩
        | ok ks =>
          rw [bind_of_ok hk, bind_of_ok hk, emit_run]
          refine ⟨r.1, ks, r.2, l2, rfl, hid, hns, htg, by simp [Res.pre, pure_run], ?_⟩
          simp [Res.pre, pure_run]

/-- **An update does to the element of a `<svelte:element>` what it does to a regular element**
    (svelte-element.attributes, svelte-element.tag-same): when the tag expression gives the String for which the
    element `e` was created, the step succeeds exactly when that of a regular element with the same start tag,
    the same content and the element `e` does, and gives the same element, content and acts. -/
theorem keep_like_regular (L : Laws W) {cx : Cx} {sc : Scope V} {ns ns' : Ns} {tag : String} {te : Js}
    {items : List Item} {kids : List Node} {e : Elem V} {ks : List (Inst V)} {v : V} {t : String}
    (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (H : Agree W (W.facts e.ns e.tag) items) (hk : KeysOK W items e.els e.prev) (n : Nat) :
    match stepN W cx sc (.el ns' tag items kids) (some (.el e ks)) n with
    | ⟨.ok i, m, l⟩ => ∃ e' ks' own lk, i = .el e' ks' ∧ e'.id = e.id ∧ l = lk ++ own ∧
        stepN W cx sc (.dyn ns te items kids) (some (.on t e ks)) n = ⟨.ok (.on t e' ks'), m, own ++ lk⟩
    | ⟨.error err, m, _⟩ =>
        ∃ l, stepN W cx sc (.dyn ns te items kids) (some (.on t e ks)) n = ⟨.error err, m, l⟩ := by
  rw [keep_eq (e := e) (ks := ks) hv ht hs (by simp [sameTag]), stepN, updElem_agree L H hk]
  unfold elemStep
  simp only [oldEl, Option.map_some, Option.getD_some]
  cases hm : updElem W sc false items e n with
  | mk val m1 l1 =>
    cases val with
    | error e =>
      rw [bind_of_err hm, bind_of_err hm]
      exact ⟨_, rfl⟩
    | ok r =>
      obtain ⟨rfl, rfl, hid, _⟩ := updElem_ok hm
      rw [bind_of_ok hm, bind_of_ok hm, Res.pre_nil, Res.pre_nil, emit_run]
      cases hk : stepL W cx sc kids ks m1 with
      | mk val m2 l2 =>
        cases val with
        | error e =>
          rw [bind_of_err hk, bind_of_err hk]
          exact ⟨_, rfl⟩
        | ok ks' =>
          rw [bind_of_ok hk, bind_of_ok hk, emit_run]
          refine ⟨r.1, ks', r.2, l2, rfl, hid, by simp [Res.pre, pure_run], ?_⟩
          simp [Res.pre, pure_run]

/-- **After a falsy value an element is created as by a block** (svelte-element.intro): the step from a falsy
    value to the tag `t` gives the element, the content and the acts, intros included, of the step of an `#if`
    block that begins to show the regular element with that name; a local intro asks for no scoping block that
    runs for the first time, and here there is none (`cx.first = false`). -/
theorem block_like (L : Laws W) {cx : Cx} {sc : Scope V} {ns : Ns} {te test : Js} {items : List Item}
    {kids : List Node} {v w : V} {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t) (hvalid : W.valid t = true) (H : Agree W (madeFacts W ns t) items)
    (hf : cx.first = false) (hw : W.C.eval sc test = .ok w) (hw' : W.C.truthy w = true) (n : Nat)
    {m : Nat} {i : Inst V} {l : List (Act V)} (h : stepN W cx sc
      (.ifb test [.el (creationNs ns t) (localName ns t) items kids]) (some (.ifb false [])) n = ⟨.ok i, m, l⟩) :
    ∃ e ks own lk, i = .ifb true [.el e ks] ∧ l = lk ++ own ∧
      stepN W cx sc (.dyn ns te items kids) (some .off) n = ⟨.ok (.on t e ks), m, own ++ lk⟩ := by
  have hcx : ({ cx with first := false } : Cx) = cx.keep (some (Inst.off : Inst V)) := by
    cases cx; simp only at hf; subst hf; simp [Cx.keep, isOn]
  have hc := create_like_regular (cx := cx) (old := some .off) (kids := kids) L hv ht hs rfl hvalid H n
  rw [stepN, lift_run hw] at h
  simp only [oldIf, hw'] at h
  replace h := bind_ok h
  obtain ⟨ks, m1, l1, l2, h1, h, rfl⟩ := h
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [stepL] at h1
  replace h1 := bind_ok h1
  obtain ⟨j, m2, l3, l4, h2, h1, rfl⟩ := h1
  replace h1 := bind_ok h1
  obtain ⟨js, m3, l5, l6, h3, h1, rfl⟩ := h1
  rw [stepL] at h3
  replace h3 := pure_ok h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  replace h1 := pure_ok h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  rw [hcx] at h2
  simp only [List.head?_nil] at h2
  rw [h2] at hc
  obtain ⟨e, ks, own, lk, rfl, _, _, _, rfl, h4⟩ := hc
  refine ⟨e, ks, own, lk, rfl, by simp, ?_⟩
  rw [h4]
  simp [voidActs, endO, endN]

/-! ## Exceptions -/

/-- **A name that the DOM does not accept** (svelte-element.invalid-name-client): creating the element throws the
    exception of the DOM, at the mount and when the tag changes. No element is made (the next number is the
    same) and nothing of the start tag or the content is evaluated: the acts are the warning of development
    mode, if any, and the teardowns of the element before. -/
theorem invalid_name {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {v : V} {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = some t) (hnew : sameTag t old = none) (hvalid : W.valid t = false) (n : Nat) :
    stepN W cx sc (.dyn ns te items kids) old n =
      ⟨.error (.js (W.domErr t)), n, voidActs W old.isNone t kids ++ endO W (.dyn ns te items kids) old⟩ := by
  rw [make_eq hv ht hs hnew, bind_of_err (x := checkName W t) (e := .js (W.domErr t)) (m := n) (l := [])]
  · simp [Res.pre]
  · unfold checkName; rw [hvalid]; rfl

/-- **An initial value that is truthy and not a String**, in development mode (svelte-element.invalid-this-value):
    the instantiation throws `svelte_element_invalid_this_value`; no element is made, and nothing else
    happens. -/
theorem invalid_this {cx : Cx} {sc : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids : List Node}
    {v : V} (hdev : W.dev = true) (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true)
    (hs : W.C.string? v = none) (n : Nat) :
    stepN W cx sc (.dyn ns te items kids) none n = ⟨.error (.js W.thisErr), n, []⟩ := by
  rw [stepN, lift_run hv, bind_of_err (x := checkThis W _ v) (e := .js W.thisErr) (m := n) (l := [])]
  unfold checkThis
  simp [hdev, ht, hs]
  rfl

/-- The check passes for a value that is falsy or a String. -/
theorem valid_this {v : V} (h : W.C.truthy v = false ∨ (W.C.string? v).isSome) (first : Bool) :
    checkThis W first v = pure () := by
  unfold checkThis
  rcases h with h | h
  · simp [h]
  · simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp h]

/-! ## Where a node is instantiated -/

/-- A template with a hole for a node: in the content of a regular element, a `<svelte:element>`, an `#if` block
    or a boundary, at any depth, with other nodes before and after it. -/
inductive Place where
  | here
  | el (ns : Ns) (tag : String) (items : List Item) (pre : List Node) (p : Place) (post : List Node)
  | dyn (ns : Ns) (te : Js) (items : List Item) (pre : List Node) (p : Place) (post : List Node)
  | ifb (test : Js) (pre : List Node) (p : Place) (post : List Node)
  | bound (pre : List Node) (p : Place) (post : List Node) (failed : Option (String × List Node))

/-- The template with the node in the hole. -/
def Place.fill (x : Node) : Place → Node
  | .here => x
  | .el ns tag items pre p post => .el ns tag items (pre ++ p.fill x :: post)
  | .dyn ns te items pre p post => .dyn ns te items (pre ++ p.fill x :: post)
  | .ifb test pre p post => .ifb test (pre ++ p.fill x :: post)
  | .bound pre p post failed => .bound (pre ++ p.fill x :: post) failed

/-- Two nodes with the same instantiation in a scope: result or exception, numbers of the elements, and acts. -/
def Alike (W : World V) (sc : Scope V) (a b : Node) : Prop :=
  ∀ cx n, stepN W cx sc a none n = stepN W cx sc b none n

theorem alike_list {sc : Scope V} {a b : Node} (h : Alike W sc a b) (post : List Node) (cx : Cx) :
    ∀ pre : List Node, stepL W cx sc (pre ++ a :: post) [] = stepL W cx sc (pre ++ b :: post) []
  | [] => by
    simp only [List.nil_append]
    rw [stepL, stepL]
    simp only [List.head?_nil, funext (h cx)]
  | c :: pre => by
    simp only [List.cons_append]
    rw [stepL, stepL]
    simp only [List.tail_nil, alike_list h post cx pre]

theorem isEmpty_mid (pre : List Node) (a : Node) (post : List Node) : (pre ++ a :: post).isEmpty = false := by
  cases pre <;> rfl

/-- **Two nodes that are instantiated alike are alike in every place** of a template. -/
theorem alike_place {sc : Scope V} {a b : Node} (h : Alike W sc a b) : ∀ p : Place, Alike W sc (p.fill a) (p.fill b)
  | .here => h
  | .el ns tag items pre p post => fun cx n => by
    simp only [Place.fill]
    rw [stepN, stepN]
    simp only [oldEl, Option.map_none, Option.getD_none, alike_list (alike_place h p) post cx pre]
  | .dyn ns te items pre p post => fun cx n => by
    simp only [Place.fill]
    rw [stepN, stepN]
    simp only [sameTag, checkVoid, isEmpty_mid, endO, alike_list (alike_place h p) post _ pre]
  | .ifb test pre p post => fun cx n => by
    simp only [Place.fill]
    rw [stepN, stepN]
    refine congrFun (bind_congr fun w => ?_) n
    cases W.C.truthy w <;> simp only [oldIf, endO, alike_list (alike_place h p) post _ pre]
  | .bound pre p post failed => fun cx n => by
    have he : ∀ ks : List Node, endL W ks ([] : List (Inst V)) = [] := fun ks => by cases ks <;> rfl
    simp only [Place.fill]
    rw [bound_eq W (ks := []) rfl, bound_eq W (ks := []) rfl]
    simp only [he, alike_list (alike_place h p) post cx pre]

/-- An expression tag whose expression throws. -/
theorem throwing {cx : Cx} {sc : Scope V} {f : Js} {x : V} (hf : W.C.eval sc f = .error (.js x)) (n : Nat) :
    stepN W cx sc (.text [.expr f]) none n = ⟨.error (.js x), n, []⟩ := by
  have ht : textRun W.C sc [.expr f] = .error (.js x) := by unfold textRun; rw [hf]; rfl
  rw [stepN, bind_of_err (x := lift _) (e := .js x) (m := n) (l := [])]
  unfold lift; rw [ht]

/-- **The exception of an invalid name is handled like any other exception thrown while rendering**
    (svelte-element.invalid-name-client, sec-reactivity-errors): wherever the `<svelte:element>` is, the mount
    does what it does with an expression tag there that throws the exception of the DOM: the same boundary
    handles it, with the same exception and the same result, or it leaves the mount. (The tag is not a void
    element name, for which development mode could warn first; all of these are valid names.) -/
theorem invalid_name_handled {sc : Scope V} {ns : Ns} {te f : Js} {items : List Item} {kids : List Node} {v : V}
    {t : String} (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = some t)
    (hvalid : W.valid t = false) (hvoid : SvelteSSR.isVoid t.toList = false)
    (hf : W.C.eval sc f = .error (.js (W.domErr t))) (p : Place) (cx : Cx) (n : Nat) :
    stepN W cx sc (p.fill (.dyn ns te items kids)) none n = stepN W cx sc (p.fill (.text [.expr f])) none n :=
  alike_place (fun cx n => by
    rw [invalid_name hv ht hs rfl hvalid, throwing hf]
    simp [voidActs, hvoid, endO]) p cx n

/-- The error for an invalid value reaches a boundary or leaves the mount in the same way
    (svelte-element.invalid-this-value). -/
theorem invalid_this_handled {sc : Scope V} {ns : Ns} {te f : Js} {items : List Item} {kids : List Node} {v : V}
    (hdev : W.dev = true) (hv : W.C.eval sc te = .ok v) (ht : W.C.truthy v = true) (hs : W.C.string? v = none)
    (hf : W.C.eval sc f = .error (.js W.thisErr)) (p : Place) (cx : Cx) (n : Nat) :
    stepN W cx sc (p.fill (.dyn ns te items kids)) none n = stepN W cx sc (p.fill (.text [.expr f])) none n :=
  alike_place (fun cx n => by rw [invalid_this hdev hv ht hs, throwing hf]) p cx n

/-- **A boundary with a failed snippet handles an exception of its content**, whatever threw it and whether the
    content is being created or updated (sec-handleerror): the content is destroyed, and the snippet is
    instantiated with the exception as its parameter. -/
theorem boundary_handles {cx : Cx} {sc : Scope V} {kids fs : List Node} {x : String} {old : Option (Inst V)}
    {ks : List (Inst V)} (ho : oldBound old = (none, ks)) {n m : Nat} {e : V} {l : List (Act V)}
    (h : stepL W cx sc kids ks n = ⟨.error (.js e), m, l⟩) :
    stepN W cx sc (.bound kids (some (x, fs))) old n =
      let q := stepL W cx ((x, .val e) :: sc) fs [] m
      ⟨q.val.map (.bound (some e)), q.next, l.filter Act.isWarn ++ endL W kids ks ++ q.acts⟩ := by
  rw [bound_eq W ho]
  simp only [failStep, guarded, h, Option.map_some]

/-- Without a failed snippet the exception goes on. -/
theorem boundary_rethrows {cx : Cx} {sc : Scope V} {kids : List Node} {old : Option (Inst V)}
    {ks : List (Inst V)} (ho : oldBound old = (none, ks)) {n m : Nat} {e : V} {l : List (Act V)}
    (h : stepL W cx sc kids ks n = ⟨.error (.js e), m, l⟩) :
    stepN W cx sc (.bound kids none) old n = ⟨.error (.js e), m, l.filter Act.isWarn⟩ := by
  rw [bound_eq W ho]
  simp only [failStep, guarded, h, Option.map_none]

end SvelteRender.Pkg16SpecialElements09
