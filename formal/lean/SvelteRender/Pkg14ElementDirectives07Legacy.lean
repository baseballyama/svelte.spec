/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: attach.legacy. A page of a component in
  either mode, driven by assignments to the variables of the component (`runWrites`, the function of the
  subcommand `apply-attachment`), behaves as ApplyAttachment says (`attach_legacy`); the modes differ only
  in which assignments notify (`legacy_notifies`), which cannot be seen when the values are neither
  objects nor NaN (`attach_modes`).
-/
import SvelteRender.Pkg14ElementDirectives07Cleanup

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH safeEq)

variable {V H : Type} {O : JsOracle V H} {b : Bool} {T : Tmpl V} {el : V} {exprs : List Js} {sc : Scope V}
  {h : H} {i : Nat}

/-! ## A page after a sequence of assignments -/

theorem steps_append : ∀ (xs ys : List (Op V)) (p : Page V H),
    steps O b T el p (xs ++ ys) = ((steps O b T el (steps O b T el p xs).1 ys).1,
      (steps O b T el p xs).2 ++ (steps O b T el (steps O b T el p xs).1 ys).2)
  | [], _, _ => rfl
  | x :: xs, ys, p => by rw [List.cons_append, steps, steps, steps_append xs ys]; rfl

theorem opsOf_append (m : Mode) (D : Deps V) : ∀ (xs ys : List (Act V)) (p : Page V H),
    opsOf O m D b T el p (xs ++ ys) =
      opsOf O m D b T el p xs ++ opsOf O m D b T el (steps O b T el p (opsOf O m D b T el p xs)).1 ys
  | [], _, _ => rfl
  | x :: xs, ys, p => by
    rw [List.cons_append, opsOf, opsOf, List.cons_append]
    rw [opsOf_append m D xs ys]
    rfl

/-- One more action of the user is one more operation of the page. -/
theorem runWrites_snoc (m : Mode) (D : Deps V) (acts : List (Act V)) (x : Act V) :
    let p := (runWrites O m D b T el exprs sc h acts).1
    runWrites O m D b T el exprs sc h (acts ++ [x]) =
      ((step O b T el p (opOf O m D p x)).1,
        (runWrites O m D b T el exprs sc h acts).2 ++ [(step O b T el p (opOf O m D p x)).2]) := by
  dsimp only
  unfold runWrites run
  dsimp only
  rw [opsOf_append, steps_append]
  rfl

/-! ## attach.legacy -/

/-- **attach.legacy**: in a component of either mode (`m`), and so in legacy mode, whatever the assignments
    are, for the attach tag at position `i` and its events `L` in the whole life of the page:
    * the mount is the one of `attach_call`, `attach_call_all` and `attach_not_callable_mount`, which do not
      depend on the mode;
    * a returned function is called without arguments before the next call and at the destruction, once,
      and a value that is not callable is ignored (`Runs`; attach.cleanup, attach.return.ignored);
    * nothing is called while the values of the expression are falsy (attach.falsy, attach.to-falsy);
    * an assignment that makes the expression evaluate to the same value as before, and does not notify a
      variable that the attachment read, adds no other event (attach.same). -/
theorem attach_legacy (hl : Laws O) (m : Mode) (D : Deps V) (acts : List (Act V)) (hi : i < exprs.length) :
    let r := runWrites O m D b T el exprs sc h acts
    let L := evsOf i r.1.log
    runWrites O m D b T el exprs sc h [] = run O b T el exprs sc h [] ∧
    (∃ s, Runs O el none L s ∧ (r.1.phase = .gone → (∀ x ∈ r.2, x = none) → s = none)) ∧
    ((∀ v, .eval v ∈ L → O.toBoolean v = false) → Evals L) ∧
    (∀ x v y z, L = x ++ .eval v :: (y ++ z) → O.toBoolean v = false →
      (∀ w, .eval w ∈ y → O.toBoolean w = false) → ∀ f t as, .call f t as ∉ y) ∧
    (∀ sets e t v, r.1.phase = .shown →
      (∀ a c, r.1.atts[i]? = some a → a.child = some c → ∀ n ∈ D.fn c.fn, n ∉ changed O m r.1.sc sets) →
      proj i (runWrites O m D b T el exprs sc h (acts ++ [.write sets])).1.log = proj i r.1.log ++ e :: t →
      e.ev = .eval v → O.isStrictlyEqual v (lastEval O L) = true →
      LateIn O (runWrites O m D b T el exprs sc h (acts ++ [.write sets])).1 t) := by
  dsimp only
  refine ⟨rfl, ?_, attach_falsy hl hi _, fun x v y z hx hv hy => ?_, fun sets e t v hs hd ht hev hv => ?_⟩
  · obtain ⟨a, ha, hr⟩ := run_at (runs_rules (O := O) (el := el)) b T hi sc h
      (opsOf O m D b T el (mountPage O b T el exprs sc h).1 acts)
    exact ⟨_, hr, fun hg hn => run_closed T exprs sc h _ hn hg i a ha⟩
  · exact (attach_to_falsy hl hi _ hv hx).2 y z rfl hy
  · rw [runWrites_snoc] at ht ⊢
    refine attach_same hl hi (opsOf O m D b T el (mountPage O b T el exprs sc h).1 acts) hs ?_ ht hev hv
    show (runWrites O m D b T el exprs sc h acts).1.atts[i]?.any _ = false
    cases ha : (runWrites O m D b T el exprs sc h acts).1.atts[i]? with
    | none => rfl
    | some a =>
      show a.child.any _ = false
      cases hc : a.child with
      | none => rfl
      | some c =>
        show (D.fn c.fn).any _ = false
        rw [List.any_eq_false]
        intro n hn hc'
        exact hd a c ha hc n hn (List.contains_iff_mem.mp hc')

/-! ## Where the modes differ -/

/-- In legacy mode an assignment of an object notifies also when it is the object that the variable has
    already (sec-safeequals), and in runes mode it does not. -/
theorem legacy_notifies {v : V} (hv : O.typeOf v = .object) (hr : O.isStrictlyEqual v v = true) :
    notifies O .legacy v v = true ∧ notifies O .runes v v = false := by
  unfold notifies safeEq
  have : (O.typeOf v != .object) = false := by rw [hv]; rfl
  simp [hr, this]

/-- A value that is neither an object (or a function) nor NaN. -/
def Plain (O : JsOracle V H) (v : V) : Prop := O.typeOf v ≠ .object ∧ O.isStrictlyEqual v v = true

/-- The values of a scope satisfy `P`. -/
def ScopeAll (P : V → Prop) (sc : Scope V) : Prop := ∀ q ∈ sc, ∀ v, q.2 = .val v → P v

theorem lookup_mem {β : Type} {n : String} {x : β} : ∀ {l : List (String × β)}, l.lookup n = some x → (n, x) ∈ l
  | [], h => by cases h
  | (k, y) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem notifies_plain {old new : V} (h : Plain O old) : notifies O .legacy old new = notifies O .runes old new := by
  unfold notifies safeEq
  have : (O.typeOf old != .object) = true := by
    cases ht : O.typeOf old <;> first | rfl | exact absurd ht h.1
  simp [h.2, this]

theorem changed_plain {sc : Scope V} (hs : ScopeAll (Plain O) sc) (sets : List (String × V)) :
    changed O .legacy sc sets = changed O .runes sc sets := by
  unfold changed
  congr 1
  funext s
  cases hw : sc.lookup s.1 with
  | none => rfl
  | some x =>
    cases x with
    | val w => simp only [notifies_plain (hs _ (lookup_mem hw) w rfl)]
    | snip _ _ => rfl

theorem assign_all {P : V → Prop} {sets : List (String × V)} (h2 : ∀ q ∈ sets, P q.2) {sc : Scope V}
    (hs : ScopeAll P sc) : ScopeAll P (assign sc sets) := by
  intro q hq v hv
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  split at hv
  · rename_i w hw; cases hv; exact h2 _ (lookup_mem hw)
  · exact hs q' hq' v hv

theorem tearAll_sc (live : Bool) : ∀ (is : List Nat) (p : Page V H), (tearAll O live is p).1.sc = p.sc
  | [], _ => rfl
  | j :: is, p => by
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_sc live is p
    · exact tearAll_sc live is { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs }
    · rfl

theorem remove_sc (live : Bool) (p : Page V H) : (remove O live p).1.sc = p.sc := by
  unfold remove; split
  · rfl
  · exact tearAll_sc live _ _

theorem fail_sc (p : Page V H) (e : Err V) : (fail O b p e).1.sc = p.sc := by
  rcases fail_cases (O := O) b p e with ⟨hs, h⟩ | h <;> rw [h]
  exact remove_sc true p

theorem pass_sc {f : JsHost (HM V H) V H → Att V → H → TR V H} {sel : Nat → Att V → Bool} :
    ∀ (is : List Nat) (p : Page V H), (pass O f sel b is p).1.sc = p.sc
  | [], _ => rfl
  | j :: is, p => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h]
    · exact pass_sc is p
    · exact pass_sc is p
    · exact pass_sc is _
    · exact fail_sc _ e

/-- The scope of the page is the one that the last change gave it. -/
theorem step_sc (p : Page V H) (o : Op V) : (step O b T el p o).1.sc = match o with
    | .change sc _ _ => sc
    | _ => p.sc := by
  cases o with
  | remove => exact remove_sc b p
  | unmount => exact remove_sc false p
  | change sc re rr =>
    unfold step
    dsimp only
    split
    · split
      · exact fail_sc _ _
      · split
        · exact (pass_sc _ _).trans (pass_sc _ _)
        · exact pass_sc _ _
    · rfl

theorem mountPage_sc (exprs : List Js) (sc : Scope V) (h : H) : (mountPage O b T el exprs sc h).1.sc = sc := by
  have h1 : (create O b T exprs sc h).1.sc = sc := by
    unfold create
    split
    · exact fail_sc _ _
    · exact pass_sc _ _
  unfold mountPage
  dsimp only
  split
  · exact (pass_sc _ _).trans h1
  · exact h1

theorem opsOf_modes (D : Deps V) : ∀ (acts : List (Act V)) (p : Page V H), ScopeAll (Plain O) p.sc →
    (∀ sets, .write sets ∈ acts → ∀ q ∈ sets, Plain O q.2) →
    opsOf O .legacy D b T el p acts = opsOf O .runes D b T el p acts
  | [], _, _, _ => rfl
  | x :: xs, p, hp, hx => by
    have ho : opOf O .legacy D p x = opOf O .runes D p x := by
      cases x with
      | write sets => simp only [opOf, changed_plain hp]
      | remove => rfl
      | unmount => rfl
    have hp' : ScopeAll (Plain O) (step O b T el p (opOf O .runes D p x)).1.sc := by
      rw [step_sc]
      cases x with
      | write sets => exact assign_all (hx sets List.mem_cons_self) hp
      | remove => exact hp
      | unmount => exact hp
    rw [opsOf, opsOf, ho, opsOf_modes D xs _ hp' (fun sets hm => hx sets (List.mem_cons_of_mem _ hm))]

/-- **attach.legacy, "as well as in runes mode"**: when the variables of the component have and get only
    values that are neither objects nor NaN, the page in legacy mode is the page in runes mode: the same
    events, exceptions and element. (The attachments themselves are values of the expressions, not of these
    variables. An assignment of the same object is `legacy_notifies`: the expression is evaluated again,
    and if the attachment is the same, nothing else happens, `attach_legacy`.) -/
theorem attach_modes (D : Deps V) (acts : List (Act V)) (hs : ScopeAll (Plain O) sc)
    (ha : ∀ sets, .write sets ∈ acts → ∀ q ∈ sets, Plain O q.2) :
    runWrites O .legacy D b T el exprs sc h acts = runWrites O .runes D b T el exprs sc h acts := by
  unfold runWrites
  rw [opsOf_modes D acts _ (by rw [mountPage_sc]; exact hs) ha]

end SvelteRender.Pkg14ElementDirectives07
