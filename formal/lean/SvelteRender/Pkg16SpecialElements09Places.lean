/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: what a step does at every place of a template.

  * `Live`: a node of the template with its instance, at a place that is shown; `Both`: the same with its
    instances before and after a step, at a place that the step keeps.
  * `ok_stepL`: after a step every instance is the one of the scope of the step (`OkL`): a `<svelte:element>`
    shows the element of the value of its tag expression, or nothing, and its start tag was applied in a
    sequence of scopes that ends with this one (`Made`).
  * `both_step`: at a place that is kept the step does what `stepN` does there, with its acts among those of the
    whole step, and all intros of the elements at the place are its own.
  * `ids_stepL`: elements are never used twice, and a new element has a new number; `bind_stepL`: what the acts
    of a step say to a variable of `bind:this`.
-/
import SvelteRender.Pkg16SpecialElements09Steps

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore
open SvelteRender.Unify.Spread (EK ElS)
open SvelteRender.BindEventsExt.Markup (Obj)

variable {V : Type} {W : World V}

/-! ## The other nodes -/

theorem el_ok {cx : Cx} {sc : Scope V} {ns : Ns} {tag : String} {items : List Item} {kids : List Node}
    {old : Option (Inst V)} {n m : Nat} {i : Inst V} {l : List (Act V)}
    (h : stepN W cx sc (.el ns tag items kids) old n = ⟨.ok i, m, l⟩) :
    ∃ r ks' lk m1, i = .el r.1 ks' ∧ l = lk ++ r.2 ∧
      ((∃ e ks, old = some (.el e ks) ∧ m1 = n ∧ updElem W sc false items e n = ⟨.ok r, n, []⟩ ∧
          stepL W cx sc kids ks m1 = ⟨.ok ks', m, lk⟩) ∨
       (oldEl old = none ∧ m1 = n + 1 ∧ mkElem W cx sc false ns tag items n = ⟨.ok r, n + 1, []⟩ ∧
          stepL W cx sc kids [] m1 = ⟨.ok ks', m, lk⟩)) := by
  rw [stepN] at h
  replace h := bind_ok h
  obtain ⟨r, m1, l1, l2, h1, h, rfl⟩ := h
  replace h := bind_ok h
  obtain ⟨ks', m2, l3, l4, h2, h, rfl⟩ := h
  replace h := bind_ok h
  obtain ⟨u, m3, l5, l6, h3, h, rfl⟩ := h
  replace h3 := emit_ok h3
  obtain ⟨rfl, rfl⟩ := h3
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases ho : oldEl old with
  | none =>
    rw [ho] at h1 h2
    obtain ⟨rfl, rfl, _⟩ := mkElem_ok h1
    exact ⟨r, ks', l3, n + 1, rfl, by simp, .inr ⟨rfl, rfl, h1, h2⟩⟩
  | some p =>
    have : old = some (.el p.1 p.2) := by
      cases old with
      | none => cases ho
      | some j => cases j <;> cases ho; rfl
    rw [ho] at h1 h2
    obtain ⟨rfl, rfl, _⟩ := updElem_ok h1
    exact ⟨r, ks', l3, m1, rfl, by simp, .inl ⟨p.1, p.2, this, rfl, h1, h2⟩⟩

theorem ifb_ok {cx : Cx} {sc : Scope V} {test : Js} {body : List Node} {old : Option (Inst V)} {n m : Nat}
    {i : Inst V} {l : List (Act V)} (h : stepN W cx sc (.ifb test body) old n = ⟨.ok i, m, l⟩) :
    ∃ w, W.C.eval sc test = .ok w ∧
      ((W.C.truthy w = false ∧ i = .ifb false [] ∧ m = n ∧ l = endO W (.ifb test body) old) ∨
       (W.C.truthy w = true ∧ ∃ ks', i = .ifb true ks' ∧
        ((∃ ks, old = some (.ifb true ks) ∧ stepL W cx sc body ks n = ⟨.ok ks', m, l⟩) ∨
         ((∀ ks, old ≠ some (.ifb true ks)) ∧ ∃ f, stepL W ⟨cx.intros, f⟩ sc body [] n = ⟨.ok ks', m, l⟩)))) := by
  rw [stepN] at h
  replace h := bind_ok h
  obtain ⟨w, m1, l1, l2, h1, h, rfl⟩ := h
  replace h1 := lift_ok h1
  obtain ⟨hw, rfl, rfl⟩ := h1
  refine ⟨w, hw, ?_⟩
  have fin : ∀ {cx' : Cx} {ks : List (Inst V)},
      (stepL W cx' sc body ks >>= fun ks' => (pure (.ifb true ks') : M V (Inst V))) m1 = ⟨.ok i, m, l2⟩ →
      ∃ ks', i = .ifb true ks' ∧ stepL W cx' sc body ks m1 = ⟨.ok ks', m, [] ++ l2⟩ := by
    intro cx' ks g
    replace g := bind_ok g
    obtain ⟨ks', m2, l3, l4, h2, g, hl⟩ := g
    replace g := pure_ok g
    obtain ⟨rfl, hm, hl4⟩ := g
    subst hl4 hl hm
    exact ⟨ks', rfl, by rw [List.append_nil]; exact h2⟩
  have gone : (emit (endO W (.ifb test body) old) >>= fun _ => (pure (.ifb false []) : M V (Inst V))) m1 =
      ⟨.ok i, m, l2⟩ → i = .ifb false [] ∧ m = m1 ∧ [] ++ l2 = endO W (.ifb test body) old := by
    intro g
    rw [emit_run, pure_run] at g
    simp only [Res.pre, Res.mk.injEq, Except.ok.injEq, List.append_nil] at g
    exact ⟨g.1.symm, g.2.1.symm, g.2.2.symm⟩
  cases ht : W.C.truthy w with
  | false =>
    rw [ht] at h
    refine .inl ⟨rfl, gone ?_⟩
    rw [← h]
    cases ho : oldIf old with
    | none => rfl
    | some p => obtain ⟨b, ks⟩ := p; cases b <;> rfl
  | true =>
    right
    refine ⟨rfl, ?_⟩
    rw [ht] at h
    clear gone
    rcases old with _ | j
    · obtain ⟨ks', rfl, g⟩ := fin h
      exact ⟨ks', rfl, .inr ⟨fun _ h => by (cases h), _, g⟩⟩
    · rcases j with _ | _ | _ | _ | _ | ⟨b, ks⟩ | _
      case ifb =>
        cases b with
        | true =>
          obtain ⟨ks', rfl, g⟩ := fin h
          exact ⟨ks', rfl, .inl ⟨ks, rfl, g⟩⟩
        | false =>
          obtain ⟨ks', rfl, g⟩ := fin h
          exact ⟨ks', rfl, .inr ⟨fun _ h => by (cases h), _, g⟩⟩
      all_goals
        obtain ⟨ks', rfl, g⟩ := fin h
        exact ⟨ks', rfl, .inr ⟨fun _ h => by (cases h), _, g⟩⟩

theorem bound_ok {cx : Cx} {sc : Scope V} {kids : List Node} {failed : Option (String × List Node)}
    {old : Option (Inst V)} {n m : Nat} {i : Inst V} {l : List (Act V)}
    (h : stepN W cx sc (.bound kids failed) old n = ⟨.ok i, m, l⟩) :
    (∃ ks ks', oldBound old = (none, ks) ∧ i = .bound none ks' ∧ stepL W cx sc kids ks n = ⟨.ok ks', m, l⟩) ∨
    (∃ ks ks' x fs e m1 l1 l2, oldBound old = (none, ks) ∧ failed = some (x, fs) ∧ i = .bound (some e) ks' ∧
      stepL W cx sc kids ks n = ⟨.error (.js e), m1, l1⟩ ∧
      stepL W cx ((x, .val e) :: sc) fs [] m1 = ⟨.ok ks', m, l2⟩ ∧ l = l1.filter Act.isWarn ++ endL W kids ks ++ l2) ∨
    (∃ ks ks' x fs e, old = some (.bound (some e) ks) ∧ failed = some (x, fs) ∧ i = .bound (some e) ks' ∧
      stepL W cx ((x, .val e) :: sc) fs ks n = ⟨.ok ks', m, l⟩) := by
  cases ho : oldBound old with
  | mk f ks =>
    cases f with
    | none =>
      rw [bound_eq W ho] at h
      unfold guarded at h
      cases hk : stepL W cx sc kids ks n with
      | mk val m1 l1 =>
        rw [hk] at h
        cases val with
        | ok ks' =>
          simp only [Res.mk.injEq, Except.ok.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inl ⟨ks, ks', rfl, rfl, hk⟩
        | error err =>
          cases err with
          | model s => cases h
          | js e =>
            cases failed with
            | none => cases h
            | some p =>
              simp only [failStep, Option.map_some, Res.mk.injEq] at h
              obtain ⟨h1, h2, h3⟩ := h
              cases hq : stepL W cx ((p.1, .val e) :: sc) p.2 [] m1 with
              | mk val m2 l2 =>
                rw [hq] at h1 h2 h3
                cases val with
                | error _ => cases h1
                | ok ks' =>
                  cases h1
                  exact .inr (.inl ⟨ks, ks', p.1, p.2, e, m1, l1, l2, rfl, rfl, rfl, hk, by rw [← h2]; exact hq, h3.symm⟩)
    | some e =>
      have hold : old = some (.bound (some e) ks) := by
        cases old with
        | none => cases ho
        | some j => cases j <;> cases ho; rfl
      cases failed with
      | none =>
        rw [stepN.eq_def] at h
        simp only [ho] at h
        cases h
      | some p =>
        rw [stepN.eq_def] at h
        simp only [ho] at h
        replace h := bind_ok h
        obtain ⟨ks', m2, l3, l4, h2, h, rfl⟩ := h
        replace h := pure_ok h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inr (.inr ⟨ks, ks', p.1, p.2, e, hold, rfl, rfl, by rw [List.append_nil]; exact h2⟩)

theorem cons_ok {cx : Cx} {sc : Scope V} {a : Node} {ns : List Node} {is : List (Inst V)} {n m : Nat}
    {js : List (Inst V)} {l : List (Act V)} (h : stepL W cx sc (a :: ns) is n = ⟨.ok js, m, l⟩) :
    ∃ i rest m1 l1 l2, js = i :: rest ∧ l = l1 ++ l2 ∧ stepN W cx sc a is.head? n = ⟨.ok i, m1, l1⟩ ∧
      stepL W cx sc ns is.tail m1 = ⟨.ok rest, m, l2⟩ := by
  rw [stepL] at h
  replace h := bind_ok h
  obtain ⟨i, m1, l1, l2, h1, h, rfl⟩ := h
  replace h := bind_ok h
  obtain ⟨rest, m2, l3, l4, h2, h, rfl⟩ := h
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨i, rest, m1, l1, l3, rfl, by simp, h1, h2⟩

theorem nil_ok {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat} {l : List (Act V)}
    (h : stepL W cx sc [] is n = ⟨.ok js, m, l⟩) : js = [] ∧ m = n ∧ l = [] := by
  rw [stepL] at h
  have := pure_ok h
  exact ⟨this.1.symm, this.2⟩

theorem text_ok {cx : Cx} {sc : Scope V} {ps : List TPart} {old : Option (Inst V)} {n m : Nat} {i : Inst V}
    {l : List (Act V)} (h : stepN W cx sc (.text ps) old n = ⟨.ok i, m, l⟩) :
    ∃ s, textRun W.C sc ps = .ok s ∧ i = .text s ∧ m = n ∧ l = [] := by
  rw [stepN] at h
  replace h := bind_ok h
  obtain ⟨s, m1, l1, l2, h1, h, rfl⟩ := h
  replace h1 := lift_ok h1
  obtain ⟨hs, rfl, rfl⟩ := h1
  replace h := pure_ok h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨s, hs, rfl, rfl, rfl⟩

theorem blank_ok {cx : Cx} {sc : Scope V} {old : Option (Inst V)} {n m : Nat} {i : Inst V} {l : List (Act V)}
    (h : stepN W cx sc .blank old n = ⟨.ok i, m, l⟩) : i = .none ∧ m = n ∧ l = [] := by
  rw [stepN] at h
  have := pure_ok h
  exact ⟨this.1.symm, this.2⟩

/-- The instance that a step keeps of a `<svelte:element>`. -/
theorem sameTag_some {t : String} {old : Option (Inst V)} {e : Elem V} {ks : List (Inst V)}
    (h : sameTag t old = some (e, ks)) : old = some (.on t e ks) := by
  cases old with
  | none => cases h
  | some j =>
    cases j with
    | on t' e' ks' =>
      rw [sameTag] at h
      split at h
      · rename_i ht; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [ht, h.1, h.2]
      · cases h
    | _ => cases h

/-! ## Places -/

/-- A node with its instance, at a place of the fragment `t` that is shown, with the scope at the place. -/
inductive Live : Scope V → List Node → List (Inst V) → Scope V → Node → Inst V → Prop where
  | head {sc : Scope V} {n : Node} {ns : List Node} {i : Inst V} {is : List (Inst V)} : Live sc (n :: ns) (i :: is) sc n i
  | tail {sc sc' : Scope V} {n a : Node} {ns : List Node} {i j : Inst V} {is : List (Inst V)} (h : Live sc ns is sc' n i) :
      Live sc (a :: ns) (j :: is) sc' n i
  | el {sc sc' : Scope V} {ns : Ns} {tag : String} {items : List Item} {kids rest : List Node} {e : Elem V}
      {ks is : List (Inst V)} {n : Node} {i : Inst V} (h : Live sc kids ks sc' n i) :
      Live sc (.el ns tag items kids :: rest) (.el e ks :: is) sc' n i
  | dyn {sc sc' : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids rest : List Node} {t : String} {e : Elem V}
      {ks is : List (Inst V)} {n : Node} {i : Inst V} (h : Live sc kids ks sc' n i) :
      Live sc (.dyn ns te items kids :: rest) (.on t e ks :: is) sc' n i
  | ifb {sc sc' : Scope V} {test : Js} {body rest : List Node} {ks is : List (Inst V)} {n : Node} {i : Inst V}
      (h : Live sc body ks sc' n i) : Live sc (.ifb test body :: rest) (.ifb true ks :: is) sc' n i
  | bound {sc sc' : Scope V} {kids rest : List Node} {failed : Option (String × List Node)} {ks is : List (Inst V)}
      {n : Node} {i : Inst V} (h : Live sc kids ks sc' n i) :
      Live sc (.bound kids failed :: rest) (.bound none ks :: is) sc' n i
  | failed {sc sc' : Scope V} {kids rest fs : List Node} {x : String} {err : V} {ks is : List (Inst V)}
      {n : Node} {i : Inst V} (h : Live ((x, .val err) :: sc) fs ks sc' n i) :
      Live sc (.bound kids (some (x, fs)) :: rest) (.bound (some err) ks :: is) sc' n i

/-- A node with its instances before and after a step, at a place where every node around it is kept: each
    `<svelte:element>` around it has the same tag before and after, each block and boundary shows the same
    content. The scope is the one at the place after the step. -/
inductive Both : Scope V → List Node → List (Inst V) → List (Inst V) → Scope V → Node → Inst V → Inst V → Prop where
  | head {sc : Scope V} {n : Node} {ns : List Node} {i i' : Inst V} {is is' : List (Inst V)} :
      Both sc (n :: ns) (i :: is) (i' :: is') sc n i i'
  | tail {sc sc' : Scope V} {n a : Node} {ns : List Node} {i i' j j' : Inst V} {is is' : List (Inst V)}
      (h : Both sc ns is is' sc' n i i') : Both sc (a :: ns) (j :: is) (j' :: is') sc' n i i'
  | el {sc sc' : Scope V} {ns : Ns} {tag : String} {items : List Item} {kids rest : List Node} {e e' : Elem V}
      {ks ks' is is' : List (Inst V)} {n : Node} {i i' : Inst V} (h : Both sc kids ks ks' sc' n i i') :
      Both sc (.el ns tag items kids :: rest) (.el e ks :: is) (.el e' ks' :: is') sc' n i i'
  | dyn {sc sc' : Scope V} {ns : Ns} {te : Js} {items : List Item} {kids rest : List Node} {t : String} {e e' : Elem V}
      {ks ks' is is' : List (Inst V)} {n : Node} {i i' : Inst V} (h : Both sc kids ks ks' sc' n i i') :
      Both sc (.dyn ns te items kids :: rest) (.on t e ks :: is) (.on t e' ks' :: is') sc' n i i'
  | ifb {sc sc' : Scope V} {test : Js} {body rest : List Node} {ks ks' is is' : List (Inst V)} {n : Node}
      {i i' : Inst V} (h : Both sc body ks ks' sc' n i i') :
      Both sc (.ifb test body :: rest) (.ifb true ks :: is) (.ifb true ks' :: is') sc' n i i'
  | bound {sc sc' : Scope V} {kids rest : List Node} {failed : Option (String × List Node)}
      {ks ks' is is' : List (Inst V)} {n : Node} {i i' : Inst V} (h : Both sc kids ks ks' sc' n i i') :
      Both sc (.bound kids failed :: rest) (.bound none ks :: is) (.bound none ks' :: is') sc' n i i'
  | failed {sc sc' : Scope V} {kids rest fs : List Node} {x : String} {err err' : V} {ks ks' is is' : List (Inst V)}
      {n : Node} {i i' : Inst V} (h : Both ((x, .val err') :: sc) fs ks ks' sc' n i i') :
      Both sc (.bound kids (some (x, fs)) :: rest) (.bound (some err) ks :: is) (.bound (some err') ks' :: is') sc' n i i'

/-! ## The instance of a scope -/

/-- The start tag `items` was applied to an element with the facts `E`, first to a new one and then again in
    later scopes; `sc` is the last one, and the last three are what it left. -/
inductive Made (W : World V) (dyn : Bool) (E : EK) (items : List Item) :
    Scope V → ElS V → Obj V → EData V → Prop where
  | new {sc : Scope V} {s : ElS V} {o : Obj V} {d : EData V}
      (h : applyTag W dyn E sc items ElS.init [] = .ok (s, o, d)) : Made W dyn E items sc s o d
  | again {sc0 sc : Scope V} {s0 s : ElS V} {o0 o : Obj V} {d0 d : EData V} (h0 : Made W dyn E items sc0 s0 o0 d0)
      (h : applyTag W dyn E sc items s0 o0 = .ok (s, o, d)) : Made W dyn E items sc s o d

mutual
/-- The instance is that of the node in the scope `sc`. -/
def OkN (W : World V) (sc : Scope V) : Node → Inst V → Prop
  | .text ps, i => ∃ s, textRun W.C sc ps = .ok s ∧ i = .text s
  | .blank, i => i = .none
  | .el ns tag items kids, i => ∃ e ks, i = .el e ks ∧ e.ns = ns ∧ e.tag = tag ∧
      Made W false (W.facts ns tag) items sc e.els e.prev e.data ∧ OkL W sc kids ks
  | .dyn ns te items kids, i => ∃ v, W.C.eval sc te = .ok v ∧
      ((W.C.truthy v = false ∧ i = .off) ∨
       ∃ t e ks, W.C.truthy v = true ∧ W.C.string? v = some t ∧ W.valid t = true ∧ i = .on t e ks ∧
        e.ns = creationNs ns t ∧ e.tag = localName ns t ∧
        Made W true (madeFacts W ns t) items sc e.els e.prev e.data ∧ OkL W sc kids ks)
  | .ifb test body, i => ∃ w, W.C.eval sc test = .ok w ∧
      ((W.C.truthy w = false ∧ i = .ifb false []) ∨ (W.C.truthy w = true ∧ ∃ ks, i = .ifb true ks ∧ OkL W sc body ks))
  | .bound kids none, i => ∃ ks, i = .bound none ks ∧ OkL W sc kids ks
  | .bound kids (some (x, fs)), i => (∃ ks, i = .bound none ks ∧ OkL W sc kids ks) ∨
      ∃ e ks, i = .bound (some e) ks ∧ OkL W ((x, .val e) :: sc) fs ks
/-- The instances are those of the nodes in the scope `sc`. -/
def OkL (W : World V) (sc : Scope V) : List Node → List (Inst V) → Prop
  | [], is => is = []
  | n :: ns, is => ∃ i rest, is = i :: rest ∧ OkN W sc n i ∧ OkL W sc ns rest
end

/-- The instances before a step: none, or those of an earlier scope. -/
def OldL (W : World V) (ns : List Node) (is : List (Inst V)) : Prop := is = [] ∨ ∃ sc, OkL W sc ns is

/-- The instance of a node before a step. -/
def OldN (W : World V) (n : Node) (old : Option (Inst V)) : Prop := ∀ i ∈ old, ∃ sc, OkN W sc n i

theorem OldL.cons {n : Node} {ns : List Node} {is : List (Inst V)} (h : OldL W (n :: ns) is) :
    OldN W n is.head? ∧ OldL W ns is.tail := by
  rcases h with rfl | ⟨sc, h⟩
  · exact ⟨fun _ h => by (cases h), .inl rfl⟩
  · rw [OkL] at h
    obtain ⟨i, rest, rfl, h1, h2⟩ := h
    exact ⟨fun j hj => by cases hj; exact ⟨sc, h1⟩, .inr ⟨sc, h2⟩⟩

theorem oldBound_none {old : Option (Inst V)} {ks : List (Inst V)} (h : oldBound old = (none, ks)) :
    old = some (.bound none ks) ∨ ks = [] := by
  cases old with
  | none => cases h; exact .inr rfl
  | some j => cases j <;> cases h <;> first | exact .inl rfl | exact .inr rfl

mutual
/-- **After a step the instance is that of the scope** of the step, whatever it was before. -/
theorem ok_stepN : ∀ (a : Node) {cx : Cx} {sc : Scope V} {old : Option (Inst V)} {n m : Nat} {i : Inst V}
    {l : List (Act V)}, OldN W a old → stepN W cx sc a old n = ⟨.ok i, m, l⟩ → OkN W sc a i
  | .text ps, _, _, _, _, _, _, _, _, h => by
    obtain ⟨s, hs, rfl, _⟩ := text_ok h
    rw [OkN]; exact ⟨s, hs, rfl⟩
  | .blank, _, _, _, _, _, _, _, _, h => by
    obtain ⟨rfl, _⟩ := blank_ok h
    rw [OkN]
  | .el ns tag items kids, _, sc, _, _, _, _, _, ho, h => by
    replace h := el_ok h
    obtain ⟨r, ks', lk, m1, rfl, rfl, h⟩ := h
    rw [OkN]
    rcases h with ⟨e, ks, rfl, _, hu, hk⟩ | ⟨_, _, hu, hk⟩
    · obtain ⟨sc0, hs⟩ := ho _ rfl
      rw [OkN] at hs
      obtain ⟨_, _, he, hns, htg, hM, hL⟩ := hs
      cases he
      obtain ⟨_, _, _, h1, h2, h3, _⟩ := updElem_ok hu
      rw [hns, htg] at h3
      exact ⟨r.1, ks', rfl, by rw [h1, hns], by rw [h2, htg], .again hM h3, ok_stepL kids (.inr ⟨sc0, hL⟩) hk⟩
    · obtain ⟨_, _, _, h1, h2, h3, _⟩ := mkElem_ok hu
      exact ⟨r.1, ks', rfl, h1, h2, .new h3, ok_stepL kids (.inl rfl) hk⟩
  | .dyn ns te items kids, _, sc, _, _, _, _, _, ho, h => by
    replace h := dyn_cases h
    obtain ⟨v, hv, h⟩ := h
    rw [OkN]
    refine ⟨v, hv, ?_⟩
    rcases h with ⟨ht, rfl, _⟩ | ⟨t, ht, hs, h⟩
    · exact .inl ⟨ht, rfl⟩
    · right
      rcases h with ⟨e, ks, r, ks', lk, hold, rfl, hu, hk, _⟩ | ⟨r, ks', lk, _, hvl, rfl, hu, hk, _⟩
      · obtain ⟨sc0, hs0⟩ := ho _ (sameTag_some hold)
        rw [OkN] at hs0
        obtain ⟨_, _, h0 | ⟨t0, _, _, _, _, hvl, he, hns, htg, hM, hL⟩⟩ := hs0
        · cases h0.2
        cases he
        obtain ⟨_, _, _, h1, h2, h3, _⟩ := updElem_ok hu
        rw [hns, htg] at h3
        exact ⟨t, r.1, ks', ht, hs, hvl, rfl, by rw [h1, hns], by rw [h2, htg], .again hM h3,
          ok_stepL kids (.inr ⟨sc0, hL⟩) hk⟩
      · obtain ⟨_, _, _, h1, h2, h3, _⟩ := mkElem_ok hu
        exact ⟨t, r.1, ks', ht, hs, hvl, rfl, h1, h2, .new h3, ok_stepL kids (.inl rfl) hk⟩
  | .ifb test body, _, sc, _, _, _, _, _, ho, h => by
    replace h := ifb_ok h
    obtain ⟨w, hw, h⟩ := h
    rw [OkN]
    refine ⟨w, hw, ?_⟩
    rcases h with ⟨ht, rfl, _⟩ | ⟨ht, ks', rfl, ⟨ks, rfl, hk⟩ | ⟨_, _, hk⟩⟩
    · exact .inl ⟨ht, rfl⟩
    · obtain ⟨sc0, hs0⟩ := ho _ rfl
      rw [OkN] at hs0
      obtain ⟨_, _, h0 | ⟨_, _, he, hL⟩⟩ := hs0
      · cases h0.2
      cases he
      exact .inr ⟨ht, ks', rfl, ok_stepL body (.inr ⟨sc0, hL⟩) hk⟩
    · exact .inr ⟨ht, ks', rfl, ok_stepL body (.inl rfl) hk⟩
  | .bound kids none, _, sc, _, _, _, _, _, ho, h => by
    rw [OkN]
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩
    · refine ⟨ks', rfl, ok_stepL kids ?_ hk⟩
      rcases oldBound_none hold with rfl | rfl
      · obtain ⟨sc0, hs0⟩ := ho _ rfl
        rw [OkN] at hs0
        obtain ⟨_, he, hL⟩ := hs0
        cases he
        exact .inr ⟨sc0, hL⟩
      · exact .inl rfl
    · cases hf
    · cases hf
  | .bound kids (some (x, fs)), _, sc, _, _, _, _, _, ho, h => by
    rw [OkN]
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨ks, ks', _, _, e, _, _, _, _, hf, rfl, _, hk, _⟩ |
      ⟨ks, ks', _, _, e, rfl, hf, rfl, hk⟩
    · refine .inl ⟨ks', rfl, ok_stepL kids ?_ hk⟩
      rcases oldBound_none hold with rfl | rfl
      · obtain ⟨sc0, hs0⟩ := ho _ rfl
        rw [OkN] at hs0
        rcases hs0 with ⟨_, he, hL⟩ | ⟨_, _, he, _⟩ <;> cases he
        exact .inr ⟨sc0, hL⟩
      · exact .inl rfl
    · cases hf
      exact .inr ⟨e, ks', rfl, ok_stepL fs (.inl rfl) hk⟩
    · cases hf
      obtain ⟨sc0, hs0⟩ := ho _ rfl
      rw [OkN] at hs0
      rcases hs0 with ⟨_, he, _⟩ | ⟨_, _, he, hL⟩ <;> cases he
      exact .inr ⟨e, ks', rfl, ok_stepL fs (.inr ⟨_, hL⟩) hk⟩
/-- After a step the instances of a fragment are those of the scope. -/
theorem ok_stepL : ∀ (t : List Node) {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat}
    {l : List (Act V)}, OldL W t is → stepL W cx sc t is n = ⟨.ok js, m, l⟩ → OkL W sc t js
  | [], _, _, _, _, _, _, _, _, h => by rw [OkL]; exact (nil_ok h).1
  | a :: ns, _, _, _, _, _, _, _, ho, h => by
    obtain ⟨i, rest, m1, l1, l2, rfl, rfl, h1, h2⟩ := cons_ok h
    rw [OkL]
    exact ⟨i, rest, rfl, ok_stepN a ho.cons.1 h1, ok_stepL ns ho.cons.2 h2⟩
end

/-- Every node at a place that is shown has the instance of the scope at the place. -/
theorem Live.ok {sc sc' : Scope V} {t : List Node} {is : List (Inst V)} {n : Node} {i : Inst V}
    (h : Live sc t is sc' n i) : OkL W sc t is → OkN W sc' n i := by
  induction h with
  | head => intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he; exact h
  | tail _ ih => intro ho; rw [OkL] at ho; obtain ⟨_, _, he, _, h⟩ := ho; cases he; exact ih h
  | el _ ih =>
    intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he
    rw [OkN] at h; obtain ⟨_, _, he, _, _, _, h⟩ := h; cases he; exact ih h
  | dyn _ ih =>
    intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he
    rw [OkN] at h; obtain ⟨_, _, h | ⟨_, _, _, _, _, _, he, _, _, _, h⟩⟩ := h
    · cases h.2
    · cases he; exact ih h
  | ifb _ ih =>
    intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he
    rw [OkN] at h; obtain ⟨_, _, h | ⟨_, _, he, h⟩⟩ := h
    · cases h.2
    · cases he; exact ih h
  | @bound _ _ _ _ failed _ _ _ _ _ ih =>
    intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he
    cases failed with
    | none => rw [OkN] at h; obtain ⟨_, he, h⟩ := h; cases he; exact ih h
    | some p => rw [OkN] at h; rcases h with ⟨_, he, h⟩ | ⟨_, _, he, _⟩ <;> cases he; exact ih h
  | failed _ ih =>
    intro ho; rw [OkL] at ho; obtain ⟨_, _, he, h, _⟩ := ho; cases he
    rw [OkN] at h; rcases h with ⟨_, he, _⟩ | ⟨_, _, he, h⟩ <;> cases he; exact ih h

/-! ## The numbers of the elements -/

mutual
/-- The numbers of the elements of an instance. -/
def idsN : Inst V → List Nat
  | .el e ks | .on _ e ks => e.id :: idsL ks
  | .ifb _ ks | .bound _ ks => idsL ks
  | _ => []
/-- The numbers of the elements of a fragment. -/
def idsL : List (Inst V) → List Nat
  | [] => []
  | i :: is => idsN i ++ idsL is
end

/-- The numbers of the elements of a node that may have no instance. -/
def idsO : Option (Inst V) → List Nat
  | some i => idsN i
  | none => []

theorem idsL_split (is : List (Inst V)) : idsL is = idsO is.head? ++ idsL is.tail := by
  cases is with
  | nil => rfl
  | cons i is => rfl

/-- How often a number occurs after a step from `n` to `m`: a number below `n` as often as before, a new one
    once at most. -/
def cap (n m c x : Nat) : Nat := if x < n then c else if x < m then 1 else 0

theorem cap_add {n m1 m a b c1 c2 x : Nat} (h1 : n ≤ m1) (h2 : m1 ≤ m) (ha : a ≤ cap n m1 c1 x)
    (hb : b ≤ cap m1 m c2 x) (hc : n ≤ x → c2 = 0) : a + b ≤ cap n m (c1 + c2) x := by
  unfold cap at *
  by_cases k1 : x < n <;> by_cases k2 : x < m1 <;> by_cases k3 : x < m <;>
    simp only [k1, k2, k3, ite_true, ite_false] at ha hb ⊢ <;> omega

theorem cap_zero {n m c x a : Nat} (h : a ≤ cap n m 0 x) : a ≤ cap n m c x := by
  unfold cap at *
  by_cases k1 : x < n <;> by_cases k3 : x < m <;> simp only [k1, k3, ite_true, ite_false] at h ⊢ <;> omega

theorem cap_new {n m a x : Nat} (hm : n + 1 ≤ m) (h : a ≤ cap (n + 1) m 0 x) :
    (if n = x then 1 else 0) + a ≤ cap n m 0 x := by
  unfold cap at *
  by_cases k0 : n = x
  · rw [ite_eq_left k0]
    by_cases k1 : x < n <;> by_cases k2 : x < n + 1 <;> by_cases k3 : x < m <;>
      simp only [k1, k2, k3, ite_true, ite_false] at h ⊢ <;> omega
  · rw [ite_eq_right k0]
    by_cases k1 : x < n <;> by_cases k2 : x < n + 1 <;> by_cases k3 : x < m <;>
      simp only [k1, k2, k3, ite_true, ite_false] at h ⊢ <;> omega

theorem count_le_of_lt {l : List Nat} {n x : Nat} (h : ∀ y ∈ l, y < n) (hx : n ≤ x) : l.count x = 0 :=
  List.count_eq_zero.mpr fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h x hm) hx)

/-- Every computation of a step only makes the next number larger. -/
def Mono {α : Type} (x : M V α) : Prop := ∀ n, n ≤ (x n).next

theorem Mono.bind {α β : Type} {x : M V α} {f : α → M V β} (hx : Mono x) (hf : ∀ a, Mono (f a)) : Mono (x >>= f) := by
  intro n
  cases h : x n with
  | mk val m l =>
    have hn := hx n
    rw [h] at hn
    cases val with
    | error e => rw [bind_of_err h]; exact hn
    | ok a => rw [bind_of_ok h]; exact Nat.le_trans hn (hf a m)

theorem Mono.lift {α : Type} (x : R V α) : Mono (lift x) := fun _ => Nat.le_refl _
theorem Mono.emit (l : List (Act V)) : Mono (emit l) := fun _ => Nat.le_refl _
theorem Mono.pure {α : Type} (a : α) : Mono (Pure.pure a : M V α) := fun _ => Nat.le_refl _
theorem Mono.mk (cx : Cx) (sc : Scope V) (dyn : Bool) (ns : Ns) (tag : String) (items : List Item) :
    Mono (mkElem W cx sc dyn ns tag items) :=
  .bind (fun n => Nat.le_succ n) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
theorem Mono.upd (sc : Scope V) (dyn : Bool) (items : List Item) (e : Elem V) : Mono (updElem W sc dyn items e) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _

theorem Mono.guarded {r : M V (List (Inst V))} {ends : List (Act V)} {fail : Option (V → M V (List (Inst V)))}
    (hr : Mono r) (hf : ∀ f ∈ fail, ∀ e, Mono (f e)) : Mono (guarded r ends fail) := by
  intro n
  have hn := hr n
  unfold Pkg16SpecialElements09.guarded
  cases h : r n with
  | mk val m l =>
    rw [h] at hn
    cases val with
    | ok ks => exact hn
    | error e =>
      cases e with
      | model s => exact hn
      | js e =>
        cases fail with
        | none => exact hn
        | some f => exact Nat.le_trans hn (hf f rfl e m)

mutual
theorem mono_stepN : ∀ (a : Node) (cx : Cx) (sc : Scope V) (old : Option (Inst V)), Mono (stepN W cx sc a old)
  | .text ps, _, _, _ => by rw [stepN]; exact .bind (.lift _) fun _ => .pure _
  | .blank, _, _, _ => by rw [stepN]; exact .pure _
  | .el ns tag items kids, cx, sc, old => by
    rw [stepN]
    refine .bind ?_ fun _ => .bind (mono_stepL kids _ _ _) fun _ => .bind (.emit _) fun _ => .pure _
    unfold elemStep
    split
    · exact .upd _ _ _ _
    · exact .mk _ _ _ _ _ _
  | .dyn ns te items kids, cx, sc, old => by
    rw [stepN]
    refine .bind (.lift _) fun v => .bind ?_ fun _ => ?_
    · unfold checkThis; split
      · exact .lift _
      · exact .pure _
    · split
      · split
        · exact .lift _
        · split
          · exact .bind (.upd _ _ _ _) fun _ => .bind (.emit _) fun _ => .bind (mono_stepL kids _ _ _) fun _ => .pure _
          · refine .bind (.emit _) fun _ => .bind (.emit _) fun _ => .bind ?_ fun _ => .bind (.mk _ _ _ _ _ _) fun _ =>
              .bind (.emit _) fun _ => .bind (mono_stepL kids _ _ _) fun _ => .pure _
            unfold checkName; split
            · exact .pure _
            · exact .lift _
      · exact .bind (.emit _) fun _ => .pure _
  | .ifb test body, cx, sc, old => by
    rw [stepN]
    refine .bind (.lift _) fun v => ?_
    split
    · exact .bind (mono_stepL body _ _ _) fun _ => .pure _
    · exact .bind (mono_stepL body _ _ _) fun _ => .pure _
    · exact .bind (mono_stepL body _ _ _) fun _ => .pure _
    · exact .bind (.emit _) fun _ => .pure _
  | .bound kids none, cx, sc, old => by
    rw [stepN.eq_def]
    dsimp only
    split
    · rename_i h; cases h
    · exact .lift _
    · rename_i h; cases h
    · exact .guarded (mono_stepL kids _ _ _) fun _ h => by cases h
  | .bound kids (some (x, fs)), cx, sc, old => by
    rw [stepN.eq_def]
    dsimp only
    split
    · rename_i h; cases h; exact .bind (mono_stepL fs _ _ _) fun _ => .pure _
    · exact .lift _
    · rename_i h; cases h
      exact .guarded (mono_stepL kids _ _ _) fun _ h e => by cases h; exact mono_stepL fs _ _ _
    · rename_i h; cases h
theorem mono_stepL : ∀ (t : List Node) (cx : Cx) (sc : Scope V) (is : List (Inst V)), Mono (stepL W cx sc t is)
  | [], _, _, _ => by rw [stepL]; exact .pure _
  | a :: ns, _, _, _ => by
    rw [stepL]
    exact .bind (mono_stepN a _ _ _) fun _ => .bind (mono_stepL ns _ _ _) fun _ => .pure _
end

theorem mono_ok {α : Type} {x : M V α} (h : Mono x) {n m : Nat} {v : Except (Err V) α} {l : List (Act V)}
    (hx : x n = ⟨v, m, l⟩) : n ≤ m := by
  have := h n
  rw [hx] at this
  exact this

theorem oldBound_ids {old : Option (Inst V)} {f : Option V} {ks : List (Inst V)} (h : oldBound old = (f, ks)) :
    idsL ks = idsO old ∨ ks = [] := by
  cases old with
  | none => cases h; exact .inr rfl
  | some j => cases j <;> cases h <;> first | exact .inl rfl | exact .inr rfl

mutual
/-- **The numbers after a step**: an element that was there before occurs as often as before at most, and a new
    element has a number that was not used. -/
theorem ids_stepN : ∀ (a : Node) {cx : Cx} {sc : Scope V} {old : Option (Inst V)} {n m : Nat} {i : Inst V}
    {l : List (Act V)}, (∀ x ∈ idsO old, x < n) → stepN W cx sc a old n = ⟨.ok i, m, l⟩ →
    ∀ x, (idsN i).count x ≤ cap n m ((idsO old).count x) x
  | .text ps, _, _, _, _, _, _, _, _, h => by obtain ⟨s, _, rfl, _⟩ := text_ok h; intro x; simp [idsN]
  | .blank, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _⟩ := blank_ok h; intro x; simp [idsN]
  | .el ns tag items kids, _, _, _, n, m, _, _, ho, h => by
    replace h := el_ok h
    obtain ⟨r, ks', lk, m1, rfl, rfl, h⟩ := h
    intro x
    rcases h with ⟨e, ks, rfl, rfl, hu, hk⟩ | ⟨_, rfl, hu, hk⟩
    · obtain ⟨_, _, hid, _⟩ := updElem_ok hu
      have := ids_stepL kids (fun x hx => ho x (List.mem_cons_of_mem _ hx)) hk x
      have h0 := ho e.id (List.mem_cons_self ..)
      simp only [idsN, idsO, List.count_cons, hid, beq_iff_eq]
      unfold cap at *
      split at this <;> split <;> simp_all <;> omega
    · obtain ⟨_, _, hid, _⟩ := mkElem_ok hu
      have h1 := ids_stepL kids (is := []) (fun x hx => by cases hx) hk x
      simp only [idsN, List.count_cons, hid, beq_iff_eq]
      rw [Nat.add_comm]
      exact cap_zero (cap_new (mono_ok (mono_stepL kids _ _ _) hk) h1)
  | .dyn ns te items kids, _, _, old, n, m, _, _, ho, h => by
    replace h := dyn_cases h
    obtain ⟨v, _, h⟩ := h
    intro x
    rcases h with ⟨_, rfl, _⟩ | ⟨t, _, _, h⟩
    · simp [idsN]
    · rcases h with ⟨e, ks, r, ks', lk, hold, rfl, hu, hk, _⟩ | ⟨r, ks', lk, _, _, rfl, hu, hk, _⟩
      · rw [sameTag_some hold] at ho ⊢
        obtain ⟨_, _, hid, _⟩ := updElem_ok hu
        have := ids_stepL kids (fun x hx => ho x (List.mem_cons_of_mem _ hx)) hk x
        have h0 := ho e.id (List.mem_cons_self ..)
        simp only [idsN, idsO, List.count_cons, hid, beq_iff_eq]
        unfold cap at *
        split at this <;> split <;> simp_all <;> omega
      · obtain ⟨_, _, hid, _⟩ := mkElem_ok hu
        have h1 := ids_stepL kids (is := []) (fun x hx => by cases hx) hk x
        simp only [idsN, List.count_cons, hid, beq_iff_eq]
        rw [Nat.add_comm]
        exact cap_zero (cap_new (mono_ok (mono_stepL kids _ _ _) hk) h1)
  | .ifb test body, _, _, _, n, m, _, _, ho, h => by
    replace h := ifb_ok h
    obtain ⟨w, _, h⟩ := h
    intro x
    rcases h with ⟨_, rfl, _⟩ | ⟨_, ks', rfl, ⟨ks, rfl, hk⟩ | ⟨_, _, hk⟩⟩
    · simp [idsN, idsL]
    · exact ids_stepL body ho hk x
    · exact cap_zero (ids_stepL body (is := []) (fun x hx => by cases hx) hk x)
  | .bound kids none, _, _, old, n, m, _, _, ho, h => by
    intro x
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩
    · rcases oldBound_ids hold with he | rfl
      · rw [← he] at ho ⊢; exact ids_stepL kids ho hk x
      · exact cap_zero (ids_stepL kids (is := []) (fun x hx => by cases hx) hk x)
    · cases hf
    · cases hf
  | .bound kids (some (x', fs)), _, _, old, n, m, _, _, ho, h => by
    intro x
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨ks, ks', _, _, e, m1, _, _, _, hf, rfl, h1, hk, _⟩ |
      ⟨ks, ks', _, _, e, rfl, hf, rfl, hk⟩
    · rcases oldBound_ids hold with he | rfl
      · rw [← he] at ho ⊢; exact ids_stepL kids ho hk x
      · exact cap_zero (ids_stepL kids (is := []) (fun x hx => by cases hx) hk x)
    · cases hf
      have h2 := ids_stepL fs (is := []) (fun x hx => by cases hx) hk x
      have h3 := mono_ok (mono_stepL kids _ _ _) h1
      refine cap_zero (Nat.le_trans h2 ?_)
      show cap m1 m 0 x ≤ _
      unfold cap
      repeat' split
      all_goals omega
    · cases hf
      exact ids_stepL fs ho hk x
/-- The numbers of a fragment after a step. -/
theorem ids_stepL : ∀ (t : List Node) {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat}
    {l : List (Act V)}, (∀ x ∈ idsL is, x < n) → stepL W cx sc t is n = ⟨.ok js, m, l⟩ →
    ∀ x, (idsL js).count x ≤ cap n m ((idsL is).count x) x
  | [], _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _⟩ := nil_ok h; intro x; simp [idsL]
  | a :: ns, _, _, is, _, n, m, _, ho, h => by
    obtain ⟨i, rest, m1, l1, l2, rfl, rfl, h1, h2⟩ := cons_ok h
    have hm := mono_ok (mono_stepN a _ _ _) h1
    rw [idsL_split is] at ho ⊢
    have ho2 : ∀ x ∈ idsL is.tail, x < n := fun x hx => ho x (List.mem_append_right _ hx)
    intro x
    simp only [idsL, List.count_append]
    exact cap_add hm (mono_ok (mono_stepL ns _ _ _) h2)
      (ids_stepN a (fun x hx => ho x (List.mem_append_left _ hx)) h1 x)
      (ids_stepL ns (fun x hx => Nat.lt_of_lt_of_le (ho2 x hx) hm) h2 x) (count_le_of_lt ho2)
end

/-! ## Intros -/

theorem dirNew_intro {cx : Cx} {sc : Scope V} {id : Nat} : ∀ {items : List Item} {r : List (Eff V) × List (Act V)},
    dirNew W cx sc id items = .ok r → (∀ x f, .intro x f ∈ r.2 → x = id ∧ cx.intros = true) ∧
      ∀ f g, .intro f g ∈ items → cx.intros = true → (g = true ∨ cx.first = false) →
        ∃ v, W.C.eval sc f = .ok v ∧ .intro id v ∈ r.2
  | [], r, h => by
    cases h; exact ⟨fun _ _ h => by (cases h), fun _ _ h => by (cases h)⟩
  | i :: is, r, h => by
    unfold dirNew at h
    obtain ⟨a, h1, h⟩ := R.bind_ok h
    obtain ⟨as, h2, h⟩ := R.bind_ok h
    cases h
    obtain ⟨ih1, ih2⟩ := dirNew_intro h2
    constructor
    · intro x f hm
      rcases List.mem_append.mp hm with hm | hm
      · cases i with
        | tag _ => cases h1; cases hm
        | use f a =>
          unfold dirNew1 at h1
          obtain ⟨_, _, h1⟩ := R.bind_ok h1
          obtain ⟨_, _, h1⟩ := R.bind_ok h1
          cases h1
          simp only at hm
          split at hm
          · cases hm
          · simp at hm
        | attach e =>
          unfold dirNew1 at h1
          obtain ⟨_, _, h1⟩ := R.bind_ok h1
          cases h1
          simp only at hm
          split at hm
          · simp at hm
          · cases hm
        | bindThis x => cases h1; simp at hm
        | intro f g =>
          unfold dirNew1 at h1
          obtain ⟨_, _, h1⟩ := R.bind_ok h1
          cases h1
          simp only at hm
          split at hm
          · rename_i hc
            simp only [List.mem_singleton, Act.intro.injEq] at hm
            simp only [Bool.and_eq_true] at hc
            exact ⟨hm.1, hc.1⟩
          · cases hm
      · exact ih1 x f hm
    · intro f g hm hi hg
      rcases List.mem_cons.mp hm with rfl | hm
      · unfold dirNew1 at h1
        obtain ⟨v, hv, h1⟩ := R.bind_ok h1
        cases h1
        refine ⟨v, hv, List.mem_append_left _ ?_⟩
        have : (cx.intros && (g || !cx.first)) = true := by
          rcases hg with rfl | hg
          · simp [hi]
          · simp [hi, hg]
        simp [this]
      · obtain ⟨v, hv, h⟩ := ih2 f g hm hi hg
        exact ⟨v, hv, List.mem_append_right _ h⟩

theorem dirUpd_acts {P : Act V → Prop} (h1 : ∀ i f a, P (.update i f a)) (h2 : ∀ i f, P (.detach i f))
    (h3 : ∀ i f, P (.attach i f)) {sc : Scope V} {id : Nat} : ∀ {items : List Item} {es : List (Eff V)}
    {r : List (Eff V) × List (Act V)}, dirUpd W sc id items es = .ok r → ∀ a ∈ r.2, P a
  | [], _, _, h, a, ha => by unfold dirUpd at h; cases h; cases ha
  | _ :: _, [], _, h, a, ha => by unfold dirUpd at h; cases h; cases ha
  | i :: is, e :: es, r, h, a, ha => by
    unfold dirUpd at h
    obtain ⟨b, hb, h⟩ := R.bind_ok h
    obtain ⟨bs, hbs, h⟩ := R.bind_ok h
    cases h
    rcases List.mem_append.mp ha with ha | ha
    · unfold dirUpd1 at hb
      split at hb
      · obtain ⟨_, _, hb⟩ := R.bind_ok hb
        cases hb
        simp only at ha
        split at ha
        · cases ha
        · simp only [List.mem_singleton] at ha; subst ha; exact h1 _ _ _
      · obtain ⟨_, _, hb⟩ := R.bind_ok hb
        cases hb
        split at ha
        · cases ha
        · simp only [List.mem_append] at ha
          rcases ha with ha | ha <;> split at ha <;>
            first | (simp only [List.mem_singleton] at ha; subst ha; first | exact h2 _ _ | exact h3 _ _) | cases ha
      · cases hb; cases ha
    · exact dirUpd_acts h1 h2 h3 hbs a ha

/-- The kinds of acts of teardowns. -/
def Act.isEnd : Act V → Bool
  | .destroy .. | .detach .. | .unbind .. => true
  | _ => false

theorem dirEnd_isEnd {id : Nat} : ∀ {items : List Item} {es : List (Eff V)}, ∀ a ∈ dirEnd W id items es, a.isEnd = true
  | [], _, a, ha => by cases ha
  | i :: is, es, a, ha => by
    rcases List.mem_append.mp ha with ha | ha
    · unfold dirEnd1 at ha
      split at ha
      · split at ha
        · cases ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
      · split at ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · cases ha
      · simp only [List.mem_singleton] at ha; subst ha; rfl
      · cases ha
    · exact dirEnd_isEnd a ha

mutual
theorem endN_isEnd : ∀ (n : Node) (i : Inst V), ∀ a ∈ endN W n i, a.isEnd = true
  | .el _ _ items kids, .el e ks, a, ha => by
    rw [endN] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact endL_isEnd kids ks a ha
    · exact dirEnd_isEnd a ha
  | .dyn _ _ items kids, .on _ e ks, a, ha => by
    rw [endN] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact dirEnd_isEnd a ha
    · exact endL_isEnd kids ks a ha
  | .ifb _ body, .ifb true ks, a, ha => by rw [endN] at ha; exact endL_isEnd body ks a ha
  | .ifb _ _, .ifb false _, a, ha => by simp [endN] at ha
  | .bound kids _, .bound none ks, a, ha => by rw [endN] at ha; exact endL_isEnd kids ks a ha
  | .bound _ (some (_, fs)), .bound (some _) ks, a, ha => by rw [endN] at ha; exact endL_isEnd fs ks a ha
  | .bound _ none, .bound (some _) _, a, ha => by simp [endN] at ha
  | .text _, i, a, ha | .blank, i, a, ha => by simp [endN] at ha
  | .el .., .text _, a, ha | .el .., .none, a, ha | .el .., .off, a, ha | .el .., .on .., a, ha
  | .el .., .ifb .., a, ha | .el .., .bound .., a, ha => by simp [endN] at ha
  | .dyn .., .text _, a, ha | .dyn .., .none, a, ha | .dyn .., .off, a, ha | .dyn .., .el .., a, ha
  | .dyn .., .ifb .., a, ha | .dyn .., .bound .., a, ha => by simp [endN] at ha
  | .ifb .., .text _, a, ha | .ifb .., .none, a, ha | .ifb .., .off, a, ha | .ifb .., .el .., a, ha
  | .ifb .., .on .., a, ha | .ifb .., .bound .., a, ha => by simp [endN] at ha
  | .bound .., .text _, a, ha | .bound .., .none, a, ha | .bound .., .off, a, ha | .bound .., .el .., a, ha
  | .bound .., .on .., a, ha | .bound .., .ifb .., a, ha => by simp [endN] at ha
theorem endL_isEnd : ∀ (t : List Node) (is : List (Inst V)), ∀ a ∈ endL W t is, a.isEnd = true
  | [], _, a, ha => by simp [endL] at ha
  | _ :: _, [], a, ha => by simp [endL] at ha
  | n :: ns, i :: is, a, ha => by
    rw [endL] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact endN_isEnd n i a ha
    · exact endL_isEnd ns is a ha
end

theorem endO_isEnd (n : Node) (o : Option (Inst V)) : ∀ a ∈ endO W n o, a.isEnd = true := by
  cases o with
  | none => intro a ha; cases ha
  | some i => exact endN_isEnd n i

theorem voidActs_isWarn {first : Bool} {t : String} {kids : List Node} : ∀ a ∈ voidActs W first t kids, a.isWarn = true := by
  intro a ha
  unfold voidActs at ha
  split at ha
  · simp only [List.mem_singleton] at ha; subst ha; rfl
  · cases ha

mutual
/-- The intros of a step are those of elements that it made, and there are none when IntrosEnabled is false. -/
theorem intro_stepN : ∀ (a : Node) {cx : Cx} {sc : Scope V} {old : Option (Inst V)} {n m : Nat} {i : Inst V}
    {l : List (Act V)}, stepN W cx sc a old n = ⟨.ok i, m, l⟩ → ∀ x f, .intro x f ∈ l → x ∈ idsN i ∧ cx.intros = true
  | .text ps, _, _, _, _, _, _, _, h, x, f, hx => by obtain ⟨_, _, _, _, rfl⟩ := text_ok h; cases hx
  | .blank, _, _, _, _, _, _, _, h, x, f, hx => by obtain ⟨_, _, rfl⟩ := blank_ok h; cases hx
  | .el ns tag items kids, cx, sc, _, _, m, _, _, h, x, f, hx => by
    replace h := el_ok h
    obtain ⟨r, ks', lk, m1, rfl, rfl, h⟩ := h
    rcases List.mem_append.mp hx with hx | hx
    · have : ∃ ks m1, stepL W cx sc kids ks m1 = ⟨.ok ks', m, lk⟩ := by
        rcases h with ⟨_, ks, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ <;> exact ⟨_, _, hk⟩
      obtain ⟨ks, m1, hk⟩ := this
      have := intro_stepL kids hk x f hx
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rcases h with ⟨_, _, _, _, hu, _⟩ | ⟨_, _, hu, _⟩
      · obtain ⟨_, _, _, _, _, _, hd⟩ := updElem_ok hu
        exact absurd rfl (dirUpd_acts (P := fun a => a ≠ .intro x f) (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) hd _ hx)
      · obtain ⟨_, _, hid, _, _, _, hd⟩ := mkElem_ok hu
        have := (dirNew_intro hd).1 x f hx
        exact ⟨by rw [this.1, ← hid]; exact List.mem_cons_self .., this.2⟩
  | .dyn ns te items kids, cx, _, old, _, _, _, _, h, x, f, hx => by
    replace h := dyn_cases h
    obtain ⟨v, _, h⟩ := h
    have hend : .intro x f ∉ endO W (.dyn ns te items kids) old := fun hm => by cases endO_isEnd _ _ _ hm
    rcases h with ⟨_, _, _, rfl⟩ | ⟨t, _, _, h⟩
    · exact absurd hx hend
    · rcases h with ⟨e, ks, r, ks', lk, _, rfl, hu, hk, rfl⟩ | ⟨r, ks', lk, _, _, rfl, hu, hk, rfl⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨_, _, _, _, _, _, hd⟩ := updElem_ok hu
          exact absurd rfl (dirUpd_acts (P := fun a => a ≠ .intro x f) (fun _ _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hd _ hx)
        · have := intro_stepL kids hk x f hx
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      · have hi : (cx.keep old).intros = true → cx.intros = true := fun h => by
          simp only [Cx.keep, Bool.and_eq_true] at h; exact h.1
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · cases voidActs_isWarn _ hx
          · exact absurd hx hend
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨_, _, hid, _, _, _, hd⟩ := mkElem_ok hu
            have := (dirNew_intro hd).1 x f hx
            exact ⟨by rw [this.1, ← hid]; exact List.mem_cons_self .., hi this.2⟩
          · have := intro_stepL kids hk x f hx
            exact ⟨List.mem_cons_of_mem _ this.1, hi this.2⟩
  | .ifb test body, _, _, old, _, _, _, _, h, x, f, hx => by
    replace h := ifb_ok h
    obtain ⟨w, _, h⟩ := h
    rcases h with ⟨_, _, _, rfl⟩ | ⟨_, ks', rfl, ⟨ks, _, hk⟩ | ⟨_, _, hk⟩⟩
    · cases endO_isEnd _ _ _ hx
    · exact intro_stepL body hk x f hx
    · exact intro_stepL body hk x f hx
  | .bound kids none, _, _, old, _, _, _, _, h, x, f, hx => by
    rcases bound_ok h with ⟨ks, ks', _, rfl, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩
    · exact intro_stepL kids hk x f hx
    · cases hf
    · cases hf
  | .bound kids (some (_, fs)), _, _, old, _, _, _, _, h, x, f, hx => by
    rcases bound_ok h with ⟨ks, ks', _, rfl, hk⟩ | ⟨ks, ks', _, _, e, _, _, _, _, hf, rfl, _, hk, rfl⟩ |
      ⟨ks, ks', _, _, e, _, hf, rfl, hk⟩
    · exact intro_stepL kids hk x f hx
    · cases hf
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · cases (List.mem_filter.mp hx).2
        · cases endL_isEnd _ _ _ hx
      · exact intro_stepL fs hk x f hx
    · cases hf
      exact intro_stepL fs hk x f hx
/-- The intros of a step of a fragment. -/
theorem intro_stepL : ∀ (t : List Node) {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat}
    {l : List (Act V)}, stepL W cx sc t is n = ⟨.ok js, m, l⟩ → ∀ x f, .intro x f ∈ l → x ∈ idsL js ∧ cx.intros = true
  | [], _, _, _, _, _, _, _, h, x, f, hx => by obtain ⟨_, _, rfl⟩ := nil_ok h; cases hx
  | a :: ns, _, _, _, _, _, _, _, h, x, f, hx => by
    obtain ⟨i, rest, m1, l1, l2, rfl, rfl, h1, h2⟩ := cons_ok h
    rcases List.mem_append.mp hx with hx | hx
    · have := intro_stepN a h1 x f hx
      exact ⟨List.mem_append_left _ this.1, this.2⟩
    · have := intro_stepL ns h2 x f hx
      exact ⟨List.mem_append_right _ this.1, this.2⟩
end

/-! ## A place that is kept -/

theorem updElem_no_intro {sc : Scope V} {dyn : Bool} {items : List Item} {e : Elem V} {n m : Nat}
    {r : Elem V × List (Act V)} {l : List (Act V)} (h : updElem W sc dyn items e n = ⟨.ok r, m, l⟩) (x : Nat) (f : V) :
    .intro x f ∉ r.2 := fun hx => by
  obtain ⟨_, _, _, _, _, _, hd⟩ := updElem_ok h
  exact dirUpd_acts (P := fun a => a ≠ .intro x f) (fun _ _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hd _ hx rfl

/-- The elements at the place are in the fragment. -/
theorem Both.sub {sc : Scope V} {t : List Node} {is is' : List (Inst V)} {sc' : Scope V} {a : Node} {i i' : Inst V}
    (h : Both sc t is is' sc' a i i') : (∀ x ∈ idsN i, x ∈ idsL is) ∧ ∀ x ∈ idsN i', x ∈ idsL is' := by
  induction h with
  | head => exact ⟨fun x hx => List.mem_append_left _ hx, fun x hx => List.mem_append_left _ hx⟩
  | tail _ ih => exact ⟨fun x hx => List.mem_append_right _ (ih.1 x hx), fun x hx => List.mem_append_right _ (ih.2 x hx)⟩
  | el _ ih | dyn _ ih =>
    exact ⟨fun x hx => List.mem_append_left _ (List.mem_cons_of_mem _ (ih.1 x hx)),
      fun x hx => List.mem_append_left _ (List.mem_cons_of_mem _ (ih.2 x hx))⟩
  | ifb _ ih | bound _ ih | failed _ ih =>
    exact ⟨fun x hx => List.mem_append_left _ (ih.1 x hx), fun x hx => List.mem_append_left _ (ih.2 x hx)⟩

/-- What `both_step` says of a place: `is'` is the fragment after it, `l` are the acts. -/
def Kept (W : World V) (cx : Cx) (sc' : Scope V) (a : Node) (i i' : Inst V) (n : Nat) (l : List (Act V))
    (is' : List (Inst V)) : Prop :=
  ∃ n1 m1 l1, n ≤ n1 ∧ stepN W cx sc' a (some i) n1 = ⟨.ok i', m1, l1⟩ ∧ (∀ b ∈ l1, b ∈ l) ∧
    (∀ x f, x ∈ idsN i' → (∀ y, (idsL is').count y ≤ 1) → .intro x f ∈ l → .intro x f ∈ l1) ∧
    (∀ x ∈ idsN i, x ∉ idsN i' → x ∉ idsL is') ∧ (∀ x ∈ idsN i, x < n)

/-- The rest of a fragment, from what the step does in the content of its first node. -/
theorem Kept.wrap {cx : Cx} {sc sc0 sc' : Scope V} {c : Node} {rest kids : List Node} {j j' : Inst V}
    {is is' ks ks' : List (Inst V)} {a : Node} {i i' : Inst V} {n m1 m : Nat} {l1 l2 lk : List (Act V)} {own : List Nat}
    (hs : stepN W cx sc c (some j) n = ⟨.ok j', m1, l1⟩) (hr : stepL W cx sc rest is m1 = ⟨.ok is', m, l2⟩)
    (hlt : ∀ x ∈ idsL (j :: is), x < n) (h1 : ∀ x, (idsL (j :: is)).count x ≤ 1)
    (hacts : ∀ b ∈ lk, b ∈ l1)
    (hin : ∀ x f, .intro x f ∈ l1 → .intro x f ∈ lk) (hj : idsN j = own ++ idsL ks) (hj' : idsN j' = own ++ idsL ks')
    (hb : Both sc0 kids ks ks' sc' a i i')
    (ih : (∀ x ∈ idsL ks, x < n) → (∀ x, (idsL ks).count x ≤ 1) → Kept W cx sc' a i i' n lk ks') :
    Kept W cx sc' a i i' n (l1 ++ l2) (j' :: is') := by
  have hm := mono_ok (mono_stepN c _ _ _) hs
  simp only [idsL, hj, List.append_assoc] at hlt h1
  obtain ⟨n1, m3, l3, h2, h3, h4, h5, h6, h7⟩ := ih
    (fun x hx => hlt x (List.mem_append_right _ (List.mem_append_left _ hx)))
    (fun x => by have := h1 x; simp only [List.count_append] at this; omega)
  refine ⟨n1, m3, l3, h2, h3, fun b hb => List.mem_append_left _ (hacts b (h4 b hb)), fun x f hx hu hf => ?_,
    fun x hx hn => ?_, h7⟩
  · have hpos := List.count_pos_iff.mpr (hb.sub.2 x hx)
    simp only [idsL, hj', List.count_append] at hu
    rcases List.mem_append.mp hf with hf | hf
    · exact h5 x f hx (fun y => by have := hu y; omega) (hin x f hf)
    · have := List.count_pos_iff.mpr (intro_stepL rest hr x f hf).1
      have := hu x
      omega
  · have hpos := List.count_pos_iff.mpr (hb.sub.1 x hx)
    have hc1 := h1 x
    simp only [List.count_append] at hc1
    have h8 := h6 x hx hn
    have hxn := h7 x hx
    simp only [idsL, hj', List.mem_append]
    rintro ((h | h) | h)
    · have := List.count_pos_iff.mpr h; omega
    · exact h8 h
    · have hc := ids_stepL rest (fun y hy => Nat.lt_of_lt_of_le
        (hlt y (List.mem_append_right _ (List.mem_append_right _ hy))) hm) hr x
      have := List.count_pos_iff.mpr h
      simp only [cap, Nat.lt_of_lt_of_le hxn hm, ite_true] at hc
      omega

/-- **What a step does at a place that it keeps**: the step of the node there, in the same context, with acts
    that are among those of the whole step. Every intro of an element at the place is an act of the step of
    the place. An element that was at the place and is no longer there is nowhere in the fragment. -/
theorem both_step {cx : Cx} {sc sc' : Scope V} {t : List Node} {is is' : List (Inst V)} {a : Node} {i i' : Inst V}
    (h : Both sc t is is' sc' a i i') : ∀ {n m : Nat} {l : List (Act V)}, stepL W cx sc t is n = ⟨.ok is', m, l⟩ →
    (∀ x ∈ idsL is, x < n) → (∀ x, (idsL is).count x ≤ 1) → Kept W cx sc' a i i' n l is' := by
  induction h with
  | @head sc a ns i i' is is' =>
    intro n m l h hlt h1
    obtain ⟨j, rest, m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    have hm := mono_ok (mono_stepN a _ _ _) hs
    refine ⟨n, m1, l1, Nat.le_refl _, hs, fun b hb => List.mem_append_left _ hb, fun x f hx hu hf => ?_, fun x hx hn => ?_,
      fun x hx => hlt x (List.mem_append_left _ hx)⟩
    · rcases List.mem_append.mp hf with hf | hf
      · exact hf
      · have hr := (intro_stepL ns hr x f hf).1
        have := hu x
        rw [idsL, List.count_append] at this
        have := List.count_pos_iff.mpr hx
        have := List.count_pos_iff.mpr hr
        omega
    · rw [idsL, List.mem_append]
      rintro (h | h)
      · exact hn h
      · have hc := ids_stepL ns (fun y hy => Nat.lt_of_lt_of_le (hlt y (List.mem_append_right _ hy)) hm) hr x
        have hxn := hlt x (List.mem_append_left _ hx)
        have := h1 x
        rw [idsL, List.count_append] at this
        have := List.count_pos_iff.mpr hx
        have := List.count_pos_iff.mpr h
        simp only [cap, Nat.lt_of_lt_of_le hxn hm, ite_true] at hc
        omega
  | @tail sc sc' a b ns i i' j j' is is' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest, m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    have hm := mono_ok (mono_stepN b _ _ _) hs
    have hlt' : ∀ x ∈ idsL is, x < n := fun x hx => hlt x (List.mem_append_right _ hx)
    obtain ⟨n1, m2, l3, h2, h3, h4, h5, h6, h7⟩ := ih hr (fun x hx => Nat.lt_of_lt_of_le (hlt' x hx) hm)
      (fun x => by have := h1 x; rw [idsL, List.count_append] at this; omega)
    refine ⟨n1, m2, l3, Nat.le_trans hm h2, h3, fun b hb => List.mem_append_right _ (h4 b hb), fun x f hx hu hf => ?_,
      fun x hx hn => ?_, fun x hx => hlt' x (hb.sub.1 x hx)⟩
    · have hu' : ∀ y, (idsL is').count y ≤ 1 := fun y => by
        have := hu y; rw [idsL, List.count_append] at this; omega
      rcases List.mem_append.mp hf with hf | hf
      · have hj := (intro_stepN b hs x f hf).1
        have := hu x
        rw [idsL, List.count_append] at this
        have := List.count_pos_iff.mpr hj
        have := List.count_pos_iff.mpr (hb.sub.2 x hx)
        omega
      · exact h5 x f hx hu' hf
    · rw [idsL, List.mem_append]
      rintro (h | h)
      · have hc := ids_stepN b (old := some j) (fun y hy => hlt y (List.mem_append_left _ hy)) hs x
        have hin := hb.sub.1 x hx
        have := h1 x
        rw [idsL, List.count_append] at this
        have := List.count_pos_iff.mpr hin
        have := List.count_pos_iff.mpr h
        simp only [cap, hlt' x hin, ite_true, idsO] at hc
        omega
      · exact h6 x hx hn h
  | @el sc sc' ns tag items kids rest e e' ks ks' is is' a i i' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest', m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    obtain ⟨r, ks'', lk, m2, he, hl, hs'⟩ := el_ok hs
    cases he
    rcases hs' with ⟨_, _, ho, rfl, hu, hk⟩ | ⟨ho, _⟩
    · cases ho
      refine .wrap (own := [e.id]) hs hr hlt h1 (fun b hb => by rw [hl]; exact List.mem_append_left _ hb)
        (fun x f hf => ?_) rfl (by rw [idsN, (updElem_ok hu).2.2.1]; rfl) hb (ih hk)
      rw [hl] at hf
      exact (List.mem_append.mp hf).resolve_right (updElem_no_intro hu x f)
    · cases ho
  | @dyn sc sc' ns te items kids rest t e e' ks ks' is is' a i i' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest', m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    obtain ⟨v, _, ⟨_, he, _⟩ | ⟨t', _, _, ⟨_, _, r, _, lk, ho, he, hu, hk, hl⟩ | ⟨_, _, _, ho, _, he, _⟩⟩⟩ := dyn_cases hs
    · cases he
    · cases sameTag_some ho
      cases he
      refine .wrap (own := [e.id]) hs hr hlt h1 (fun b hb => by rw [hl]; exact List.mem_append_right _ hb)
        (fun x f hf => ?_) rfl (by rw [idsN, (updElem_ok hu).2.2.1]; rfl) hb (ih hk)
      rw [hl] at hf
      exact (List.mem_append.mp hf).resolve_left (updElem_no_intro hu x f)
    · cases he
      simp [sameTag] at ho
  | @ifb sc sc' test body rest ks ks' is is' a i i' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest', m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    obtain ⟨w, _, ⟨_, he, _⟩ | ⟨_, _, he, ⟨_, ho, hk⟩ | ⟨ho, _⟩⟩⟩ := ifb_ok hs
    · cases he
    · cases he; cases ho
      exact .wrap (own := []) hs hr hlt h1 (fun _ h => h) (fun _ _ h => h) rfl rfl hb (ih hk)
    · exact absurd rfl (ho ks)
  | @bound sc sc' kids rest failed ks ks' is is' a i i' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest', m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    rcases bound_ok hs with ⟨_, _, ho, he, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, he, _⟩
    · cases he; cases ho
      exact .wrap (own := []) hs hr hlt h1 (fun _ h => h) (fun _ _ h => h) rfl rfl hb (ih hk)
    · cases he
    · cases he
  | @failed sc sc' kids rest fs x err err' ks ks' is is' a i i' hb ih =>
    intro n m l h hlt h1
    obtain ⟨j0, rest', m1, l1, l2, he, rfl, hs, hr⟩ := cons_ok h
    cases he
    rcases bound_ok hs with ⟨_, _, _, he, _⟩ | ⟨_, _, _, _, _, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, ho, hf, he, hk⟩
    · cases he
    · cases ho
    · cases he; cases ho; cases hf
      exact .wrap (own := []) hs hr hlt h1 (fun _ h => h) (fun _ _ h => h) rfl rfl hb (ih hk)

end SvelteRender.Pkg16SpecialElements09
