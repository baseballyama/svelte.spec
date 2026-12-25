/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: the start tags of `Pkg11Bindings04.lean`.

  Every item of a start tag adds entries under names that the item determines (`Adds`,
  `itemStep_adds`). So the entry that a binding gives stays, whatever items surround it
  (`bound_stays`, bind.server.spread), an entry that no other item names stays (`entry_stays`), and an
  attribute of the output is read from the entries (`lookup_value`, `lookup_checked`).
-/
import SvelteSSR.Pkg11Bindings04
import SvelteSSR.FullAttrs

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.BindEventsExt (serverNo)

variable {V : Type}

/-! ## Computations -/

theorem M.bind_ok {α β : Type} {x : M V α} {f : α → M V β} {l l' : Calls V} {b : β}
    (h : (x >>= f) l = (.ok b, l')) : ∃ a l1, x l = (.ok a, l1) ∧ f a l1 = (.ok b, l') := by
  simp only [bind] at h
  split at h
  · rename_i a l1 e; exact ⟨a, l1, e, h⟩
  · cases h

theorem M.pure_ok {α : Type} {a b : α} {l l' : Calls V} (h : (pure a : M V α) l = (.ok b, l')) :
    a = b ∧ l = l' := by
  simp only [pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem M.liftR_ok {α : Type} {r : R V α} {b : α} {l l' : Calls V} (h : liftR r l = (.ok b, l')) :
    r = .ok b ∧ l = l' := by
  simp only [liftR, Prod.mk.injEq] at h
  exact h

theorem M.callFn_ok {S : BCtx V} {f : V} {args : List V} {v : V} {l l' : Calls V}
    (h : callFn S f args l = (.ok v, l')) : S.invoke l f args = .ok v ∧ l' = l ++ [(f, args)] := by
  simp only [callFn, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.symm⟩

/-- The two facts of ECMA-262 that the theorems on start tags use: undefined is nullish, and a String is
    not. -/
structure BCtx.Lawful (S : BCtx V) : Prop where
  undefined_nullish : S.nullish S.undefined = true
  string_nullish : ∀ v s, S.string? v = some s → S.nullish v = false

/-- `sv` is the server value of a binding (sec-bind-server-rendering), evaluated after some calls. -/
def ServerValue (S : BCtx V) (sc : Scope V) (b : BExpr) (sv : V) : Prop :=
  ∃ l l', bindVal S sc b l = (.ok sv, l')

/-- The server value of an assignment binding is the value of its expression. -/
theorem serverValue_place (S : BCtx V) (sc : Scope V) (e : Js) (sv : V) :
    ServerValue S sc (.place e) sv ↔ S.srv.eval sc e = .ok sv := by
  constructor
  · rintro ⟨l, l', h⟩; exact (M.liftR_ok h).1
  · intro h; exact ⟨[], [], by simp [bindVal, liftR, h]⟩

/-- The server value of a function binding is what a call of the getter without arguments returns
    (bind.server.function). -/
theorem serverValue_fn (S : BCtx V) (sc : Scope V) (g s : Js) (sv : V) :
    ServerValue S sc (.fn g s) sv ↔
      ∃ f l, S.srv.eval sc g = .ok f ∧ S.invoke l f [] = .ok sv := by
  constructor
  · rintro ⟨l, l', h⟩
    obtain ⟨f, l1, h1, h2⟩ := M.bind_ok h
    exact ⟨f, l1, (M.liftR_ok h1).1, (M.callFn_ok h2).1⟩
  · rintro ⟨f, l, h1, h2⟩
    exact ⟨l, l ++ [(f, [])], by simp [bindVal, bind, liftR, h1, callFn, h2]⟩

/-! ## Entries -/

theorem findE_filter {nm n' : String} (h : n' ≠ nm) (l : List (Entry V)) :
    findE nm (l.filter fun x => x.name != n') = findE nm l := by
  simp only [findE, List.find?_filter]
  congr 1
  funext e
  by_cases he : e.name = nm
  · subst he; simp [Ne.symm h]
  · simp [he]

theorem findE_name {nm : String} {l : List (Entry V)} {e : Entry V} (h : findE nm l = some e) :
    e ∈ l ∧ e.name = nm := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem find_self (nm : String) (l : List (Entry V)) :
    (l.filter fun a => a.name != nm).find? (fun a => a.name == nm) = none := by
  rw [List.find?_eq_none]; intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-- An added entry of a binding is there. -/
theorem findE_set_bound (e : Entry V) (l : List (Entry V)) (hb : e.bound = true) :
    findE e.name (setEntry e l) = some e := by
  simp only [setEntry, hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, findE,
    List.find?_append]
  rw [find_self]
  simp

/-- An added entry is there, when no binding gave one of that name. -/
theorem findE_set_free (e : Entry V) (l : List (Entry V))
    (h : ∀ x ∈ l, x.name = e.name → x.bound = false) : findE e.name (setEntry e l) = some e := by
  have hn : (l.any fun x => x.name == e.name && x.bound) = false := by
    rw [List.any_eq_false]; intro x hx; by_cases hh : x.name = e.name <;> simp [hh]
    exact h x hx hh
  simp only [setEntry, hn, Bool.and_false, Bool.false_eq_true, ite_false, findE,
    List.find?_append]
  rw [find_self]
  simp

theorem findE_set_ne {nm : String} (e : Entry V) (l : List (Entry V)) (h : e.name ≠ nm) :
    findE nm (setEntry e l) = findE nm l := by
  simp only [setEntry]
  split
  · rfl
  · have : findE nm (l.filter (fun x => x.name != e.name) ++ [e]) =
        findE nm (l.filter fun x => x.name != e.name) := by simp [findE, List.find?_append, h]
    rw [this, findE_filter h]

/-- **An entry of a binding is not replaced** by an entry that no binding gives (bind.server.spread). -/
theorem findE_set_keeps {nm : String} (e x : Entry V) (l : List (Entry V)) (hf : findE nm l = some x)
    (hx : x.bound = true) (hb : e.bound = true → e.name ≠ nm) : findE nm (setEntry e l) = some x := by
  by_cases he : e.name = nm
  · have hb' : e.bound = false := by cases h : e.bound with
      | false => rfl
      | true => exact absurd he (hb h)
    obtain ⟨hm, hn⟩ := findE_name hf
    have : (l.any fun x => x.name == e.name && x.bound) = true := by
      rw [List.any_eq_true]; exact ⟨x, hm, by simp [hn, he, hx]⟩
    simp [setEntry, hb', this, hf]
  · rw [findE_set_ne e l he, hf]

/-- Entries with distinct names, in which an undefined or null value has no serialization. -/
structure Good (l : List (Entry V)) : Prop where
  nodup : (l.map (·.name)).Nodup
  nul : ∀ e ∈ l, e.nul = true → e.out = none

theorem Good.set {l : List (Entry V)} (h : Good l) (e : Entry V) (he : e.nul = true → e.out = none) :
    Good (setEntry e l) := by
  simp only [setEntry]
  split
  · exact h
  · constructor
    · rw [List.map_append, List.nodup_append]
      refine ⟨(List.filter_sublist.map _).nodup h.nodup, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at ha
      obtain ⟨x, ⟨_, hx⟩, rfl⟩ := ha
      rw [hb]; exact hx
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.nul x (List.mem_filter.mp hx).1
      · rw [List.mem_singleton.mp hx]; exact he

/-! ## What an item adds -/

/-- The attribute name that a binding contributes to. -/
def bindKey (ns : Ns) (name : String) : String := if name = "group" then "checked" else keyOf ns name

/-- The names of the entries that an item can add, and whether they are of a binding. -/
def Adds (S : BCtx V) (ns : Ns) (sc : Scope V) (i : BItem) (nm : String) (bound : Bool) : Prop :=
  match i with
  | .plain (.attr n _) => nm = keyOf ns n ∧ bound = false
  | .plain _ => False
  | .spread e => bound = false ∧ ∃ o ps p, S.srv.eval sc e = .ok o ∧ S.props o = .ok ps ∧ p ∈ ps ∧
      nm = keyOf ns p.1
  | .bind name _ => nm = bindKey ns name ∧ bound = true

/-- `l'` is `l` after adding entries that satisfy `Q`, each without a serialization if its value is
    undefined or null. -/
inductive Added (Q : Entry V → Prop) : List (Entry V) → List (Entry V) → Prop where
  | nil {l} : Added Q l l
  | cons {l l'} (e : Entry V) : Q e → (e.nul = true → e.out = none) → Added Q (setEntry e l) l' →
      Added Q l l'

theorem Added.trans {Q : Entry V → Prop} {a b c : List (Entry V)} (h : Added Q a b) (h' : Added Q b c) :
    Added Q a c := by
  induction h with
  | nil => exact h'
  | cons e q n _ ih => exact .cons e q n (ih h')

theorem Added.mono {Q Q' : Entry V → Prop} (hQ : ∀ e, Q e → Q' e) {a b : List (Entry V)}
    (h : Added Q a b) : Added Q' a b := by
  induction h with
  | nil => exact .nil
  | cons e q n _ ih => exact .cons e (hQ e q) n ih

theorem Added.good {Q : Entry V → Prop} {a b : List (Entry V)} (h : Added Q a b) (g : Good a) : Good b := by
  induction h with
  | nil => exact g
  | cons e _ n _ ih => exact ih (g.set e n)

theorem Added.keeps {Q : Entry V → Prop} {a b : List (Entry V)} (h : Added Q a b) {nm : String}
    {x : Entry V} (hx : x.bound = true) (hQ : ∀ e, Q e → e.bound = true → e.name ≠ nm)
    (hf : findE nm a = some x) : findE nm b = some x := by
  induction h with
  | nil => exact hf
  | cons e q _ _ ih => exact ih (findE_set_keeps e x _ hf hx (hQ e q))

theorem Added.same {Q : Entry V → Prop} {a b : List (Entry V)} (h : Added Q a b) {nm : String}
    (hQ : ∀ e, Q e → e.name ≠ nm) : findE nm b = findE nm a := by
  induction h with
  | nil => rfl
  | cons e q _ _ ih => rw [ih, findE_set_ne e _ (hQ e q)]

theorem serializeAttr_nul {S : SCtx V} {b : Bool} {nm : String} {v : V} {o : Option String}
    (h : serializeAttr S b nm v = .ok o) (hn : S.nullish v = true) : o = none := by
  rw [serializeAttr_nullish S b nm v hn] at h
  exact (E.pure_ok h).symm

theorem mkEntry_ok {S : BCtx V} {ns : Ns} {tag nm : String} {b : Bool} {w w' : V} {e : Entry V}
    (h : mkEntry S ns tag nm b w w' = .ok e) (hw : S.nullish w = true → S.nullish w' = true) :
    e.name = nm ∧ e.val = w ∧ e.nul = S.nullish w ∧ e.bound = b ∧ (e.nul = true → e.out = none) ∧
      entryOut S ns tag nm w' = .ok e.out := by
  simp only [mkEntry] at h
  obtain ⟨o, ho, h⟩ := E.bind_ok h
  cases E.pure_ok h
  refine ⟨rfl, rfl, rfl, rfl, fun hn => ?_, ho⟩
  simp only [entryOut] at ho
  split at ho
  · exact (E.pure_ok ho).symm
  · exact serializeAttr_nul ho (hw hn)

theorem spreadStep_adds {S : BCtx V} {ns : Ns} {tag : String} {acc acc' : Start V} {p : String × V}
    (h : spreadStep S ns tag acc p = .ok acc') :
    acc'.content = acc.content ∧
      Added (fun e => e.name = keyOf ns p.1 ∧ e.bound = false) acc.entries acc'.entries := by
  simp only [spreadStep] at h
  split at h
  · cases E.pure_ok h; exact ⟨rfl, .nil⟩
  split at h
  · obtain ⟨b, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact ⟨rfl, .nil⟩
  split at h
  · obtain ⟨b, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact ⟨rfl, .nil⟩
  · obtain ⟨e, he, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨h1, _, _, h4, h5, _⟩ := mkEntry_ok he id
    exact ⟨rfl, .cons e ⟨h1, h4⟩ h5 .nil⟩

theorem spreadFold_adds {S : BCtx V} {ns : Ns} {tag : String} {Q : Entry V → Prop} :
    ∀ (ps : List (String × V)) {acc acc' : Start V}, ps.foldlM (spreadStep S ns tag) acc = .ok acc' →
      (∀ p ∈ ps, ∀ e : Entry V, e.name = keyOf ns p.1 → e.bound = false → Q e) →
      acc'.content = acc.content ∧ Added Q acc.entries acc'.entries
  | [], acc, acc', h, _ => by
    simp only [List.foldlM] at h
    cases E.pure_ok h; exact ⟨rfl, .nil⟩
  | p :: ps, acc, acc', h, hQ => by
    simp only [List.foldlM] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨c1, a1⟩ := spreadStep_adds ha
    obtain ⟨c2, a2⟩ := spreadFold_adds ps h fun q hq => hQ q (List.mem_cons_of_mem _ hq)
    exact ⟨c2.trans c1, (a1.mono fun e he => hQ p List.mem_cons_self e he.1 he.2).trans a2⟩

/-- Whether a binding gives the content of an element (bind.server.textarea, bind.server.content). -/
def isContent (tag name : String) : Bool :=
  name == "textContent" || name == "innerText" || name == "innerHTML" || (name == "value" && tag == "textarea")

theorem blank_nullish {S : BCtx V} (hS : S.Lawful) {v : V} {b : Bool}
    (h : S.nullish v = true) : S.nullish (if (b && S.string? v == some "") = true then S.undefined else v) = true := by
  split
  · exact hS.undefined_nullish
  · exact h

/-- **What an item adds** to the entries, and that only a binding of the content sets the content. -/
theorem itemStep_adds {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {sp : Bool}
    {items : List BItem} {sc : Scope V} {acc acc' : Start V} {i : BItem} {l l' : Calls V}
    (h : itemStep S ns tag sp items sc acc i l = (.ok acc', l')) :
    Added (fun e => Adds S ns sc i e.name e.bound) acc.entries acc'.entries ∧
      (acc'.content = acc.content ∨ ∃ name b, i = .bind name b ∧ isContent tag name = true) := by
  match i with
  | .plain (.attr name v) =>
    simp only [itemStep] at h
    obtain ⟨h, _⟩ := M.liftR_ok h
    obtain ⟨w, _, h⟩ := E.bind_ok h
    obtain ⟨e, he, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨h1, _, _, h4, h5, _⟩ := mkEntry_ok he (blank_nullish hS)
    exact ⟨.cons e ⟨h1, h4⟩ h5 .nil, .inl rfl⟩
  | .plain (.event _ _) =>
    simp only [itemStep] at h
    cases (M.pure_ok h).1; exact ⟨.nil, .inl rfl⟩
  | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _) | .plain (.styleDir _ _ _) =>
    simp only [itemStep] at h
    obtain ⟨h, _⟩ := M.liftR_ok h
    obtain ⟨r, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact ⟨.nil, .inl rfl⟩
  | .spread e =>
    simp only [itemStep] at h
    obtain ⟨h, _⟩ := M.liftR_ok h
    obtain ⟨o, ho, h⟩ := E.bind_ok h
    obtain ⟨ps, hps, h⟩ := E.bind_ok h
    obtain ⟨c, a⟩ := spreadFold_adds (Q := fun x => Adds S ns sc (.spread e) x.name x.bound) ps h
      fun p hp x hx hb => ⟨hb, o, ps, p, ho, hps, hp, hx⟩
    exact ⟨a, .inl c⟩
  | .bind name b =>
    simp only [itemStep, bindStep] at h
    split at h
    · cases (M.pure_ok h).1; exact ⟨.nil, .inl rfl⟩
    split at h
    · cases (M.pure_ok h).1; exact ⟨.nil, .inl rfl⟩
    split at h
    · rename_i hg
      cases hva : valueAttr items with
      | none => rw [hva] at h; cases (M.pure_ok h).1; exact ⟨.nil, .inl rfl⟩
      | some a =>
        rw [hva] at h
        obtain ⟨sv, l1, _, h⟩ := M.bind_ok h
        obtain ⟨g, l2, _, h⟩ := M.bind_ok h
        obtain ⟨on, l3, _, h⟩ := M.bind_ok h
        cases (M.pure_ok h).1
        exact ⟨.cons ⟨"checked", g, false, if on then some "" else none, true⟩ ⟨by simp [bindKey, hg], rfl⟩
          (by intro hh; cases hh) .nil, .inl rfl⟩
    · rename_i hg
      obtain ⟨sv, l1, _, h⟩ := M.bind_ok h
      split at h
      · rename_i hc
        obtain ⟨c, l2, _, h⟩ := M.bind_ok h
        cases (M.pure_ok h).1
        refine ⟨.nil, .inr ⟨name, b, rfl, ?_⟩⟩
        rcases hc with hc | hc | hc <;> simp [isContent, hc]
      · split at h
        · rename_i hc
          refine ⟨?_, .inr ⟨name, b, rfl, by simp [isContent, hc]⟩⟩
          split at h
          · obtain ⟨s, l2, _, h⟩ := M.bind_ok h
            cases (M.pure_ok h).1; exact .nil
          · cases (M.pure_ok h).1; exact .nil
        · obtain ⟨e, l2, he, h⟩ := M.bind_ok h
          cases (M.pure_ok h).1
          obtain ⟨h1, _, _, h4, h5, _⟩ := mkEntry_ok (M.liftR_ok he).1 (blank_nullish hS)
          exact ⟨.cons e ⟨by rw [h1]; simp [bindKey, hg], h4⟩ h5 .nil, .inl rfl⟩

theorem steps_append (S : BCtx V) (ns : Ns) (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V) :
    ∀ (a b : List BItem) (acc acc' : Start V) (l l' : Calls V),
      steps S ns tag sp items sc (a ++ b) acc l = (.ok acc', l') →
      ∃ m l1, steps S ns tag sp items sc a acc l = (.ok m, l1) ∧
        steps S ns tag sp items sc b m l1 = (.ok acc', l')
  | [], b, acc, acc', l, l', h => ⟨acc, l, rfl, h⟩
  | i :: a, b, acc, acc', l, l', h => by
    simp only [List.cons_append, steps] at h
    obtain ⟨m, l1, h1, h2⟩ := M.bind_ok h
    obtain ⟨m', l2, h3, h4⟩ := steps_append S ns tag sp items sc a b m acc' l1 l' h2
    refine ⟨m', l2, ?_, h4⟩
    simp only [steps, bind, h1]; exact h3

/-- What a list of items adds. -/
theorem steps_adds {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {sp : Bool}
    {items : List BItem} {sc : Scope V} :
    ∀ (is : List BItem) {acc acc' : Start V} {l l' : Calls V},
      steps S ns tag sp items sc is acc l = (.ok acc', l') →
      Added (fun e => ∃ i ∈ is, Adds S ns sc i e.name e.bound) acc.entries acc'.entries ∧
        ((∀ name b, .bind name b ∈ is → isContent tag name = false) → acc'.content = acc.content)
  | [], acc, acc', l, l', h => by
    simp only [steps] at h
    cases (M.pure_ok h).1; exact ⟨.nil, fun _ => rfl⟩
  | i :: is, acc, acc', l, l', h => by
    simp only [steps] at h
    obtain ⟨m, l1, h1, h2⟩ := M.bind_ok h
    obtain ⟨a1, c1⟩ := itemStep_adds hS h1
    obtain ⟨a2, c2⟩ := steps_adds hS is h2
    refine ⟨(a1.mono fun e he => ⟨i, List.mem_cons_self, he⟩).trans
      (a2.mono fun e ⟨j, hj, he⟩ => ⟨j, List.mem_cons_of_mem _ hj, he⟩), fun hc => ?_⟩
    rw [c2 fun name b hb => hc name b (List.mem_cons_of_mem _ hb)]
    rcases c1 with c1 | ⟨name, b, rfl, hn⟩
    · exact c1
    · rw [hc name b List.mem_cons_self] at hn; cases hn

theorem good_nil : Good ([] : List (Entry V)) := ⟨by simp, by simp⟩

theorem startTag_good {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {dyn : Bool}
    {items : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn items sc l = (.ok t, l')) : Good t.entries :=
  (steps_adds hS items h).1.good good_nil

/-- No binding among the items contributes to the attribute `nm`. -/
def NoBind (ns : Ns) (nm : String) (is : List BItem) : Prop :=
  ∀ name b, .bind name b ∈ is → bindKey ns name ≠ nm

/-- No item adds an entry named `nm`: no attribute and no binding has that name, and no spread object has
    such a property. -/
def NoKey (S : BCtx V) (ns : Ns) (sc : Scope V) (nm : String) (is : List BItem) : Prop :=
  ∀ i ∈ is, ∀ b, ¬ Adds S ns sc i nm b

/-- **The entry of a binding stays** (bind.server.spread): whatever attributes and spread attributes come
    before and after the directive in the start tag. `x` is the state of the start tag when the directive
    is evaluated. -/
theorem bound_stays {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag nm name : String} {dyn : Bool} {b : BExpr}
    {pre post : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn (pre ++ .bind name b :: post) sc l = (.ok t, l'))
    (hp : NoBind ns nm post) :
    ∃ acc acc' l1 l2, bindStep S ns tag (pre ++ .bind name b :: post) sc acc name b l1 = (.ok acc', l2) ∧
      ∀ e, e.bound = true → findE nm acc'.entries = some e → findE nm t.entries = some e := by
  obtain ⟨acc, l1, _, h⟩ := steps_append S ns tag _ _ sc pre _ _ _ _ _ h
  simp only [steps] at h
  obtain ⟨acc', l2, h1, h2⟩ := M.bind_ok h
  refine ⟨acc, acc', l1, l2, h1, fun e hb hf => ?_⟩
  refine (steps_adds hS post h2).1.keeps hb ?_ hf
  rintro x ⟨i, hi, ha⟩ hxb
  match i with
  | .bind n b' => rw [ha.1]; exact hp n b' hi
  | .plain (.attr _ _) => rw [ha.2] at hxb; cases hxb
  | .spread _ => rw [ha.1] at hxb; cases hxb
  | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
  | .plain (.styleDir _ _ _) | .plain (.event _ _) => exact ha.elim

/-- **The entry of an attribute stays** when no other item has its name. -/
theorem entry_stays {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag name : String} {dyn : Bool} {a : AVal}
    {pre post : List BItem} {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn (pre ++ .plain (.attr name a) :: post) sc l = (.ok t, l'))
    (h1 : NoKey S ns sc (keyOf ns name) pre) (h2 : NoKey S ns sc (keyOf ns name) post) :
    ∃ w w' e, attrValue S.srv sc a = .ok w ∧
      (w' = w ∨ (S.string? w = some "" ∧ w' = S.undefined ∧ (isBooleanAttr name ∨ keyOf ns name = "defaultchecked"))) ∧
      mkEntry S ns tag (keyOf ns name) false w w' = .ok e ∧
      findE (keyOf ns name) t.entries = some e := by
  obtain ⟨acc, l1, hpre, h⟩ := steps_append S ns tag _ _ sc pre _ _ _ _ _ h
  simp only [steps] at h
  obtain ⟨acc', l2, h3, h4⟩ := M.bind_ok h
  simp only [itemStep] at h3
  obtain ⟨h3, _⟩ := M.liftR_ok h3
  obtain ⟨w, hw, h3⟩ := E.bind_ok h3
  obtain ⟨e, he, h3⟩ := E.bind_ok h3
  cases E.pure_ok h3
  refine ⟨w, _, e, hw, ?_, he, ?_⟩
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      refine .inr ⟨hc.2, rfl, hc.1.imp (fun hb => ?_) id⟩
      simp only [boolCovered, Bool.and_eq_true] at hb
      exact hb.1.2
    · exact .inl rfl
  · rw [(steps_adds hS post h4).1.same]
    · have hn : e.name = keyOf ns name := (mkEntry_ok he (blank_nullish hS)).1
      rw [← hn]
      apply findE_set_free
      intro x hx hxn
      -- the entries before the attribute have other names
      have : findE (keyOf ns name) acc.entries = none := by
        rw [(steps_adds hS pre hpre).1.same]
        · rfl
        · rintro y ⟨i, hi, ha⟩ hy; rw [hy] at ha; exact h1 i hi _ ha
      simp only [findE, List.find?_eq_none] at this
      exact absurd (hxn.trans hn) (by simpa using this x hx)
    · rintro y ⟨i, hi, ha⟩ hy; rw [hy] at ha; exact h2 i hi _ ha

/-! ## Reading the attributes of the output -/

theorem lookup_filterMap (f : Entry V → Option (String × String)) (nm src : String) :
    ∀ (l : List (Entry V)), (l.map (·.name)).Nodup →
      (∀ e ∈ l, ∀ p, f e = some p → (p.1 = nm ↔ e.name = src)) →
      (l.filterMap f).lookup nm = ((findE src l).bind f).map (·.2)
  | [], _, _ => rfl
  | e :: l, hn, hf => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := lookup_filterMap f nm src l hn.2 fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have he := hf e List.mem_cons_self
    by_cases hs : e.name = src
    · have hnone : findE src l = none := by
        simp only [findE, List.find?_eq_none]
        intro x hx hxs
        exact hn.1 (List.mem_map.mpr ⟨x, hx, by simpa [hs] using hxs⟩)
      have hfe : findE src (e :: l) = some e := by simp [findE, hs]
      rw [hfe]
      cases hfe' : f e with
      | none => simp [hfe', ih, hnone]
      | some p =>
        have := (he p hfe').mpr hs
        obtain ⟨p1, p2⟩ := p
        simp only at this; subst this
        simp [hfe']
    · have hfe : findE src (e :: l) = findE src l := by simp [findE, hs]
      rw [hfe, ← ih]
      cases hfe' : f e with
      | none => simp [hfe']
      | some p =>
        have hp : ¬ p.1 = nm := fun h => hs ((he p hfe').mp h)
        obtain ⟨p1, p2⟩ := p
        have : (nm == p1) = false := by simpa using fun h : nm = p1 => hp h.symm
        simp [hfe', List.lookup, this]

theorem hasValue_iff {nm : String} {l : List (Entry V)} (h : (l.map (·.name)).Nodup) :
    hasValue nm l = (match findE nm l with | some e => !e.nul | none => false) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [hasValue, List.any_cons]
    by_cases hs : e.name = nm
    · have hr : (l.any fun e => e.name == nm && !e.nul) = false := by
        rw [List.any_eq_false]; intro x hx
        have : x.name ≠ nm := fun hh => h.1 (List.mem_map.mpr ⟨x, hx, by rw [hh, hs]⟩)
        simp [this]
      simp [findE, hs, hr]
    · have : findE nm (e :: l) = findE nm l := by simp [findE, hs]
      rw [this, ← ih h.2]
      simp [hasValue, hs]

theorem emit_some {tag : String} {hv hc : Bool} {e : Entry V} {p : String × String}
    (h : emit tag hv hc e = some p) :
    e.out = some p.2 ∧
      ((e.name = "defaultvalue" ∧ tag = "input" ∧ hv = false ∧ p.1 = "value") ∨
        (e.name = "defaultchecked" ∧ tag = "input" ∧ hc = false ∧ p.1 = "checked") ∨
        (e.name ≠ "defaultvalue" ∧ e.name ≠ "defaultchecked" ∧ p.1 = e.name ∧
          ¬ (e.name = "value" ∧ (tag = "textarea" ∨ tag = "select")))) := by
  simp only [emit] at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; cases ho : e.out with
      | none => simp [ho] at h
      | some s => simp [ho] at h; subst h; exact ⟨rfl, .inl ⟨h1, h2.1, h2.2, rfl⟩⟩
    · cases h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; cases ho : e.out with
      | none => simp [ho] at h
      | some s => simp [ho] at h; subst h; exact ⟨rfl, .inr (.inl ⟨h1, h2.1, h2.2, rfl⟩)⟩
    · cases h
  split at h
  · cases h
  · rename_i h1 h2 h3
    cases ho : e.out with
    | none => simp [ho] at h
    | some s => simp [ho] at h; subst h; exact ⟨rfl, .inr (.inr ⟨h1, h2, rfl, h3⟩)⟩

/-- **The `value` attribute of an `input`** (attr.server.default-value, bind.server.default-value): the
    serialization of its value, or that of `defaultValue` when the value is undefined, null or absent. -/
theorem lookup_value {t : Start V} (g : Good t.entries) :
    (dataOf "input" t).attrs.lookup "value" =
      match findE "value" t.entries with
      | some e => if e.nul then (findE "defaultvalue" t.entries).bind (·.out) else e.out
      | none => (findE "defaultvalue" t.entries).bind (·.out) := by
  have hh := hasValue_iff (nm := "value") g.nodup
  simp only [dataOf]
  generalize hasValue "checked" t.entries = hc
  cases hv : hasValue "value" t.entries with
  | true =>
    rw [lookup_filterMap _ "value" "value" _ g.nodup]
    · rw [hv] at hh
      cases hf : findE "value" t.entries with
      | none => simp [hf] at hh
      | some e =>
        simp only [hf, Bool.true_eq, Bool.not_eq_true'] at hh
        have hn := (findE_name hf).2
        cases ho : e.out <;> simp [hh, emit, hn, ho]
    · intro e _ p hp
      obtain ⟨_, h | h | h⟩ := emit_some hp
      · exact absurd h.2.2.1 (by simp)
      · simp [h.1, h.2.2.2]
      · simp [h.2.2.1]
  | false =>
    have hnone : ∀ e, findE "value" t.entries = some e → e.nul = true := by
      intro e he; rw [hv, he] at hh; simpa using hh.symm
    rw [lookup_filterMap _ "value" "defaultvalue" _ g.nodup]
    · have : ∀ d : Option (Entry V), (∀ e, d = some e → e.name = "defaultvalue") →
          (d.bind (emit "input" false hc)).map (·.2) = d.bind (·.out) := by
        intro d hd
        cases d with
        | none => rfl
        | some e => cases ho : e.out <;> simp [emit, hd e rfl, ho]
      rw [this _ fun e he => (findE_name he).2]
      cases hf : findE "value" t.entries with
      | none => rfl
      | some e => simp [hnone e hf]
    · intro e he p hp
      obtain ⟨ho, h | h | h⟩ := emit_some hp
      · simp [h.1, h.2.2.2]
      · simp [h.1, h.2.2.2]
      · constructor
        · intro hpn
          have hen : e.name = "value" := h.2.2.1.symm.trans hpn
          have hnul : e.nul = true := by
            simp only [hasValue, List.any_eq_false] at hv
            simpa [hen] using hv e he
          rw [g.nul e he hnul] at ho; cases ho
        · intro hd; exact absurd hd h.1

/-- The `checked` attribute of an `input` that has a value which is neither undefined nor null: its
    serialization (attr.server.default-value). -/
theorem lookup_checked {t : Start V} (g : Good t.entries) {e : Entry V}
    (hf : findE "checked" t.entries = some e) (hn : e.nul = false) :
    (dataOf "input" t).attrs.lookup "checked" = e.out := by
  have hh := hasValue_iff (nm := "checked") g.nodup
  rw [hf] at hh
  simp only [hn, Bool.not_false] at hh
  simp only [dataOf, hh]
  rw [lookup_filterMap _ "checked" "checked" _ g.nodup, hf]
  · have := (findE_name hf).2
    cases ho : e.out <;> simp [emit, this, ho]
  · intro x _ p hp
    obtain ⟨_, h | h | h⟩ := emit_some hp
    · simp [h.1, h.2.2.2]
    · exact absurd h.2.2.1 (by simp)
    · simp [h.2.2.1]

/-- A `select` and a `textarea` have no `value` attribute (bind.server.select, html.select.server). -/
theorem no_value_attr {tag : String} (ht : tag = "select" ∨ tag = "textarea") (t : Start V) :
    ∀ p ∈ (dataOf tag t).attrs, p.1 ≠ "value" := by
  intro p hp hn
  simp only [dataOf, List.mem_filterMap] at hp
  obtain ⟨e, _, he⟩ := hp
  obtain ⟨_, h | h | h⟩ := emit_some he
  · rcases ht with rfl | rfl <;> simp at h
  · rw [h.2.2.2] at hn; simp at hn
  · exact h.2.2.2 ⟨h.2.2.1.symm.trans hn, ht.symm⟩

/-! ## The attributes as text -/

theorem lookup_toList (nm : String) : ∀ (l : List (String × String)),
    (l.map fun p => (p.1.toList, p.2.toList)).lookup nm.toList = (l.lookup nm).map String.toList
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup]
    by_cases h : nm = a
    · subst h; simp
    · have h1 : (nm == a) = false := by simpa using h
      have h2 : (nm.toList == a.toList) = false := by
        simpa using fun hh : nm.toList = a.toList => h (String.toList_inj.mp hh)
      rw [h1, h2]; exact lookup_toList nm l

/-- An attribute of an element that is neither `class` nor `style`, in the form in which the markup has
    it. -/
theorem lookup_dAttrs (d : EData V) (nm : String) (h1 : nm ≠ "class") (h2 : nm ≠ "style") :
    (dAttrs d).lookup nm.toList = (d.attrs.lookup nm).map String.toList := by
  have e1 : (nm.toList == "class".toList) = false := by
    simpa using fun hh : nm.toList = "class".toList => h1 (String.toList_inj.mp hh)
  have e2 : (nm.toList == "style".toList) = false := by
    simpa using fun hh : nm.toList = "style".toList => h2 (String.toList_inj.mp hh)
  simp only [dAttrs, List.lookup_append, lookup_toList]
  have a1 : ∀ v : Str, List.lookup nm.toList [("class".toList, v)] = none := by
    intro v; rw [List.lookup, e1]; rfl
  have a2 : ∀ v : Str, List.lookup nm.toList [("style".toList, v)] = none := by
    intro v; rw [List.lookup, e2]; rfl
  cases d.classes <;> cases d.style <;> simp only [a1] <;> try split
  all_goals first | (simp only [a2]; simp) | simp

end SvelteSSR.Pkg11Bindings04
