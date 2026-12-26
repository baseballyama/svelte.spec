/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": where the values of the calls arrive, for every
  program of `Pkg19CustomElements07.lean`.

  `applied` (`Pkg19CustomElements07Reqs.lean`) speaks of the assignments of the trace. Here is what an assignment
  leaves on the page after a flush and after a creation, whatever the other attributes, their setters and
  the other elements do in the same flush:

  * `flush_lands`, `mount_lands` (ce.data.setter, ce.data.undefined-object, ce.data.case): the setter named exactly
    like the attribute is called once with the value of the expression, or, when no accessor of that name
    exists, the own property named exactly like the attribute has that value;
  * `static_text` (ce.data.undefined-primitive, ce.data.defined-no-setter): an attribute without a value gives
    the content attribute "true", and a text attribute its text.
-/
import SvelteElements.Pkg19CustomElements07Reqs

namespace SvelteElements.Pkg19CustomElements07

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events03 (estep)

set_option linter.unusedSectionVars false

variable {V U : Type}

/-- The values with which the setter of the property `n` of the element `x` was called, in order. -/
def received (x : Nat) (n : String) (T : List (Event V)) : List V :=
  T.filterMap fun
    | .recv y m v => if y = x ∧ m = n then some v else none
    | _ => none

theorem received_append (x : Nat) (n : String) (A B : List (Event V)) :
    received x n (A ++ B) = received x n A ++ received x n B := List.filterMap_append ..

theorem received_evs (x : Nat) (n : String) (w : Site) (σ : Sig → V) (b : Bool) :
    ∀ p : Prog V, received x n (p.evs w σ b) = []
  | .ret _ => rfl
  | .get s k => received_evs x n w σ b (k (σ s))
  | .tracking k => received_evs x n w σ b (k b)
  | .out _ k => received_evs x n w σ b k

/-- What concerns the property `m` of the element `y`: its own property of that name, its prototype chain, and
    the values that its setter received. -/
def look (S : St V U) (y : Nat) (m : String) : Option (Option (Slot V) × List (Layer V)) × List V :=
  ((S.els y).map fun e => (getAttr m e.own, e.layers), received y m S.trace)

/-- What an assignment of `v` does to the property, by the nearest property of that name. -/
def land (W : World V) (el : El V U) (n : String) (v : V)
    (q : Option (Option (Slot V) × List (Layer V)) × List V) :
    Option (Option (Slot V) × List (Layer V)) × List V :=
  match el.slot W n with
  | some (.acc (some _)) => (q.1, q.2 ++ [v])
  | some (.acc none) => q
  | _ => (some (some (.data v), el.layers), q.2)

/-- The nearest property depends on what `look` shows only. -/
theorem slot_look (W : World V) {S S' : St V U} {x : Nat} {n : String} {el el' : El V U}
    (hx : S.els x = some el) (hx' : S'.els x = some el') (h : look S' x n = look S x n) :
    el'.slot W n = el.slot W n ∧ el'.layers = el.layers := by
  have h1 := congrArg Prod.fst h
  simp only [look, hx, hx', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  refine ⟨?_, h1.2⟩
  simp only [El.slot, List.cons_append, List.findSome?_cons, h1.1, h1.2]

/-- The choice of SetCustomElementData is that of the requirements. -/
theorem act_prop (W : World V) (S : St V U) (el : El V U) (n : String) (v : V)
    (hseen : ∀ k ∈ S.seen, registered S.reg k = true) :
    let a := (setCEData W.D el.src.key (registered S.reg el.src.key) el.setterNames ⟨S.seen, el.last⟩ n v).1
    if Call.toProp W.D ⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩ then a = .prop v
    else ∀ w, a ≠ .prop w := by
  have hknown : (registered S.reg el.src.key || S.seen.contains el.src.key) = registered S.reg el.src.key := by
    cases h : S.seen.contains el.src.key with
    | false => simp
    | true => simp [hseen _ (List.contains_iff_mem.mp h)]
  simp only [setCEData, hknown, ceAct, Call.toProp]
  generalize registered S.reg el.src.key = reg
  generalize el.setterNames.contains n = hs
  by_cases ho : W.D.kind v = .object
  · cases reg <;> cases hs <;> simp [ho] <;> split <;> simp
  · cases reg <;> cases hs <;> simp [ho] <;> (try split) <;> (try split) <;> simp

theorem slot_last (W : World V) (el : El V U) (l : List (String × String)) (n : String) :
    ({ el with last := l } : El V U).slot W n = el.slot W n := rfl

/-- One call of SetCustomElementData: the property that it assigns, and no other property of any element. -/
theorem look_setData (W : World V) (S : St V U) (x : Nat) (n : String) (v : V) (el : El V U)
    (hx : S.els x = some el) (hseen : ∀ k ∈ S.seen, registered S.reg k = true) (y : Nat) (m : String) :
    look (setData W S x n v) y m =
      if y = x ∧ m = n ∧
          Call.toProp W.D ⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩ = true then
        land W el n v (look S x n)
      else look S y m := by
  have ha := act_prop W S el n v hseen
  simp only at ha
  unfold setData
  simp only [hx]
  generalize setCEData W.D el.src.key (registered S.reg el.src.key) el.setterNames ⟨S.seen, el.last⟩ n v = r at ha ⊢
  have hcall : ∀ (a b : Bool) (T : List (Event V)), received y m (.call x n v a b :: T) = received y m T :=
    fun _ _ _ => rfl
  cases hp : Call.toProp W.D ⟨v, registered S.reg el.src.key, el.setterNames.contains n⟩ with
  | true =>
    rw [hp] at ha
    simp only [↓reduceIte] at ha
    rw [ha]
    simp only [perform, assign, slot_last, land, and_true]
    cases hs : el.slot W n with
    | none =>
      by_cases hy : y = x
      · subst hy
        by_cases hm : m = n
        · subst hm
          simp [look, St.put, St.log, hx, received, getAttr_setAttr_same]
        · simp [look, St.put, St.log, hx, received, hm, getAttr_setAttr_ne _ hm]
      · simp [look, St.put, St.log, received, hy]
    | some s =>
      cases s with
      | data w =>
        by_cases hy : y = x
        · subst hy
          by_cases hm : m = n
          · subst hm
            simp [look, St.put, St.log, hx, received, getAttr_setAttr_same]
          · simp [look, St.put, St.log, hx, received, hm, getAttr_setAttr_ne _ hm]
        · simp [look, St.put, St.log, received, hy]
      | acc f =>
        cases f with
        | none =>
          by_cases hy : y = x
          · subst hy
            by_cases hm : m = n
            · subst hm; simp [look, St.put, St.log, hx, received]
            · simp [look, St.put, St.log, hx, received, hm]
          · simp [look, St.put, St.log, received, hy]
        | some f =>
          simp only [runP_eq, look, St.put, St.log, received_append, received_evs]
          by_cases hy : y = x
          · subst hy
            by_cases hm : m = n
            · subst hm; simp [hx, received]
            · simp [hx, received, hm, Ne.symm hm]
          · simp [received, hy, Ne.symm hy]
  | false =>
    rw [hp] at ha
    simp only [Bool.false_eq_true, ↓reduceIte] at ha
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    have own : ∀ el' : El V U, el'.own = el.own → el'.layers = el.layers →
        (if y = x then some el' else S.els y).map (fun e => (getAttr m e.own, e.layers)) =
          (S.els y).map (fun e => (getAttr m e.own, e.layers)) := by
      intro el' h1 h2
      split
      · rename_i hy; rw [hy, hx]; simp [h1, h2]
      · rfl
    have own2 : ∀ a b : El V U, b.own = el.own → b.layers = el.layers →
        (if y = x then some b else if y = x then some a else S.els y).map (fun e => (getAttr m e.own, e.layers)) =
          (S.els y).map (fun e => (getAttr m e.own, e.layers)) := by
      intro a b h1 h2
      split
      · rename_i hy; rw [hy, hx]; simp [h1, h2]
      · rfl
    cases hr : r.1 with
    | prop w => exact absurd hr (ha w)
    | removeAttr =>
      simp only [perform, look, St.put, St.log, received_append]
      refine Prod.ext (own2 _ _ ?_ ?_) ?_
      · rfl
      · rfl
      · split <;> simp [received]
    | setAttr s =>
      simp only [perform, look, St.put, St.log, received_append]
      refine Prod.ext (own2 _ _ ?_ ?_) ?_
      · rfl
      · rfl
      · simp [received]
    | nothing =>
      simp only [perform, look, St.put, St.log, received_append]
      refine Prod.ext (own _ ?_ ?_) ?_
      · rfl
      · rfl
      · simp [received]

section
variable [DecidableEq V] [DecidableEq U]

/-- One run of an effect. -/
theorem look_runE {W : World V} {S : St V U} (h : Core W S) (e : Eff V) {el : El V U}
    (hx : S.els e.el = some el) (y : Nat) (m : String) :
    look (runE W S e).1 y m =
      if e.el = y ∧ e.name = m ∧ e.prev ≠ some (e.now S.σ) ∧ Call.toProp W.D
          ⟨e.now S.σ, registered S.reg el.src.key, el.setterNames.contains e.name⟩ = true then
        land W el e.name (e.now S.σ) (look S y m)
      else look S y m := by
  unfold runE
  rw [runP_eq]
  simp only [Option.isSome_some, Option.map_some]
  have h0 : ∀ y m, look ({ S with active := some (e.code.reads S.σ true []),
                                  trace := S.trace ++ e.code.evs none S.σ true } : St V U) y m = look S y m := by
    intro y m; simp [look, received_append, received_evs]
  have ha : ∀ (S' : St V U) a, look { S' with active := a } y m = look S' y m := fun _ _ => rfl
  by_cases hp : e.prev = some (e.code.val S.σ true)
  · simp only [Eff.now, hp, ↓reduceIte, ne_eq, not_true_eq_false, false_and, and_false]
    exact h0 y m
  · simp only [Eff.now, hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    refine (ha _ _).trans ((look_setData W { S with active := some (e.code.reads S.σ true []),
                                                    trace := S.trace ++ e.code.evs none S.σ true }
      e.el e.name _ el hx h.seen y m).trans ?_)
    rw [h0, h0]
    by_cases hy : e.el = y ∧ e.name = m
    · obtain ⟨rfl, rfl⟩ := hy; simp
    · have : ¬ (y = e.el ∧ m = e.name) := fun ⟨a, b⟩ => hy ⟨a.symm, b.symm⟩
      rw [ite_eq_right (fun q => this ⟨q.1, q.2.1⟩), ite_eq_right (fun q => hy ⟨q.1, q.2.1⟩)]

/-- The runs of effects of other attributes do not concern a property. -/
theorem look_others {W : World V} (y : Nat) (m : String) : ∀ (es : List (Eff V)) {S : St V U}, Core W S →
    (∀ e ∈ es, Named W S e.el e.name) → (∀ e ∈ es, ¬ (e.el = y ∧ e.name = m)) →
    look (runAll W S es).1 y m = look S y m
  | [], _, _, _, _ => rfl
  | e :: es, S, h, hn, ho => by
    obtain ⟨el, hx, _⟩ := hn e (List.mem_cons_self ..)
    unfold runAll
    simp only
    cases hd : e.dirty with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact look_others y m es h (fun f hf => hn f (List.mem_cons_of_mem _ hf))
        fun f hf => ho f (List.mem_cons_of_mem _ hf)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨a, b, _, _⟩ := runE_spec h e (hn e (List.mem_cons_self ..))
      rw [look_others y m es a (fun f hf => b.same.named (hn f (List.mem_cons_of_mem _ hf)))
        fun f hf => ho f (List.mem_cons_of_mem _ hf), look_runE h e hx]
      rw [ite_eq_right fun q => ho e (List.mem_cons_self ..) ⟨q.1, q.2.1⟩]

/-- The runs of the scheduled effects: a property gets what the effect of its attribute gives it. -/
theorem look_runAll {W : World V} : ∀ (es : List (Eff V)) {S : St V U}, Core W S →
    (∀ e ∈ es, Named W S e.el e.name) → (es.map fun e => (e.el, e.name)).Nodup →
    ∀ e ∈ es, ∀ el, S.els e.el = some el →
      look (runAll W S es).1 e.el e.name =
        if e.dirty = true ∧ e.prev ≠ some (e.now S.σ) ∧ Call.toProp W.D
            ⟨e.now S.σ, registered S.reg el.src.key, el.setterNames.contains e.name⟩ = true then
          land W el e.name (e.now S.σ) (look S e.el e.name)
        else look S e.el e.name
  | [], _, _, _, _, _, h, _, _ => by cases h
  | f :: es, S, h, hn, hnd, e, he, el, hx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hn' : ∀ g ∈ es, Named W S g.el g.name := fun g hg => hn g (List.mem_cons_of_mem _ hg)
    obtain ⟨elf, hxf, _⟩ := hn f (List.mem_cons_self ..)
    rcases List.mem_cons.mp he with rfl | he'
    · have hoth : ∀ g ∈ es, ¬ (g.el = e.el ∧ g.name = e.name) := fun g hg ⟨a, b⟩ =>
        hnd.1 (List.mem_map.mpr ⟨g, hg, by rw [a, b]⟩)
      unfold runAll
      simp only
      cases hd : e.dirty with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_and]
        exact look_others _ _ es h hn' hoth
      | true =>
        simp only [↓reduceIte, true_and]
        obtain ⟨a, b, _, _⟩ := runE_spec h e (hn e (List.mem_cons_self ..))
        rw [look_others _ _ es a (fun g hg => b.same.named (hn' g hg)) hoth, look_runE h e hx]
        simp only [true_and]
    · have hne : ¬ (f.el = e.el ∧ f.name = e.name) := fun ⟨a, b⟩ =>
        hnd.1 (List.mem_map.mpr ⟨e, he', by rw [a, b]⟩)
      unfold runAll
      simp only
      cases hd : f.dirty with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact look_runAll es h hn' hnd.2 e he' el hx
      | true =>
        simp only [↓reduceIte]
        obtain ⟨a, b, _, _⟩ := runE_spec h f (hn f (List.mem_cons_self ..))
        have hl : look (runE W S f).1 e.el e.name = look S e.el e.name := by
          rw [look_runE h f hxf, ite_eq_right fun q => hne ⟨q.1, q.2.1⟩]
        obtain ⟨el', h1, h2, h3⟩ := b.same.get hx
        obtain ⟨h4, h5⟩ := slot_look W hx h1 hl
        rw [look_runAll es a (fun g hg => b.same.named (hn' g hg)) hnd.2 e he' el' h1, hl, h2, h3, b.reg, b.σ]
        unfold land
        rw [h4, h5]

variable {W : World V} {S : St V U}

/-- **Where a value arrives** (ce.data.setter, ce.data.undefined-object, ce.data.case): what a run of the effects
    that performs a call with the value `v` for the attribute `n` of an element does with the property. `el` and
    `T` are the element and the trace before, `el'` and `T'` after. When the requirements ask for the
    property (`Call.toProp`):
    a setter that is the nearest property named exactly `n` is called once, with `v` itself, and the own
    property does not change; without an accessor of that name, the own property named exactly `n` is `v`, and no
    setter of that name is called. Otherwise neither changes. -/
def Lands (W : World V) (x : Nat) (n : String) (v : V) (toProp : Bool) (el el' : El V U)
    (T T' : List (Event V)) : Prop :=
  (toProp = true → ∀ f, el.slot W n = some (.acc (some f)) →
    received x n T' = received x n T ++ [v] ∧ getAttr n el'.own = getAttr n el.own) ∧
  (toProp = true → (∀ f, el.slot W n ≠ some (.acc f)) →
    getAttr n el'.own = some (.data v) ∧ received x n T' = received x n T) ∧
  (toProp = false → getAttr n el'.own = getAttr n el.own ∧ received x n T' = received x n T)

theorem lands_of {x : Nat} {n : String} {v : V} {p : Bool} {el el' : El V U} {S S' : St V U}
    (hx : S.els x = some el) (hx' : S'.els x = some el')
    (h : look S' x n = if p = true then land W el n v (look S x n) else look S x n) :
    Lands W x n v p el el' S.trace S'.trace := by
  unfold look at h
  rw [hx, hx'] at h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl f hf
    simp only [↓reduceIte, land, hf, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨h.2, h.1.1⟩
  · rintro rfl hf
    simp only [↓reduceIte, land] at h
    split at h
    · rename_i hs; exact absurd hs (hf _)
    · rename_i hs; exact absurd hs (hf _)
    · simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      exact ⟨h.1.1, h.2⟩
  · rintro rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨h.1.1, h.2⟩

/-- **A flush** (ce.data.setter, ce.data.undefined-object, ce.data.case, ce.data.update), in every state that a program
    reaches, whatever else runs in it: when the value of the expression is not that of the last call, it arrives
    as `Lands` says; when it is, no setter of that name runs and the own property stays. -/
theorem flush_lands (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el)
    (hc : el.src.custom = true) {n : String} {p : Prog V} (hp : (n, p) ∈ el.src.data W) :
    ∃ el', (step W S .flush).els x = some el' ∧
      (lastValue S x n ≠ some (p.val S.σ true) →
        Lands W x n (p.val S.σ true)
          (Call.toProp W.D ⟨p.val S.σ true, registered S.reg el.src.key, el.setterNames.contains n⟩)
          el el' S.trace (step W S .flush).trace) ∧
      (lastValue S x n = some (p.val S.σ true) →
        getAttr n el'.own = getAttr n el.own ∧
          received x n (step W S .flush).trace = received x n S.trace) := by
  have hi := inv_reach h
  obtain ⟨e, he, rfl, rfl, rfl⟩ := hi.all x el hx hc _ hp
  have hk := hi.effs e he
  have hn : ∀ e ∈ S.effs, Named W S e.el e.name := fun e he => (hi.effs e he).named
  obtain ⟨_, b, _, _⟩ := runAll_spec S.effs hi.core hn
  obtain ⟨el', h1, _⟩ := b.same.get hx
  have hl := look_runAll S.effs hi.core hn hi.nodup e he el hx
  have hv : lastValue S e.el e.name = e.prev := hk.last
  refine ⟨el', h1, fun hq => ?_, fun hq => ?_⟩
  · rw [hv] at hq
    have hd : e.dirty = true := by
      cases hd : e.dirty with
      | true => rfl
      | false => exact absurd (hk.current hd).1 hq
    refine lands_of hx h1 (hl.trans ?_)
    have hq' : e.prev ≠ some (e.now S.σ) := hq
    simp only [hd, hq', ne_eq, not_false_eq_true, true_and]
    rfl
  · rw [hv] at hq
    have hq' : e.prev = some (e.now S.σ) := hq
    simp only [hq', ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte] at hl
    have := (lands_of (W := W) (v := e.now S.σ) (p := false) hx h1 (by simpa using hl)).2.2 rfl
    exact this

/-- **The creation of a custom element** (ce.data.setter, ce.data.undefined-object, ce.data.case): the value of each
    attribute arrives as `Lands` says, on the element that `El.new` gives. -/
theorem mount_lands (h : Reach W S) {t : TEl V U} (hok : t.ok = true) (hc : t.custom = true) {n : String}
    {p : Prog V} (hp : (n, p) ∈ t.data W) :
    ∃ el', (step W S (.mount t)).els S.ev.page.doc.size = some el' ∧
      Lands W S.ev.page.doc.size n (p.val S.σ true)
        (Call.toProp W.D ⟨p.val S.σ true, registered S.reg t.key, (El.new W S.reg t).setterNames.contains n⟩)
        (El.new W S.reg t) el' S.trace (step W S (.mount t)).trace := by
  have hi := inv_reach h
  simp only [step, mount, hok, hc, ↓reduceIte, St.put, St.log]
  generalize hT1 : ((t.items.filter fun i => i.event.isNone && special i.name).map fun i =>
    (Event.other S.ev.page.doc.size i.name : Event V)) = T1
  have q1 : ∀ e ∈ T1, e.quiet ∧ ∀ (S' : St V U), e.ok W S' := by
    rw [← hT1]; intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact ⟨trivial, fun _ => trivial⟩
  have r1 : received S.ev.page.doc.size n T1 = [] := by
    rw [← hT1]; unfold received; rw [List.filterMap_eq_nil_iff]
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rfl
  have hcore := created_core hi.core t hok T1 (fun e he => (q1 e he).1) (fun S' e he => (q1 e he).2 S')
  have hsrc := (new_spec W S.reg t).1
  have hn : ∀ e ∈ t.effs W S.ev.page.doc.size, Named W
      { S with ev := estep S.ev (.element t.decl), els := upd S.els S.ev.page.doc.size (El.new W S.reg t),
               trace := S.trace ++ T1 } e.el e.name := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact ⟨_, upd_same .., by rw [hsrc]; exact hc, by rw [hsrc]; exact List.mem_map_of_mem hp⟩
  obtain ⟨_, b, _, _⟩ := runAll_spec (t.effs W S.ev.page.doc.size) hcore hn
  have hnd : ((t.effs W S.ev.page.doc.size).map fun e => (e.el, e.name)).Nodup := by
    simp only [TEl.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := names_nodup (f := Item.data W) (fun i p h => (data_name h).1) hok.1
    unfold TEl.effs TEl.data
    rw [List.map_map]
    refine nodup_of_map (f := Prod.snd) ?_
    rw [List.map_map]
    exact this
  have hm : ({ el := S.ev.page.doc.size, name := n, code := p } : Eff V) ∈ t.effs W S.ev.page.doc.size :=
    List.mem_map_of_mem hp
  have hx : ({ S with ev := estep S.ev (.element t.decl), els := upd S.els S.ev.page.doc.size (El.new W S.reg t),
                      trace := S.trace ++ T1 } : St V U).els S.ev.page.doc.size = some (El.new W S.reg t) :=
    upd_same ..
  obtain ⟨el', h1, _⟩ := b.same.get hx
  have hl := look_runAll _ hcore hn hnd _ hm _ hx
  refine ⟨el', h1, ?_⟩
  have := lands_of (W := W) (n := n) (v := p.val S.σ true)
    (p := Call.toProp W.D ⟨p.val S.σ true, registered S.reg t.key, (El.new W S.reg t).setterNames.contains n⟩)
    hx h1 (hl.trans (by simp only [Eff.now, hsrc, ne_eq, reduceCtorEq, not_false_eq_true, true_and]))
  unfold Lands at this ⊢
  simp only [received_append, r1, List.append_nil] at this
  exact this

/-- **Static attributes** (ce.data.undefined-primitive, ce.data.defined-no-setter), in every state that a program
    reaches: the last call for an attribute without a value has the value true, and for a text its String. Unless
    the element was defined with a setter of that name at that call, the content attribute is `"true"`, or the
    text, and nothing is assigned. -/
theorem static_text (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el)
    (hc : el.src.custom = true) {n : String} {s : Option String} (hm : .text n s ∈ el.src.items)
    (hs : special n = false) (ha : Alone W el.src n) :
    ∃ cs c, calls x n S.trace = cs ++ [c] ∧ c.val = s.elim W.yes W.str ∧
      (¬ (c.reg = true ∧ c.hs = true) → getAttr (lower n) el.attrs = some (s.getD "true") ∧
        c.toProp W.D = false) := by
  have hi := inv_reach h
  have hd : (n, .ret (s.elim W.yes W.str)) ∈ el.src.data W := by
    refine List.mem_filterMap.mpr ⟨_, hm, ?_⟩
    cases s <;> simp [Item.data, Item.event, Item.name, hs]
  obtain ⟨e, he, h1, h2, h3⟩ := hi.all x el hx hc _ hd
  obtain ⟨σ₀, _, hv⟩ := deps_exact h he
  rw [h1, h2, h3] at hv
  simp only [Prog.val] at hv
  unfold lastValue at hv
  obtain ⟨c, hl, hcv⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨cs, hcs⟩ := List.getLast?_eq_some_iff.mp hl
  refine ⟨cs, c, hcs, hcv, fun hn => ?_⟩
  have hk : W.D.kind c.val = .prim ∧ W.D.toStr c.val = s.getD "true" := by
    rw [hcv]; cases s
    · exact ⟨W.yes_kind, W.yes_str⟩
    · exact ⟨W.str_kind _, W.str_str _⟩
  have hp : c.toProp W.D = false := by
    unfold Call.toProp
    rw [hk.1]
    cases hr : c.reg <;> cases hs : c.hs <;> simp [hr, hs] at hn ⊢
  refine ⟨?_, hp⟩
  rw [(last_attr h hx ha hcs hp).1]
  simp [attrOf, hk.1, hk.2]

end

end SvelteElements.Pkg19CustomElements07
