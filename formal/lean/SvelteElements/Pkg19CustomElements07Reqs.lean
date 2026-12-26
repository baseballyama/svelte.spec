/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": the requirements of
  sec-custom-element-data for every program of `Pkg19CustomElements07.lean`.

  * ce.data.setter: `defined_setter`, `setter_receives`, `mem_setterNames`, `define_registers`;
  * ce.data.defined-no-setter: `defined_no_setter`;
  * ce.data.undefined-object: `undefined_object`, `object_own`;
  * ce.data.undefined-primitive: `undefined_primitive`;
  * ce.data.case: `written_names`, `mount_calls`, `object_own`;
  * ce.data.update: `flush_calls`, `flush_current`, `only_runs_call`;
  * ce.data.is-attribute: `is_calls`, `is_as_name`, `ordinary_not_applied`;
  * ce.data.untracked: `setter_untracked`, `deps_exact`, `setter_reads_ignored`;
  * ce.data.event-attribute: `event_not_applied`, `event_handled`.
  `Pkg19CustomElements07Land.lean` adds where the values arrive on the page, and `Pkg19CustomElements07Is.lean`
  the `is` attributes with an expression. The satisfiability of the hypotheses is in `Pkg19CustomElements07Examples.lean`.
-/
import SvelteElements.Pkg19CustomElements07Inv

namespace SvelteElements.Pkg19CustomElements07

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events02 (HExpr startsWithOn POp eventAttributeTarget)
open SvelteRender.Pkg12Events03 (ES EOp estep EReach AV delegates)

set_option linter.unusedSectionVars false

variable {V U : Type} [DecidableEq V] [DecidableEq U] {W : World V} {S : St V U}

/-- The name of an attribute that SetCustomElementData applies is not `is` in the DOM. -/
theorem not_is (h : Inv W S) {x : Nat} {n : String} (hn : Named W S x n) : lower n ≠ "is" := by
  obtain ⟨el, hx, _, hm⟩ := hn
  have hok := (h.core.src x el hx).1
  simp only [TEl.ok, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hok
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, hd⟩ := List.mem_filterMap.mp hp
  rw [(data_name hd).1]; exact hok.2 i hi

/-- An attribute with a call belongs to a custom element. -/
theorem named_of_call (h : Inv W S) {x : Nat} {n : String} {c : Call V} (hc : c ∈ calls x n S.trace) :
    Named W S x n := by
  obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp hc
  have := h.core.evs e he
  cases e with
  | call y m v r s =>
    simp only at hm
    split at hm
    · rename_i hy; obtain ⟨rfl, rfl⟩ := hy; exact this
    · cases hm
  | _ => cases hm

/-- **What a sequence of calls leaves** (ce.data.setter to ce.data.undefined-primitive), in every state that a
    program reaches: the values assigned to the property are those of the calls that assign it, in order
    and unchanged, and the content attribute is that of the last call that does not (`attrAfter`), whatever
    the String that the algorithm last set, the other attributes, the setters and the upgrades in between.
    The attribute is written under its lowercased name, so the statement about it needs that no other
    attribute of the element has the same name in another case (`Alone`). -/
theorem applied (h : Reach W S) (x : Nat) (n : String) :
    assigned x n S.trace = ((calls x n S.trace).filter (Call.toProp W.D)).map (·.val) ∧
    ∀ el, S.els x = some el → Alone W el.src n → calls x n S.trace ≠ [] →
      getAttr (lower n) el.attrs = attrAfter W.D (calls x n S.trace) := by
  have hi := inv_reach h
  refine ⟨hi.core.asg x n, fun el hx ha hc => hi.core.attr x el hx n ha ?_⟩
  obtain ⟨c, cs, he⟩ := List.exists_cons_of_ne_nil hc
  exact not_is hi (named_of_call hi (c := c) (by rw [he]; exact List.mem_cons_self ..))

/-! ## ce.data.setter -/

/-- SetterNames (sec-setternames, ce.data.setter): a name with a setter on the element or on an object of
    its prototype chain before `Element.prototype`, but for the three excluded names. -/
theorem mem_setterNames (el : El V U) (n : String) : n ∈ el.setterNames ↔
    (∃ l ∈ el.own :: el.layers, ∃ f, (n, .acc (some f)) ∈ l) ∧ n ≠ "innerHTML" ∧ n ≠ "textContent" ∧
      n ≠ "innerText" := by
  unfold El.setterNames setterKeys
  simp only [List.mem_filter, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨l, hl, p, hp, hs⟩, hn⟩
    refine ⟨⟨l, hl, ?_⟩, by simpa using hn⟩
    obtain ⟨k, s⟩ := p
    cases s with
    | data => cases hs
    | acc f => cases f with
      | none => cases hs
      | some f => cases hs; exact ⟨f, hp⟩
  · rintro ⟨⟨l, hl, f, hf⟩, hn⟩
    exact ⟨⟨l, hl, _, hf, rfl⟩, by simpa using hn⟩

/-- `customElements.define` registers a name, for good (ce.data.setter: the element is defined). -/
theorem define_registers (S : St V U) (d : Def V) (ops : List (Op V U)) :
    registered (ops.foldl (step W) (step W S (.define d))).reg d.name = true := by
  have h0 : registered (step W S (.define d)).reg d.name = true := by
    simp only [step]
    split
    · assumption
    · simp [registered]
  have runs : ∀ (es : List (Eff V)) (S : St V U), (runAll W S es).1.reg = S.reg := by
    have data : ∀ (S : St V U) x n v, (setData W S x n v).reg = S.reg := by
      intro S x n v
      unfold setData
      split
      · rfl
      · rename_i el _
        simp only
        cases (setCEData W.D el.src.key (registered S.reg el.src.key) el.setterNames
          ⟨S.seen, el.last⟩ n v).1 with
        | prop w =>
          simp only [perform, assign]
          split
          · rw [runP_eq]; rfl
          · rfl
          · rfl
        | _ => rfl
    intro es
    induction es with
    | nil => intro S; rfl
    | cons e es ih =>
      intro S
      unfold runAll
      simp only [ih]
      split
      · unfold runE
        rw [runP_eq]
        simp only
        split
        · rfl
        · rw [data]
      · rfl
  generalize step W S (.define d) = S1 at h0
  induction ops generalizing S1 with
  | nil => exact h0
  | cons o ops ih =>
    apply ih
    cases o with
    | mount t =>
      simp only [step, mount]
      split
      · split
        · simp only [runs]; exact h0
        · exact h0
      · exact h0
    | define d' =>
      simp only [step]
      split
      · exact h0
      · simp only [registered, List.any_append, Bool.or_eq_true] at h0 ⊢; exact .inl h0
    | flush => simp only [step, runs]; exact h0
    | _ => exact h0

/-- **A defined custom element with a setter** (ce.data.setter): when the key was registered and the element
    had a setter of that name at every call for an attribute, the values assigned to the property are
    exactly the values of the calls, unchanged, and the element has no such content attribute. With
    `flush_calls`, these are the values of the expression. -/
theorem defined_setter (h : Reach W S) {x : Nat} {n : String}
    (hs : ∀ c ∈ calls x n S.trace, c.reg = true ∧ c.hs = true) :
    assigned x n S.trace = (calls x n S.trace).map (·.val) ∧
    ∀ el, S.els x = some el → Alone W el.src n → calls x n S.trace ≠ [] →
      getAttr (lower n) el.attrs = none := by
  obtain ⟨h1, h2⟩ := applied h x n
  have hp : ∀ c ∈ calls x n S.trace, c.toProp W.D = true := fun c hc => by
    obtain ⟨a, b⟩ := hs c hc; simp [Call.toProp, a, b]
  refine ⟨by rw [h1, List.filter_eq_self.mpr hp], fun el hx ha hc => ?_⟩
  rw [h2 el hx ha hc]
  generalize calls x n S.trace = cs at hp
  unfold attrAfter
  suffices ∀ a, cs.foldl (fun a c => if c.toProp W.D then a else attrOf W.D c.val) a = a from this _
  induction cs with
  | nil => intro a; rfl
  | cons c cs ih =>
    intro a
    simp only [List.foldl_cons, hp c (List.mem_cons_self ..), ↓reduceIte]
    exact ih (fun c hc => hp c (List.mem_cons_of_mem _ hc)) a

/-- **The setter is called with the value** (ce.data.setter, ce.data.untracked): when the key is registered,
    the element has a setter of that name and the nearest property of that name is an accessor with the
    setter `f`, a call of SetCustomElementData assigns the property and runs `f` with the value itself, with
    no active reaction, once, and does nothing else. It holds in any state, so also between two effects of a
    flush; `flush_lands` and `mount_lands` (`Pkg19CustomElements07Land.lean`) are about programs. -/
theorem setter_receives {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    {f : V → Prog V} (hr : registered S.reg el.src.key = true) (hn : n ∈ el.setterNames)
    (hf : el.slot W n = some (.acc (some f))) (v : V) :
    (setData W S x n v).trace = S.trace ++
      [.call x n v true true, .assign x n v, .recv x n v] ++ (f v).evs (some (x, n)) S.σ false ∧
    (setData W S x n v).els x = some el := by
  have hc : el.setterNames.contains n = true := List.contains_iff_mem.mpr hn
  have ha : (setCEData W.D el.src.key true el.setterNames ⟨S.seen, el.last⟩ n v).1 = .prop v :=
    data_setter W.D el.src.key n el.setterNames ⟨S.seen, el.last⟩ v hn
  have hl : (setCEData W.D el.src.key true el.setterNames ⟨S.seen, el.last⟩ n v).2.last = el.last := by
    simp [setCEData, ceAct, hn]
  unfold setData
  simp only [hx, hr, ha, hl, perform, assign]
  have hf' : ({ el with last := el.last } : El V U).slot W n = some (.acc (some f)) := hf
  simp only [hf']
  rw [runP_eq]
  have hc' : ({ el with last := el.last } : El V U).setterNames.contains n = true := hc
  simp only [hc', St.log, St.put]
  simp

/-! ## ce.data.defined-no-setter, ce.data.undefined-object, ce.data.undefined-primitive -/

/-- The last call, when it does not assign the property. -/
theorem last_attr (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    (ha : Alone W el.src n) {cs : List (Call V)} {c : Call V} (hc : calls x n S.trace = cs ++ [c])
    (hp : c.toProp W.D = false) :
    getAttr (lower n) el.attrs = attrOf W.D c.val ∧
      assigned x n S.trace = (cs.filter (Call.toProp W.D)).map (·.val) := by
  obtain ⟨h1, h2⟩ := applied h x n
  refine ⟨?_, ?_⟩
  · rw [h2 el hx ha (by rw [hc]; simp), hc, attrAfter_snoc, hp]; rfl
  · rw [h1, hc]; simp [hp]

/-- **A defined custom element without the setter** (ce.data.defined-no-setter): in every state, when the
    key was registered and SetterNames of the element did not contain the name at the last call for an
    attribute, the content attribute is ToString of the value (an object as well), or absent for undefined
    and null, whatever the earlier values were, and the value is not assigned to the property. -/
theorem defined_no_setter (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    (ha : Alone W el.src n) {cs : List (Call V)} {c : Call V} (hc : calls x n S.trace = cs ++ [c])
    (hr : c.reg = true) (hs : c.hs = false) :
    getAttr (lower n) el.attrs = attrOf W.D c.val ∧
      assigned x n S.trace = (cs.filter (Call.toProp W.D)).map (·.val) :=
  last_attr h hx ha hc (by simp [Call.toProp, hr, hs])

/-- **An object on a custom element that is not defined** (ce.data.undefined-object): when the key was not
    registered at the last call for an attribute and the value is an object, it is the last value assigned to
    the property of that name, and the content attribute is what the earlier calls left. -/
theorem undefined_object (h : Reach W S) {x : Nat} {n : String} {cs : List (Call V)} {c : Call V}
    (hc : calls x n S.trace = cs ++ [c]) (hr : c.reg = false) (ho : W.D.kind c.val = .object) :
    assigned x n S.trace = (cs.filter (Call.toProp W.D)).map (·.val) ++ [c.val] ∧
    ∀ el, S.els x = some el → Alone W el.src n → getAttr (lower n) el.attrs = attrAfter W.D cs := by
  obtain ⟨h1, h2⟩ := applied h x n
  have hp : c.toProp W.D = true := by simp [Call.toProp, hr, ho]
  refine ⟨by rw [h1, hc]; simp [hp], fun el hx ha => ?_⟩
  rw [h2 el hx ha (by rw [hc]; simp), hc, attrAfter_snoc, hp]; rfl

/-- **Another value on a custom element that is not defined** (ce.data.undefined-primitive): when the key was
    not registered at the last call for an attribute and the value is not an object (a function is not one),
    the content attribute is ToString of the value, or absent for undefined and null, whatever the earlier
    values were, and the value is not assigned to the property. -/
theorem undefined_primitive (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    (ha : Alone W el.src n) {cs : List (Call V)} {c : Call V} (hc : calls x n S.trace = cs ++ [c])
    (hr : c.reg = false) (ho : W.D.kind c.val ≠ .object) :
    getAttr (lower n) el.attrs = attrOf W.D c.val ∧
      assigned x n S.trace = (cs.filter (Call.toProp W.D)).map (·.val) :=
  last_attr h hx ha hc (by simp [Call.toProp, hr, ho])

/-- An attribute without a value has the value true (ce.data.undefined-primitive), and a text value its
    String. -/
theorem text_values (n s : String) (h : special n = false) :
    (Item.text n none : Item V U).data W = some (n, .ret W.yes) ∧
    (Item.text n (some s) : Item V U).data W = some (n, .ret (W.str s)) := by
  simp [Item.data, Item.event, Item.name, h]

/-- **The property has the name written in the source** (ce.data.case, ce.data.undefined-object): on an
    element without an accessor of that name, an object assigned while the key is not registered is the value of
    the own property named exactly `n`; no other own property changes, not even one whose name differs only in
    case, and no content attribute does. -/
theorem object_own (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    (hr : registered S.reg el.src.key = false) (hf : ∀ f, el.slot W n ≠ some (.acc f)) {v : V}
    (ho : W.D.kind v = .object) :
    ∃ el', (setData W S x n v).els x = some el' ∧ getAttr n el'.own = some (.data v) ∧
      (∀ m, m ≠ n → getAttr m el'.own = getAttr m el.own) ∧ el'.attrs = el.attrs := by
  have hk : el.src.key ∉ S.seen := fun hm => by
    have := (inv_reach h).core.seen _ hm; rw [hr] at this; cases this
  have ha := data_undefined_object W.D el.src.key n el.setterNames ⟨S.seen, el.last⟩ v hk ho
  unfold setData
  simp only [hx, hr, ha, perform, assign]
  have hf' : ∀ (l : List (String × String)) f, ({ el with last := l } : El V U).slot W n ≠ some (.acc f) :=
    fun _ => hf
  split
  · rename_i f hs; exact absurd hs (hf' _ _)
  · rename_i hs; exact absurd hs (hf' _ _)
  · exact ⟨{ el with last := _, own := setAttr n (.data v) el.own },
      by simp only [St.put, ↓reduceIte]; rfl, getAttr_setAttr_same _ _ _,
      fun m hm => getAttr_setAttr_ne _ hm _, rfl⟩

/-! ## ce.data.case -/

/-- **Names are those of the source** (ce.data.case), in every state: whatever SetCustomElementData did to an
    element, a call, an assignment, a setter that ran, a change of the content attribute, it did under the name
    that an attribute of the start tag has, with its case. The attribute is not an event attribute, `class`,
    `style` or `autofocus`. `mount_calls` and `flush_calls` say that each attribute is applied. -/
theorem written_names (h : Reach W S) {x : Nat} {n : String}
    (he : (∃ v r s, .call x n v r s ∈ S.trace) ∨ (∃ v, .assign x n v ∈ S.trace) ∨
      (∃ v, .recv x n v ∈ S.trace) ∨ (∃ s, .attr x n s ∈ S.trace)) :
    ∃ el, S.els x = some el ∧ ∃ i ∈ el.src.items, i.name = n ∧ i.event = none ∧ special n = false := by
  have hn : Named W S x n := by
    rcases he with ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> exact (inv_reach h).core.evs _ he
  obtain ⟨el, hx, _, hm⟩ := hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, hd⟩ := List.mem_filterMap.mp hp
  obtain ⟨h1, h2, h3⟩ := data_name hd
  exact ⟨el, hx, i, hi, h1.symm, h2, by rw [h1]; exact h3⟩

/-! ## ce.data.update -/

/-- The value of the last call for an attribute. -/
def lastValue (S : St V U) (x : Nat) (n : String) : Option V :=
  (calls x n S.trace).getLast?.map (·.val)

/-- **A flush performs SetCustomElementData again when the value changed** (ce.data.update), in every state
    and for every attribute of a custom element that is not an event attribute, `class`, `style` or
    `autofocus`: with `v` the current value of its expression, there is no call when `v` is the value of the
    last call, and otherwise exactly one, with `v`, the key looked up in the registry, and the setters
    that the element has. -/
theorem flush_calls (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el)
    (hc : el.src.custom = true) {n : String} {p : Prog V} (hp : (n, p) ∈ el.src.data W) :
    calls x n (step W S .flush).trace = calls x n S.trace ++
      if lastValue S x n = some (p.val S.σ true) then []
      else [⟨p.val S.σ true, registered S.reg el.src.key, el.setterNames.contains n⟩] := by
  have hi := inv_reach h
  obtain ⟨e, he, rfl, rfl, rfl⟩ := hi.all x el hx hc _ hp
  have hk := hi.effs e he
  obtain ⟨_, _, _, d⟩ := runAll_spec S.effs hi.core fun e he => (hi.effs e he).named
  show calls _ _ (runAll W S S.effs).1.trace = _
  rw [d, newCalls_of S hi.nodup he]
  congr 1
  unfold newCalls lastValue callOf
  rw [hk.last, hx]
  by_cases hq : e.prev = some (e.code.val S.σ true)
  · simp [hq, Eff.now]
  · have hd : e.dirty = true := by
      cases hd : e.dirty with
      | true => rfl
      | false => exact absurd (hk.current hd).1 hq
    simp [hq, hd, Eff.now]

/-- **After a flush, every attribute was last applied with its current value** (ce.data.update). -/
theorem flush_current (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el)
    (hc : el.src.custom = true) {n : String} {p : Prog V} (hp : (n, p) ∈ el.src.data W) :
    lastValue (step W S .flush) x n = some (p.val S.σ true) := by
  unfold lastValue
  rw [flush_calls h hx hc hp]
  split
  · rename_i hq; rw [List.append_nil]; exact hq
  · simp

/-- Only the creation of an element and a flush perform SetCustomElementData (ce.data.update): an assignment
    to state, a definition of a class and the operations on nodes and handlers do nothing at once. -/
theorem only_runs_call (W : World V) (S : St V U) (o : Op V U) (hm : ∀ t, o ≠ .mount t) (hf : o ≠ .flush) :
    (step W S o).trace = S.trace := by
  cases o with
  | mount t => exact absurd rfl (hm t)
  | flush => exact absurd rfl hf
  | define d => simp only [step]; split <;> rfl
  | _ => rfl

/-- **The creation of a custom element** (sec-custom-element-data-client, ce.data.case): each attribute that
    is not an event attribute, `class`, `style` or `autofocus` is applied once, under its name as written, with
    the value of its expression. -/
theorem mount_calls (h : Reach W S) {t : TEl V U} (hok : t.ok = true) (hc : t.custom = true) {n : String}
    {p : Prog V} (hp : (n, p) ∈ t.data W) :
    calls S.ev.page.doc.size n (step W S (.mount t)).trace =
      [⟨p.val S.σ true, registered S.reg t.key, (El.new W S.reg t).setterNames.contains n⟩] := by
  have hi := inv_reach h
  have hf := fresh_none hi.core
  simp only [step, mount, hok, hc, ↓reduceIte, St.put, St.log]
  generalize hT1 : ((t.items.filter fun i => i.event.isNone && special i.name).map fun i =>
    (Event.other S.ev.page.doc.size i.name : Event V)) = T1
  have q1 : ∀ e ∈ T1, e.quiet ∧ ∀ (S' : St V U), e.ok W S' := by
    rw [← hT1]; intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact ⟨trivial, fun _ => trivial⟩
  have hcore := created_core hi.core t hok T1 (fun e he => (q1 e he).1) (fun S' e he => (q1 e he).2 S')
  have hsrc := (new_spec W S.reg t).1
  obtain ⟨_, _, _, d⟩ := runAll_spec (t.effs W S.ev.page.doc.size) hcore (by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact ⟨_, upd_same .., by rw [hsrc]; exact hc, by rw [hsrc]; exact List.mem_map_of_mem hp⟩)
  refine (d _ n).trans ?_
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
  rw [newCalls_of _ hnd hm]
  simp only
  rw [calls_append, calls_quiet _ _ T1 fun e he => (q1 e he).1, calls_none hi.core hf]
  simp [newCalls, callOf, upd, hsrc, Eff.now]

/-! ## ce.data.is-attribute -/

/-- **A regular element with an `is` attribute is a custom element whose key is the value of `is`**
    (ce.data.is-attribute), whatever its local name: its attributes are applied with SetCustomElementData, at
    its creation and at the flushes, and the registry is asked for `k`, or for the local name if `k` is
    the empty String. -/
theorem is_calls (h : Reach W S) {t : TEl V U} {k : String} (hk : t.is = some k) :
    t.custom = true ∧
    (t.ok = true → ∀ n p, (n, p) ∈ t.data W → calls S.ev.page.doc.size n (step W S (.mount t)).trace =
      [⟨p.val S.σ true, registered S.reg (if k = "" then t.name else k), (El.new W S.reg t).setterNames.contains n⟩]) ∧
    ∀ x el, S.els x = some el → el.src = t → ∀ n p, (n, p) ∈ t.data W →
      lastValue S x n ≠ some (p.val S.σ true) →
      calls x n (step W S .flush).trace =
        calls x n S.trace ++ [⟨p.val S.σ true, registered S.reg (if k = "" then t.name else k), el.setterNames.contains n⟩] := by
  have hkey : t.key = if k = "" then t.name else k := by simp [TEl.key, ceKey, hk]
  have hc : t.custom = true := by simp [TEl.custom, hk]
  refine ⟨hc, fun hok n p hp => by rw [← hkey]; exact mount_calls h hok hc hp, ?_⟩
  rintro x el hx rfl n p hp hv
  rw [flush_calls h hx hc hp, ite_eq_right hv, hkey]

/-- The element `el` with another start tag. -/
def El.tag (t : TEl V U) (el : El V U) : El V U := { el with src := t }

/-- **An element with `is="k"` behaves as an element named `k`** (ce.data.is-attribute): a call of
    SetCustomElementData depends on the start tag only through the key. With the same properties and
    prototype chain, an element with the local name `k` gets the same events, attributes and properties,
    whether `k` is registered or not. -/
theorem is_as_name (S : St V U) {x : Nat} {el : El V U} (hx : S.els x = some el) {k : String}
    (hk : el.src.is = some k) (hne : k ≠ "") (items : List (Item V U)) (n : String) (v : V) :
    let S' := setData W (S.put x (el.tag { name := k, is := none, items })) x n v
    let S'' := setData W S x n v
    S'.trace = S''.trace ∧ S'.seen = S''.seen ∧ S'.active = S''.active ∧
      S'.els x = (S''.els x).map (El.tag { name := k, is := none, items }) := by
  have h1 : ({ name := k, is := none, items } : TEl V U).key = el.src.key := by
    simp [TEl.key, ceKey, hk, hne]
  have hx' : (S.put x (el.tag { name := k, is := none, items })).els x =
      some (el.tag { name := k, is := none, items }) := by simp [St.put]
  unfold setData
  simp only [hx, hx']
  simp only [show ∀ (t : TEl V U), (el.tag t).src = t from fun _ => rfl, h1,
    show ∀ (t : TEl V U), (el.tag t).setterNames = el.setterNames from fun _ => rfl,
    show ∀ (t : TEl V U), (el.tag t).last = el.last from fun _ => rfl,
    show ∀ e, (S.put x e).reg = S.reg from fun _ => rfl,
    show ∀ e, (S.put x e).seen = S.seen from fun _ => rfl]
  generalize setCEData W.D el.src.key (registered S.reg el.src.key) el.setterNames ⟨S.seen, el.last⟩ n v = r
  cases r.1 with
  | prop w =>
    obtain ⟨q, hq⟩ : ∃ q, q = el.slot W n := ⟨_, rfl⟩
    have h2 : ({ el with last := r.2.last } : El V U).slot W n = q := hq.symm
    have h3 : ({ el with src := { name := k, items }, last := r.2.last } : El V U).slot W n = q := hq.symm
    have h4 : ({ el with last := r.2.last } : El V U).setterNames = el.setterNames := rfl
    have h5 : ({ el with src := { name := k, items }, last := r.2.last } : El V U).setterNames =
      el.setterNames := rfl
    simp only [perform, assign, El.tag, h2, h3, h4, h5]
    cases q with
    | none => simp [St.log, St.put, El.tag]
    | some s =>
      cases s with
      | data => simp [St.log, St.put, El.tag]
      | acc f =>
        cases f with
        | none => simp [St.log, St.put, El.tag]
        | some f => simp [runP_eq, St.log, St.put, El.tag]
  | removeAttr => simp [perform, St.log, St.put, El.tag]; exact ⟨Iff.rfl, rfl⟩
  | setAttr => simp [perform, St.log, St.put, El.tag]; exact Iff.rfl
  | nothing => simp [perform, St.log, St.put, El.tag]; exact Iff.rfl

/-- An element whose name has no `-` and that has no `is` attribute is not a custom element
    (ce.data.is-attribute): SetCustomElementData is never performed for it. -/
theorem ordinary_not_applied (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el)
    (hc : el.src.custom = false) (n : String) : calls x n S.trace = [] ∧ assigned x n S.trace = [] := by
  have hi := inv_reach h
  have h0 : calls x n S.trace = [] := by
    cases hs : calls x n S.trace with
    | nil => rfl
    | cons c cs =>
      obtain ⟨el', h1, h2, _⟩ := named_of_call hi (c := c) (x := x) (n := n) (by rw [hs]; exact List.mem_cons_self ..)
      rw [hx] at h1; cases h1; rw [hc] at h2; cases h2
  exact ⟨h0, by rw [hi.core.asg, h0]; rfl⟩

/-! ## ce.data.untracked -/

/-- **`$effect.tracking()` is false in a setter** (ce.data.untracked), in every program and whatever the
    setters do, while it is true in the expression of an attribute, which the same effect evaluates. -/
theorem setter_untracked (h : Reach W S) {w : Site} {b : Bool} (he : .track w b ∈ S.trace) :
    b = w.isNone := by
  have := (inv_reach h).core.evs _ he
  cases w with
  | none => exact this
  | some p => exact this.1

/-- **State that a setter reads is not a dependency** (ce.data.untracked): in every state, the dependencies of
    the effect of an attribute are exactly the signals that its expression read in its last run, in which
    it had the value of the last call. The setters that ran in that run do not appear. -/
theorem deps_exact (h : Reach W S) {e : Eff V} (he : e ∈ S.effs) :
    ∃ σ₀, e.deps = e.code.reads σ₀ true [] ∧ lastValue S e.el e.name = some (e.code.val σ₀ true) := by
  have hk := (inv_reach h).effs e he
  obtain ⟨σ₀, h1, h2, _⟩ := hk.run
  exact ⟨σ₀, h1, by unfold lastValue; rw [hk.last, h2]⟩

/-- **A change of state that only a setter reads causes no run** (ce.data.untracked): after a flush, when the
    signals that the expression of an attribute reads keep their values, whatever the other signals become,
    its effect is not scheduled, and the next flush performs no call for the attribute. -/
theorem setter_reads_ignored (h : Reach W S) {x : Nat} {el : El V U}
    (hx : (step W S .flush).els x = some el) (hc : el.src.custom = true) {n : String} {p : Prog V}
    (hp : (n, p) ∈ el.src.data W) (σ : Sig → V)
    (hs : ∀ s ∈ p.reads S.σ true [], σ s = S.σ s) :
    let S' := step W (step W S .flush) (.set σ)
    (∃ e ∈ S'.effs, e.el = x ∧ e.name = n ∧ e.code = p ∧ e.dirty = false) ∧
      calls x n (step W S' .flush).trace = calls x n (step W S .flush).trace := by
  have hi := inv_reach h
  have hF : Reach W (step W S .flush) := h.step .flush
  have hσ : (step W S .flush).σ = S.σ :=
    (runAll_spec S.effs hi.core fun e he => (hi.effs e he).named).2.1.σ
  have hcl : ∀ e ∈ (step W S .flush).effs, e.dirty = false := by
    intro e' he'
    have h2 : (runAll W S S.effs).2 = _ :=
      (runAll_spec S.effs hi.core fun e he => (hi.effs e he).named).2.2.1
    simp only [step] at he'
    rw [h2] at he'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp he'
    split
    · rfl
    · rename_i hd; simpa using hd
  obtain ⟨e, he, h1, h2, h3⟩ := (inv_reach hF).all x el hx hc _ hp
  have hsame := (runAll_spec S.effs hi.core fun e he => (hi.effs e he).named).2.1.same x
  rw [show (runAll W S S.effs).1.els x = some el from hx] at hsame
  obtain ⟨el0, hx0, hsrc⟩ : ∃ el0, S.els x = some el0 ∧ el.src = el0.src := by
    cases h0 : S.els x with
    | none => rw [h0] at hsame; cases hsame
    | some el0 =>
      rw [h0] at hsame
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsame
      exact ⟨el0, rfl, hsame.1⟩
  have hd := ((inv_reach hF).effs e he).current (hcl e he)
  simp only at h2 h3 ⊢
  refine ⟨⟨_, List.mem_map_of_mem he, h1, h2, h3, ?_⟩, ?_⟩
  · simp only [hcl e he, Bool.false_or, List.any_eq_false, decide_eq_true_eq, ne_eq, Decidable.not_not]
    intro s hm
    rw [hd.2, h3, hσ] at hm
    rw [hσ]; exact hs s hm
  · have hx' : (step W (step W S .flush) (.set σ)).els x = some el := hx
    rw [flush_calls (hF.step (.set σ)) hx' hc hp]
    have hv : p.val σ true = p.val S.σ true := (prog_congr σ S.σ true p [] hs).1
    have hl : lastValue (step W (step W S .flush) (.set σ)) x n = some (p.val S.σ true) :=
      flush_current h hx0 (by rw [← hsrc]; exact hc) (by rw [← hsrc]; exact hp)
    refine (congrArg (_ ++ ·) (ite_eq_left ?_)).trans (List.append_nil _)
    exact hl.trans (congrArg some hv.symm)

/-! ## ce.data.event-attribute -/

/-- **SetCustomElementData is not performed for an event attribute** (ce.data.event-attribute), in every
    state, whatever the registry and the setters of the element contain, also one of that name: there is no
    call, the property is not assigned, no setter runs for it, and no content attribute is set or removed. The
    element has no such attribute, unless another attribute has the same name in another case. -/
theorem event_not_applied (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {i : Item V U}
    (hm : i ∈ el.src.items) (he : i.event.isSome = true) :
    calls x i.name S.trace = [] ∧ assigned x i.name S.trace = [] ∧
      (∀ v, .recv x i.name v ∉ S.trace) ∧ (∀ s, .attr x i.name s ∉ S.trace) ∧
      ((∀ m ∈ (el.src.data W).map (·.1), lower m ≠ lower i.name) → getAttr (lower i.name) el.attrs = none) := by
  have hi := inv_reach h
  have hok := (hi.core.src x el hx).1
  simp only [TEl.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hok
  have hN : ¬ Named W S x i.name := by
    rintro ⟨el', h1, _, h2⟩
    rw [hx] at h1; cases h1
    obtain ⟨p, hp, hpn⟩ := List.mem_map.mp h2
    obtain ⟨j, hj, hd⟩ := List.mem_filterMap.mp hp
    obtain ⟨h3, h4, _⟩ := data_name hd
    have : j = i := nodup_unique hok.1 j hj i hm (by rw [← h3, hpn])
    subst this; rw [h4] at he; cases he
  have h0 : calls x i.name S.trace = [] := by
    cases hs : calls x i.name S.trace with
    | nil => rfl
    | cons c cs => exact absurd (named_of_call hi (c := c) (by rw [hs]; exact List.mem_cons_self ..)) hN
  refine ⟨h0, by rw [hi.core.asg, h0]; rfl, fun v hv => hN (hi.core.evs _ hv),
    fun s hs => hN (hi.core.evs _ hs), fun ha => ?_⟩
  rw [hi.core.attr x el hx i.name (fun m hm' he => absurd he (ha m hm')) (hok.2 i hm), h0]; rfl

/-- **An event attribute of a custom element is handled as an event attribute** (ce.data.event-attribute,
    event.custom-element), in every state, whatever the registry and the setters of the element contain. The
    page of events of the state is one that `SvelteRender/Pkg12Events03.lean` reaches, the element is on it
    with exactly its event attributes, and so the conclusions of `attribute_called` hold: for every event, the
    handler is called only by an event of the type that the name gives, and by such an event exactly once,
    by event delegation if the type is delegated and by a listener on the element otherwise, unless an
    earlier handler stops the event. -/
theorem event_handled (h : Reach W S) {x : Nat} {el : El V U} (hx : S.els x = some el) {n : String}
    {c : Prog V} {e : HExpr U} (hm : .expr n c e ∈ el.src.items) (hn : startsWithOn n = true)
    (ev : SvelteRender.Pkg12Events03.Ev U) :
    let T := eventAttributeTarget n
    let calls := S.ev.callsOf ev (.attr x n)
    let value := SvelteRender.Pkg12Events03.evalE S.ev.vals e
    S.ev.OnlyCalls ev (.attr x n) x n value.fn? ∧
    ∀ u, value = .fn u → ev.type = T.type →
      (delegates n = false → S.ev.Reaches ev x T.capture →
        calls = [(.attr x n, u, .node x, [.event], .managed, x, T.capture)] ∨
          (calls = [] ∧ S.ev.StoppedAt ev x T.capture)) ∧
      (delegates n = true → ∀ r, S.ev.Delegates ev x r →
        (∃ b, b ≠ x ∧ calls = [(.attr x n, u, .node x, [.event], .delegated, b, false)]) ∨
          (calls = [] ∧ S.ev.StoppedUpTo ev x r)) := by
  have hi := inv_reach h
  obtain ⟨e', h1, h2⟩ := (hi.core.src x el hx).2
  have hmem : (n, e) ∈ e'.decl.events := by
    rw [h2, decl_events]
    exact List.mem_filterMap.mpr ⟨_, hm, by simp [Item.event, hn]⟩
  exact SvelteRender.Pkg12Events03.attribute_called (S := S.ev) ev hi.core.ev h1
    (by rw [h2]; exact decl_merges _) hmem

end SvelteElements.Pkg19CustomElements07
