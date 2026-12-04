/-
  Annex D.6 (SvelteRender), the remaining two-way bindings on the reactivity machine (chapter 11:
  sec-bindgroup, sec-bindselectvalue, sec-selectoptions, sec-bindcontent, sec-bindfiles,
  sec-bind-media-two-way).

  `SvelteRender/Rows1112Bind.lean` made the binding effect of a two-way binding an effect of the
  machine of Annex D.1 (`bindEff`: Get of the bound state, then a Set of the element cell inside the
  run of the effect), with the composed system `BStep` around it (assignments of the program, the
  user's changes with the listener's [[Set]], host changes with their queued events and their
  dispatch, Resync, flushes, and every other operation of the machine), and instantiated it for
  `bind:value` of text, number-like and date inputs, `bind:checked`, `bind:open`,
  `bind:indeterminate`, `bind:volume` and `bind:playbackRate`. This file instantiates it for the
  other two-way bindings:

  * `bind:group` of checkboxes (`groupMB`, step 5.b of sec-bindgroup) and of radio buttons
    (`radioMB`, step 5.c, with the rule of HTML that checking a radio button unchecks the other
    buttons of its group, `radioRun`);
  * `bind:value` of a single `select` (`selectMB`, SelectOptions of sec-selectoptions) and of a
    `select multiple` (`multiMB`);
  * `bind:textContent`, `bind:innerText` and `bind:innerHTML` (`contentMB`, sec-bindcontent; the
    serialization of the property after a write is an oracle of the host, `san`);
  * `bind:files` (`filesMB`, sec-bindfiles);
  * `bind:muted` and `bind:paused` (`checkedMB` of `SvelteRender/Rows1112Bind.lean`: ToBoolean of
    the bound value written when it differs, bind.media.muted, bind.media.paused) and
    `bind:currentTime` (`numMB`, bind.media.current-time).

  For each, the theorem `*_shows_after_flush` states what the element shows in every reachable
  state of the composed system with no event queued, after a completed flush that ran the binding
  effect: it is an invariant of the reachable states (`binv_reach`), not a property of one run.
  None of these bindings has Resync, so `rs_nil` shows that no Resync is ever pending
  (`plain_shows_after_flush` needs no hypothesis on it).

  The setup of a binding that assigns the bound state before its binding effect first runs
  (bind.select.initial-undefined, bind.select.multiple-initial-undefined, bind.media.muted,
  bind.media.paused) is `setupVals`, with the reachable states `SReach`; every such state is a
  state of `BReach` (`sreach_breach`), so the theorems above hold with the setup, and
  `select_setup_selected`, `select_setup_none`, `multi_setup_keeps` and `media_setup_keeps` show
  that the first run of the binding effect after the setup writes nothing (the selection, `muted`
  and `paused` are left as they are; `play()` and `pause()` are not called).

  `plainCells_wf`, `all_wf` and `media_wf` show that `MB.WF`, `Acyclic` and `Std` are met by a
  graph with the binding effect of any of them; `wO_laws`, `wGv_distinct`, `witness_heq` and
  `group_multi_nonvacuous` give an oracle (`wO`, on the values `WV`) that meets every hypothesis on
  the oracle of this file together with the hypothesis `heq` on that graph.

  Hypotheses on the oracle (properties of ECMAScript values assumed of the oracle, not axioms):
  `StrictIncludes` (strictly equal values have the same `includes`: two strictly equal objects are
  the same object, ECMA-262 IsStrictlyEqual), `DistinctZ` and `Distinct` (the group or option
  values of the program are pairwise distinct), `SameStrict` (two strictly equal values are "the
  same" as the same values; false for `+0` and `-0`, which are strictly equal and not SameValue),
  `FLStrict` (a FileList is an object, strictly equal only to itself).

  Clause references: sec-bind-runtime-two-way, sec-bindgroup, sec-bindselectvalue,
  sec-selectoptions, sec-bindcontent, sec-bindfiles, sec-bind-media-two-way, sec-flush, sec-set;
  requirements bind.group.radio, bind.group.checkbox, bind.group.order, bind.select.single,
  bind.select.no-match, bind.select.initial-undefined, bind.select.multiple-initial-undefined,
  bind.select.change-event, bind.select.multiple, bind.select.multiple-nullish,
  bind.select.multiple-invalid, bind.content.set, bind.content.input-event, bind.files,
  bind.media.muted, bind.media.paused, bind.media.current-time, bind.runtime.update.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-all-bind.
-/
import SvelteRender.Rows1112Bind

namespace SvelteRender.Rows1112All

open SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.Rows1112
open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ## Assignment bindings without Resync -/

/-- An assignment binding without Resync on the cells `c` (sec-bind-runtime-two-way): [[Get]] is
    Get of the bound state, [[Set]] assigns the value read from the element (the listener of each
    binding of this file), the binding effect is `B.effect`, the host's write of the property is
    `san`. -/
def plainMB {E : Type} (O : BOracle V) (c : Cells V) (B : TwoWay V E) (san : E → E)
    (enc : E → V) (dec : V → E) : MB V E :=
  c.mb B san enc dec id (fun _ w => some w) false O.strictEq

/-- The law of the listener of a binding without Resync, when the [[Equals]] of the bound state is
    IsStrictlyEqual (state.equality.strict): an element value whose read value is strictly equal to
    the bound value is a fixed point of the binding effect. -/
theorem plainMB_laws {E : Type} (O : BOracle V) (c : Cells V) (B : TwoWay V E) (san : E → E)
    (enc : E → V) (dec : V → E) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (h : ∀ cur e, san e = e → O.strictEq (B.read e) cur = true → san (B.effect cur e) = e) :
    (plainMB O c B san enc dec).Laws := by
  refine ⟨fun h' => by simp [plainMB, Cells.mb] at h', fun _ cur e hs hp => ?_⟩
  simp only [plainMB, Cells.mb, id] at hp ⊢
  rw [heq] at hp
  exact h cur e hs hp

/-- **No Resync is ever pending for a binding without Resync** (sec-bindvalue step 2.d applies to
    `bind:value` of `input` and `textarea` only): in every reachable state the list of pending
    Resyncs is empty. -/
theorem rs_nil {E : Type} (M : MB V E) (hr : M.resync = false) {s : BSt V} (h : BReach M s) :
    s.rs = [] := by
  induction h with
  | init => rfl
  | step x _ ih =>
    rename_i s _
    cases x with
    | prog i v => simp only [bStep]; split <;> exact ih
    | user e foc => simp only [bStep, hr, Bool.false_eq_true, ite_false]; exact ih
    | host e => exact ih
    | dispatch => simp only [bStep]; split
                  · exact ih
                  · simp only [hr, Bool.false_eq_true, ite_false]; exact ih
    | resync =>
      simp only [bStep]; split
      · exact ih
      · rw [ih]; exact ih
    | flush n => exact ih
    | op o => exact ih

/-- **After a completed flush, the element of a binding without Resync shows the bound value**
    (bind.runtime.update, sec-reactivity-invariant-no-lost-updates): in every reachable state of
    the composed system with no event queued by the host, after a completed flush in which the
    binding effect exists, is not inert, was not dropped and did not throw, setting the property to
    what the binding effect gives for the current bound value leaves it as it is. -/
theorem plain_shows_after_flush {E : Type} (O : BOracle V) (c : Cells V) (B : TwoWay V E)
    (san : E → E) (enc : E → V) (dec : V → E) (hL : (plainMB O c B san enc dec).Laws)
    (hw : (plainMB O c B san enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (plainMB O c B san enc dec) s)
    (hq : s.hq = 0) (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st')
    (hl : st'.live c.eff = true) (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false)
    (hfl : c.eff ∉ st'.failed) :
    san (B.effect (st'.src.val c.src) (dec (st'.src.val c.el))) = dec (st'.src.val c.el) := by
  have hrs := rs_nil (plainMB O c B san enc dec) rfl h
  exact bind_shows_after_flush (plainMB O c B san enc dec) hw hL hg hrm he h hq hrs n hf hl hh hsu
    hfl

/-- The element cell holds a value that the host leaves as it is (`MB.WF.san_idem` and the
    invariant `binv_reach`): read back, it is sanitized. -/
theorem plain_saned {E : Type} (O : BOracle V) (c : Cells V) (B : TwoWay V E) (san : E → E)
    (enc : E → V) (dec : V → E) (hL : (plainMB O c B san enc dec).Laws)
    (hw : (plainMB O c B san enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    {s : BSt V} (h : BReach (plainMB O c B san enc dec) s) :
    san (dec (s.st.src.val c.el)) = dec (s.st.src.val c.el) := by
  obtain ⟨⟨e, hse, hx⟩, _⟩ := (binv_reach (plainMB O c B san enc dec) hw hL hg hrm h).p
  change s.st.src.val c.el = enc e at hx
  have hde := hw.dec_enc e
  simp only [plainMB, Cells.mb] at hde hse
  rw [hx, hde]
  exact hse

/-! ## The checked properties of the members of a group, and the options of a `select` -/

/-- The checked properties (or selectedness) of `n` members, as the host keeps them: one Boolean
    per member (the element of a group is the list of its members, sec-bind-group-identity). -/
def fixLen (n : Nat) (l : List Bool) : List Bool := (List.range n).map (fun i => l.getD i false)

theorem fixLen_length (n : Nat) (l : List Bool) : (fixLen n l).length = n := by simp [fixLen]

theorem fixLen_of_length (n : Nat) (l : List Bool) (h : l.length = n) : fixLen n l = l := by
  apply List.ext_getElem (by simp [fixLen, h])
  intro i h1 h2
  simp [fixLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem fixLen_idem (n : Nat) (l : List Bool) : fixLen n (fixLen n l) = fixLen n l :=
  fixLen_of_length n _ (fixLen_length n l)

theorem fixLen_length_of {n : Nat} {l : List Bool} (h : fixLen n l = l) : l.length = n := by
  rw [← h]; exact fixLen_length n l

/-- **Strictly equal values have the same `includes`** (ECMA-262 IsStrictlyEqual: two strictly
    equal objects are the same object, and two strictly equal primitives are the same value, except
    `+0` and `-0`, which are both falsy and so both count as an empty Array, sec-bindgroup step
    5.b.i): a hypothesis on the oracle, not an axiom. -/
def StrictIncludes (O : BOracle V) : Prop :=
  ∀ a b, O.strictEq a b = true → ∀ x, O.includes a x = O.includes b x

/-- The group values (or option values) are pairwise not SameValueZero (sec-bindgroup step 5.b,
    sec-selectoptions; the generated programs have distinct ones). -/
def DistinctZ (O : BOracle V) (gv : List V) : Prop :=
  ∀ i j (hi : i < gv.length) (hj : j < gv.length), O.sameValueZero gv[j] gv[i] = true → i = j

/-- The values of the checked members (step 3.b of sec-bindgroup, step 2.a of ReadSelection). -/
def selVals (gv : List V) (e : List Bool) : List V :=
  (gv.zip e).filterMap (fun p => if p.2 then some p.1 else none)

theorem mem_selVals : ∀ (gv : List V) (e : List Bool) (y : V),
    y ∈ selVals gv e ↔ ∃ j, ∃ (hj : j < gv.length) (he : j < e.length), gv[j] = y ∧ e[j] = true
  | [], e, y => by simp [selVals]
  | g :: gs, [], y => by simp [selVals]
  | g :: gs, b :: es, y => by
    have ih := mem_selVals gs es y
    simp only [selVals, List.zip_cons_cons, List.filterMap_cons] at ih ⊢
    constructor
    · intro h
      cases b
      · obtain ⟨j, hj, he, h1, h2⟩ := ih.mp h
        exact ⟨j + 1, by simp; omega, by simp; omega, by simpa using h1, by simpa using h2⟩
      · simp only [ite_true, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨0, by simp, by simp, by simp [h], by simp⟩
        · obtain ⟨j, hj, he, h1, h2⟩ := ih.mp h
          exact ⟨j + 1, by simp; omega, by simp; omega, by simpa using h1, by simpa using h2⟩
    · rintro ⟨j, hj, he, h1, h2⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at h1 h2
        subst h1 h2; simp
      | succ j =>
        simp only [List.getElem_cons_succ] at h1 h2
        have hm := ih.mpr ⟨j, by simp at hj; omega, by simp at he; omega, h1, h2⟩
        cases b <;> simp [hm]

/-- **The checked members read back** (steps 3.b and 5.b of sec-bindgroup): with pairwise distinct
    group values, whether the Array of the values of the checked members includes the value of a
    member is whether that member is checked. -/
theorem group_roundtrip (O : BOracle V) (L : BLaws O) (gv : List V) (hd : DistinctZ O gv)
    (e : List Bool) (hl : e.length = gv.length) :
    gv.map (fun g => O.includes (O.arr (selVals gv e)) g) = e := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, L.includes_arr]
  have hi : i < gv.length := by simpa using h1
  cases he : e[i] with
  | true =>
    rw [List.any_eq_true]
    exact ⟨gv[i], (mem_selVals gv e _).mpr ⟨i, hi, h2, rfl, he⟩, L.sameValueZero_refl _⟩
  | false =>
    rw [List.any_eq_false]
    intro y hy hz
    obtain ⟨j, hj, hje, rfl, hej⟩ := (mem_selVals gv e y).mp hy
    have := hd i j hi hj (by simpa using hz)
    subst this
    rw [he] at hej; cases hej

/-! ### `bind:group` of checkboxes -/

/-- `bind:group` of checkboxes on the machine (sec-bindgroup step 5.b, bind.group.checkbox): the
    element is the list of the checked properties of the `gv.length` members with the group values
    `gv`; the binding effects of the members, which read the same bound state, are one effect that
    sets each checked property to whether the bound value includes its group value (a falsy bound
    value counts as a new empty Array, `BOracle.includes`); a `change` event of any member assigns
    an Array of the group values of the checked members in member order (step 3.b,
    bind.group.order for a static order of the members). No Resync. -/
def groupMB (O : BOracle V) (c : Cells V) (gv : List V) (enc : List Bool → V) (dec : V → List Bool) :
    MB V (List Bool) :=
  plainMB O c (checkboxGroup O gv) (fixLen gv.length) enc dec

/-- The law of the listener of a checkbox group: when the Array that a `change` event assigns is
    strictly equal to the bound value (so the assignment changes nothing), the members already show
    the bound value. -/
theorem groupMB_laws (O : BOracle V) (L : BLaws O) (hI : StrictIncludes O) (c : Cells V)
    (gv : List V) (hd : DistinctZ O gv) (enc : List Bool → V) (dec : V → List Bool)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (groupMB O c gv enc dec).Laws :=
  plainMB_laws O c _ _ enc dec heq (fun cur e hs hp => by
    simp only [checkboxGroup] at hp ⊢
    have hl := fixLen_length_of hs
    have hm : gv.map (fun g => O.includes cur g) = e := by
      rw [← group_roundtrip O L gv hd e hl]
      congr 1; funext g; exact (hI _ _ hp g).symm
    rw [hm]; exact hs)

/-- The `idem` field of `MB.WF` for a checkbox group. -/
theorem group_idem (O : BOracle V) (gv : List V) :
    ∀ c e, fixLen gv.length e = e → fixLen gv.length ((checkboxGroup O gv).effect c
      (fixLen gv.length ((checkboxGroup O gv).effect c e))) =
      fixLen gv.length ((checkboxGroup O gv).effect c e) :=
  fun c e _ => rfl

/-- **A checkbox group shows the bound value after a flush** (bind.group.checkbox,
    bind.runtime.update): in every reachable state with no event queued, after a completed flush,
    the checked property of each member is whether the bound value includes its group value. -/
theorem group_shows_after_flush (O : BOracle V) (L : BLaws O) (hI : StrictIncludes O) (c : Cells V)
    (gv : List V) (hd : DistinctZ O gv) (enc : List Bool → V) (dec : V → List Bool)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (groupMB O c gv enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (groupMB O c gv enc dec) s) (hq : s.hq = 0)
    (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    dec (st'.src.val c.el) = gv.map (fun g => O.includes (st'.src.val c.src) g) := by
  have hs := plain_shows_after_flush O c _ _ enc dec (groupMB_laws O L hI c gv hd enc dec heq) hw hg
    hrm he h hq n hf hl hh hsu hfl
  simp only [checkboxGroup] at hs
  rw [← hs, fixLen_of_length _ _ (by simp)]

/-! ### `bind:group` of radio buttons -/

/-- Setting the checked property of the member `p.1` of a radio button group to `p.2`, when the
    member `cur` is checked (HTML, the input element, "checkedness": setting it to true unchecks
    every other button of the group; setting it to false unchecks only the member; sec-bindgroup
    step 5.c). -/
def radioStep (cur : Option Nat) (p : Nat × Bool) : Option Nat :=
  if p.2 then some p.1 else if cur = some p.1 then none else cur

/-- The checked member after the binding effects of the members `0, …, n - 1` of a radio group
    ran in member order, the member `i` setting its checked property to `b i` (step 5.c of
    sec-bindgroup), from the checked member `e`. -/
def radioRun (b : Nat → Bool) : Nat → Option Nat → Option Nat
  | 0, e => e
  | n + 1, e => radioStep (radioRun b n e) (n, b n)

/-- The last member `i < n` with `b i` (the member that stays checked after step 5.c of
    sec-bindgroup). -/
def lastT (b : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if b n then some n else lastT b n

theorem lastT_lt (b : Nat → Bool) : ∀ (n k : Nat), lastT b n = some k → k < n
  | 0, k, h => by simp [lastT] at h
  | n + 1, k, h => by
    simp only [lastT] at h
    split at h
    · cases h; omega
    · have := lastT_lt b n k h; omega

theorem radioRun_last (b : Nat → Bool) : ∀ (n k : Nat) (e : Option Nat), lastT b n = some k →
    radioRun b n e = some k
  | 0, k, e, h => by simp [lastT] at h
  | n + 1, k, e, h => by
    simp only [lastT] at h
    simp only [radioRun, radioStep]
    split at h
    · rename_i hb; cases h; simp [hb]
    · rename_i hb
      have hk := lastT_lt b n k h
      rw [radioRun_last b n k e h]
      simp [hb]; omega

theorem radioRun_keep (b : Nat → Bool) : ∀ (n j : Nat), lastT b n = none → n ≤ j →
    radioRun b n (some j) = some j
  | 0, j, _, _ => rfl
  | n + 1, j, h, hj => by
    simp only [lastT] at h
    split at h
    · cases h
    · rename_i hb
      simp only [radioRun, radioStep, radioRun_keep b n j h (by omega)]
      simp [hb]; omega

theorem radioRun_none (b : Nat → Bool) : ∀ (n : Nat) (e : Option Nat), lastT b n = none →
    (∀ j, e = some j → j < n) → radioRun b n e = none
  | 0, none, _, _ => rfl
  | 0, some j, _, he => by have := he j rfl; omega
  | n + 1, e, h, he => by
    simp only [lastT] at h
    split at h
    · cases h
    · rename_i hb
      simp only [radioRun, radioStep, hb, Bool.false_eq_true, ite_false]
      cases e with
      | none => rw [radioRun_none b n none h (by simp)]; simp
      | some j =>
        have hj := he j rfl
        by_cases hjn : j < n
        · rw [radioRun_none b n (some j) h (fun j' h' => by cases h'; exact hjn)]; simp
        · rw [radioRun_keep b n j h (by omega), show j = n by omega]; simp

/-- **The radio group after the binding effects** (step 5.c of sec-bindgroup, bind.group.radio,
    with the checkedness rule of HTML): from any valid checked member, the checked member is the
    last member whose group value is the same as the bound value, and no member when there is
    none. With distinct group values (`radio_unique`), it is the only such member. -/
theorem radioRun_eq (b : Nat → Bool) (n : Nat) (e : Option Nat) (he : ∀ j, e = some j → j < n) :
    radioRun b n e = lastT b n := by
  cases hl : lastT b n with
  | none => exact radioRun_none b n e hl he
  | some k => exact radioRun_last b n k e hl

theorem lastT_unique (b : Nat → Bool) (k : Nat) : ∀ n, k < n → (∀ i, i < n → (b i = true ↔ i = k)) →
    lastT b n = some k
  | 0, hk, _ => by omega
  | n + 1, hk, hb => by
    simp only [lastT]
    by_cases hn : n = k
    · subst hn; rw [ite_eq_left ((hb n (by omega)).mpr rfl)]
    · have : b n = false := by
        cases h : b n with
        | false => rfl
        | true => exact absurd ((hb n (by omega)).mp h) hn
      rw [this]
      exact lastT_unique b k n (by omega) (fun i hi => hb i (by omega))

theorem lastT_none (b : Nat → Bool) : ∀ n, (∀ i, i < n → b i = false) → lastT b n = none
  | 0, _ => rfl
  | n + 1, hb => by simp only [lastT, hb n (by omega), Bool.false_eq_true, ite_false]
                    exact lastT_none b n (fun i hi => hb i (by omega))

/-- Whether the member `i` has a group value that is the same as `v` (step 5.c of sec-bindgroup). -/
def sameAt (O : BOracle V) (gv : List V) (v : V) (i : Nat) : Bool := O.same (gv.getD i default) v

/-- The checked member of a radio group, valid for `n` members (a host keeps no other;
    sec-bindgroup). -/
def optSan (n : Nat) : Option Nat → Option Nat
  | some k => if k < n then some k else none
  | none => none

theorem optSan_idem (n : Nat) (e : Option Nat) : optSan n (optSan n e) = optSan n e := by
  cases e with
  | none => rfl
  | some k => by_cases h : k < n <;> simp [optSan, h]

theorem optSan_valid {n : Nat} {e : Option Nat} (h : optSan n e = e) : ∀ j, e = some j → j < n := by
  intro j hj; subst hj
  simp only [optSan] at h
  split at h
  · assumption
  · cases h

/-- The read value of a radio group (step 3.a of sec-bindgroup): the group value of the checked
    member. A radio group with no checked member fires no `change` event (checking a member is
    the only change the user makes); the model reads `null` for it. -/
def radioRead (O : BOracle V) (gv : List V) : Option Nat → V
  | some k => gv.getD k O.null
  | none => O.null

/-- `bind:group` of radio buttons (sec-bindgroup step 5.c, bind.group.radio): the element is the
    checked member; the binding effects of the members run in member order and each sets its
    checked property to whether its group value is the same as the bound value (`radioRun`). -/
def radioTW (O : BOracle V) (gv : List V) : TwoWay V (Option Nat) :=
  ⟨radioRead O gv, fun v e => radioRun (sameAt O gv v) gv.length e⟩

def radioMB (O : BOracle V) (c : Cells V) (gv : List V) (enc : Option Nat → V)
    (dec : V → Option Nat) : MB V (Option Nat) :=
  plainMB O c (radioTW O gv) (optSan gv.length) enc dec

/-- **Strictly equal values are the same as the same values** (ECMA-262 IsStrictlyEqual and
    SameValue agree except on `NaN`, which is strictly equal to nothing, and on `+0` and `-0`):
    a hypothesis on the oracle, false when `+0` and `-0` are both values of the program;
    sec-bindgroup step 5.c, sec-selectoptions). -/
def SameStrict (O : BOracle V) : Prop := ∀ a b, O.strictEq a b = true → ∀ g, O.same g a = O.same g b

/-- SameValue is an equivalence on the group values (ECMA-262 SameValue; after unwrapping state
    proxies, sec-bindgroup): symmetric and transitive. -/
def SameEquiv (O : BOracle V) : Prop :=
  (∀ a b, O.same a b = O.same b a) ∧ ∀ a b c, O.same a b = true → O.same b c = true → O.same a c = true

/-- The group values are pairwise not the same (the generated programs have distinct ones), and
    none is the same as `null` (sec-bindgroup step 5.c, sec-selectoptions). -/
def Distinct (O : BOracle V) (gv : List V) : Prop :=
  (∀ i j, i < gv.length → j < gv.length → O.same (gv.getD i default) (gv.getD j default) = true →
    i = j) ∧ ∀ i, i < gv.length → O.same (gv.getD i default) O.null = false

theorem radio_unique (O : BOracle V) (L : BLaws O) (hE : SameEquiv O) (gv : List V)
    (hd : Distinct O gv) (k : Nat) (hk : k < gv.length) (v : V)
    (hv : O.same (gv.getD k default) v = true) :
    ∀ i, i < gv.length → (sameAt O gv v i = true ↔ i = k) := by
  intro i hi
  constructor
  · intro h
    have h2 : O.same v (gv.getD k default) = true := by rw [hE.1]; exact hv
    exact hd.1 i k hi hk (hE.2 _ _ _ h h2)
  · intro h; subst h; exact hv

theorem radioMB_laws (O : BOracle V) (L : BLaws O) (hS : SameStrict O) (hE : SameEquiv O)
    (c : Cells V) (gv : List V) (hd : Distinct O gv) (enc : Option Nat → V) (dec : V → Option Nat)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (radioMB O c gv enc dec).Laws := by
  refine plainMB_laws O c _ _ enc dec heq (fun cur e hs hp => ?_)
  have hv := optSan_valid hs
  simp only [radioTW] at hp ⊢
  rw [radioRun_eq _ _ _ hv]
  cases e with
  | none =>
    simp only [radioRead] at hp
    rw [lastT_none _ _ (fun i hi => by
      simp only [sameAt]; rw [← hS _ _ hp]; exact hd.2 i hi)]
    rfl
  | some k =>
    have hk := hv k rfl
    simp only [radioRead] at hp
    have hu := radio_unique O L hE gv hd k hk cur (by
      rw [← hS _ _ hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk]
      exact L.same_refl _)
    rw [lastT_unique _ k _ hk hu]
    simp [optSan, hk]

/-- The `idem` field of `MB.WF` for a radio group. -/
theorem radio_idem (O : BOracle V) (gv : List V) :
    ∀ c e, optSan gv.length e = e → optSan gv.length ((radioTW O gv).effect c
      (optSan gv.length ((radioTW O gv).effect c e))) =
      optSan gv.length ((radioTW O gv).effect c e) := by
  intro c e he
  simp only [radioTW]
  rw [radioRun_eq _ _ _ (optSan_valid he)]
  have hv : optSan gv.length (lastT (sameAt O gv c) gv.length) =
      lastT (sameAt O gv c) gv.length := by
    cases hl : lastT (sameAt O gv c) gv.length with
    | none => rfl
    | some k => simp [optSan, lastT_lt _ _ _ hl]
  rw [hv, radioRun_eq _ _ _ (fun j hj => lastT_lt _ _ _ hj), hv]

/-- **A radio group shows the bound value after a flush** (bind.group.radio, bind.runtime.update):
    in every reachable state with no event queued, after a completed flush, the checked member is
    the last member whose group value is the same as the bound value, and no member is checked when
    there is none; with distinct group values, that is the only such member (`radio_unique`). -/
theorem radio_shows_after_flush (O : BOracle V) (L : BLaws O) (hS : SameStrict O)
    (hE : SameEquiv O) (c : Cells V) (gv : List V) (hd : Distinct O gv) (enc : Option Nat → V)
    (dec : V → Option Nat) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (radioMB O c gv enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (radioMB O c gv enc dec) s) (hq : s.hq = 0)
    (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    dec (st'.src.val c.el) = lastT (sameAt O gv (st'.src.val c.src)) gv.length := by
  have hL := radioMB_laws O L hS hE c gv hd enc dec heq
  have hs := plain_shows_after_flush O c _ _ enc dec hL hw hg hrm he h hq n hf hl hh hsu hfl
  simp only [radioTW] at hs
  generalize dec (st'.src.val c.el) = x at hs ⊢
  have hlv : optSan gv.length (lastT (sameAt O gv (st'.src.val c.src)) gv.length) =
      lastT (sameAt O gv (st'.src.val c.src)) gv.length := by
    cases hl : lastT (sameAt O gv (st'.src.val c.src)) gv.length with
    | none => rfl
    | some k => simp [optSan, lastT_lt _ _ _ hl]
  have hx : optSan gv.length x = x := by rw [← hs, optSan_idem]
  rw [radioRun_eq _ _ _ (optSan_valid hx), hlv] at hs
  exact hs.symm

/-! ### `bind:value` of a single `select` -/

/-- The read value of a single `select` (step 2 of ReadSelection, sec-bindselectvalue): the option
    value of the selected option. A single `select` without a selected option fires no `change`
    event that the user causes (HTML, the selectedness setting algorithm selects an option of a
    `select` whose display size is 1 when options are inserted or removed, and the user selects an
    option); the model reads `null` for it, where step 2.b reads the first option that is not
    disabled. -/
def selRead (O : BOracle V) (ov : List V) : Option Nat → V
  | some k => ov.getD k O.null
  | none => O.null

/-- `bind:value` of a single `select` (sec-bindselectvalue step 5, SelectOptions of
    sec-selectoptions, bind.select.single, bind.select.no-match): the element is the selected
    option; the binding effect selects the first option whose option value is the same as the bound
    value, and no option (selectedIndex -1) when there is none. -/
def selTW (O : BOracle V) (ov : List V) : TwoWay V (Option Nat) :=
  ⟨selRead O ov, fun v _ => firstSame O ov v⟩

def selectMB (O : BOracle V) (c : Cells V) (ov : List V) (enc : Option Nat → V)
    (dec : V → Option Nat) : MB V (Option Nat) :=
  plainMB O c (selTW O ov) (optSan ov.length) enc dec

theorem firstSame_lt (O : BOracle V) (ov : List V) (v : V) (k : Nat) (h : firstSame O ov v = some k) :
    k < ov.length := by
  unfold firstSame at h
  exact (List.findIdx?_eq_some_iff_getElem.mp h).1

theorem optSan_firstSame (O : BOracle V) (ov : List V) (v : V) :
    optSan ov.length (firstSame O ov v) = firstSame O ov v := by
  cases h : firstSame O ov v with
  | none => rfl
  | some k => simp [optSan, firstSame_lt O ov v k h]

theorem firstSame_congr (O : BOracle V) (ov : List V) (a b : V) (h : ∀ g, O.same g a = O.same g b) :
    firstSame O ov a = firstSame O ov b := by
  unfold firstSame
  congr 1
  funext o
  exact h o

theorem selectMB_laws (O : BOracle V) (L : BLaws O) (hS : SameStrict O) (hE : SameEquiv O)
    (c : Cells V) (ov : List V) (hd : Distinct O ov) (enc : Option Nat → V) (dec : V → Option Nat)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (selectMB O c ov enc dec).Laws := by
  refine plainMB_laws O c _ _ enc dec heq (fun cur e hs hp => ?_)
  have hv := optSan_valid hs
  simp only [selTW] at hp ⊢
  rw [optSan_firstSame]
  cases e with
  | none =>
    simp only [selRead] at hp
    rw [firstSame_congr O ov cur O.null (fun g => (hS _ _ hp g).symm)]
    unfold firstSame
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hd.2 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    exact this
  | some k =>
    have hk := hv k rfl
    simp only [selRead] at hp
    rw [firstSame_congr O ov cur (ov.getD k O.null) (fun g => (hS _ _ hp g).symm)]
    unfold firstSame
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hk, ?_, fun j hj => ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp [L.same_refl]
    · have hs2 : ∀ x, x < ov.length → ov.getD x O.null = ov.getD x default := by
        intro x hx
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
      cases hsm : O.same ov[j] (ov.getD k O.null) with
      | false => simp
      | true =>
        have := hd.1 j k (by omega) hk (by
          rw [← hs2 k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < ov.length)]
          exact hsm)
        omega

/-- **A single `select` shows the bound value after a flush** (bind.select.single,
    bind.select.no-match, bind.select.change-event, bind.runtime.update): in every reachable state
    with no event queued, after a completed flush, the selected option is the first option whose
    option value is the same as the bound value, and no option is selected when there is none. -/
theorem select_shows_after_flush (O : BOracle V) (L : BLaws O) (hS : SameStrict O)
    (hE : SameEquiv O) (c : Cells V) (ov : List V) (hd : Distinct O ov) (enc : Option Nat → V)
    (dec : V → Option Nat) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (selectMB O c ov enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (selectMB O c ov enc dec) s) (hq : s.hq = 0)
    (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    dec (st'.src.val c.el) = firstSame O ov (st'.src.val c.src) := by
  have hs := plain_shows_after_flush O c _ _ enc dec (selectMB_laws O L hS hE c ov hd enc dec heq)
    hw hg hrm he h hq n hf hl hh hsu hfl
  simp only [selTW] at hs
  rw [optSan_firstSame] at hs
  exact hs.symm

/-! ### `bind:value` of a `select multiple` -/

/-- `bind:value` of a `select multiple` (SelectOptions of sec-selectoptions, bind.select.multiple,
    bind.select.multiple-nullish, bind.select.multiple-invalid): the element is the selectedness of
    the options with the option values `ov`; for a bound value that is neither nullish nor an
    Array, the selection is left as it is (`isArr` is IsArray, an oracle); otherwise each option is
    selected when the bound value includes its option value; a `change` event assigns a new Array
    of the option values of the selected options (step 2.a of ReadSelection). -/
def multiTW (O : BOracle V) (isArr : V → Bool) (ov : List V) : TwoWay V (List Bool) :=
  ⟨(checkboxGroup O ov).read, fun v e =>
    if O.nullish v || !isArr v then e else ov.map (fun o => O.includes v o)⟩

def multiMB (O : BOracle V) (isArr : V → Bool) (c : Cells V) (ov : List V)
    (enc : List Bool → V) (dec : V → List Bool) : MB V (List Bool) :=
  plainMB O c (multiTW O isArr ov) (fixLen ov.length) enc dec

theorem multiMB_laws (O : BOracle V) (L : BLaws O) (hI : StrictIncludes O) (isArr : V → Bool)
    (c : Cells V) (ov : List V) (hd : DistinctZ O ov) (enc : List Bool → V) (dec : V → List Bool)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) :
    (multiMB O isArr c ov enc dec).Laws :=
  plainMB_laws O c _ _ enc dec heq (fun cur e hs hp => by
    simp only [multiTW, checkboxGroup] at hp ⊢
    have hl := fixLen_length_of hs
    have hm : ov.map (fun g => O.includes cur g) = e := by
      rw [← group_roundtrip O L ov hd e hl]
      congr 1; funext g; exact (hI _ _ hp g).symm
    split
    · exact hs
    · rw [hm]; exact hs)

theorem multi_idem (O : BOracle V) (isArr : V → Bool) (ov : List V) :
    ∀ c e, fixLen ov.length e = e → fixLen ov.length ((multiTW O isArr ov).effect c
      (fixLen ov.length ((multiTW O isArr ov).effect c e))) =
      fixLen ov.length ((multiTW O isArr ov).effect c e) :=
  idem_of_two (multiTW O isArr ov) (fixLen ov.length) (fun c => ov.map (fun o => O.includes c o))
    (fixLen_idem ov.length) (fun c e => by simp only [multiTW]; split
                                           · exact .inl rfl
                                           · exact .inr rfl)

/-- **A `select multiple` shows the bound value after a flush** (bind.select.multiple,
    bind.select.multiple-nullish, bind.select.multiple-invalid, bind.runtime.update): in every
    reachable state with no event queued, after a completed flush in which the bound value is an
    Array, each option is selected exactly when the bound value includes its option value. -/
theorem multi_shows_after_flush (O : BOracle V) (L : BLaws O) (hI : StrictIncludes O)
    (isArr : V → Bool) (c : Cells V) (ov : List V) (hd : DistinctZ O ov) (enc : List Bool → V)
    (dec : V → List Bool)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (multiMB O isArr c ov enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (multiMB O isArr c ov enc dec) s)
    (hq : s.hq = 0) (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st')
    (hl : st'.live c.eff = true) (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false)
    (hfl : c.eff ∉ st'.failed) (hn : O.nullish (st'.src.val c.src) = false)
    (ha : isArr (st'.src.val c.src) = true) :
    dec (st'.src.val c.el) = ov.map (fun o => O.includes (st'.src.val c.src) o) := by
  have hs := plain_shows_after_flush O c _ _ enc dec (multiMB_laws O L hI isArr c ov hd enc dec heq)
    hw hg hrm he h hq n hf hl hh hsu hfl
  simp only [multiTW, hn, ha, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false] at hs
  rw [← hs, fixLen_of_length _ _ (by simp)]

/-- **A `select multiple` with a nullish or non-Array bound value is left as it is**
    (bind.select.multiple-nullish, bind.select.multiple-invalid): in every reachable state, when the
    bound value is nullish or not an Array, the binding effect writes nothing (`MB.write` gives the
    element value back), so a flush does not change the selection through it. -/
theorem multi_keeps_invalid (O : BOracle V) (L : BLaws O) (hI : StrictIncludes O)
    (isArr : V → Bool) (c : Cells V) (ov : List V) (hd : DistinctZ O ov) (enc : List Bool → V)
    (dec : V → List Bool) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (multiMB O isArr c ov enc dec).WF) (hg : c.g.Acyclic) (hrm : c.g.Std) {s : BSt V}
    (h : BReach (multiMB O isArr c ov enc dec) s)
    (hn : O.nullish (s.st.src.val c.src) = true ∨ isArr (s.st.src.val c.src) = false) :
    (multiMB O isArr c ov enc dec).write (s.st.src.val c.src) (s.st.src.val c.el) =
      s.st.src.val c.el := by
  have hL := multiMB_laws O L hI isArr c ov hd enc dec heq
  obtain ⟨⟨e, hse, hx⟩, _⟩ := (binv_reach (multiMB O isArr c ov enc dec) hw hL hg hrm h).p
  have hde := hw.dec_enc e
  change s.st.src.val c.el = (multiMB O isArr c ov enc dec).enc e at hx
  simp only [multiMB, plainMB, Cells.mb] at hde hse hx ⊢
  have hc : (O.nullish (s.st.src.val c.src) || !isArr (s.st.src.val c.src)) = true := by
    rcases hn with hn | hn <;> simp [hn]
  rw [hx]
  simp only [MB.write, id, multiTW, hde, hc, ite_true, hse]

/-! ### `bind:textContent`, `bind:innerText` and `bind:innerHTML` -/

/-- `bind:textContent`, `bind:innerText` and `bind:innerHTML` (sec-bindcontent, bind.content.set,
    bind.content.input-event): the element is the String of its property; the binding effect writes
    the bound value converted to a String unless it is strictly equal to the property or nullish
    (`content` of `SvelteRender/BindEventsBindings.lean`); the host's write is `san`, the property
    read back after it is set (the identity for `textContent`; for `innerHTML`, the serialization
    of the parsed fragment; for `innerText`, the text of the rendered fragment), an oracle assumed
    idempotent. The [[Set]] of the current property by the binding effect for a nullish bound
    value (step 2.d, bind.content.nullish) is not on the machine. -/
def contentMB (O : BOracle V) (san : String → String) (c : Cells V) : MB V String :=
  plainMB O c (content O) san O.str O.domString

theorem contentMB_laws (O : BOracle V) (san : String → String) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (contentMB O san c).Laws :=
  plainMB_laws O c _ _ _ _ heq (fun cur e hs hp => by
    simp only [content] at hp ⊢
    simp [hp, hs])

theorem content_idem (O : BOracle V) (san : String → String) (hs : ∀ e, san (san e) = san e) :
    ∀ c e, san e = e → san ((content O).effect c (san ((content O).effect c e))) =
      san ((content O).effect c e) :=
  idem_of_two (content O) san (fun c => O.domString c) hs (fun c e => by
    simp only [content]; split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr rfl)

/-- **A content binding shows the bound value after a flush** (bind.content.set,
    bind.content.input-event, bind.runtime.update): in every reachable state with no event queued,
    after a completed flush, the property is strictly equal to the bound value, or the bound value
    is nullish, or the property is what the host gives for the String of the bound value. -/
theorem content_shows_after_flush (O : BOracle V) (san : String → String) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (contentMB O san c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (contentMB O san c) s) (hq : s.hq = 0)
    (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    O.strictEq (O.str (O.domString (st'.src.val c.el))) (st'.src.val c.src) = true ∨
      O.nullish (st'.src.val c.src) = true ∨
      O.domString (st'.src.val c.el) = san (O.domString (st'.src.val c.src)) := by
  have hs := plain_shows_after_flush O c _ _ _ _ (contentMB_laws O san c heq) hw hg hrm he h hq n hf
    hl hh hsu hfl
  simp only [content] at hs
  generalize O.domString (st'.src.val c.el) = x at hs ⊢
  generalize st'.src.val c.src = v at hs ⊢
  by_cases h1 : O.strictEq (O.str x) v = true
  · exact .inl h1
  · by_cases h2 : O.nullish v = true
    · exact .inr (.inl h2)
    · simp only [h1, h2, Bool.false_eq_true, ite_false] at hs
      exact .inr (.inr hs.symm)

/-! ### `bind:files` -/

/-- A FileList is an object (HTML, the FileList interface): strictly equal only to itself
    (ECMA-262 IsStrictlyEqual; sec-bindfiles). A hypothesis on the oracle `isFL`, not an axiom. -/
def FLStrict (O : BOracle V) (isFL : V → Bool) : Prop :=
  ∀ a b, O.strictEq a b = true → isFL b = true → a = b

/-- `bind:files` (sec-bindfiles, bind.files): the element is its files property (a value); the
    listener assigns it; the binding effect sets it to the bound value, which the setter of HTML
    ignores unless it is a FileList (`isFL`). -/
def filesTW (isFL : V → Bool) : TwoWay V V := ⟨id, fun v e => if isFL v then v else e⟩

def filesMB (O : BOracle V) (isFL : V → Bool) (c : Cells V) : MB V V :=
  plainMB O c (filesTW isFL) id id id

theorem filesMB_laws (O : BOracle V) (isFL : V → Bool) (hF : FLStrict O isFL) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (filesMB O isFL c).Laws :=
  plainMB_laws O c _ _ _ _ heq (fun cur e _ hp => by
    simp only [filesTW, id] at hp ⊢
    split
    · rename_i hfl; exact (hF e cur hp hfl).symm
    · rfl)

theorem files_idem (isFL : V → Bool) :
    ∀ c e, id e = e → id ((filesTW isFL).effect c (id ((filesTW isFL).effect c e))) =
      id ((filesTW isFL).effect c e) :=
  idem_of_two (filesTW isFL) id id (fun _ => rfl) (fun c e => by
    simp only [filesTW]; split
    · exact .inr rfl
    · exact .inl rfl)

/-- **The files property shows a bound FileList after a flush** (bind.files,
    bind.runtime.update): in every reachable state with no event queued, after a completed flush in
    which the bound value is a FileList, the files property is that FileList. -/
theorem files_shows_after_flush (O : BOracle V) (isFL : V → Bool) (hF : FLStrict O isFL)
    (c : Cells V) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (filesMB O isFL c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std)
    (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (filesMB O isFL c) s) (hq : s.hq = 0)
    (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed)
    (hfile : isFL (st'.src.val c.src) = true) :
    st'.src.val c.el = st'.src.val c.src := by
  have hs := plain_shows_after_flush O c _ _ _ _ (filesMB_laws O isFL hF c heq) hw hg hrm he h hq n
    hf hl hh hsu hfl
  simp only [filesTW, id, hfile, ite_true] at hs
  exact hs.symm

/-! ### `bind:muted`, `bind:paused` and `bind:currentTime` -/

/-- `bind:muted` on the machine (bind.media.muted): the binding effect sets the muted property to
    ToBoolean of the bound value when they differ, which is the binding effect of `bind:checked`
    (`checkedMB`); the host queues `volumechange` for every change of the property (`host` and
    `dispatch` steps), whose listener assigns the property. -/
def mutedMB (O : BOracle V) (c : Cells V) : MB V Bool := checkedMB O c

/-- `bind:paused` on the machine (bind.media.paused): the element is the paused property; when
    ToBoolean of the bound value differs from it, the binding effect calls `pause()` or `play()`,
    which set the paused attribute to true or false synchronously (HTML, the internal pause steps
    and the internal play steps) when the media element is allowed to play; `play`, `pause` and
    `canplay` events are queued by the host (`host` and `dispatch` steps), and their listener
    assigns the property. A rejected `play()` is a later change of the host with its event. -/
def pausedMB (O : BOracle V) (c : Cells V) : MB V Bool := checkedMB O c

/-- **`bind:muted` shows the bound value after a flush** (bind.media.muted): in every reachable
    state with no `volumechange` queued, after a completed flush, the muted property is ToBoolean of
    the bound value. -/
theorem muted_shows_after_flush (O : BOracle V) (hB : BoolStrict O) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (mutedMB O c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff)
    {s : BSt V} (h : BReach (mutedMB O c) s) (hq : s.hq = 0) (n : Nat) {st' : St V}
    (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true) (hh : c.eff ∉ st'.held)
    (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    O.toBool (st'.src.val c.el) = O.toBool (st'.src.val c.src) :=
  checked_shows_after_flush O hB c heq hw hg hrm he h hq
    (rs_nil (checkedMB O c) rfl h) n hf hl hh hsu hfl

/-- **`bind:paused` shows the bound value after a flush** (bind.media.paused): in every reachable
    state with no `play`, `pause` or `canplay` event queued, after a completed flush, the paused
    property is ToBoolean of the bound value. -/
theorem paused_shows_after_flush (O : BOracle V) (hB : BoolStrict O) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (pausedMB O c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff)
    {s : BSt V} (h : BReach (pausedMB O c) s) (hq : s.hq = 0) (n : Nat) {st' : St V}
    (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true) (hh : c.eff ∉ st'.held)
    (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    O.toBool (st'.src.val c.el) = O.toBool (st'.src.val c.src) :=
  checked_shows_after_flush O hB c heq hw hg hrm he h hq
    (rs_nil (checkedMB O c) rfl h) n hf hl hh hsu hfl

/-- **`bind:currentTime` shows the bound value after a flush** (bind.media.current-time): in every
    reachable state with no `timeupdate` event or animation frame of the binding queued, after a
    completed flush, ToNumber of the bound value is NaN or equal to the currentTime property. The
    binding effect compares with the property, not with the last value read or written. -/
theorem currentTime_shows_after_flush {N : Type} (O : BOracle V) (NO : NOracle V N)
    (L : BindEventsInt.NLaws O NO) (c : Cells V) (enc : N → V) (dec : V → N)
    (hw : (numMB NO O c enc dec).WF) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff) {s : BSt V}
    (h : BReach (numMB NO O c enc dec) s) (hq : s.hq = 0) (n : Nat)
    {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    NO.toNum (st'.src.val c.src) = none ∨
      ∃ m, NO.toNum (st'.src.val c.src) = some m ∧ NO.eqN m (dec (st'.src.val c.el)) = true :=
  num_shows_after_flush O NO L c enc dec hw heq hg hrm he h hq
    (rs_nil (numMB NO O c enc dec) rfl h) n hf hl hh hsu hfl

/-! ## The hypotheses can be met -/

/-- A graph with one effect, the binding effect `0` of the binding `B` whose bound state is the
    source `0`, whose element is the source `1` and whose focus cell is the source `2`
    (sec-bind-runtime-two-way, sec-createeffect). -/
def plainGraph {E : Type} (O : BOracle V) (B : TwoWay V E) (san : E → E) (enc : E → V)
    (dec : V → E) (fOn fOff : V) : Graph V :=
  { fn := fun _ => .pure default,
    eff := fun e => if e = 0 then
      bindEff (plainMB O ⟨{ fn := fun _ => .pure default, eff := fun _ => .done, nEff := 1 },
        0, 1, 0, 2, fOn, fOff⟩ B san enc dec) else .done,
    nEff := 1 }

/-- The cells of `plainGraph` (sec-bind-runtime-two-way). -/
def plainCells {E : Type} (O : BOracle V) (B : TwoWay V E) (san : E → E) (enc : E → V)
    (dec : V → E) (fOn fOff : V) : Cells V :=
  ⟨plainGraph O B san enc dec fOn fOff, 0, 1, 0, 2, fOn, fOff⟩

/-- **`MB.WF` can be met** for every binding of this file: for any binding effect `B` with an
    idempotent host write `san` that satisfies `idem`, an injective encoding of element values,
    and distinct focus values, the graph with its binding effect satisfies `MB.WF`, `Acyclic` and
    `Std`. -/
theorem plainCells_wf {E : Type} (O : BOracle V) (B : TwoWay V E) (san : E → E) (enc : E → V)
    (dec : V → E) (fOn fOff : V) (hne : fOff ≠ fOn) (hde : ∀ e, dec (enc e) = e)
    (hs : ∀ e, san (san e) = san e)
    (hi : ∀ c e, san e = e → san (B.effect c (san (B.effect c e))) = san (B.effect c e)) :
    (plainMB O (plainCells O B san enc dec fOn fOff) B san enc dec).WF ∧
      (plainCells O B san enc dec fOn fOff).g.Acyclic ∧
      (plainCells O B san enc dec fOn fOff).g.Std ∧
      (plainCells O B san enc dec fOn fOff).eff < (plainCells O B san enc dec fOn fOff).g.nEff := by
  refine ⟨⟨?_, by simp [plainMB, plainCells, Cells.mb], by simp [plainMB, plainCells, Cells.mb],
    by simp [plainMB, plainCells, Cells.mb], fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, hne,
    fun e => by simp [plainMB, plainCells, Cells.mb, hde], hs, hi, rfl⟩, fun d => ?_, ⟨rfl, ?_⟩,
    by simp [plainCells, plainGraph]⟩
  · simp only [plainMB, plainCells, plainGraph, Cells.mb, ite_true]; rfl
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((plainGraph O B san enc dec fOn fOff).eff e)
    simp [plainGraph, he]; exact .done
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((plainGraph O B san enc dec fOn fOff).eff e)
    simp [plainGraph, he]; exact .done
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((plainGraph O B san enc dec fOn fOff).eff e)
    simp [plainGraph, he]; exact .done
  · intro a b h; simpa [Graph.srcEquals, plainMB, plainCells, plainGraph, Cells.mb] using h
  · intro a b h; simpa [Graph.srcEquals, plainMB, plainCells, plainGraph, Cells.mb] using h
  · simp [plainCells, plainGraph, Prog.Below]
  · intro k v w h; simp [Graph.derEquals, plainCells, plainGraph] at h; intros; exact h

/-- The binding effects of a checkbox group, a radio group, a single and a multiple `select`, a
    content binding and `bind:files` meet `MB.WF` on `plainGraph` (with an injective encoding of
    their element values). -/
theorem all_wf (O : BOracle V) (isArr isFL : V → Bool) (gv : List V)
    (san : String → String) (hs : ∀ e, san (san e) = san e) (L : BLaws O)
    (encL : List Bool → V) (decL : V → List Bool) (hL : ∀ e, decL (encL e) = e)
    (encO : Option Nat → V) (decO : V → Option Nat) (hO : ∀ e, decO (encO e) = e)
    (fOn fOff : V) (hne : fOff ≠ fOn) :
    (plainMB O (plainCells O (checkboxGroup O gv) (fixLen gv.length) encL decL fOn fOff)
      (checkboxGroup O gv) (fixLen gv.length) encL decL).WF ∧
    (plainMB O (plainCells O (radioTW O gv) (optSan gv.length) encO decO fOn fOff)
      (radioTW O gv) (optSan gv.length) encO decO).WF ∧
    (plainMB O (plainCells O (selTW O gv) (optSan gv.length) encO decO fOn fOff)
      (selTW O gv) (optSan gv.length) encO decO).WF ∧
    (plainMB O (plainCells O (multiTW O isArr gv) (fixLen gv.length) encL decL fOn fOff)
      (multiTW O isArr gv) (fixLen gv.length) encL decL).WF ∧
    (plainMB O (plainCells O (content O) san O.str O.domString fOn fOff)
      (content O) san O.str O.domString).WF ∧
    (plainMB O (plainCells O (filesTW isFL) id id id fOn fOff) (filesTW isFL) id id id).WF :=
  ⟨(plainCells_wf O _ _ _ _ fOn fOff hne hL (fixLen_idem _) (group_idem O gv)).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne hO (optSan_idem _) (radio_idem O gv)).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne hO (optSan_idem _)
      (fun c e _ => by simp only [selTW, optSan_firstSame])).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne hL (fixLen_idem _) (multi_idem O isArr gv)).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne L.domString_str hs (content_idem O san hs)).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne (fun _ => rfl) (fun _ => rfl) (files_idem isFL)).1⟩

/-- The binding effects of `bind:muted`, `bind:paused` (`checkedMB`) and `bind:currentTime`
    (`numMB`) meet `MB.WF` on `plainGraph`. -/
theorem media_wf {N : Type} (O : BOracle V) (L : BLaws O) (NO : NOracle V N)
    (LN : BindEventsInt.NLaws O NO) (enc : N → V) (dec : V → N) (hde : ∀ e, dec (enc e) = e)
    (fOn fOff : V) (hne : fOff ≠ fOn) :
    (checkedMB O (plainCells O (checked O) id O.bool O.toBool fOn fOff)).WF ∧
    (numMB NO O (plainCells O (numTW NO) id enc dec fOn fOff) enc dec).WF :=
  ⟨(plainCells_wf O _ _ _ _ fOn fOff hne L.toBool_bool (fun _ => rfl)
      (idem_of_two (checked O) id (fun c => O.toBool c) (fun _ => rfl) (fun _ _ => .inr rfl))).1,
   (plainCells_wf O _ _ _ _ fOn fOff hne hde (fun _ => rfl)
      (fun c e _ => numTW_idem O NO LN c e)).1⟩

/-! ## The setup of a binding -/

/-- The values of the cells after the binding is set up: when the setup `f` gives a value for the
    bound value `v` and the element value `e`, the binding assigns it to the bound state before its
    binding effect first runs (bind.select.initial-undefined,
    bind.select.multiple-initial-undefined, bind.media.muted, bind.media.paused). -/
def setupVals {E : Type} (M : MB V E) (f : V → E → Option V) (vals : Nat → V) : Nat → V :=
  fun i => if i = M.src then (f (vals M.src) (M.dec (vals M.el))).getD (vals M.src) else vals i

/-- The reachable states of the composed system when the binding has the setup `f`
    (sec-bind-runtime-two-way, sec-createeffect): the initial state of the machine with the values
    after the setup, then any steps (`BStep`). -/
inductive SReach {E : Type} (M : MB V E) (f : V → E → Option V) : BSt V → Prop
  | init (vals : Nat → V) (e0 : E) (he : vals M.el = M.enc e0) (hs : M.san e0 = e0)
      (hf : vals M.fc ≠ M.fOn) :
      SReach M f ⟨SvelteReactivity.init M.g (setupVals M f vals), 0, []⟩
  | step {s : BSt V} (x : BStep V E) : SReach M f s → SReach M f (bStep M s x)

/-- **Every state reachable with a setup is reachable** (`BReach`): so every theorem of this file
    and of `SvelteRender/Rows1112Bind.lean` holds for the bindings with their setup. -/
theorem sreach_breach {E : Type} (M : MB V E) (hw : M.WF) (f : V → E → Option V) {s : BSt V}
    (h : SReach M f s) : BReach M s := by
  induction h with
  | init vals e0 he hs hf =>
    refine BReach.init _ e0 ?_ hs ?_
    · simp only [setupVals, show M.el ≠ M.src from fun h => hw.ne h.symm, ite_false]; exact he
    · simp only [setupVals, show M.fc ≠ M.src from hw.neF, ite_false]; exact hf
  | step x _ ih => exact BReach.step x ih

theorem setupVals_el {E : Type} (M : MB V E) (hw : M.WF) (f : V → E → Option V) (vals : Nat → V) :
    setupVals M f vals M.el = vals M.el := by
  simp only [setupVals, show M.el ≠ M.src from fun h => hw.ne h.symm, ite_false]

theorem setupVals_src {E : Type} (M : MB V E) (f : V → E → Option V) (vals : Nat → V) :
    setupVals M f vals M.src = (f (vals M.src) (M.dec (vals M.el))).getD (vals M.src) := by
  simp [setupVals]

/-- The setup of a single `select` (bind.select.initial-undefined): when the bound value is
    `undefined` (`isUndef`, an oracle) and an option is selected, the binding assigns its option
    value. -/
def selSetup (O : BOracle V) (isUndef : V → Bool) (ov : List V) : V → Option Nat → Option V :=
  fun v e => if isUndef v then (match e with | some k => some (selRead O ov (some k)) | none => none)
    else none

theorem firstSame_at (O : BOracle V) (L : BLaws O) (ov : List V) (hd : Distinct O ov) (k : Nat)
    (hk : k < ov.length) : firstSame O ov (ov.getD k O.null) = some k := by
  unfold firstSame
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, ?_, fun j hj => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp [L.same_refl]
  · have hs2 : ∀ x, x < ov.length → ov.getD x O.null = ov.getD x default := by
      intro x hx
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
    cases hsm : O.same ov[j] (ov.getD k O.null) with
    | false => simp
    | true =>
      have := hd.1 j k (by omega) hk (by
        rw [← hs2 k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < ov.length)]
        exact hsm)
      omega

/-- **A single `select` set up with an `undefined` bound value keeps its selection**
    (bind.select.initial-undefined, bind.select.single): when the bound value is `undefined` and the
    option `k` is selected, the setup assigns its option value, and the first run of the binding
    effect writes nothing (`MB.write` gives the element value back), so the selection is left as it
    is. -/
theorem select_setup_selected (O : BOracle V) (L : BLaws O) (isUndef : V → Bool) (c : Cells V)
    (ov : List V) (hd : Distinct O ov) (enc : Option Nat → V) (dec : V → Option Nat)
    (hw : (selectMB O c ov enc dec).WF) (vals : Nat → V) (k : Nat) (hk : k < ov.length)
    (he : vals c.el = enc (some k)) (hU : isUndef (vals c.src) = true) :
    setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.src = ov.getD k O.null ∧
      (selectMB O c ov enc dec).write
        (setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.src)
        (setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.el) =
      setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.el := by
  have hde := hw.dec_enc (some k)
  have hel := setupVals_el (selectMB O c ov enc dec) hw (selSetup O isUndef ov) vals
  have hsrc := setupVals_src (selectMB O c ov enc dec) (selSetup O isUndef ov) vals
  simp only [selectMB, plainMB, Cells.mb] at hde hel hsrc ⊢
  rw [he, hde] at hsrc
  simp only [selSetup, hU, ite_true, selRead, Option.getD_some] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [hel, hsrc, he]
  simp only [MB.write, id, selTW, hde, firstSame_at O L ov hd k hk, optSan, hk, ite_true]

/-- **A single `select` set up with an `undefined` bound value and no selected option**
    (bind.select.initial-undefined): nothing is assigned, and when no option value is the same as
    the bound value, the first run of the binding effect writes nothing. -/
theorem select_setup_none (O : BOracle V) (isUndef : V → Bool) (c : Cells V) (ov : List V)
    (enc : Option Nat → V) (dec : V → Option Nat) (hw : (selectMB O c ov enc dec).WF)
    (vals : Nat → V) (he : vals c.el = enc none)
    (hn : ∀ o ∈ ov, O.same o (vals c.src) = false) :
    setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.src = vals c.src ∧
      (selectMB O c ov enc dec).write
        (setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.src)
        (setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.el) =
      setupVals (selectMB O c ov enc dec) (selSetup O isUndef ov) vals c.el := by
  have hde := hw.dec_enc none
  have hel := setupVals_el (selectMB O c ov enc dec) hw (selSetup O isUndef ov) vals
  have hsrc := setupVals_src (selectMB O c ov enc dec) (selSetup O isUndef ov) vals
  simp only [selectMB, plainMB, Cells.mb] at hde hel hsrc ⊢
  rw [he, hde] at hsrc
  have hs0 : (selSetup O isUndef ov (vals c.src) none).getD (vals c.src) = vals c.src := by
    simp only [selSetup]; split <;> rfl
  rw [hs0] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [hel, hsrc, he]
  have hf : firstSame O ov (vals c.src) = none := by
    unfold firstSame
    rw [List.findIdx?_eq_none_iff]
    exact hn
  simp only [MB.write, id, selTW, hde, hf, optSan]

/-- The setup of a `select multiple` (bind.select.multiple-initial-undefined): when the bound value
    is `undefined` and at least one option is selected, the binding assigns a new Array of the
    option values of the selected options; when none is selected, it assigns nothing. -/
def multiSetup (O : BOracle V) (isUndef : V → Bool) (ov : List V) : V → List Bool → Option V :=
  fun v e => if isUndef v && e.any id then some ((checkboxGroup O ov).read e) else none

/-- **A `select multiple` set up with an `undefined` bound value keeps its selection**
    (bind.select.multiple-initial-undefined, bind.select.multiple-nullish): the setup assigns an
    Array of the option values of the selected options when there is one and nothing otherwise, and
    the first run of the binding effect writes nothing. -/
theorem multi_setup_keeps (O : BOracle V) (L : BLaws O) (isUndef isArr : V → Bool) (c : Cells V)
    (ov : List V) (hd : DistinctZ O ov) (hA : ∀ l, isArr (O.arr l) = true)
    (hAN : ∀ l, O.nullish (O.arr l) = false) (hUN : ∀ v, isUndef v = true → O.nullish v = true)
    (enc : List Bool → V) (dec : V → List Bool) (hw : (multiMB O isArr c ov enc dec).WF)
    (vals : Nat → V) (e0 : List Bool) (hl : e0.length = ov.length) (he : vals c.el = enc e0)
    (hU : isUndef (vals c.src) = true) :
    setupVals (multiMB O isArr c ov enc dec) (multiSetup O isUndef ov) vals c.src =
        (if e0.any id then O.arr (selVals ov e0) else vals c.src) ∧
      (multiMB O isArr c ov enc dec).write
        (setupVals (multiMB O isArr c ov enc dec) (multiSetup O isUndef ov) vals c.src)
        (setupVals (multiMB O isArr c ov enc dec) (multiSetup O isUndef ov) vals c.el) =
      setupVals (multiMB O isArr c ov enc dec) (multiSetup O isUndef ov) vals c.el := by
  have hde := hw.dec_enc e0
  have hel := setupVals_el (multiMB O isArr c ov enc dec) hw (multiSetup O isUndef ov) vals
  have hsrc := setupVals_src (multiMB O isArr c ov enc dec) (multiSetup O isUndef ov) vals
  simp only [multiMB, plainMB, Cells.mb] at hde hel hsrc ⊢
  rw [he, hde] at hsrc
  have hs1 : (multiSetup O isUndef ov (vals c.src) e0).getD (vals c.src) =
      (if e0.any id then O.arr (selVals ov e0) else vals c.src) := by
    simp only [multiSetup, hU, Bool.true_and]
    split <;> rfl
  rw [hs1] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [hel, hsrc, he]
  simp only [MB.write, id, multiTW, hde]
  split
  · simp only [hAN, hA, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    rw [group_roundtrip O L ov hd e0 hl, fixLen_of_length _ _ hl]
  · simp only [hUN _ hU, Bool.true_or, ite_true, fixLen_of_length _ _ hl]

/-- The setup of `bind:muted` and `bind:paused` (bind.media.muted, bind.media.paused): when the
    bound value is `undefined` or `null`, the binding assigns the property. -/
def mediaSetup (O : BOracle V) : V → Bool → Option V :=
  fun v e => if O.nullish v then some (O.bool e) else none

/-- **`bind:muted` and `bind:paused` set up with a nullish bound value** (bind.media.muted,
    bind.media.paused): the setup assigns the property, and the first run of the binding effect
    writes nothing: it does not set `muted`, and calls neither `play()` nor `pause()`. -/
theorem media_setup_keeps (O : BOracle V) (L : BLaws O) (c : Cells V) (hw : (checkedMB O c).WF)
    (vals : Nat → V) (e0 : Bool) (he : vals c.el = O.bool e0) (hN : O.nullish (vals c.src) = true) :
    setupVals (checkedMB O c) (mediaSetup O) vals c.src = O.bool e0 ∧
      (checkedMB O c).write (setupVals (checkedMB O c) (mediaSetup O) vals c.src)
        (setupVals (checkedMB O c) (mediaSetup O) vals c.el) =
      setupVals (checkedMB O c) (mediaSetup O) vals c.el := by
  have hel := setupVals_el (checkedMB O c) hw (mediaSetup O) vals
  have hsrc := setupVals_src (checkedMB O c) (mediaSetup O) vals
  simp only [checkedMB, Cells.mb] at hel hsrc ⊢
  rw [he, L.toBool_bool] at hsrc
  simp only [mediaSetup, hN, ite_true, Option.getD_some] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [hel, hsrc, he]
  simp only [MB.write, id, checked, L.toBool_bool]

/-! ## A witness for the hypotheses on the oracle -/

/-- The values of the witness of the hypotheses (sec-annex-d-render-rows-1112-all-bind): Strings,
    Booleans, numbers, `null` and Arrays (ECMA-262 language types). -/
inductive WV where
  | s (x : String)
  | b (x : Bool)
  | n (k : Nat)
  | null
  | a (l : List WV)
  deriving Inhabited

mutual
/-- Equality of witness values (sec-annex-d-render-rows-1112-all-bind). -/
def WV.beq : WV → WV → Bool
  | .s x, .s y => x == y
  | .b x, .b y => x == y
  | .n x, .n y => x == y
  | .null, .null => true
  | .a l, .a m => WV.beqL l m
  | _, _ => false
/-- Equality of lists of witness values (sec-annex-d-render-rows-1112-all-bind). -/
def WV.beqL : List WV → List WV → Bool
  | [], [] => true
  | x :: l, y :: m => WV.beq x y && WV.beqL l m
  | _, _ => false
end

mutual
theorem WV.beq_iff : ∀ x y : WV, WV.beq x y = true ↔ x = y
  | .s x, .s y => by simp [WV.beq]
  | .b x, .b y => by simp [WV.beq]
  | .n x, .n y => by simp [WV.beq]
  | .null, .null => by simp [WV.beq]
  | .a l, .a m => by simp [WV.beq, WV.beqL_iff l m]
  | .s _, .b _ | .s _, .n _ | .s _, .null | .s _, .a _ => by simp [WV.beq]
  | .b _, .s _ | .b _, .n _ | .b _, .null | .b _, .a _ => by simp [WV.beq]
  | .n _, .s _ | .n _, .b _ | .n _, .null | .n _, .a _ => by simp [WV.beq]
  | .null, .s _ | .null, .b _ | .null, .n _ | .null, .a _ => by simp [WV.beq]
  | .a _, .s _ | .a _, .b _ | .a _, .n _ | .a _, .null => by simp [WV.beq]
theorem WV.beqL_iff : ∀ l m : List WV, WV.beqL l m = true ↔ l = m
  | [], [] => by simp [WV.beqL]
  | x :: l, y :: m => by simp [WV.beqL, WV.beq_iff x y, WV.beqL_iff l m]
  | [], _ :: _ => by simp [WV.beqL]
  | _ :: _, [] => by simp [WV.beqL]
end

/-- Decidable equality of witness values (sec-annex-d-render-rows-1112-all-bind). -/
instance : DecidableEq WV := fun x y => decidable_of_iff _ (WV.beq_iff x y)

/-- ToBoolean of a witness value (ECMA-262 ToBoolean, as sec-bindchecked uses it). -/
def WV.toB : WV → Bool
  | .s x => x != ""
  | .b x => x
  | .n k => k != 0
  | .null => false
  | .a _ => true

/-- The oracle of the witness: IsStrictlyEqual, SameValue and SameValueZero are equality (there
    is no NaN and no `-0`, and an Array is given by its elements), `includes` of an Array is the
    SameValueZero search and of any other value is false (sec-bindgroup step 5.b). -/
def wO : BOracle WV where
  strictEq a b := decide (a = b)
  same a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  nullish v := match v with | .null => true | _ => false
  toBool := WV.toB
  str := .s
  bool := .b
  null := .null
  domString v := match v with | .s x => x | _ => ""
  toBoundNumber _ := .null
  arr := .a
  includes v x := match v with | .a l => l.any (fun y => decide (y = x)) | _ => false

/-- **The oracle hypotheses of this file can be met together** (`BLaws`, `StrictIncludes`,
    `SameStrict`, `SameEquiv`, `BoolStrict`, `FLStrict`), by an oracle whose IsStrictlyEqual is the
    equality that `plainGraph` uses for its sources (`Graph.srcEquals` without `srcEq`). -/
theorem wO_laws : BLaws wO ∧ StrictIncludes wO ∧ SameStrict wO ∧ SameEquiv wO ∧ BoolStrict wO ∧
    ∀ isFL, FLStrict wO isFL := by
  have hsym : ∀ a b : WV, decide (a = b) = decide (b = a) := by
    intro a b; by_cases h : a = b <;> simp [h, eq_comm]
  refine ⟨⟨?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl, hsym,
    fun _ _ => rfl, fun x => by simp [wO], fun x => by simp [wO]⟩, ?_, ?_, ⟨hsym, ?_⟩, ?_, ?_⟩
  · intro a b; by_cases h : a = b <;> simp [wO, h]
  · intro a b; by_cases h : a = b <;> simp [wO, h]
  · intro v a h; simp only [wO, decide_eq_true_eq] at h; subst h; rfl
  · intro v a h; cases v <;> simp_all [wO]
  · intro a b h x; simp only [wO, decide_eq_true_eq] at h; subst h; rfl
  · intro a b h g; simp only [wO, decide_eq_true_eq] at h; subst h; rfl
  · intro a b c h1 h2; simp only [wO, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
  · intro c v h; simp only [wO, decide_eq_true_eq] at h; subst h; rfl
  · intro isFL a b h _; simpa [wO] using h

/-- The group values of the witness (sec-bindgroup, sec-selectoptions): two distinct numbers. -/
def wGv : List WV := [.n 0, .n 1]

theorem wGv_distinct : DistinctZ wO wGv ∧ Distinct wO wGv := by
  refine ⟨fun i j hi hj h => ?_, fun i j hi hj h => ?_, fun i hi => ?_⟩
  · simp only [wGv, List.length_cons, List.length_nil] at hi hj
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [wO, wGv] <;> omega
  · simp only [wGv, List.length_cons, List.length_nil] at hi hj
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [wO, wGv] <;> omega
  · simp only [wGv, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i <;> simp_all [wO, wGv] <;> omega

/-- `plainGraph` compares a source with the equality of its values, which is IsStrictlyEqual of the
    witness: the hypothesis `heq` of the theorems holds on it. -/
theorem witness_heq {E : Type} (B : TwoWay WV E) (san : E → E) (enc : E → WV) (dec : WV → E)
    (fOn fOff : WV) (x y : WV) :
    (plainCells wO B san enc dec fOn fOff).g.srcEquals (plainCells wO B san enc dec fOn fOff).src x y =
      wO.strictEq x y := by
  simp [Graph.srcEquals, plainCells, plainGraph, wO]

/-- The element value of a group or a `select multiple` of the witness, and its reading
    (sec-bindgroup step 5.b, sec-selectoptions): the checked properties as an Array of Booleans. -/
def encL (l : List Bool) : WV := .a (l.map .b)
/-- The checked properties read back from `encL` (sec-bindgroup). -/
def decL : WV → List Bool
  | .a l => l.map WV.toB
  | _ => []

theorem decL_encL (l : List Bool) : decL (encL l) = l := by
  simp [encL, decL, List.map_map, Function.comp_def, WV.toB]

/-- IsArray of a witness value (ECMA-262 IsArray, as sec-selectoptions uses it). -/
def wIsArr : WV → Bool
  | .a _ => true
  | _ => false

/-- **The theorems on checkbox groups and on `select multiple` are not vacuous**: on `plainGraph`
    with the witness oracle and two distinct group values, every hypothesis of
    `group_shows_after_flush` and `multi_shows_after_flush` other than the reachable state and the
    completed flush holds together, and so do the hypotheses of `multi_setup_keeps` on the oracle. -/
theorem group_multi_nonvacuous :
    BLaws wO ∧ StrictIncludes wO ∧ DistinctZ wO wGv ∧
    (∀ x y, (plainCells wO (checkboxGroup wO wGv) (fixLen wGv.length) encL decL (.b true)
      (.b false)).g.srcEquals 0 x y = wO.strictEq x y) ∧
    (groupMB wO (plainCells wO (checkboxGroup wO wGv) (fixLen wGv.length) encL decL (.b true)
      (.b false)) wGv encL decL).WF ∧
    (plainCells wO (checkboxGroup wO wGv) (fixLen wGv.length) encL decL (.b true)
      (.b false)).g.Acyclic ∧
    (plainCells wO (checkboxGroup wO wGv) (fixLen wGv.length) encL decL (.b true)
      (.b false)).g.Std ∧
    (∀ x y, (plainCells wO (multiTW wO wIsArr wGv) (fixLen wGv.length) encL decL (.b true)
      (.b false)).g.srcEquals 0 x y = wO.strictEq x y) ∧
    (multiMB wO wIsArr (plainCells wO (multiTW wO wIsArr wGv) (fixLen wGv.length) encL decL
      (.b true) (.b false)) wGv encL decL).WF ∧
    (∀ l, wIsArr (wO.arr l) = true) ∧ (∀ l, wO.nullish (wO.arr l) = false) := by
  have hne : (WV.b false) ≠ WV.b true := by decide
  have g1 := plainCells_wf wO (checkboxGroup wO wGv) (fixLen wGv.length) encL decL _ _ hne
    decL_encL (fixLen_idem _) (group_idem wO wGv)
  have g2 := plainCells_wf wO (multiTW wO wIsArr wGv) (fixLen wGv.length) encL decL _ _ hne
    decL_encL (fixLen_idem _) (multi_idem wO wIsArr wGv)
  exact ⟨wO_laws.1, wO_laws.2.1, wGv_distinct.1, witness_heq _ _ _ _ _ _, g1.1, g1.2.1, g1.2.2.1,
    witness_heq _ _ _ _ _ _, g2.1, fun _ => rfl, fun _ => rfl⟩

end SvelteRender.Rows1112All
