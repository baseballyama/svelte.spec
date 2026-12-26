/-
  Annex D.7 (SvelteSSR), work package 12-events-07: the attributes of every element of the server output,
  and where they come from (event.replay.server, event.server.omitted, event.spread.server).

  * `replayed_nil`, `recs_nil`: an element that may not receive load events has no recording attributes.
  * `replay_server_others`: what a recorder says for such elements does not matter, for a whole program.
  * `server_element`: every element of the output of a program comes from a start tag that is written in the
    program; its attributes are those that the start tag gives without recording, followed by the recording
    attributes of its replayed types if it is a regular element, and by nothing if it is a
    `svelte:element`.
  * `server_names`: an attribute of the output whose name is an event handler name is an ordinary attribute
    written with this name (such as `ONCLICK="x"`) or a recording attribute.
-/
import SvelteSSR.Pkg12Events07Server

namespace SvelteSSR.Pkg12Events07

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteRender.BindEventsInt (loadErrorTags replayedTypes)
open SvelteRender.BindEventsExt (serverNo)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Which elements record -/

/-- The replayed types are none exactly for the elements that may not receive load events
    (sec-event-replay). -/
theorem replayed_nil (tag : String) (ms : List Mark) : replayed tag ms = [] ↔ ¬ MayReceive tag ms := by
  have ht : loadErrorTags = ["body", "embed", "iframe", "img", "link", "object", "script", "style", "track"] := rfl
  simp only [replayed, replayedTypes, MayReceive, ← ht, List.contains_eq_mem]
  by_cases h : tag ∈ loadErrorTags <;> by_cases h1 : Mark.event "onload" ∈ ms <;>
    by_cases h2 : Mark.event "onerror" ∈ ms <;> by_cases h3 : Mark.spread ∈ ms <;>
      by_cases h4 : Mark.use ∈ ms <;> simp [h, h1, h2, h3, h4]

/-- The replayed types of an element (sec-event-replay): `load` when it is a load/error element with a spread
    attribute, a `use:` directive or an `onload` event attribute, `error` likewise, and no others. -/
theorem mem_replayed (tag t : String) (ms : List Mark) : t ∈ replayed tag ms ↔ tag ∈ loadErrorTags ∧
    (t = "load" ∧ (.spread ∈ ms ∨ .use ∈ ms ∨ .event "onload" ∈ ms) ∨
      t = "error" ∧ (.spread ∈ ms ∨ .use ∈ ms ∨ .event "onerror" ∈ ms)) := by
  simp only [replayed, replayedTypes, List.contains_eq_mem]
  by_cases h : tag ∈ loadErrorTags <;> by_cases h1 : Mark.event "onload" ∈ ms <;>
    by_cases h2 : Mark.event "onerror" ∈ ms <;> by_cases h3 : Mark.spread ∈ ms <;>
      by_cases h4 : Mark.use ∈ ms <;> simp [h, h1, h2, h3, h4]

theorem recs_nil {R : Recorder} {tag : String} {is : List EItem} (h : ¬ MayReceive tag (is.map EItem.mark)) :
    recs R tag is = [] := by simp [recs, (replayed_nil _ _).mpr h]

/-- An element that is not a load/error element (for example `video`) may not receive load events, whatever
    its start tag has. -/
theorem others_tag {tag : String} (h : tag ∉ loadErrorTags) (ms : List Mark) : ¬ MayReceive tag ms :=
  fun hm => h hm.1

/-- A load/error element with neither an event attribute named exactly `onload` or `onerror`, nor a spread
    attribute, nor a `use:` directive may not receive load events: names with the suffix `capture`, other
    event attributes, other attributes and attach tags do not count. -/
theorem others_items (tag : String) (is : List EItem)
    (h : ∀ i ∈ is, (∀ v, i ≠ .attr "onload" v) ∧ (∀ v, i ≠ .attr "onerror" v) ∧ (∀ e, i ≠ .spread e) ∧
      ∀ n a, i ≠ .use n a) : ¬ MayReceive tag (is.map EItem.mark) := by
  rintro ⟨_, hm⟩
  have key : ∀ m, m ∈ is.map EItem.mark → m = .event "onload" ∨ m = .event "onerror" ∨ m = .spread ∨ m = .use → False := by
    intro m hm hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1, h2, h3, h4⟩ := h i hi
    cases i with
    | attr n v =>
      simp only [EItem.mark] at hx
      split at hx
      · simp only [Mark.event.injEq, reduceCtorEq, or_false] at hx
        rcases hx with rfl | rfl
        · exact h1 v rfl
        · exact h2 v rfl
      · simp at hx
    | spread e => exact h3 e rfl
    | use n a => exact h4 n a rfl
    | _ => simp [EItem.mark] at hx
  rcases hm with hm | hm | hm | hm
  · exact key _ hm (.inl rfl)
  · exact key _ hm (.inr (.inl rfl))
  · exact key _ hm (.inr (.inr (.inl rfl)))
  · exact key _ hm (.inr (.inr (.inr rfl)))

/-- **event.replay.server**, "MUST NOT add them to other elements", for a whole program: let two
    implementations agree on what they write for the elements that may receive load events, and want to
    write anything for the others. Their outputs are the same. With `R' = noRec`: an implementation that
    wants to record only at elements that may not receive load events records nothing. -/
theorem replay_server_others (R R' : Recorder) (h : ∀ tag ms t, MayReceive tag ms → R tag ms t = R' tag ms t)
    (P : EProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    esrv R P S Mk fuel sc ns = esrv R' P S Mk fuel sc ns := by
  have : lowerEl R = lowerEl R' := by
    funext tag is
    cases tag with
    | none => rfl
    | some t =>
      simp only [lowerEl]
      congr 2
      by_cases hm : MayReceive t (is.map EItem.mark)
      · simp only [recs, h t _ _ hm]
      · rw [recs_nil hm, recs_nil hm]
  simp only [esrv, this]

/-! ## Names -/

theorem lower_twice (s : String) : s.toLower.toLower = s.toLower := by
  apply String.toList_inj.mp
  simp only [String.toLower, String.toList_map, List.map_map]
  exact List.map_congr_left fun c _ => SvelteRender.Pkg12Events03.toLower_idem c

theorem lower_length (s : String) : s.toLower.length = s.length := by
  simp [String.toLower]

theorem handlerName_lower (s : String) : handlerName s.toLower = handlerName s := by
  simp only [handlerName, lower_twice, lower_length]

theorem handlerName_key (ns : Ns) (s : String) : handlerName (keyOf ns s) = handlerName s := by
  unfold keyOf; split
  · exact handlerName_lower s
  · rfl

/-- The name that an item can give to an entry. -/
def GivesName (ns : Ns) (i : BItem) (nm : String) : Prop :=
  match i with
  | .plain (.attr n _) => nm = keyOf ns n
  | .bind n _ => n ∉ serverNo ∧ nm = bindKey ns n
  | .spread _ => handlerName nm = false
  | _ => False

theorem mem_setEntry {e x : Entry V} {l : List (Entry V)} (h : x ∈ setEntry e l) : x ∈ l ∨ x = e := by
  simp only [setEntry] at h
  split at h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_filter.mp h).1
    · exact .inr (List.mem_singleton.mp h)

theorem Added.mem {Q : Entry V → Prop} {a b : List (Entry V)} (h : Added Q a b) {x : Entry V} (hx : x ∈ b) :
    x ∈ a ∨ Q x := by
  induction h with
  | nil => exact .inl hx
  | cons e q _ _ ih =>
    rcases ih hx with h | h
    · rcases mem_setEntry h with h | rfl
      · exact .inl h
      · exact .inr q
    · exact .inr h

theorem spread_names {S : BCtx V} {ns : Ns} {tag : String} : ∀ (ps : List (String × V)) {acc acc' : Start V},
    ps.foldlM (spreadStep S ns tag) acc = .ok acc' →
      ∀ e ∈ acc'.entries, e ∈ acc.entries ∨ handlerName e.name = false
  | [], acc, acc', h, e, he => by
    simp only [List.foldlM] at h
    cases E.pure_ok h; exact .inl he
  | p :: ps, acc, acc', h, e, he => by
    simp only [List.foldlM] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    rcases spread_names ps h e he with h1 | h1
    · cases hp : handlerName p.1 with
      | true => rw [spreadStep_handler S ns tag acc p hp] at ha; cases ha; exact .inl h1
      | false =>
        rcases Added.mem (spreadStep_adds ha).2 h1 with h2 | h2
        · exact .inl h2
        · right; rw [h2.1, handlerName_key, hp]
    · exact .inr h1

theorem item_names {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {sp : Bool} {items : List BItem}
    {sc : Scope V} {acc acc' : Start V} {i : BItem} {l l' : Calls V}
    (h : itemStep S ns tag sp items sc acc i l = (.ok acc', l')) :
    ∀ e ∈ acc'.entries, e ∈ acc.entries ∨ GivesName ns i e.name := by
  intro e he
  match i with
  | .spread x =>
    simp only [itemStep] at h
    obtain ⟨h, _⟩ := M.liftR_ok h
    obtain ⟨o, _, h⟩ := E.bind_ok h
    obtain ⟨ps, _, h⟩ := E.bind_ok h
    exact spread_names ps h e he
  | .bind n b =>
    by_cases hn : n ∈ serverNo
    · simp only [itemStep, bindStep, hn, ite_true] at h
      cases (M.pure_ok h).1; exact .inl he
    · rcases Added.mem (itemStep_adds hS h).1 he with h1 | h1
      · exact .inl h1
      · exact .inr ⟨hn, h1.1⟩
  | .plain (.attr n v) =>
    rcases Added.mem (itemStep_adds hS h).1 he with h1 | h1
    · exact .inl h1
    · exact .inr h1.1
  | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _) | .plain (.styleDir _ _ _)
  | .plain (.event _ _) =>
    rcases Added.mem (itemStep_adds hS h).1 he with h1 | h1
    · exact .inl h1
    · exact h1.elim

theorem steps_names {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {sp : Bool} {items : List BItem}
    {sc : Scope V} : ∀ (is : List BItem) {acc acc' : Start V} {l l' : Calls V},
      Pkg11Bindings04.steps S ns tag sp items sc is acc l = (.ok acc', l') →
      ∀ e ∈ acc'.entries, e ∈ acc.entries ∨ ∃ i ∈ is, GivesName ns i e.name
  | [], acc, acc', l, l', h, e, he => by
    simp only [Pkg11Bindings04.steps] at h
    cases (M.pure_ok h).1; exact .inl he
  | i :: is, acc, acc', l, l', h, e, he => by
    simp only [Pkg11Bindings04.steps] at h
    obtain ⟨m, l1, h1, h2⟩ := M.bind_ok h
    rcases steps_names hS is h2 e he with h3 | ⟨j, hj, h3⟩
    · rcases item_names hS h1 e h3 with h4 | h4
      · exact .inl h4
      · exact .inr ⟨i, List.mem_cons_self, h4⟩
    · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h3⟩

/-! ## Start tags -/

/-- The start tag has an attribute that is not an event attribute, with the name `k` in the output. -/
def HasOrdinary (ns : Ns) (is : List EItem) (k : String) : Prop :=
  ∃ n v, .attr n v ∈ is ∧ isEventAttr n v = false ∧ keyOf ns n = k

/-- The bindings of a start tag are those of sec-bind-targets-table (any other name is an early error,
    sec-bind-targets-early-errors). -/
def ValidBinds (is : List EItem) : Prop := ∀ n b, .bind n b ∈ is → n ∈ bindingTable.map (·.1)

/-- An attribute that is not an event attribute has a name that is an ASCII case-insensitive match for
    `onload` or `onerror` (sec-event-replay). -/
def HasConflict (is : List EItem) : Prop :=
  ∃ n v, .attr n v ∈ is ∧ isEventAttr n v = false ∧ (n.toLower = "onload" ∨ n.toLower = "onerror")

theorem binding_names : ∀ n ∈ bindingTable.map (·.1), n ∉ serverNo →
    handlerName n = false ∧ n.toLower.toLower = n.toLower := by
  intro n hn hs
  refine ⟨?_, lower_twice n⟩
  revert n
  decide +kernel

/-- An entry of a start tag whose name is an event handler name comes from an ordinary attribute. -/
theorem entry_handler {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {dyn : Bool} {is : List EItem}
    (hb : ValidBinds is) {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn (is.flatMap lowerItem) sc l = (.ok t, l')) {e : Entry V} (he : e ∈ t.entries)
    (hn : handlerName e.name = true) : HasOrdinary ns is e.name := by
  rcases steps_names hS _ h e he with h1 | ⟨i, hi, h1⟩
  · cases h1
  · obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
    cases j with
    | attr n v =>
      cases hv : isEventAttr n v with
      | true =>
        exfalso
        cases v with
        | expr x =>
          simp only [lowerItem, hv, List.mem_singleton] at hij
          subst hij; exact h1
        | _ => simp [isEventAttr] at hv
      | false =>
        have : i = .plain (.attr n v) := by simpa [lowerItem, hv] using hij
        subst this
        exact ⟨n, v, hj, hv, h1.symm⟩
    | bind n b =>
      exfalso
      simp only [lowerItem, List.mem_singleton] at hij
      subst hij
      obtain ⟨h2, h3⟩ := h1
      rw [h3, bindKey] at hn
      split at hn
      · exact absurd hn (by decide +kernel)
      · rw [handlerName_key, (binding_names n (hb n b hj) h2).1] at hn; cases hn
    | spread x =>
      exfalso
      simp only [lowerItem, List.mem_singleton] at hij
      subst hij
      rw [show handlerName e.name = false from h1] at hn; cases hn
    | classAttr v c | styleAttr v | classDir n x | styleDir n v x =>
      exfalso
      simp only [lowerItem, List.mem_singleton] at hij
      subst hij; exact h1
    | use n a | attach x => simp [lowerItem] at hij

theorem handler_onload : handlerName "onload" = true ∧ handlerName "onerror" = true := by decide +kernel

/-- Without a conflicting attribute no entry has the name of a recording attribute. -/
theorem no_record_entry {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {dyn : Bool} {is : List EItem}
    (hb : ValidBinds is) (hc : ¬ HasConflict is) {sc : Scope V} {t : Start V} {l l' : Calls V}
    (h : startTag S ns tag dyn (is.flatMap lowerItem) sc l = (.ok t, l')) :
    ∀ e ∈ t.entries, e.name ≠ "onload" ∧ e.name ≠ "onerror" := by
  have hl : ("onload" : String).toLower = "onload" ∧ ("onerror" : String).toLower = "onerror" := by decide +kernel
  have key : ∀ e ∈ t.entries, ∀ k, (k = "onload" ∨ k = "onerror") → e.name ≠ k := by
    intro e he k hk hn
    obtain ⟨n, v, h1, h2, h3⟩ := entry_handler hS hb h he
      (by rw [hn]; rcases hk with rfl | rfl; · exact handler_onload.1
          · exact handler_onload.2)
    refine hc ⟨n, v, h1, h2, ?_⟩
    rw [hn] at h3
    have : n.toLower = k := by
      unfold keyOf at h3
      split at h3
      · exact h3
      · rw [h3]; rcases hk with rfl | rfl
        · exact hl.1
        · exact hl.2
    exact this ▸ hk
  exact fun e he => ⟨key e he _ (.inl rfl), key e he _ (.inr rfl)⟩

/-! ## The recording attributes in a start tag -/

/-- The entry of a recording attribute. -/
def recEntry (S : BCtx V) (a : String × String) : Entry V := ⟨a.1, S.ofString a.2, false, some a.2, false⟩

theorem recs_names (R : Recorder) (tag : String) (is : List EItem) :
    ((recs R tag is).map (·.1)).Nodup ∧ ∀ a ∈ recs R tag is, a.1 = "onload" ∨ a.1 = "onerror" := by
  have h : ∀ (ts : List String), ts.Nodup → (∀ t ∈ ts, t = "load" ∨ t = "error") → ∀ f : String → Option String,
      ((ts.filterMap fun t => (f t).map fun s => ("on" ++ t, s)).map (·.1)).Nodup ∧
        ∀ a ∈ ts.filterMap (fun t => (f t).map fun s => ("on" ++ t, s)), a.1 = "onload" ∨ a.1 = "onerror" := by
    intro ts hn ht f
    refine ⟨?_, ?_⟩
    · have : (ts.filterMap fun t => (f t).map fun s => ("on" ++ t, s)).map (·.1) =
          (ts.filter fun t => (f t).isSome).map ("on" ++ ·) := by
        clear hn ht
        induction ts with
        | nil => rfl
        | cons t ts ih => cases hf : f t <;> simp [hf, ih]
      rw [this]
      refine List.Pairwise.map _ (fun a b hab => ?_) (hn.filter _)
      intro e
      exact hab (String.toList_inj.mp (by have := congrArg String.toList e; simpa using this))
    · intro a ha
      obtain ⟨t, h1, h2⟩ := List.mem_filterMap.mp ha
      cases hf : f t with
      | none => simp [hf] at h2
      | some s =>
        simp only [hf, Option.map_some, Option.some.injEq] at h2
        subst h2
        rcases ht t h1 with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
  refine h _ ?_ (fun t ht => ?_) _
  · unfold replayed replayedTypes
    repeat' split
    all_goals decide
  · rcases ((mem_replayed _ _ _).mp ht).2 with h | h
    · exact .inl h.1
    · exact .inr h.1

/-- The recording attributes are added after the other attributes; nothing is called and nothing throws. -/
theorem steps_recs {S : BCtx V} (hL : S.toSCtx.Lawful) {ns : Ns} {tag : String} {sp : Bool} {items : List BItem}
    {sc : Scope V} : ∀ (as : List (String × String)) (acc : Start V) (l : Calls V),
      (as.map (·.1)).Nodup → (∀ a ∈ as, a.1 = "onload" ∨ a.1 = "onerror") →
      (∀ e ∈ acc.entries, ∀ a ∈ as, e.name ≠ a.1) →
      Pkg11Bindings04.steps S ns tag sp items sc (as.map recItem) acc l =
        (.ok { acc with entries := acc.entries ++ as.map (recEntry S) }, l)
  | [], acc, l, _, _, _ => by simp [Pkg11Bindings04.steps, pure]
  | a :: as, acc, l, hn, hq, hd => by
    have hk : keyOf ns a.1 = a.1 := by
      have : a.1.toLower = a.1 := by
        rcases hq a List.mem_cons_self with h | h <;> rw [h] <;> decide +kernel
      unfold keyOf; split <;> simp [this]
    have f1 : isBooleanAttr a.1 = false ∧ outName tag a.1 = a.1 ∧ noAttr tag a.1 = false ∧
        (a.1 == "defaultchecked") = false ∧ (a.1 == "hidden") = false ∧ (a.1 == "translate") = false := by
      rcases hq a List.mem_cons_self with h | h <;> rw [h] <;>
        refine ⟨by decide, ?_, ?_, by decide, by decide, by decide⟩ <;> simp [outName, noAttr]
    have hnul := hL.nullish_ofString a.2
    have htxt : S.text (S.ofString a.2) = .ok a.2 := hL.text_string _ _ (hL.string_ofString a.2)
    have hser : entryOut S ns tag a.1 (S.ofString a.2) = .ok (some a.2) := by
      simp only [entryOut, f1.2.2.1, f1.2.1, f1.1, Bool.and_false, Bool.false_eq_true, ite_false, serializeAttr,
        f1.2.2.2.2.1, f1.2.2.2.2.2, Bool.false_and, Bool.or_self, hnul, htxt]
      rfl
    have hset : setEntry (recEntry S a) acc.entries = acc.entries ++ [recEntry S a] := by
      have h1 : (acc.entries.any fun x => x.name == a.1 && x.bound) = false := by
        rw [List.any_eq_false]; intro x hx; simp [hd x hx a List.mem_cons_self]
      have h2 : (acc.entries.filter fun x => x.name != a.1) = acc.entries := by
        rw [List.filter_eq_self]; intro x hx; simp [hd x hx a List.mem_cons_self]
      show (if _ then _ else _) = _
      simp only [recEntry, h1, h2, Bool.and_false, Bool.false_eq_true, ite_false]
    have hstep : itemStep S ns tag sp items sc acc (recItem a) l =
        (.ok { acc with entries := acc.entries ++ [recEntry S a] }, l) := by
      have hv : attrValue S.srv sc (.text a.2) = .ok (S.ofString a.2) := rfl
      have hbc : boolCovered ns tag sp a.1 (.text a.2) = false := by simp [boolCovered]
      simp only [recItem, itemStep, liftR, hv, hk, hbc, f1.2.2.2.1, Bool.or_self, Bool.false_and, Bool.false_eq_true,
        ite_false, mkEntry]
      show (Except.bind (Except.ok (S.ofString a.2)) _, l) = _
      simp only [Except.bind, hser, bind, pure, Except.pure, hnul]
      rw [← hset]; rfl
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, Pkg11Bindings04.steps, bind, hstep]
    rw [steps_recs hL as _ l hn.2 (fun b hb => hq b (List.mem_cons_of_mem _ hb))]
    · simp
    · intro e he b hb
      rcases List.mem_append.mp he with he | he
      · exact hd e he b (List.mem_cons_of_mem _ hb)
      · rw [List.mem_singleton.mp he]
        intro hh
        exact hn.1 (List.mem_map.mpr ⟨b, hb, hh.symm⟩)

theorem dataOf_recs (S : BCtx V) (tag : String) (t : Start V) (as : List (String × String))
    (hq : ∀ a ∈ as, a.1 = "onload" ∨ a.1 = "onerror") :
    dataOf tag { t with entries := t.entries ++ as.map (recEntry S) } =
      { dataOf tag t with attrs := (dataOf tag t).attrs ++ as } := by
  have h1 : ∀ nm, nm = "value" ∨ nm = "checked" →
      hasValue nm (t.entries ++ as.map (recEntry S)) = hasValue nm t.entries := by
    intro nm hnm
    simp only [hasValue, List.any_append, List.any_map]
    have : (as.any ((fun e => e.name == nm && !e.nul) ∘ recEntry S)) = false := by
      rw [List.any_eq_false]; intro a ha
      rcases hq a ha with h | h <;> rcases hnm with rfl | rfl <;> simp [recEntry, h]
    rw [this, Bool.or_false]
  have h2 : ∀ hv hc, (as.map (recEntry S)).filterMap (Pkg11Bindings04.emit tag hv hc) = as := by
    intro hv hc
    clear h1
    induction as with
    | nil => rfl
    | cons a as ih =>
      have : Pkg11Bindings04.emit tag hv hc (recEntry S a) = some a := by
        obtain ⟨n, s⟩ := a
        have h : n = "onload" ∨ n = "onerror" := hq (n, s) List.mem_cons_self
        rcases h with rfl | rfl <;> simp [Pkg11Bindings04.emit, recEntry]
      simp only [List.map_cons, List.filterMap_cons, this, ih fun b hb => hq b (List.mem_cons_of_mem _ hb)]
  simp only [dataOf, h1 "value" (.inl rfl), h1 "checked" (.inr rfl), List.filterMap_append, h2]

/-- The items of a recording attribute do not matter for the rest of the start tag. -/
theorem static_recs (as : List (String × String)) (hq : ∀ a ∈ as, a.1 = "onload" ∨ a.1 = "onerror")
    (is : List BItem) :
    staticText "type" (is ++ as.map recItem) = staticText "type" is ∧
      valueAttr (is ++ as.map recItem) = valueAttr is ∧
      (is ++ as.map recItem).any isSpread = is.any isSpread := by
  have h0 : staticText "type" (as.map recItem) = none ∧
      valueAttr (as.map recItem) = none ∧
      (as.map recItem).any isSpread = false := by
    induction as with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons a as ih =>
      obtain ⟨i1, i2, i3⟩ := ih fun b hb => hq b (List.mem_cons_of_mem _ hb)
      have : (a.1 == "type") = false ∧ (a.1 == "value") = false := by
        rcases hq a List.mem_cons_self with h | h <;> rw [h] <;> decide
      simp only [List.map_cons, recItem, staticText, valueAttr, this, i1, i2, List.any_cons, isSpread, i3]
      simp
  refine ⟨?_, ?_, by rw [List.any_append, h0.2.2, Bool.or_false]⟩
  · induction is with
    | nil => exact h0.1
    | cons i is ih =>
      match i with
      | .plain (.attr n (.text s)) => simp only [List.cons_append, staticText, ih]
      | .bind _ _ | .spread _ | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
      | .plain (.styleDir _ _ _) | .plain (.event _ _) | .plain (.attr _ .bool) | .plain (.attr _ (.expr _))
      | .plain (.attr _ (.concat _)) => simp only [List.cons_append, staticText, ih]
  · induction is with
    | nil => exact h0.2.1
    | cons i is ih =>
      match i with
      | .plain (.attr n v) => simp only [List.cons_append, valueAttr, ih]
      | .bind _ _ | .spread _ | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
      | .plain (.styleDir _ _ _) | .plain (.event _ _) => simp only [List.cons_append, valueAttr, ih]

theorem steps_append_ok (S : BCtx V) (ns : Ns) (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V)
    (b : List BItem) : ∀ (a : List BItem) (acc : Start V),
      Pkg11Bindings04.steps S ns tag sp items sc (a ++ b) acc =
        (Pkg11Bindings04.steps S ns tag sp items sc a acc >>= Pkg11Bindings04.steps S ns tag sp items sc b)
  | [], acc => rfl
  | i :: a, acc => by
    simp only [List.cons_append, Pkg11Bindings04.steps]
    funext l
    simp only [bind]
    cases h : itemStep S ns tag sp items sc acc i l with
    | mk r l1 =>
      cases r with
      | ok m => simp only []; rw [steps_append_ok S ns tag sp items sc b a m]; rfl
      | error e => rfl

/-- **The start tag of a regular element with recording**: it throws or calls what the start tag without
    recording does, and otherwise has the same entries, followed by those of the recording attributes. -/
theorem startTag_recs {S : BCtx V} (hS : S.Lawful) (hL : S.toSCtx.Lawful) (Rc : Recorder) {ns : Ns} {tag : String}
    {is : List EItem} (hb : ValidBinds is) (hc : ¬ HasConflict is) {sc : Scope V} {t : Start V}
    {l l' : Calls V} (h : startTag S ns tag false (lowerEl Rc (some tag) is) sc l = (.ok t, l')) :
    ∃ t0, startTag S ns tag false (is.flatMap lowerItem) sc l = (.ok t0, l') ∧
      t = { t0 with entries := t0.entries ++ (recs Rc tag is).map (recEntry S) } := by
  obtain ⟨hn, hq⟩ := recs_names Rc tag is
  obtain ⟨s1, s2, s3⟩ := static_recs _ hq (is.flatMap lowerItem)
  simp only [startTag, lowerEl, s3] at h
  rw [steps_items S ns tag _ _ (is.flatMap lowerItem) sc s1 s2] at h
  rw [steps_append_ok] at h
  obtain ⟨t0, l1, h1, h2⟩ := M.bind_ok h
  have h1' : startTag S ns tag false (is.flatMap lowerItem) sc l = (.ok t0, l1) := h1
  rw [steps_recs hL _ t0 l1 hn hq] at h2
  · cases h2; exact ⟨t0, h1', rfl⟩
  · intro e he a ha
    obtain ⟨q1, q2⟩ := no_record_entry hS hb hc h1' e he
    rcases hq a ha with q | q <;> rw [q] <;> assumption

/-! ## The nodes of a program -/

/-- The children of a node, in all its fragments. -/
def kids : ENode → List ENode
  | .element _ _ _ cs | .dynamic _ _ _ cs | .key cs | .boundary _ cs => cs
  | .ifb _ c a => c ++ a
  | .each _ _ _ b fb => b ++ fb
  | .await _ p _ t => p ++ t
  | _ => []

/-- The node is written in the template `ns0`, or in a component or a snippet of the program, at any
    depth. -/
inductive Written (P : EProg) (ns0 : List ENode) : ENode → Prop where
  | root {n} : n ∈ ns0 → Written P ns0 n
  | snippet {x n} : x ∈ P.snippets → n ∈ x.2.body → Written P ns0 n
  | component {x n} : x ∈ P.comps → n ∈ x.2.body → Written P ns0 n
  | child {m n} : Written P ns0 m → n ∈ kids m → Written P ns0 n

theorem mem_lowerL {f : Low} {b : BNode} : ∀ {ns : List ENode}, b ∈ lowerL f ns → ∃ e ∈ ns, b = lowerN f e
  | [], h => by cases h
  | n :: ns, h => by
    simp only [lowerL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, rfl⟩ := mem_lowerL h
      exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- The node of the server model comes from a node of the program. -/
def Image (f : Low) (P : EProg) (ns0 : List ENode) (n : BNode) : Prop := ∃ e, Written P ns0 e ∧ n = lowerN f e

theorem image_renders {f : Low} {P : EProg} {ns0 : List ENode} {S : BCtx V} {Mk : Markers} {m m' : Nat}
    {sel sel' : Option (Sel V)} {sc sc' : Scope V} {n n' : BNode} {ns : List BNode} (h : Image f P ns0 n)
    (hr : Renders (lowerP f P) S Mk m sel sc n m' sel' sc' ns) (hn : n' ∈ ns) : Image f P ns0 n' := by
  obtain ⟨e, he, rfl⟩ := h
  have child : ∀ cs : List ENode, (∀ c ∈ cs, c ∈ kids e) → n' ∈ lowerL f cs → Image f P ns0 n' := by
    intro cs hcs hn'
    obtain ⟨c, hc, rfl⟩ := mem_lowerL hn'
    exact ⟨c, .child he (hcs c hc), rfl⟩
  have snip : ∀ sid d, (lowerP f P).snippets.lookup sid = some d → n' ∈ d.body → Image f P ns0 n' := by
    intro sid d hd hn'
    rw [snips_low] at hd
    cases hx : P.snippets.lookup sid with
    | none => rw [hx] at hd; cases hd
    | some x =>
      rw [hx] at hd; cases hd
      obtain ⟨c, hc, rfl⟩ := mem_lowerL hn'
      exact ⟨c, .snippet (mem_of_lookup hx) hc, rfl⟩
  have comp : ∀ k d, (lowerP f P).comps.lookup k = some d → n' ∈ d.body → Image f P ns0 n' := by
    intro k d hd hn'
    rw [comps_low] at hd
    cases hx : P.comps.lookup k with
    | none => rw [hx] at hd; cases hd
    | some x =>
      rw [hx] at hd; cases hd
      obtain ⟨c, hc, rfl⟩ := mem_lowerL hn'
      exact ⟨c, .component (mem_of_lookup hx) hc, rfl⟩
  cases e <;> simp only [lowerN] at hr <;> cases hr
  all_goals first
    | exact child _ (fun c hc => hc) hn
    | exact child _ (fun c hc => List.mem_append_left _ hc) hn
    | exact child _ (fun c hc => List.mem_append_right _ hc) hn
    | exact snip _ _ ‹(lowerP f P).snippets.lookup _ = some _› hn
    | exact comp _ _ ‹(lowerP f P).comps.lookup _ = some _› hn

/-! ## The attributes of an element -/

theorem element_attrs {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {ns : Ns} {tag : String} {items : List BItem} {cs : List BNode} {x : DNode Unit} {l l' : Calls V}
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.element ns tag items cs) l = (.ok [x], l')) :
    ∃ t l1 on ks, startTag S ns tag false items sc l = (.ok t, l1) ∧ (tag ≠ "option" → on = false) ∧
      x = .element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] ks := by
  simp only [bNode] at h
  obtain ⟨t, l1, h1, h⟩ := M.bind_ok h
  have fin : ∀ (kids : List (DNode Unit)) m, (do
      let on ← liftR (if tag = "option" then optionOn S sc sel t cs else pure false)
      pure [DNode.element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] kids] :
        M V (List (DNode Unit))) m = (.ok [x], l') → ∃ on, (tag ≠ "option" → on = false) ∧
        x = .element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] kids := by
    intro kids m k
    obtain ⟨on, _, k1, k2⟩ := M.bind_ok k
    refine ⟨on, fun ht => ?_, ?_⟩
    · rw [ite_eq_right ht] at k1; exact (E.pure_ok (M.liftR_ok k1).1).symm
    · have := (M.pure_ok k2).1
      simp only [List.cons.injEq, and_true] at this
      exact this.symm
  cases hc : contentOf tag cs.isEmpty t with
  | some c =>
    rw [hc] at h
    obtain ⟨ks, _, _, h⟩ := M.bind_ok h
    obtain ⟨on, a, b⟩ := fin _ _ h
    exact ⟨t, l1, on, ks, h1, a, b⟩
  | none =>
    rw [hc] at h
    obtain ⟨_, _, _, h⟩ := M.bind_ok h
    obtain ⟨ks, _, _, h⟩ := M.bind_ok h
    obtain ⟨on, a, b⟩ := fin _ _ h
    exact ⟨t, l1, on, ks, h1, a, b⟩

theorem dynamic_attrs {P : BProg} {S : BCtx V} {Mk : Markers} {n : Nat} {sel : Option (Sel V)} {sc : Scope V}
    {ns : Ns} {te : Js} {items : List BItem} {cs : List BNode} {x : DNode Unit} {l l' : Calls V}
    (h : bNode P S Mk (bRender P S Mk n) sel sc (.dynamic ns te items cs) l = (.ok (blk1 Mk .dynSome [x]), l')) :
    ∃ ns' tag t l0 l1 on ks, startTag S ns' tag true items sc l0 = (.ok t, l1) ∧ (tag ≠ "option" → on = false) ∧
      x = .element ns' tag.toList (dAttrs (addSelected on (dataOf tag t))) [] ks := by
  simp only [bNode] at h
  obtain ⟨v, l0, _, h⟩ := M.bind_ok h
  split at h
  · cases ht : S.srv.string? v with
    | none => rw [ht] at h; cases (M.liftR_ok h).1
    | some tg =>
      rw [ht] at h
      obtain ⟨t, l1, h1, h⟩ := M.bind_ok h
      refine ⟨creationNs ns tg, normTag (creationNs ns tg) tg, t, l0, l1, ?_⟩
      have fin : ∀ (kids : List (DNode Unit)) m, (do
          let on ← liftR (if normTag (creationNs ns tg) tg = "option" then optionOn S sc sel t cs else pure false)
          pure (blk1 Mk .dynSome [DNode.element (creationNs ns tg) (normTag (creationNs ns tg) tg).toList
            (dAttrs (addSelected on (dataOf (normTag (creationNs ns tg) tg) t))) [] kids]) :
            M V (List (DNode Unit))) m = (.ok (blk1 Mk .dynSome [x]), l') →
          ∃ on, (normTag (creationNs ns tg) tg ≠ "option" → on = false) ∧
            x = .element (creationNs ns tg) (normTag (creationNs ns tg) tg).toList
              (dAttrs (addSelected on (dataOf (normTag (creationNs ns tg) tg) t))) [] kids := by
        intro kids m k
        obtain ⟨on, _, k1, k2⟩ := M.bind_ok k
        refine ⟨on, fun ht => ?_, ?_⟩
        · rw [ite_eq_right ht] at k1; exact (E.pure_ok (M.liftR_ok k1).1).symm
        · have := (M.pure_ok k2).1
          simp only [blk1, List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true] at this
          exact this.symm
      cases hc : contentOf (normTag (creationNs ns tg) tg) cs.isEmpty t with
      | some c =>
        simp only [hc] at h
        obtain ⟨ks, _, _, h⟩ := M.bind_ok h
        obtain ⟨on, a, b⟩ := fin _ _ h
        exact ⟨on, ks, h1, a, b⟩
      | none =>
        simp only [hc] at h
        obtain ⟨_, _, _, h⟩ := M.bind_ok h
        obtain ⟨ks, _, _, h⟩ := M.bind_ok h
        obtain ⟨on, a, b⟩ := fin _ _ h
        exact ⟨on, ks, h1, a, b⟩
  · have := (M.pure_ok h).1
    simp [blk1] at this

/-- `d` has the attributes that the start tag `is` gives to an element named `tag` in the scope `sc`
    **without recording**. The event attributes in it give none, and are not evaluated (`startTag_ev`); the
    server adds only `selected` to an `option` (html.select.server). -/
def TagData (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (is : List EItem) (sc : Scope V) (d : EData V) : Prop :=
  ∃ t l l' on, startTag S ns tag dyn (rest (is.flatMap lowerItem)) sc l = (.ok t, l') ∧
    (tag ≠ "option" → on = false) ∧ d = addSelected on (dataOf tag t)

/-- A **conflicting load/error element** (sec-event-replay): how it is rendered is
    implementation-defined. -/
def ConflictingEl (tag : String) (is : List EItem) : Prop := MayReceive tag (is.map EItem.mark) ∧ HasConflict is

/-- The start tag from which an element of the output comes, and its attributes. -/
def FromTag (S : BCtx V) (Rc : Recorder) (P : EProg) (ns0 : List ENode) (x : DNode Unit) : Prop :=
  ∃ ns tag as ks, x = .element ns tag.toList as [] ks ∧
    ((∃ is cs, Written P ns0 (.element ns tag is cs) ∧ (ValidBinds is → ¬ ConflictingEl tag is →
        ∃ sc d, TagData S ns tag false is sc d ∧ as = dAttrs { d with attrs := d.attrs ++ recs Rc tag is })) ∨
      ∃ ns' te is cs, Written P ns0 (.dynamic ns' te is cs) ∧ ∃ sc d, TagData S ns tag true is sc d ∧ as = dAttrs d)

theorem elsL_mono {Q Q' : Bool → DNode Unit → Prop} (h : ∀ b x, Q b x → Q' b x) : ∀ (xs : List (DNode Unit)) (b : Bool),
    elsL Q b xs → elsL Q' b xs :=
  fun xs b hx => (elsL_mono' h).2 b xs hx
where
  elsL_mono' {Q Q' : Bool → DNode Unit → Prop} (h : ∀ b x, Q b x → Q' b x) :
      (∀ (b : Bool) (x : DNode Unit), elsN Q b x → elsN Q' b x) ∧ ∀ (b : Bool) (xs : List (DNode Unit)), elsL Q b xs → elsL Q' b xs := by
    have key : ∀ k, (∀ (b : Bool) (x : DNode Unit), sizeOf x ≤ k → elsN Q b x → elsN Q' b x) ∧
        ∀ (b : Bool) (xs : List (DNode Unit)), sizeOf xs ≤ k → elsL Q b xs → elsL Q' b xs := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun b x hx => ?_, fun b xs hx => ?_⟩
        · cases x <;> simp at hx
        · cases xs <;> simp at hx
      | succ k ih =>
        refine ⟨fun b x hx hq => ?_, fun b xs hx hq => ?_⟩
        · cases x with
          | element ns n as ls cs =>
            simp only [DNode.element.sizeOf_spec] at hx
            exact ⟨h _ _ hq.1, ih.2 _ _ (by omega) hq.2⟩
          | _ => trivial
        · cases xs with
          | nil => trivial
          | cons x xs =>
            simp only [List.cons.sizeOf_spec] at hx
            exact ⟨ih.1 _ _ (by omega) hq.1, ih.2 _ _ (by omega) hq.2⟩
    exact ⟨fun b x => (key _).1 b x (Nat.le_refl _), fun b xs => (key _).2 b xs (Nat.le_refl _)⟩

/-- The elements of the output `out` that `esrv` serializes come from nodes of the program. -/
theorem esrv_origin {Rc : Recorder} {P : EProg} {S : BCtx V} {Mk : Markers} {fuel : Nat} {sc : Scope V}
    {ns : List ENode} {l l' : Calls V} {body head : Str} (h : esrv Rc P S Mk fuel sc ns l = (.ok (body, head), l')) :
    ∃ out : List (DNode Unit), body = serList (rootOut Mk .root (dStripL out)) ∧ head = serList (dHeadL Mk out) ∧
      elsL (Origin (lowerP (lowerEl Rc) P) S Mk (fun _ _ _ b => Image (lowerEl Rc) P ns b) none) false out := by
  cases fuel with
  | zero =>
    simp only [esrv, bssr, bRender] at h
    obtain ⟨_, _, h1, _⟩ := M.bind_ok h
    cases (M.liftR_ok h1).1
  | succ n =>
    simp only [esrv, bssr] at h
    obtain ⟨out, l1, h1, h2⟩ := M.bind_ok h
    have h2 := (M.pure_ok h2).1
    simp only [Prod.mk.injEq] at h2
    refine ⟨out, h2.1.symm, h2.2.symm, ?_⟩
    have h1' := h1
    simp only [bRender] at h1'
    obtain ⟨s, _, h3, _⟩ := M.bind_ok h1'
    refine bRender_els _ S Mk (fun _ _ _ b => Image (lowerEl Rc) P ns b) none
      (fun _ _ _ _ _ _ _ _ _ a b c => image_renders a b c) (n + 1) n rfl false none sc s _ l out l1
      (fun _ => rfl) (M.liftR_ok h3).1 (fun b hb => ?_) h1
    obtain ⟨e, he, rfl⟩ := mem_lowerL hb
    exact ⟨e, .root he, rfl⟩

theorem not_option {tag : String} {ms : List Mark} (h : MayReceive tag ms) : tag ≠ "option" := by
  rintro rfl; exact absurd h.1 (by decide)

/-- **event.replay.server** and **event.server.omitted** for every element: if a program is rendered on the
    server, every element of the output, at any depth, in the `body` or the `head`, comes from a start tag
    that is written in the program (`FromTag`).

    * For a regular element that is not a conflicting load/error element (`ConflictingEl`), the attributes are those that the
      start tag gives without its event attributes and without recording, followed by `recs`: the attributes
      named `onload` and `onerror`, for its replayed types (`mem_replayed`), with a text that the
      implementation chooses. `recs` is empty for every element that may not receive load events
      (`recs_nil`): one that is not a load/error element (`others_tag`), or that has none of the event
      attributes and directives named there (`others_items`).
    * An element of a `svelte:element` has only the attributes of its start tag. -/
theorem server_element {S : BCtx V} (hS : S.Lawful) (hL : S.toSCtx.Lawful) {Rc : Recorder} {P : EProg} {Mk : Markers}
    {fuel : Nat} {sc : Scope V} {ns : List ENode} {l l' : Calls V} {body head : Str}
    (h : esrv Rc P S Mk fuel sc ns l = (.ok (body, head), l')) :
    ∃ out, body = serList (rootOut Mk .root (dStripL out)) ∧ head = serList (dHeadL Mk out) ∧
      elsL (fun _ x => FromTag S Rc P ns x) false out := by
  obtain ⟨out, h1, h2, h3⟩ := esrv_origin h
  refine ⟨out, h1, h2, elsL_mono (fun b x hx => ?_) _ _ h3⟩
  obtain ⟨m, sel, s, bn, k, k', ⟨e, he, rfl⟩, _, hx⟩ := hx
  rcases hx with ⟨⟨ns1, tag, items, cs, hn⟩, hb⟩ | ⟨⟨ns1, te, items, cs, hn⟩, hb⟩
  · cases e with
    | element ns2 tag2 is cs2 =>
      simp only [lowerN, BNode.element.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hn
      simp only [lowerN] at hb
      obtain ⟨t, l1, on, ks, q1, q2, q3⟩ := element_attrs hb
      refine ⟨_, _, _, ks, q3, .inl ⟨is, cs2, he, fun hvb hcf => ?_⟩⟩
      by_cases hm : MayReceive tag2 (is.map EItem.mark)
      · obtain ⟨t0, r1, r2⟩ := startTag_recs hS hL Rc hvb (fun h => hcf ⟨hm, h⟩) q1
        rw [← startTag_ev] at r1
        refine ⟨s, _, ⟨t0, _, _, on, r1, q2, rfl⟩, ?_⟩
        rw [r2, dataOf_recs S _ _ _ (recs_names Rc _ is).2, q2 (not_option hm)]; rfl
      · refine ⟨s, _, ⟨t, k, l1, on, ?_, q2, rfl⟩, ?_⟩
        · rw [startTag_ev]
          simpa only [lowerEl, recs_nil hm, List.map_nil, List.append_nil] using q1
        · rw [recs_nil hm]; simp
    | _ => simp [lowerN] at hn
  · cases e with
    | dynamic ns2 te2 is cs2 =>
      simp only [lowerN, BNode.dynamic.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hn
      simp only [lowerN] at hb
      obtain ⟨ns', tag, t, l0, l1, on, ks, q1, q2, q3⟩ := dynamic_attrs hb
      refine ⟨_, _, _, ks, q3, .inr ⟨ns2, te2, is, cs2, he, s, _, ⟨t, l0, l1, on, ?_, q2, rfl⟩, rfl⟩⟩
      rw [startTag_ev]
      simpa [lowerEl] using q1
    | _ => simp [lowerN] at hn

/-! ## Names of event handlers in the output -/

/-- The attributes without recording: a name that is an event handler name is written as an ordinary
    attribute. -/
theorem tagData_names {S : BCtx V} (hS : S.Lawful) {ns : Ns} {tag : String} {dyn : Bool} {is : List EItem}
    (hb : ValidBinds is) {sc : Scope V} {d : EData V} (h : TagData S ns tag dyn is sc d) :
    ∀ p ∈ d.attrs, handlerName p.1 = true → HasOrdinary ns is p.1 := by
  obtain ⟨t, l, l', on, h1, _, rfl⟩ := h
  rw [startTag_ev] at h1
  have hbase : ∀ p ∈ (dataOf tag t).attrs, handlerName p.1 = true → HasOrdinary ns is p.1 := by
    intro p hp hn
    simp only [dataOf, List.mem_filterMap] at hp
    obtain ⟨e, he, hem⟩ := hp
    have f : handlerName "value" = false ∧ handlerName "checked" = false := by decide +kernel
    obtain ⟨_, k | k | k⟩ := emit_some hem
    · rw [k.2.2.2, f.1] at hn; cases hn
    · rw [k.2.2.2, f.2] at hn; cases hn
    · rw [k.2.2.1] at hn ⊢; exact entry_handler hS hb h1 he hn
  intro p hp hn
  unfold addSelected at hp
  split at hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact hbase p hp hn
    · rw [List.mem_singleton.mp hp] at hn; exact absurd hn (by decide +kernel)
  · exact hbase p hp hn

theorem mem_dAttrs {d : EData V} {p : Str × Str} (hp : p ∈ dAttrs d) (hn : handlerName (String.ofList p.1) = true) :
    ∃ q ∈ d.attrs, p = (q.1.toList, q.2.toList) := by
  have f : handlerName "class" = false ∧ handlerName "style" = false := by decide +kernel
  have hc : ∀ v : Str, p ≠ ("class".toList, v) := by
    rintro v rfl; rw [String.ofList_toList, f.1] at hn; cases hn
  have hs : ∀ v : Str, p ≠ ("style".toList, v) := by
    rintro v rfl; rw [String.ofList_toList, f.2] at hn; cases hn
  simp only [dAttrs, List.mem_append, List.mem_map] at hp
  rcases hp with (⟨q, hq, rfl⟩ | hp) | hp
  · exact ⟨q, hq, rfl⟩
  · split at hp
    · exact absurd (List.mem_singleton.mp hp) (hc _)
    · cases hp
  · split at hp
    · split at hp
      · cases hp
      · exact absurd (List.mem_singleton.mp hp) (hs _)
    · cases hp

/-- What an attribute `p` whose name is an event handler name is, on an element of the output. -/
def KnownName (Rc : Recorder) (P : EProg) (ns0 : List ENode) (x : DNode Unit) : Prop :=
  ∀ ns n as ls ks, x = .element ns n as ls ks → ∀ p ∈ as, handlerName (String.ofList p.1) = true →
    (∃ tag is cs, Written P ns0 (.element ns tag is cs) ∧ n = tag.toList ∧
      (ConflictingEl tag is ∨ HasOrdinary ns is (String.ofList p.1) ∨
        MayReceive tag (is.map EItem.mark) ∧ ∃ a ∈ recs Rc tag is, p = (a.1.toList, a.2.toList))) ∨
      ∃ ns' te is cs, Written P ns0 (.dynamic ns' te is cs) ∧ HasOrdinary ns is (String.ofList p.1)

/-- **event.spread.server** and **event.server.omitted**: no attribute of the output comes from an event
    attribute or from a property of a spread object whose name is an event handler name. For every element
    of the output of a program and every attribute whose lowercased name starts with `on` and has more than
    two code points, there is a start tag in the program that has an attribute with this name that is not
    an event attribute (such as `ONCLICK="x"`, event.attr.case-sensitive), or the attribute is a recording
    attribute of an element that may receive load events. `hv`: the bindings are those of
    sec-bind-targets-table. -/
theorem server_names {S : BCtx V} (hS : S.Lawful) (hL : S.toSCtx.Lawful) {Rc : Recorder} {P : EProg} {Mk : Markers}
    {fuel : Nat} {sc : Scope V} {ns : List ENode}
    (hv : ∀ e is, Written P ns e → (∃ a b c, e = .element a b is c) ∨ (∃ a b c, e = .dynamic a b is c) → ValidBinds is)
    {l l' : Calls V} {body head : Str} (h : esrv Rc P S Mk fuel sc ns l = (.ok (body, head), l')) :
    ∃ out, body = serList (rootOut Mk .root (dStripL out)) ∧ head = serList (dHeadL Mk out) ∧
      elsL (fun _ x => KnownName Rc P ns x) false out := by
  obtain ⟨out, h1, h2, h3⟩ := server_element hS hL h
  refine ⟨out, h1, h2, elsL_mono (fun b x hx => ?_) _ _ h3⟩
  obtain ⟨ns1, tag, as, ks, rfl, hx⟩ := hx
  intro ns2 _ as2 ls ks2 e p hp hn
  simp only [DNode.element.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rcases hx with ⟨is, cs, hw, hx⟩ | ⟨ns', te, is, cs, hw, s, d, hd, rfl⟩
  · left
    refine ⟨tag, is, cs, hw, rfl, ?_⟩
    by_cases hc : ConflictingEl tag is
    · exact .inl hc
    · right
      have hb := hv _ is hw (.inl ⟨_, _, _, rfl⟩)
      obtain ⟨s, d, hd, rfl⟩ := hx hb hc
      obtain ⟨q, hq, rfl⟩ := mem_dAttrs hp hn
      rcases List.mem_append.mp hq with hq | hq
      · left
        simp only [String.ofList_toList] at hn ⊢
        exact tagData_names hS hb hd q hq hn
      · right
        refine ⟨Classical.byContradiction fun hm => ?_, q, hq, rfl⟩
        rw [recs_nil hm] at hq; cases hq
  · right
    have hb := hv _ is hw (.inr ⟨_, _, _, rfl⟩)
    refine ⟨ns', te, is, cs, hw, ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_dAttrs hp hn
    simp only [String.ofList_toList] at hn ⊢
    exact tagData_names hS hb hd q hq hn

end SvelteSSR.Pkg12Events07
