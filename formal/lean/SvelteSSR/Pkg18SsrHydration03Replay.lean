/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: the calls of one render against `srvRun` and
  `srvRunR` (`HydTable.lean`, `Rows1822HydRun.lean`), and the outcome of a render
  (sec-hydratable-server, sec-serializehydratables).

  * `replay_srvRun`: replaying the calls of a render gives the table and the outcomes of `srvRun`.
  * `replay_values`: every value in the hydratable data of a render was returned by the function of
    one of the replayed calls, with the same key.
  * `cmps_agree`: the comparisons that step 3.a performs all succeed exactly when `srvRunR` does
    not fail.
  * `out_none`: the outcome of a render whose content was produced.
-/
import SvelteSSR.Pkg18SsrHydration03Inv

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

set_option linter.unusedSectionVars false

section
variable {W V S E : Type} [DecidableEq S] (Z : TSer V S) (dev : Bool)

/-- The outcome that a program sees, from an outcome of `hydratableSrv`. -/
def toOut : SOut V S E → Except (Err E) V
  | .ok v _ _ => .ok v
  | .contextRequired => .error (.svelte "server_context_required")
  | .threw e => .error (.user (some e))
  | .unserializable => .error (.user none)

/-- `replay` from given data and outcomes. -/
def replayFrom (p : HData V S × List (Except (Err E) V)) (cs : List (Call V E)) :
    HData V S × List (Except (Err E) V) :=
  cs.foldl (fun p c => ((callD Z dev p.1 c).2, p.2 ++ [(callD Z dev p.1 c).1])) p

/-- One call against `hydratableSrv`. -/
theorem callD_srv (d : HData V S) (c : Call V E) :
    (callD Z dev d c).1 = toOut (hydratableSrv (Z.at 0) dev (some d.table) c.key c.fn) ∧
      (callD Z dev d c).2.table = (match hydratableSrv (Z.at 0) dev (some d.table) c.key c.fn with
        | .ok _ t' _ => t'
        | _ => d.table) := by
  obtain ⟨k, fn⟩ := c
  simp only [callD, hydratableSrv, TSer.at]
  cases d.table.find k with
  | some ent =>
    cases dev
    · exact ⟨rfl, rfl⟩
    · cases fn with
      | error e => exact ⟨rfl, rfl⟩
      | ok v => simp only [ite_true]; cases Z.ser v <;> exact ⟨rfl, rfl⟩
  | none =>
    cases fn with
    | error e => exact ⟨rfl, rfl⟩
    | ok v => simp only; cases Z.ser v <;> exact ⟨rfl, rfl⟩

theorem replayFrom_srvRun : ∀ (cs : List (Call V E)) (d : HData V S) (os : List (Except (Err E) V)),
    (replayFrom Z dev (d, os) cs).1.table = (srvRun (Z.at 0) dev d.table cs).2 ∧
      (replayFrom Z dev (d, os) cs).2 = os ++ (srvRun (Z.at 0) dev d.table cs).1.map toOut
  | [], d, os => by simp [replayFrom, srvRun]
  | c :: cs, d, os => by
    have ih := replayFrom_srvRun cs (callD Z dev d c).2 (os ++ [(callD Z dev d c).1])
    have hc := callD_srv Z dev d c
    have hstep : replayFrom Z dev (d, os) (c :: cs) =
        replayFrom Z dev ((callD Z dev d c).2, os ++ [(callD Z dev d c).1]) cs := rfl
    rw [hstep, ih.1, ih.2, hc.1, hc.2]
    cases hh : hydratableSrv (Z.at 0) dev (some d.table) c.key c.fn <;>
      simp [srvRun, hh]

/-- **Replaying the calls of a render is `srvRun`** (sec-hydratable-server). -/
theorem replay_srvRun (cs : List (Call V E)) :
    (replay Z dev cs).1.table = (srvRun (Z.at 0) dev [] cs).2 ∧
      (replay Z dev cs).2 = (srvRun (Z.at 0) dev [] cs).1.map toOut := by
  simpa [replay, replayFrom] using replayFrom_srvRun Z dev cs {} []

/-- The function of one of the calls, with this key, returned this value. -/
def Made (cs : List (Call V E)) (k : String) (v : V) : Prop := ∃ c ∈ cs, c.key = k ∧ c.fn = .ok v

theorem Made.mono {cs : List (Call V E)} {k : String} {v : V} (c : Call V E) (h : Made cs k v) :
    Made (cs ++ [c]) k v := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, List.mem_append.mpr (.inl ha), hb⟩

/-- What the hydratable data of a render hold are values that its own calls made: each entry has a
    value for its key, each comparison two values for one key. -/
theorem replay_values (cs : List (Call V E)) :
    (∀ e ∈ (replay Z dev cs).1.table, Made cs e.1 e.2.value ∧ Z.ser e.2.value = some e.2.ser) ∧
      (∀ p ∈ (replay Z dev cs).1.cmps, ∃ k, Made cs k p.1 ∧ Made cs k p.2) ∧
      ∀ v, .ok v ∈ (replay Z dev cs).2 → ∃ k, Made cs k v := by
  suffices h : ∀ (n : Nat) (cs : List (Call V E)), cs.length = n →
      (∀ e ∈ (replay Z dev cs).1.table, Made cs e.1 e.2.value ∧ Z.ser e.2.value = some e.2.ser) ∧
      (∀ p ∈ (replay Z dev cs).1.cmps, ∃ k, Made cs k p.1 ∧ Made cs k p.2) ∧
      ∀ v, .ok v ∈ (replay Z dev cs).2 → ∃ k, Made cs k v from h _ cs rfl
  intro n
  induction n with
  | zero =>
    intro cs h
    have : cs = [] := List.length_eq_zero_iff.mp h
    subst this
    simp [replay]
  | succ n ih =>
    intro cs h
    rcases List.eq_nil_or_concat cs with rfl | ⟨cs', c, rfl⟩
    · simp at h
    · rw [List.concat_eq_append] at h ⊢
      obtain ⟨h1, h2, h3⟩ := ih cs' (by simpa using h)
      have up1 : ∀ e ∈ (replay Z dev cs').1.table,
          Made (cs' ++ [c]) e.1 e.2.value ∧ Z.ser e.2.value = some e.2.ser :=
        fun e he => ⟨(h1 e he).1.mono c, (h1 e he).2⟩
      have up2 : ∀ p ∈ (replay Z dev cs').1.cmps, ∃ k, Made (cs' ++ [c]) k p.1 ∧ Made (cs' ++ [c]) k p.2 := by
        intro p hp
        obtain ⟨k, a, b⟩ := h2 p hp
        exact ⟨k, a.mono c, b.mono c⟩
      have up3 : ∀ v, .ok v ∈ (replay Z dev cs').2 → ∃ k, Made (cs' ++ [c]) k v := by
        intro v hv
        obtain ⟨k, a⟩ := h3 v hv
        exact ⟨k, a.mono c⟩
      have hself : ∀ v, c.fn = .ok v → Made (cs' ++ [c]) c.key v := fun v hv =>
        ⟨c, by simp, rfl, hv⟩
      rw [replay_snoc]
      generalize replay Z dev cs' = q at *
      obtain ⟨d, os⟩ := q
      simp only at *
      cases hf : d.table.find c.key with
      | some ent =>
        have hent : Made (cs' ++ [c]) c.key ent.value := by
          simp only [Table.find, Option.map_eq_some_iff] at hf
          obtain ⟨a, ha, rfl⟩ := hf
          have hk : a.1 = c.key := by simpa using List.find?_some ha
          rw [← hk]; exact (up1 a (List.mem_of_find?_eq_some ha)).1
        cases dev with
        | false =>
          simp only [callD, hf, Bool.false_eq_true, ite_false]
          refine ⟨up1, up2, fun v hv => ?_⟩
          rcases List.mem_append.mp hv with hv | hv
          · exact up3 v hv
          · simp at hv; subst hv; exact ⟨_, hent⟩
        | true =>
          cases hfn : c.fn with
          | error e =>
            simp only [callD, hf, hfn, ite_true]
            refine ⟨up1, up2, fun v hv => up3 v ?_⟩
            simpa using hv
          | ok other =>
            cases hs : Z.ser other with
            | none =>
              simp only [callD, hf, hfn, hs, ite_true]
              refine ⟨up1, up2, fun v hv => up3 v ?_⟩
              simpa using hv
            | some so =>
              simp only [callD, hf, hfn, hs, ite_true]
              refine ⟨up1, fun p hp => ?_, fun v hv => ?_⟩
              · rcases List.mem_append.mp hp with hp | hp
                · exact up2 p hp
                · simp at hp; subst hp; exact ⟨_, hent, hself _ hfn⟩
              · rcases List.mem_append.mp hv with hv | hv
                · exact up3 v hv
                · simp at hv; subst hv; exact ⟨_, hent⟩
      | none =>
        cases hfn : c.fn with
        | error e =>
          simp only [callD, hf, hfn]
          refine ⟨up1, up2, fun v hv => up3 v ?_⟩
          simpa using hv
        | ok v0 =>
          cases hs : Z.ser v0 with
          | none =>
            simp only [callD, hf, hfn, hs]
            refine ⟨up1, up2, fun v hv => up3 v ?_⟩
            simpa using hv
          | some s0 =>
            simp only [callD, hf, hfn, hs]
            refine ⟨fun e he => ?_, up2, fun v hv => ?_⟩
            · rcases List.mem_append.mp he with he | he
              · exact up1 e he
              · simp at he; subst he; exact ⟨hself _ hfn, hs⟩
            · rcases List.mem_append.mp hv with hv | hv
              · exact up3 v hv
              · simp at hv; subst hv; exact ⟨_, hself _ hfn⟩

/-- The comparisons all succeed exactly when no call clobbers (`srvRunR`,
    api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal). -/
theorem cmpsFrom_agree : ∀ (cs : List (Call V E)) (d : HData V S) (os : List (Except (Err E) V)),
    (∀ e ∈ d.table, Z.ser e.2.value = some e.2.ser) →
    ((∀ p ∈ (replayFrom Z dev (d, os) cs).1.cmps, Z.ser p.2 = Z.ser p.1) ↔
      (∀ p ∈ d.cmps, Z.ser p.2 = Z.ser p.1) ∧ srvRunR (Z.at 0) dev d.table cs ≠ none)
  | [], d, os, _ => by simp [replayFrom, srvRunR]
  | c :: cs, d, os, ht => by
    have hstep : replayFrom Z dev (d, os) (c :: cs) =
        replayFrom Z dev ((callD Z dev d c).2, os ++ [(callD Z dev d c).1]) cs := rfl
    have ht' : ∀ e ∈ (callD Z dev d c).2.table, Z.ser e.2.value = some e.2.ser := by
      intro e he
      have := srvRun_tableOK (Z.at 0) dev d.table [c] ht
      apply this e
      rw [(callD_srv Z dev d c).2] at he
      cases hh : hydratableSrv (Z.at 0) dev (some d.table) c.key c.fn <;> rw [hh] at he <;>
        simpa [srvRun, hh] using he
    rw [hstep, cmpsFrom_agree cs _ _ ht']
    obtain ⟨k, fn⟩ := c
    cases hf : d.table.find k with
    | some ent =>
      have hent : Z.ser ent.value = some ent.ser := by
        simp only [Table.find, Option.map_eq_some_iff] at hf
        obtain ⟨a, ha, rfl⟩ := hf
        exact ht a (List.mem_of_find?_eq_some ha)
      cases dev with
      | false => simp [callD, srvRunR, hydratableSrv, hf]
      | true =>
        cases fn with
        | error e => simp [callD, srvRunR, hydratableSrv, hf]
        | ok other =>
          cases hs : Z.ser other with
          | none => simp [callD, srvRunR, hydratableSrv, hf, hs, TSer.at]
          | some so =>
            by_cases hne : so = ent.ser
            · subst hne
              simp only [callD, hf, hs, ite_true, srvRunR, hydratableSrv, TSer.at, ne_eq, not_true,
                decide_false, Bool.false_eq_true, ite_false, Option.map_eq_none_iff]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨fun p hp => h1 p (List.mem_append.mpr (.inl hp)), h2⟩
              · rintro ⟨h1, h2⟩
                refine ⟨fun p hp => ?_, h2⟩
                rcases List.mem_append.mp hp with hp | hp
                · exact h1 p hp
                · simp at hp; subst hp; simp only [hs, hent]
            · have h1 : srvRunR (Z.at 0) true d.table (⟨k, .ok other⟩ :: cs) = none := by
                simp [srvRunR, hydratableSrv, hf, hs, TSer.at, hne]
              rw [h1]
              simp only [callD, hf, hs, ite_true, ne_eq, not_true, and_false, iff_false, not_and]
              intro h2
              have := h2 (ent.value, other) (by simp)
              simp only [hs, hent, Option.some.injEq] at this
              exact absurd this hne
    | none =>
      cases fn with
      | error e => simp [callD, srvRunR, hydratableSrv, hf]
      | ok v =>
        cases hs : Z.ser v with
        | none => simp [callD, srvRunR, hydratableSrv, hf, hs, TSer.at]
        | some s => simp [callD, srvRunR, hydratableSrv, hf, hs, TSer.at]

theorem cmps_agree (cs : List (Call V E)) :
    (∀ p ∈ (replay Z dev cs).1.cmps, Z.ser p.2 = Z.ser p.1) ↔ srvRunR (Z.at 0) dev [] cs ≠ none := by
  have := cmpsFrom_agree Z dev cs {} [] (by simp)
  simpa [replay, replayFrom] using this

/-! ## The outcome of a render -/

/-- Every promise of the value is fulfilled with a serializable value. -/
def Fulfilled (v : V) : Prop := ∀ p ∈ Z.proms v, p.settle = .fulfilled

theorem compareAll_none (cs : List (V × V)) (h : compareAll Z cs = none) :
    ∀ p ∈ cs, Z.ser p.2 = Z.ser p.1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    simp only [compareAll] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hne
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simpa using hne
        · exact ih h p hp

theorem compareAll_fulfilled (cs : List (V × V)) (hf : ∀ p ∈ cs, Fulfilled Z p.1 ∧ Fulfilled Z p.2) :
    (compareAll Z cs = none ∧ ∀ p ∈ cs, Z.ser p.2 = Z.ser p.1) ∨
      (compareAll Z cs = some "hydratable_clobbering" ∧ ¬ ∀ p ∈ cs, Z.ser p.2 = Z.ser p.1) := by
  induction cs with
  | nil => left; simp [compareAll]
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    have h1 := hf (a, b) (by simp)
    have ha : (Z.proms a ++ Z.proms b).any (fun p => p.settle != .fulfilled) = false := by
      rw [List.any_eq_false]
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · simp [h1.1 p hp]
      · simp [h1.2 p hp]
    simp only [compareAll, ha, Bool.false_eq_true, ite_false]
    by_cases hne : Z.ser b = Z.ser a
    · simp only [hne, ne_eq, not_true, ite_false]
      rcases ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · left; exact ⟨h2, by simpa [hne] using h3⟩
      · right; exact ⟨h2, fun h => h3 fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
    · right; exact ⟨by simp [hne], fun h => hne (h (a, b) (by simp))⟩

/-- The outcome of a render whose content was produced without an exception: that of the
    comparisons, then that of SerializeHydratables, whose script is the head. -/
theorem out_none (T n₀ : Nat) (t₀ : Table V S) (n : Nat) (d : HData V S) :
    (complete (E := E) Z T n₀ t₀ n none d).out =
      match compareAll Z d.cmps with
      | some code => .error (.svelte code)
      | none =>
        match (hydrOf (Z.at T) [] false id).serialize d.table with
        | .error code => .error (.svelte code)
        | .ok sc => .ok ⟨(sc.map (·.1)).getD "", "", []⟩ := by
  simp only [complete, Api.renderComponent, Option.map_none, Option.getD_none, Bool.false_eq_true, ite_false,
    Api.completion, reduceCtorEq, false_and, content, ite_true, finishHydr]
  cases compareAll Z d.cmps with
  | some code => rfl
  | none =>
    simp only
    cases (hydrOf (Z.at T) [] false id).serialize d.table with
    | error code => rfl
    | ok sc =>
      cases sc with
      | none => rfl
      | some p => simp [Api.finish, Api.firstThrow, Api.resultOf, String.join]

/-- An uncaught exception is the outcome of the render. -/
theorem out_some (T n₀ : Nat) (t₀ : Table V S) (n : Nat) (e : Err E) (d : HData V S) :
    (complete Z T n₀ t₀ n (some e) d).out = .error e := by
  simp [complete, Api.renderComponent, Api.completion, content, Api.finish]

end

end SvelteSSR.Pkg18SsrHydration03
