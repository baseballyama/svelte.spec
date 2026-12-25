/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: what one RenderComponent of the model of
  `Pkg18SsrHydration01.lean` gives: the scope that the root receives, the server output, and the
  script of the hydratable table with its attributes and its hash.
-/
import SvelteSSR.Pkg18SsrHydration01
import SvelteSSR.Pkg18SsrHydration01Prefix
import SvelteSSR.Pkg18SsrHydration01Restrict
import SvelteSSR.Pkg18SsrHydration01First

namespace SvelteSSR.Pkg18SsrHydration01

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSectionVars false

variable {V K : Type}

/-- ToBoolean of a String (ECMA-262 7.1.2): false for the empty String only; and ToString of a String
    (`SCtx.Lawful.text_string`). -/
structure StrLaws (S : SCtx V) : Prop where
  truthy_string : ∀ v s, S.string? v = some s → S.truthy v = decide (s ≠ "")
  text_string : ∀ v s, S.string? v = some s → S.text v = .ok s

/-! ## The props of the root -/

/-- What a declared prop has in the scope `sc` of the script when the root received the props object
    with the properties `ps` (sec-props-rune, props.fallback.undefined): the property, or, when it is
    absent or undefined, the value of the fallback expression `d.dflt` in the scope `sc0` of what
    comes before the prop, or undefined without a fallback. `sc0` binds the props declared before and
    the counter of the module, with the values that they have in `sc`. -/
def Got (C : SCtx V) (a : App) (ps : List (String × V)) (sc : Scope V) (d : PropDecl) (b : V) : Prop :=
  (∀ v, ps.lookup d.key = some v → C.isUndefined v = false → b = v) ∧
  ((∀ v, ps.lookup d.key = some v → C.isUndefined v = true) →
    match d.dflt with
    | none => b = C.undefined
    | some e => ∃ sc0 pre post, a.props = pre ++ d :: post ∧ sc0 <:+ sc ∧
        sc0.map (·.1) = (pre.map (·.name)).reverse ++ ["runs"] ∧ C.eval sc0 e = .ok b)

/-- What it means for the root to receive the props object with the properties `ps`
    (api.render.props, api.render.props-default, sec-props-rune), in the scope `sc` of its script:

    * a declared prop is the property of its name, when it is there and not undefined;
    * otherwise it is the value of its fallback expression, or undefined without one (`Got`);
    * the rest element has the other properties; for `let props = $props()`, which declares no
      prop, these are all the properties. -/
structure Receives (H : Host V K) (C : SCtx V) (a : App) (ps : List (String × V)) (sc : Scope V) :
    Prop where
  declared : ∀ d ∈ a.props, a.rest ≠ some d.name →
    ∃ b, sc.lookup d.name = some (.val b) ∧ Got C a ps sc d b
  rest : ∀ n, a.rest = some n → sc.lookup n = some (.val (H.mkObj (undeclared a ps)))
  whole : a.props = [] → undeclared a ps = ps

theorem lookup_append_none {β : Type} : ∀ (l l' : List (String × β)) (n : String),
    n ∉ l.map (·.1) → (l ++ l').lookup n = l'.lookup n
  | [], _, _, _ => rfl
  | x :: l, l', n, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (n == x.1) = false := by simpa using h.1
    simp only [List.cons_append, List.lookup, this]
    exact lookup_append_none l l' n h.2

theorem rootProps_spec (C : SCtx V) (ps : List (String × V)) : ∀ (ds : List PropDecl)
    (sc0 sc : Scope V), rootProps C ps ds sc0 = .ok sc → (ds.map (·.name)).Nodup →
    (∃ l, sc = l ++ sc0 ∧ l.map (·.1) = (ds.map (·.name)).reverse) ∧
    ∀ d ∈ ds, ∃ b, sc.lookup d.name = some (.val b) ∧
      (∀ v, ps.lookup d.key = some v → C.isUndefined v = false → b = v) ∧
      ((∀ v, ps.lookup d.key = some v → C.isUndefined v = true) →
        match d.dflt with
        | none => b = C.undefined
        | some e => ∃ sc1 pre post, ds = pre ++ d :: post ∧ sc1 <:+ sc ∧
            sc1.map (·.1) = (pre.map (·.name)).reverse ++ sc0.map (·.1) ∧ C.eval sc1 e = .ok b)
  | [], sc0, sc, h, _ => by
    cases h
    exact ⟨⟨[], rfl, rfl⟩, fun d hd => by cases hd⟩
  | d :: ds, sc0, sc, h, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    -- the value that `d` gets, and the rest of the props after it
    have key : ∃ b, rootProps C ps ds ((d.name, .val b) :: sc0) = .ok sc ∧
        (∀ v, ps.lookup d.key = some v → C.isUndefined v = false → b = v) ∧
        ((∀ v, ps.lookup d.key = some v → C.isUndefined v = true) →
          match d.dflt with
          | none => b = C.undefined
          | some e => C.eval sc0 e = .ok b) := by
      have absent : ∀ (hf : (ps.lookup d.key).filter (fun v => !C.isUndefined v) = none) (v : V),
          ps.lookup d.key = some v → C.isUndefined v = true := by
        intro hf v hv
        rw [hv] at hf
        simpa using hf
      simp only [rootProps] at h
      split at h
      · rename_i v hf
        rw [Option.filter_eq_some_iff] at hf
        refine ⟨v, h, fun v' hv' _ => ?_, fun hu => ?_⟩
        · rw [hf.1] at hv'; cases hv'; rfl
        · have := hu v hf.1; simp [this] at hf
      · rename_i hf
        have hab := absent hf
        have hno : ∀ (b v : V), ps.lookup d.key = some v → C.isUndefined v = false → b = v :=
          fun b v h1 h2 => by rw [hab v h1] at h2; cases h2
        cases hd : d.dflt with
        | none => simp only [hd] at h; exact ⟨_, h, hno _, fun _ => rfl⟩
        | some e =>
          simp only [hd] at h
          cases he : C.eval sc0 e with
          | error _ => rw [he] at h; cases h
          | ok v => rw [he] at h; exact ⟨v, h, hno _, fun _ => he⟩
    obtain ⟨b, h1, h2, h3⟩ := key
    obtain ⟨⟨l, hl, hm⟩, ih⟩ := rootProps_spec C ps ds _ sc h1 hn.2
    refine ⟨⟨l ++ [(d.name, .val b)], by simp [hl], by simp [hm]⟩, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · refine ⟨b, ?_, h2, fun hu => ?_⟩
      · rw [hl, lookup_append_none _ _ _ (by rw [hm]; simpa using hn.1)]
        simp [List.lookup]
      · have := h3 hu
        cases hd : d'.dflt with
        | none => simpa [hd] using this
        | some e =>
          simp only [hd] at this ⊢
          exact ⟨sc0, [], ds, rfl, by rw [hl]; exact ⟨l ++ [(d'.name, .val b)], by simp⟩, by simp, this⟩
    · obtain ⟨b', i1, i2, i3⟩ := ih d' hd'
      refine ⟨b', i1, i2, fun hu => ?_⟩
      have := i3 hu
      cases hd : d'.dflt with
      | none => simpa [hd] using this
      | some e =>
        simp only [hd] at this ⊢
        obtain ⟨sc1, pre, post, e1, e2, e3, e4⟩ := this
        exact ⟨sc1, d :: pre, post, by rw [e1]; rfl, e2, by simp [e3], e4⟩

theorem rootScope_receives (H : Host V K) (C : SCtx V) (a : App) (ps : List (String × V)) (w : Nat)
    (hn : (a.props.map (·.name)).Nodup) (sc : Scope V) (h : rootScope H C a ps w = .ok sc) :
    Receives H C a ps sc := by
  unfold rootScope at h
  cases hs : rootProps C ps a.props [("runs", .val (C.index (w + 1)))] with
  | error e => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    cases h
    obtain ⟨-, key⟩ := rootProps_spec C ps a.props _ s hs hn
    refine ⟨?_, ?_, ?_⟩
    · intro d hd hr
      obtain ⟨b, h1, h2, h3⟩ := key d hd
      have hsuf : ∀ r : Scope V, s <:+ r ++ s := fun r => ⟨r, rfl⟩
      refine ⟨b, ?_, h2, fun hu => ?_⟩
      · cases hrr : a.rest with
        | none => exact h1
        | some m =>
          have : (d.name == m) = false := by
            simp only [beq_eq_false_iff_ne]; intro e; subst e; exact hr hrr
          simp only [List.singleton_append, List.lookup, this]
          exact h1
      · have := h3 hu
        cases hd : d.dflt with
        | none => simpa [hd] using this
        | some e =>
          simp only [hd] at this ⊢
          obtain ⟨sc1, pre, post, e1, e2, e3, e4⟩ := this
          exact ⟨sc1, pre, post, e1, e2.trans (hsuf _), by simpa using e3, e4⟩
    · intro n hr
      simp [hr]
    · intro hp
      simp [undeclared, hp]

/-- The root always gets a scope, unless a fallback expression that is evaluated throws
    (api.render.props): a render cannot fail before its script for another reason. -/
theorem rootScope_total (H : Host V K) (C : SCtx V) (a : App) (ps : List (String × V)) (w : Nat)
    (hf : ∀ d ∈ a.props, ∀ e, d.dflt = some e →
      (∀ v, ps.lookup d.key = some v → C.isUndefined v = true) → ∀ sc, ∃ v, C.eval sc e = .ok v) :
    ∃ sc, rootScope H C a ps w = .ok sc := by
  have key : ∀ (ds : List PropDecl) (sc : Scope V), (∀ d ∈ ds, d ∈ a.props) →
      ∃ sc', rootProps C ps ds sc = .ok sc' := by
    intro ds
    induction ds with
    | nil => exact fun sc _ => ⟨sc, rfl⟩
    | cons d ds ih =>
      intro sc hm
      have ih := fun sc => ih sc (fun d hd => hm d (List.mem_cons_of_mem _ hd))
      simp only [rootProps]
      split
      · exact ih _
      · rename_i hfl
        cases hd : d.dflt with
        | none => exact ih _
        | some e =>
          obtain ⟨v, hv⟩ := hf d (hm d List.mem_cons_self) e hd
            (fun v hv => by rw [hv] at hfl; simpa using hfl) sc
          obtain ⟨sc', h'⟩ := ih ((d.name, .val v) :: sc)
          exact ⟨sc', by simp only [hv]; exact h'⟩
  obtain ⟨sc, h⟩ := key a.props [("runs", .val (C.index (w + 1)))] (fun _ h => h)
  exact ⟨_, by simp only [rootScope, h]; rfl⟩

/-! ## The instance script -/

variable [DecidableEq K] (H : Host V K)

/-- Whether the instance script calls `hydratable`. -/
def CallsHydratable (a : App) : Prop := ∃ n k e, Stm.hydratable n k e ∈ a.script

theorem hydratableSrv_ne {E : Type} (Z : Hydratable.Ser V K) (t : Hydratable.Table V K) (k : String)
    (fn : Except E V) (v : V) (t' : Hydratable.Table V K) (c : Bool)
    (h : Hydratable.hydratableSrv Z false (some t) k fn = .ok v t' c) : t' ≠ [] := by
  simp only [Hydratable.hydratableSrv] at h
  cases hf : t.find k with
  | some ent =>
    simp only [hf, Bool.false_eq_true, ite_false] at h
    cases h
    intro e; subst e
    simp [Hydratable.Table.find] at hf
  | none =>
    simp only [hf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp

/-- **When the table is not empty** (sec-hydratable-server steps 4 to 6): after the script of an
    asynchronous render, every constant has a value, and the hydratable table has an entry exactly
    when the script called `hydratable`, or it had one before. -/
theorem runScript_table : ∀ (ss : List Stm) (sc : Scope V) (t : Hydratable.Table V K) (sc' : Scope V)
    (t' : Hydratable.Table V K) (bl : List String),
    runScript H .async ss sc t = .ok (sc', t', bl) →
    bl = [] ∧ (t' ≠ [] ↔ t ≠ [] ∨ ∃ n k e, Stm.hydratable n k e ∈ ss)
  | [], sc, t, sc', t', bl, h => by cases h; simp
  | .const n e :: ss, sc, t, sc', t', bl, h => by
    simp only [runScript, reduceCtorEq, false_and, ite_false] at h
    cases he : (H.ctx .async).eval sc e with
    | error _ => rw [he] at h; cases h
    | ok v =>
      rw [he] at h
      obtain ⟨h1, h2⟩ := runScript_table ss _ t sc' t' bl h
      refine ⟨h1, ?_⟩
      rw [h2]
      simp
  | .hydratable n k e :: ss, sc, t, sc', t', bl, h => by
    simp only [runScript] at h
    split at h
    · cases h
    · split at h
      · rename_i v t1 c hv
        have h1 := hydratableSrv_ne _ _ _ _ _ _ _ hv
        obtain ⟨h2, h3⟩ := runScript_table ss _ t1 sc' t' bl h
        exact ⟨h2, iff_of_true (h3.mpr (.inl h1)) (.inr ⟨n, k, e, List.mem_cons_self⟩)⟩
      · cases h
      · cases h
      · cases h

/-- A synchronous render gives no output when the script reaches a call of `hydratable`, so its table
    is empty (api.hydratable.server.context). -/
theorem runScript_sync : ∀ (ss : List Stm) (sc : Scope V) (t : Hydratable.Table V K) (sc' : Scope V)
    (t' : Hydratable.Table V K) (bl : List String),
    runScript H .sync ss sc t = .ok (sc', t', bl) →
    t' = t ∧ (H.asyncMode = false → ¬∃ n k e, Stm.hydratable n k e ∈ ss)
  | [], sc, t, sc', t', bl, h => by cases h; simp
  | .const n e :: ss, sc, t, sc', t', bl, h => by
    simp only [runScript] at h
    split at h
    · split at h
      · rename_i hm; cases h; exact ⟨rfl, fun h => by rw [h] at hm; cases hm⟩
      · cases h
    · cases he : (H.ctx .sync).eval sc e with
      | error _ => rw [he] at h; cases h
      | ok v =>
        rw [he] at h
        obtain ⟨h1, h2⟩ := runScript_sync ss _ t sc' t' bl h
        exact ⟨h1, fun hm => by simpa using h2 hm⟩
  | .hydratable n k e :: ss, sc, t, sc', t', bl, h => by
    simp only [runScript, Hydratable.hydratableSrv] at h
    split at h <;> cases h

/-! ## Awaiting and reading -/

theorem ctx_ext (sc : Scope V) (e : Js) :
    Ext ((H.ctx .sync).eval sc e) ((H.ctx .async).eval sc e) := by
  simp only [Host.ctx, probe, SvelteSSR.SCtx.awaited]
  cases H.A.isAsync e with
  | true => exact .inr ⟨_, rfl⟩
  | false => exact Ext.refl _

/-- When every constant has a value, the template is evaluated in the context of the mode. -/
theorem body_nil (m : Api.Mode) : H.body m [] = H.ctx m := by
  have : ∀ sc e, H.reads [] sc e = false := by intro sc e; simp [Host.reads]
  simp only [Host.body, this, Bool.false_eq_true, ite_false]

/-- Whether a synchronous render leaves the script at an `await` expression
    (sec-async-script-steps, async.ssr.sync-independent-step). -/
def Suspends (a : App) (ps : List (String × V)) (w : Nat) : Prop :=
  ∃ sc sc' t bl, rootScope H (H.ctx .sync) a ps w = .ok sc ∧
    runScript H .sync a.script sc [] = .ok (sc', t, bl) ∧ bl ≠ []

theorem rootProps_ext (ps : List (String × V)) : ∀ (ds : List PropDecl) (sc : Scope V),
    Ext (rootProps (H.ctx .sync) ps ds sc) (rootProps (H.ctx .async) ps ds sc)
  | [], _ => Ext.refl _
  | d :: ds, sc => by
    have hu : (H.ctx .sync).isUndefined = (H.ctx .async).isUndefined := rfl
    have hv : (H.ctx .sync).undefined = (H.ctx .async).undefined := rfl
    simp only [rootProps, hu, hv]
    split
    · exact rootProps_ext ps ds _
    · split
      · exact Ext.bind (ctx_ext H sc _) (fun _ => rootProps_ext ps ds _)
      · exact rootProps_ext ps ds _

theorem runScript_ext : ∀ (ss : List Stm) (sc : Scope V) (t : Hydratable.Table V K),
    (∃ sc' t' bl, runScript H .sync ss sc t = .ok (sc', t', bl) ∧ bl ≠ []) ∨
    Ext (runScript H .sync ss sc t) (runScript H .async ss sc t)
  | [], _, _ => .inr (Ext.refl _)
  | .const n e :: ss, sc, t => by
    by_cases ha : H.A.isAsync e = true
    · simp only [runScript, ha, and_self, ite_true]
      split
      · exact .inl ⟨_, _, _, rfl, by simp⟩
      · exact .inr (.inr ⟨_, rfl⟩)
    · simp only [runScript, ha, and_false, reduceCtorEq, ite_false]
      rcases ctx_ext H sc e with h | ⟨m, h⟩
      · rw [h]
        cases (H.ctx .async).eval sc e with
        | error x => exact .inr (Ext.refl _)
        | ok v => exact runScript_ext ss _ t
      · rw [h]; exact .inr (.inr ⟨m, rfl⟩)
  | .hydratable n k e :: ss, sc, t => by
    right
    simp only [runScript, Hydratable.hydratableSrv]
    split <;> exact .inr ⟨_, rfl⟩

/-- **The synchronous and the asynchronous render of the root** (api.render.sync-mode-await): when the
    synchronous one does not leave the script at an `await` expression, they give the same nodes
    and table, or the same exception of user code, unless the synchronous one stops where only an
    asynchronous render can go on: at an `await` expression (`await_invalid`) or at a call of
    `hydratable`. -/
theorem runApp_ext (a : App) (ps : List (String × V)) (w : Nat) (hs : ¬Suspends H a ps w) :
    Ext (runApp H a ps w .sync) (runApp H a ps w .async) := by
  simp only [runApp, true_and, reduceCtorEq, false_and, ite_false]
  split
  · exact .inr ⟨_, rfl⟩
  have h0 : Ext (rootScope H (H.ctx .sync) a ps w) (rootScope H (H.ctx .async) a ps w) := by
    simp only [rootScope]
    exact Ext.bind (rootProps_ext H ps _ _) (fun _ => Ext.refl _)
  cases h1 : rootScope H (H.ctx .sync) a ps w with
  | error x =>
    rcases h0 with h0 | ⟨m, h0⟩
    · rw [h1] at h0; rw [← h0]; exact Ext.refl _
    · rw [h1] at h0; cases h0; exact .inr ⟨m, rfl⟩
  | ok sc =>
    rw [← Ext.ok h0 h1]
    rw [h1] at h0
    have h0' := Ext.ok h0 rfl
    rw [h0']
    show Ext (runScript H .sync a.script sc [] >>= _) (runScript H .async a.script sc [] >>= _)
    rcases runScript_ext H a.script sc [] with ⟨sc', t, bl, h2, h3⟩ | h2
    · exact absurd ⟨sc, sc', t, bl, h1, h2, h3⟩ hs
    · cases h3 : runScript H .sync a.script sc [] with
      | error x =>
        rcases h2 with h2 | ⟨m, h2⟩
        · rw [← h2, h3]; exact Ext.refl _
        · rw [h2] at h3; cases h3; exact .inr ⟨m, rfl⟩
      | ok r =>
        obtain ⟨sc', t, bl⟩ := r
        have hbl : bl = [] := Decidable.byContradiction fun hb => hs ⟨sc, sc', t, bl, h1, h3, hb⟩
        subst hbl
        rw [Ext.ok h2 h3]
        show Ext (ssrTree a.prog (H.body .sync []) H.M H.fuel sc' a.body >>= _)
          (ssrTree a.prog (H.body .async []) H.M H.fuel sc' a.body >>= _)
        rw [body_nil, body_nil]
        exact Ext.bind (ssrTree_ext H.S (H.ctx .sync).eval (H.ctx .async).eval (ctx_ext H) a.prog H.M
          H.fuel _ _) (fun _ => Ext.refl _)

/-! ## RenderComponent -/

/-- Whether RenderComponent throws `invalid_id_prefix` (sec-rendercomponent step 1). -/
def badPrefix (o : Opts V) : Bool := ((o.api H.S).idPrefix.map Api.hasDashDash).getD false

theorem nextRuns_eq (o : Opts V) (w : Nat) :
    nextRuns H o w = if badPrefix H o = true then w else w + 1 := rfl

/-- The result of a render that gave these nodes and the script of the table. -/
def resultOf (o : Opts V) (b h : List (DNode Unit)) (sc : Option (String × String)) :
    Api.RenderResult :=
  { head := (sc.map (·.1)).getD "" ++ String.ofList (serList h),
    body := String.ofList (serList b),
    hashes := match sc with
      | some (_, text) => if o.hash H.S = true then [cspHash H.digest text] else []
      | none => [] }

theorem perform_eq (a : App) (o : Opts V) (w : Nat) (m : Api.Mode) :
    perform H a o w m =
      if badPrefix H o = true then .error (.svelte "invalid_id_prefix")
      else match runApp H a o.propsOf w m with
        | .error (.js v) => .error (.user v)
        | .error (.model c) => .error (.svelte c)
        | .ok (b, h, t) =>
          match m with
          | .sync => .ok (resultOf H o b h none)
          | .async => match (o.hydr H).serialize t with
            | .ok sc => .ok (resultOf H o b h sc)
            | .error code => .error (.svelte code) := by
  unfold perform Api.renderComponent
  by_cases hb : badPrefix H o = true
  · have hb' := hb
    unfold badPrefix at hb'
    simp only [hb, hb', ite_true]
  · have hb' := hb
    unfold badPrefix at hb'
    simp only [hb, hb', Bool.false_eq_true, ite_false]
    cases hr : runApp H a o.propsOf w m with
    | error e =>
      cases e with
      | js v => cases m <;> simp [Api.completion, component, hr, Api.finish]
      | model c =>
        cases m with
        | async => simp [Api.completion, component, hr, Api.finish]
        | sync =>
          by_cases hc : c = "await_invalid"
          · subst hc; simp [Api.completion, component, hr, Api.finish]
          · simp [Api.completion, component, hr, Api.finish, hc]
    | ok r =>
      obtain ⟨b, h, t⟩ := r
      cases m with
      | sync =>
        simp [Api.completion, component, hr, Api.finish, Api.firstThrow, Api.resultOf, resultOf]
      | async =>
        cases hs : (o.hydr H).serialize t with
        | error code => simp [Api.completion, component, hr, Api.finish, hs]
        | ok sc =>
          have h1 : (o.hydr H).hash = cspHash H.digest := rfl
          have h2 : (o.api H.S).cspHash = o.hash H.S := rfl
          cases sc <;>
          simp [Api.completion, component, hr, Api.finish, hs, Api.firstThrow, Api.resultOf, resultOf,
            h1, h2]

/-- What SerializeHydratables gives for a table (sec-serializehydratables): nothing for an empty one,
    and otherwise the `script` element. -/
theorem serialize_ok (o : Opts V) (t : Hydratable.Table V K) (sc : Option (String × String))
    (h : (o.hydr H).serialize t = .ok sc) :
    (t = [] ∧ sc = none) ∨ (t ≠ [] ∧ sc = some
      (String.ofList (serList [Hydratable.scriptElem (L := Unit) H.Z (o.nonce H.S) (o.hash H.S) t]),
        String.ofList (Hydratable.scriptText H.Z t))) := by
  by_cases ht : t = []
  · subst ht
    simp [Opts.hydr, Hydratable.hydrOf, Hydratable.serializeHydratables] at h
    exact .inl ⟨rfl, h.symm⟩
  · right
    refine ⟨ht, ?_⟩
    have h1 : t.isEmpty = false := by cases t <;> simp_all
    simp only [Opts.hydr, Hydratable.hydrOf, Hydratable.serializeHydratables, h1, Bool.false_eq_true,
      ite_false] at h
    split at h
    · rename_i h2; split at h2 <;> simp at h2
    · rename_i el h2
      split at h2
      · simp at h2
      · simp only [Except.ok.injEq, Option.some.injEq] at h2
        subst h2
        simp only [Except.ok.injEq] at h
        exact h.symm
    · cases h

end SvelteSSR.Pkg18SsrHydration01
