/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the options of a `select` and its value in every run.

  * `run_inv`: a property of pages that the steps keep.
  * `options_exact`: in every run the option elements have the values, texts and attributes that the template gives them
    (html.option.value, html.option.implicit-value).
  * `Matched`: the selection follows the value, or a match is due; `flush_matched`, `micro_matched`, `quiet_matched`.
  * `known_carry`, `get_carry`: the attributes after an update.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store)
open SvelteRender.Pkg11Bindings06

variable {V : Type}

/-- The facts about JavaScript values that the proofs use: null is falsy, is not a String and is not undefined; undefined is one
    value, and it is nullish. -/
structure Laws (S : SelOps V) : Prop where
  null_bool : S.J.toBool S.J.null = false
  null_str : ∀ s, S.J.null ≠ S.J.str s
  null_undef : S.isUndef S.J.null = false
  null_nullish : S.J.nullish S.J.null = true
  undef_one : ∀ a b, S.isUndef a = true → S.isUndef b = true → a = b
  undef_nullish : ∀ v, S.isUndef v = true → S.J.nullish v = true

/-! ## Attributes -/

theorem get_append (n : String) (a b : List (String × V)) : get n (a ++ b) = (get n b).or (get n a) := by
  unfold get; rw [List.reverse_append, List.find?_append]
  cases b.reverse.find? (fun p => p.1 = n) <;> rfl

theorem get_mem {n : String} {l : List (String × V)} {v : V} (h : get n l = some v) : (n, v) ∈ l := by
  unfold get at h
  cases hf : l.reverse.find? (fun p => p.1 = n) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    have h1 : p.1 = n := by simpa using List.find?_some hf
    have h2 : p.2 = v := Option.some.inj h
    rw [← h1, ← h2]; exact List.mem_reverse.mp (List.mem_of_find?_eq_some hf)

theorem get_none {n : String} {l : List (String × V)} : get n l = none ↔ ∀ p ∈ l, p.1 ≠ n := by
  unfold get; rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

/-- An attribute that the update gives has its new value; one that it does not give any more is null (sec-applyspreadattributes
    step 3). -/
theorem get_carry (J : JsOps V) (n : String) (prev next : List (String × V)) :
    get n (carry J prev next) = (get n next).or ((get n prev).map (fun _ => J.null)) := by
  unfold carry; rw [get_append]
  cases hn : get n next with
  | some v => rfl
  | none =>
    simp only [Option.none_or]
    cases hp : get n prev with
    | none =>
      refine get_none.mpr (fun p hp' => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      exact get_none.mp hp q (List.mem_filter.mp hq).1
    | some w =>
      have h1 : (n, J.null) ∈ (prev.filter (fun p => (get p.1 next).isNone)).map (fun p => (p.1, J.null)) :=
        List.mem_map.mpr ⟨(n, w), List.mem_filter.mpr ⟨get_mem hp, by simp [hn]⟩, rfl⟩
      cases hg : get n ((prev.filter (fun p => (get p.1 next).isNone)).map (fun p => (p.1, J.null))) with
      | none => exact absurd rfl (get_none.mp hg _ h1)
      | some x =>
        obtain ⟨q, _, h2⟩ := List.mem_map.mp (get_mem hg)
        rw [← (Prod.mk.inj h2).2]; rfl

/-! ## Options -/

theorem fix_of_core {o o' : Opt V} (h : o.core = o'.core) : fix o = fix o' := by
  show fix o.core = fix o'.core; rw [h]

theorem fix_ov (J : JsOps V) (o : Opt V) : (fix o).ov J = o.ov J := rfl

theorem map_of_fix {α : Type} (f : Opt V → α) (hf : ∀ o, f (fix o) = f o) {l l' : List (Opt V)} (h : l.map fix = l'.map fix) :
    l.map f = l'.map f := by
  have : ∀ l : List (Opt V), l.map f = (l.map fix).map f := by
    intro l; rw [List.map_map]; exact List.map_congr_left (fun o _ => (hf o).symm)
  rw [this l, this l', h]

theorem ov_map_of_fix (J : JsOps V) {l l' : List (Opt V)} (h : l.map fix = l'.map fix) : l.map (·.ov J) = l'.map (·.ov J) :=
  map_of_fix _ (fun _ => rfl) h

theorem fix_map_of_core {l l' : List (Opt V)} (h : l.map Opt.core = l'.map Opt.core) : l.map fix = l'.map fix :=
  map_of_core fix (fun _ => rfl) h

theorem applyDefault_fix (S : SelOps V) (m s pr : Bool) (d : V) (os : List (Opt V)) :
    (applyDefault S m s pr d os).map fix = os.map fix := applyDefault_map fix (fun _ => rfl) (fun _ _ => rfl) S m s pr d os

theorem withDflt_fix (S : SelOps V) (m s pr : Bool) (l : List (String × V)) (os : List (Opt V)) :
    (withDflt S m s pr l os).map fix = os.map fix := by
  unfold withDflt; split
  · exact applyDefault_fix S m s pr _ os
  · rfl

theorem withValue_core (S : SelOps V) (m mt : Bool) (v : Option V) (os : List (Opt V)) :
    (withValue S m mt v os).1.map Opt.core = os.map Opt.core := by
  unfold withValue; split
  · exact selectOptions_core S m _ mt os
  · rfl

section
variable [DecidableEq V]

theorem render_fix (J : JsOps V) (old : List (Opt V)) (ts : List (V × OptT V)) :
    (render J old ts).map fix = ts.map (fun kt => fix (mkOpt J kt.1 kt.2)) := by
  unfold render; rw [List.map_map]
  refine List.map_congr_left (fun kt _ => ?_)
  simp only [Function.comp_apply]
  split <;> rfl

theorem arrive_map {α : Type} (f : Opt V → α) (hf : ∀ o : Opt V, f o.off = f o) (m : Bool) (old os : List (Opt V)) :
    (arrive m old os).map f = os.map f := by
  unfold arrive; split
  · rw [List.map_map]
    refine List.map_congr_left (fun o _ => ?_)
    simp only [Function.comp_apply]; split
    · exact hf o
    · rfl
  · rfl

theorem arrive_multiple (old os : List (Opt V)) : arrive true old os = os := by unfold arrive; simp

/-- Without a new option nothing arrives. -/
theorem arrive_same (m : Bool) {old os : List (Opt V)} (h : ∀ o ∈ os, o.key ∈ old.map (·.key)) : arrive m old os = os := by
  unfold arrive
  rw [ite_eq_right]
  rw [Bool.and_eq_true, not_and]; intro _ ha
  obtain ⟨o, h1, h2⟩ := List.any_eq_true.mp ha
  rw [Bool.and_eq_true] at h2
  obtain ⟨x, h3, h4⟩ := List.mem_map.mp (h o h1)
  have : old.any (fun x => decide (x.key = o.key)) = true := List.any_eq_true.mpr ⟨x, h3, by simp [h4]⟩
  rw [this] at h2; simp at h2

theorem render_arrive (J : JsOps V) (m : Bool) {old : List (Opt V)} {ts : List (V × OptT V)} (h : moved old ts = false) :
    arrive m old (render J old ts) = render J old ts := by
  refine arrive_same m (fun o ho => ?_)
  have h1 : old.map (·.key) = ts.map (·.1) := by unfold moved at h; simpa using h
  have h2 := congrArg (List.map (·.key)) (render_fix J old ts)
  rw [List.map_map, List.map_map] at h2
  have h3 : (render J old ts).map (·.key) = ts.map (·.1) := h2
  rw [h1, ← h3]; exact List.mem_map_of_mem ho

theorem listed_core (S : SelOps V) (T : SelT V) (σ : Store V) (m : Bool) (s : SelSt V) :
    (listed S T σ m s).map Opt.core = (render S.J s.opts (T.opts σ)).map Opt.core := by
  unfold listed; dsimp only; split
  · exact (askReset_core _ _ _).trans (arrive_map Opt.core (fun _ => rfl) _ _ _)
  · rfl

theorem listed_fix (S : SelOps V) (T : SelT V) (σ : Store V) (m : Bool) (s : SelSt V) :
    (listed S T σ m s).map fix = (T.opts σ).map (fun kt => fix (mkOpt S.J kt.1 kt.2)) := by
  rw [fix_map_of_core (listed_core S T σ m s), render_fix]

theorem defaulted_fix (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (String × V)) (s : SelSt V) :
    (defaulted S T σ l s).map fix = (T.opts σ).map (fun kt => fix (mkOpt S.J kt.1 kt.2)) := by
  unfold defaulted; dsimp only; split
  · exact listed_fix S T σ _ s
  · rw [withDflt_fix, listed_fix]

theorem updateSel_opts_core (S : SelOps V) (T : SelT V) (σ : Store V) (s : SelSt V) :
    (updateSel S T σ s).1.opts.map Opt.core = (defaulted S T σ (carry S.J s.attrs (T.attrsOf S.J σ)) s).map Opt.core := by
  unfold updateSel; dsimp only; split
  · exact withValue_core S _ _ _ _
  · rfl

omit [DecidableEq V] in
theorem observe_fix (S : SelOps V) (T : SelT V) (s : SelSt V) : (observe S T s).1.opts.map fix = s.opts.map fix := by
  unfold observe; split
  · show List.map fix (withValue _ _ _ _ _).1 = _
    rw [fix_map_of_core (withValue_core S _ _ _ _), withDflt_fix]
  · rfl

/-! ## Runs -/

/-- A property of the page after the mount that every step keeps holds after every run. -/
theorem run_inv {S : SelOps V} {T : SelT V} (P : Pg V → Prop) (hu : ∀ p σ, P p → P { p with vars := σ })
    (hp : ∀ p ks, P p → P (step S T p (.pick ks))) (hr : ∀ p, P p → P (step S T p .reset))
    (hf : ∀ p, P p → P (flush S T p)) (hm : ∀ p, P p → P (micro S T p)) (l : List (Step V)) :
    ∀ p, P p → P (run S T p l) := by
  induction l with
  | nil => exact fun p h => h
  | cons x l ih =>
    intro p h
    refine ih _ ?_
    cases x with
    | assign b v => exact hu p _ h
    | pick ks => exact hp p ks h
    | reset => exact hr p h
    | flush => exact hf p h
    | tick => exact hm _ (hf _ (hm p h))

/-- The page after the mount in the state `σ` and the steps `l`. -/
def after (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) : Pg V := run S T (mount S T σ) l

theorem mountSel_core (S : SelOps V) (T : SelT V) (σ : Store V) : (mountSel S T σ).1.opts.map fix =
    (T.opts σ).map (fun kt => fix (mkOpt S.J kt.1 kt.2)) := by
  unfold mountSel; dsimp only
  rw [fix_map_of_core (withValue_core S _ _ _ _), withDflt_fix, fix_map_of_core (askReset_core _ _ _), List.map_map]; rfl

/-- **The options of every page are those of the template** in the state of the last update, apart from what the selection and the
    default value change. -/
theorem options_exact (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) :
    (after S T σ l).st.opts.map fix = (T.opts (after S T σ l).seen).map (fun kt => fix (mkOpt S.J kt.1 kt.2)) := by
  refine run_inv (fun p => p.st.opts.map fix = (T.opts p.seen).map (fun kt => fix (mkOpt S.J kt.1 kt.2)))
    (fun _ _ h => h) (fun p ks h => ?_) (fun p h => ?_) (fun p _ => ?_) (fun p h => ?_) l _ (mountSel_core S T σ)
  · exact (fix_map_of_core (pick_core _ _ _)).trans h
  · exact (fix_map_of_core (resetOpts_core _ _ _)).trans h
  · exact (fix_map_of_core (updateSel_opts_core S T _ _)).trans (defaulted_fix S T _ _ _)
  · exact (observe_fix S T p.st).trans h

theorem run_append (S : SelOps V) (T : SelT V) (p : Pg V) (l l' : List (Step V)) : run S T p (l ++ l') = run S T (run S T p l) l' :=
  List.foldl_append

/-- After a flush or a tick the page shows the current state. -/
theorem seen_flush (S : SelOps V) (T : SelT V) (p : Pg V) : (flush S T p).seen = (flush S T p).vars := rfl
theorem seen_tick (S : SelOps V) (T : SelT V) (p : Pg V) : (tick S T p).seen = (tick S T p).vars ∧ (tick S T p).vars = p.vars :=
  ⟨rfl, rfl⟩

/-- The keys and the option values of the page. -/
theorem seen_ov (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) :
    (after S T σ l).st.opts.map (·.key) = (T.opts (after S T σ l).seen).map (·.1) ∧
    (after S T σ l).st.opts.map (·.ov S.J) = (T.opts (after S T σ l).seen).map (fun kt => optVal S.J kt.2) := by
  have h := options_exact S T σ l
  constructor
  · have := congrArg (List.map (·.key)) h
    rw [List.map_map, List.map_map] at this; exact this
  · have := congrArg (List.map (·.ov S.J)) h
    rw [List.map_map, List.map_map] at this; exact this

/-! ## The attributes of a page -/

/-- The invariant of the attributes: whether the element has `multiple` is what they say, and the value that the runtime
    remembers for a change of the options is the value that they have, or there is none while no value counts. -/
structure Attrs (S : SelOps V) (T : SelT V) (s : SelSt V) : Prop where
  mult : s.mult = multOf S.J s.attrs
  cur : T.live = true → s.cur = none ∧ known S s.attrs = none ∨ s.cur.isSome ∧ s.cur = get "value" s.attrs
  dead : T.live = false → s.cur = none

omit [DecidableEq V] in
theorem known_some {S : SelOps V} {l : List (String × V)} {v : V} (h : known S l = some v) :
    get "value" l = some v ∧ S.isUndef v = false := by
  unfold known at h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨h1, by simpa using h2⟩

omit [DecidableEq V] in
theorem known_of_get {S : SelOps V} {l : List (String × V)} {v : V} (h : get "value" l = some v) (hu : S.isUndef v = false) :
    known S l = some v := by
  unfold known; rw [h]; simp [Option.filter, hu]

omit [DecidableEq V] in
theorem known_none {S : SelOps V} {l : List (String × V)} (h : known S l = none) :
    get "value" l = none ∨ ∃ v, get "value" l = some v ∧ S.isUndef v = true := by
  cases hg : get "value" l with
  | none => exact .inl rfl
  | some v =>
    refine .inr ⟨v, rfl, ?_⟩
    cases hu : S.isUndef v with
    | true => rfl
    | false => rw [known_of_get hg hu] at h; cases h

theorem mount_attrs (S : SelOps V) (T : SelT V) (σ : Store V) : Attrs S T (mountSel S T σ).1 := by
  refine ⟨rfl, fun hl => ?_, fun hl => ?_⟩
  case refine_2 => unfold mountSel; dsimp only; rw [ite_eq_right (by simp [hl])]
  unfold mountSel; dsimp only; rw [ite_eq_left hl]
  cases hk : known S (T.attrsOf S.J σ) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some v => exact .inr ⟨rfl, (known_some hk).1.symm⟩

omit [DecidableEq V] in
theorem get_carry_isSome (J : JsOps V) (n : String) {prev next : List (String × V)} (h : (get n prev).isSome) :
    (get n (carry J prev next)).isSome := by
  rw [get_carry]; cases get n next with
  | some _ => rfl
  | none => obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h; rw [hv]; rfl

theorem applies_isSome {S : SelOps V} {T : SelT V} {prev next : List (String × V)}
    (h : applies S T prev (carry S.J prev next) = true) : (get "value" (carry S.J prev next)).isSome := by
  unfold applies at h
  cases hk : known S (carry S.J prev next) with
  | some v => rw [(known_some hk).1]; rfl
  | none =>
    rw [hk] at h
    cases ho : known S prev with
    | none => rw [ho] at h; simp at h
    | some v => exact get_carry_isSome _ _ (by rw [(known_some ho).1]; rfl)

theorem not_applies {S : SelOps V} {T : SelT V} {old new : List (String × V)} (h : applies S T old new = false) :
    known S new = known S old := by
  unfold applies at h; rw [Bool.or_eq_false_iff] at h; simpa using h.1

theorem update_attrs {S : SelOps V} (L : Laws S) (T : SelT V) (σ : Store V) {s : SelSt V} (h : Attrs S T s) :
    Attrs S T (updateSel S T σ s).1 := by
  refine ⟨rfl, fun hl => ?_, fun hl => ?_⟩
  case refine_2 => unfold updateSel; dsimp only; rw [ite_eq_right (by simp [hl])]; exact h.dead hl
  unfold updateSel; dsimp only
  generalize hn : carry S.J s.attrs (T.attrsOf S.J σ) = l
  cases ha : applies S T s.attrs l with
  | true =>
    rw [ite_eq_left (by simp [hl])]
    right; refine ⟨?_, rfl⟩
    subst hn; exact applies_isSome ha
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    have hk := not_applies ha
    rcases h.cur hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, by rw [hk, h2]⟩
    · refine .inr ⟨h1, ?_⟩
      rw [h2]
      cases hg : get "value" s.attrs with
      | none => rw [h2, hg] at h1; cases h1
      | some v =>
        cases hu : S.isUndef v with
        | false => rw [known_of_get hg hu] at hk; exact (known_some hk).1.symm
        | true =>
          have h3 : known S s.attrs = none := by unfold known; rw [hg]; simp [Option.filter, hu]
          rw [h3] at hk
          have h4 : (get "value" l).isSome := by subst hn; exact get_carry_isSome _ _ (by rw [hg]; rfl)
          rcases known_none hk with h5 | ⟨w, h5, h6⟩
          · rw [h5] at h4; cases h4
          · rw [h5, L.undef_one v w hu h6]

omit [DecidableEq V] in
theorem observe_frame (S : SelOps V) (T : SelT V) (s : SelSt V) : (observe S T s).1.attrs = s.attrs ∧
    (observe S T s).1.mult = s.mult ∧ (observe S T s).1.cur = s.cur ∧ (observe S T s).1.pend = false := by
  unfold observe; split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i h; exact ⟨rfl, rfl, rfl, by simpa using h⟩

theorem attrs_after {S : SelOps V} (L : Laws S) (T : SelT V) (σ : Store V) (l : List (Step V)) : Attrs S T (after S T σ l).st := by
  refine run_inv (fun p => Attrs S T p.st) (fun _ _ h => h) (fun p ks h => ⟨h.mult, h.cur, h.dead⟩) (fun p h => ⟨h.mult, h.cur, h.dead⟩)
    (fun p h => update_attrs L T _ h) (fun p h => ?_) l _ (mount_attrs S T σ)
  obtain ⟨h1, h2, h3, _⟩ := observe_frame S T p.st
  exact ⟨by show (observe S T p.st).1.mult = multOf _ (observe S T p.st).1.attrs; rw [h1, h2]; exact h.mult,
    fun hl => by show (observe S T p.st).1.cur = _ ∧ known S (observe S T p.st).1.attrs = _ ∨ (observe S T p.st).1.cur.isSome ∧
                   (observe S T p.st).1.cur = get _ (observe S T p.st).1.attrs
                 rw [h1, h3]; exact h.cur hl,
    fun hl => h3.trans (h.dead hl)⟩

/-- The attributes of the page are those of the template in the state of the last update, and null for those that it does not have
    any more. -/
theorem attrs_seen (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) :
    ∃ prev, (after S T σ l).st.attrs = carry S.J prev (T.attrsOf S.J (after S T σ l).seen) := by
  refine run_inv (fun p => ∃ prev, p.st.attrs = carry S.J prev (T.attrsOf S.J p.seen)) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun p _ => ⟨p.st.attrs, rfl⟩) (fun p h => ?_) l _ ⟨[], rfl⟩
  show ∃ prev, (observe S T p.st).1.attrs = _
  rw [(observe_frame S T p.st).1]; exact h

/-- The value of an attribute that the template has in the current state. -/
theorem attr_seen (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (Step V)) {n : String} {v : V}
    (h : get n (T.attrsOf S.J (after S T σ l).seen) = some v) : get n (after S T σ l).st.attrs = some v := by
  obtain ⟨prev, h1⟩ := attrs_seen S T σ l
  rw [h1, get_carry, h]; rfl

/-! ## The selection follows the value -/

/-- The selection follows the value that the runtime remembers, or a match is due. -/
def Matched (S : SelOps V) (s : SelSt V) : Prop :=
  ∀ v, s.cur = some v → Settable S s.mult v → s.pend = true ∨ s.opts.map (·.sel) = wanted S s.mult v s.opts

omit [DecidableEq V] in
theorem withDflt_sel (S : SelOps V) (m s : Bool) (l : List (String × V)) (os : List (Opt V)) :
    (withDflt S m s true l os).map (·.sel) = os.map (·.sel) := by
  unfold withDflt; split
  · exact applyDefault_sel S m s _ os
  · rfl

theorem defaulted_sel (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (String × V)) (s : SelSt V) :
    (defaulted S T σ l s).map (·.sel) = (listed S T σ (multOf S.J l) s).map (·.sel) := by
  unfold defaulted; dsimp only; split
  · rfl
  · exact withDflt_sel S _ _ _ _

/-- Each option of the template has a key of its own in each state. -/
def Keyed (T : SelT V) : Prop := ∀ σ, ((T.opts σ).map (·.1)).Nodup

/-- An update that adds, removes and moves no option keeps the selectedness, the `selected` attribute and the dirtiness at each
    position. -/
theorem render_marks (J : JsOps V) {ts : List (V × OptT V)} {os : List (Opt V)} (hm : moved os ts = false)
    (hk : (ts.map (·.1)).Nodup) :
    (render J os ts).map (fun o => (o.sel, o.dflt, o.dirty)) = os.map (fun o => (o.sel, o.dflt, o.dirty)) := by
  have hl : os.length = ts.length := by
    have : os.map (·.key) = ts.map (·.1) := by unfold moved at hm; simpa using hm
    simpa using congrArg List.length this
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  unfold render
  rw [List.getElem?_map]
  cases hj : ts[j]? with
  | none =>
    have : os[j]? = none := by rw [List.getElem?_eq_none_iff] at hj ⊢; omega
    rw [this]; rfl
  | some kt =>
    obtain ⟨o, h1, _, h3⟩ := find_pos hm hk hj
    rw [h1]; simp only [Option.map_some, h3]

theorem render_kept (J : JsOps V) {ts : List (V × OptT V)} {os : List (Opt V)} (hm : moved os ts = false)
    (hk : (ts.map (·.1)).Nodup) : (render J os ts).map (·.sel) = os.map (·.sel) := by
  have := congrArg (List.map (·.1)) (render_marks J hm hk)
  rw [List.map_map, List.map_map] at this; exact this

theorem moved_of_changed {J : JsOps V} {old : List (Opt V)} {ts : List (V × OptT V)} (h : changed J old (render J old ts) = false) :
    moved old ts = false ∧ old.map (·.ov J) = (render J old ts).map (·.ov J) := by
  unfold changed at h
  rw [Bool.or_eq_false_iff] at h
  have h1 : old.map (·.key) = (render J old ts).map (·.key) := by simpa using h.1
  have h2 : (render J old ts).map (·.key) = ts.map (·.1) := by
    have := congrArg (List.map (·.key)) (render_fix J old ts)
    rw [List.map_map, List.map_map] at this; exact this
  exact ⟨by unfold moved; rw [h1, h2]; simp, by simpa using h.2⟩

/-- The selection after an update of the options that changes none of them and not the `multiple` attribute. -/
theorem defaulted_kept (S : SelOps V) {T : SelT V} (hk : Keyed T) (σ : Store V) (l : List (String × V)) (s : SelSt V)
    (hm : multOf S.J l = s.mult) (hc : moved s.opts (T.opts σ) = false) :
    (defaulted S T σ l s).map (·.sel) = s.opts.map (·.sel) := by
  rw [defaulted_sel]
  unfold listed; dsimp only
  rw [hc, hm, ite_eq_right (by simp)]
  exact render_kept S.J hc (hk σ)

theorem defaulted_ov (S : SelOps V) (T : SelT V) (σ : Store V) (l : List (String × V)) (s : SelSt V) :
    (defaulted S T σ l s).map (·.ov S.J) = (render S.J s.opts (T.opts σ)).map (·.ov S.J) :=
  ov_map_of_fix S.J (by rw [defaulted_fix, render_fix])

/-- **An update applies the value** (html.select.value-update, html.select.spread): in any state of the page, if the value has changed
    or an attribute of an element with a spread attribute has, the selection matches the new value `v` at once. -/
theorem update_applies (S : SelOps V) (T : SelT V) (σ : Store V) (s : SelSt V)
    (ha : applies S T s.attrs (carry S.J s.attrs (T.attrsOf S.J σ)) = true) :
    ∃ v, get "value" (carry S.J s.attrs (T.attrsOf S.J σ)) = some v ∧
      (T.live = true → (updateSel S T σ s).1.cur = some v) ∧
      (Settable S (updateSel S T σ s).1.mult v →
        (updateSel S T σ s).1.opts.map (·.sel) = wanted S (updateSel S T σ s).1.mult v (updateSel S T σ s).1.opts) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (applies_isSome ha)
  refine ⟨v, hv, fun hl => ?_, fun hs => ?_⟩
  · unfold updateSel; dsimp only; rw [ha, hl]; exact hv
  · have h1 : (updateSel S T σ s).1.opts = (selectOptions S (updateSel S T σ s).1.mult v false
        (defaulted S T σ (carry S.J s.attrs (T.attrsOf S.J σ)) s)).1 := by
      unfold updateSel withValue; dsimp only; rw [ite_eq_left ha, hv]
    rw [h1, selectOptions_sel S _ v false _ hs (fun _ => .inl rfl)]
    exact wanted_ov S _ v (map_of_core _ (fun _ => rfl) (selectOptions_core S _ v false _)).symm

theorem update_pend (S : SelOps V) (T : SelT V) (σ : Store V) (s : SelSt V) :
    (updateSel S T σ s).1.pend = (s.pend || changed S.J s.opts (render S.J s.opts (T.opts σ))) := rfl

/-- An update keeps `Matched`: it applies the value, or a match is due, or nothing has changed that the selection depends on. -/
theorem update_matched (S : SelOps V) {T : SelT V} (hk : Keyed T) (hl : T.live = true) (σ : Store V) (s : SelSt V)
    (h : applies S T s.attrs (carry S.J s.attrs (T.attrsOf S.J σ)) = true ∨
      changed S.J s.opts (render S.J s.opts (T.opts σ)) = true ∨
      (Matched S s ∧ multOf S.J (carry S.J s.attrs (T.attrsOf S.J σ)) = s.mult)) : Matched S (updateSel S T σ s).1 := by
  intro v hv hs
  cases ha : applies S T s.attrs (carry S.J s.attrs (T.attrsOf S.J σ)) with
  | true =>
    obtain ⟨w, _, h2, h3⟩ := update_applies S T σ s ha
    rw [h2 hl] at hv; cases hv
    exact .inr (h3 hs)
  | false =>
    cases hc : changed S.J s.opts (render S.J s.opts (T.opts σ)) with
    | true => left; rw [update_pend, hc, Bool.or_true]
    | false =>
      rcases h with h | h | ⟨h1, h2⟩
      · rw [ha] at h; cases h
      · rw [hc] at h; cases h
      · obtain ⟨h3, h4⟩ := moved_of_changed hc
        have hcur : (updateSel S T σ s).1.cur = s.cur := by unfold updateSel; dsimp only; rw [ha]; simp
        have hopt : (updateSel S T σ s).1.opts = defaulted S T σ (carry S.J s.attrs (T.attrsOf S.J σ)) s := by
          unfold updateSel; dsimp only; rw [ha]; rfl
        have hmul : (updateSel S T σ s).1.mult = s.mult := h2
        rw [hcur] at hv
        rw [hmul] at hs
        rcases h1 v hv hs with h5 | h5
        · left; rw [update_pend, h5, Bool.true_or]
        · right
          rw [hopt, hmul, defaulted_kept S hk σ _ s h2 h3, h5]
          exact wanted_ov S _ v (by rw [defaulted_ov]; exact h4)

omit [DecidableEq V] in
/-- After the microtask nothing is due, and the selection follows the value. -/
theorem observe_matched (S : SelOps V) (T : SelT V) {s : SelSt V} (h : Matched S s) :
    Matched S (observe S T s).1 ∧ ∀ v, s.cur = some v → Settable S s.mult v →
      (observe S T s).1.opts.map (·.sel) = wanted S s.mult v (observe S T s).1.opts := by
  have key : ∀ v, s.cur = some v → Settable S s.mult v →
      (observe S T s).1.opts.map (·.sel) = wanted S s.mult v (observe S T s).1.opts := by
    intro v hv hs
    unfold observe
    split
    · dsimp only; unfold withValue; rw [hv]; dsimp only
      rw [selectOptions_sel S _ v false _ hs (fun _ => .inl rfl)]
      exact wanted_ov S _ v (map_of_core _ (fun _ => rfl) (selectOptions_core S _ v false _)).symm
    · rename_i hp
      rcases h v hv hs with h1 | h1
      · exact absurd h1 hp
      · exact h1
  refine ⟨fun v hv hs => .inr ?_, key⟩
  obtain ⟨_, h2, h3, _⟩ := observe_frame S T s
  rw [h2] at hs ⊢
  exact key v (by rw [← h3]; exact hv) hs

theorem mount_matched (S : SelOps V) (T : SelT V) (σ : Store V) (v : V) (hv : known S (T.attrsOf S.J σ) = some v)
    (hs : Settable S (mountSel S T σ).1.mult v) :
    (mountSel S T σ).1.opts.map (·.sel) = wanted S (mountSel S T σ).1.mult v (mountSel S T σ).1.opts := by
  have hs' : Settable S (multOf S.J (T.attrsOf S.J σ)) v := hs
  unfold mountSel withValue; dsimp only; rw [hv]; dsimp only
  rw [selectOptions_sel S _ v true _ hs' (fun _ => .inr (known_some hv).2)]
  exact wanted_ov S _ v (map_of_core _ (fun _ => rfl) (selectOptions_core S _ v true _)).symm

/-- `micro` changes nothing that an update compares. -/
theorem changed_observe (S : SelOps V) (T : SelT V) (s : SelSt V) (ts : List (V × OptT V)) :
    changed S.J (observe S T s).1.opts (render S.J (observe S T s).1.opts ts) = changed S.J s.opts (render S.J s.opts ts) := by
  have h := observe_fix S T s
  have h1 : (render S.J (observe S T s).1.opts ts).map fix = (render S.J s.opts ts).map fix := by rw [render_fix, render_fix]
  unfold changed
  rw [map_of_fix (·.key) (fun _ => rfl) h, map_of_fix (·.key) (fun _ => rfl) h1, ov_map_of_fix S.J h, ov_map_of_fix S.J h1]

/-- **The selection after a tick** (html.select.value-update, html.select.multiple-value): let the value of a `select` be given by an
    expression or a spread attribute, and let the tick update its value, an attribute next to a spread attribute, or its options
    (options added, removed, moved or given another value). Then after the tick exactly the options are selected that match the
    current value `v` (`wanted`), whatever the user has selected before; for `multiple`, if `v` is an array. -/
theorem tick_matches {S : SelOps V} {T : SelT V} (hk : Keyed T) (hl : T.live = true) (σ : Store V) (l : List (Step V))
    (hc : applies S T (after S T σ l).st.attrs (carry S.J (after S T σ l).st.attrs (T.attrsOf S.J (after S T σ l).vars)) = true ∨
      changed S.J (after S T σ l).st.opts (render S.J (after S T σ l).st.opts (T.opts (after S T σ l).vars)) = true) :
    let p := after S T σ (l ++ [.tick])
    ∀ v, p.st.cur = some v → Settable S p.st.mult v → p.st.opts.map (·.sel) = wanted S p.st.mult v p.st.opts := by
  intro p v hv hs
  have hp : p = micro S T (flush S T (micro S T (after S T σ l))) := by
    show run S T _ (l ++ [.tick]) = _; rw [run_append]; rfl
  obtain ⟨f1, _⟩ := observe_frame S T (after S T σ l).st
  have h1 : Matched S (flush S T (micro S T (after S T σ l))).st := by
    refine update_matched S hk hl _ _ ?_
    rcases hc with hc | hc
    · left
      show applies S T (observe S T (after S T σ l).st).1.attrs (carry S.J (observe S T (after S T σ l).st).1.attrs _) = true
      rw [f1]; exact hc
    · right; left; rw [← hc]; exact changed_observe S T _ _
  obtain ⟨_, g2, g3, _⟩ := observe_frame S T (flush S T (micro S T (after S T σ l))).st
  rw [hp] at hv hs ⊢
  have g2' : (micro S T (flush S T (micro S T (after S T σ l)))).st.mult = (flush S T (micro S T (after S T σ l))).st.mult := g2
  rw [g2'] at hs ⊢
  exact (observe_matched S T h1).2 v (by rw [← hv]; exact g3.symm) hs

/-- What the runtime remembers for a `select` whose value counts in the current state of the template. -/
theorem cur_seen {S : SelOps V} (L : Laws S) {T : SelT V} (hl : T.live = true) (σ : Store V) (l : List (Step V)) {v : V}
    (hv : get "value" (T.attrsOf S.J (after S T σ l).seen) = some v) (hu : S.isUndef v = false) :
    (after S T σ l).st.cur = some v := by
  have h1 := attr_seen S T σ l hv
  rcases (attrs_after L T σ l).cur hl with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [known_of_get h1 hu] at h2; cases h2
  · rw [h2, h1]

/-- A step of a program: the user neither chooses in the element nor resets its form. -/
def Step.quiet : Step V → Bool
  | .pick _ => false
  | .reset => false
  | _ => true

theorem mult_carry {S : SelOps V} (L : Laws S) {prev next : List (String × V)} {m : Bool} (h : multOf S.J next = m) : multOf S.J (carry S.J prev next) = m := by
  unfold multOf at h ⊢
  rw [get_carry]
  cases hn : get "multiple" next with
  | some v => rw [hn] at h; exact h
  | none =>
    rw [hn] at h
    cases hg : get "multiple" prev with
    | none => exact h
    | some w => rw [← h]; simp [L.null_bool, L.null_str]

/-- **The selection follows the value in every run without a choice of the user** (html.select.value, html.select.value-update,
    html.select.multiple-value, html.select.spread): let the value be given by an expression or a spread attribute, and
    the `multiple` attribute be the same in every state. After the mount and any assignments, flushes and ticks, once a tick has
    run, the options that match the value `v` of the template in the current state are the ones selected; for `multiple` if `v`
    is an array. -/
theorem value_always {S : SelOps V} (L : Laws S) {T : SelT V} (hk : Keyed T) (hl : T.live = true) {m : Bool}
    (hm : ∀ σ, multOf S.J (T.attrsOf S.J σ) = m) (σ : Store V) (l : List (Step V)) (hq : l.all Step.quiet = true) (v : V) :
    let p := after S T σ (l ++ [.tick])
    get "value" (T.attrsOf S.J p.vars) = some v → S.isUndef v = false → Settable S m v →
      p.st.opts.map (·.sel) = wanted S m v p.st.opts := by
  intro p hv hu hs
  have hinv : ∀ (l : List (Step V)), l.all Step.quiet = true → ∀ p, Matched S p.st ∧ p.st.mult = m ∧ p.st.mult = multOf S.J p.st.attrs →
      Matched S (run S T p l).st ∧ (run S T p l).st.mult = m ∧ (run S T p l).st.mult = multOf S.J (run S T p l).st.attrs := by
    have hf : ∀ p : Pg V, Matched S p.st ∧ p.st.mult = m ∧ p.st.mult = multOf S.J p.st.attrs →
        Matched S (flush S T p).st ∧ (flush S T p).st.mult = m ∧ (flush S T p).st.mult = multOf S.J (flush S T p).st.attrs := by
      intro p ⟨h1, h2, h3⟩
      have h4 : multOf S.J (carry S.J p.st.attrs (T.attrsOf S.J p.vars)) = m := mult_carry L (hm _)
      exact ⟨update_matched S hk hl _ _ (.inr (.inr ⟨h1, by rw [h4, h2]⟩)), h4, rfl⟩
    have hmi : ∀ p : Pg V, Matched S p.st ∧ p.st.mult = m ∧ p.st.mult = multOf S.J p.st.attrs →
        Matched S (micro S T p).st ∧ (micro S T p).st.mult = m ∧ (micro S T p).st.mult = multOf S.J (micro S T p).st.attrs := by
      intro p ⟨h1, h2, h3⟩
      obtain ⟨g1, g2, _⟩ := observe_frame S T p.st
      refine ⟨(observe_matched S T h1).1, g2.trans h2, ?_⟩
      show (observe S T p.st).1.mult = multOf S.J (observe S T p.st).1.attrs
      rw [g1, g2]; exact h3
    intro l
    induction l with
    | nil => intro _ p h; exact h
    | cons x l ih =>
      intro hq p h
      rw [List.all_cons, Bool.and_eq_true] at hq
      refine ih hq.2 _ ?_
      cases x with
      | assign b w => exact h
      | pick ks => exact absurd hq.1 (by simp [Step.quiet])
      | reset => exact absurd hq.1 (by simp [Step.quiet])
      | flush => exact hf p h
      | tick => exact hmi _ (hf _ (hmi p h))
  have h0 : Matched S (mount S T σ).st := by
    intro w hw hs'
    right
    have hw' : (if T.live = true then known S (T.attrsOf S.J σ) else none) = some w := hw
    rw [ite_eq_left hl] at hw'
    exact mount_matched S T σ w hw' hs'
  obtain ⟨h1, h2, _⟩ := hinv (l ++ [.tick]) (by simp [hq, Step.quiet]) (mount S T σ) ⟨h0, hm σ, rfl⟩
  have hcur : p.st.cur = some v := cur_seen L hl σ (l ++ [.tick]) (by
    have : p.seen = p.vars := by show (run S T _ _).seen = (run S T _ _).vars; rw [run_append]; rfl
    show get "value" (T.attrsOf S.J p.seen) = some v
    rw [this]; exact hv) hu
  have hpend : p.st.pend = false := by
    show (run S T _ _).st.pend = false; rw [run_append]; exact (observe_frame S T _).2.2.2
  have h2' : p.st.mult = m := h2
  rcases h1 v hcur (by rw [h2]; exact hs) with h3 | h3
  · have : p.st.pend = true := h3
    rw [hpend] at this; cases this
  · have h4 : p.st.opts.map (·.sel) = wanted S p.st.mult v p.st.opts := h3
    rw [h2'] at h4; exact h4

end

end SvelteRender.Pkg02Markup14
