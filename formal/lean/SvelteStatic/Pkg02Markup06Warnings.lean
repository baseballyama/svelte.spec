/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: html.autoclose.warning-start and
  html.autoclose.warning-end for the source text. For every source text that the grammar matches, the
  warnings of `checkAll` are those that HandleStartTag and HandleEndTag emit over the tags of the
  template in source order (`source_warnings`); `handleEndTag_iff` and `last_iff` say in words of the
  requirements what the algorithm does.
-/
import SvelteStatic.Pkg02Markup06Rules
import SvelteStatic.Pkg02Markup06Source

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx

/-! ## The two algorithms -/

/-- HandleStartTag when the innermost open element is a regular element `p` that the start tag closes
    (html.autoclose.warning-start): the warning is emitted for `p`, and `p` becomes the element most
    recently closed by a start tag. -/
theorem handleStartTag_closes {s : St} {m p : String} {sp : Span} {stk : List Open}
    (h : s.stack = .element true p sp :: stk) (hc : closesByStartTag p m = true) :
    handleStartTag s m = { stack := stk, last := some (p, stk.length), out := s.out ++ [sp] } := by
  unfold handleStartTag; rw [h]; simp only [hc, ite_true]

/-- In every other case HandleStartTag does nothing (html.autoclose.direct-only). -/
theorem handleStartTag_cases (s : St) (m : String) :
    handleStartTag s m = s ∨ ∃ p sp stk, s.stack = .element true p sp :: stk ∧ closesByStartTag p m = true := by
  unfold handleStartTag
  split
  · rename_i p sp stk h
    cases hc : closesByStartTag p m with
    | true => exact .inr ⟨p, sp, stk, h, hc⟩
    | false => exact .inl (by simp)
  · exact .inl rfl

theorem closeTo_ok {last : Option (String × Nat)} {N : String} : ∀ {stack : List Open} {ws : List Span}
    {stk : List Open}, closeTo last N stack = .ok (ws, stk) →
      ∃ P r sp, stack = P ++ .element r N sp :: stk ∧ Pending P N := by
  intro stack
  induction stack with
  | nil => intro ws stk h; simp [closeTo] at h
  | cons o stack ih =>
    intro ws stk h
    cases o with
    | other => simp [closeTo] at h
    | element r p sp =>
      unfold closeTo at h
      split at h
      · rename_i hp
        cases h
        cases (beq_iff_eq.mp hp)
        exact ⟨[], r, sp, rfl, by simp [Pending]⟩
      · rename_i hp
        split at h
        · rename_i hr
          subst hr
          split at h
          · rename_i ws' stk' h'
            cases h
            obtain ⟨P, r, sp', rfl, hP⟩ := ih h'
            refine ⟨.element true p sp :: P, r, sp', rfl, ?_⟩
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨p, sp, rfl, by simpa using hp⟩
            · exact hP o ho
          · cases h
        · cases h

/-- **HandleEndTag for the end tag `</N>`** (html.autoclose.warning-end): it succeeds exactly when only
    regular elements `P` with other names lie above the innermost open element `N`; it closes all of
    them, and it emits the warning for each of them, innermost first, unless `N` is the name of the
    element most recently closed by a start tag: then it emits none. -/
theorem handleEndTag_iff {s s' : St} {N : String} : handleEndTag s N = .ok s' ↔
    ∃ P r sp stk, s.stack = P ++ .element r N sp :: stk ∧ Pending P N ∧
      s' = { stack := stk
             last := if s.last.any (fun l => stk.length < l.2) then none else s.last
             out := s.out ++ if named s.last N then [] else P.map Open.at } := by
  unfold handleEndTag
  constructor
  · intro h
    split at h
    · rename_i ws stk hc
      obtain ⟨P, r, sp, hs, hP⟩ := closeTo_ok hc
      rw [hs, closeTo_pending hP] at hc
      cases hc
      cases h
      exact ⟨P, r, sp, _, hs, hP, rfl⟩
    · cases h
  · rintro ⟨P, r, sp, stk, hs, hP, rfl⟩
    rw [hs, closeTo_pending hP]

/-! ## The element most recently closed by a start tag -/

/-- The tag `t`, which leads from `s` to `s1`, closes no element by a start tag, and if it is an end tag,
    then at least `d` nodes stay open: the parent of an element at depth `d` is not closed
    (HandleEndTag, step 5, sec-closed-by-end-tag). -/
def Keeps (d : Nat) (s s1 : St) : Tag → Prop
  | .start m _ _ _ => handleStartTag s m = s
  | .stop _ => d ≤ s1.stack.length
  | _ => True

/-- Every tag of the list keeps the element most recently closed by a start tag
    (sec-closed-by-end-tag). -/
inductive Kept (d : Nat) : St → List Tag → Prop
  | nil {s} : Kept d s []
  | cons {s s1 t ts} : step s t = .ok s1 → Keeps d s s1 t → Kept d s1 ts → Kept d s (t :: ts)

/-- After the tags `ts` from the state `s`, the element most recently closed by a start tag was named
    `n`, it had `d` open nodes around it, and no end tag has closed its parent since
    (html.autoclose.warning-end, html.autoclose.end-tag-error-autoclosed). -/
def LastClosed (s : St) (ts : List Tag) (n : String) (d : Nat) : Prop :=
  ∃ us m r sp o vs s0 sp0 stk s1, ts = us ++ .start m r sp o :: vs ∧ run s us = .ok s0 ∧
    s0.stack = .element true n sp0 :: stk ∧ closesByStartTag n m = true ∧ stk.length = d ∧
    step s0 (.start m r sp o) = .ok s1 ∧ Kept d s1 vs

theorem step_last {s s1 : St} {t : Tag} (h : step s t = .ok s1) (n : String) (d : Nat) :
    s1.last = some (n, d) ↔ (s.last = some (n, d) ∧ Keeps d s s1 t) ∨
      ∃ m r sp o sp0 stk, t = .start m r sp o ∧ s.stack = .element true n sp0 :: stk ∧
        closesByStartTag n m = true ∧ stk.length = d := by
  cases t with
  | start m r sp o =>
    have hl : s1.last = (handleStartTag s m).last := by
      simp only [step] at h
      cases h
      split <;> rfl
    rw [hl]
    rcases handleStartTag_cases s m with h' | ⟨p, sp0, stk, h1, h2⟩
    · rw [h']
      constructor
      · exact fun h => .inl ⟨h, h'⟩
      · rintro (⟨h, -⟩ | ⟨_, _, _, _, sp0, stk, ht, h1, h2, -⟩)
        · exact h
        · cases ht
          rw [handleStartTag_closes h1 h2] at h'
          have := congrArg St.out h'
          simp at this
    · have h3 := handleStartTag_closes h1 h2
      rw [h3]
      constructor
      · intro h
        cases h
        exact .inr ⟨m, r, sp, o, sp0, stk, rfl, h1, h2, rfl⟩
      · rintro (⟨-, h⟩ | ⟨_, _, _, _, _, _, ht, h4, -, rfl⟩)
        · have h : handleStartTag s m = s := h
          rw [h3] at h
          have := congrArg St.out h
          simp at this
        · rw [h1] at h4; cases h4; rfl
  | stop N =>
    obtain ⟨P, r, sp, stk, -, -, rfl⟩ := handleEndTag_iff.mp h
    simp only [Keeps]
    constructor
    · intro h
      left
      split at h
      · cases h
      · rename_i hk
        refine ⟨h, ?_⟩
        rw [h] at hk
        simpa using hk
    · rintro (⟨h, hd⟩ | ⟨_, _, _, _, _, _, ht, -⟩)
      · rw [h]
        have : (some (n, d)).any (fun l => stk.length < l.2) = false := by simpa using hd
        rw [this]; rfl
      · cases ht
  | enter =>
    cases h
    simp [Keeps]
  | leave =>
    simp only [step] at h
    split at h
    · cases h; simp [Keeps]
    · cases h

/-- **lastAutoClosed is the element most recently closed by a start tag** (html.autoclose.warning-end,
    sec-closed-by-end-tag), as long as no end tag has closed its parent since. -/
theorem last_iff : ∀ (ts : List Tag) {s s' : St}, run s ts = .ok s' → ∀ (n : String) (d : Nat),
    s'.last = some (n, d) ↔ (s.last = some (n, d) ∧ Kept d s ts) ∨ LastClosed s ts n d := by
  intro ts
  induction ts with
  | nil =>
    intro s s' h n d
    cases h
    constructor
    · exact fun h => .inl ⟨h, .nil⟩
    · rintro (⟨h, -⟩ | ⟨us, _, _, _, _, vs, _, _, _, _, h, -⟩)
      · exact h
      · cases us <;> cases h
  | cons t ts ih =>
    intro s s' h n d
    simp only [run] at h
    split at h
    case h_2 => cases h
    rename_i s1 h1
    rw [ih h, step_last h1]
    constructor
    · rintro (⟨⟨h2, h3⟩ | ⟨m, r, sp, o, sp0, stk, rfl, h4, h5, h6⟩, h7⟩ | ⟨us, m, r, sp, o, vs, s0, sp0, stk, s2, rfl, h2, h3⟩)
      · exact .inl ⟨h2, .cons h1 h3 h7⟩
      · exact .inr ⟨[], m, r, sp, o, ts, s, sp0, stk, s1, rfl, rfl, h4, h5, h6, h1, h7⟩
      · exact .inr ⟨t :: us, m, r, sp, o, vs, s0, sp0, stk, s2, rfl, by simp only [run, h1]; exact h2, h3⟩
    · rintro (⟨h2, h3⟩ | ⟨us, m, r, sp, o, vs, s0, sp0, stk, s2, h2, h3, h4, h5, h6, h7, h8⟩)
      · cases h3 with
        | cons h4 h5 h6 =>
          rw [h1] at h4; cases h4
          exact .inl ⟨.inl ⟨h2, h5⟩, h6⟩
      · cases us with
        | nil =>
          cases h2
          cases h3
          rw [h1] at h7; cases h7
          exact .inl ⟨.inr ⟨m, r, sp, o, sp0, stk, rfl, h4, h5, h6⟩, h8⟩
        | cons u us =>
          cases h2
          simp only [run, h1] at h3
          exact .inr ⟨us, m, r, sp, o, vs, s0, sp0, stk, s2, rfl, h3, h4, h5, h6, h7, h8⟩

/-! ## The warnings of a source text -/

/-- The warnings are only added to. -/
theorem run_out : ∀ (ts : List Tag) {s s' : St}, run s ts = .ok s' → ∃ ws, s'.out = s.out ++ ws := by
  intro ts
  induction ts with
  | nil => intro s s' h; cases h; exact ⟨[], by simp⟩
  | cons t ts ih =>
    intro s s' h
    simp only [run] at h
    split at h
    case h_2 => cases h
    rename_i s1 h1
    obtain ⟨ws, h2⟩ := ih h
    have : ∃ ws, s1.out = s.out ++ ws := by
      cases t with
      | start m r sp o =>
        have hl : s1.out = (handleStartTag s m).out := by
          simp only [step] at h1
          cases h1
          split <;> rfl
        rw [hl]
        rcases handleStartTag_cases s m with h' | ⟨p, sp0, stk, h1, h2⟩
        · rw [h']; exact ⟨[], by simp⟩
        · rw [handleStartTag_closes h1 h2]; exact ⟨_, rfl⟩
      | stop N =>
        obtain ⟨P, r, sp, stk, -, -, rfl⟩ := handleEndTag_iff.mp h1
        exact ⟨_, rfl⟩
      | enter => cases h1; exact ⟨[], by simp⟩
      | leave =>
        simp only [step] at h1
        split at h1
        · cases h1; exact ⟨[], by simp⟩
        · cases h1
    obtain ⟨ws', h3⟩ := this
    exact ⟨ws' ++ ws, by rw [h2, h3, List.append_assoc]⟩

theorem run_split {ts us : List Tag} {s s' : St} (h : run s (ts ++ us) = .ok s') :
    ∃ s0, run s ts = .ok s0 ∧ run s0 us = .ok s' := by
  rw [run_append] at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

theorem run_cons {t : Tag} {ts : List Tag} {s s' : St} (h : run s (t :: ts) = .ok s') :
    ∃ s1, step s t = .ok s1 ∧ run s1 ts = .ok s' := by
  simp only [run] at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

variable {X : SvelteSyntax.Ext} {C : SvelteSyntax.Build.Ctx} (y : XCtx)

/-- **html.autoclose.warning-start and html.autoclose.warning-end for every source text**: for every
    source text that the grammar matches, whatever the external nonterminals answer, HandleStartTag and
    HandleEndTag accept the tags of the template, and the warnings `element_implicitly_closed` are
    exactly those that they emit, in the same order. (`Encoded`: the source text has no lone surrogate.
    `RegularImplicit`: every implicitly closed element is a regular element in the sense of
    ClassifyElement; HandleEndTag throws an error for the others, html.autoclose.end-tag-error.) -/
theorem source_warnings (h : SvelteSyntax.Build.construct C X = some y.x.c) (hS : Encoded C.S)
    (hR : RegularImplicit y.x.c) :
    ∃ st, closing y.x.c = .ok st ∧ st.stack = [.other] ∧
      y.checkAutoClosed = st.out.map (xdiag .element_implicitly_closed) :=
  ⟨_, closing_eq (closing_of_construct h hS) hR, rfl, rfl⟩

/-- **html.autoclose.warning-start**: the start tag `<m>` occurs in the source text when the innermost
    open element is the regular element `p` at `sp`, and ClosesByStartTag(p, m) is true: then `p` has
    the warning. -/
theorem warning_start (h : SvelteSyntax.Build.construct C X = some y.x.c) (hS : Encoded C.S)
    (hR : RegularImplicit y.x.c) {us vs : List Tag} {m : String} {r o : Bool} {sp' : Span}
    (ht : tags [] y.x.c.fragment = us ++ .start m r sp' o :: vs) :
    ∃ s0, run start us = .ok s0 ∧ ∀ p sp stk, s0.stack = .element true p sp :: stk →
      closesByStartTag p m = true → xdiag .element_implicitly_closed sp ∈ y.checkAutoClosed := by
  obtain ⟨st, h1, -, h2⟩ := source_warnings y h hS hR
  unfold closing at h1
  rw [ht] at h1
  obtain ⟨s0, h3, h4⟩ := run_split h1
  refine ⟨s0, h3, fun p sp stk h5 h6 => ?_⟩
  obtain ⟨s1, h7, h8⟩ := run_cons h4
  obtain ⟨ws, h9⟩ := run_out _ h8
  rw [h2]
  refine List.mem_map.mpr ⟨sp, ?_, rfl⟩
  rw [h9]
  refine List.mem_append_left _ ?_
  simp only [step, handleStartTag_closes h5 h6] at h7
  cases h7
  split <;> simp

/-- **html.autoclose.warning-end**: when the end tag `</N>` occurs in the source text, only regular
    elements `P` with other names are open inside the innermost open element `N`. If `N` is not the name
    of the element most recently closed by a start tag, each of them has the warning; otherwise the
    end tag adds no warning. -/
theorem warning_end (h : SvelteSyntax.Build.construct C X = some y.x.c) (hS : Encoded C.S)
    (hR : RegularImplicit y.x.c) {us vs : List Tag} {N : String}
    (ht : tags [] y.x.c.fragment = us ++ .stop N :: vs) :
    ∃ s0 s1 P r sp stk, run start us = .ok s0 ∧ handleEndTag s0 N = .ok s1 ∧
      s0.stack = P ++ .element r N sp :: stk ∧ Pending P N ∧ s1.stack = stk ∧
      ((¬ ∃ d, LastClosed start us N d) → ∀ e ∈ P, xdiag .element_implicitly_closed e.at ∈ y.checkAutoClosed) ∧
      ((∃ d, LastClosed start us N d) → s1.out = s0.out) := by
  obtain ⟨st, h1, -, h2⟩ := source_warnings y h hS hR
  unfold closing at h1
  rw [ht] at h1
  obtain ⟨s0, h3, h4⟩ := run_split h1
  obtain ⟨s1, h5, h6⟩ := run_cons h4
  obtain ⟨P, r, sp, stk, h7, h8, h9⟩ := handleEndTag_iff.mp h5
  have hn : named s0.last N = true ↔ ∃ d, LastClosed start us N d := by
    have key : ∀ d, s0.last = some (N, d) ↔ LastClosed start us N d := by
      intro d
      rw [last_iff us h3]
      constructor
      · rintro (⟨h, -⟩ | h)
        · cases h
        · exact h
      · exact .inr
    simp only [← key]
    unfold named
    cases s0.last with
    | none => simp
    | some l => obtain ⟨n, d⟩ := l; simp
  refine ⟨s0, s1, P, r, sp, stk, h3, h5, h7, h8, by rw [h9], fun h => ?_, fun h => ?_⟩
  · intro e he
    obtain ⟨ws, h10⟩ := run_out _ h6
    rw [h2]
    refine List.mem_map.mpr ⟨e.at, ?_, rfl⟩
    rw [h10, h9]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [← hn, Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ite_false]
    exact List.mem_map_of_mem he
  · rw [h9, hn.mpr h]; simp

end SvelteStatic.Pkg02Markup06
