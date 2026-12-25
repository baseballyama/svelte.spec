/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-04: the theorems about the runtime
  warning of `slide` (sec-transition-slide-warning). They are about `step`, which runs the source of the
  reference with its statement of the warning, and which `svelte-model slide-draw` runs.
-/
import SvelteRender.Pkg21StdlibMotion04

namespace SvelteRender
namespace Pkg21StdlibMotion04

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03

/-! ### One call -/

/-- The statement of the warning does not change the result of a body. (sec-transition-slide-warning) -/
theorem execD_result (J : Js) (W : World) (dev : Bool) : ∀ (b : Bl) (s : Env) (r : Rt), (execD J W dev b s r).1 = exec J W b s := by
  intro b
  induction b with
  | done | ret => intros; rfl
  | let_ _ _ _ ih | set _ _ _ ih | split _ _ _ _ ih | warnDisplay _ ih => intro s r; simp only [execD, exec, ih]
  | ifs c a b k iha ihb ihk =>
    intro s r
    simp only [execD, exec]
    have h : ∀ (x : (Env × Option Config) × Rt) (y : Env × Option Config), x.1 = y →
        (match x with
          | ((s', some v), r') => ((s', some v), r')
          | ((s', none), r') => execD J W dev k s' r').1 =
        (match y with
          | (s', some r) => (s', some r)
          | (s', none) => exec J W k s') := by
      rintro ⟨⟨s', _ | v⟩, r'⟩ _ rfl
      · exact ihk s' r'
      · rfl
    apply h
    split
    · exact iha s r
    · exact ihb s r

/-- The configuration that a call returns is that of `transition`, about which the other theorems of
    this package are. (sec-transition-common) -/
theorem transitionD_result (J : Js) (W : World) (dev : Bool) (f : String) (n : Nat) (a : Arg) (r : Rt) :
    (transitionD J W dev f n a r).1 = transition J W f n a := by
  unfold transitionD transition
  cases reference f with
  | none => cases a <;> rfl
  | some fn => cases a <;> simp only [execD_result] <;> rfl

/-- A body without the statement of the warning. (sec-transition-slide-warning) -/
def quiet : Bl → Bool
  | .done => true
  | .ret _ => true
  | .let_ _ _ k => quiet k
  | .set _ _ k => quiet k
  | .split _ _ _ k => quiet k
  | .ifs _ a b k => quiet a && quiet b && quiet k
  | .warnDisplay _ => false

theorem execD_quiet (J : Js) (W : World) (dev : Bool) : ∀ (b : Bl) (s : Env) (r : Rt), quiet b = true → (execD J W dev b s r).2 = r := by
  intro b
  induction b with
  | done | ret => intros; rfl
  | warnDisplay => intro s r h; cases h
  | let_ _ _ _ ih | set _ _ _ ih | split _ _ _ _ ih => intro s r h; exact ih _ _ h
  | ifs c a b k iha ihb ihk =>
    intro s r h
    simp only [quiet, Bool.and_eq_true] at h
    simp only [execD]
    have key : ∀ x : (Env × Option Config) × Rt, x.2 = r →
        (match x with
          | ((s', some v), r') => ((s', some v), r')
          | ((s', none), r') => execD J W dev k s' r').2 = r := by
      rintro ⟨⟨s', _ | v⟩, r'⟩ rfl
      · exact ihk _ _ h.2
      · rfl
    apply key
    split
    · exact iha _ _ h.1.1
    · exact ihb _ _ h.1.2

/-- The other functions of the module do not change the state. (lib.transition.slide.warning) -/
theorem step_other (J : Js) (W : World) (dev : Bool) (f : String) (hf : f ≠ "slide") (n : Nat) (a : Arg) (r : Rt) :
    step J dev r (.call W f n a) = r := by
  have q : ∀ fn, reference f = some fn → quiet fn.body = true := by
    intro fn h
    unfold reference at h
    split at h
    all_goals first
      | exact absurd rfl hf
      | (injection h with h; subst h; decide)
      | cases h
  show (transitionD J W dev f n a r).2 = r
  unfold transitionD
  cases h : reference f with
  | none => cases a <;> rfl
  | some fn => cases a <;> first | rfl | exact execD_quiet _ _ _ _ _ _ (q _ h)

/-- A call of `slide` that throws does not get to the statement. (sec-transition-slide-warning) -/
theorem step_null (J : Js) (W : World) (dev : Bool) (n : Nat) (r : Rt) : step J dev r (.call W "slide" n .null) = r := rfl

theorem search_iff (ws : List String) : ∀ cs : List Char,
    search ws cs = true ↔ ∃ w ∈ ws, ∃ a b, cs = a ++ w.toList ++ b
  | [] => by
    simp only [search, List.any_eq_true, List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨w, hw, b, e⟩; exact ⟨w, hw, [], b, by simpa using e.symm⟩
    · rintro ⟨w, hw, a, b, e⟩
      have : w.toList = [] := by
        have := congrArg List.length e
        simp only [List.length_nil, List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨w, hw, [], by simp [this]⟩
  | c :: cs => by
    simp only [search, Bool.or_eq_true, List.any_eq_true, List.isPrefixOf_iff_prefix, search_iff ws cs]
    constructor
    · rintro (⟨w, hw, b, e⟩ | ⟨w, hw, a, b, e⟩)
      · exact ⟨w, hw, [], b, by simpa using e.symm⟩
      · exact ⟨w, hw, c :: a, b, by simp [e]⟩
    · rintro ⟨w, hw, a, b, e⟩
      cases a with
      | nil => exact .inl ⟨w, hw, b, by simpa using e.symm⟩
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact .inr ⟨w, hw, a, b, e.2⟩

/-- The regular expression matches exactly the values that contain one of the words.
    (lib.transition.slide.warning) -/
theorem search_warns (W : World) (n : Nat) : search displayWords (W.style n "display").toList = true ↔ Warns W n := by
  rw [search_iff]
  unfold Warns displayWords
  constructor
  · rintro ⟨w, hw, a, b, e⟩
    exact ⟨w, hw, String.ofList a, String.ofList b, String.toList_inj.mp (by simpa using e)⟩
  · rintro ⟨w, hw, a, b, e⟩
    exact ⟨w, hw, a.toList, b.toList, by simp [e]⟩

/-- A call of `slide` that returns: the state after it. (sec-transition-slide-warning) -/
theorem step_slide (J : Js) (W : World) (dev : Bool) (n : Nat) {a : Arg} (ha : a ≠ .null) (r : Rt) :
    step J dev r (.call W "slide" n a) =
      if dev && !r.flag && search displayWords (W.style n "display").toList then
        { flag := true, queue := r.queue ++ [.reset], emitted := r.emitted ++ ["transition_slide_display"] }
      else r := by
  cases a with
  | null => exact absurd rfl ha
  | undef => rfl
  | obj g => rfl

/-! ### Programs -/

/-- `slide_warning` is `true` exactly while the microtask that resets it is in the queue, which has at
    most one of them. (lib.transition.slide.warning-once) -/
def Inv (r : Rt) : Prop := r.queue.count .reset = if r.flag then 1 else 0

theorem step_inv (J : Js) (dev : Bool) (r : Rt) (e : Ev) (h : Inv r) : Inv (step J dev r e) := by
  cases e with
  | call W f n a =>
    by_cases hf : f = "slide"
    · subst hf
      by_cases ha : a = .null
      · subst ha; exact h
      · rw [step_slide J W dev n ha]
        split
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          unfold Inv at h ⊢
          simp only [hc.1.2, Bool.false_eq_true, ite_false] at h
          simp [List.count_append, h]
        · exact h
    · rw [step_other J W dev f hf]; exact h
  | queue =>
    show (r.queue ++ [Job.user]).count Job.reset = _
    rw [List.count_append]
    exact h
  | job =>
    unfold Inv at h ⊢
    obtain ⟨fl, q, em⟩ := r
    rcases q with _ | ⟨j, q⟩
    · exact h
    · cases j
      · cases fl <;> simp_all [step]
      · rw [List.count_cons_of_ne (by decide)] at h
        exact h

theorem runs_inv (J : Js) (dev : Bool) : ∀ (es : List Ev) (r : Rt), Inv r → Inv (runs J dev r es)
  | [], _, h => h
  | e :: es, r, h => runs_inv J dev es _ (step_inv J dev r e h)

theorem after_inv (J : Js) (dev : Bool) (es : List Ev) : Inv (after J dev es) := runs_inv J dev es _ rfl

theorem runs_append (J : Js) (dev : Bool) (r : Rt) (a b : List Ev) : runs J dev r (a ++ b) = runs J dev (runs J dev r a) b :=
  List.foldl_append

theorem after_snoc (J : Js) (dev : Bool) (a : List Ev) (e : Ev) : after J dev (a ++ [e]) = step J dev (after J dev a) e :=
  runs_append J dev {} a [e]

theorem idle_flag {r : Rt} (h : Inv r) (hq : r.queue = []) : r.flag = false := by
  unfold Inv at h
  cases hf : r.flag with
  | false => rfl
  | true => rw [hq, hf] at h; cases h

theorem flag_queued {r : Rt} (h : Inv r) (hf : r.flag = true) : r.queue ≠ [] := by
  intro hq; rw [idle_flag h hq] at hf; cases hf

theorem ne_append (l : List String) (x : String) : l ≠ l ++ [x] := by
  intro h; have := congrArg List.length h; simp at this

/-- A step that emits is a call of `slide` for a node with such a `display`, in development mode, while
    `slide_warning` is `false`. (lib.transition.slide.warning) -/
theorem emits_iff (J : Js) (dev : Bool) (r : Rt) (e : Ev) :
    Emits J dev r e ↔ dev = true ∧ r.flag = false ∧ ∃ W n a, e = .call W "slide" n a ∧ a ≠ .null ∧ Warns W n := by
  unfold Emits
  constructor
  · intro h
    cases e with
    | queue => exact absurd h (ne_append _ _)
    | job =>
      simp only [step] at h
      split at h <;> exact absurd h (ne_append _ _)
    | call W f n a =>
      by_cases hf : f = "slide"
      · subst hf
        by_cases ha : a = .null
        · subst ha; exact absurd h (ne_append _ _)
        · rw [step_slide J W dev n ha] at h
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact ⟨hc.1.1, hc.1.2, W, n, a, rfl, ha, (search_warns W n).mp hc.2⟩
          · exact absurd h (ne_append _ _)
      · rw [step_other J W dev f hf] at h; exact absurd h (ne_append _ _)
  · rintro ⟨rfl, hf, W, n, a, rfl, ha, hw⟩
    rw [step_slide J W true n ha]
    simp [hf, (search_warns W n).mpr hw]

/-- A step emits the warning once, or it emits nothing. (lib.transition.slide.warning) -/
theorem emits_or_silent (J : Js) (dev : Bool) (r : Rt) (e : Ev) : Emits J dev r e ∨ Silent J dev r e := by
  unfold Emits Silent
  cases e with
  | queue => exact .inr rfl
  | job => right; simp only [step]; split <;> rfl
  | call W f n a =>
    by_cases hf : f = "slide"
    · subst hf
      by_cases ha : a = .null
      · subst ha; exact .inr rfl
      · rw [step_slide J W dev n ha]; split
        · exact .inl rfl
        · exact .inr rfl
    · rw [step_other J W dev f hf]; exact .inr rfl

theorem prod_silent (J : Js) : ∀ es : List Ev, ∀ r : Rt, (runs J false r es).emitted = r.emitted
  | [], _ => rfl
  | e :: es, r => by
    have h := prod_silent J es (step J false r e)
    have hs : Silent J false r e := (emits_or_silent J false r e).resolve_left fun h => by
      have := ((emits_iff J false r e).mp h).1; cases this
    exact h.trans hs

/-- lib.transition.slide.warning. In development mode, a call of `slide` that returns emits
    `transition_slide_display`, once, if the computed `display` of the node contains `contents`, `inline` or
    `table`, at the start of the program and whenever the microtask queue is empty (what
    lib.transition.slide.warning-once exempts is in `warning_once`); it emits nothing if `display` contains
    none of them; and no other step of a program emits it. In production mode no program emits
    it. -/
theorem slide_warning (J : Js) (es : List Ev) (W : World) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    (Warns W n → (after J true es).queue = [] → Emits J true (after J true es) (.call W "slide" n a)) ∧
    (¬ Warns W n → Silent J true (after J true es) (.call W "slide" n a)) ∧
    (∀ e, (∀ W n a, e ≠ .call W "slide" n a) → Silent J true (after J true es) e) ∧
    (after J false es).emitted = [] := by
  refine ⟨fun hw hq => ?_, fun hw => ?_, fun e he => ?_, prod_silent J es {}⟩
  · exact (emits_iff ..).mpr ⟨rfl, idle_flag (after_inv ..) hq, W, n, a, rfl, ha, hw⟩
  · refine (emits_or_silent ..).resolve_left fun h => ?_
    obtain ⟨_, _, W', n', a', e, _, hw'⟩ := (emits_iff ..).mp h
    cases e
    exact hw hw'
  · refine (emits_or_silent ..).resolve_left fun h => ?_
    obtain ⟨_, _, W', n', a', e', _⟩ := (emits_iff ..).mp h
    exact he _ _ _ e'

/-! ### Once per microtask checkpoint -/

/-- While no microtask runs, a set `slide_warning` stays set and nothing is emitted.
    (lib.transition.slide.warning-once) -/
theorem flag_stays (J : Js) (dev : Bool) : ∀ (es : List Ev) (r : Rt), r.flag = true → (∀ e ∈ es, e ≠ .job) →
    (runs J dev r es).emitted = r.emitted
  | [], _, _, _ => rfl
  | e :: es, r, hf, h => by
    have hs : Silent J dev r e := (emits_or_silent J dev r e).resolve_left fun h => by
      have := ((emits_iff J dev r e).mp h).2.1; rw [hf] at this; cases this
    have hf' : (step J dev r e).flag = true := by
      cases e with
      | queue => exact hf
      | job => exact absurd rfl (h _ (by simp))
      | call W f n a =>
        by_cases hsl : f = "slide"
        · subst hsl
          by_cases ha : a = .null
          · subst ha; exact hf
          · rw [step_slide J W dev n ha]; split
            · rfl
            · exact hf
        · rw [step_other J W dev f hsl]; exact hf
    exact (flag_stays J dev es _ hf' fun x hx => h x (by simp [hx])).trans hs

theorem jobs_drain (J : Js) (dev : Bool) : ∀ (k : Nat) (r : Rt), r.queue.length = k →
    (runs J dev r (List.replicate k .job)).queue = []
  | 0, r, h => List.eq_nil_of_length_eq_zero h
  | k + 1, r, h => by
    refine jobs_drain J dev k (step J dev r .job) ?_
    obtain ⟨fl, q, em⟩ := r
    rcases q with _ | ⟨j, q⟩
    · cases h
    · cases j <;> exact Nat.succ.inj h

theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ m : List α, P m.reverse := by
    intro m
    induction m with
    | nil => exact h0
    | cons a m ih => rw [List.reverse_cons]; exact h1 _ _ ih
  have := this l.reverse
  rwa [List.reverse_reverse] at this

/-- `slide_warning` is `true` only after a warning since which the queue has never been empty.
    (lib.transition.slide.warning-once) -/
theorem flag_reason (J : Js) (dev : Bool) (es : List Ev) : (after J dev es).flag = true →
    ∃ pre e post, es = pre ++ e :: post ∧ Emits J dev (after J dev pre) e ∧
      ∀ q q', post = q ++ q' → (after J dev (pre ++ e :: q)).queue ≠ [] := by
  induction es using snoc_induction with
  | h0 => intro h; cases h
  | h1 es x ih =>
    intro hf
    have hq := flag_queued (after_inv J dev _) hf
    rcases emits_or_silent J dev (after J dev es) x with he | hs
    · refine ⟨es, x, [], rfl, he, fun q q' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.mp h
      exact hq
    · have hb : (after J dev es).flag = true := by
        rw [after_snoc] at hf
        unfold Silent at hs
        cases x with
        | queue => exact hf
        | job =>
          simp only [step] at hf
          split at hf
          · exact hf
          · cases hf
          · exact hf
        | call W f n a =>
          by_cases hsl : f = "slide"
          · subst hsl
            by_cases ha : a = .null
            · subst ha; exact hf
            · rw [step_slide J W dev n ha] at hf hs
              split at hs
              · exact absurd hs.symm (ne_append _ _)
              · next hc => rw [ite_eq_right hc] at hf; exact hf
          · rw [step_other J W dev f hsl] at hf; exact hf
      obtain ⟨pre, e, post, rfl, he, hall⟩ := ih hb
      refine ⟨pre, e, post ++ [x], by simp, he, fun q q' h => ?_⟩
      rcases List.eq_nil_or_concat q' with rfl | ⟨q'', y, rfl⟩
      · simp only [List.append_nil] at h
        subst h
        simpa using hq
      · rw [List.concat_eq_append, ← List.append_assoc] at h
        exact hall q q'' (List.append_inj_left' h rfl)

/-- lib.transition.slide.warning-once, for every program in development mode, given by the steps before the
    call. After a step that emits the warning, no step emits it until a microtask runs, whatever is
    called and queued. A call of `slide` for a node with such a `display` emits it again when
    a microtask checkpoint has emptied the queue; more exactly, it fails to emit only if the program has
    emitted the warning and since then the queue was never empty, so a call after the checkpoint that follows
    the last warning always emits. -/
theorem warning_once (J : Js) :
    (∀ pre e post, Emits J true (after J true pre) e → (∀ x ∈ post, x ≠ Ev.job) →
      (after J true (pre ++ e :: post)).emitted = (after J true (pre ++ [e])).emitted) ∧
    (∀ es W n a, Warns W n → a ≠ .null →
      Emits J true (after J true (es ++ checkpoint (after J true es))) (.call W "slide" n a)) ∧
    (∀ es W n a, Warns W n → a ≠ .null →
      (∀ pre e post, es = pre ++ e :: post → Emits J true (after J true pre) e →
        ∃ q q', post = q ++ q' ∧ (after J true (pre ++ e :: q)).queue = []) →
      Emits J true (after J true es) (.call W "slide" n a)) := by
  refine ⟨fun pre e post he hp => ?_, fun es W n a hw ha => ?_, fun es W n a hw ha h => ?_⟩
  · have hf : (after J true (pre ++ [e])).flag = true := by
      obtain ⟨_, hf, W, n, a, rfl, ha, hw⟩ := (emits_iff ..).mp he
      rw [after_snoc, step_slide J W true n ha]
      simp [hf, (search_warns W n).mpr hw]
    have e1 : pre ++ e :: post = (pre ++ [e]) ++ post := by simp
    rw [e1]
    unfold after at hf ⊢
    rw [runs_append J true {} (pre ++ [e]) post]
    exact flag_stays J true post _ hf hp
  · have hq : (after J true (es ++ checkpoint (after J true es))).queue = [] := by
      have := jobs_drain J true _ (after J true es) rfl
      unfold after at this ⊢
      rw [runs_append]
      exact this
    exact (slide_warning J _ W n a ha).1 hw hq
  · refine (emits_iff ..).mpr ⟨rfl, ?_, W, n, a, rfl, ha, hw⟩
    cases hf : (after J true es).flag with
    | false => rfl
    | true =>
      obtain ⟨pre, e, post, h1, h2, h3⟩ := flag_reason J true es hf
      obtain ⟨q, q', h4, h5⟩ := h pre e post h1 h2
      exact absurd h5 (h3 q q' h4)

/-! ### Until the microtask of the warning runs -/

/-- The number of microtasks that run in the steps. (sec-transition-slide-warning) -/
def jobs : List Ev → Nat
  | [] => 0
  | .job :: es => jobs es + 1
  | .call _ _ _ _ :: es => jobs es
  | .queue :: es => jobs es

/-- A call changes nothing, or it emits while `slide_warning` is `false`. (sec-transition-slide-warning) -/
theorem call_cases (J : Js) (dev : Bool) (r : Rt) (W : World) (f : String) (n : Nat) (a : Arg) :
    step J dev r (.call W f n a) = r ∨ r.flag = false ∧ Emits J dev r (.call W f n a) := by
  by_cases hf : f = "slide"
  · subst hf
    by_cases ha : a = .null
    · subst ha; exact .inl rfl
    · by_cases hc : (dev && !r.flag && search displayWords (W.style n "display").toList) = true
      · right
        have hc' := hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
        exact ⟨hc'.1.2, by unfold Emits; rw [step_slide J W dev n ha, ite_eq_left hc]⟩
      · left; rw [step_slide J W dev n ha, ite_eq_right hc]
  · exact .inl (step_other J W dev f hf n a r)

/-- While at most the microtasks before the one that resets `slide_warning` run, it stays set, nothing is
    emitted, and that microtask stays in the queue behind the others. (lib.transition.slide.warning-once) -/
theorem flag_waits (J : Js) (dev : Bool) : ∀ (es : List Ev) (r : Rt) (q rest : List Job), r.flag = true →
    r.queue = q ++ .reset :: rest → .reset ∉ q → jobs es ≤ q.length →
    (runs J dev r es).emitted = r.emitted ∧ (runs J dev r es).flag = true ∧
      ∃ rest', (runs J dev r es).queue = q.drop (jobs es) ++ .reset :: rest'
  | [], _, _, rest, hf, hq, _, _ => ⟨rfl, hf, rest, hq⟩
  | .queue :: es, r, q, rest, hf, hq, hn, hj =>
    flag_waits J dev es (step J dev r .queue) q (rest ++ [.user]) hf (by simp [step, hq]) hn hj
  | .call W f n a :: es, r, q, rest, hf, hq, hn, hj => by
    have hs : step J dev r (.call W f n a) = r :=
      (call_cases J dev r W f n a).resolve_right fun h => by rw [hf] at h; cases h.1
    show (runs J dev (step J dev r (.call W f n a)) es).emitted = _ ∧ _
    have h := flag_waits J dev es r q rest hf hq hn hj
    rw [show runs J dev r (.call W f n a :: es) = runs J dev (step J dev r (.call W f n a)) es from rfl, hs]
    exact h
  | .job :: es, r, [], _, _, _, _, hj => by simp [jobs] at hj
  | .job :: es, r, .reset :: q, _, _, _, hn, _ => absurd (List.mem_cons_self ..) hn
  | .job :: es, r, .user :: q, rest, hf, hq, hn, hj => by
    have hs : step J dev r .job = { r with queue := q ++ .reset :: rest } := by simp [step, hq]
    have h := flag_waits J dev es { r with queue := q ++ .reset :: rest } q rest hf rfl
      (fun h => hn (List.mem_cons_of_mem _ h)) (by simpa [jobs] using hj)
    rw [show runs J dev r (.job :: es) = runs J dev (step J dev r .job) es from rfl, hs]
    exact h

theorem emitted_mono (J : Js) (dev : Bool) : ∀ (es : List Ev) (r : Rt), r.emitted <+: (runs J dev r es).emitted
  | [], _ => List.prefix_refl _
  | e :: es, r => by
    refine List.IsPrefix.trans ?_ (emitted_mono J dev es (step J dev r e))
    rcases emits_or_silent J dev r e with h | h
    · rw [show (step J dev r e).emitted = _ from h]; exact List.prefix_append _ _
    · rw [show (step J dev r e).emitted = _ from h]; exact List.prefix_refl _

/-- A clear `slide_warning` stays clear as long as nothing is emitted. (lib.transition.slide.warning-once) -/
theorem flag_clear (J : Js) (dev : Bool) : ∀ (es : List Ev) (r : Rt), r.flag = false →
    (runs J dev r es).emitted = r.emitted → (runs J dev r es).flag = false
  | [], _, hf, _ => hf
  | e :: es, r, hf, he => by
    have h2 := emitted_mono J dev es (step J dev r e)
    have hs : (step J dev r e).emitted = r.emitted := by
      rcases emits_or_silent J dev r e with h | h
      · exfalso
        rw [show (runs J dev (step J dev r e) es).emitted = r.emitted from he, show (step J dev r e).emitted = _ from h] at h2
        have := h2.length_le; simp at this; omega
      · exact h
    have hf' : (step J dev r e).flag = false := by
      cases e with
      | queue => exact hf
      | job => simp only [step]; split <;> first | exact hf | rfl
      | call W f n a =>
        rcases call_cases J dev r W f n a with h | ⟨_, h⟩
        · rw [h]; exact hf
        · exact absurd (hs.symm.trans h) (ne_append _ _)
    exact flag_clear J dev es _ hf' (Eq.trans he hs.symm)

theorem split_jobs : ∀ (es : List Ev) (k : Nat), k < jobs es → ∃ a b, es = a ++ .job :: b ∧ jobs a = k
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | .job :: es, 0, _ => ⟨[], es, rfl, rfl⟩
  | .job :: es, k + 1, h => by
    obtain ⟨a, b, rfl, ha⟩ := split_jobs es k (by simpa [jobs] using h)
    exact ⟨.job :: a, b, rfl, by simp [jobs, ha]⟩
  | .queue :: es, k, h => by
    obtain ⟨a, b, rfl, ha⟩ := split_jobs es k h
    exact ⟨.queue :: a, b, rfl, ha⟩
  | .call W f n c :: es, k, h => by
    obtain ⟨a, b, rfl, ha⟩ := split_jobs es k h
    exact ⟨.call W f n c :: a, b, rfl, ha⟩

/-- **lib.transition.slide.warning-once, in the words of the requirement**, for every program in
    development mode. Let the step `e` after the steps `pre` emit the warning, while `k` microtasks are in
    the queue. It queues one microtask behind them, the one that resets `slide_warning`, so this microtask is
    the `k + 1`-th that runs after `e`. As long as at most `k` microtasks have run, nothing is emitted,
    whatever is called, also in one of these `k` microtasks; and when more than `k` have run, a call
    of `slide` for a node with such a `display` emits the warning, unless it was emitted again since `e` (then
    the same holds for that step). -/
theorem warning_microtask (J : Js) (pre : List Ev) (e : Ev) (he : Emits J true (after J true pre) e) :
    (after J true (pre ++ [e])).queue = (after J true pre).queue ++ [.reset] ∧
    (∀ post, jobs post ≤ (after J true pre).queue.length →
      (after J true (pre ++ e :: post)).emitted = (after J true (pre ++ [e])).emitted) ∧
    (∀ post W n a, (after J true pre).queue.length < jobs post →
      (after J true (pre ++ e :: post)).emitted = (after J true (pre ++ [e])).emitted →
      Warns W n → a ≠ .null → Emits J true (after J true (pre ++ e :: post)) (.call W "slide" n a)) := by
  obtain ⟨_, hf, W0, n0, a0, rfl, ha0, hw0⟩ := (emits_iff ..).mp he
  have hs : after J true (pre ++ [.call W0 "slide" n0 a0]) =
      { flag := true, queue := (after J true pre).queue ++ [.reset],
        emitted := (after J true pre).emitted ++ ["transition_slide_display"] } := by
    rw [after_snoc, step_slide J W0 true n0 ha0]
    simp [hf, (search_warns W0 n0).mpr hw0]
  have hn : Job.reset ∉ (after J true pre).queue := by
    have h := after_inv J true pre
    unfold Inv at h
    rw [hf] at h
    exact List.count_eq_zero.mp h
  have hsp : ∀ post, after J true (pre ++ .call W0 "slide" n0 a0 :: post) =
      runs J true (after J true (pre ++ [.call W0 "slide" n0 a0])) post := by
    intro post
    rw [show pre ++ .call W0 "slide" n0 a0 :: post = (pre ++ [.call W0 "slide" n0 a0]) ++ post by simp]
    unfold after; rw [runs_append]
  refine ⟨by rw [hs], fun post hj => ?_, fun post W n a hj hq hw ha => ?_⟩
  · rw [hsp]
    exact (flag_waits J true post (after J true (pre ++ [.call W0 "slide" n0 a0])) _ [] (by rw [hs]) (by rw [hs]) hn hj).1
  · refine (emits_iff ..).mpr ⟨rfl, ?_, W, n, a, rfl, ha, hw⟩
    obtain ⟨p, b, rfl, hp⟩ := split_jobs post _ hj
    rw [hsp] at hq ⊢
    rw [runs_append] at hq ⊢
    obtain ⟨h1, _, rest', h3⟩ := flag_waits J true p (after J true (pre ++ [.call W0 "slide" n0 a0])) _ [] (by rw [hs]) (by rw [hs]) hn (Nat.le_of_eq hp)
    rw [hp, List.drop_length] at h3
    generalize runs J true (after J true (pre ++ [.call W0 "slide" n0 a0])) p = r1 at hq h1 h3 ⊢
    have hr : step J true r1 .job = { r1 with flag := false, queue := rest' } := by
      simp only [step, h3, List.nil_append]
    have hr' : runs J true r1 (.job :: b) = runs J true { r1 with flag := false, queue := rest' } b := by rw [← hr]; rfl
    rw [hr'] at hq ⊢
    exact flag_clear J true b _ rfl (hq.trans h1.symm)

end Pkg21StdlibMotion04
end SvelteRender
