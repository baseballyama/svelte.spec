/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the styles of a run in a reached state are the
  declarations of the `css` function of its configuration at the current progress.
-/
import SvelteRender.Pkg21StdlibMotion06Trace

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js Config Arg isWs cssWs Blank Tok Decl ValueSpells DeclSpells Spells cssText transition eff fadeDecls blurDecls flyDecls scaleDecls opacityOf)
open Pkg21StdlibMotion04 (slideDecls yProps xProps drawDecls drawLength)

variable {C : Ctx}

/-! ### ParseTransitionCss reads the declarations that a text spells -/

theorem parts_no {a : List Char} (h : ';' ∉ a) : parts a = [a] := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have hc : c ≠ ';' := fun e => h (e ▸ List.mem_cons_self)
    simp only [parts, ite_eq_right hc, ih fun m => h (List.mem_cons_of_mem _ m)]

theorem parts_semi {a : List Char} (h : ';' ∉ a) (r : List Char) : parts (a ++ ';' :: r) = a :: parts r := by
  induction a with
  | nil => simp [parts]
  | cons c a ih =>
    have hc : c ≠ ';' := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.cons_append, parts, ite_eq_right hc, ih fun m => h (List.mem_cons_of_mem _ m)]

theorem dropWhile_all {p : Char → Bool} {w : List Char} (h : ∀ c ∈ w, p c = true) (l : List Char) : (w ++ l).dropWhile p = l.dropWhile p := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left (h c List.mem_cons_self)]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem dropWhile_nil {p : Char → Bool} {w : List Char} (h : ∀ c ∈ w, p c = true) : w.dropWhile p = [] := by
  have := dropWhile_all h []; rwa [List.append_nil] at this

/-- White space around a text does not matter. (sec-parsetransitioncss, steps 2.b and 2.c) -/
theorem trim_around {w w' : List Char} (h : ∀ c ∈ w, isWs c = true) (h' : ∀ c ∈ w', isWs c = true) (l : List Char) : trim (w ++ l ++ w') = trim l := by
  unfold trim
  rw [List.append_assoc, dropWhile_all h, List.dropWhile_append]
  split
  · next e =>
    rw [List.isEmpty_iff] at e
    rw [e, dropWhile_nil h']
  · rw [List.reverse_append, dropWhile_all fun c hc => h' c (List.mem_reverse.1 hc)]

theorem trim_solid {l : List Char} (h : ∀ c ∈ l, isWs c = false) : trim l = l := by
  have d : ∀ l : List Char, (∀ c ∈ l, isWs c = false) → l.dropWhile isWs = l := fun l h => by
    cases l with
    | nil => rfl
    | cons c l => rw [List.dropWhile_cons, h c List.mem_cons_self]; rfl
  unfold trim
  rw [d l h, d _ fun c hc => h c (List.mem_reverse.1 hc), List.reverse_reverse]

theorem css_ws {c : Char} (h : cssWs c = true) : isWs c = true ∧ c ≠ ':' ∧ c ≠ ';' := by
  simp only [cssWs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide

theorem blank_ws {s : String} (h : Blank s) : ∀ c ∈ s.toList, isWs c = true := fun c hc => (css_ws (h c hc)).1

/-- The keyframe has exactly the declarations of the list, in order: the names, and values that are spellings of the
    pieces without white space around them. (sec-parsetransitioncss) -/
def Declares (J : Js) : List Decl → Kf → Prop
  | [], k => k = []
  | d :: l, k => ∃ v k', ValueSpells J d.2 v ∧ k = (d.1, String.ofList (trim v.toList)) :: k' ∧ Declares J l k'

/-- Declarations that ParseTransitionCss can read: names without white space, `:` and `;`, and values without
    `;`. (A computed value with a `;`, as in `url("a;b")`, would be cut: sec-parsetransitioncss splits at every `;`.) -/
def Clean (J : Js) (l : List Decl) : Prop :=
  ∀ d ∈ l, d.1.toList ≠ [] ∧ (∀ c ∈ d.1.toList, isWs c = false ∧ c ≠ ':' ∧ c ≠ ';') ∧ ∀ v, ValueSpells J d.2 v → ';' ∉ v.toList

theorem decl_part {J : Js} {d : Decl} {a : String} (h : DeclSpells J d a)
    (hc : d.1.toList ≠ [] ∧ (∀ c ∈ d.1.toList, isWs c = false ∧ c ≠ ':' ∧ c ≠ ';') ∧ ∀ v, ValueSpells J d.2 v → ';' ∉ v.toList) :
    ';' ∉ a.toList ∧ ∃ v, ValueSpells J d.2 v ∧ ∀ r, declsOf (a.toList :: r) = (d.1, String.ofList (trim v.toList)) :: declsOf r := by
  obtain ⟨w1, w2, w3, v, w4, h1, h2, h3, hv, h4, rfl⟩ := h
  obtain ⟨c1, c2, c3⟩ := hc
  have hcolon : (":" : String).toList = [':'] := rfl
  have e : (w1 ++ d.1 ++ w2 ++ ":" ++ w3 ++ v ++ w4).toList = (w1.toList ++ d.1.toList ++ w2.toList) ++ ':' :: (w3.toList ++ v.toList ++ w4.toList) := by
    simp only [String.toList_append, hcolon, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨?_, v, hv, fun r => ?_⟩
  · rw [e]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨⟨⟨fun m => (css_ws (h1 _ m)).2.2 rfl, fun m => (c2 _ m).2.2 rfl⟩, fun m => (css_ws (h2 _ m)).2.2 rfl⟩, by decide,
      ⟨fun m => (css_ws (h3 _ m)).2.2 rfl, c3 v hv⟩, fun m => (css_ws (h4 _ m)).2.2 rfl⟩
  · have hn : ∀ c ∈ w1.toList ++ d.1.toList ++ w2.toList, (c != ':') = true := fun c hc => by
      rw [bne_iff_ne]
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact (css_ws (h1 _ hc)).2.1
        · exact (c2 _ hc).2.1
      · exact (css_ws (h2 _ hc)).2.1
    have t : ((w1.toList ++ d.1.toList ++ w2.toList) ++ ':' :: (w3.toList ++ v.toList ++ w4.toList)).takeWhile (· != ':') = w1.toList ++ d.1.toList ++ w2.toList := by
      rw [List.takeWhile_append_of_pos hn]; simp
    have dr : ((w1.toList ++ d.1.toList ++ w2.toList) ++ ':' :: (w3.toList ++ v.toList ++ w4.toList)).dropWhile (· != ':') = ':' :: (w3.toList ++ v.toList ++ w4.toList) := by
      rw [dropWhile_all hn]; simp
    have ne : w1.toList ++ d.1.toList ++ w2.toList ≠ [] := fun h => c1 (by simp only [List.append_eq_nil_iff] at h; exact h.1.2)
    rw [e]
    unfold declsOf
    dsimp only
    rw [dr, t]
    dsimp only
    rw [ite_eq_right ne, trim_around (blank_ws h1) (blank_ws h2), trim_solid fun c hc => (c2 c hc).1, trim_around (blank_ws h3) (blank_ws h4), String.ofList_toList]
    cases r <;> rfl

/-- ParseTransitionCss of a CSS text of declarations gives these declarations. (sec-parsetransitioncss) -/
theorem parse_spells {J : Js} : ∀ (l : List Decl) (s : String), Clean J l → Spells J l s → Declares J l (parseCss s)
  | [], s, _, h => by
    have h : Blank s := h
    show parseCss s = []
    unfold parseCss
    rw [parts_no fun m => (css_ws (h _ m)).2.2 rfl]
    unfold declsOf
    dsimp only
    rw [dropWhile_nil fun c hc => by rw [bne_iff_ne]; exact (css_ws (h c hc)).2.1]
  | d :: l, s, hc, h => by
    obtain ⟨a, b, ha, rfl, hb⟩ := h
    obtain ⟨na, v, hv, e⟩ := decl_part ha (hc d List.mem_cons_self)
    rcases hb with ⟨rfl, rfl⟩ | ⟨b', rfl, hb⟩
    · refine ⟨v, [], hv, ?_, rfl⟩
      unfold parseCss
      rw [String.append_empty, parts_no na, e]; rfl
    · refine ⟨v, parseCss b', hv, ?_, parse_spells l b' (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hb⟩
      unfold parseCss
      rw [String.toList_append, String.toList_append, show (";" : String).toList = [';'] from rfl, List.cons_append, List.nil_append, parts_semi na, e]

/-- The pieces of a value contain no `;`, if the texts do not and numbers are written without it. -/
theorem value_clean {J : Js} (hJ : ∀ x, ';' ∉ (J.toStr x).toList) : ∀ (l : List Tok), (∀ s, (.text s ∈ l ∨ .base s ∈ l) → ';' ∉ s.toList) →
    ∀ v, ValueSpells J l v → ';' ∉ v.toList
  | [], _, v, h => by cases h; exact fun h => by cases h
  | t :: l, hl, v, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    rw [String.toList_append, List.mem_append, not_or]
    refine ⟨?_, value_clean hJ l (fun s hs => hl s (hs.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))) b hb⟩
    cases t with
    | text s => cases ha; exact hl _ (.inl List.mem_cons_self)
    | num d => cases ha; exact hJ d
    | comma =>
      obtain ⟨w, hw, rfl⟩ := ha
      rw [String.toList_append, List.mem_append, not_or]
      exact ⟨by decide, fun m => (css_ws (hw _ m)).2.2 rfl⟩
    | base s =>
      obtain ⟨w, hw, _, rfl⟩ := ha
      rw [String.toList_append, List.mem_append, not_or]
      exact ⟨hl s (.inr List.mem_cons_self), fun m => (css_ws (hw _ m)).2.2 rfl⟩

/-! ### The styles of a run -/

/-- The effect of a run at a time, for keyframes that satisfy `Q` at a progress: at the offset of a keyframe the
    keyframe of the current progress, and between two keyframes what Web Animations interpolates between them.
    (transition.run.css, sec-transitionkeyframes) -/
def Plays (C : Ctx) (cf : Cf) (tm : Tm) (T : Rat) (Q : Dbl → Kf → Prop) (k : Kf) : Prop :=
  let n := C.kf tm.dur + 1
  let q := tm.elapsed T * (n : Rat)
  (∃ i : Nat, i ≤ n ∧ q = (i : Rat) ∧ Q (progress C cf tm T) k) ∨
  ∃ i : Nat, i < n ∧ (i : Rat) < q ∧ q < ((i + 1 : Nat) : Rat) ∧ ∃ a b, k = C.mix a b (q - i) ∧
    Q (progAt C cf tm (frac ((i : Rat) / (n : Rat)))) a ∧ Q (progAt C cf tm (frac (((i + 1 : Nat) : Rat) / (n : Rat)))) b

/-- What sec-transition-run says about a run at the current time, with the keyframes `Q`: an aborted run has no
    styles; a run waits until its delay has elapsed, an intro without counterpart with the styles of
    `css(0, 1)`; then it plays from its start for its duration, from the progress `t1` to its target; after the end
    an animation and an intro have no styles, and the styles of an outro stay. (sec-transition-run) -/
def Follows (C : Ctx) (S : St) (x : Run) (cf : Cf) (Q : Dbl → Kf → Prop) : Prop :=
  match x.aborted with
  | some _ => runStyle C S x = []
  | none => match x.phase with
    | .task => False
    | .delay due => cf.immediate C = false ∧ due = x.req + (cf.num C "delay").val ∧ S.now < due ∧
        if x.intro && x.cp.isNone then Q (.zero false) (runStyle C S x) else runStyle C S x = []
    | .play tm => Timed C cf x tm ∧ tm.start ≤ S.now ∧ S.now < tm.start + tm.dur.val ∧ Plays C cf tm S.now Q (runStyle C S x)
    | .fin => ¬ (x.intro = true ∧ x.active = true) ∧ ∃ tm, Timed C cf x tm ∧ tm.start + tm.dur.val ≤ S.now ∧
        ((0 < tm.dur.val ∧ Q (progAt C cf tm (frac 1)) (runStyle C S x)) ∨
         (tm.dur.val ≤ 0 ∧ if x.intro then runStyle C S x = [] else Q (.zero false) (runStyle C S x)))

theorem Plays.imp {cf : Cf} {tm : Tm} {T : Rat} {Q Q' : Dbl → Kf → Prop} {k : Kf} (h : Plays C cf tm T Q k) (f : ∀ t k, Q t k → Q' t k) :
    Plays C cf tm T Q' k := by
  rcases h with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3, a, b, h4, h5, h6⟩
  · exact .inl ⟨i, h1, h2, f _ _ h3⟩
  · exact .inr ⟨i, h1, h2, h3, a, b, h4, f _ _ h5, f _ _ h6⟩

theorem Follows.imp {S : St} {x : Run} {cf : Cf} {Q Q' : Dbl → Kf → Prop} (h : Follows C S x cf Q) (f : ∀ t k, Q t k → Q' t k) : Follows C S x cf Q' := by
  unfold Follows at h ⊢
  split at h
  · exact h
  · split at h
    · exact h
    · refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      have := h.2.2.2
      split at this
      · next e => rw [ite_eq_left e]; exact f _ _ this
      · next e => rw [ite_eq_right e]; exact this
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp f⟩
    · obtain ⟨h1, tm, h2, h3, h4⟩ := h
      refine ⟨h1, tm, h2, h3, h4.imp (fun h => ⟨h.1, f _ _ h.2⟩) fun h => ⟨h.1, ?_⟩⟩
      have := h.2
      split at this
      · next e => rw [ite_eq_left e]; exact this
      · next e => rw [ite_eq_right e]; exact f _ _ this

theorem floor_cases {q : Rat} {n : Nat} (h0 : 0 ≤ q) (h1 : q ≤ (n : Rat)) :
    (∃ i : Nat, i ≤ n ∧ q = (i : Rat) ∧ q.floor.toNat = i) ∨ ∃ i : Nat, i < n ∧ (i : Rat) < q ∧ q < ((i + 1 : Nat) : Rat) ∧ q.floor.toNat = i := by
  have a1 : ((q.floor : Int) : Rat) ≤ q := Rat.floor_le _
  have a2 : q < ((q.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one _
  have a0 : 0 ≤ q.floor := Rat.le_floor_iff.2 (by simpa using h0)
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le a0
  rw [hi] at a1 a2
  have e1 : (((i : Nat) : Int) : Rat) = (i : Rat) := Rat.intCast_natCast i
  have e2 : (((i : Nat) : Int) + 1 : Int) = ((i + 1 : Nat) : Int) := by omega
  rw [e1] at a1
  rw [e2, Rat.intCast_natCast] at a2
  have hf : q.floor.toNat = i := by rw [hi]; rfl
  by_cases e : q = (i : Rat)
  · refine .inl ⟨i, ?_, e, hf⟩
    rw [e] at h1; exact Rat.natCast_le_natCast.1 h1
  · have lt : (i : Rat) < q := Rat.lt_of_le_of_ne a1 fun h => e h.symm
    exact .inr ⟨i, Rat.natCast_lt_natCast.1 (by grind), lt, a2, hf⟩

/-- The effect of the keyframes of a run at a time during its duration. (sec-transitionkeyframes) -/
theorem sample_plays (W : World) (cf : Cf) (tm : Tm) (T : Rat) (hc : cf.hasCss C.H = true) (h0 : tm.start ≤ T) (hd : 0 < tm.dur.val) :
    Plays C cf tm T (fun t k => k = frameAt C W cf t) (sample C (keyframes C W cf tm) (tm.elapsed T)) := by
  have hn : (0 : Rat) < ((C.kf tm.dur + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos _
  have e0 : 0 ≤ tm.elapsed T := by
    unfold Tm.elapsed
    dsimp only
    have : 0 ≤ (T - tm.start) / tm.dur.val := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.2 hd))
    split
    · exact this
    · decide
  have e1 : tm.elapsed T ≤ 1 := by
    unfold Tm.elapsed
    dsimp only
    split
    · next h => exact Rat.le_of_lt h
    · exact Rat.le_refl
  have q0 : 0 ≤ tm.elapsed T * ((C.kf tm.dur + 1 : Nat) : Rat) := Rat.mul_nonneg e0 (Rat.le_of_lt hn)
  have q1 : tm.elapsed T * ((C.kf tm.dur + 1 : Nat) : Rat) ≤ ((C.kf tm.dur + 1 : Nat) : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt hn)
    rwa [Rat.one_mul] at this
  have len : (keyframes C W cf tm).length - 1 = C.kf tm.dur + 1 := by unfold keyframes; simp [hc]
  have get : ∀ i, i ≤ C.kf tm.dur + 1 → (keyframes C W cf tm).getD i [] = frameAt C W cf (progAt C cf tm (frac ((i : Rat) / ((C.kf tm.dur + 1 : Nat) : Rat)))) := fun i hi => by
    unfold keyframes
    dsimp only
    rw [ite_eq_left hc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  unfold sample
  dsimp only
  rw [len]
  unfold Plays
  dsimp only
  rcases floor_cases q0 q1 with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3, h4⟩
  · rw [h3, ite_eq_left h2]
    refine .inl ⟨i, h1, h2, ?_⟩
    rw [get i h1]
    have : (i : Rat) / ((C.kf tm.dur + 1 : Nat) : Rat) = tm.elapsed T := by
      rw [← h2]; exact Rat.mul_div_cancel (Rat.ne_of_gt hn)
    rw [this]; rfl
  · rw [h4, ite_eq_right (Rat.ne_of_gt h2)]
    exact .inr ⟨i, h1, h2, h3, _, _, rfl, get i (by omega), get (i + 1) (by omega)⟩

/-- In every reached state, every run follows sec-transition-run with its configuration: the keyframes are the texts of
    its `css` function, read by ParseTransitionCss. -/
theorem run_follows {S : St} (h : Rest C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {cf : Cf} (hc : x.cf = some cf) (hcss : cf.hasCss C.H = true) :
    Follows C S x cf fun t k => ∃ W, k = frameAt C W cf t := by
  have p := (h.core.runs r x hx).phase
  unfold Follows
  cases ha : x.aborted with
  | some w => dsimp only; unfold runStyle; rw [ha]
  | none =>
    dsimp only
    unfold PhaseOk at p
    cases hp : x.phase with
    | task => exact h.begun r x hx ha hp
    | delay due =>
      rw [hp] at p
      obtain ⟨cf', W, h1, h2, h3, h4⟩ := p
      obtain rfl := Option.some.inj (hc.symm.trans h1)
      refine ⟨h2, h3, h.due r x due hx (by unfold Run.due; rw [ha, hp]), ?_⟩
      have e : runStyle C S x = x.frames.headD [] := by unfold runStyle; rw [ha, hp]
      rw [e, h4]
      split
      · refine ⟨W, ?_⟩; unfold firstFrame; rw [ite_eq_left hcss]; rfl
      · rfl
    | play tm =>
      rw [hp] at p
      obtain ⟨cf', W, h1, h2, h3, h4, h5⟩ := p
      obtain rfl := Option.some.inj (hc.symm.trans h1)
      refine ⟨h2, h3, h.due r x _ hx (by unfold Run.due; rw [ha, hp]), ?_⟩
      have e : runStyle C S x = sample C x.frames (tm.elapsed S.now) := by unfold runStyle; rw [ha, hp]
      rw [e, h5]
      exact (sample_plays W cf tm S.now hcss h3 h4).imp fun t k hk => ⟨W, hk⟩
    | fin =>
      rw [hp] at p
      obtain ⟨⟨cf', tm, h1, h2, h3, W, h4⟩, h5⟩ := p
      obtain rfl := Option.some.inj (hc.symm.trans h1)
      refine ⟨fun h => (by have := h5 h.1 h.2; rw [ha] at this; cases this), tm, h2, h3, ?_⟩
      have e : runStyle C S x = x.frames.getLastD [] := by unfold runStyle; rw [ha, hp]
      rw [e]
      rcases h4 with ⟨h4, h6⟩ | ⟨h4, h6⟩
      · refine .inl ⟨h4, W, ?_⟩
        rw [h6]
        unfold keyframes
        dsimp only
        have hn : ((C.kf tm.dur + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (C.kf tm.dur)
        rw [ite_eq_left hcss, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, Rat.div_def, Rat.mul_inv_cancel _ hn]
      · refine .inr ⟨h4, ?_⟩
        rw [h6]
        split
        · rfl
        · refine ⟨W, ?_⟩; unfold firstFrame; rw [ite_eq_left hcss]; rfl

/-- The keyframe of a CSS text of the declarations. (sec-parsetransitioncss) -/
def Shows (J : Js) (l : List Decl) (k : Kf) : Prop := ∃ s, Spells J l s ∧ k = parseCss s

theorem Shows.declares {J : Js} {l : List Decl} {k : Kf} (h : Shows J l k) (hc : Clean J l) : Declares J l k := by
  obtain ⟨s, hs, rfl⟩ := h; exact parse_spells l s hc hs

/-- A configuration of the library whose `css(t, u)` returns, whatever the page is then, a CSS text of the
    declarations `l t u`. (sec-transition-configuration) -/
def CssIs (J : Js) (c : Config) (l : Dbl → Dbl → List Decl) : Prop := ∀ W t u, ∃ s, cssText J W c [.num t, .num u] = some s ∧ Spells J (l t u) s

theorem CssIs.has {c : Config} {l : Dbl → Dbl → List Decl} (h : CssIs C.J c l) : (Cf.lib c).hasCss C.H = true := by
  obtain ⟨s, hs, _⟩ := h (C.world (mount C fun _ => [])) one one
  unfold cssText at hs
  unfold Cf.hasCss
  split at hs
  · next e => dsimp only; rw [e]
  · cases hs

/-- The run of a configuration of the library follows sec-transition-run with the declarations of its `css` at
    (*t*, 1 - *t*). (sec-transition-run) -/
theorem lib_follows {S : St} (h : Rest C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {c : Config} (hc : x.cf = some (.lib c)) {l : Dbl → Dbl → List Decl}
    (hl : CssIs C.J c l) : Follows C S x (.lib c) fun t k => Shows C.J (l t (one.sub t)) k :=
  (run_follows h hx hc hl.has).imp fun t k ⟨W, hk⟩ => by
    obtain ⟨s, hs, sp⟩ := hl W t (one.sub t)
    refine ⟨s, sp, ?_⟩
    rw [hk]; unfold frameAt Cf.css
    dsimp only
    rw [hs]; rfl

/-! ### The functions of the module -/

/-- The declarations of the `css` function of each function of the module, for the parameters `g` given to it
    (sec-svelte-transition). `W` is the page at the time of the call of the function. -/
def libDecls (J : Js) (W : World) (n : Nat) (g : String → Val) (t u : Dbl) : LibFn → List Decl
  | .fade => fadeDecls J W n t
  | .blur => blurDecls J W n (eff "blur" g) u
  | .fly => flyDecls J W n (eff "fly" g) t u
  | .slide => if eff "slide" g "axis" = .str "y" then slideDecls J W n yProps "min-height" t else slideDecls J W n xProps "min-width" t
  | .scale => scaleDecls J W n (eff "scale" g) u
  | .draw => drawDecls (drawLength J W n) u

theorem lib_css (J : Js) (W : World) (n : Nat) (g : String → Val) (f : LibFn) {c : Config} (h : transition J W f.name n (.obj g) = some c) :
    CssIs J c fun t u => libDecls J W n g t u f := fun W' t u => by
  have key : ∃ c', transition J W f.name n (.obj g) = some c' ∧ ∃ s, cssText J W' c' [.num t, .num u] = some s ∧ Spells J (libDecls J W n g t u f) s := by
    cases f with
    | fade => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion03.fade_css J W n g t (.num u); exact ⟨c', h1, h2 W'⟩
    | blur => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion03.blur_css J W n g (.num t) u; exact ⟨c', h1, h2 W'⟩
    | fly => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion03.fly_css J W n g t u; exact ⟨c', h1, h2 W'⟩
    | scale => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion03.scale_css J W n g (.num t) u; exact ⟨c', h1, h2 W'⟩
    | slide => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion04.slide_css_axis J W n (.obj g) (by simp); exact ⟨c', h1, h2 t (.num u) W'⟩
    | draw => obtain ⟨c', h1, h2⟩ := Pkg21StdlibMotion04.draw_css J W n (.obj g) (by simp); exact ⟨c', h1, h2 (.num t) u W'⟩
  obtain ⟨c', h1, h2⟩ := key
  obtain rfl := Option.some.inj (h.symm.trans h1)
  exact h2

end Pkg21StdlibMotion06
end SvelteRender
