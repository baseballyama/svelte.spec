/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: MergeTweenOptions (sec-mergetweenoptions), the constructor and the accessors
  of `Tween` (sec-tween-constructor, sec-tween-accessors).
-/
import SvelteStdlib.Pkg21StdlibMotion09Inv

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState timeClip)

/-! ### Objects -/

theorem has_cons (p : String × OVal) (o : Props) (k : String) : Props.has (p :: o) k = (p.1 == k || Props.has o k) := rfl

theorem get_cons (p : String × OVal) (o : Props) (k : String) :
    Props.get (p :: o) k = if Props.has o k then Props.get o k else if p.1 == k then p.2 else .undef := by
  simp only [Props.get, List.reverse_cons, List.find?_append]
  cases h : o.reverse.find? (fun p => p.1 == k) with
  | none =>
    have : Props.has o k = false := by
      rw [List.find?_eq_none] at h
      rw [Props.has, List.any_eq_false]; intro x hx; exact h x (by simpa using hx)
    simp only [this]; cases hp : (p.1 == k) <;> simp [hp]
  | some q =>
    have : Props.has o k = true := by
      rw [Props.has, List.any_eq_true]
      exact ⟨q, by simpa using List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    simp [this]

theorem get_none {o : Props} {k : String} (h : Props.has o k = false) : Props.get o k = .undef := by
  cases o with
  | nil => rfl
  | cons p o =>
    rw [has_cons, Bool.or_eq_false_iff] at h
    rw [get_cons]; simp [h.1, h.2]

theorem map_put (o : Props) (k : String) (v : OVal) (k' : String) :
    Props.has (o.map fun p => if p.1 == k then (k, v) else p) k' = Props.has o k' ∧
    Props.get (o.map fun p => if p.1 == k then (k, v) else p) k' =
      if k' = k then (if Props.has o k then v else .undef) else Props.get o k' := by
  induction o with
  | nil => simp [Props.has, Props.get]
  | cons p o ih =>
    have hh : Props.has (List.map (fun p => if p.1 == k then (k, v) else p) (p :: o)) k' = Props.has (p :: o) k' := by
      rw [List.map_cons, has_cons, has_cons, ih.1]
      by_cases hp : p.1 = k <;> simp [hp]
    refine ⟨hh, ?_⟩
    rw [List.map_cons, get_cons, ih.1, ih.2, get_cons, has_cons]
    by_cases hk : k' = k
    · subst hk
      cases ho : Props.has o k' <;> by_cases hp : p.1 = k' <;> simp [hp]
    · cases ho : Props.has o k'
      · by_cases hp : p.1 = k
        · simp [hp, hk, Ne.symm hk]
        · simp [hp, hk]
      · simp [hk]

theorem get_put (o : Props) (k : String) (v : OVal) (k' : String) : (put o k v).get k' = if k' = k then v else Props.get o k' := by
  unfold put
  split
  · rename_i h
    rw [(map_put o k v k').2]; simp [h]
  · simp only [Props.get, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.find?_cons]
    by_cases hk : k' = k
    · subst hk; simp
    · have : (k == k') = false := by simpa using Ne.symm hk
      simp [this, hk]

/-- The object spread: a property of the copied object wins, whatever its value, `undefined` included. (sec-mergetweenoptions step 2) -/
theorem get_spread (m o : Props) (k : String) : (spread m o).get k = if Props.has o k then Props.get o k else m.get k := by
  induction o generalizing m with
  | nil => simp [spread, Props.has]
  | cons p o ih =>
    have := ih (put m p.1 p.2)
    rw [spread, List.foldl_cons]
    rw [spread] at this
    rw [this, get_put, get_cons, has_cons]
    cases ho : Props.has o k
    · by_cases hp : k = p.1
      · subst hp; simp
      · simp [hp, Ne.symm hp]
    · simp

/-- The option `k` of a `set`: that of the options passed to it if they have the property, or else that of the constructor's options object.
    (sec-mergetweenoptions) -/
def chosen (defaults options : Props) (k : String) : OVal := if options.has k then options.get k else defaults.get k

theorem merged_get (d o : Props) (k : String) : (spread (spread [] d) o).get k = chosen d o k := by
  rw [get_spread, get_spread, chosen]
  cases h : d.has k
  · simp only [get_none h]; rfl
  · simp

/-- What MergeTweenOptions gives, option by option. (sec-mergetweenoptions) -/
theorem merge_eq (d o : Props) : merge d o =
    ⟨(chosen d o "delay").or (.num (litD 0 0)), (chosen d o "duration").or (.num (litD 400 0)), (chosen d o "easing").or (.fn linear),
      match chosen d o "interpolate" with | .undef => none | v => some v⟩ := by
  simp only [merge, merged_get]
  rfl

/-! ### Requirements -/

/-- Whether an operation changes the constructor's options object. (sec-tween-constructor) -/
def Op.isDefaults : Op → Bool
  | .defaults _ => true
  | _ => false

theorem frame_slots {now : Dbl} {l : List Nat} {w w' : St} (I : Inv w) (e : runFrame callback now l w = some w') :
    w'.obj.tgt = w.obj.tgt ∧ w'.obj.defaults = w.obj.defaults ∧ w'.obj.proms = w.obj.proms ∧ w'.tasks.length = w.tasks.length := by
  have := runFrame_ind (cb := callback) (now := now)
    (P := fun x => Inv x ∧ x.obj.tgt = w.obj.tgt ∧ x.obj.defaults = w.obj.defaults ∧ x.obj.proms = w.obj.proms ∧ x.tasks.length = w.tasks.length)
    (fun x y i p q => ⟨inv_task p.1 q, by
      rcases turn p.1 q with ⟨rfl, _⟩ | ⟨t, _, _, _, rfl⟩ | ⟨t, g, F⟩
      · exact p.2
      · exact p.2
      · rw [F.tgt, F.defaults, F.proms, F.len]; exact p.2⟩) l w w' ⟨I, rfl, rfl, rfl, rfl⟩ e
  exact this.2

theorem set_defaults (w : St) (now : Dbl) (v : Val) (o : Props) : (set w now v o).obj.defaults = w.obj.defaults := by
  simp only [set]; split <;> rfl

theorem defaults_kept {w w' : St} (I : Inv w) {ops : List Op} (hd : ∀ op ∈ ops, op.isDefaults = false) (e : run w ops = some w') :
    w'.obj.defaults = w.obj.defaults := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    rw [ih (inv_step I h1) (fun o ho => hd o (by simp [ho])) h2]
    have := hd op (by simp)
    cases op with
    | set now v o => cases h1; exact set_defaults ..
    | assign a now v => cases a <;> cases h1; rfl; exact set_defaults ..
    | read a => cases h1; rfl
    | defaults o => cases this
    | frame now l =>
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨w2, h1, h⟩ := h1
      cases h; exact (frame_slots I h1).2.1

/-- lib.motion.tween.options-merge: after the constructor's options object got the properties `d`, whatever else the program does without
    changing the object again, a `set` with the options `o` uses for each option the value of `o` if `o` has the property, else that of
    `d` (not of the object at the construction), and the default if that value is `undefined`. Those are the options that step 5 looks at, and
    those of the movement that the `set` creates. -/
theorem tween_options_merge {w h : St} (R : Reach w) {d : Props} {ops : List Op} (hd : ∀ op ∈ ops, op.isDefaults = false)
    (e : run w (.defaults d :: ops) = some h) (now : Dbl) (v : Val) (o : Props) :
    let opts : Opts :=
      ⟨(chosen d o "delay").or (.num (litD 0 0)), (chosen d o "duration").or (.num (litD 400 0)), (chosen d o "easing").or (.fn linear),
        match chosen d o "interpolate" with | .undef => none | v => some v⟩
    (immediate opts h.obj.cur = true → (read (set h now v o) .current = v ∧ (set h now v o).obj.mine = [])) ∧
    (immediate opts h.obj.cur = false →
      ((set h now v o).tasks[h.tasks.length]?).map (·.cb) =
        some ⟨now.add opts.delay.toNum, v, opts.duration, opts.easing, opts.interpolate, none⟩) := by
  obtain ⟨w1, x, h1, h2⟩ := run_cons e
  have I := R.inv
  have hdef : h.obj.defaults = d := by
    rw [defaults_kept (inv_step I h1) hd h2]; cases h1; rfl
  have I' := inv_run I e
  intro opts
  have ho : merge h.obj.defaults o = opts := by rw [hdef, merge_eq]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have S := set_immediate I' (now := now) (v := v) (o := o) (by rw [ho]; exact hi)
    exact ⟨by simp [read, accessor, S.obj], by simp [S.obj]⟩
  · have S := set_added (w := h) (now := now) (v := v) (o := o) (by rw [ho]; exact hi)
    rw [S.tasks]; simp [ho, moveOf]

/-- The options of a `set` for which neither the call nor the constructor's options object says anything (the property is missing or
    `undefined`). (sec-mergetweenoptions) -/
def Silent (w : St) (o : Props) (k : String) : Prop := chosen w.obj.defaults o k = .undef

/-- lib.motion.tween.defaults: a new `Tween` has the value as `current` and `target`; and in every state, for each option about which the options
    say nothing, the movement that `set` creates starts at the time of the `set` + 0, has the duration 400, an easing that gives its
    argument, or GetInterpolator. `tween_defaults_run` is what that makes of the frames. -/
theorem tween_defaults (v0 : Val) (o0 : Props) :
    read (construct v0 o0) .current = v0 ∧ read (construct v0 o0) .target = v0 ∧
    ∀ {w : St} {now : Dbl} {v : Val} {o : Props}, immediate (merge w.obj.defaults o) w.obj.cur = false →
      ∃ m, ((set w now v o).tasks[w.tasks.length]?).map (·.cb) = some m ∧ m.value = v ∧
        (Silent w o "delay" → m.start = now.add (litD 0 0)) ∧
        (Silent w o "duration" → ∀ a b, callDur m.dur a b = some (litD 400 0)) ∧
        (Silent w o "easing" → ∀ t, callEase m.ease t = some t) ∧
        (Silent w o "interpolate" → ∀ a b, callIp m.ip a b = (getInterpolator a b).map fun f t => some (f t)) := by
  refine ⟨rfl, rfl, fun {w now v o} hi => ?_⟩
  have S := set_added (w := w) (now := now) (v := v) (o := o) hi
  refine ⟨moveOf (merge w.obj.defaults o) now v, by rw [S.tasks]; simp, rfl, fun h => ?_, fun h a b => ?_, fun h t => ?_, fun h a b => ?_⟩ <;>
    (simp only [Silent] at h; simp only [moveOf, merge_eq, h]; rfl)

/-- With no option at all, and a value that is not nullish, a `set` starts a movement. (lib.motion.tween.defaults) -/
theorem default_moves {w : St} {o : Props} (hd : Silent w o "duration") (hc : w.obj.cur.nullish = false) :
    immediate (merge w.obj.defaults o) w.obj.cur = false := by
  simp only [Silent] at hd
  simp only [immediate, merge_eq, hd, hc, Bool.false_and, Bool.or_false, OVal.or, OVal.isZero]
  decide +kernel

/-- lib.motion.tween.current-readonly: among the accessors exactly `current` has no setter; an assignment of it throws a TypeError, and no
    other one does; it changes nothing, and every program has the same results after it as without it. -/
theorem tween_current_readonly (w : St) (now : Dbl) (v : Val) :
    (∀ a, (accessor a).set = none ↔ a = .current) ∧
    (∀ a, (∃ w', step w (.assign a now v) = some (w', .typeError)) ↔ a = .current) ∧
    ∀ ops, run w (.assign .current now v :: ops) = run w ops ∧ outs w (.assign .current now v :: ops) = .typeError :: outs w ops := by
  refine ⟨fun a => ?_, fun a => ?_, fun ops => ⟨rfl, rfl⟩⟩ <;> cases a <;> simp [accessor, step]

/-- lib.motion.tween.target-setter: an assignment of `target` and a call `set(v)` without options leave the same state, promises of the
    earlier calls and frame tasks included, and every program that follows has the same results. The same state has: `target` is `v`; with a
    constructor's duration of 0, or a nullish `current` without an `interpolate` option, `current` is `v` and nothing moves; else
    `current` stays and there is one more movement, to `v`, with the options of the constructor's object. -/
theorem tween_target_setter {w : St} (R : Reach w) (now : Dbl) (v : Val) :
    (∀ ops, run w (.assign .target now v :: ops) = run w (.set now v [] :: ops) ∧
      (outs w (.assign .target now v :: ops)).tail = (outs w (.set now v [] :: ops)).tail) ∧
    ∃ w', step w (.assign .target now v) = some (w', .none) ∧ read w' .target = v ∧
      (immediate (merge w.obj.defaults []) w.obj.cur = true → read w' .current = v ∧ w'.obj.mine = []) ∧
      (immediate (merge w.obj.defaults []) w.obj.cur = false → read w' .current = read w .current ∧
        w'.obj.mine = w.obj.mine ++ [w.tasks.length] ∧
        (w'.tasks[w.tasks.length]?).map (·.cb) = some (moveOf (merge w.obj.defaults []) now v)) := by
  refine ⟨fun ops => ⟨rfl, rfl⟩, set w now v [], rfl, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [set]; split <;> rfl
  · have S := set_immediate R.inv (now := now) (v := v) h
    exact ⟨by simp [read, accessor, S.obj], by simp [S.obj]⟩
  · have S := set_added (now := now) (v := v) h
    exact ⟨by simp [read, accessor, S.obj], by simp [S.obj], by rw [S.tasks]; simp⟩

end Pkg21StdlibMotion09
end SvelteStdlib
