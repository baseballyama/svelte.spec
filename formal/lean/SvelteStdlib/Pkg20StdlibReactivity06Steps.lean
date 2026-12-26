/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: every execution is a sequence of
  small steps (`Steps`).

  `exec`, `flush` and `run` are functions with nested calls. `Steps E w w'` says that `w'` is reached from
  `w` by steps that each change one thing, with the condition under which the functions make it. The
  invariants of Pkg20StdlibReactivity06Inv.lean are proved by induction on `Steps`; `run_steps` says that
  they hold for the functions that the command runs.
-/
import SvelteStdlib.Pkg20StdlibReactivity06

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

/-- The render effects of the record `s` that are alive. -/
def Core.liveOf (c : Core) (s : Nat) : Nat := (c.live.map (·.2)).count s

/-- A run in progress without `noted`. -/
def Frame.bare (f : Frame) : Rx × (Bool × (Sig → Nat)) × List (Sig × Nat) := (f.rx, (f.runes, f.start), f.reads)

/-- A change that no invariant looks at: values, versions, dependencies and reads stay, and [[Count]] changes
    with the number of live render effects and queued tasks of each record. -/
structure Quiet (c c' : Core) : Prop where
  sver : c'.sver = c.sver
  vars : c'.vars = c.vars
  ders : ∀ d, (c'.ders d).val = (c.ders d).val ∧ (c'.ders d).ver = (c.ders d).ver ∧ (c'.ders d).deps = (c.ders d).deps
  effs : c'.effs = c.effs
  frames : c'.frames.map Frame.bare = c.frames.map Frame.bare
  bal : ∀ s, c.count s = c.liveOf s + c.tasks.count s → c'.count s = c'.liveOf s + c'.tasks.count s

/-- The call of `start` really happened: the code of `start`, applied to `args`, ran untracked, did `inner`
    and completed with `r`. -/
def Ran (E : Env) (s : Nat) (args : List Val) (inner : List Ev) (r : Res) : Prop :=
  ∃ n w w', w.c.untracking = true ∧ (lvl E n).call (E.start s args) w = (r, w') ∧ w'.tr = w.tr ++ inner

/-- What a call of *subscribe* does (steps 2.a to 2.d). In the server variant, or untracked: nothing. Otherwise the run
    of ActiveReaction gets the dependency on [[VersionSource]] and no other, and `start` is called, with the argument
    *update*, exactly if [[Count]] is 0. -/
def SubOK (E : Env) (pre : Core) (s : Nat) (inner : List Ev) (r : Res) (post : Core) : Prop :=
  ((E.variant = .server ∨ pre.active = none) → inner = [] ∧ r = .ok .undef ∧ post = pre) ∧
  (E.variant = .client → pre.active ≠ none →
    post.untracking = pre.untracking ∧ post.frames = (pre.record (.ver s)).frames ∧
    (pre.count s = 0 → ∃ inner' r', inner = inner' ++ [.started s [.update s] inner' r'] ∧ Ran E s [.update s] inner' r') ∧
    (pre.count s ≠ 0 → inner = [] ∧ r = .ok .undef))

/-- What a call of *update* does (step 2.c.i.1). -/
def UpdOK (pre : Core) (s : Nat) (r : Res) (post : Core) : Prop :=
  (pre.blocked = true → r = .error .unsafeMutation ∧ post = pre) ∧
  (pre.blocked = false → r = .ok .undef ∧ post = pre.bump s)

/-- The events without a condition of their own. -/
def Ev.plain : Ev → Prop
  | .called _ | .overflow | .acted _ | .destroyed _ | .hosted _ _ => True
  | _ => False

inductive Steps (E : Env) (w0 : St) : St → Prop where
  | refl : Steps E w0 w0
  | quiet {w} (g : Core → Core) : Steps E w0 w → Quiet w.c (g w.c) → Steps E w0 (w.on g)
  | record {w} (x : Sig) : Steps E w0 w → Steps E w0 (w.on (·.record x))
  | push {w} (x : Rx) (b : Bool) : Steps E w0 w → w.c.running x = false →
      (∀ e, x = .eff e → e < w.c.effs.length) → Steps E w0 (w.push x b)
  | commitEff {w f fs} (e : Nat) (r : Res) (u : Bool) : Steps E w0 w → w.c.frames = f :: fs → f.rx = .eff e →
      Steps E w0 ((w.on (·.commitEff e u)).emit (.ended (.eff e) r))
  | commitDer {w f fs} (d : Nat) (r : Res) (u : Bool) : Steps E w0 w → w.c.frames = f :: fs → f.rx = .der d →
      Steps E w0 ((w.on (·.commitDer d r u)).emit (.ended (.der d) r))
  | wrote {w} (x : Nat) (v : Val) : Steps E w0 w →
      Steps E w0 ((w.on fun c => { c with vars := put c.vars x (v, (c.vars x).2 + 1) }).emit (.wrote x))
  | updated {w} (s : Nat) : Steps E w0 w → w.c.blocked = false →
      Steps E w0 ((w.on (·.bump s)).emit (.updated w.c s (.ok .undef) (w.c.bump s)))
  | refused {w} (s : Nat) : Steps E w0 w → w.c.blocked = true →
      Steps E w0 (w.emit (.updated w.c s (.error .unsafeMutation) w.c))
  | subscribed {wp w} (s : Nat) (inner : List Ev) (r : Res) : Steps E w0 wp → Steps E w0 w → w.tr = wp.tr ++ inner →
      SubOK E wp.c s inner r w.c → Steps E w0 (w.emit (.subscribed wp.c s inner r w.c))
  | started {w} (s : Nat) (inner : List Ev) (r : Res) : Steps E w0 w → E.variant = .client →
      Ran E s [.update s] inner r → Steps E w0 (w.emit (.started s [.update s] inner r))
  | released {w} (s : Nat) (f : Option Val) : Steps E w0 w →
      Steps E w0 ((w.on fun c => { c with stop := put c.stop s none }.bump s).emit (.released s f))
  | plain {w} (ev : Ev) : Steps E w0 w → ev.plain → Steps E w0 (w.emit ev)
  | create {w} (b : Code) : Steps E w0 w →
      Steps E w0 (w.on fun c => { c with effs := c.effs ++ [⟨b, true, false, []⟩] })
  | kill {w} (e : Nat) : Steps E w0 w →
      Steps E w0 (w.on fun c => { c with effs := c.effs.modify e fun x => { x with alive := false } })

variable {E : Env}

theorem Steps.trans {a b c : St} (h1 : Steps E a b) (h2 : Steps E b c) : Steps E a c := by
  induction h2 with
  | refl => exact h1
  | quiet g _ q ih => exact .quiet g ih q
  | record x _ ih => exact .record x ih
  | push x b _ h h' ih => exact .push x b ih h h'
  | commitEff e r u _ h1 h2 ih => exact .commitEff e r u ih h1 h2
  | commitDer d r u _ h1 h2 ih => exact .commitDer d r u ih h1 h2
  | wrote x v _ ih => exact .wrote x v ih
  | updated s _ h ih => exact .updated s ih h
  | refused s _ h ih => exact .refused s ih h
  | subscribed s i r _ _ h1 h2 ih1 ih2 => exact .subscribed s i r ih1 ih2 h1 h2
  | started s i r _ h1 h2 ih => exact .started s i r ih h1 h2
  | released s f _ ih => exact .released s f ih
  | plain ev _ h ih => exact .plain ev ih h
  | create b _ ih => exact .create b ih
  | kill e _ ih => exact .kill e ih

/-- The trace only grows. -/
theorem Steps.prefix {a b : St} (h : Steps E a b) : a.tr <+: b.tr := by
  have app : ∀ {l l' : List Ev} {e}, l <+: l' → l <+: l' ++ [e] := fun h => h.trans (List.prefix_append _ _)
  induction h with
  | refl => exact List.prefix_refl _
  | quiet g _ q ih => exact ih
  | record x _ ih => exact ih
  | push x b _ _ _ ih => exact app ih
  | commitEff e r u _ h1 h2 ih => exact app ih
  | commitDer d r u _ h1 h2 ih => exact app ih
  | wrote x v _ ih => exact app ih
  | updated s _ h ih => exact app ih
  | refused s _ h ih => exact app ih
  | subscribed s i r _ _ h1 h2 ih1 ih2 => exact app ih2
  | started s i r _ h1 h2 ih => exact app ih
  | released s f _ ih => exact app ih
  | plain ev _ h ih => exact app ih
  | create b _ ih => exact ih
  | kill e _ ih => exact ih

theorem Steps.append {a b : St} (h : Steps E a b) : b.tr = a.tr ++ b.tr.drop a.tr.length := by
  obtain ⟨t, ht⟩ := h.prefix
  rw [← ht]; simp

/-- Effects are only added. -/
theorem Steps.effs_length {a b : St} (h : Steps E a b) : a.c.effs.length ≤ b.c.effs.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | quiet g _ q ih => exact Nat.le_trans ih (Nat.le_of_eq (by simp [St.on, q.effs]))
  | record x _ ih => exact Nat.le_trans ih (by simp only [St.on, Core.record]; split <;> exact Nat.le_refl _)
  | push x b _ _ _ ih => exact ih
  | commitEff e r u _ h1 h2 ih => exact Nat.le_trans ih (by simp [St.on, St.emit, Core.commitEff, h1])
  | commitDer d r u _ h1 h2 ih => exact Nat.le_trans ih (by simp [St.on, St.emit, Core.commitDer, h1])
  | wrote x v _ ih => exact ih
  | updated s _ h ih => exact ih
  | refused s _ h ih => exact ih
  | subscribed s i r _ _ h1 h2 ih1 ih2 => exact ih2
  | started s i r _ h1 h2 ih => exact ih
  | released s f _ ih => exact ih
  | plain ev _ h ih => exact ih
  | create b _ ih => exact Nat.le_trans ih (by simp [St.on])
  | kill e _ ih => exact Nat.le_trans ih (by simp [St.on])

/-! ### Quiet changes -/

theorem Quiet.untracking (c : Core) (b : Bool) : Quiet c { c with untracking := b } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩

theorem Quiet.note (c : Core) (d : Nat) : Quiet c (c.note d) := by
  unfold Core.note
  split
  · exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩
  · refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, ?_, fun _ h => h⟩
    cases h : c.frames <;> simp [onTop, Frame.bare]

theorem setConn_ders (c : Core) (d : Nat) (b : Bool) (i : Nat) : ((c.setConn d b).ders i).val = (c.ders i).val ∧
    ((c.setConn d b).ders i).ver = (c.ders i).ver ∧ ((c.setConn d b).ders i).deps = (c.ders i).deps := by
  unfold Core.setConn put
  by_cases h : i = d <;> simp [h]

theorem Quiet.setConn (c : Core) (d : Nat) (b : Bool) : Quiet c (c.setConn d b) :=
  ⟨rfl, rfl, setConn_ders c d b, rfl, rfl, fun _ h => h⟩

theorem Quiet.trans {a b c : Core} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨h2.sver.trans h1.sver, h2.vars.trans h1.vars,
   fun d => ⟨(h2.ders d).1.trans (h1.ders d).1, (h2.ders d).2.1.trans (h1.ders d).2.1, (h2.ders d).2.2.trans (h1.ders d).2.2⟩,
   h2.effs.trans h1.effs, h2.frames.trans h1.frames, fun s h => h2.bal s (h1.bal s h)⟩

theorem filter_count (l : List (Rx × Nat)) (x : Rx) (s : Nat) :
    (l.map (·.2)).count s = ((l.filter (·.1 ≠ x)).map (·.2)).count s + ((l.filter (·.1 = x)).map (·.2)).count s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 = x <;> simp only [List.map_cons, List.count_cons, List.filter_cons, h, ih, ne_eq,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem Quiet.dropOwned (c : Core) (x : Rx) : Quiet c (c.dropOwned x) := by
  refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun s h => ?_⟩
  have := filter_count c.live x s
  simp only [Core.dropOwned, Core.liveOf, Core.owned, List.count_append] at *
  omega

theorem Quiet.disconnect (c : Core) (d : Nat) : Quiet c (c.disconnect d) := by
  refine ⟨rfl, rfl, setConn_ders c d false, rfl, rfl, fun s h => ?_⟩
  have := filter_count c.live (.der d) s
  simp only [Core.disconnect, Core.setConn, Core.liveOf, Core.owned, List.count_append] at *
  omega

theorem Quiet.refl (c : Core) : Quiet c c := Quiet.untracking c c.untracking

theorem Quiet.settle (E : Env) (c : Core) : Quiet c (c.settle E) := by
  unfold Core.settle
  generalize c.reach E.nd c.roots = l
  generalize List.range E.nd = ds
  induction ds generalizing c with
  | nil => exact Quiet.refl c
  | cons d ds ih =>
    simp only [List.foldl_cons]
    split
    · exact (Quiet.disconnect c d).trans (ih _)
    · exact ih _

theorem Quiet.attach (c : Core) (x : Rx) (s : Nat) : Quiet c (c.attach x s) := by
  refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun s' h => ?_⟩
  simp only [Core.attach, Core.liveOf, List.map_append, List.count_append, put, List.map_cons, List.map_nil, List.count_cons, List.count_nil] at *
  by_cases hs : s' = s
  · subst hs; simp; omega
  · have : (s == s') = false := by simpa using fun h => hs h.symm
    simp [hs, this]; omega

theorem Quiet.setStop (c : Core) (s : Nat) (v : Val) : Quiet c (c.setStop s v) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩

theorem Quiet.exts (c : Core) (x : Nat) (v : Val) : Quiet c { c with exts := put c.exts x v } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩

theorem Quiet.susp (c : Core) (l : List (Nat × Nat)) : Quiet c { c with susp := l } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩

theorem Quiet.task (c : Core) (s : Nat) (ts : List Nat) (h : c.tasks = s :: ts) :
    Quiet c { c with tasks := ts, count := put c.count s (c.count s - 1) } := by
  refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun s' hc => ?_⟩
  simp only [h, Core.liveOf, List.count_cons, put] at *
  by_cases hs : s' = s
  · subst hs; simp at *; omega
  · have : (s == s') = false := by simpa using fun h => hs h.symm
    simp [hs, this] at *; omega

/-! ### The runs in progress during a call -/

/-- After code has run, the runs in progress are the same, and that of ActiveReaction may have read more; if the code
    ran untracked, not even that. -/
structure Same (c c' : Core) : Prop where
  untracking : c'.untracking = c.untracking
  silent : c.untracking = true → c'.frames = c.frames
  nil : c.frames = [] → c'.frames = []
  cons : ∀ f fs, c.frames = f :: fs → ∃ f', c'.frames = f' :: fs ∧ f'.rx = f.rx ∧ f'.runes = f.runes

theorem Same.of_eq {c c' : Core} (h1 : c'.untracking = c.untracking) (h2 : c'.frames = c.frames) : Same c c' :=
  ⟨h1, fun _ => h2, fun h => h2.trans h, fun f _ h => ⟨f, h2.trans h, rfl, rfl⟩⟩

theorem Same.refl (c : Core) : Same c c := .of_eq rfl rfl

theorem Same.trans {a b c : Core} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  refine ⟨h2.untracking.trans h1.untracking, fun h => ?_, fun h => h2.nil (h1.nil h), fun f fs h => ?_⟩
  · exact (h2.silent (h1.untracking.trans h)).trans (h1.silent h)
  · obtain ⟨g, hg, r1, r2⟩ := h1.cons f fs h
    obtain ⟨k, hk, r3, r4⟩ := h2.cons g fs hg
    exact ⟨k, hk, r3.trans r1, r4.trans r2⟩

theorem onTop_same (c : Core) (g : Frame → Frame) (hg : ∀ f, (g f).rx = f.rx ∧ (g f).runes = f.runes) (h : c.untracking = false) :
    Same c { c with frames := onTop g c.frames } :=
  ⟨rfl, fun h' => (by rw [h] at h'; cases h'), fun h => by simp [h, onTop], fun f fs h => ⟨g f, by simp [h, onTop], hg f⟩⟩

theorem Same.record (c : Core) (x : Sig) : Same c (c.record x) := by
  unfold Core.record
  split
  · exact Same.refl c
  · next h =>
    exact onTop_same c _ (fun f => by unfold Frame.read; split <;> exact ⟨rfl, rfl⟩) (by simpa using h)

theorem Same.note (c : Core) (d : Nat) : Same c (c.note d) := by
  unfold Core.note
  split
  · exact Same.refl c
  · next h => exact onTop_same c _ (fun f => ⟨rfl, rfl⟩) (by simpa using h)

theorem settle_frames (E : Env) (c : Core) : (c.settle E).frames = c.frames ∧ (c.settle E).untracking = c.untracking := by
  unfold Core.settle
  generalize c.reach E.nd c.roots = l
  generalize List.range E.nd = ds
  induction ds generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    simp only [List.foldl_cons]
    split
    · exact ih _
    · exact ih _

/-- What holds for code that starts with `w` and ends with `w'`. -/
structure Good (E : Env) (w w' : St) : Prop where
  steps : Steps E w w'
  same : Same w.c w'.c

/-- What holds for an operation of the runtime: the runs in progress do not change. -/
structure Good' (E : Env) (w w' : St) : Prop where
  steps : Steps E w w'
  untracking : w'.c.untracking = w.c.untracking
  frames : w'.c.frames = w.c.frames

theorem Good.refl (w : St) : Good E w w := ⟨.refl, .refl _⟩
theorem Good'.refl (w : St) : Good' E w w := ⟨.refl, rfl, rfl⟩
theorem Good.trans {a b c : St} (h1 : Good E a b) (h2 : Good E b c) : Good E a c := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
theorem Good'.trans {a b c : St} (h1 : Good' E a b) (h2 : Good' E b c) : Good' E a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2, h2.3.trans h1.3⟩
theorem Good'.good {a b : St} (h : Good' E a b) : Good E a b := ⟨h.1, .of_eq h.2 h.3⟩

structure Lvl.OK (E : Env) (L : Lvl) : Prop where
  call : ∀ b w, Good E w (L.call b w).2
  refresh : ∀ d w, Good' E w (L.refresh d w)
  connect : ∀ d w, Good' E w (L.connect d w).2

theorem Quiet.host (c : Core) (h : Pkg20StdlibReactivity07.Host Val) : Quiet c { c with host := h } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ h => h⟩

/-- A quiet change of the state. -/
theorem quiet' {w : St} (g : Core → Core) (h : Quiet w.c (g w.c)) (h1 : (g w.c).untracking = w.c.untracking)
    (h2 : (g w.c).frames = w.c.frames) : Good' E w (w.on g) := ⟨.quiet g .refl h, h1, h2⟩

theorem browser_good (op : Pkg20StdlibReactivity07.HostOp Val) (w : St) : Good' E w (w.browser op) :=
  ⟨.plain _ (.quiet _ .refl (Quiet.host w.c (op.apply w.c.host))) trivial, rfl, rfl⟩

theorem each_good {α : Type} (g : α → Act) (h : ∀ a w, Good' E w (g a w).2) : ∀ l w, Good' E w (each g l w).2
  | [], w => .refl w
  | a :: l, w => by
    unfold each
    have := h a w
    split
    · next heq => rw [heq] at this; exact this.trans (each_good g h l _)
    · next heq => rw [heq] at this; exact this

theorem write_good (x : Nat) (v : Val) (w : St) : Good' E w (write x v w).2 := by
  unfold write
  split
  · exact .refl w
  · split
    · exact .refl w
    · exact ⟨.wrote x v .refl, rfl, rfl⟩

theorem callVal_good (f : Val) (w : St) : Good' E w (callVal f w).2 := by
  unfold callVal
  split
  · unfold update
    split
    · next h => exact ⟨.refused _ .refl h, rfl, rfl⟩
    · next h => exact ⟨.updated _ .refl (by simpa using h), rfl, rfl⟩
  · exact ⟨.plain _ .refl trivial, rfl, rfl⟩
  · exact browser_good _ w
  · exact .refl w

theorem started_good {L : Lvl} {n : Nat} (hn : L = lvl E n) (hL : L.OK E) (hc : E.variant = .client) (x : Rx) (s : Nat) (w : St) :
    Good' E w (effectFn E L x s w).2 ∧
    (w.c.count s = 0 → ∃ inner r', (effectFn E L x s w).2.tr = w.tr ++ (inner ++ [.started s [.update s] inner r']) ∧
      Ran E s [.update s] inner r') ∧
    (w.c.count s ≠ 0 → (effectFn E L x s w).2.tr = w.tr ∧ (effectFn E L x s w).1 = .ok .undef) := by
  unfold effectFn
  split
  · next h0 =>
    have hr := hL.call (E.start s [.update s]) (w.on ({ · with untracking := true }))
    generalize hq : L.call (E.start s [.update s]) (w.on ({ · with untracking := true })) = r at hr
    have hap := hr.steps.append
    have hran : Ran E s [.update s] (r.2.tr.drop w.tr.length) r.1 := ⟨n, _, r.2, rfl, by rw [← hn, hq], hap⟩
    have hu : Steps E w r.2 := (Steps.quiet _ .refl (Quiet.untracking w.c true)).trans hr.steps
    have hw' : Good' E w ((r.2.on ({ · with untracking := w.c.untracking })).emit
        (.started s [.update s] (r.2.tr.drop w.tr.length) r.1)) :=
      ⟨.started s _ _ (.quiet _ hu (Quiet.untracking _ _)) hc hran, rfl, hr.same.silent rfl⟩
    have htr : r.2.tr ++ [.started s [.update s] (r.2.tr.drop w.tr.length) r.1] =
        w.tr ++ (r.2.tr.drop w.tr.length ++ [.started s [.update s] (r.2.tr.drop w.tr.length) r.1]) := by
      rw [← List.append_assoc]; exact congrArg (· ++ _) hap
    refine ⟨?_, fun _ => ⟨r.2.tr.drop w.tr.length, r.1, ?_, hran⟩, fun h => absurd h0 h⟩
    · dsimp only
      split
      · exact hw'
      · next v _ =>
        exact hw'.trans (quiet' (fun c => (c.setStop s v).attach x s) ((Quiet.setStop _ _ _).trans (Quiet.attach _ _ _)) rfl rfl)
    · dsimp only
      split <;> exact htr
  · next h0 =>
    exact ⟨quiet' (·.attach x s) (Quiet.attach _ _ _) rfl rfl, fun h => absurd h h0, fun _ => ⟨rfl, rfl⟩⟩

theorem record_count (c : Core) (x : Sig) : (c.record x).count = c.count := by unfold Core.record; split <;> rfl

theorem subscribe_good {L : Lvl} {n : Nat} (hn : L = lvl E n) (hL : L.OK E) (s : Nat) (w : St) :
    Good E w (subscribe E L s w).2 ∧
    SubOK E w.c s ((subscribe E L s w).2.tr.drop w.tr.length) (subscribe E L s w).1 (subscribe E L s w).2.c := by
  unfold subscribe
  split
  · next x hv ha =>
    obtain ⟨h1, h2, h3⟩ := started_good hn hL hv x s (w.on (·.record (.ver s)))
    refine ⟨(⟨.record _ .refl, Same.record _ _⟩ : Good E w _).trans h1.good, ?_, ?_⟩
    · rintro (h | h)
      · rw [hv] at h; cases h
      · rw [ha] at h; cases h
    · intro _ _
      refine ⟨h1.untracking.trans (Same.record _ _).untracking, h1.frames, fun h0 => ?_, fun h0 => ?_⟩
      · obtain ⟨inner, r', e1, e2⟩ := h2 ((congrFun (record_count w.c (.ver s)) s).trans h0)
        refine ⟨inner, r', ?_, e2⟩
        rw [e1]; simp [St.on]
      · obtain ⟨e1, e2⟩ := h3 (fun h => h0 ((congrFun (record_count w.c (.ver s)) s).symm.trans h))
        rw [e1]; exact ⟨by simp [St.on], e2⟩
  · next hno =>
    refine ⟨.refl w, fun _ => ⟨by simp, rfl, rfl⟩, fun hv ha => ?_⟩
    cases hq : w.c.active with
    | none => exact absurd hq ha
    | some x => exact absurd hq (hno x hv)

theorem bring_good {L : Lvl} (hL : L.OK E) (x : Sig) (w : St) : Good' E w (bring L x w) := by
  unfold bring
  split
  · exact hL.refresh _ w
  · exact .refl w

theorem checkDeps_good {L : Lvl} (hL : L.OK E) : ∀ l w, Good' E w (checkDeps L l w).2
  | [], w => .refl w
  | (x, v) :: l, w => by
    unfold checkDeps
    have h := bring_good hL x w
    split
    · exact h.trans (checkDeps_good hL l _)
    · exact h

theorem push_steps {w : St} (x : Rx) (b : Bool) (h : w.c.running x = false)
    (h' : ∀ e, x = .eff e → e < w.c.effs.length) : Steps E w ((w.on (·.dropOwned x)).push x b) :=
  .push x b (.quiet _ .refl (Quiet.dropOwned _ _)) h h'

theorem evaluate_good {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) (h : w.c.running (.der d) = false) :
    Good' E w (evaluate E L d w) := by
  unfold evaluate
  have hr := hL.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)
  generalize L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1) = r at hr
  obtain ⟨f, hf, h1, _⟩ := hr.same.cons _ _ rfl
  have hc : (r.2.c.commitDer d r.1 w.c.untracking).frames = w.c.frames ∧
      (r.2.c.commitDer d r.1 w.c.untracking).untracking = w.c.untracking := by
    unfold Core.commitDer; rw [hf]; exact ⟨rfl, rfl⟩
  refine ⟨.quiet _ (.commitDer d r.1 _ ((push_steps _ _ h (by simp)).trans hr.steps) hf h1) (Quiet.settle E _), ?_, ?_⟩
  · exact (settle_frames E _).2.trans hc.2
  · exact (settle_frames E _).1.trans hc.1

theorem running_congr {c c' : Core} (h : c'.frames = c.frames) (x : Rx) : c'.running x = c.running x := by
  unfold Core.running; rw [h]

theorem refresh_good {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) : Good' E w (refresh E L d w) := by
  unfold refresh
  split
  · exact .refl w
  · next h =>
    have h : w.c.running (.der d) = false := by simpa using h
    split
    · exact evaluate_good hL d w h
    · have hd := checkDeps_good hL (w.c.ders d).deps w
      dsimp only
      split
      · exact hd.trans (evaluate_good hL d _ ((running_congr hd.frames _).trans h))
      · exact hd

theorem connect_good {L : Lvl} {n : Nat} (hn : L = lvl E n) (hL : L.OK E) (d : Nat) (w : St) :
    Good' E w (connect E L d w).2 := by
  unfold connect
  split
  · exact .refl w
  · next hv =>
    have hc : E.variant = .client := by cases h : E.variant <;> simp_all
    dsimp only
    have h0 : Good' E w (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) :=
      quiet' _ ((Quiet.setConn _ _ _).trans (Quiet.susp _ _)) rfl rfl
    have h1 := each_good (E := E) (effectFn E L (.der d)) (fun s w => (started_good hn hL hc (.der d) s w).1)
      ((w.c.susp.filter (·.1 = d)).map (·.2)) (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) })
    split
    · next heq => rw [heq] at h1; exact h0.trans h1
    · next heq =>
      rw [heq] at h1
      refine (h0.trans h1).trans (each_good _ (fun a w => ?_) _ _)
      split
      · exact .refl w
      · exact hL.connect a w

theorem getDerived_good {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) : Good E w (getDerived L d w).2 := by
  have hrec : ∀ w : St, Good E w (w.on (·.record (.der d))) := fun w => ⟨.record _ .refl, Same.record _ _⟩
  unfold getDerived
  split
  · exact hrec w
  · dsimp only
    have h0 : Good E w (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) := by
      split
      · exact ⟨.quiet _ .refl ((Quiet.note _ _).trans (Quiet.setConn _ _ _)), (Same.note _ _).trans (.of_eq rfl rfl)⟩
      · exact ⟨.quiet _ .refl (Quiet.note _ _), Same.note _ _⟩
    generalize (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1 at h0
    have h1 := h0.trans (hL.refresh d w1).good
    generalize L.refresh d w1 = w2 at h1
    have h2 : ∀ b : Bool, Good E w (if b = true then L.connect d w2 else (.ok .undef, w2)).2 := by
      intro b
      split
      · exact h1.trans (hL.connect d w2).good
      · exact h1
    have h3 := (h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)).trans (hrec _)
    split <;> exact h3

theorem exec_good {n : Nat} (hL : (lvl E n).OK E) : ∀ (b : Code) (w : St), Good E w (exec E (lvl E n) b w).2 := by
  intro b
  induction b with
  | ret v => exact fun w => .refl w
  | throw e => exact fun w => .refl w
  | state x k ih => exact fun w => (⟨.record _ .refl, Same.record _ _⟩ : Good E w (w.on (·.record (.st x)))).trans (ih _ _)
  | write x v k ih => exact fun w => (write_good x v w).good.trans (ih _ _)
  | derived d k ih => exact fun w => (getDerived_good hL d w).trans (ih _ _)
  | ext x k ih => exact fun w => ih _ w
  | assign x v k ih => exact fun w => (quiet' (E := E) _ (Quiet.exts w.c x v) rfl rfl).good.trans (ih _)
  | subscribe s k ih =>
    intro w
    obtain ⟨h1, h2⟩ := subscribe_good rfl hL s w
    exact (⟨.subscribed s _ _ .refl h1.steps h1.steps.append h2, h1.same⟩ : Good E w _).trans (ih _ _)
  | call f k ih => exact fun w => (callVal_good f w).good.trans (ih _ _)
  | untrack b k ihb ih =>
    intro w
    have hb := ihb (w.on ({ · with untracking := true }))
    refine Good.trans ⟨.quiet _ ((Steps.quiet _ .refl (Quiet.untracking w.c true)).trans hb.steps) (Quiet.untracking _ w.c.untracking), ?_⟩ (ih _ _)
    exact .of_eq rfl (hb.same.silent rfl)
  | host op k ih => exact fun w => (browser_good op w).good.trans (ih _ _)

theorem lvl_ok : ∀ n, (lvl E n).OK E
  | 0 =>
    have h : ∀ w : St, Good' E w (w.emit .overflow) := fun _ => ⟨.plain .overflow .refl trivial, rfl, rfl⟩
    ⟨fun _ w => (h w).good, fun _ w => h w, fun _ w => h w⟩
  | n + 1 => ⟨exec_good (lvl_ok n), refresh_good (lvl_ok n), connect_good rfl (lvl_ok n)⟩

/-! ### Effects, tasks, flushes, programs -/

/-- What holds for a step of a program outside every run. -/
theorem runEff_good (e : Nat) (b : Code) (w : St) (h : w.c.running (.eff e) = false) (he : e < w.c.effs.length) :
    Good' E w (runEff E e b w) := by
  unfold runEff
  have hr := (lvl_ok E.depth (E := E)).call b ((w.on (·.dropOwned (.eff e))).push (.eff e) true)
  generalize (lvl E E.depth).call b ((w.on (·.dropOwned (.eff e))).push (.eff e) true) = r at hr
  obtain ⟨f, hf, h1, _⟩ := hr.same.cons _ _ rfl
  have hc : (r.2.c.commitEff e w.c.untracking).frames = w.c.frames ∧
      (r.2.c.commitEff e w.c.untracking).untracking = w.c.untracking := by
    unfold Core.commitEff; rw [hf]; exact ⟨rfl, rfl⟩
  refine ⟨.quiet _ (.commitEff e r.1 _ ((push_steps _ _ h (by simpa using he)).trans hr.steps) hf h1) (Quiet.settle E _), ?_, ?_⟩
  · exact (settle_frames E _).2.trans hc.2
  · exact (settle_frames E _).1.trans hc.1

theorem running_nil {c : Core} (h : c.frames = []) (x : Rx) : c.running x = false := by simp [Core.running, h]

theorem visit_good (e : Nat) (w : St) (h : w.c.frames = []) : Good' E w (visit E w e) := by
  unfold visit
  split
  · exact .refl w
  · next x hx =>
    have he := (List.getElem?_eq_some_iff.mp hx).1
    split
    · split
      · have hd := checkDeps_good (lvl_ok E.depth (E := E)) x.deps w
        dsimp only
        split
        · exact hd.trans (runEff_good e _ _ (running_nil (hd.frames.trans h) _) (Nat.lt_of_lt_of_le he hd.steps.effs_length))
        · exact hd
      · exact runEff_good e _ _ (running_nil h _) he
    · exact .refl w

theorem foldl_good {α : Type} (g : St → α → St) (h : ∀ a w, w.c.frames = [] → Good' E w (g w a)) :
    ∀ (l : List α) (w : St), w.c.frames = [] → Good' E w (l.foldl g w)
  | [], w, _ => .refl w
  | a :: l, w, hw => (h a w hw).trans (foldl_good g h l _ ((h a w hw).frames.trans hw))

theorem pass_good (w : St) (h : w.c.frames = []) : Good' E w (pass E w) := foldl_good _ visit_good _ w h

theorem runTask_good (w : St) : Good' E w (runTask w) := by
  unfold runTask
  split
  · exact .refl w
  · next s ts ht =>
    have h0 := quiet' (E := E) (w := w) (fun c => { c with tasks := ts, count := put c.count s (c.count s - 1) }) (Quiet.task w.c s ts ht) rfl rfl
    dsimp only
    split
    · have hrel : ∀ (w : St) f, Good' E w ((w.on fun c => { c with stop := put c.stop s none }.bump s).emit (.released s f)) :=
        fun w f => ⟨.released s f .refl, rfl, rfl⟩
      split
      · exact (h0.trans (callVal_good _ _)).trans (hrel _ _)
      · exact h0.trans (hrel _ _)
    · exact h0

theorem runTasks_good : ∀ n (w : St), Good' E w (runTasks n w)
  | 0, w => .refl w
  | n + 1, w => (runTask_good w).trans (runTasks_good n _)

theorem flush_good : ∀ n (w : St), w.c.frames = [] → Good' E w (flush E n w).2
  | 0, w, _ => .refl w
  | n + 1, w, h => by
    unfold flush
    have h1 := runTasks_good (E := E) w.c.tasks.length w
    have h2 := h1.trans (pass_good _ (h1.frames.trans h))
    dsimp only
    split
    · exact h2
    · exact h2.trans (flush_good n _ (h2.frames.trans h))

theorem step_good (w : St) (o : Stmt) (h : w.c.frames = []) : Steps E w (step E w o) ∧ (step E w o).c.frames = [] := by
  cases o with
  | act b =>
    have hr := (lvl_ok E.depth (E := E)).call b w
    exact ⟨.plain _ hr.steps trivial, hr.same.nil h⟩
  | effect b => exact ⟨.create b .refl, h⟩
  | destroy e =>
    refine ⟨.plain _ (.quiet (·.settle E) (.kill e (.quiet (·.dropOwned (.eff e)) .refl (Quiet.dropOwned _ _))) (Quiet.settle E _)) trivial, ?_⟩
    exact (settle_frames E _).1.trans h
  | flush =>
    unfold step
    dsimp only
    split
    · have := flush_good (E := E) E.limit w h
      exact ⟨this.steps, this.frames.trans h⟩
    · exact ⟨.refl, h⟩

/-- Every program, run by the command, is a sequence of steps, and it ends with no run in progress. -/
theorem run_steps (E : Env) (p : List Stmt) : Steps E init (run E p) ∧ (run E p).c.frames = [] := by
  unfold run
  suffices h : ∀ (p : List Stmt) (w : St), Steps E init w → w.c.frames = [] →
      Steps E init (p.foldl (step E) w) ∧ (p.foldl (step E) w).c.frames = [] from h p init .refl rfl
  intro p
  induction p with
  | nil => exact fun w h1 h2 => ⟨h1, h2⟩
  | cons o p ih => exact fun w h1 h2 => ih _ (h1.trans (step_good w o h2).1) (step_good w o h2).2

end Pkg20StdlibReactivity06
end SvelteStdlib
