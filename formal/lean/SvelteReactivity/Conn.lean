/-
  Annex D.1: the invariants of the derived machinery and of connection, and the effect of
  RemoveReaction and Reconnect on them.
-/
import SvelteReactivity.Derived

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Folds -/

theorem foldl_induct {α β : Type} {f : β → α → β} {I : β → Prop} :
    ∀ (l : List α) (b : β), I b → (∀ b a, a ∈ l → I b → I (f b a)) → I (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, b, hb, hs => by
    simp only [List.foldl_cons]
    exact foldl_induct l (f b a) (hs b a (by simp) hb) (fun b' a' ha' => hs b' a' (by simp [ha']))

/-- A fold that establishes a fact `F` for each element it processes, where facts survive
  the later steps. -/
theorem foldl_facts {α β : Type} {f : β → α → β} {I : β → Prop} {F : β → α → Prop}
    (hmono : ∀ b a a', I b → F b a' → F (f b a) a') :
    ∀ (l : List α) (b : β), I b → (∀ b a, a ∈ l → I b → I (f b a) ∧ F (f b a) a) →
    I (l.foldl f b) ∧ ∀ a ∈ l, F (l.foldl f b) a
  | [], b, hb, _ => ⟨hb, fun a ha => by simp at ha⟩
  | a :: l, b, hb, hs => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := hs b a (by simp) hb
    have keep : ∀ (l' : List α) (b' : β), (∀ b a, a ∈ l' → I b → I (f b a)) → I b' → F b' a →
        F (l'.foldl f b') a := by
      intro l'
      induction l' with
      | nil => intro b' _ _ h; exact h
      | cons x l' ih =>
        intro b' hs' hI hF
        simp only [List.foldl_cons]
        exact ih (f b' x) (fun b a ha hb => hs' b a (by simp [ha]) hb) (hs' b' x (by simp) hI)
          (hmono b' x a hI hF)
    obtain ⟨h3, h4⟩ := foldl_facts hmono l (f b a) h1 (fun b' a' ha' hb' => hs b' a' (by simp [ha']) hb')
    refine ⟨h3, fun a' ha' => ?_⟩
    simp only [List.mem_cons] at ha'
    rcases ha' with ha' | ha'
    · rw [ha']
      exact keep l (f b a) (fun b' a'' ha'' hb' => (hs b' a'' (by simp [ha'']) hb').1) h1 h2
    · exact h4 a' ha'

/-! ### Reactions lists -/

theorem mem_addRx (ds : DSt V) (s : Sig) (r : Rx) (s' : Sig) (r' : Rx) :
    r' ∈ (addRx ds s r).rx s' ↔ r' ∈ ds.rx s' ∨ (s' = s ∧ r' = r) := by
  unfold addRx
  split
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (h' | ⟨rfl, rfl⟩)
      · exact h'
      · exact h
  · simp only [sset_apply]
    split
    · rename_i hs; subst hs; simp [or_comm]
    · rename_i hs; simp [hs]

theorem mem_dropRx (ds : DSt V) (s : Sig) (r : Rx) (s' : Sig) (r' : Rx) :
    r' ∈ (dropRx ds s r).rx s' ↔ r' ∈ ds.rx s' ∧ (s' = s → r' ≠ r) := by
  simp only [dropRx, sset_apply]
  split
  · rename_i hs; subst hs; simp [List.mem_filter]
  · rename_i hs; simp [hs]

@[simp] theorem addRx_val (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).val = ds.val := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_ver (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).ver = ds.ver := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_deps (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).deps = ds.deps := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_status (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).status = ds.status := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_runs (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).runs = ds.runs := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_wv (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).wv = ds.wv := by
  unfold addRx; split <;> rfl
@[simp] theorem addRx_conn (ds : DSt V) (s : Sig) (r : Rx) : (addRx ds s r).conn = ds.conn := by
  unfold addRx; split <;> rfl

/-! ### The invariant of the deriveds -/

/-- Derived `x` is up to date: it has a value, every dependency it recorded still has the
  recorded version, and so, recursively, has every derived it depends on. -/
inductive OK (σ : Src V) (ds : DSt V) : Nat → Prop
  | mk {x : Nat} : (ds.val x).isSome → (∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver) →
      (∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → OK σ ds j) → OK σ ds x

/-- The fields of derived `x` that only a run of its function changes. -/
def Keep (ds ds' : DSt V) (x : Nat) : Prop :=
  ds'.val x = ds.val x ∧ ds'.ver x = ds.ver x ∧ ds'.deps x = ds.deps x ∧ ds'.runs x = ds.runs x

/-- All the per-derived fields of `x` are the same. -/
def Same (ds ds' : DSt V) (x : Nat) : Prop :=
  Keep ds ds' x ∧ ds'.status x = ds.status x

theorem OK.keep {σ : Src V} {ds ds' : DSt V} (h : ∀ y, OK σ ds y → Keep ds ds' y) {x : Nat}
    (hx : OK σ ds x) : OK σ ds' x := by
  induction hx with
  | @mk x hs hv _ ih =>
    have hk := h x (.mk hs hv (by assumption))
    refine .mk (by rw [hk.1]; exact hs) (fun d hd => ?_) (fun d hd j hj => ?_)
    · rw [hk.2.2.1] at hd
      cases e : d.sig with
      | src i => have := hv d hd; rw [e] at this; simpa [curVer] using this
      | der j =>
        have := hv d hd
        rw [e] at this
        have hj : OK σ ds j := by
          rename_i hok; exact hok d hd j e
        simpa [curVer, (h j hj).2.1] using this
    · rw [hk.2.2.1] at hd; exact ih d hd j hj

/-- The status a derived gets when it is disconnected (step 2.c of RemoveReaction). -/
def discSt (ds : DSt V) (y : Nat) : Status :=
  if (ds.val y).isSome then (if (ds.deps y).isEmpty then .clean else .maybeDirty) else ds.status y

/-- The invariant of the derived machinery. -/
structure Good (g : Graph V) (σ : Src V) (ds : DSt V) : Prop where
  /-- WriteVersion bounds every version (sec-newversion). -/
  srcVer : ∀ i, σ.ver i ≤ ds.wv
  derVer : ∀ j, ds.ver j ≤ ds.wv
  depVer : ∀ x, ∀ d ∈ ds.deps x, d.ver ≤ ds.wv
  /-- A version identifies a value: a recorded dependency whose version is still current
    still has the recorded value. -/
  ghost : ∀ x, ∀ d ∈ ds.deps x, curVer σ ds d.sig = d.ver → curVal σ ds d.sig = d.val
  /-- Recorded dependencies respect the topological numbering. -/
  below : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x
  /-- The cached value is the result of the function on the recorded reads. -/
  trace : ∀ x v, ds.val x = some v →
    (g.fn x).eval (oracle (ds.deps x)) = v ∧
    ∀ s ∈ (g.fn x).reads (oracle (ds.deps x)), (lookup (ds.deps x) s).isSome
  /-- A clean derived is up to date. -/
  clean : ∀ x, ds.status x = .clean → OK σ ds x
  /-- A dirty derived has never run or has a source dependency whose version changed. -/
  dirty : ∀ x, ds.status x = .dirty →
    ds.val x = none ∨ ∃ d ∈ ds.deps x, ∃ i, d.sig = .src i ∧ σ.ver i ≠ d.ver
  /-- A clean derived is connected or has no dependencies (SetDerivedValue, step 3). -/
  cleanConn : ∀ x, ds.status x = .clean → ds.conn x = true ∨ ds.deps x = []
  /-- A derived that never ran has no dependencies. -/
  fresh : ∀ x, ds.val x = none → ds.deps x = []
  /-- Every recorded dependency was read by the run that recorded it (AddDependency records
    exactly the reads of the run). -/
  exact : ∀ x, ∀ d ∈ ds.deps x, d.sig ∈ (g.fn x).reads (oracle (ds.deps x))

theorem OK.not_dirty {g : Graph V} {σ : Src V} {ds : DSt V} (hg : Good g σ ds) {x : Nat}
    (h : OK σ ds x) : ds.status x ≠ .dirty := by
  intro hd
  cases h with
  | mk hs hv _ =>
  rcases hg.dirty x hd with h | ⟨d, hd, i, hi, hne⟩
  · rw [h] at hs; cases hs
  · have := hv d hd; rw [hi] at this; exact hne this

/-- **Consistency.** Under the invariant, the cached value of an up-to-date derived is its
  function evaluated on the current values of the sources (sec-reactivity-deriveds,
  reactivity.derived.glitch-free). -/
theorem Good.ok_val {g : Graph V} {σ : Src V} {ds : DSt V} (hg : g.Acyclic)
    (hgood : Good g σ ds) : ∀ x, OK σ ds x → ds.val x = some (trueDer g σ x) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro hx
  cases hx with
  | mk hsome hver hok =>
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨heval, hreads⟩ := hgood.trace x v hv
  rw [hv, trueDer_eq g hg]
  congr 1
  rw [← heval]
  apply (Prog.eval_congr _ _ _ _).1
  intro s hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hreads s hs)
  obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
  have hval := hgood.ghost x d hd (hver d hd)
  simp only [oracle, hw, Option.getD_some]
  rw [← hdv, ← hval, hds]
  cases s with
  | src i => rfl
  | der j =>
    have hj : j < x := hgood.below x d hd j hds
    have := ih j hj (hok d hd j hds)
    simp [curVal, trueVal, this]

/-! ### Connection invariant -/

/-- Derived `x` is in the [[Reactions]] of each of its dependencies, and the deriveds it
  depends on are connected (sec-reactivity-connection). -/
def C1 (ds : DSt V) (x : Nat) : Prop :=
  ∀ d ∈ ds.deps x, Rx.der x ∈ ds.rx d.sig ∧ ∀ j, d.sig = .der j → ds.conn j = true

/-- Every connected derived outside `P` satisfies `C1`. `P` holds the deriveds that Get has
  connected and not yet reconnected (between steps 3.c and 3.e of sec-get). -/
def ConnP (P : Nat → Prop) (ds : DSt V) : Prop :=
  ∀ x, ds.conn x = true → ¬ P x → C1 ds x

/-- A reaction that the operations on deriveds below `b` never remove: an effect, or a
  derived with a number at least `b`. -/
def Stable (b : Nat) : Rx → Prop
  | .der m => b ≤ m
  | .eff _ => True

/-- Frame condition on connection of an operation that touches only deriveds below `b`,
  while the runs `stk` are in progress. -/
structure CFrame (b : Nat) (stk : Stk) (ds ds' : DSt V) : Prop where
  connAbove : ∀ x, b ≤ x → ds'.conn x = ds.conn x
  rxAbove : ∀ x, b ≤ x → ds'.rx (.der x) = ds.rx (.der x)
  keep : ∀ s r, r ∈ ds.rx s → Stable b r → r ∈ ds'.rx s
  prot : ∀ m, ds.conn m = true →
    (inRuns .allRuns stk (.der m) = true ∨ ∃ r ∈ ds.rx (.der m), Stable b r) → ds'.conn m = true

theorem CFrame.refl (b : Nat) (stk : Stk) (ds : DSt V) : CFrame b stk ds ds :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h, fun _ h _ => h⟩

theorem CFrame.trans {b : Nat} {stk : Stk} {ds₁ ds₂ ds₃ : DSt V} (h₁ : CFrame b stk ds₁ ds₂)
    (h₂ : CFrame b stk ds₂ ds₃) : CFrame b stk ds₁ ds₃ where
  connAbove x hx := (h₂.connAbove x hx).trans (h₁.connAbove x hx)
  rxAbove x hx := (h₂.rxAbove x hx).trans (h₁.rxAbove x hx)
  keep s r hr hs := h₂.keep s r (h₁.keep s r hr hs) hs
  prot m hc hp := by
    refine h₂.prot m (h₁.prot m hc hp) ?_
    rcases hp with hp | ⟨r, hr, hs⟩
    · exact Or.inl hp
    · exact Or.inr ⟨r, h₁.keep _ r hr hs, hs⟩

theorem Stable.mono {b b' : Nat} (hb : b ≤ b') {r : Rx} (h : Stable b' r) : Stable b r := by
  cases r with
  | der m => exact Nat.le_trans hb h
  | eff _ => trivial

theorem CFrame.mono {b b' : Nat} {stk : Stk} {ds ds' : DSt V} (h : CFrame b stk ds ds')
    (hb : b ≤ b') : CFrame b' stk ds ds' where
  connAbove x hx := h.connAbove x (Nat.le_trans hb hx)
  rxAbove x hx := h.rxAbove x (Nat.le_trans hb hx)
  keep s r hr hs := h.keep s r hr (hs.mono hb)
  prot m hc hp := h.prot m hc (hp.imp id (fun ⟨r, hr, hs⟩ => ⟨r, hr, hs.mono hb⟩))

theorem inRuns_cons (x : List Sig) (stk : Stk) (s : Sig) (h : inRuns .allRuns stk s = true) :
    inRuns .allRuns (x :: stk) s = true := by
  simp only [inRuns, List.any_cons, Bool.or_eq_true] at h ⊢
  exact Or.inr h

theorem CFrame.pop {b : Nat} {x : List Sig} {stk : Stk} {ds ds' : DSt V}
    (h : CFrame b (x :: stk) ds ds') : CFrame b stk ds ds' where
  connAbove := h.connAbove
  rxAbove := h.rxAbove
  keep := h.keep
  prot m hc hp := h.prot m hc (hp.imp (inRuns_cons x stk _) id)

theorem C1.mono {ds ds' : DSt V} {x : Nat} (h : C1 ds x) (hdeps : ds'.deps x = ds.deps x)
    (hrx : ∀ d ∈ ds.deps x, Rx.der x ∈ ds.rx d.sig → Rx.der x ∈ ds'.rx d.sig)
    (hconn : ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → ds.conn j = true → ds'.conn j = true) :
    C1 ds' x := by
  intro d hd
  rw [hdeps] at hd
  exact ⟨hrx d hd (h d hd).1, fun j hj => hconn d hd j hj ((h d hd).2 j hj)⟩

/-! ### Value frame -/

/-- Frame condition on the values of an operation that may only run the functions of
  deriveds below `b`. -/
structure Frame (σ : Src V) (b : Nat) (ds ds' : DSt V) : Prop where
  above : ∀ x, b ≤ x → Same ds ds' x
  ok : ∀ x, OK σ ds x → Keep ds ds' x
  wv : ds.wv ≤ ds'.wv
  /-- Each derived's function runs at most once; a derived whose function ran is up to
    date, and one whose function did not run keeps its value, version and dependencies. -/
  runs : ∀ x, ds.runs x ≤ ds'.runs x ∧ ds'.runs x ≤ ds.runs x + 1 ∧
    (ds'.runs x ≠ ds.runs x → OK σ ds' x) ∧ (ds'.runs x = ds.runs x → Keep ds ds' x)
  /-- A version changes only to a new one, and only with the value. -/
  ver : ∀ x, (ds'.ver x = ds.ver x ∧ ds'.val x = ds.val x) ∨ (ds.wv < ds'.ver x ∧ ds'.val x ≠ ds.val x)

theorem Keep.refl (ds : DSt V) (x : Nat) : Keep ds ds x := ⟨rfl, rfl, rfl, rfl⟩

theorem Keep.trans {ds₁ ds₂ ds₃ : DSt V} {x : Nat} (h₁ : Keep ds₁ ds₂ x) (h₂ : Keep ds₂ ds₃ x) :
    Keep ds₁ ds₃ x :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem Frame.refl (σ : Src V) (b : Nat) (ds : DSt V) : Frame σ b ds ds :=
  ⟨fun _ _ => ⟨Keep.refl _ _, rfl⟩, fun _ _ => Keep.refl _ _, Nat.le_refl _,
   fun _ => ⟨Nat.le_refl _, Nat.le_succ _, fun h => absurd rfl h, fun _ => Keep.refl _ _⟩,
   fun _ => Or.inl ⟨rfl, rfl⟩⟩

theorem Frame.trans {σ : Src V} {b : Nat} {ds₁ ds₂ ds₃ : DSt V} (h₁ : Frame σ b ds₁ ds₂)
    (h₂ : Frame σ b ds₂ ds₃) : Frame σ b ds₁ ds₃ where
  above x hx := ⟨(h₁.above x hx).1.trans (h₂.above x hx).1,
    (h₂.above x hx).2.trans (h₁.above x hx).2⟩
  ok x hx := (h₁.ok x hx).trans (h₂.ok x (OK.keep h₁.ok hx))
  wv := Nat.le_trans h₁.wv h₂.wv
  runs x := by
    obtain ⟨a1, b1, c1, d1⟩ := h₁.runs x
    obtain ⟨a2, b2, c2, d2⟩ := h₂.runs x
    refine ⟨Nat.le_trans a1 a2, ?_, fun h => ?_, fun h => ?_⟩
    · by_cases e : ds₂.runs x = ds₁.runs x
      · omega
      · have := (h₂.ok x (c1 e)).2.2.2; omega
    · by_cases e : ds₃.runs x = ds₂.runs x
      · have e1 : ds₂.runs x ≠ ds₁.runs x := by omega
        exact OK.keep h₂.ok (c1 e1)
      · exact c2 e
    · have e1 : ds₂.runs x = ds₁.runs x := by omega
      exact (d1 e1).trans (d2 (by omega))
  ver x := by
    rcases h₁.ver x with ⟨e1, f1⟩ | ⟨l1, m1⟩ <;> rcases h₂.ver x with ⟨e2, f2⟩ | ⟨l2, m2⟩
    · exact Or.inl ⟨e2.trans e1, f2.trans f1⟩
    · exact Or.inr ⟨Nat.lt_of_le_of_lt h₁.wv l2, by rw [← f1]; exact m2⟩
    · exact Or.inr ⟨by rw [e2]; exact l1, by rw [f2]; exact m1⟩
    · exfalso
      -- a value changes at most once: after its run, `x` is up to date and kept
      have hr1 : ds₂.runs x ≠ ds₁.runs x := fun e => m1 ((h₁.runs x).2.2.2 e).1
      exact m2 (h₂.ok x ((h₁.runs x).2.2.1 hr1)).1

theorem Frame.mono {σ : Src V} {b b' : Nat} {ds ds' : DSt V} (h : Frame σ b ds ds') (hb : b ≤ b') :
    Frame σ b' ds ds' :=
  ⟨fun x hx => h.above x (Nat.le_trans hb hx), h.ok, h.wv, h.runs, h.ver⟩

/-- An operation that changes no value, version, dependency list or run counter. -/
theorem Frame.of_keep {σ : Src V} {b : Nat} {ds ds' : DSt V} (hk : ∀ x, Keep ds ds' x)
    (hs : ∀ x, b ≤ x → ds'.status x = ds.status x) (hw : ds'.wv = ds.wv) : Frame σ b ds ds' where
  above x hx := ⟨hk x, hs x hx⟩
  ok x _ := hk x
  wv := by rw [hw]; exact Nat.le_refl _
  runs x := ⟨by rw [(hk x).2.2.2]; exact Nat.le_refl _, by rw [(hk x).2.2.2]; exact Nat.le_succ _,
    fun h => absurd (hk x).2.2.2 h, fun _ => hk x⟩
  ver x := Or.inl ⟨(hk x).2.1, (hk x).1⟩

/-! ### RemoveReaction -/

/-- What RemoveReaction (sec-removereaction) of reaction `r` does, while the runs `stk` are
  in progress: it removes `r`, and it disconnects deriveds below `b` whose [[Reactions]]
  became empty and that no run in progress has read, removing them from the [[Reactions]]
  of their dependencies. -/
structure RemSpec (rm : Removal) (stk : Stk) (b : Nat) (r : Rx) (T : Sig → Prop) (ds ds' : DSt V) : Prop where
  val : ds'.val = ds.val
  ver : ds'.ver = ds.ver
  deps : ds'.deps = ds.deps
  runs : ds'.runs = ds.runs
  wv : ds'.wv = ds.wv
  sub : ∀ s r', r' ∈ ds'.rx s → r' ∈ ds.rx s
  gone : ∀ s r', r' ∈ ds.rx s → r' ∉ ds'.rx s →
    (r' = r ∧ T s) ∨ ∃ y, r' = .der y ∧ ds'.conn y = false ∧ y < b
  connLe : ∀ y, ds'.conn y = true → ds.conn y = true
  disc : ∀ y, (ds.conn y = true ∧ ds'.conn y = false) ∨ ds'.status y ≠ ds.status y →
    ds'.rx (.der y) = [] ∧ inRuns rm stk (.der y) = false ∧ ds'.conn y = false ∧ y < b ∧
    ds'.status y = discSt ds y
  rxAbove : ∀ x, b ≤ x → ds'.rx (.der x) = ds.rx (.der x)

theorem RemSpec.refl (rm : Removal) (stk : Stk) (b : Nat) (r : Rx) (T : Sig → Prop) (ds : DSt V) :
    RemSpec rm stk b r T ds ds where
  val := rfl
  ver := rfl
  deps := rfl
  runs := rfl
  wv := rfl
  sub _ _ h := h
  gone _ _ h h' := absurd h h'
  connLe _ h := h
  disc y h := by rcases h with ⟨h1, h2⟩ | h <;> simp_all
  rxAbove _ _ := rfl

theorem RemSpec.status_none {rm : Removal} {stk : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {ds ds' : DSt V}
    (h : RemSpec rm stk b r T ds ds') (y : Nat) (hv : ds.val y = none) : ds'.status y = ds.status y := by
  by_cases hne : ds'.status y = ds.status y
  · exact hne
  · have := (h.disc y (Or.inr hne)).2.2.2.2
    simp [discSt, hv] at this
    exact absurd this hne

theorem RemSpec.trans {rm : Removal} {stk : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {ds₁ ds₂ ds₃ : DSt V}
    (h₁ : RemSpec rm stk b r T ds₁ ds₂) (h₂ : RemSpec rm stk b r T ds₂ ds₃) : RemSpec rm stk b r T ds₁ ds₃ where
  val := h₂.val.trans h₁.val
  ver := h₂.ver.trans h₁.ver
  deps := h₂.deps.trans h₁.deps
  runs := h₂.runs.trans h₁.runs
  wv := h₂.wv.trans h₁.wv
  sub s r' h := h₁.sub s r' (h₂.sub s r' h)
  gone s r' h1 h3 := by
    by_cases h2 : r' ∈ ds₂.rx s
    · exact h₂.gone s r' h2 h3
    · rcases h₁.gone s r' h1 h2 with e | ⟨y, e, hc, hy⟩
      · exact Or.inl e
      · refine Or.inr ⟨y, e, ?_, hy⟩
        cases h : ds₃.conn y
        · rfl
        · have := h₂.connLe y h; rw [hc] at this; cases this
  connLe y h := h₁.connLe y (h₂.connLe y h)
  disc y h := by
    have hd : discSt ds₂ y = discSt ds₁ y := by
      unfold discSt
      rw [h₁.val, h₁.deps]
      split
      · rfl
      · rename_i hs
        exact h₁.status_none y (by cases e : ds₁.val y <;> simp_all)
    by_cases A2 : (ds₂.conn y = true ∧ ds₃.conn y = false) ∨ ds₃.status y ≠ ds₂.status y
    · obtain ⟨a, b', c, d, e⟩ := h₂.disc y A2
      exact ⟨a, b', c, d, by rw [e, hd]⟩
    · simp only [not_or, not_and, Bool.not_eq_false, ne_eq, Decidable.not_not] at A2
      obtain ⟨A2a, A2b⟩ := A2
      have H1 : (ds₁.conn y = true ∧ ds₂.conn y = false) ∨ ds₂.status y ≠ ds₁.status y := by
        rcases h with ⟨c1, c3⟩ | hs
        · left
          refine ⟨c1, ?_⟩
          cases e : ds₂.conn y
          · rfl
          · have := A2a e; rw [c3] at this; cases this
        · right; rw [← A2b]; exact hs
      obtain ⟨a, b', c, d, e⟩ := h₁.disc y H1
      refine ⟨?_, b', ?_, d, by rw [A2b, e]⟩
      · cases e' : ds₃.rx (.der y) with
        | nil => rfl
        | cons r'' l =>
          have := h₂.sub (.der y) r'' (by rw [e']; simp)
          rw [a] at this; cases this
      · cases e' : ds₃.conn y
        · rfl
        · have := h₂.connLe y e'; rw [c] at this; cases this
  rxAbove x hx := (h₂.rxAbove x hx).trans (h₁.rxAbove x hx)

theorem RemSpec.mono {rm : Removal} {stk : Stk} {b b' : Nat} {r : Rx} {T T' : Sig → Prop} {ds ds' : DSt V}
    (h : RemSpec rm stk b r T ds ds') (hb : b ≤ b') (hT : ∀ s, T s → T' s) : RemSpec rm stk b' r T' ds ds' where
  val := h.val
  ver := h.ver
  deps := h.deps
  runs := h.runs
  wv := h.wv
  sub := h.sub
  gone s r' h1 h2 := (h.gone s r' h1 h2).imp (fun ⟨e, t⟩ => ⟨e, hT s t⟩) (fun ⟨y, e, c, hy⟩ => ⟨y, e, c, by omega⟩)
  connLe := h.connLe
  disc y hy := by
    obtain ⟨a, b'', c, d, e⟩ := h.disc y hy
    exact ⟨a, b'', c, by omega, e⟩
  rxAbove x hx := h.rxAbove x (by omega)

theorem RemSpec.retarget {rm : Removal} {stk : Stk} {b m : Nat} {r : Rx} {T T' : Sig → Prop} {ds ds' : DSt V}
    (h : RemSpec rm stk b (.der m) T' ds ds') (hc : ds'.conn m = false) (hm : m < b) :
    RemSpec rm stk b r T ds ds' where
  val := h.val
  ver := h.ver
  deps := h.deps
  runs := h.runs
  wv := h.wv
  sub := h.sub
  gone s r' h1 h2 := by
    rcases h.gone s r' h1 h2 with ⟨e, _⟩ | e
    · exact Or.inr ⟨m, e, hc, hm⟩
    · exact Or.inr e
  connLe := h.connLe
  disc := h.disc
  rxAbove := h.rxAbove

theorem dropRx_spec (rm : Removal) (stk : Stk) (b : Nat) (ds : DSt V) (s : Sig) (r : Rx)
    (hs : ∀ x, s = .der x → x < b) : RemSpec rm stk b r (· = s) ds (dropRx ds s r) where
  val := rfl
  ver := rfl
  deps := rfl
  runs := rfl
  wv := rfl
  sub s' r' h := ((mem_dropRx ds s r s' r').mp h).1
  gone s' r' h1 h2 := by
    rw [mem_dropRx] at h2
    by_cases e : r' = r
    · refine Or.inl ⟨e, ?_⟩
      by_cases hs' : s' = s
      · exact hs'
      · exact absurd ⟨h1, fun h => absurd h hs'⟩ h2
    · exact absurd ⟨h1, fun _ => e⟩ h2
  connLe _ h := h
  disc y h := by rcases h with ⟨h1, h2⟩ | h <;> simp_all [dropRx]
  rxAbove x hx := by
    simp only [dropRx, sset_apply]
    split
    · rename_i e; have := hs x e.symm; omega
    · rfl

theorem disconnect_spec (rm : Removal) (stk : Stk) (b : Nat) (r : Rx) (T : Sig → Prop) (ds : DSt V) (m : Nat)
    (he : ds.rx (.der m) = []) (hi : inRuns rm stk (.der m) = false) (hm : m < b) :
    RemSpec rm stk b r T ds (disconnect ds m) where
  val := rfl
  ver := rfl
  deps := rfl
  runs := rfl
  wv := rfl
  sub _ _ h := h
  gone _ _ h1 h2 := absurd h1 h2
  connLe y h := by
    simp only [disconnect, fset_apply] at h
    split at h
    · cases h
    · exact h
  disc y h := by
    by_cases hy : y = m
    · subst hy
      refine ⟨he, hi, by simp [disconnect], hm, ?_⟩
      simp only [disconnect, discSt]
      split <;> simp
    · exfalso
      rcases h with ⟨h1, h2⟩ | h
      · simp [disconnect, fset_ne _ _ hy, h1] at h2
      · apply h
        simp only [disconnect]
        split <;> simp [fset_ne _ _ hy]
  rxAbove _ _ := rfl

/-- **RemoveReaction(der m, r)** (sec-removereaction) satisfies `RemSpec` with bound `m + 1`. -/
theorem removeDer_spec (rm : Removal) (stk : Stk) (m : Nat) (r : Rx) (ds : DSt V) :
    RemSpec rm stk (m + 1) r (· = .der m) ds (removeDer rm stk m r ds) := by
  rw [removeDer]
  have h1 : RemSpec rm stk (m + 1) r (· = .der m) ds (dropRx ds (.der m) r) :=
    dropRx_spec rm stk (m + 1) ds (.der m) r (fun x hx => by cases hx; omega)
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
    obtain ⟨hE, hI⟩ := hc
    have h2 := h1.trans (disconnect_spec rm stk (m + 1) r _ _ m hE hI (by omega))
    have hc2 : (disconnect (dropRx ds (.der m) r) m).conn m = false := by simp [disconnect]
    refine (foldl_induct (I := fun acc => RemSpec rm stk (m + 1) r (· = .der m) ds acc ∧ acc.conn m = false)
      _ _ ⟨h2, hc2⟩ ?_).1
    intro acc d _ ⟨hs, hc⟩
    split
    · rename_i i _
      have h3 := (dropRx_spec rm stk (m + 1) acc (.src i) (.der m) (fun x hx => by cases hx))
      have hc3 : (dropRx acc (.src i) (.der m)).conn m = false := hc
      exact ⟨hs.trans (h3.retarget hc3 (by omega)), hc3⟩
    · rename_i j' _
      split
      · rename_i hj
        have h3 := removeDer_spec rm stk j' (.der m) acc
        have hc3 : (removeDer rm stk j' (.der m) acc).conn m = false := by
          cases e : (removeDer rm stk j' (.der m) acc).conn m
          · rfl
          · have := h3.connLe m e; rw [hc] at this; cases this
        exact ⟨hs.trans ((h3.mono (by omega) (fun _ h => h)).retarget hc3 (by omega)), hc3⟩
      · exact ⟨hs, hc⟩
  · exact h1
termination_by m

theorem removeR_spec (rm : Removal) (stk : Stk) (b : Nat) (s : Sig) (r : Rx) (ds : DSt V)
    (hs : ∀ x, s = .der x → x < b) : RemSpec rm stk b r (· = s) ds (removeR rm stk s r ds) := by
  cases s with
  | src i => exact dropRx_spec rm stk b ds (.src i) r hs
  | der j => exact (removeDer_spec rm stk j r ds).mono (hs j rfl) (fun _ h => h)

/-- The invariant of the deriveds is preserved by RemoveReaction. -/
theorem RemSpec.good {rm : Removal} {stk : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {g : Graph V} {σ : Src V}
    {ds ds' : DSt V} (h : RemSpec rm stk b r T ds ds') (hg : Good g σ ds) : Good g σ ds' := by
  have hk : ∀ x, Keep ds ds' x := fun x => ⟨by rw [h.val], by rw [h.ver], by rw [h.deps], by rw [h.runs]⟩
  have cv : curVer σ ds' = curVer σ ds := by
    funext s; cases s <;> simp [curVer, h.ver]
  have cl : curVal σ ds' = curVal σ ds := by
    funext s; cases s <;> simp [curVal, h.val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [h.wv]; exact hg.srcVer i
  · intro j; rw [h.wv, h.ver]; exact hg.derVer j
  · intro x d hd; rw [h.wv]; rw [h.deps] at hd; exact hg.depVer x d hd
  · intro x d hd hc; rw [h.deps] at hd; rw [cv] at hc; rw [cl]; exact hg.ghost x d hd hc
  · intro x d hd; rw [h.deps] at hd; exact hg.below x d hd
  · intro x v hv; rw [h.val] at hv; rw [h.deps]; exact hg.trace x v hv
  · intro x hx
    by_cases hs : ds'.status x = ds.status x
    · rw [hs] at hx; exact OK.keep (fun y _ => hk y) (hg.clean x hx)
    · have := (h.disc x (Or.inr hs)).2.2.2.2
      rw [hx] at this
      unfold discSt at this
      split at this
      · rename_i hv
        split at this
        · rename_i he
          refine .mk (by rw [h.val]; exact hv) ?_ ?_ <;>
          · intro d hd; rw [h.deps] at hd; simp [List.isEmpty_iff.mp he] at hd
        · cases this
      · exact absurd (hx.trans this) hs
  · intro x hx
    by_cases hs : ds'.status x = ds.status x
    · rw [hs] at hx; rw [h.val, h.deps]; exact hg.dirty x hx
    · have := (h.disc x (Or.inr hs)).2.2.2.2
      rw [hx] at this
      unfold discSt at this
      split at this
      · split at this <;> cases this
      · exact absurd (hx.trans this) hs
  · intro x hx
    cases hc : ds'.conn x
    · right
      rw [h.deps]
      have key : ds'.status x = discSt ds x ∨ (ds'.status x = ds.status x ∧
          (ds.conn x = true → False)) := by
        by_cases hs : ds'.status x = ds.status x
        · by_cases hcx : ds.conn x = true
          · exact Or.inl (h.disc x (Or.inl ⟨hcx, hc⟩)).2.2.2.2
          · exact Or.inr ⟨hs, hcx⟩
        · exact Or.inl (h.disc x (Or.inr hs)).2.2.2.2
      rcases key with e | ⟨e, hn⟩
      · rw [hx] at e
        unfold discSt at e
        split at e
        · split at e
          · rename_i he; exact List.isEmpty_iff.mp he
          · cases e
        · rename_i hv
          have := hg.clean x e.symm
          cases this with
          | mk hs _ _ => exact absurd hs hv
      · rw [hx] at e
        rcases hg.cleanConn x e.symm with h' | h'
        · exact absurd h' hn
        · exact h'
    · exact Or.inl rfl
  · intro x hx; rw [h.val] at hx; rw [h.deps]; exact hg.fresh x hx
  · intro x d hd; rw [h.deps] at hd ⊢; exact hg.exact x d hd

theorem RemSpec.frame {rm : Removal} {stk : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {σ : Src V} {ds ds' : DSt V}
    (h : RemSpec rm stk b r T ds ds') : Frame σ b ds ds' :=
  Frame.of_keep (fun x => ⟨by rw [h.val], by rw [h.ver], by rw [h.deps], by rw [h.runs]⟩)
    (fun x hx => by
      by_cases hs : ds'.status x = ds.status x
      · exact hs
      · have := (h.disc x (Or.inr hs)).2.2.2.1
        omega)
    h.wv

/-- RemoveReaction of a reaction that is not stable for `b`, with runs in progress that
  include `stk`, satisfies the connection frame for `b`. -/
theorem RemSpec.cframe {stk stk' : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {ds ds' : DSt V}
    (h : RemSpec .allRuns stk' b r T ds ds') (hr : ¬ Stable b r)
    (hstk : ∀ s, inRuns .allRuns stk s = true → inRuns .allRuns stk' s = true) : CFrame b stk ds ds' where
  connAbove x hx := by
    cases e : ds'.conn x <;> cases e' : ds.conn x
    · rfl
    · have := (h.disc x (Or.inl ⟨e', e⟩)).2.2.2.1; omega
    · have := h.connLe x e; rw [e'] at this; cases this
    · rfl
  rxAbove := h.rxAbove
  keep s r' h1 hs := by
    by_cases h2 : r' ∈ ds'.rx s
    · exact h2
    · rcases h.gone s r' h1 h2 with ⟨e, _⟩ | ⟨y, e, _, hy⟩
      · subst e; exact absurd hs hr
      · subst e; simp [Stable] at hs; omega
  prot m hc hp := by
    cases hn' : ds'.conn m
    · obtain ⟨hE, hI, _, _, _⟩ := h.disc m (Or.inl ⟨hc, hn'⟩)
      rcases hp with hp | ⟨r', hr', hs⟩
      · rw [hstk _ hp] at hI; cases hI
      · have : r' ∈ ds'.rx (.der m) := by
          by_cases h2 : r' ∈ ds'.rx (.der m)
          · exact h2
          · rcases h.gone _ r' hr' h2 with ⟨e, _⟩ | ⟨y, e, _, hy⟩
            · subst e; exact absurd hs hr
            · subst e; simp [Stable] at hs; omega
        rw [hE] at this; cases this
    · rfl

/-- RemoveReaction of `r` keeps `C1` for every connected derived outside `P` except the
  one whose reaction is removed. -/
theorem RemSpec.connP {rm : Removal} {stk : Stk} {b : Nat} {r : Rx} {T : Sig → Prop} {ds ds' : DSt V}
    (h : RemSpec rm stk b r T ds ds') (P : Nat → Prop)
    (hc : ∀ x, ds.conn x = true → ¬ P x → Rx.der x ≠ r → C1 ds x) :
    ∀ x, ds'.conn x = true → ¬ P x → Rx.der x ≠ r → C1 ds' x := by
  intro x hx hP hr
  have hx0 := h.connLe x hx
  have c := hc x hx0 hP hr
  apply C1.mono c (by rw [h.deps])
  · intro d _ hm
    by_cases h2 : Rx.der x ∈ ds'.rx d.sig
    · exact h2
    · rcases h.gone _ _ hm h2 with ⟨e, _⟩ | ⟨y, e, hy, _⟩
      · exact absurd e hr
      · cases e; rw [hx] at hy; cases hy
  · intro d hd j hj hcj
    cases hn' : ds'.conn j
    · obtain ⟨hE, _, _, _, _⟩ := h.disc j (Or.inl ⟨hcj, hn'⟩)
      have hm := (c d hd).1
      rw [hj] at hm
      have : Rx.der x ∈ ds'.rx (.der j) := by
        by_cases h2 : Rx.der x ∈ ds'.rx (.der j)
        · exact h2
        · rcases h.gone _ _ hm h2 with ⟨e, _⟩ | ⟨y, e, hy, _⟩
          · exact absurd e hr
          · cases e; rw [hx] at hy; cases hy
      rw [hE] at this; cases this
    · rfl

/-! ### Reconnect -/

/-- What Reconnect (sec-reconnect) does: it connects deriveds below `b` and adds them to the
  [[Reactions]] of their dependencies; each derived it connects satisfies `C1`. -/
structure ReconSpec (b : Nat) (ds ds' : DSt V) : Prop where
  keep : ∀ x, Same ds ds' x
  wv : ds'.wv = ds.wv
  sup : ∀ s r, r ∈ ds.rx s → r ∈ ds'.rx s
  new : ∀ s r, r ∈ ds'.rx s → r ∉ ds.rx s → ∃ y, r = .der y ∧ ds'.conn y = true ∧ y < b
  connGe : ∀ y, ds.conn y = true → ds'.conn y = true
  connNew : ∀ y, ds'.conn y = true → ds.conn y = false → y < b ∧ C1 ds' y
  rxAbove : ∀ x, b ≤ x → ds'.rx (.der x) = ds.rx (.der x)

theorem ReconSpec.refl (b : Nat) (ds : DSt V) : ReconSpec b ds ds :=
  ⟨fun _ => ⟨Keep.refl _ _, rfl⟩, rfl, fun _ _ h => h, fun _ _ h h' => absurd h h', fun _ h => h,
   fun _ h h' => (by rw [h] at h'; cases h'), fun _ _ => rfl⟩

theorem ReconSpec.c1 {b : Nat} {ds ds' : DSt V} (h : ReconSpec b ds ds') {x : Nat} (c : C1 ds x) :
    C1 ds' x :=
  C1.mono c (h.keep x).1.2.2.1 (fun _ _ hm => h.sup _ _ hm) (fun _ _ j _ hc => h.connGe j hc)

theorem ReconSpec.trans {b : Nat} {ds₁ ds₂ ds₃ : DSt V} (h₁ : ReconSpec b ds₁ ds₂)
    (h₂ : ReconSpec b ds₂ ds₃) : ReconSpec b ds₁ ds₃ where
  keep x := ⟨(h₁.keep x).1.trans (h₂.keep x).1, (h₂.keep x).2.trans (h₁.keep x).2⟩
  wv := h₂.wv.trans h₁.wv
  sup s r h := h₂.sup s r (h₁.sup s r h)
  new s r h3 h1 := by
    by_cases h2 : r ∈ ds₂.rx s
    · obtain ⟨y, e, c, hy⟩ := h₁.new s r h2 h1
      exact ⟨y, e, h₂.connGe y c, hy⟩
    · exact h₂.new s r h3 h2
  connGe y h := h₂.connGe y (h₁.connGe y h)
  connNew y h3 h1 := by
    cases h2 : ds₂.conn y
    · exact h₂.connNew y h3 h2
    · obtain ⟨hy, c⟩ := h₁.connNew y h2 h1
      exact ⟨hy, h₂.c1 c⟩
  rxAbove x hx := (h₂.rxAbove x hx).trans (h₁.rxAbove x hx)

theorem ReconSpec.mono {b b' : Nat} {ds ds' : DSt V} (h : ReconSpec b ds ds') (hb : b ≤ b') :
    ReconSpec b' ds ds' where
  keep := h.keep
  wv := h.wv
  sup := h.sup
  new s r h1 h2 := let ⟨y, e, c, hy⟩ := h.new s r h1 h2; ⟨y, e, c, by omega⟩
  connGe := h.connGe
  connNew y h1 h2 := let ⟨hy, c⟩ := h.connNew y h1 h2; ⟨by omega, c⟩
  rxAbove x hx := h.rxAbove x (by omega)

/-- **Reconnect(j)** (sec-reconnect) connects `j` and its unconnected dependencies, and
  leaves `j` satisfying `C1`. -/
theorem recon_spec (ds : DSt V) (hb : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x) (j : Nat) :
    ReconSpec (j + 1) ds (recon j ds) ∧ C1 (recon j ds) j ∧ (recon j ds).conn j = true := by
  rw [recon]
  let ds1 : DSt V := { ds with conn := fset ds.conn j true }
  let f : DSt V → Dep V → DSt V := fun acc d =>
    let acc := addRx acc d.sig (.der j)
    match d.sig with
    | .src _ => acc
    | .der j' => if _h : j' < j then (if acc.conn j' then acc else recon j' acc) else acc
  show ReconSpec (j + 1) ds (List.foldl f ds1 (ds1.deps j)) ∧ C1 (List.foldl f ds1 (ds1.deps j)) j ∧
    (List.foldl f ds1 (ds1.deps j)).conn j = true
  have hb1 : ∀ x, ∀ d ∈ ds1.deps x, ∀ j, d.sig = .der j → j < x := hb
  -- invariant of the fold: a Reconnect-like step from `ds1`, with `j` connected
  let I : DSt V → Prop := fun acc => ReconSpec (j + 1) ds1 acc ∧ acc.conn j = true
  let F : DSt V → Dep V → Prop := fun acc d =>
    Rx.der j ∈ acc.rx d.sig ∧ ∀ j', d.sig = .der j' → acc.conn j' = true
  have hbAcc : ∀ acc : DSt V, I acc → ∀ (d : Dep V),
      ∀ x, ∀ d' ∈ (addRx acc d.sig (.der j)).deps x, ∀ j'', d'.sig = .der j'' → j'' < x := by
    intro acc hI d x d' hd' j'' hj''
    rw [addRx_deps, show acc.deps = ds.deps from funext fun x => (hI.1.keep x).1.2.2.1] at hd'
    exact hb x d' hd' j'' hj''
  have step : ∀ (acc : DSt V) (d : Dep V), d ∈ ds1.deps j → I acc → I (f acc d) ∧ F (f acc d) d := by
    intro acc d hd hI
    obtain ⟨hs, hc⟩ := hI
    have hbelow : ∀ x, d.sig = .der x → x < j := fun x hx => hb1 j d hd x hx
    have hadd : ReconSpec (j + 1) acc (addRx acc d.sig (.der j)) := by
      refine ⟨fun x => ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩, by simp,
        fun s r h => (mem_addRx _ _ _ _ _).mpr (Or.inl h), ?_, fun y h => by simpa using h,
        fun y h h' => (by simp at h; rw [h] at h'; cases h'), ?_⟩
      · intro s r h1 h2
        rcases (mem_addRx _ _ _ _ _).mp h1 with h | ⟨_, e⟩
        · exact absurd h h2
        · exact ⟨j, e, by simpa using hc, by omega⟩
      · intro x hx
        unfold addRx
        split
        · rfl
        · simp only [sset_apply]
          split
          · rename_i e; have := hbelow x e.symm; omega
          · rfl
    have hadd_rx : Rx.der j ∈ (addRx acc d.sig (.der j)).rx d.sig :=
      (mem_addRx _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    have hcA : (addRx acc d.sig (.der j)).conn j = true := by simpa using hc
    simp only [f]
    split
    · rename_i i hi
      exact ⟨⟨hs.trans hadd, hcA⟩, hadd_rx, fun j' h => by rw [hi] at h; cases h⟩
    · rename_i j' hj'
      have hlt : j' < j := hbelow j' hj'
      simp only [hlt, dite_true]
      split
      · rename_i hcj
        exact ⟨⟨hs.trans hadd, hcA⟩, hadd_rx, fun x hx => by rw [hj'] at hx; cases hx; exact hcj⟩
      · obtain ⟨r1, _, r3⟩ := recon_spec (addRx acc d.sig (.der j)) (hbAcc acc ⟨hs, hc⟩ d) j'
        refine ⟨⟨hs.trans (hadd.trans (r1.mono (by omega))), r1.connGe j hcA⟩,
          r1.sup _ _ hadd_rx, ?_⟩
        intro x hx; rw [hj'] at hx; cases hx; exact r3
  have hmono : ∀ (acc : DSt V) (d d' : Dep V), I acc → F acc d' → F (f acc d) d' := by
    intro acc d d' hI hF
    have gen : ∀ acc' : DSt V, (∀ s r, r ∈ acc.rx s → r ∈ acc'.rx s) →
        (∀ y, acc.conn y = true → acc'.conn y = true) → F acc' d' :=
      fun acc' h1 h2 => ⟨h1 _ _ hF.1, fun j' h => h2 j' (hF.2 j' h)⟩
    have hsup : ∀ s r, r ∈ acc.rx s → r ∈ (addRx acc d.sig (.der j)).rx s :=
      fun s r h => (mem_addRx _ _ _ _ _).mpr (Or.inl h)
    have hcg : ∀ y, acc.conn y = true → (addRx acc d.sig (.der j)).conn y = true := by simp
    simp only [f]
    split
    · exact gen _ hsup hcg
    · rename_i j' _
      split
      · split
        · exact gen _ hsup hcg
        · obtain ⟨r1, _, _⟩ := recon_spec (addRx acc d.sig (.der j)) (hbAcc acc hI d) j'
          exact gen _ (fun s r h => r1.sup _ _ (hsup s r h)) (fun y h => r1.connGe y (hcg y h))
      · exact gen _ hsup hcg
  have h0 : I ds1 := ⟨ReconSpec.refl _ _, by simp [ds1]⟩
  obtain ⟨⟨hs, hc⟩, hF⟩ := foldl_facts hmono (ds1.deps j) ds1 h0 step
  generalize List.foldl f ds1 (ds1.deps j) = r at hs hc hF ⊢
  have hdj : r.deps j = ds.deps j := (hs.keep j).1.2.2.1
  have c1 : C1 r j := by
    intro d hd
    rw [hdj] at hd
    exact hF d hd
  refine ⟨?_, c1, hc⟩
  refine ⟨hs.keep, hs.wv, hs.sup, fun s r' h1 h2 => hs.new s r' h1 h2, ?_, ?_, hs.rxAbove⟩
  · intro y hy
    exact hs.connGe y (by simp only [ds1, fset_apply]; split <;> simp [hy])
  · intro y h1 h2
    by_cases hyj : y = j
    · subst hyj; exact ⟨by omega, c1⟩
    · have : ds1.conn y = false := by simp only [ds1, fset_ne _ _ hyj]; exact h2
      exact hs.connNew y h1 this
termination_by j

theorem ReconSpec.good {b : Nat} {g : Graph V} {σ : Src V} {ds ds' : DSt V} (h : ReconSpec b ds ds')
    (hg : Good g σ ds) : Good g σ ds' := by
  have hk : ∀ x, Keep ds ds' x := fun x => (h.keep x).1
  have hval : ds'.val = ds.val := funext fun x => (hk x).1
  have hver : ds'.ver = ds.ver := funext fun x => (hk x).2.1
  have hdeps : ds'.deps = ds.deps := funext fun x => (hk x).2.2.1
  have hst : ds'.status = ds.status := funext fun x => (h.keep x).2
  have cv : curVer σ ds' = curVer σ ds := by funext s; cases s <;> simp [curVer, hver]
  have cl : curVal σ ds' = curVal σ ds := by funext s; cases s <;> simp [curVal, hval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [h.wv]; exact hg.srcVer i
  · intro j; rw [h.wv, hver]; exact hg.derVer j
  · intro x d hd; rw [h.wv]; rw [hdeps] at hd; exact hg.depVer x d hd
  · intro x d hd hc; rw [hdeps] at hd; rw [cv] at hc; rw [cl]; exact hg.ghost x d hd hc
  · intro x d hd; rw [hdeps] at hd; exact hg.below x d hd
  · intro x v hv; rw [hval] at hv; rw [hdeps]; exact hg.trace x v hv
  · intro x hx; rw [hst] at hx; exact OK.keep (fun y _ => hk y) (hg.clean x hx)
  · intro x hx; rw [hst] at hx; rw [hval, hdeps]; exact hg.dirty x hx
  · intro x hx; rw [hst] at hx; rw [hdeps]
    rcases hg.cleanConn x hx with h' | h'
    · exact Or.inl (h.connGe x h')
    · exact Or.inr h'
  · intro x hx; rw [hval] at hx; rw [hdeps]; exact hg.fresh x hx
  · intro x d hd; rw [hdeps] at hd ⊢; exact hg.exact x d hd

theorem ReconSpec.frame {b : Nat} {σ : Src V} {ds ds' : DSt V} (h : ReconSpec b ds ds') :
    Frame σ b ds ds' :=
  Frame.of_keep (fun x => (h.keep x).1) (fun x _ => (h.keep x).2) h.wv

theorem ReconSpec.cframe {b : Nat} {stk : Stk} {ds ds' : DSt V} (h : ReconSpec b ds ds') :
    CFrame b stk ds ds' where
  connAbove x hx := by
    cases e : ds'.conn x <;> cases e' : ds.conn x
    · rfl
    · have := h.connGe x e'; rw [e] at this; cases this
    · have := (h.connNew x e e').1; omega
    · rfl
  rxAbove := h.rxAbove
  keep s r hr _ := h.sup s r hr
  prot m hc _ := h.connGe m hc

/-- Reconnect(j) restores `C1` for `j` and keeps it for the others. -/
theorem ReconSpec.connP {b j : Nat} {ds ds' : DSt V} (h : ReconSpec b ds ds') (hj : C1 ds' j)
    (P : Nat → Prop) (hc : ConnP P ds) : ConnP (fun x => P x ∧ x ≠ j) ds' := by
  intro x hx hP
  by_cases hxj : x = j
  · subst hxj; exact hj
  · have hP' : ¬ P x := fun h' => hP ⟨h', hxj⟩
    cases e : ds.conn x
    · exact (h.connNew x hx e).2
    · exact h.c1 (hc x e hP')

end SvelteReactivity
