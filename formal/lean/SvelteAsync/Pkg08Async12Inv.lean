/-
  Annex D.9 (SvelteAsync), work package 08-async-12: the invariants of the reachable states. A table is coherent
  (`Coh`) if it has one run for every async expression in the content that its own values select, and each run
  evaluated its expression with the values of the world of the table. The invariants (`Rest`) say that the tables of the
  real world and of every open batch are coherent for their signal values, that everything that shows has settled, that no
  batch without blocking pending work is open, and that every outcome that a run used was given to a call that it made.
-/
import SvelteAsync.Pkg08Async12Walk

namespace SvelteAsync.Pkg08Async12

open SvelteReactivity (Sig)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Evaluations -/

section
variable [DecidableEq V]

theorem okD_cons {o : Rd → Ent V} {d : Dep V} {ds : List (Dep V)} :
    okD o (d :: ds) = true ↔ okD o [d] = true ∧ okD o ds = true := by
  simp [okD]

theorem okD_append {o : Rd → Ent V} {ds es : List (Dep V)} :
    okD o (ds ++ es) = true ↔ okD o ds = true ∧ okD o es = true := by
  simp [okD]

/-- An evaluation that finds the same values does the same. (sec-async-dependency-tracking) -/
theorem go_ok {imm : V → Bool} {o o' : Rd → Ent V} : ∀ (p : Prg V) (ans : List (Out V)),
    okD o' (go imm o p ans).deps = true → go imm o' p ans = go imm o p ans
  | .pure v, _, _ => rfl
  | .throw e, _, _ => rfl
  | .read k c, ans, h => by
    unfold go at h ⊢
    rcases hk : o k with _ | v | e <;> rw [hk] at h <;> simp only at h ⊢
    · have : o' k = none := by simpa [okD] using h
      rw [this]
    · obtain ⟨h1, h2⟩ := okD_cons.1 h
      have : o' k = some (.ok v) := by simpa [okD] using h1
      rw [this]
      simp only [go_ok (c v) ans h2]
    · have : o' k = some (.err e) := by simpa [okD] using h
      rw [this]
  | .awt v c, ans, h => by
    unfold go at h ⊢
    split
    · rename_i hi; rw [ite_eq_left hi] at h; exact go_ok (c v) ans h
    · rename_i hi
      rw [ite_eq_right hi] at h
      cases ans with
      | nil => rfl
      | cons a as =>
        cases a with
        | err e => rfl
        | ok w => simp only at h ⊢; rw [go_ok (c w) as h]

theorem eval_ok {imm : V → Bool} {o o' : Rd → Ent V} {us : List Nat} {p : Prg V} {ans : List (Out V)}
    (h : okD o' (eval imm o us p ans).deps = true) : eval imm o' us p ans = eval imm o us p ans := by
  have key : ∀ ds, okD o' (us.map (fun u => Dep.rdy u (o (.loc u)).isSome) ++ ds) = true →
      ∀ u ∈ us, (o' (.loc u)).isSome = (o (.loc u)).isSome := by
    intro ds h u hu
    have := (okD_append.1 h).1
    simp only [okD, List.all_eq_true, List.mem_map] at this
    simpa using this _ ⟨u, hu, rfl⟩
  have fin : (∀ u ∈ us, (o' (.loc u)).isSome = (o (.loc u)).isSome) →
      us.map (fun u => (Dep.rdy u (o' (.loc u)).isSome : Dep V)) = us.map (fun u => Dep.rdy u (o (.loc u)).isSome) ∧
      us.all (fun u => (o' (.loc u)).isSome) = us.all (fun u => (o (.loc u)).isSome) := by
    intro h
    refine ⟨List.map_congr_left (fun u hu => by rw [h u hu]), ?_⟩
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h1 u hu => by rw [← h u hu]; exact h1 u hu, fun h1 u hu => by rw [h u hu]; exact h1 u hu⟩
  simp only [eval] at h ⊢
  split at h
  · rename_i ha
    obtain ⟨e1, e2⟩ := fin (key _ h)
    rw [e1, e2, ite_eq_left ha, ite_eq_left ha, go_ok p ans (okD_append.1 h).2]
  · rename_i ha
    obtain ⟨e1, e2⟩ := fin (key [] (by simpa using h))
    rw [e1, e2, ite_eq_right ha, ite_eq_right ha]

theorem go_self {imm : V → Bool} {o : Rd → Ent V} : ∀ (p : Prg V) (ans : List (Out V)),
    okD o (go imm o p ans).deps = true
  | .pure v, _ => rfl
  | .throw e, _ => rfl
  | .read k c, ans => by
    unfold go
    rcases hk : o k with _ | v | e <;> simp only
    · simp [okD, hk]
    · exact okD_cons.2 ⟨by simp [okD, hk], go_self (c v) ans⟩
    · simp [okD, hk]
  | .awt v c, ans => by
    unfold go
    split
    · exact go_self _ _
    · cases ans with
      | nil => rfl
      | cons a as => cases a with
        | err e => rfl
        | ok w => exact go_self _ _

theorem eval_self {imm : V → Bool} {o : Rd → Ent V} (us : List Nat) (p : Prg V) (ans : List (Out V)) :
    okD o (eval imm o us p ans).deps = true := by
  have h1 : okD o (us.map (fun u => Dep.rdy u (o (.loc u)).isSome)) = true := by simp [okD]
  simp only [eval]
  split
  · exact okD_append.2 ⟨h1, go_self _ _⟩
  · exact h1

end

/-- A run that awaits an operand has awaited one more operand than it has outcomes, the last one; with another outcome,
  it goes on from there (async.expr.context-restored). -/
theorem go_wait {imm : V → Bool} {o : Rd → Ent V} : ∀ (p : Prg V) (ans : List (Out V)) (v : V),
    (go imm o p ans).st = .wait v →
    (go imm o p ans).ops[ans.length]? = some v ∧ ∀ a, ∃ l, (go imm o p (ans ++ [a])).ops = (go imm o p ans).ops ++ l
  | .pure v, _, _, h => by simp [go] at h
  | .throw e, _, _, h => by simp [go] at h
  | .read k c, ans, v, h => by
    unfold go at h ⊢
    rcases hk : o k with _ | w | e <;> rw [hk] at h <;> simp only at h ⊢
    · cases h
    · exact go_wait (c w) ans v h
    · cases h
  | .awt w c, ans, v, h => by
    unfold go at h ⊢
    by_cases hi : imm w = true
    · simp only [hi, ↓reduceIte] at h ⊢; exact go_wait (c w) ans v h
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases ans with
      | nil =>
        cases h
        refine ⟨rfl, fun a => ?_⟩
        cases a with
        | err e => exact ⟨[], rfl⟩
        | ok u => exact ⟨_, rfl⟩
      | cons a as =>
        cases a with
        | err e => cases h
        | ok u =>
          obtain ⟨h1, h2⟩ := go_wait (c u) as v h
          refine ⟨by simpa using h1, fun a => ?_⟩
          obtain ⟨l, hl⟩ := h2 a
          exact ⟨l, by simp [hl]⟩

theorem eval_wait {imm : V → Bool} {o : Rd → Ent V} {us : List Nat} {p : Prg V} {ans : List (Out V)} {v : V}
    (h : (eval imm o us p ans).st = .wait v) :
    (eval imm o us p ans).ops[ans.length]? = some v ∧
      ∀ a, ∃ l, (eval imm o us p (ans ++ [a])).ops = (eval imm o us p ans).ops ++ l := by
  simp only [eval] at h ⊢
  split at h
  · rename_i ha; simp only [ha, ↓reduceIte]; exact go_wait p ans v h
  · cases h

/-! ## Coherent tables -/

section
variable [Inhabited V] [DecidableEq V]

/-- A table is coherent for the signal values `σ` (sec-async-batch-view): its runs are those of the async expressions in
  the content that the signal values and the outcomes of these very runs select, one for each, in the order of the
  template; and each has evaluated its expression with `σ` and the locals of the content. -/
def Coh (A : App V) (σ : Sig → V) (rs : List (Run V)) : Prop :=
  rs.map (·.inst) = (insts A σ (states A rs)).filter Inst.isAsync ∧ ∀ r ∈ rs, r.view = σ

omit [Inhabited V] in
theorem look_spec {rs : List (Run V)} {p : Path V} {r : Run V} (h : look rs p = some r) : r ∈ rs ∧ r.inst.path = p :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

omit [Inhabited V] in
theorem look_isSome {rs : List (Run V)} {r : Run V} (h : r ∈ rs) : ∃ s, look rs r.inst.path = some s := by
  cases hl : look rs r.inst.path with
  | some s => exact ⟨s, rfl⟩
  | none => exact absurd (List.find?_eq_none.1 hl r h) (by simp)

theorem coh_mem {A : App V} {σ : Sig → V} {rs : List (Run V)} (h : Coh A σ rs) {r : Run V} (hr : r ∈ rs) :
    r.inst ∈ insts A σ (states A rs) ∧ r.inst.isAsync = true := by
  have : r.inst ∈ rs.map (·.inst) := List.mem_map_of_mem hr
  rw [h.1] at this
  exact List.mem_filter.1 this

/-- Every async expression in the content of a coherent table has its run. (sec-createasyncexpression) -/
theorem coh_run {A : App V} {σ : Sig → V} {rs : List (Run V)} (h : Coh A σ rs) {i : Inst V}
    (hi : i ∈ insts A σ (states A rs)) (ha : i.isAsync = true) :
    ∃ r ∈ rs, r.inst = i ∧ look rs i.path = some r ∧ states A rs i = (r.res A).st := by
  have : i ∈ rs.map (·.inst) := by rw [h.1]; exact List.mem_filter.2 ⟨hi, ha⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 this
  obtain ⟨s, hs⟩ := look_isSome hr
  obtain ⟨h1, h2⟩ := look_spec hs
  have := walk_inj A.tmpl Ctx.root _ (coh_mem h h1).1 _ hi h2
  exact ⟨s, h1, this, hs, by simp only [states, hs]⟩

/-- A table is coherent, however the runs are chosen. (sec-async-batch-view: validation) -/
theorem coh_table {A : App V} {σ : Sig → V} {f : Inst V → Run V} (hf : ∀ i, (f i).inst = i ∧ (f i).view = σ) :
    Coh A σ (table A σ f) ∧ insts A σ (states A (table A σ f)) = insts A σ (fun i => ((f i).res A).st) ∧
      ∀ i ∈ insts A σ (states A (table A σ f)), i.isAsync = true → look (table A σ f) i.path = some (f i) := by
  have key : ∀ i ∈ insts A σ (fun i => ((f i).res A).st), i.isAsync = true → look (table A σ f) i.path = some (f i) := by
    intro i hi ha
    have hm : f i ∈ table A σ f := List.mem_map_of_mem (List.mem_filter.2 ⟨hi, ha⟩)
    obtain ⟨s, hs⟩ := look_isSome hm
    rw [(hf i).1] at hs
    obtain ⟨h1, h2⟩ := look_spec hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
    rw [(hf j).1] at h2
    rw [hs, walk_inj A.tmpl Ctx.root _ (List.mem_filter.1 hj).1 _ hi h2]
  have hw : insts A σ (states A (table A σ f)) = insts A σ (fun i => ((f i).res A).st) :=
    walk_congr _ _ (fun i hi ha => by simp only [states, key i hi ha])
  refine ⟨⟨?_, ?_⟩, hw, fun i hi ha => key i (hw ▸ hi) ha⟩
  · rw [hw, table, List.map_map]
    have : (fun r : Run V => r.inst) ∘ f = id := funext (fun i => (hf i).1)
    rw [this, List.map_id]
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact (hf i).2

/-! ## The choice of a run -/

/-- The run that a world has for an expression is a new one, or a run that it knew and could use, whose reads found the
  values of the world. (sec-async-batch-view: validation) -/
theorem pick_cases (A : App V) (σ : Sig → V) (uo ub : Run V → Bool) (own base : List (Run V)) (seq bid : Nat) (i : Inst V) :
    pick A σ uo ub own base seq bid i = fresh σ seq bid i ∨
      ∃ r, (r ∈ own ∧ uo r = true ∨ r ∈ base ∧ ub r = true) ∧ r.inst.path = i.path ∧ okR A σ i r = true ∧
        pick A σ uo ub own base seq bid i = take σ i r := by
  unfold pick
  split
  · rename_i b hb
    have h1 := List.mem_of_find?_eq_some hb
    have h2 := List.find?_some hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact .inr ⟨b, .inr ⟨h1, h2.2.2⟩, h2.1, h2.2.1, rfl⟩
  · split
    · rename_i o ho
      obtain ⟨h3, h4⟩ := look_spec ho
      split
      · rename_i h5
        simp only [Bool.and_eq_true] at h5
        exact .inr ⟨o, .inl ⟨h3, h5.1.2⟩, h4, h5.1.1, rfl⟩
      · exact .inl rfl
    · exact .inl rfl

theorem pick_inst (A : App V) (σ : Sig → V) (uo ub : Run V → Bool) (own base : List (Run V)) (seq bid : Nat) (i : Inst V) :
    (pick A σ uo ub own base seq bid i).inst = i ∧ (pick A σ uo ub own base seq bid i).view = σ := by
  rcases pick_cases A σ uo ub own base seq bid i with h | ⟨r, -, -, -, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- The run is of an async expression of the template, at its place. (sec-async-terms) -/
def Placed (A : App V) (r : Run V) : Prop :=
  (∃ σ ch, r.inst ∈ insts A σ ch) ∧ r.inst.isAsync = true ∧ r.rid.path = r.inst.path

theorem placed_same {A : App V} {r : Run V} (h : Placed A r) {σ : Sig → V} {ch : Inst V → PSt V} {i : Inst V}
    (hi : i ∈ insts A σ ch) (hp : r.inst.path = i.path) : SameE r.inst i := by
  obtain ⟨⟨σ', ch', h⟩, -, -⟩ := h
  exact walk_same A.tmpl Ctx.root Ctx.root rfl _ h _ hi hp

/-- A run that is taken over did the same in the new world. (sec-async-batch-view: validation) -/
theorem take_res {A : App V} {σ : Sig → V} {i : Inst V} {r : Run V} (hs : SameE r.inst i) (h : okR A σ i r = true) :
    (take σ i r).res A = r.res A := by
  obtain ⟨-, -, h3, h4⟩ := hs
  simp only [take, Run.res, ← h3, ← h4]
  exact eval_ok h

/-- Every outcome that the run used is that of an operand that it awaited: there was a call with this operand, and its
  promise settled with this outcome. (async.expr.value) -/
def Led (A : App V) (log : List (Ev V)) (r : Run V) : Prop :=
  ∀ k o, r.ans[k]? = some o → ∃ v, (r.res A).ops[k]? = some v ∧ .settle (r.rid, k) o ∈ log ∧
    ∃ r0, .call r0 v ∈ log ∧ r0.cid = (r.rid, k)

/-- If the run awaits an operand, the call was made. (sec-createasyncexpression) -/
def LedW (A : App V) (log : List (Ev V)) (r : Run V) : Prop :=
  ∀ v, (r.res A).st = .wait v → ∃ r0, .call r0 v ∈ log ∧ r0.cid = r.cid

/-- What holds of every run. (sec-async-terms) -/
def Good (A : App V) (log : List (Ev V)) (n : Nat) (r : Run V) : Prop := Placed A r ∧ Led A log r ∧ r.rid.seq < n

theorem Led.mono {A : App V} {log log' : List (Ev V)} {r : Run V} (h : Led A log r) (hl : ∀ e ∈ log, e ∈ log') :
    Led A log' r := by
  intro k o hk
  obtain ⟨v, h1, h2, r0, h3, h4⟩ := h k o hk
  exact ⟨v, h1, hl _ h2, r0, hl _ h3, h4⟩

theorem LedW.mono {A : App V} {log log' : List (Ev V)} {r : Run V} (h : LedW A log r) (hl : ∀ e ∈ log, e ∈ log') :
    LedW A log' r := by
  intro v hv
  obtain ⟨r0, h1, h2⟩ := h v hv
  exact ⟨r0, hl _ h1, h2⟩

theorem Good.mono {A : App V} {log log' : List (Ev V)} {n m : Nat} {r : Run V} (h : Good A log n r)
    (hl : ∀ e ∈ log, e ∈ log') (hn : n ≤ m) : Good A log' m r :=
  ⟨h.1, h.2.1.mono hl, Nat.lt_of_lt_of_le h.2.2 hn⟩

/-- A run of a table comes from a known run with the same identity and state, or is new. -/
def From (A : App V) (uo ub : Run V → Bool) (seq : Nat) (own base : List (Run V)) (r : Run V) : Prop :=
  r.rid.seq = seq ∨ ∃ r0, (r0 ∈ own ∧ uo r0 = true ∨ r0 ∈ base ∧ ub r0 = true) ∧ r0.rid = r.rid ∧
    r0.inst.kind = r.inst.kind ∧ ∀ gone, late A gone r = late A gone r0

theorem pick_good {A : App V} {σ : Sig → V} {uo ub : Run V → Bool} {own base : List (Run V)} {seq bid : Nat} {i : Inst V}
    {log : List (Ev V)} {n : Nat} (hr : ∀ r ∈ own ++ base, Good A log n r) (hs : seq < n) {ch : Inst V → PSt V}
    (hi : i ∈ insts A σ ch) (ha : i.isAsync = true) :
    Good A log n (pick A σ uo ub own base seq bid i) ∧ From A uo ub seq own base (pick A σ uo ub own base seq bid i) := by
  rcases pick_cases A σ uo ub own base seq bid i with h | ⟨r, h1, h2, h3, h⟩ <;> rw [h]
  · exact ⟨⟨⟨⟨σ, ch, hi⟩, ha, rfl⟩, fun k o hk => by simp [fresh] at hk, hs⟩, .inl rfl⟩
  · obtain ⟨g1, g2, g3⟩ := hr r (List.mem_append.2 (h1.imp (·.1) (·.1)))
    have hsame := placed_same g1 hi h2
    have hres := take_res hsame h3
    refine ⟨⟨⟨⟨σ, ch, hi⟩, ha, g1.2.2.trans h2⟩, ?_, g3⟩, .inr ⟨r, h1, rfl, hsame.2.1, ?_⟩⟩
    · intro k o hk
      rw [hres]
      exact g2 k o hk
    · intro gone
      simp only [late, waits, hres]
      rfl

theorem table_good {A : App V} {σ : Sig → V} {uo ub : Run V → Bool} {own base : List (Run V)} {seq bid : Nat}
    {log : List (Ev V)} {n : Nat} (hr : ∀ r ∈ own ++ base, Good A log n r) (hs : seq < n) :
    ∀ r ∈ table A σ (pick A σ uo ub own base seq bid), Good A log n r ∧ From A uo ub seq own base r := by
  intro r h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  exact pick_good hr hs h1 h2

/-! ## The log -/

theorem logCalls_spec (A : App V) : ∀ (rs : List (Run V)) (log : List (Ev V)),
    (∃ ext, logCalls A rs log = log ++ ext ∧ ∀ e ∈ ext, ∃ r ∈ rs, ∃ v, e = .call r v ∧ (r.res A).st = .wait v) ∧
      ∀ r ∈ rs, LedW A (logCalls A rs log) r
  | [], log => ⟨⟨[], by simp [logCalls], by simp⟩, by simp⟩
  | r :: rs, log => by
    simp only [logCalls]
    generalize hl : logCall A r log = log'
    unfold logCall at hl
    obtain ⟨⟨ext, h1, h2⟩, h3⟩ := logCalls_spec A rs log'
    have h4 : (∃ ext, log' = log ++ ext ∧ ∀ e ∈ ext, ∃ v, e = .call r v ∧ (r.res A).st = .wait v) ∧ LedW A log' r := by
      cases hst : (r.res A).st with
      | done o => rw [hst] at hl; subst hl; exact ⟨⟨[], by simp, by simp⟩, fun v hv => by rw [hst] at hv; cases hv⟩
      | stuck => rw [hst] at hl; subst hl; exact ⟨⟨[], by simp, by simp⟩, fun v hv => by rw [hst] at hv; cases hv⟩
      | wait v =>
        rw [hst] at hl
        simp only at hl
        split at hl
        · rename_i hc
          subst hl
          refine ⟨⟨[], by simp, by simp⟩, fun w hw => ?_⟩
          rw [hst] at hw; cases hw
          simp only [called, List.any_eq_true] at hc
          obtain ⟨e, he, hc⟩ := hc
          split at hc
          · rename_i r0 w
            simp only [decide_eq_true_eq] at hc
            obtain ⟨hc, rfl⟩ := hc
            exact ⟨r0, he, hc⟩
          · cases hc
        · subst hl
          refine ⟨⟨_, rfl, fun e he => ⟨v, List.mem_singleton.1 he, rfl⟩⟩, fun w hw => ?_⟩
          rw [hst] at hw; cases hw
          exact ⟨r, by simp, rfl⟩
    obtain ⟨⟨ext', h5, h6⟩, h7⟩ := h4
    refine ⟨⟨ext' ++ ext, by rw [h1, h5]; simp, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨v, h⟩ := h6 e he; exact ⟨r, List.mem_cons_self, v, h⟩
      · obtain ⟨s, hs, h⟩ := h2 e he; exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h7.mono (fun e he => by rw [h1]; exact List.mem_append_left _ he)
      · exact h3 s hs

theorem logCalls_mono (A : App V) (rs : List (Run V)) (log : List (Ev V)) : ∀ e ∈ log, e ∈ logCalls A rs log := by
  obtain ⟨⟨ext, h, -⟩, -⟩ := logCalls_spec A rs log
  intro e he; rw [h]; exact List.mem_append_left _ he

theorem logCalls_mem {A : App V} {rs : List (Run V)} {log : List (Ev V)} {e : Ev V} (he : e ∈ logCalls A rs log) :
    e ∈ log ∨ ∃ r ∈ rs, ∃ v, e = .call r v ∧ (r.res A).st = .wait v := by
  obtain ⟨⟨ext, h, h2⟩, -⟩ := logCalls_spec A rs log
  rw [h] at he
  exact (List.mem_append.1 he).imp id (h2 e)

/-! ## The invariants -/

/-- The run is one of a coherent table, or a later state of one: the evaluation was started for an expression in content
  that the blocks selected. (async.expr.untaken-branch) -/
def Started (A : App V) (r : Run V) : Prop :=
  ∃ σ rs, Coh A σ rs ∧ ∃ s ∈ rs, s.rid = r.rid ∧ s.inst = r.inst

/-- The invariants of a state whose batches have to be validated again. -/
structure Pre (A : App V) (st : St V) : Prop where
  /-- The table of the real world is coherent for the committed values. -/
  coh : Coh A (world A st) st.recs
  /-- Every async expression in content that shows has settled. -/
  vis : ∀ r ∈ st.recs, blocks A st.rev r = false
  good : ∀ r ∈ held st ++ st.aw, Good A st.log st.nseq r
  ledW : ∀ r ∈ st.recs, LedW A st.log r
  /-- The latest evaluation of the operand of an await block is known. -/
  top : ∀ r ∈ held st, isOp r = true → ∃ l ∈ st.aw, l.rid.path = r.rid.path ∧ r.rid.seq ≤ l.rid.seq
  calls : ∀ r v, .call r v ∈ st.log → Started A r
  aws : ∀ r ∈ st.aw, Started A r
  awo : ∀ r ∈ st.aw, isOp r = true
  ids : (st.bs.map (·.id)).Nodup
  clk : ∀ b ∈ st.bs, b.id < st.clock
  gseq : ∀ x ∈ st.gone, x.1.seq < st.nseq
  /-- The promises whose settlement is in the log have settled, and those of the earlier operands of their runs. -/
  gset : ∀ x o, .settle x o ∈ st.log → x ∈ st.gone
  gpre : ∀ ρ m, (ρ, m) ∈ st.gone → ∀ k < m, (ρ, k) ∈ st.gone
  /-- If an await block of the real world still shows the branch for a promise that has settled, the batch that makes the
    content of the other branch is open. -/
  lateW : ∀ r ∈ st.recs, late A st.gone r = true → ∃ b ∈ st.bs, b.inner = true
  /-- Only the operand of an await block can wait for a promise that has settled. -/
  lateO : ∀ r ∈ held st, late A st.gone r = true → isOp r = true

/-- The invariants of a state whose batches are validated. -/
structure Mid (A : App V) (st : St V) : Prop extends Pre A st where
  bcoh : ∀ b ∈ st.bs, Coh A (view A st b) b.runs
  bledW : ∀ b ∈ st.bs, ∀ r ∈ b.runs, LedW A st.log r
  blate : ∀ b ∈ st.bs, ∀ r ∈ b.runs, late A st.gone r = true → b.inner = false ∧ ∃ b' ∈ st.bs, b'.inner = true

/-- The invariants of the state after an input. -/
structure Rest (A : App V) (st : St V) : Prop extends Mid A st where
  /-- A batch that is open has blocking pending work. -/
  waits : ∀ b ∈ st.bs, ready A st.rev b = false
  awW : ∀ r ∈ st.aw, LedW A st.log r

omit [Inhabited V] [DecidableEq V] in
theorem mem_held {st : St V} {r : Run V} : r ∈ held st ↔ r ∈ st.recs ∨ ∃ b ∈ st.bs, r ∈ b.runs := by
  simp only [held, List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨b, hb, rfl⟩, h⟩)
    · exact .inl h
    · exact .inr ⟨b, hb, h⟩
  · rintro (h | ⟨b, hb, h⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨b, hb, rfl⟩, h⟩

theorem coh_started {A : App V} {σ : Sig → V} {rs : List (Run V)} (h : Coh A σ rs) {r : Run V} (hr : r ∈ rs) :
    Started A r := ⟨σ, rs, h, r, hr, rfl, rfl⟩

/-! ## Validation -/

/-- What identifies a batch and what its view depends on. (sec-async-batch-view) -/
def Batch.sig (b : Batch V) : Nat × List Nat × List (W V) := (b.id, b.ids, b.ws)

omit [DecidableEq V] in
theorem key_of_sig {l l' : List (Batch V)} (h : l.map Batch.sig = l'.map Batch.sig) :
    l.map Batch.key = l'.map Batch.key := by
  have := congrArg (List.map (fun x : Nat × List Nat × List (W V) => (x.1, x.2.2))) h
  rw [List.map_map, List.map_map] at this
  exact this

theorem valL_sigs (A : App V) (st : St V) : ∀ (bs : List (Batch V)) (seq : Nat) (acc : List (Batch V)),
    (valL A st seq acc bs).map Batch.sig = (acc ++ bs).map Batch.sig
  | [], seq, acc => by simp [valL]
  | b :: bs, seq, acc => by
    rw [valL, valL_sigs A st bs]
    simp [Batch.sig]

theorem baseOf_mem {recs : List (Run V)} {acc : List (Batch V)} {b : Batch V} {r : Run V} (h : r ∈ baseOf recs acc b) :
    r ∈ recs ∨ ∃ a ∈ acc, r ∈ a.runs := by
  simp only [baseOf, List.mem_append, List.mem_flatten, List.mem_map, List.mem_reverse, List.mem_filter] at h
  rcases h with ⟨_, ⟨a, ⟨ha, -⟩, rfl⟩, h⟩ | h
  · exact .inr ⟨a, ha, h⟩
  · exact .inl h

theorem valL_spec {A : App V} {st : St V} {Q : Batch V → Prop} {B : List (Batch V)} {N M : Nat}
    (hQ : ∀ seq acc, ∀ b ∈ B, N ≤ seq → seq < M → (∀ a ∈ acc, Q a) → Q { b with runs := valB A st seq acc b }) :
    ∀ (bs : List (Batch V)) (seq : Nat) (acc : List (Batch V)), (∀ b ∈ bs, b ∈ B) → N ≤ seq → seq + bs.length ≤ M →
      (∀ a ∈ acc, Q a) → ∀ a ∈ valL A st seq acc bs, Q a
  | [], seq, acc, _, _, _, h => h
  | b :: bs, seq, acc, hB, h1, h2, h => by
    rw [valL]
    simp only [List.length_cons] at h2
    refine valL_spec hQ bs (seq + 1) _ (fun x hx => hB x (List.mem_cons_of_mem _ hx)) (by omega) (by omega) ?_
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha
    · rw [List.mem_singleton.1 ha]
      exact hQ seq acc b (hB b List.mem_cons_self) h1 (by omega) h

theorem validate_mid {A : App V} {st : St V} (h : Pre A st) : Mid A (validate A st) := by
  have hN : st.nseq ≤ st.nseq + st.bs.length := Nat.le_add_right _ _
  have hsig := valL_sigs A st st.bs st.nseq []
  simp only [List.nil_append] at hsig
  have hview : ∀ b, view A (validate A st) b = view A st b := by
    intro b
    show viewK A st.done ((valL A st st.nseq [] st.bs).map Batch.key) b.key = viewK A st.done (st.bs.map Batch.key) b.key
    rw [key_of_sig hsig]
  have hsm : ∀ b ∈ st.bs, ∃ b' ∈ valL A st st.nseq [] st.bs, b'.sig = b.sig := by
    intro b hb
    have : b.sig ∈ (valL A st st.nseq [] st.bs).map Batch.sig := by rw [hsig]; exact List.mem_map_of_mem hb
    obtain ⟨b', h1, h2⟩ := List.mem_map.1 this
    exact ⟨b', h1, h2⟩
  have hsm' : ∀ b ∈ valL A st st.nseq [] st.bs, ∃ b' ∈ st.bs, b'.sig = b.sig := by
    intro b hb
    have : b.sig ∈ st.bs.map Batch.sig := by rw [← hsig]; exact List.mem_map_of_mem hb
    obtain ⟨b', h1, h2⟩ := List.mem_map.1 this
    exact ⟨b', h1, h2⟩
  have hg0 : ∀ r ∈ held st, Good A st.log (st.nseq + st.bs.length) r := fun r hr =>
    (h.good r (List.mem_append_left _ hr)).mono (fun _ he => he) hN
  have hfr : ∀ r : Run V, st.nseq ≤ r.rid.seq → late A st.gone r = false := by
    intro r hr
    simp only [late, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine .inr (fun hg => ?_)
    have : r.rid.seq < st.nseq := h.gseq _ hg
    omega
  have spec := valL_spec (A := A) (st := st) (B := st.bs) (N := st.nseq) (M := st.nseq + st.bs.length)
    (Q := fun b => (∀ r ∈ b.runs, Good A st.log (st.nseq + st.bs.length) r ∧
      (st.nseq ≤ r.rid.seq ∨ ∃ r0 ∈ held st, r0.rid = r.rid ∧ r0.inst.kind = r.inst.kind) ∧
      (late A st.gone r = true → b.inner = false ∧ isOp r = true ∧ ∃ s ∈ st.recs, late A st.gone s = true)) ∧ Coh A (view A st b) b.runs)
    (by
      intro seq acc b hb h1 h2 hacc
      refine ⟨?_, (coh_table (fun i => pick_inst ..)).1⟩
      intro r hr
      have hs : ∀ s ∈ b.runs ++ baseOf st.recs acc b, Good A st.log (st.nseq + st.bs.length) s ∧
          (st.nseq ≤ s.rid.seq ∨ ∃ r0 ∈ held st, r0.rid = s.rid ∧ r0.inst.kind = s.inst.kind) := by
        intro s hs
        rcases List.mem_append.1 hs with hs | hs
        · have := mem_held.2 (.inr ⟨b, hb, hs⟩)
          exact ⟨hg0 s this, .inr ⟨s, this, rfl, rfl⟩⟩
        · rcases baseOf_mem hs with hs | ⟨a, ha, hs⟩
          · have := mem_held.2 (.inl hs)
            exact ⟨hg0 s this, .inr ⟨s, this, rfl, rfl⟩⟩
          · have := (hacc a ha).1 s hs
            exact ⟨this.1, this.2.1⟩
      obtain ⟨g, f⟩ := table_good (fun s hs' => (hs s hs').1) h2 r hr
      refine ⟨g, ?_, ?_⟩
      · rcases f with f | ⟨r0, h3, h4, h5, -⟩
        · exact .inl (by omega)
        · rcases (hs r0 (List.mem_append.2 (h3.imp (·.1) (·.1)))).2 with h6 | ⟨r1, h6, h7, h8⟩
          · exact .inl (h4 ▸ h6)
          · exact .inr ⟨r1, h6, h7.trans h4, h8.trans h5⟩
      · intro hl
        rcases f with f | ⟨r0, h3, -, hk, h5⟩
        · rw [hfr r (by omega)] at hl; cases hl
        · rw [h5] at hl
          rcases h3 with ⟨-, h3⟩ | ⟨h3, h6⟩
          · simp [useOwn, hl] at h3
          · have h7 : b.inner = false := by simpa [useBase, hl] using h6
            refine ⟨h7, ?_⟩
            have ho : isOp r0 = true ∧ ∃ s ∈ st.recs, late A st.gone s = true := by
              rcases baseOf_mem h3 with h3 | ⟨a, ha, h3⟩
              · exact ⟨h.lateO r0 (mem_held.2 (.inl h3)) hl, r0, h3, hl⟩
              · exact (((hacc a ha).1 r0 h3).2.2 hl).2
            exact ⟨by simpa [isOp, hk] using ho.1, ho.2⟩)
    st.bs st.nseq [] (fun _ hb => hb) (Nat.le_refl _) (Nat.le_refl _) (by simp)
  have hcoh : ∀ b ∈ valL A st st.nseq [] st.bs, Coh A (view A st b) b.runs := fun b hb => (spec b hb).2
  have hrs : ∀ {r}, r ∈ ((valL A st st.nseq [] st.bs).map (·.runs)).flatten → ∃ b ∈ valL A st st.nseq [] st.bs, r ∈ b.runs := by
    intro r hr
    simp only [List.mem_flatten, List.mem_map] at hr
    obtain ⟨_, ⟨b, hb, rfl⟩, hr⟩ := hr
    exact ⟨b, hb, hr⟩
  have hinner : ∀ r ∈ st.recs, late A st.gone r = true → ∃ b ∈ valL A st st.nseq [] st.bs, b.inner = true := by
    intro r hr hl
    obtain ⟨b, hb, hi⟩ := h.lateW r hr hl
    obtain ⟨b', hb', e⟩ := hsm b hb
    exact ⟨b', hb', by rw [Batch.inner, show b'.ws = b.ws from congrArg (·.2.2) e]; exact hi⟩
  have hmono := logCalls_mono A ((valL A st st.nseq [] st.bs).map (·.runs)).flatten st.log
  refine { coh := h.coh, vis := h.vis, good := ?_, ledW := fun r hr => (h.ledW r hr).mono hmono, top := ?_,
           calls := ?_, aws := ?_, awo := ?_, ids := ?_, clk := ?_, gseq := fun x hx => Nat.lt_of_lt_of_le (h.gseq x hx) hN,
           gset := ?_, gpre := h.gpre, lateW := hinner, lateO := ?_, bcoh := ?_, bledW := ?_, blate := ?_ }
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
      · exact (hg0 r (mem_held.2 (.inl hr))).mono hmono (Nat.le_refl _)
      · exact ((spec b hb).1 r hr).1.mono hmono (Nat.le_refl _)
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b, hb, hr⟩ := hrs (List.mem_filter.1 hr).1
        exact ((spec b hb).1 r hr).1.mono hmono (Nat.le_refl _)
      · exact (h.good r (List.mem_append_right _ hr)).mono hmono hN
  · have old : ∀ r ∈ held st, isOp r = true → ∃ l ∈ (validate A st).aw, l.rid.path = r.rid.path ∧ r.rid.seq ≤ l.rid.seq := by
      intro r hr ho
      obtain ⟨l, h1, h2⟩ := h.top r hr ho
      exact ⟨l, List.mem_append_right _ h1, h2⟩
    intro r hr ho
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · exact old r (mem_held.2 (.inl hr)) ho
    · rcases ((spec b hb).1 r hr).2.1 with h1 | ⟨r0, h1, h2, h3⟩
      · refine ⟨r, List.mem_append_left _ (List.mem_filter.2 ⟨?_, by simp [ho, h1]⟩), rfl, Nat.le_refl _⟩
        exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, hr⟩
      · have := old r0 h1 (by simpa [isOp, h3] using ho)
        rwa [h2] at this
  · intro r v he
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · exact h.calls r v he
    · cases e
      obtain ⟨b, hb, hr⟩ := hrs hs
      exact coh_started (hcoh b hb) hr
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨b, hb, hr⟩ := hrs (List.mem_filter.1 hr).1
      exact coh_started (hcoh b hb) hr
    · exact h.aws r hr
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := (List.mem_filter.1 hr).2
      simp only [Bool.and_eq_true] at this
      exact this.1
    · exact h.awo r hr
  · have : (validate A st).bs.map (·.id) = st.bs.map (·.id) := by
      have := congrArg (List.map (fun x : Nat × List Nat × List (W V) => x.1)) hsig
      rw [List.map_map, List.map_map] at this
      exact this
    rw [this]; exact h.ids
  · intro b hb
    obtain ⟨b', h1, h2⟩ := hsm' b hb
    have := h.clk b' h1
    rwa [show b'.id = b.id from congrArg (·.1) h2] at this
  · intro x o he
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · exact h.gset x o he
    · cases e
  · intro r hr hl
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · exact h.lateO r (mem_held.2 (.inl hr)) hl
    · exact (((spec b hb).1 r hr).2.2 hl).2.1
  · intro b hb
    rw [hview]; exact hcoh b hb
  · intro b hb r hr
    exact (logCalls_spec A _ st.log).2 r (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, hr⟩)
  · intro b hb r hr hl
    obtain ⟨h1, -, s, hs, h2⟩ := ((spec b hb).1 r hr).2.2 hl
    exact ⟨h1, hinner s hs h2⟩

/-! ## The steps of settlement -/

omit [Inhabited V] in
theorem vis_mono {rev rev' : List (Path V)} (h : ∀ u ∈ rev', u ∈ rev) {i : Inst V} (hi : i.vis rev' = true) :
    i.vis rev = true := vis_iff.2 (fun u hu => h u (vis_iff.1 hi u hu))

theorem blocks_mono {A : App V} {rev rev' : List (Path V)} (h : ∀ u ∈ rev', u ∈ rev) {r : Run V}
    (hr : blocks A rev r = false) : blocks A rev' r = false := by
  cases hv : r.inst.vis rev' with
  | false => simp [blocks, hv]
  | true => simpa [blocks, hv, vis_mono h hv] using hr

theorem revealL_vis {A : App V} {recs : List (Run V)} : ∀ (us : List (Inst V)) (rev : List (Path V)),
    (∀ r ∈ recs, blocks A rev r = false) → ∀ r ∈ recs, blocks A (revealL A recs us rev) r = false
  | [], _, h => h
  | u :: us, rev, h => by
    rw [revealL]
    refine revealL_vis us _ ?_
    split
    · rename_i hs
      simp only [shows, Bool.and_eq_true, List.all_eq_true] at hs
      intro r hr
      simpa using hs.2 r hr
    · exact h

theorem reveal_pre {A : App V} {st : St V} (h : Pre A st) : Pre A (reveal A st) := by
  have hm : ∀ e ∈ st.log, e ∈ (reveal A st).log := fun e he => List.mem_append_left _ he
  refine { h with vis := revealL_vis _ _ h.vis, good := fun r hr => (h.good r hr).mono hm (Nat.le_refl _),
                  ledW := fun r hr => (h.ledW r hr).mono hm, calls := ?_, gset := ?_ }
  · intro r v he
    rcases List.mem_append.1 he with he | he
    · exact h.calls r v he
    · obtain ⟨u, -, e⟩ := List.mem_map.1 he; cases e
  · intro x o he
    rcases List.mem_append.1 he with he | he
    · exact h.gset x o he
    · obtain ⟨u, -, e⟩ := List.mem_map.1 he; cases e

theorem nearest_none {bs : List (Batch V)} {c : Batch V} (h : nearest bs c = none) :
    bs.filter (fun a => incl c.key a.key) = [] := by simpa [nearest] using h

/-- The view of a batch that includes no other batch is the real world after its commit. (sec-commitbatch) -/
theorem view_alone {A : App V} {st : St V} {c : Batch V} (h : nearest st.bs c = none) :
    view A st c = sg A (c.ws ++ st.done) := by
  have : (st.bs.map Batch.key).filter (incl c.key) = [] := by
    rw [List.filter_map]
    have := nearest_none h
    simp only [Function.comp_def]
    rw [this]; rfl
  simp only [view, viewK, this]
  simp [Batch.key]

omit [Inhabited V] [DecidableEq V] in
theorem id_inj {bs : List (Batch V)} (h : (bs.map (·.id)).Nodup) {a b : Batch V} (ha : a ∈ bs) (hb : b ∈ bs)
    (e : a.id = b.id) : a = b := by
  induction bs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at e; exact absurd e.symm (h.1 b hb)
    · rw [hb] at e; exact absurd e (h.1 a ha)
    · exact ih h.2 ha hb

theorem commit_pre {A : App V} {st : St V} (h : Mid A st) {c : Batch V} (hc : c ∈ st.bs)
    (hr : ready A st.rev c = true) (hn : nearest st.bs c = none) : Pre A (commitB A st c) := by
  have hm : ∀ e ∈ st.log, e ∈ (commitB A st c).log := fun e he => List.mem_append_left _ he
  have hh : ∀ r ∈ held (commitB A st c), r ∈ held st := by
    intro r hr
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · exact mem_held.2 (.inr ⟨c, hc, hr⟩)
    · exact mem_held.2 (.inr ⟨b, (List.mem_filter.1 hb).1, hr⟩)
  have hf : ((commitB A st c).bs).Sublist st.bs := List.filter_sublist
  refine { coh := ?_, vis := ?_, good := ?_, ledW := fun r hr => (h.bledW c hc r hr).mono hm,
           top := fun r hr ho => h.top r (hh r hr) ho, calls := ?_, aws := h.aws, awo := h.awo,
           ids := h.ids.sublist (hf.map _), clk := fun b hb => h.clk b (hf.subset hb), gseq := h.gseq, gset := ?_,
           gpre := h.gpre, lateW := ?_, lateO := fun r hr hl => h.lateO r (hh r hr) hl }
  · have := h.bcoh c hc
    rw [view_alone hn] at this
    exact this
  · intro r hr'
    have := List.all_eq_true.1 hr r hr'
    exact blocks_mono (fun u hu => (List.mem_filter.1 hu).1) (by simpa using this)
  · intro r hr
    refine (h.good r ?_).mono hm (Nat.le_refl _)
    exact List.mem_append.2 ((List.mem_append.1 hr).imp (hh r) id)
  · intro r v he
    rcases List.mem_append.1 he with he | he
    · exact h.calls r v he
    · cases List.mem_singleton.1 he
  · intro x o he
    rcases List.mem_append.1 he with he | he
    · exact h.gset x o he
    · cases List.mem_singleton.1 he
  · intro r hr hl
    obtain ⟨h1, b, hb, h2⟩ := h.blate c hc r hr hl
    refine ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, h2⟩
    simp only [ne_eq, decide_eq_true_eq]
    intro e
    rw [id_inj h.ids hb hc e, h1] at h2; cases h2

omit [Inhabited V] [DecidableEq V] in
theorem merge_mem {st : St V} {a c b : Batch V} (hb : b ∈ (mergeB st a c).bs) :
    (∃ b' ∈ st.bs, b = b') ∨ b.runs = c.runs ++ a.runs := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  split
  · exact .inr rfl
  · exact .inl ⟨x, (List.mem_filter.1 hx).1, rfl⟩

theorem merge_pre {A : App V} {st : St V} (h : Mid A st) {a c : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs)
    (hi : incl c.key a.key = true) : Pre A (mergeB st a c) := by
  have hh : ∀ r ∈ held (mergeB st a c), r ∈ held st := by
    intro r hr
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · exact mem_held.2 (.inl hr)
    · rcases merge_mem hb with ⟨b', hb', rfl⟩ | e
      · exact mem_held.2 (.inr ⟨b, hb', hr⟩)
      · rw [e] at hr
        rcases List.mem_append.1 hr with hr | hr
        · exact mem_held.2 (.inr ⟨c, hc, hr⟩)
        · exact mem_held.2 (.inr ⟨a, ha, hr⟩)
  have hids : (mergeB st a c).bs.map (·.id) = (st.bs.filter (fun x => decide (x.id ≠ c.id))).map (·.id) := by
    simp only [mergeB, List.map_map]
    refine List.map_congr_left (fun x _ => ?_)
    simp only [Function.comp_def]
    split
    · rename_i e; exact e.symm
    · rfl
  have hs : (st.bs.filter (fun x => decide (x.id ≠ c.id))).Sublist st.bs := List.filter_sublist
  have hca : c.inner = false ∧ a.inner = false := by
    simp only [incl, Batch.key, Bool.and_eq_true, List.any_eq_true] at hi
    obtain ⟨-, w, hw, w', hw', -⟩ := hi
    constructor
    · cases hc' : c.ws with
      | nil => rw [hc'] at hw; cases hw
      | cons => simp [Batch.inner, hc']
    · cases hc' : a.ws with
      | nil => rw [hc'] at hw'; cases hw'
      | cons => simp [Batch.inner, hc']
  refine { h.toPre with good := fun r hr => h.good r (List.mem_append.2 ((List.mem_append.1 hr).imp (hh r) id)),
                        top := fun r hr ho => h.top r (hh r hr) ho, ids := ?_, clk := ?_, lateW := ?_, lateO := fun r hr hl => h.lateO r (hh r hr) hl }
  · rw [hids]; exact h.ids.sublist (hs.map _)
  · intro b hb
    have : b.id ∈ (mergeB st a c).bs.map (·.id) := List.mem_map_of_mem hb
    rw [hids] at this
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    have := h.clk x (hs.subset hx)
    rw [← e]; exact this
  · intro r hr hl
    obtain ⟨b, hb, h2⟩ := h.lateW r hr hl
    refine ⟨b, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, ?_⟩, h2⟩
    · simp only [ne_eq, decide_eq_true_eq]
      intro e; rw [id_inj h.ids hb hc e, hca.1] at h2; cases h2
    · rw [ite_eq_right]
      intro e; rw [id_inj h.ids hb ha e, hca.2] at h2; cases h2

theorem nearest_mem {bs : List (Batch V)} {a c : Batch V} (h : nearest bs c = some a) : a ∈ bs ∧ incl c.key a.key = true :=
  List.mem_filter.1 (List.mem_of_getLast? h)

/-- One step of settlement: it keeps the invariants, and one batch less is open. (sec-commitbatch) -/
theorem advance_mid {A : App V} {st st' : St V} (h : Mid A st) (ha : advance A st = some st') :
    Mid A st' ∧ st'.bs.length < st.bs.length := by
  have hlen : ∀ s : St V, (validate A s).bs.length = s.bs.length := by
    intro s
    have := congrArg List.length (valL_sigs A s s.bs s.nseq [])
    simp only [List.length_map, List.nil_append] at this
    exact this
  have hf : ∀ {c}, c ∈ st.bs → (st.bs.filter (fun x => decide (x.id ≠ c.id))).length < st.bs.length := by
    intro c hc
    rw [← Nat.not_le]
    intro hle
    have := List.length_filter_eq_length_iff.1 (Nat.le_antisymm (List.length_filter_le _ _) hle) c hc
    simp at this
  unfold advance at ha
  split at ha
  · rename_i c hc
    have h1 := List.mem_of_find?_eq_some hc
    have h2 := List.find?_some hc
    split at ha
    · rename_i a hn
      cases ha
      exact ⟨validate_mid (merge_pre h (nearest_mem hn).1 h1 (nearest_mem hn).2), by
        rw [hlen]; simp only [mergeB, List.length_map]; exact hf h1⟩
    · rename_i hn
      cases ha
      exact ⟨validate_mid (reveal_pre (commit_pre h h1 h2 hn)), by rw [hlen]; exact hf h1⟩
  · cases ha

theorem advance_none {A : App V} {st : St V} (h : advance A st = none) : ∀ b ∈ st.bs, ready A st.rev b = false := by
  unfold advance at h
  split at h
  · split at h <;> cases h
  · rename_i hf; intro b hb; simpa using List.find?_eq_none.1 hf b hb

theorem stab_mid {A : App V} : ∀ (n : Nat) (st : St V), st.bs.length ≤ n → Mid A st →
    Mid A (stab A n st) ∧ ∀ b ∈ (stab A n st).bs, ready A (stab A n st).rev b = false
  | 0, st, hn, h => ⟨h, fun b hb => by
      rw [stab, List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at hb; cases hb⟩
  | n + 1, st, hn, h => by
    rw [stab]
    split
    · rename_i ha; exact ⟨h, advance_none ha⟩
    · rename_i st' ha
      obtain ⟨h1, h2⟩ := advance_mid h ha
      exact stab_mid n st' (by omega) h1

omit [Inhabited V] in
theorem sync_spec (st : St V) (r : Run V) : (sync st r = r ∨ sync st r ∈ held st) ∧ (sync st r).rid = r.rid := by
  unfold sync
  split
  · rename_i s hs
    refine ⟨.inr ?_, by simpa using List.find?_some hs⟩
    have := List.mem_of_find?_eq_some hs
    rcases List.mem_append.1 this with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  · exact ⟨.inl rfl, rfl⟩

theorem held_started {A : App V} {st : St V} (h : Mid A st) {r : Run V} (hr : r ∈ held st) : Started A r := by
  rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
  · exact coh_started h.coh hr
  · exact coh_started (h.bcoh b hb) hr

theorem finish_rest {A : App V} {st : St V} (h : Mid A st) (hw : ∀ b ∈ st.bs, ready A st.rev b = false) :
    Rest A (finish A st) := by
  have haw : ∀ r ∈ (finish A st).aw, r ∈ st.aw ∨ r ∈ held st := by
    intro r hr
    simp only [finish] at hr
    split at hr
    · exact .inr (mem_held.2 (.inl (List.mem_filter.1 hr).1))
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      rcases (sync_spec st s).1 with e | e
      · rw [e]; exact .inl hs
      · exact .inr e
  have hst : ∀ r ∈ (finish A st).aw, Started A r := by
    intro r hr
    rcases haw r hr with hr | hr
    · exact h.aws r hr
    · exact held_started h hr
  have hm : ∀ e ∈ st.log, e ∈ (finish A st).log := logCalls_mono A _ _
  refine { h with good := ?_, ledW := fun r hr => (h.ledW r hr).mono hm, top := ?_, calls := ?_, aws := hst, awo := ?_,
                  gset := ?_, bledW := fun b hb r hr => (h.bledW b hb r hr).mono hm, waits := hw,
                  awW := (logCalls_spec A _ _).2 }
  · intro r hr
    refine (h.good r ?_).mono hm (Nat.le_refl _)
    rcases List.mem_append.1 hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append.2 (haw r hr).symm
  · intro r hr ho
    simp only [finish]
    split
    · rename_i he
      have he : st.bs = [] := by simpa using he
      rcases mem_held.1 hr with hr | ⟨b, hb, -⟩
      · exact ⟨r, List.mem_filter.2 ⟨hr, ho⟩, rfl, Nat.le_refl _⟩
      · rw [show (finish A st).bs = st.bs from rfl, he] at hb; cases hb
    · obtain ⟨l, h1, h2⟩ := h.top r hr ho
      exact ⟨sync st l, List.mem_map_of_mem h1, by rw [(sync_spec st l).2]; exact h2⟩
  · intro r v he
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · exact h.calls r v he
    · cases e; exact hst _ hs
  · intro r hr
    simp only [finish] at hr
    split at hr
    · exact (List.mem_filter.1 hr).2
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have ho := h.awo s hs
      rcases sync_spec st s with ⟨e | e, e'⟩
      · rw [e]; exact ho
      · have g1 := (h.good s (List.mem_append_right _ hs)).1
        have g2 := (h.good _ (List.mem_append_left _ e)).1
        obtain ⟨⟨σ, ch, g3⟩, g4, g5⟩ := g2
        have := placed_same g1 g3 (by rw [← g1.2.2, ← g5, e'])
        simpa [isOp, this.2.1] using ho
  · intro x o he
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · exact h.gset x o he
    · cases e

theorem settle_rest {A : App V} {st : St V} (h : Mid A st) : Rest A (settle A st) := by
  obtain ⟨h1, h2⟩ := stab_mid st.bs.length st (Nat.le_refl _) h
  exact finish_rest h1 h2

/-! ## The inputs -/

theorem addBatch_pre {A : App V} {st : St V} (h : Mid A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) :
    Pre A (addBatch st t ws) := by
  have hh : ∀ r ∈ held (addBatch st t ws), r ∈ held st := by
    intro r hr
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · exact mem_held.2 (.inl hr)
    · rcases List.mem_append.1 hb with hb | hb
      · exact mem_held.2 (.inr ⟨b, hb, hr⟩)
      · rw [List.mem_singleton.1 hb] at hr; cases hr
  refine { h.toPre with good := fun r hr => h.good r (List.mem_append.2 ((List.mem_append.1 hr).imp (hh r) id)),
                        top := fun r hr ho => h.top r (hh r hr) ho, ids := ?_, clk := ?_, lateW := ?_, lateO := fun r hr hl => h.lateO r (hh r hr) hl }
  · simp only [addBatch, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.ids, by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb] at e
    have := h.clk x hx
    omega
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · have := h.clk b hb; simp only [addBatch]; omega
    · rw [List.mem_singleton.1 hb]; exact Nat.lt_succ_self _
  · intro r hr hl
    obtain ⟨b, hb, h2⟩ := h.lateW r hr hl
    exact ⟨b, List.mem_append_left _ hb, h2⟩

theorem waits_spec {A : App V} {x : RId V × Nat} {r : Run V} (h : waits A x r = true) :
    r.cid = x ∧ ∃ v, (r.res A).st = .wait v := by
  simp only [Pkg08Async12.waits, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases hs : (r.res A).st with
  | wait v => exact ⟨v, rfl⟩
  | done o => rw [hs] at h; cases h.2
  | stuck => rw [hs] at h; cases h.2

theorem answer_same {A : App V} {x : RId V × Nat} {o : Out V} {r : Run V} :
    (answer A x o r).rid = r.rid ∧ (answer A x o r).inst = r.inst ∧ (answer A x o r).view = r.view := by
  unfold answer; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The outcome of a promise goes to the run that made the call. (sec-settlerun, step 4) -/
theorem answer_good {A : App V} {log : List (Ev V)} {n : Nat} {x : RId V × Nat} {o : Out V} {r : Run V}
    (h : Good A log n r) (hw : LedW A log r) : Good A (log ++ [.settle x o]) n (answer A x o r) := by
  have hm : ∀ e ∈ log, e ∈ log ++ [Ev.settle x o] := fun e he => List.mem_append_left _ he
  unfold answer
  split
  · rename_i hx
    obtain ⟨rfl, v, hv⟩ := waits_spec hx
    refine ⟨h.1, ?_, h.2.2⟩
    obtain ⟨h1, h2⟩ := eval_wait hv
    obtain ⟨l, h2⟩ := h2 o
    have hops : ∀ (k : Nat) (v : V), (r.res A).ops[k]? = some v → (Run.res A { r with ans := r.ans ++ [o] }).ops[k]? = some v := by
      intro k v hk
      change (eval A.imm _ _ _ r.ans).ops[k]? = _ at hk
      show (eval A.imm _ _ _ (r.ans ++ [o])).ops[k]? = _
      rw [h2, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]
      exact hk
    intro k o' hk
    rcases Nat.lt_trichotomy k r.ans.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨w, h3, h4, r0, h5, h6⟩ := h.2.1 k o' hk
      exact ⟨w, hops k w h3, hm _ h4, r0, hm _ h5, h6⟩
    · simp at hk; subst hk
      obtain ⟨r0, h5, h6⟩ := hw v hv
      exact ⟨v, hops _ v h1, by simp [Run.cid], r0, hm _ h5, h6⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
  · exact h.mono hm (Nat.le_refl _)

/-- What the runs of the worlds are after an outcome has been recorded. -/
theorem record_mem {A : App V} {st : St V} {x : RId V × Nat} {o : Out V} {r : Run V} (h : r ∈ held (record A st x o)) :
    ∃ s ∈ held st, r = s ∨ r = answer A x o s := by
  unfold record at h
  simp only at h
  split at h
  · rcases mem_held.1 h with h | ⟨b, hb, h⟩
    · exact ⟨r, mem_held.2 (.inl h), .inl rfl⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact ⟨r, mem_held.2 (.inr ⟨b, hb, h⟩), .inl rfl⟩
      · rw [List.mem_singleton.1 hb] at h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
        exact ⟨s, mem_held.2 (.inl hs), .inr rfl⟩
  · rcases mem_held.1 h with h | ⟨b, hb, h⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨s, mem_held.2 (.inl hs), .inr rfl⟩
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨s, mem_held.2 (.inr ⟨b', hb', hs⟩), .inr rfl⟩

theorem record_fields (A : App V) (st : St V) (x : RId V × Nat) (o : Out V) :
    (record A st x o).log = st.log ++ [.settle x o] ∧ (record A st x o).nseq = st.nseq ∧
      (record A st x o).done = st.done ∧ (record A st x o).rev = st.rev ∧ (record A st x o).aw = st.aw.map (answer A x o) ∧
      (record A st x o).gone = x :: st.gone := by
  unfold record; simp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A run in content that shows is not changed by the outcome: it has settled, or it is that of the operand of an await
  block, whose outcome is recorded in a new batch. (sec-settlerun, async.expr.await-block) -/
theorem record_shown {A : App V} {st : St V} (h : ∀ r ∈ st.recs, blocks A st.rev r = false) (x : RId V × Nat) (o : Out V)
    {r : Run V} (hr : r ∈ st.recs) (hv : r.inst.vis st.rev = true) (ha : r.inst.isAsync = true) (p : Path V)
    (hl : look st.recs p = some r) : look (record A st x o).recs p = some r := by
  unfold record
  simp only
  split
  · exact hl
  · rename_i ho
    have hn : answer A x o r = r := by
      unfold answer
      split
      · rename_i hw
        exfalso
        cases hk : r.inst.kind with
        | unit => simp [Inst.isAsync, hk] at ha
        | op => exact ho (List.any_eq_true.2 ⟨r, hr, by simp [isOp, hk, hw]⟩)
        | expr =>
          have := h r hr
          obtain ⟨-, v, e⟩ := waits_spec hw
          simp [blocks, hk, hv, e, PSt.isDone, PSt.ent] at this
      · rfl
    have : look (st.recs.map (answer A x o)) p = (look st.recs p).map (answer A x o) := by
      simp only [look, List.find?_map, Function.comp_def]
      congr 1
      exact congrArg (fun f => List.find? f st.recs) (funext fun s => by rw [answer_same.2.1])
    show look (st.recs.map (answer A x o)) p = some r
    rw [this, hl, Option.map_some, hn]

/-- The runs of the real world after an outcome has been recorded and new content has been evaluated: for the content that
  shows, they are the same. (sec-createboundarycontent) -/
theorem valW_shown {A : App V} {st st1 : St V} (hc : Coh A (world A st) st.recs) (hd : st1.done = st.done)
    (hrev : ∀ r ∈ st.recs, r.inst.vis st.rev = true → r.inst.isAsync = true → ∀ p, look st.recs p = some r →
      look st1.recs p = some r) :
    ∀ i ∈ insts A (world A st) (states A st.recs), i.isAsync = true → i.vis st.rev = true →
      (((pick A (world A st1) (fun _ => true) (fun _ => true) st1.recs [] st1.nseq 0 i).res A).st) = states A st.recs i := by
  intro i hi ha hv
  obtain ⟨r, hr, hri, hl, hs⟩ := coh_run hc hi ha
  have hl' := hrev r hr (by rw [hri]; exact hv) (by rw [hri]; exact ha) _ hl
  have hw : world A st1 = world A st := by simp only [world, hd]
  have hok : okR A (world A st) i r = true := by
    subst hri
    have := eval_self (imm := A.imm) (o := env r.view r.inst.loc) r.inst.uses r.inst.p r.ans
    rw [hc.2 r hr] at this
    simp only [okR, Run.res, hc.2 r hr]; exact this
  have : pick A (world A st1) (fun _ => true) (fun _ => true) st1.recs [] st1.nseq 0 i = take (world A st) i r := by
    simp only [pick, List.find?_nil, hl', hw, hok, List.any_nil, Bool.not_false, Bool.and_true, ↓reduceIte]
  rw [this, hs]
  subst hri
  have : take (world A st) r.inst r = r := by simp only [take]; rw [← hc.2 r hr]
  rw [this]

/-- The batches after an outcome has been recorded, and the runs of the real world that wait for a promise that has
  settled: only the operand of an await block, for which there is a batch. (sec-async-await-block) -/
theorem record_batches {A : App V} {st : St V} (h : Rest A st) {x : RId V × Nat} (hx : x ∉ st.gone) (o : Out V) :
    ((record A st x o).bs.map (·.id)).Nodup ∧ (∀ b ∈ (record A st x o).bs, b.id < (record A st x o).clock) ∧
      (∀ r ∈ (record A st x o).recs, late A (x :: st.gone) r = true → ∃ b ∈ (record A st x o).bs, b.inner = true) ∧
      ∀ r ∈ held (record A st x o), late A (x :: st.gone) r = true → isOp r = true := by
  -- a run that has got the outcome does not wait for a promise that has settled
  have hans : ∀ s ∈ held st, late A (x :: st.gone) (answer A x o s) = true → waits A x s = false ∧ late A st.gone s = true := by
    intro s hs hl
    simp only [late, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at hl
    obtain ⟨hl1, hl2⟩ := hl
    cases hw : waits A x s with
    | true =>
      exfalso
      obtain ⟨rfl, -⟩ := waits_spec hw
      have hc : (answer A s.cid o s).cid = (s.rid, s.ans.length + 1) := by
        unfold answer; rw [ite_eq_left hw]; simp [Run.cid]
      rw [hc] at hl2
      rcases hl2 with e | e
      · have := congrArg Prod.snd e
        simp [Run.cid] at this
      · exact hx (h.gpre _ _ e s.ans.length (Nat.lt_succ_self _))
    | false =>
      have ha : answer A x o s = s := by simp [answer, hw]
      rw [ha] at hl1 hl2
      rcases hl2 with e | e
      · rw [e, hw] at hl1; cases hl1
      · exact ⟨rfl, by simp [late, hl1, e]⟩
  have hO : ∀ s ∈ held st, late A (x :: st.gone) (answer A x o s) = true → isOp (answer A x o s) = true := by
    intro s hs hl
    simpa [isOp, answer_same.2.1] using h.lateO s hs (hans s hs hl).2
  unfold record
  simp only
  split
  · rename_i hop
    refine ⟨?_, ?_, fun r _ _ => ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩, ?_⟩
    rotate_left 2
    · obtain ⟨q, hq, hq1⟩ := List.any_eq_true.1 hop
      simp only [Bool.and_eq_true] at hq1
      have hold : ∀ r ∈ held st, late A (x :: st.gone) r = true → isOp r = true := by
        intro r hr hl
        simp only [late, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at hl
        rcases hl.2 with e | e
        · have g1 := (h.good r (List.mem_append_left _ hr)).1
          have g2 := (h.good q (List.mem_append_left _ (mem_held.2 (.inl hq)))).1
          have e' : r.rid = q.rid := by
            have := e.trans (waits_spec hq1.2).1.symm
            exact congrArg Prod.fst this
          obtain ⟨⟨σ, ch, g3⟩, -, g5⟩ := g2
          have := placed_same g1 g3 (by rw [← g1.2.2, ← g5, e'])
          simpa [isOp, this.2.1] using hq1.1
        · exact h.lateO r hr (by simp [late, hl.1, e])
      intro r hr hl
      rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
      · exact hold r (mem_held.2 (.inl hr)) hl
      · rcases List.mem_append.1 hb with hb | hb
        · exact hold r (mem_held.2 (.inr ⟨b, hb, hr⟩)) hl
        · rw [List.mem_singleton.1 hb] at hr
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
          exact hO s (mem_held.2 (.inl hs)) hl
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h.ids, by simp, ?_⟩
      intro a ha b hb e
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton.1 hb] at e
      have := h.clk y hy
      omega
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · have := h.clk b hb; simp only; omega
      · rw [List.mem_singleton.1 hb]; exact Nat.lt_succ_self _
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_map]; exact h.ids
    · intro b hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact h.clk y hy
    · intro r hr hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      obtain ⟨b, hb, h2⟩ := h.lateW s hs (hans s (mem_held.2 (.inl hs)) hl).2
      exact ⟨_, List.mem_map_of_mem hb, h2⟩
    · intro r hr hl
      rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
        exact hO s (mem_held.2 (.inl hs)) hl
      · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
        exact hO s (mem_held.2 (.inr ⟨b', hb', hs⟩)) hl

theorem record_pre {A : App V} {st : St V} (h : Rest A st) {x : RId V × Nat} (hp : pendingC A st x = true) (o : Out V) :
    Pre A (valW A (record A st x o)) := by
  simp only [pendingC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at hp
  obtain ⟨hx, r1, hr1, hw1⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := record_batches h hx o
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := record_fields A st x o
  have hled : ∀ r ∈ held st ++ st.aw, LedW A st.log r := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
      · exact h.ledW r hr
      · exact h.bledW b hb r hr
    · exact h.awW r hr
  have gh : ∀ r ∈ held (record A st x o), Good A (st.log ++ [.settle x o]) st.nseq r := by
    intro r hr
    obtain ⟨s, hs, rfl | rfl⟩ := record_mem hr
    · exact (h.good _ (List.mem_append_left _ hs)).mono (fun e he => List.mem_append_left _ he) (Nat.le_refl _)
    · exact answer_good (h.good s (List.mem_append_left _ hs)) (hled s (List.mem_append_left _ hs))
  have ga : ∀ r ∈ (record A st x o).aw, Good A (st.log ++ [.settle x o]) st.nseq r := by
    intro r hr
    rw [e5] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact answer_good (h.good s (List.mem_append_right _ hs)) (hled s (List.mem_append_right _ hs))
  have htop : ∀ r ∈ held (record A st x o), isOp r = true →
      ∃ l ∈ (record A st x o).aw, l.rid.path = r.rid.path ∧ r.rid.seq ≤ l.rid.seq := by
    intro r hr ho
    obtain ⟨s, hs, hrs⟩ := record_mem hr
    have : r.rid = s.rid ∧ r.inst = s.inst := by
      rcases hrs with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨answer_same.1, answer_same.2.1⟩
    obtain ⟨l, h1, h2⟩ := h.top s hs (by simpa [isOp, this.2] using ho)
    exact ⟨answer A x o l, by rw [e5]; exact List.mem_map_of_mem h1, by rw [answer_same.1, this.1]; exact h2⟩
  -- the new table of the real world
  have hrecs : ∀ r ∈ (record A st x o).recs, r ∈ held (record A st x o) := fun r hr => mem_held.2 (.inl hr)
  have hw : world A (record A st x o) = world A st := by simp only [world, e3]
  have ht := table_good (A := A) (σ := world A (record A st x o)) (uo := fun _ => true) (ub := fun _ => true) (own := (record A st x o).recs)
    (base := []) (seq := st.nseq) (bid := 0) (log := st.log ++ [.settle x o]) (n := st.nseq + 1)
    (fun r hr => (gh r (hrecs r (by simpa using hr))).mono (fun _ he => he) (Nat.le_succ _)) (Nat.lt_succ_self _)
  obtain ⟨c1, c2, c3⟩ := coh_table (A := A) (σ := world A (record A st x o))
    (f := pick A (world A (record A st x o)) (fun _ => true) (fun _ => true) (record A st x o).recs [] st.nseq 0) (fun i => pick_inst ..)
  have hv : ∀ i ∈ insts A (world A (record A st x o)) (states A (valW A (record A st x o)).recs), i.isAsync = true →
      i.vis st.rev = true → ∀ r, look (valW A (record A st x o)).recs i.path = some r → r.inst = i →
      i.kind = .expr → (r.res A).st.isDone = true := by
    intro i hi ha hvi r hl hri hk
    have hsh := valW_shown (st1 := record A st x o) h.coh e3
      (fun r hr hv ha p hl => record_shown h.vis x o hr hv ha p hl)
    simp only [valW, e2] at hi hl
    rw [hw, e2] at hsh
    rw [hw] at hl
    have hl' := c3 i hi ha
    rw [hw] at hl'
    rw [hl'] at hl; cases hl
    rw [c2, hw] at hi
    have hi' := walk_agree A.tmpl Ctx.root (fun j hj hja hjv => hsh j hj hja hjv) i hi hvi
    rw [hsh i hi' ha hvi]
    obtain ⟨s, hs1, hs2, -, hs3⟩ := coh_run h.coh hi' ha
    rw [hs3]
    have := h.vis s hs1
    simpa [blocks, hs2, hk, hvi] using this
  have hm : ∀ e ∈ (record A st x o).log, e ∈ (valW A (record A st x o)).log := logCalls_mono A _ _
  have hgs : ∀ y ∈ x :: st.gone, y.1.seq < st.nseq := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨rfl, -⟩ := waits_spec hw1
      exact (h.good r1 hr1).2.2
    · exact h.gseq y hy
  refine { coh := ?_, vis := ?_, good := ?_, ledW := (logCalls_spec A _ _).2, top := ?_, calls := ?_, aws := ?_, awo := ?_,
           ids := b1, clk := b2, gseq := ?_, gset := ?_, gpre := ?_, lateW := ?_, lateO := ?_ }
  · show Coh A (world A (record A st x o)) (table A _ (pick A _ _ _ _ _ (record A st x o).nseq 0))
    rw [e2]; exact c1
  · intro r hr
    show blocks A (record A st x o).rev r = false
    rw [e4]
    have c1' : Coh A (world A (record A st x o)) (valW A (record A st x o)).recs := by
      show Coh A (world A (record A st x o)) (table A _ (pick A _ _ _ _ _ (record A st x o).nseq 0))
      rw [e2]; exact c1
    obtain ⟨h1, h2⟩ := coh_mem c1' hr
    obtain ⟨s, -, hs2, hs3, -⟩ := coh_run c1' h1 h2
    have hrs : s = r := by
      have hr' := hr
      simp only [valW, e2] at hr' hs3
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr'
      rw [(pick_inst ..).1] at hs3
      have := c3 j (by rw [c2]; exact (List.mem_filter.1 hj).1) (List.mem_filter.1 hj).2
      rw [this] at hs3
      exact (Option.some.inj hs3).symm
    subst hrs
    cases hk : s.inst.kind with
    | unit => simp [blocks, hk]
    | op => simp [blocks, hk]
    | expr =>
      cases hvi : s.inst.vis st.rev with
      | false => simp [blocks, hvi]
      | true => simp [blocks, hk, hvi, hv _ h1 h2 hvi s hs3 rfl hk]
  · intro r hr
    have hn : (valW A (record A st x o)).nseq = st.nseq + 1 := by simp [valW, e2]
    rw [hn]
    have old : ∀ {r}, Good A (st.log ++ [.settle x o]) st.nseq r → Good A (valW A (record A st x o)).log (st.nseq + 1) r :=
      fun g => g.mono (fun e he => hm e (e1 ▸ he)) (Nat.le_succ _)
    have new : ∀ {r}, r ∈ (valW A (record A st x o)).recs → Good A (valW A (record A st x o)).log (st.nseq + 1) r := by
      intro r hr
      simp only [valW, e2] at hr
      exact (ht r hr).1.mono (fun e he => hm e (e1 ▸ he)) (Nat.le_refl _)
    rcases List.mem_append.1 hr with hr | hr
    · rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
      · exact new hr
      · exact old (gh r (mem_held.2 (.inr ⟨b, hb, hr⟩)))
    · rcases List.mem_append.1 hr with hr | hr
      · exact new (List.mem_filter.1 hr).1
      · exact old (ga r hr)
  · have old : ∀ r ∈ held (record A st x o), isOp r = true →
        ∃ l ∈ (valW A (record A st x o)).aw, l.rid.path = r.rid.path ∧ r.rid.seq ≤ l.rid.seq := by
      intro r hr ho
      obtain ⟨l, h1, h2⟩ := htop r hr ho
      exact ⟨l, List.mem_append_right _ h1, h2⟩
    intro r hr ho
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · have hr' := hr
      simp only [valW, e2] at hr'
      rcases (ht r hr').2 with h1 | ⟨r0, h1, h2, h3, -⟩
      · exact ⟨r, List.mem_append_left _ (List.mem_filter.2 ⟨hr, by simp [ho, h1, e2]⟩), rfl, Nat.le_refl _⟩
      · have := old r0 (hrecs r0 (by simpa using h1)) (by simpa [isOp, h3] using ho)
        rwa [h2] at this
    · exact old r (mem_held.2 (.inr ⟨b, hb, hr⟩)) ho
  · intro r v he
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · rw [e1] at he
      rcases List.mem_append.1 he with he | he
      · exact h.calls r v he
      · cases List.mem_singleton.1 he
    · cases e
      rw [e2] at hs
      exact coh_started c1 hs
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := (List.mem_filter.1 hr).1
      rw [e2] at this
      exact coh_started c1 this
    · rw [e5] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      obtain ⟨σ, rs, h1, s', h2, h3, h4⟩ := h.aws s hs
      exact ⟨σ, rs, h1, s', h2, by rw [answer_same.1]; exact h3, by rw [answer_same.2.1]; exact h4⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := (List.mem_filter.1 hr).2
      simp only [Bool.and_eq_true] at this
      exact this.1
    · rw [e5] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      simpa [isOp, answer_same.2.1] using h.awo s hs
  · intro y hy
    have hn : (valW A (record A st x o)).nseq = st.nseq + 1 := by simp [valW, e2]
    have : y ∈ (record A st x o).gone := hy
    rw [e6] at this
    rw [hn]; exact Nat.lt_succ_of_lt (hgs y this)
  · intro y o' he
    show y ∈ (record A st x o).gone
    rw [e6]
    rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
    · rw [e1] at he
      rcases List.mem_append.1 he with he | he
      · exact List.mem_cons_of_mem _ (h.gset y o' he)
      · cases List.mem_singleton.1 he; exact List.mem_cons_self
    · cases e
  · intro ρ m hm' k hk
    have hm' : (ρ, m) ∈ (record A st x o).gone := hm'
    show (ρ, k) ∈ (record A st x o).gone
    rw [e6] at hm' ⊢
    rcases List.mem_cons.1 hm' with e | hm'
    · obtain ⟨e', -⟩ := waits_spec hw1
      rw [← e] at e'
      cases e'
      obtain ⟨v, -, h2, -⟩ := (h.good r1 hr1).2.1 k _ (List.getElem?_eq_getElem hk)
      exact List.mem_cons_of_mem _ (h.gset _ _ h2)
    · exact List.mem_cons_of_mem _ (h.gpre ρ m hm' k hk)
  · intro r hr hl
    have hl : late A (record A st x o).gone r = true := hl
    rw [e6] at hl
    simp only [valW, e2] at hr
    rcases (ht r hr).2 with h1 | ⟨r0, h1, -, -, h3⟩
    · exfalso
      simp only [late, Bool.and_eq_true, decide_eq_true_eq] at hl
      have : r.rid.seq < st.nseq := hgs _ hl.2
      omega
    · rw [h3] at hl
      exact b3 r0 (by simpa using h1) hl
  · intro r hr hl
    have hl : late A (record A st x o).gone r = true := hl
    rw [e6] at hl
    rcases mem_held.1 hr with hr | ⟨b, hb, hr⟩
    · simp only [valW, e2] at hr
      rcases (ht r hr).2 with h1 | ⟨r0, h1, -, hk, h3⟩
      · exfalso
        simp only [late, Bool.and_eq_true, decide_eq_true_eq] at hl
        have : r.rid.seq < st.nseq := hgs _ hl.2
        omega
      · rw [h3] at hl
        have := b4 r0 (hrecs r0 (by simpa using h1)) hl
        simpa [isOp, hk] using this
    · exact b4 r (mem_held.2 (.inr ⟨b, hb, hr⟩)) hl

/-- **Every input keeps the invariants.** (sec-async-commit) -/
theorem step_rest {A : App V} {st : St V} (h : Rest A st) (e : Event V) : Rest A (step A st e) := by
  cases e with
  | update t ws =>
    simp only [step]
    split
    · exact settle_rest (validate_mid (addBatch_pre h.toMid ‹_› ws))
    · exact h
  | settle x o =>
    simp only [step]
    split
    · rename_i hp; exact settle_rest (validate_mid (reveal_pre (record_pre h hp o)))
    · exact h

theorem init_rest (A : App V) : Rest A (init A) := by
  obtain ⟨c1, -, -⟩ := coh_table (A := A) (σ := world A st0)
    (f := pick A (world A st0) (fun _ => true) (fun _ => true) [] [] 1 0) (fun i => pick_inst ..)
  have ht := table_good (A := A) (σ := world A st0) (uo := fun _ => true) (ub := fun _ => true) (own := []) (base := []) (seq := 1)
    (bid := 0) (log := ([] : List (Ev V))) (n := 2) (by simp) (by omega)
  have hm : ∀ e ∈ ([] : List (Ev V)), e ∈ (valW A st0).log := by simp
  have hrecs : ∀ r ∈ held (valW A st0), r ∈ (valW A st0).recs := by
    intro r hr
    rcases mem_held.1 hr with hr | ⟨b, hb, -⟩
    · exact hr
    · cases hb
  have haw : ∀ r ∈ (valW A st0).aw, r ∈ (valW A st0).recs := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact (List.mem_filter.1 hr).1
    · cases hr
  have hp : Pre A (valW A st0) := by
    refine { coh := c1, vis := ?_, good := ?_, ledW := (logCalls_spec A _ _).2, top := ?_, calls := ?_,
             aws := fun r hr => coh_started c1 (haw r hr), awo := ?_, ids := List.nodup_nil, clk := fun b hb => (by cases hb),
             gseq := fun x hx => (by cases hx), gset := ?_, gpre := fun _ _ hx => (by cases hx), lateW := ?_, lateO := ?_ }
    · intro r hr
      have : r.inst.units ≠ [] := by
        obtain ⟨-, l, hl⟩ := walk_ctx _ _ _ (coh_mem c1 hr).1
        rw [hl]; simp [Ctx.root]
      cases hu : r.inst.units with
      | nil => exact absurd hu this
      | cons u us => simp [blocks, Inst.vis, hu, valW, st0]
    · intro r hr
      have : r ∈ (valW A st0).recs := (List.mem_append.1 hr).elim (hrecs r) (haw r)
      exact (ht r this).1.mono hm (Nat.le_refl _)
    · intro r hr ho
      have h1 := hrecs r hr
      rcases (ht r h1).2 with h2 | ⟨r0, h2, -⟩
      · exact ⟨r, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simp [ho, h2, st0]⟩), rfl, Nat.le_refl _⟩
      · simp at h2
    · intro r v he
      rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
      · cases he
      · cases e; exact coh_started c1 hs
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · have := (List.mem_filter.1 hr).2
        simp only [Bool.and_eq_true] at this
        exact this.1
      · cases hr
    · intro x o he
      rcases logCalls_mem he with he | ⟨s, hs, w, e, -⟩
      · cases he
      · cases e
    · intro r hr hl
      simp [late, valW, st0] at hl
    · intro r hr hl
      simp [late, valW, st0] at hl
  have hq := reveal_pre hp
  exact finish_rest ⟨hq, fun b hb => (by cases hb), fun b hb => (by cases hb), fun b hb => (by cases hb)⟩ (fun b hb => by cases hb)

/-- **The invariants of every reachable state.** -/
theorem reach_rest {A : App V} {st : St V} (h : Reach A st) : Rest A st := by
  induction h with
  | init => exact init_rest A
  | step e _ ih => exact step_rest ih e

end

end SvelteAsync.Pkg08Async12
