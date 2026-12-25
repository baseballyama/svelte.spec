/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the invariants of the reachable states
  (`PReach`), with the outcomes of the evaluations and the evaluations with the current value.
-/
import SvelteAsync.Pkg08Async02Inv

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Outcomes -/

/-- The promise of evaluation `r`, whose request is `q`, fulfilled with `v`, for the inputs `es`
  (async.expr.value): there is an input that settles the promise of `r`, received while `r` was
  pending with request `q`, and `v` is the fulfillment value of `PromiseResolve` of the operand of
  that request: the operand itself if it is not a thenable, and otherwise the value of the input. -/
def FulfilledBy (A : App V) (op : Nat → V → Operand V) (es : List (OEvent V)) (r : Rid) (q v : V) : Prop :=
  ∃ es1 w es2 s1, es = es1 ++ .input (.resolve r w) :: es2 ∧ PReach A op es1 s1 ∧
    (∃ x ∈ runsOf s1.st, hit r x = true ∧ x.req = q) ∧ v = awaited (op r.expr q) w

theorem FulfilledBy.snoc {A : App V} {op : Nat → V → Operand V} {es : List (OEvent V)} {r : Rid} {q v : V}
    (h : FulfilledBy A op es r q v) (e : OEvent V) : FulfilledBy A op (es ++ [e]) r q v := by
  obtain ⟨es1, w, es2, s1, h1, h2⟩ := h
  exact ⟨es1, w, es2 ++ [e], s1, by rw [h1]; simp, h2⟩

/-- `FulfilledBy`, with the settlement recorded in the ledger. -/
def FE (A : App V) (op : Nat → V → Operand V) (es : List (OEvent V)) (l : List (LEv V)) (r : Rid) (q v : V) : Prop :=
  FulfilledBy A op es r q v ∧ .settle r q v false ∈ l

theorem cur_iff {st : St V} {x : Run V} : Cur st x ↔ x ∈ runsOf st := by
  unfold Cur runsOf
  rw [List.mem_append]
  constructor
  · rintro (⟨b, hb, h⟩ | h)
    · exact .inl (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, h⟩)
    · exact .inr h
  · rintro (h | h)
    · obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      exact .inl ⟨b, hb, h⟩
    · exact .inr h

/-- Runs are identified by their identity (sec-async-terms). -/
theorem rid_unique {A : App V} {st : St V} (h : Base A st) (I : AInv st) {x y : Run V} (hx : Cur st x)
    (hy : Cur st y) (he : x.rid = y.rid) : x = y := by
  rcases hx with ⟨b, hb, hx⟩ | hx <;> rcases hy with ⟨a, ha, hy⟩ | hy
  · obtain rfl := eq_of_id h.ids hb ha (I.part b hb a ha x hx y hy (by rw [he]))
    exact eq_of_rid (h.nd b hb) hx hy he
  · have h1 := (I.bat b hb x hx).1
    have h2 := (I.hel y hy).1
    rw [he] at h1; omega
  · have h1 := (I.bat a ha y hy).1
    have h2 := (I.hel x hx).1
    rw [he] at h2; omega
  · exact eq_of_rid h.hnd hx hy he

/-- The identity of a current run is not given again (sec-async-terms). -/
theorem cur_fresh {A : App V} {st : St V} (h : Base A st) (I : AInv st) {x : Run V} (hx : Cur st x) :
    Fresh st x.rid := by
  rcases hx with ⟨b, hb, hx⟩ | hx
  · obtain ⟨g0, g1, g2, g3⟩ := I.bat b hb x hx
    refine ⟨fun h0 => absurd h0 (Nat.ne_of_gt g0), fun _ => ⟨g1, fun b' hb' hid => ?_⟩⟩
    by_cases hbi : x.rid.bid = b.id
    · obtain rfl := eq_of_id h.ids hb' hb (hid.trans hbi)
      exact g2 hbi
    · exact absurd hid (g3 hbi b' hb')
  · obtain ⟨g0, g1⟩ := I.hel x hx
    exact ⟨fun _ => g1, fun h0 => absurd g0 h0⟩

theorem resolveRun_id {r : Rid} {v : V} {x : Run V} (h : hit r x = false) : resolveRun r v x = x := by
  unfold resolveRun
  split
  · rename_i hc
    simp [hit, hc] at h
  · rfl

theorem resolveRun_hit {r : Rid} {v : V} {x : Run V} (h : hit r x = true) :
    resolveRun r v x = { x with out := some v } := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at h
  simp [resolveRun, h.1.1, h.1.2, h.2]

theorem resolveRun_same (r : Rid) (v : V) (x : Run V) :
    (resolveRun r v x).rid = x.rid ∧ (resolveRun r v x).req = x.req ∧ (resolveRun r v x).blk = x.blk := by
  unfold resolveRun; split <;> exact ⟨rfl, rfl, rfl⟩

theorem runsOf_pre_resolve (st : St V) (r : Rid) (v : V) :
    runsOf (Full.pre st (.resolve r v)) = (runsOf st).map (resolveRun r v) := by
  rw [pre_resolve]
  split
  · exact runsOf_resolveSt st r v
  · rename_i hp
    conv => lhs; rw [← List.map_id (runsOf st)]
    apply List.map_congr_left
    intro x hx
    refine (resolveRun_id ?_).symm
    cases hh : hit r x
    · exact hh
    · exact absurd ((pendingRid_iff st r).2 ⟨x, hx, hh⟩) hp

theorem hit_spec {r : Rid} {x : Run V} (h : hit r x = true) : x.rid = r ∧ x.blk = false ∧ x.out = none := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pre_shown (st : St V) (e : Event V) : (Full.pre st e).shown = st.shown ∧ (Full.pre st e).rev = st.rev := by
  cases e <;> simp only [Full.pre] <;> split <;> exact ⟨rfl, rfl⟩

/-- The outcome that is recorded for the settled run (async.expr.value). -/
theorem outcome_eq {A : App V} {st : St V} (h : Base A st) (I : AInv st) (op : Nat → V → Operand V) {r : Rid} (w : V)
    {x : Run V} (hx : x ∈ runsOf st) (hh : hit r x = true) : outcome op st r w = awaited (op r.expr x.req) w := by
  unfold outcome
  cases hf : (runsOf st).find? (hit r) with
  | none => rw [List.find?_eq_none] at hf; exact absurd hh (hf x hx)
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hhy := List.find?_some hf
    obtain rfl := rid_unique h I (cur_iff.2 hy) (cur_iff.2 hx) ((hit_spec hhy).1.trans (hit_spec hh).1.symm)
    rfl

/-! ## Inputs -/

theorem Mid.mono {A : App V} {F F' : Rid → V → V → Prop} {c : Core V} (M : Mid A F c)
    (h : ∀ r q v, F r q v → F' r q v) (hl : ∀ r q v, F' r q v → .settle r q v false ∈ c.led) : Mid A F' c :=
  { M with
    val := fun r hr v hv => h _ _ _ (M.val r hr v hv)
    shown := fun j s hs => h _ _ _ (M.shown j s hs)
    led := hl }

theorem Post.mono {A : App V} {F F' : Rid → V → V → Prop} {c : Core V} (M : Post A F c)
    (h : ∀ r q v, F r q v → F' r q v) (hl : ∀ r q v, F' r q v → .settle r q v false ∈ c.led) : Post A F' c :=
  { M.toMid.mono h hl with valid := M.valid, validH := M.validH }

/-- The part of an input before validation keeps the invariant (sec-ensurebatch, sec-settlerun
  steps 1 to 4). -/
theorem mid_pre {A : App V} {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (hR : PReach A op es s) (M : Post A (FE A op es s.led) s.core) (e : Event V) :
    Mid A (FE A op (es ++ [.input e]) (s.core.pre op e).led) (s.core.pre op e) := by
  have hB : Base A s.st := M.base
  have hI : AInv s.st := M.ids
  cases e with
  | update t ws =>
    have hcur : ∀ x, Cur (Full.pre s.st (.update t ws)) x → Cur s.st x := by
      intro x hx
      simp only [Full.pre] at hx
      split at hx
      · rcases hx with ⟨b, hb, hx⟩ | hx
        · simp only [addBatch, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact .inl ⟨b, hb, hx⟩
          · simp [newBatch] at hx
        · exact .inr hx
      · exact hx
    have hfr : ∀ x, Fresh s.st x → Fresh (Full.pre s.st (.update t ws)) x := by
      intro x hx
      simp only [Full.pre]
      split
      · rename_i hle
        refine ⟨hx.1, fun h0 => ⟨by have := (hx.2 h0).1; simp only [addBatch]; omega, fun b hb hid => ?_⟩⟩
        simp only [addBatch, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact (hx.2 h0).2 b hb hid
        · have := (hx.2 h0).1
          simp only [newBatch] at hid
          omega
      · exact hx
    have hsh := pre_shown s.st (.update t ws)
    refine Mid.mono (F := FE A op es s.led) ?_ (fun r q v h => ⟨h.1.snoc _, h.2⟩) (fun r q v h => h.2)
    exact {
      base := pre_base A s.st (.update t ws) hB
      ids := ainv_pre hI (.update t ws)
      si := Conn.pre_si M.si (.update t ws)
      doneHist := by
        intro w hw
        simp only [Core.pre, Full.pre] at hw ⊢
        split at hw
        · rename_i hle
          rw [ite_eq_left hle]
          exact List.mem_append_left _ (M.doneHist w hw)
        · rename_i hle
          rw [ite_eq_right hle]
          exact M.doneHist w hw
      val := fun r hr v hv => M.val r (hcur r hr) v hv
      shown := fun j c hc => M.shown j c (by rw [← hsh.1]; exact hc)
      led := M.led
      done := fun r q v h => ⟨hfr r (M.done r q v h).1, fun x hx => (M.done r q v h).2 x (hcur x hx)⟩
      uniq := M.uniq
      started := fun r hr hb => M.started r (hcur r hr) hb
      seq := M.seq
      crtLt := M.crtLt
      startCrt := M.startCrt
      revCrt := fun j hj hp => M.revCrt j hj (by rw [← hsh.2]; exact hp) }
  | resolve r w =>
    have hsh := pre_shown s.st (.resolve r (outcome op s.st r w))
    have hcur : ∀ x, Cur (Full.pre s.st (.resolve r (outcome op s.st r w))) x →
        ∃ y, Cur s.st y ∧ x = resolveRun r (outcome op s.st r w) y := by
      intro x hx
      rw [cur_iff, runsOf_pre_resolve] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, cur_iff.2 hy, rfl⟩
    have hfr : ∀ x, Fresh s.st x → Fresh (Full.pre s.st (.resolve r (outcome op s.st r w))) x := by
      intro x hx
      rw [pre_resolve]
      split
      · refine ⟨hx.1, fun h0 => ⟨(hx.2 h0).1, fun b hb hid => ?_⟩⟩
        simp only [resolveSt] at hb
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        exact (hx.2 h0).2 b0 hb0 hid
      · exact hx
    have hev : ∀ e ∈ ((runsOf s.st).filter (hit r)).map (fun x => LEv.settle x.rid x.req (outcome op s.st r w) false),
        ∃ x, Cur s.st x ∧ hit r x = true ∧ e = .settle x.rid x.req (outcome op s.st r w) false := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact ⟨x, cur_iff.2 (List.mem_filter.1 hx).1, (List.mem_filter.1 hx).2, rfl⟩
    have hstep : ∀ e ∈ s.led, e ∈ (s.core.pre op (.resolve r w)).led := fun e he => List.mem_append_left _ he
    have hF : ∀ r' q v, FE A op es s.led r' q v →
        FE A op (es ++ [.input (.resolve r w)]) (s.core.pre op (.resolve r w)).led r' q v :=
      fun r' q v h => ⟨h.1.snoc _, hstep _ h.2⟩
    have hsettled : ∀ y, Cur s.st y → hit r y = true →
        FE A op (es ++ [.input (.resolve r w)]) (s.core.pre op (.resolve r w)).led y.rid y.req (outcome op s.st r w) := by
      intro y hy hh
      obtain ⟨h1, _, _⟩ := hit_spec hh
      refine ⟨⟨es, w, [], s, by rw [h1], hR, ⟨y, cur_iff.1 hy, by rw [h1]; exact hh, rfl⟩, ?_⟩, ?_⟩
      · rw [h1]; exact outcome_eq hB hI op w (cur_iff.1 hy) hh
      · refine List.mem_append_right _ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨cur_iff.1 hy, hh⟩, rfl⟩)
    exact {
      base := pre_base A s.st (.resolve r (outcome op s.st r w)) hB
      ids := ainv_pre hI (.resolve r (outcome op s.st r w))
      si := Conn.pre_si M.si (.resolve r (outcome op s.st r w))
      doneHist := by
        intro w' hw'
        simp only [Core.pre, Full.pre] at hw' ⊢
        split at hw'
        · rename_i hle
          rw [ite_eq_left hle]
          exact M.doneHist w' hw'
        · rename_i hle
          rw [ite_eq_right hle]
          exact M.doneHist w' hw'
      val := by
        intro x hx v hv
        obtain ⟨y, hy, rfl⟩ := hcur x hx
        rw [(resolveRun_same r _ y).1, (resolveRun_same r _ y).2.1]
        cases hh : hit r y
        · rw [resolveRun_id hh] at hv
          exact hF _ _ _ (M.val y hy v hv)
        · rw [resolveRun_hit hh] at hv
          cases hv
          exact hsettled y hy hh
      shown := fun j c hc => hF _ _ _ (M.shown j c (by rw [← hsh.1]; exact hc))
      led := fun r' q v h => h.2
      done := by
        intro r' q v h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨h1, h2⟩ := M.done r' q v h
          refine ⟨hfr r' h1, fun x hx hxr => ?_⟩
          obtain ⟨y, hy, rfl⟩ := hcur x hx
          rw [(resolveRun_same r _ y).1] at hxr
          have := h2 y hy hxr
          cases hh : hit r y
          · rw [resolveRun_id hh]; exact this
          · rw [(hit_spec hh).2.2] at this; cases this
        · obtain ⟨y, hy, hh, he⟩ := hev _ h
          cases he
          refine ⟨hfr _ (cur_fresh hB hI hy), fun x hx hxr => ?_⟩
          obtain ⟨y', hy', rfl⟩ := hcur x hx
          rw [(resolveRun_same r _ y').1] at hxr
          obtain rfl := rid_unique hB hI hy' hy hxr
          rw [resolveRun_hit hh]; rfl
      uniq := by
        have hx : ∀ y q v, Cur s.st y → hit r y = true → .settle y.rid q v false ∉ s.led := by
          intro y q v hy hh h
          have := (M.done _ _ _ h).2 y hy rfl
          rw [(hit_spec hh).2.2] at this; cases this
        intro r' q v q' v' h1 h2
        rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
        · exact M.uniq r' q v q' v' h1 h2
        · obtain ⟨y, hy, hh, he⟩ := hev _ h2
          cases he; exact absurd h1 (hx y _ _ hy hh)
        · obtain ⟨y, hy, hh, he⟩ := hev _ h1
          cases he; exact absurd h2 (hx y _ _ hy hh)
        · obtain ⟨y, hy, _, he⟩ := hev _ h1
          obtain ⟨y', hy', _, he'⟩ := hev _ h2
          cases he
          injection he' with h3 h4 h5
          obtain rfl := rid_unique hB hI hy hy' h3
          exact ⟨h4.symm, h5.symm⟩
      started := by
        intro x hx hb
        obtain ⟨y, hy, rfl⟩ := hcur x hx
        obtain ⟨h1, h2, h3⟩ := resolveRun_same r (outcome op s.st r w) y
        rw [h1, h2]
        exact hstep _ (M.started y hy (h3 ▸ hb))
      seq := by
        refine seq_append M.seq (fun r' q cu h => ?_)
        obtain ⟨_, _, _, h⟩ := hev _ h
        cases h
      crtLt := by
        intro j hj
        obtain ⟨h1, r', q, hr, h2⟩ := M.crtLt j hj
        exact ⟨h1, r', q, hstep _ hr, h2⟩
      startCrt := by
        intro r' q cu h
        rcases List.mem_append.1 h with h | h
        · exact M.startCrt r' q cu h
        · obtain ⟨_, _, _, h⟩ := hev _ h
          cases h
      revCrt := fun j hj hp => M.revCrt j hj (by rw [← hsh.2]; exact hp) }

theorem mid_empty (A : App V) (F : Rid → V → V → Prop) (hF : ∀ r q v, ¬ F r q v) :
    Mid A F (⟨St.empty, [], []⟩ : Core V) where
  base := empty_base A
  ids := ainv_empty
  si := Conn.empty_si
  doneHist := by intro w hw; cases hw
  val := by rintro r (⟨b, hb, _⟩ | hr); · cases hb
            · cases hr
  shown := by intro j s hs; cases hs
  led := fun r q v h => absurd h (hF r q v)
  done := by simp
  uniq := by simp
  started := by rintro r (⟨b, hb, _⟩ | hr); · cases hb
                · cases hr
  seq := by intro l1 l2 r q cu h; simp at h
  crtLt := by simp
  startCrt := by simp
  revCrt := by intro j _ h; cases h

/-! ## The evaluations with the current value -/

/-- Events of evaluations with the current value keep the invariant: they settle no run, and their
  expressions have been created (sec-createasyncexpression). -/
theorem post_led {A : App V} {F : Rid → V → V → Prop} {c : Core V} (M : Post A F c) {evs : List (LEv V)}
    (h1 : ∀ r q v, .settle r q v false ∉ evs) (h2 : ∀ r q cu, .start r q cu ∈ evs → r.expr ∈ c.crt) :
    Post A F { c with led := c.led ++ evs } := by
  have hstep : ∀ e ∈ c.led, e ∈ c.led ++ evs := fun e he => List.mem_append_left _ he
  exact {
    base := M.base
    ids := M.ids
    si := M.si
    doneHist := M.doneHist
    val := M.val
    shown := M.shown
    led := fun r q v h => hstep _ (M.led r q v h)
    done := by
      intro r q v h
      rcases List.mem_append.1 h with h | h
      · exact M.done r q v h
      · exact absurd h (h1 r q v)
    uniq := by
      have hs : ∀ r q v, .settle r q v false ∈ c.led ++ evs → .settle r q v false ∈ c.led := by
        intro r q v h
        rcases List.mem_append.1 h with h | h
        · exact h
        · exact absurd h (h1 r q v)
      exact fun r q v q' v' h1 h2 => M.uniq r q v q' v' (hs _ _ _ h1) (hs _ _ _ h2)
    started := fun r hr hb => hstep _ (M.started r hr hb)
    seq := seq_append M.seq (fun r q cu h => M.gates (h2 r q cu h))
    crtLt := by
      intro j hj
      obtain ⟨h1, r', q, hr, h2⟩ := M.crtLt j hj
      exact ⟨h1, r', q, hstep _ hr, h2⟩
    startCrt := by
      intro r q cu h
      rcases List.mem_append.1 h with h | h
      · exact M.startCrt r q cu h
      · exact h2 r q cu h
    revCrt := M.revCrt
    valid := M.valid
    validH := M.validH }

theorem curNow_crt {A : App V} {F : Rid → V → V → Prop} {c : Core V} (M : Post A F c) {x : Rid} {q : V}
    (h : (x, q) ∈ curNow A c.st) : x.expr ∈ c.crt := by
  obtain ⟨b, hb, r, hr, rfl, _, _⟩ := mem_curNow.1 h
  have := M.base.act b hb r hr
  exact M.revCrt _ this.1 this.2

/-- The number of evaluations with the current value that are pending in boundary `B`. -/
def ucnt (A : App V) (B : Nat) (l : List (Rid × V × Bool)) : Int := ((l.filter (unsettledIn A B)).length : Int)

theorem ucnt_append (A : App V) (B : Nat) (l l' : List (Rid × V × Bool)) :
    ucnt A B (l ++ l') = ucnt A B l + ucnt A B l' := by simp [ucnt, List.filter_append]

theorem ucnt_cons (A : App V) (B : Nat) (c : Rid × V × Bool) (l : List (Rid × V × Bool)) :
    ucnt A B (c :: l) = ucnt A B [c] + ucnt A B l := ucnt_append A B [c] l

theorem net_cur_drop (A : App V) (B : Nat) (p : Rid × V × Bool → Bool) : ∀ l : List (Rid × V × Bool),
    ucnt A B (l.filter p) = ucnt A B l +
      net A B ((l.filter (fun c => !p c)).map (fun c => LEv.drop c.1 c.2.1 (!c.2.2) true))
  | [] => by simp [ucnt, net]
  | c :: l => by
    have ih := net_cur_drop A B p l
    rw [ucnt_cons A B c l]
    cases hp : p c
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, net]
      rw [ih]
      have : LEv.delta A B (LEv.drop c.1 c.2.1 (!c.2.2) true) = - ucnt A B [c] := by
        obtain ⟨x, q, f⟩ := c
        cases f <;> by_cases hn : A.nb x.expr = B <;> simp [LEv.delta, ucnt, unsettledIn, hn]
      rw [this]; omega
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [ucnt_cons, ih]; omega

theorem net_cur_start (A : App V) (B : Nat) : ∀ l : List (Rid × V),
    ucnt A B (l.map (fun n => (n.1, n.2, false))) = net A B (l.map (fun n => LEv.start n.1 n.2 true))
  | [] => rfl
  | n :: l => by
    rw [List.map_cons, ucnt_cons, net_cur_start A B l]
    simp only [List.map_cons, net]
    by_cases hn : A.nb n.1.expr = B <;> simp [LEv.delta, ucnt, unsettledIn, hn]

/-- The update of the evaluations with the current value changes their number as its events do. -/
theorem net_curEv (A : App V) (B : Nat) (st : St V) (cur : List (Rid × V × Bool)) :
    ucnt A B (curUpd A st cur).1 = ucnt A B cur + net A B (curEv (curNow A st) cur) := by
  simp only [curUpd, curEv]
  rw [ucnt_append, net_append, net_cur_start, net_cur_drop]
  simp only [decide_not]
  omega

theorem net_settleCur (A : App V) (B : Nat) (x : Rid) (q : V) : ∀ l : List (Rid × V × Bool),
    ucnt A B (l.map (settleC x q)) = ucnt A B l +
      net A B ((l.filter (fun c => decide (c.1 = x ∧ c.2.1 = q) && !c.2.2)).map (fun c => LEv.settle c.1 c.2.1 c.2.1 true))
  | [] => by simp [ucnt, net]
  | c :: l => by
    have ih := net_settleCur A B x q l
    rw [List.map_cons, ucnt_cons, ucnt_cons A B c l, ih]
    obtain ⟨y, q', f⟩ := c
    by_cases h : y = x ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h
      rw [settleC_pos (c := (y, q', f)) ⟨rfl, rfl⟩]
      cases f
      · by_cases hn : A.nb y.expr = B
        · simp [ucnt, unsettledIn, net, LEv.delta, hn]; omega
        · simp [ucnt, unsettledIn, net, LEv.delta, hn]
      · simp; omega
    · rw [settleC_neg (c := (y, q', f)) h]
      have : decide ((y, q', f).1 = x ∧ (y, q', f).2.1 = q) = false := by simpa using h
      simp only [List.filter_cons, this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Blocked runs have one evaluation with the current value each. -/
theorem curNow_inj {A : App V} {st : St V} (h : Base A st) (I : AInv st) {x : Rid} {q q' : V}
    (h1 : (x, q) ∈ curNow A st) (h2 : (x, q') ∈ curNow A st) : q = q' := by
  obtain ⟨b, hb, r, hr, rfl, _, hq⟩ := mem_curNow.1 h1
  obtain ⟨a, ha, r', hr', he, _, hq'⟩ := mem_curNow.1 h2
  obtain rfl := eq_of_id h.ids hb ha (I.part b hb a ha r hr r' hr' (by rw [he]))
  obtain rfl := eq_of_rid (h.nd b hb) hr' hr he
  rw [hq] at hq'
  exact Option.some.inj hq'

theorem nodup_flatten_of {α : Type} {β : Type} (f : α → β) : ∀ (ls : List (List α)),
    (∀ l ∈ ls, (l.map f).Nodup) → ls.Pairwise (fun l l' => ∀ x ∈ l, ∀ y ∈ l', f x ≠ f y) → (ls.flatten.map f).Nodup
  | [], _, _ => by simp
  | l :: ls, h, hp => by
    rw [List.pairwise_cons] at hp
    rw [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨h l List.mem_cons_self, nodup_flatten_of f ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')) hp.2, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    obtain ⟨l', hl', hy⟩ := List.mem_flatten.1 hy
    exact hp.1 l' hl' x hx y hy

theorem filterMap_fst_nodup {l : List (Run V)} (hnd : (l.map (·.rid)).Nodup) (f : Run V → Option (Rid × V))
    (hf : ∀ r p, f r = some p → p.1 = r.rid) : ((l.filterMap f).map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rw [List.filterMap_cons]
    cases hr : f r with
    | none => exact ih hnd.2
    | some p =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      refine ⟨fun p' hp' he => ?_, ih hnd.2⟩
      obtain ⟨r', hr', hfr⟩ := List.mem_filterMap.1 hp'
      exact hnd.1 r' hr' (by rw [← hf r' p' hfr, he, hf r p hr])

theorem nodup_rid {l : List (Run V)} (h : (l.map (·.rid.expr)).Nodup) : (l.map (·.rid)).Nodup := by
  have : l.map (·.rid.expr) = (l.map (·.rid)).map (·.expr) := by rw [List.map_map]; rfl
  rw [this] at h
  exact List.Pairwise.of_map _ (fun a b hab he => hab (by rw [he])) h

theorem pairwise_bs {A : App V} {st : St V} (h : Base A st) (I : AInv st) :
    st.bs.Pairwise (fun a b => ∀ r ∈ a.runs, ∀ r' ∈ b.runs, r.rid ≠ r'.rid) := by
  have h0 : st.bs.Pairwise (fun a b => a.id ≠ b.id) := List.Pairwise.of_map _ (fun a b hab => hab) h.ids
  refine List.Pairwise.imp_of_mem ?_ h0
  intro a b ha hb hab r hr r' hr' he
  exact hab (I.part a ha b hb r hr r' hr' (by rw [he]))

theorem curNow_nodup {A : App V} {st : St V} (h : Base A st) (I : AInv st) : ((curNow A st).map Prod.fst).Nodup := by
  have hf : ∀ b : Batch V, ∀ r p, (if curLive A st b r then (curReq A st b r).map (fun q => (r.rid, q)) else none) = some p →
      p.1 = r.rid := by
    intro b r p hp
    split at hp
    · obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl
    · cases hp
  unfold curNow
  apply nodup_flatten_of
  · intro l hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
    exact filterMap_fst_nodup (nodup_rid (h.nd b hb)) _ (hf b)
  · rw [List.pairwise_map]
    refine (pairwise_bs h I).imp ?_
    intro a b hab x hx y hy he
    obtain ⟨r, hr, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨r', hr', hy⟩ := List.mem_filterMap.1 hy
    exact hab r hr r' hr' (by rw [← hf a r x hx, ← hf b r' y hy, he])

/-! ## The invariant of the machine -/

/-- The invariant of the reachable states: `Post` for the outcomes given by the inputs; nothing left
  to do; the evaluations with the current value are those of `curNow`, once each; and the counter of
  each boundary is the number of its pending runs and of its pending evaluations with the current
  value. -/
structure PInv (A : App V) (op : Nat → V → Operand V) (es : List (OEvent V)) (s : PSt V) : Prop where
  post : Post A (FE A op es s.led) s.core
  noReady : NoReady A s.st
  cur1 : ∀ c ∈ s.cur, (c.1, c.2.1) ∈ curNow A s.st
  cur2 : ∀ n ∈ curNow A s.st, ∃ f, (n.1, n.2, f) ∈ s.cur
  curNd : (s.cur.map (fun c => c.1)).Nodup
  count : ∀ B, gap A B s.core = ucnt A B s.cur

/-- The end of an input establishes the invariant (sec-settlerun, sec-createasyncexpression). -/
theorem finish_inv {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {c : Core V}
    {cur : List (Rid × V × Bool)} (M : Mid A (FE A op es c.led) c) (hnd : (cur.map (fun c => c.1)).Nodup)
    (hcount : ∀ B, gap A B c = ucnt A B cur) : PInv A op es (finish A (c.settle A) cur) := by
  obtain ⟨P, hnr⟩ := post_settle hA M
  have hu := curUpd_inv A (c.settle A).st cur
  have hP : Post A (FE A op es c.led) (finish A (c.settle A) cur).core := by
    refine post_led P (fun r q v h => ?_) (fun r q cu h => ?_)
    · simp only [curEv, List.mem_append, List.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · simp only [curEv, List.mem_append, List.mem_map] at h
      rcases h with ⟨_, _, h⟩ | ⟨n, hn, h⟩
      · cases h
      · cases h; exact curNow_crt P (List.mem_filter.1 hn).1
  refine ⟨hP.mono (fun r q v h => ⟨h.1, hP.led r q v h⟩) (fun r q v h => h.2), hnr, hu.1, hu.2, ?_, ?_⟩
  · show ((curUpd A (c.settle A).st cur).1.map (fun c => c.1)).Nodup
    simp only [curUpd, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnd, ?_, ?_⟩
    · have := curNow_nodup P.base P.ids
      exact List.Nodup.sublist (List.Sublist.map (f := Prod.fst) List.filter_sublist) this
    · intro a ha b hb he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
      obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      simp only [Function.comp] at he
      have hx2 : (x.1, x.2.1) ∈ curNow A (c.settle A).st := by simpa using hx2
      rw [he] at hx2
      have hq := curNow_inj P.base P.ids hx2 (q' := n.2) hn1
      rw [Bool.not_eq_true'] at hn2
      have := List.any_eq_false.1 hn2 x hx1
      exact this (by simp only [decide_eq_true_eq]; exact Prod.ext he hq)
  · intro B
    show net A B ((c.settle A).led ++ curEv (curNow A (c.settle A).st) cur) - cnt A B (runsOf (c.settle A).st) =
      ucnt A B (curUpd A (c.settle A).st cur).1
    rw [net_curEv, net_append, ← hcount B, ← gap_settle hA B M]
    simp only [gap]
    omega

/-- Every reachable state satisfies the invariant. -/
theorem preach_inv {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) : PInv A op es s := by
  induction h with
  | init =>
    refine finish_inv hA (mid_empty A _ ?_) (by simp) (fun B => by simp [gap, net, runsOf, St.empty, cnt, ucnt])
    rintro r q v ⟨_, h⟩
    cases h
  | @step es s e hR ih =>
    cases e with
    | input e =>
      refine finish_inv hA (mid_pre hR ih.post e) ih.curNd (fun B => ?_)
      rw [← ih.count B]
      have := cnt_pre A B op s.core e
      simp only [gap]
      omega
    | settleCur x q =>
      have hP : Post A (FE A op es s.led) (pstep A op s (.settleCur x q)).core := by
        refine post_led ih.post (fun r q v h => ?_) (fun r q cu h => ?_)
        · obtain ⟨_, _, h⟩ := List.mem_map.1 h; cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.1 h; cases h
      refine ⟨hP.mono (fun r q v h => ⟨h.1.snoc _, hP.led r q v h⟩) (fun r q v h => h.2), ih.noReady, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        have : ((settleC x q c').1, (settleC x q c').2.1) = (c'.1, c'.2.1) := by unfold settleC; split <;> rfl
        rw [this]
        exact ih.cur1 c' hc'
      · intro n hn
        obtain ⟨f, hf⟩ := ih.cur2 n hn
        refine ⟨(settleC x q (n.1, n.2, f)).2.2, List.mem_map.2 ⟨_, hf, ?_⟩⟩
        unfold settleC; split <;> rfl
      · have : (s.cur.map (settleC x q)).map (fun c => c.1) = s.cur.map (fun c => c.1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro c _
          simp only [Function.comp, settleC]
          split <;> rfl
        show ((s.cur.map (settleC x q)).map (fun c => c.1)).Nodup
        rw [this]
        exact ih.curNd
      · intro B
        show net A B (s.led ++ _) - cnt A B (runsOf s.st) = ucnt A B (s.cur.map (settleC x q))
        rw [net_settleCur, net_append, ← ih.count B]
        show _ = net A B s.led - cnt A B (runsOf s.st) + _
        omega

end SvelteAsync.Full.Pkg08Async02
