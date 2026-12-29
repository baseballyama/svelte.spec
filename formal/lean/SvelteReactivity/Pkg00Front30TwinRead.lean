/-
  Annex D.1, package 00-front-30: reads of state proxies and of plain objects, `Object.keys` and `$state.snapshot` do the same in two
  evaluations of one program.

  Clause references: sec-stateproxyget, sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxyownkeys, sec-snapshot, sec-snapshot-clone,
  sec-checkmutation.
-/
import SvelteReactivity.Pkg00Front30TwinOps

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

section
variable {C : Cx} {T : Two C} {S : St} {α β γ δ : Type} {A : St → α → β → Prop} {B : St → γ → δ → Prop} {h2 : HH}

/-- The first evaluation has gone on alone to `S'`. -/
theorem Runs.step {bad : α → Prop} {S' : St} {m : MM α} {p2 : Prg (SV Prim) (Res Prim β)} (hle : S ≤ S') (hu : Up true T.H.objs.length S.m S'.m) (hF : U1 T m)
    (h : Rest T S'.m → Runs T bad A S' (dbm m S'.m) p2) : Runs T bad A S (dbm m S'.m) p2 := by
  intro c rs r c' hl hs hr hf hb
  have hl' := hl.up hu
  obtain ⟨S'', r2, a1, a2⟩ := h ((fi_says hs (Fine.dbm hF S'.m c hu.2.1 hl')).1.trans hf) c rs r c' hl' hs hr hf hb
  exact ⟨S'', r2, St.trans hle a1, a2⟩

theorem TM.getH {f1 : HH → MM α} {f2 : HH → MM β} (hf : U1 T (M.bind M.getH f1))
    (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → TM T A S' (f1 S'.m) (f2 h2)) : TM T A S (M.bind M.getH f1) (M.bind M.getH f2) := TM.here (f1 := f1) (f2 := f2) hf h

theorem dbm_at (m : MM α) (h : HH) : dbm m h = dbl (m h) := rfl

/-! ## Properties of a proxy -/

theorem both (h : See T S h2) (hu : Rest T S.m) {i : Nat} (hk : T.K (.prx i)) {r : PR Prim} {k : PKey} {s : Nat} (hr : S.m.prx[i]? = some r) (hs : srcOf r.sources k = some s) :
    ∃ l, h2.prx[i]? = some { r with sources := r.sources ++ l } ∧ srcOf (r.sources ++ l) k = some s := by
  obtain ⟨r', l, e1, e2, -⟩ := h.prox hu hk (lt_of_getElem?_some hr)
  rw [hr] at e1; cases e1
  exact ⟨l, e2, by simp only [srcOf_append, hs]⟩

/-- What a read of a property does once its source `s` exists. -/
def getP (s : Nat) : MM XV := M.bind (M.getS s) fun v => M.pure (decode v)

theorem pget_some {h : HH} {i : Nat} {k : PKey} {r : PR Prim} {s : Nat} (hr : h.prx[i]? = some r) (hs : srcOf r.sources k = some s) : pget E0 i k h = getP s h := by
  simp only [pget, prxAt, hr, hs]; rfl

theorem pget_none {h : HH} {i : Nat} {k : PKey} {r : PR Prim} (hr : h.prx[i]? = some r) (hs : srcOf r.sources k = none) :
    pget E0 i k h = M.bind (initial E0 r.born r.target k (tHas E0 h.objs r.target k)) (fun init => M.bind (createProp i k init) getP) h := by
  simp only [pget, prxAt, hr, hs, has_tracked, ite_true]; rfl

theorem tm_getP {s : Nat} (hs : s < S.m.nsrc) : TM T (VR T) S (getP s) (getP s) := tm_getVar hs

/-- [[Get]] of a state proxy (sec-stateproxyget). -/
theorem tm_pget {i : Nat} (hk : T.K (.prx i)) (hi : i < S.m.prx.length) (k : PKey) : TM T (VR T) S (pget E0 i k) (pget E0 i k) := by
  refine .of (u_pget i k) fun S' h h2 q u => ?_
  obtain ⟨r, l, e1, e2, e3, e4, e5, e6⟩ := q.prox u hk (Nat.lt_of_lt_of_le hi h.2.prxs)
  simp only [dbm_at]
  cases hs : srcOf r.sources k with
  | some s =>
    rw [pget_some e1 hs, pget_some (s := s) e2 (by simp only [srcOf_append, hs])]
    exact (tm_getP (e5 _ (srcOf_mem hs))).runs q u
  | none =>
    obtain ⟨S1, s, a1, a2, a3, ⟨r', a4, a5⟩, a6, a7, a8⟩ := make q u e1 hs e3
    rw [pget_none e1 hs, a8]
    refine Runs.step (m := getP s) a1 a3 (u_getVar s) fun u' => ?_
    obtain ⟨l', b1, b2⟩ := both a2 u' hk a4 a5
    rw [pget_some b1 b2]
    exact (tm_getP a6).runs a2 u'

/-- What `in` does once the source `s` of the property exists. -/
def hasP (hasT : Bool) (s : Nat) : MM Bool := M.bind (M.getS s) fun w => M.pure (if w = .missing then false else hasT)

theorem phas_some {h : HH} {i : Nat} {k : PKey} {r : PR Prim} {s : Nat} (hr : h.prx[i]? = some r) (hs : srcOf r.sources k = some s) :
    phas E0 i k h = M.bind (M.peekS s) (fun v => hasP (decide (v ≠ .missing) || tHas E0 h.objs r.target k) s) h := by
  simp only [phas, prxAt, hr, hs, Option.isSome_some, Bool.true_or, ite_true]
  rw [bind_assoc]
  rfl

theorem phas_none {h : HH} {i : Nat} {k : PKey} {r : PR Prim} (hx : h.rx.isSome = true) (hr : h.prx[i]? = some r) (hs : srcOf r.sources k = none) :
    phas E0 i k h = M.bind (initial E0 r.born r.target k (tHas E0 h.objs r.target k)) (fun init => M.bind (createProp i k init) (hasP (tHas E0 h.objs r.target k))) h := by
  simp only [phas, prxAt, hr, hs, Option.isSome_none, Bool.false_or, pure_bind, inReaction, hx, has_tracked, Bool.and_self, ite_true]
  rw [bind_assoc]
  rfl

theorem u_hasP (b : Bool) (s : Nat) : U1 T (hasP b s) := by unfold hasP; u_auto

/-- [[HasProperty]] of a state proxy (sec-stateproxyhas); after it the property has a source. -/
theorem tm_phas {i : Nat} (hk : T.K (.prx i)) (hi : i < S.m.prx.length) (k : PKey) :
    TM T (fun S a b => a = b ∧ Has i k S) S (phas E0 i k) (phas E0 i k) := by
  refine .of (u_phas i k) fun S' h h2 q u => ?_
  obtain ⟨r, l, e1, e2, e3, e4, e5, e6⟩ := q.prox u hk (Nat.lt_of_lt_of_le hi h.2.prxs)
  have hm : Mono (fun S (a b : Bool) => a = b ∧ Has i k S) := ⟨fun h k => ⟨k.1, k.2.up h⟩⟩
  simp only [dbm_at]
  cases hs : srcOf r.sources k with
  | some s =>
    rw [phas_some e1 hs, phas_some (s := s) e2 (by simp only [srcOf_append, hs])]
    have h1 := e5 _ (srcOf_mem hs)
    refine TM.runs (.bind (fun _ => u_hasP _ _) (fun S1 l1 v w hv => ?_) (tm_peekS h1)) q u
    refine .bind (fun _ => .pure _) (fun S2 l2 v' w' hw => .pure ⟨?_, Has.up (St.trans l1 l2) ⟨r, s, e1, hs⟩⟩) (tm_getS (Nat.lt_of_lt_of_le h1 l1.2.nsrc))
    rw [hv.1, hw.1, tHas_rel q u e3]
  | none =>
    obtain ⟨S1, s, a1, a2, a3, ⟨r', a4, a5⟩, a6, a7, a8⟩ := make q u e1 hs e3
    rw [phas_none q.rx1 e1 hs, a8]
    refine Runs.step (m := hasP _ s) a1 a3 (u_hasP _ s) fun u' => ?_
    obtain ⟨l', b1, b2⟩ := both a2 u' hk a4 a5
    rw [phas_some b1 b2]
    refine Runs.peek2 (TM.runs (.bind (fun _ => .pure _) (fun S2 l2 v' w' hw => .pure ⟨?_, Has.up l2 ⟨r', s, a4, a5⟩⟩) (tm_getS a6)) a2 u')
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := hw
    have g6 : M.resolve h2 s (T.v2 (src s)) = w' := g5 ▸ by simp only [M.resolve, a2.ini2]
    rw [g6, ← g1]
    have g7 : v' = .missing ↔ tHas E0 S'.m.objs r.target k = false := by rw [g4, l2.2.res a6]; exact a7
    by_cases g8 : v' = .missing
    · simp only [g8, ite_true]
    · simp only [g8, ite_false, ne_eq, not_false_eq_true, decide_true, Bool.true_or]
      cases e : tHas E0 S'.m.objs r.target k with
      | true => rfl
      | false => exact absurd (g7.mpr e) g8

/-- What the end of [[GetOwnProperty]] of a state proxy does. -/
def gopP (d : Option (Desc Prim)) (s : Nat) : MM (Option (Desc Prim)) := M.bind (M.getS s) fun v => match v with
  | .missing => M.pure none
  | _ => match d with
    | some (.data _ w e c) => M.pure (some (.data (decode v) w e c))
    | _ => M.pure (some (.data (decode v) true true true))

theorem pgop_eq (i : Nat) (k : PKey) : pgop E0 i k = M.bind (phas E0 i k) fun _ => M.bind M.getH fun h => match h.prx[i]? with
    | none => M.pure none
    | some r => match srcOf r.sources k with
      | some s => gopP (tGop E0 h.objs r.target k) s
      | none => M.pure (tGop E0 h.objs r.target k) := by
  unfold pgop
  simp only [M.bind_eq, M.pure_eq]
  congr 1; funext _; congr 1; funext h
  simp only [prxAt]
  cases h.prx[i]? with
  | none => rfl
  | some r =>
    simp only
    cases srcOf r.sources k with
    | none => rfl
    | some s =>
      simp only [gopP]
      congr 1; funext v
      generalize tGop E0 h.objs r.target k = d
      cases v <;> first | rfl | (rcases d with _ | (_ | _) <;> rfl)

theorem u_gopP (d : Option (Desc Prim)) (s : Nat) : U1 T (gopP d s) := by unfold gopP; u_auto

/-- [[GetOwnProperty]] of a state proxy (sec-stateproxygetownproperty). -/
theorem tm_pgop {i : Nat} (hk : T.K (.prx i)) (hi : i < S.m.prx.length) (k : PKey) : TM T (OptR (DV T)) S (pgop E0 i k) (pgop E0 i k) := by
  have hU : U1 T (M.bind M.getH fun h => match h.prx[i]? with
    | none => M.pure none
    | some r => match srcOf r.sources k with
      | some s => gopP (tGop E0 h.objs r.target k) s
      | none => M.pure (tGop E0 h.objs r.target k)) := by
    have := @u_gopP C T
    u_auto
  rw [pgop_eq]
  refine .bind (fun _ => hU) (fun S1 l1 _ _ hp => .getH hU fun S2 l2 h2 q u => ?_) (tm_phas hk hi k)
  obtain ⟨r, s, e1, e2⟩ := hp.2.up l2
  obtain ⟨r', l, f1, f2, f3, f4, f5, f6⟩ := q.prox u hk (Nat.lt_of_lt_of_le hi (Low.trans l1.2 l2.2).prxs)
  rw [e1] at f1; cases f1
  simp only [e1, f2, srcOf_append, e2]
  have hd := tGop_rel q u f3 k
  refine .bind (fun a => by u_auto) (fun S3 l3 v w hv => ?_) (tm_getS (f5 _ (srcOf_mem e2)))
  have hdv := decode_rel hv
  obtain ⟨rfl, -⟩ := hv
  have hd := Mono.up l3 hd
  revert hd
  cases tGop E0 S2.m.objs r.target k <;> cases tGop E0 h2.objs r.target k <;> intro hd <;> try exact hd.elim
  · cases v <;> first | exact .pure trivial | exact .pure ⟨hdv, rfl, rfl, rfl, rfl⟩
  · rename_i a b
    cases a <;> cases b <;> try exact hd.elim
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hd
    cases v <;> first | exact .pure trivial | exact .pure ⟨hdv, rfl, rfl, rfl, rfl⟩

/-! ## The keys of a proxy -/

/-- The keys of the target that no source marks as deleted. The second evaluation can have more sources, which say that the target has the key. -/
theorem tm_presentKeys {r : PR Prim} {l : List (PKey × Nat)} (H1 H2 : HH) (hr : ∀ q ∈ r.sources, q.2 < S.m.nsrc) (t : XV)
    (hl : ∀ q ∈ l, M.resolve T.G q.2 (T.v2 (src q.2)) = .missing ↔ tGop E0 h2.objs t q.1 = none) : ∀ ks : List PKey, (∀ k ∈ ks, tGop E0 h2.objs t k ≠ none) →
    TM T EqR S (presentKeys r H1 ks) (presentKeys { r with sources := r.sources ++ l } H2 ks)
  | [], _ => .pure (A := EqR) rfl
  | k :: ks, hks => by
    have ih := tm_presentKeys H1 H2 hr t hl ks fun k h => hks k (List.mem_cons_of_mem _ h)
    have hu := @u_presentKeys true T.H.objs.length r H1
    have hU : ∀ b : Bool, U1 T (M.bind (presentKeys r H1 ks) fun rest => M.pure (if b then k :: rest else rest)) := fun _ => .bind (fun _ => .pure _) (hu ks)
    have tail : ∀ {S' : St}, S ≤ S' → ∀ a b : Bool, a = b → TM T EqR S' (M.bind (presentKeys r H1 ks) fun rest => M.pure (if a then k :: rest else rest))
        (M.bind (presentKeys { r with sources := r.sources ++ l } H2 ks) fun rest => M.pure (if b then k :: rest else rest)) := fun hle a b e =>
      .bind (fun _ => .pure _) (fun _ _ x y e' => .pure (A := EqR) (by rw [e, show x = y from e']; rfl)) (ih.low hle)
    simp only [presentKeys, M.bind_eq, M.pure_eq, srcOf_append]
    cases hs : srcOf r.sources k with
    | some s =>
      exact .bind (fun v => hU _) (fun S1 l1 v w hv => tail l1 _ _ (by rw [hv.1])) (tm_peekS (hr _ (srcOf_mem hs)))
    | none =>
      cases hs' : srcOf l k with
      | none => exact tail (St.refl _) _ _ rfl
      | some s =>
        refine .of (hU _) fun S1 l1 h' q u => ?_
        refine Runs.peek2 ?_
        refine TM.runs (tail l1 true _ ?_) q u
        have h1 := hl _ (srcOf_mem hs')
        have h3 : M.resolve h' s (T.v2 (src s)) = M.resolve T.G s (T.v2 (src s)) := by simp only [M.resolve, q.ini2]
        have h4 : M.resolve h' s (T.v2 (src s)) ≠ .missing := fun e => hks k List.mem_cons_self (h1.mp (h3.symm.trans e))
        simp only [ne_eq, h4, not_false_eq_true, decide_true]

/-- The keys that a proxy has and its target does not. The sources that only the second evaluation has add none. -/
theorem tm_addedKeys {l : List (PKey × Nat)} (H1 : HH) (h2 : HH) (t : XV) (ht : ∀ k, (tGop E0 H1.objs t k).isNone = (tGop E0 h2.objs t k).isNone)
    (hl : ∀ q ∈ l, M.resolve T.G q.2 (T.v2 (src q.2)) = .missing ↔ tGop E0 h2.objs t q.1 = none) : ∀ l1 : List (PKey × Nat), (∀ q ∈ l1, q.2 < S.m.nsrc) →
    TM T EqR S (addedKeys E0 H1 t l1) (addedKeys E0 h2 t (l1 ++ l))
  | [], _ => by
    -- only the second evaluation goes on
    refine .of (.pure' _) fun S1 l1 h' q u => ?_
    have : ∀ l : List (PKey × Nat), (∀ q ∈ l, M.resolve T.G q.2 (T.v2 (src q.2)) = .missing ↔ tGop E0 h2.objs t q.1 = none) → ∀ {γ : Type} {B : St → List PKey → γ → Prop} (f : List PKey → MM γ),
        Runs T (fun _ => False) B S1 (dbm (M.pure ([] : List PKey)) S1.m) (dbm (f []) h') → Runs T (fun _ => False) B S1 (dbm (M.pure ([] : List PKey)) S1.m) (dbm (M.bind (addedKeys E0 h2 t l) f) h') := by
      intro l
      induction l with
      | nil => exact fun _ _ _ _ h => h
      | cons p l ih =>
        obtain ⟨k, s⟩ := p
        intro hl γ B f h
        simp only [addedKeys, M.bind_eq, M.pure_eq]
        rw [bind_assoc]
        refine Runs.peek2 ?_
        rw [bind_assoc]
        refine ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ ?_
        have h1 := hl _ List.mem_cons_self
        have h3 : M.resolve h' s (T.v2 (src s)) = M.resolve T.G s (T.v2 (src s)) := by simp only [M.resolve, q.ini2]
        have h4 : ¬(M.resolve h' s (T.v2 (src s)) ≠ .missing ∧ (tGop E0 h2.objs t k).isNone = true) := fun e => e.1 (h3.trans (h1.mpr (Option.isNone_iff_eq_none.mp e.2)))
        rw [ite_eq_right h4]
        exact h
    have h5 := this l hl (B := EqR) M.pure (TM.runs (.pure (A := EqR) rfl) q u)
    have h6 : M.bind (addedKeys E0 h2 t l) M.pure = addedKeys E0 h2 t l := by
      funext h; rw [bind_rest, prg_ret]; funext r; cases r <;> rfl
    rw [h6] at h5
    exact h5
  | (k, s) :: l1, h => by
    have ih := tm_addedKeys H1 h2 t ht hl l1 fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hu := @u_addedKeys true T.H.objs.length H1 t
    simp only [addedKeys, M.bind_eq, M.pure_eq, List.cons_append]
    refine .bind (fun _ => by u_auto) (fun S1 le v w hv => ?_) (tm_peekS (h _ List.mem_cons_self))
    refine .bind (fun _ => .pure _) (fun S2 _ x y e => .pure (A := EqR) ?_) (ih.low le)
    rw [hv.1, show x = y from e, ht]; rfl

theorem propOf_mem {ps : List (PKey × XV)} {k : PKey} : k ∈ ps.map (·.1) → propOf ps k ≠ none := by
  induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [propOf]
    split
    · simp
    · rename_i hne
      exact ih ((List.mem_cons.mp h).resolve_left fun e => hne e.symm)

theorem tKeys_some {os : List (HObj Prim)} {t : XV} {k : PKey} (h : k ∈ tKeys E0 os t) : tGop E0 os t k ≠ none := by
  cases t <;> simp only [tKeys] at h <;> try cases h
  simp only [tGop]
  split at h
  · rename_i arr ps n e
    split
    · simp
    · rename_i hc
      simp only [List.mem_append, List.mem_map, List.mem_filter] at h
      have : k ∈ ps.map (·.1) := by
        rcases h with (⟨q, h, rfl⟩ | h) | ⟨q, h, rfl⟩
        · exact List.mem_map_of_mem h.1
        · split at h
          · rename_i ha; exact absurd ⟨ha, List.mem_singleton.mp h⟩ hc
          · cases h
        · exact List.mem_map_of_mem h.1
      simpa using propOf_mem this
  · cases h

theorem pownKeys_eq {h : HH} {i : Nat} {r : PR Prim} (hr : h.prx[i]? = some r) : pownKeys E0 i h =
    M.bind (M.getS r.version) (fun _ => M.bind (presentKeys r h (tKeys E0 h.objs r.target)) fun tk => M.bind (addedKeys E0 h r.target r.sources) fun ak => M.pure (tk ++ ak)) h := by
  simp only [pownKeys, prxAt, hr, M.bind_eq, M.pure_eq]
  rfl

/-- [[OwnPropertyKeys]] of a state proxy (sec-stateproxyownkeys): it depends on the [[Version]] and looks at the sources. -/
theorem tm_pownKeys {i : Nat} (hk : T.K (.prx i)) (hi : i < S.m.prx.length) : TM T EqR S (pownKeys E0 i) (pownKeys E0 i) := by
  refine .of (u_pownKeys i) fun S' h h2 q u => ?_
  obtain ⟨r, l, e1, e2, e3, e4, e5, e6⟩ := q.prox u hk (Nat.lt_of_lt_of_le hi h.2.prxs)
  simp only [dbm_at]
  rw [pownKeys_eq e1, pownKeys_eq e2, tKeys_rel q u e3]
  have h1 := @u_presentKeys true T.H.objs.length r S'.m
  have h3 := @u_addedKeys true T.H.objs.length S'.m r.target
  refine TM.runs (.bind (fun _ => by u_auto) (fun S1 l1 v w hv => ?_) (tm_getS e4)) q u
  have hx : ∀ p ∈ l, M.resolve T.G p.2 (T.v2 (src p.2)) = .missing ↔ tGop E0 h2.objs r.target p.1 = none := fun p hp => by
    have := e6 hv.2.1 p hp
    simpa only [M.resolve, q.ini2] using this
  refine .bind (fun _ => by u_auto) (fun S2 l2 a b e => ?_)
    (tm_presentKeys _ _ (fun p hp => Nat.lt_of_lt_of_le (e5 p hp) l1.2.nsrc) r.target hx _ fun k hk => tKeys_some hk)
  refine .bind (fun _ => .pure _) (fun S3 l3 a' b' e' => .pure (A := EqR) (by rw [show a = b from e, show a' = b' from e']; rfl))
    (tm_addedKeys _ _ r.target (fun k => ?_) hx _ fun p hp => Nat.lt_of_lt_of_le (e5 p hp) (Low.trans l1.2 l2.2).nsrc)
  have := tGop_rel q u e3 k
  revert this
  cases tGop E0 S'.m.objs r.target k <;> cases tGop E0 h2.objs r.target k <;> intro this <;> first | exact this.elim | rfl

/-! ## The internal methods of any value -/

theorem tm_descV {d d' : Option (Desc Prim)} (h : OptR (DV T) S d d') : VR T S (descV d) (descV d') := by
  cases d <;> cases d' <;> try exact h.elim
  · trivial
  · rename_i a b
    cases a <;> cases b <;> first | exact h.elim | exact h.1

theorem tm_vGet {v w : XV} (hv : VR T S v w) (k : PKey) : TM T (VR T) S (vGet E0 v k) (vGet E0 w k) := by
  cases v <;> cases w <;> simp only [VR] at hv
  case prx.prx i j => obtain ⟨rfl, h1, h3⟩ := hv; exact tm_pget h1 h3 k
  case ho.ho a b =>
    refine .of (u_vGet _ k) fun S' h h2 q u => ?_
    show Runs _ _ _ _ (dbl (tGet E0 (.ho a) k (.ho a) S'.m)) (dbl (tGet E0 (.ho b) k (.ho b) h2))
    rw [tGet_eq, tGet_eq]
    exact TM.runs (.pure (tm_descV (tGop_rel q u (t := .ho a) (t' := .ho b) (Mono.up (A := VR T) (a := .ho a) (b := .ho b) h hv) k))) q u
  case ext.ext a b =>
    refine .of (u_vGet _ k) fun S' h h2 q u => ?_
    show Runs _ _ _ _ (dbl (tGet E0 (.ext a) k (.ext a) S'.m)) (dbl (tGet E0 (.ext b) k (.ext b) h2))
    rw [tGet_eq, tGet_eq]
    exact TM.runs (.pure trivial) q u
  all_goals exact .pure trivial

theorem tm_vHas {v w : XV} (hv : VR T S v w) (k : PKey) : TM T EqR S (vHas E0 v k) (vHas E0 w k) := by
  refine .of (u_vHas v k) fun S' h h2 q u => ?_
  have hv' := Mono.up h hv
  have h1 := tHas_rel q u hv' k
  cases v <;> cases w <;> simp only [VR] at hv
  case prx.prx i j =>
    obtain ⟨rfl, h1, h3⟩ := hv
    refine TM.runs (?_ : TM T EqR S' (phas E0 i k) (phas E0 i k)) q u
    have := tm_phas h1 (Nat.lt_of_lt_of_le h3 h.2.prxs) k
    refine ⟨this.fine, fun S1 l1 h' q u c rs r c' g1 g2 g3 g4 g5 => ?_⟩
    obtain ⟨S2, r2, k1, k2, k3, k4⟩ := this.run S1 l1 h' q u c rs r c' g1 g2 g3 g4 g5
    refine ⟨S2, r2, k1, k2, ?_, k4⟩
    cases r <;> cases r2 <;> first | exact k3.1 | exact k3
  all_goals exact TM.runs (.pure (A := EqR) h1) q u

theorem tm_vOwnKeys {v w : XV} (hv : VR T S v w) : TM T EqR S (vOwnKeys E0 v) (vOwnKeys E0 w) := by
  refine .of (u_vOwnKeys v) fun S' h h2 q u => ?_
  have hv' := Mono.up h hv
  have h1 := tKeys_rel q u hv'
  cases v <;> cases w <;> simp only [VR] at hv
  case prx.prx i j =>
    obtain ⟨rfl, h1, h3⟩ := hv
    exact TM.runs (tm_pownKeys h1 (Nat.lt_of_lt_of_le h3 h.2.prxs)) q u
  all_goals exact TM.runs (.pure (A := EqR) h1) q u

theorem tm_vGop {v w : XV} (hv : VR T S v w) (k : PKey) : TM T (OptR (DV T)) S (vGop E0 v k) (vGop E0 w k) := by
  refine .of (u_vGop v k) fun S' h h2 q u => ?_
  have hv' := Mono.up h hv
  have h1 := tGop_rel q u hv' k
  cases v <;> cases w <;> simp only [VR] at hv
  case prx.prx i j =>
    obtain ⟨rfl, h1, h3⟩ := hv
    exact TM.runs (tm_pgop h1 (Nat.lt_of_lt_of_le h3 h.2.prxs) k) q u
  all_goals exact TM.runs (.pure h1) q u

theorem tm_vKeys_go {v w : XV} : ∀ {S : St} (_ : VR T S v w) (ks : List PKey), TM T EqR S (vKeys.go E0 v ks) (vKeys.go E0 w ks)
  | _, _, [] => .pure (A := EqR) rfl
  | S, hv, k :: ks => by
    have h1 := @u_vGop true T.H.objs.length v; have h3 := @u_vKeys_go true T.H.objs.length v
    simp only [vKeys.go, M.bind_eq, M.pure_eq]
    split
    · refine .bind (fun _ => by u_auto) (fun S1 l1 d d' hd => ?_) (tm_vGop hv k)
      refine .bind (fun _ => by u_auto) (fun S2 l2 a b e => ?_) (tm_vKeys_go (Mono.up l1 hv) ks)
      cases (show a = b from e)
      cases d <;> cases d' <;> try exact hd.elim
      · exact .pure (A := EqR) rfl
      · rename_i x y
        cases x <;> cases y <;> try exact hd.elim
        rename_i e _ _ _ _ _
        obtain ⟨-, rfl, rfl, rfl, -⟩ := hd
        cases e <;> exact .pure (A := EqR) rfl
    · exact tm_vKeys_go hv ks

theorem tm_vKeys {v w : XV} (hv : VR T S v w) : TM T EqR S (vKeys E0 v) (vKeys E0 w) :=
  .bind (fun _ => u_vKeys_go v _) (fun S1 l1 a b e => by cases (show a = b from e); exact tm_vKeys_go (Mono.up l1 hv) a) (tm_vOwnKeys hv)

end

end SvelteReactivity.Pkg00Front30
