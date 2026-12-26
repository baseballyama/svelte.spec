/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: what later reads give when the values that
  the function of a derived reads are not changed, over any code that runs in between
  (derived.server.error).
-/
import SvelteSSR.Pkg05DerivedEffects09Value
import SvelteSSR.Pkg05DerivedEffects09Trace

namespace SvelteSSR.Pkg05DerivedEffects09

/-- `h0` is a part of a store in which every cell has a value and no function is running: the cells that some
  deriveds read, directly or through other deriveds. -/
def Settled (P : Prog) (h0 : Nat → Option Cell) : Prop :=
  ∀ c k, h0 c = some k → (∃ n o, value P n [] h0 c = some o) ∧ ∀ f i a k', k ≠ .der f i true a k'

/-- No event of `L` changes a variable of `h0`, or assigns another value to a derived of `h0`. -/
def Harmless (h0 : Nat → Option Cell) (L : List Ev) : Prop :=
  ∀ e ∈ L, (∀ c v, e = .wr c v → h0 c = none ∨ h0 c = some (.plain v)) ∧
    (∀ c v, e = .asg c v → h0 c = none ∨ ∃ f i b k, h0 c = some (.der f i b (some v) k))

/-- Every read of a derived in `L` that comes before the first change gives the value of the derived in `h0`. -/
def ReadsTo (P : Prog) (h0 : Nat → Option Cell) (L : List Ev) : Prop :=
  ∀ post pre c o, L = post ++ .rd c o :: pre → Harmless h0 pre →
    ∀ n o0, value P n [] h0 c = some o0 → o = o0 ∨ o = .oom

theorem Harmless.append {h0 : Nat → Option Cell} {L1 L2 : List Ev} :
    Harmless h0 (L2 ++ L1) ↔ Harmless h0 L2 ∧ Harmless h0 L1 := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · intro h e he
    rcases List.mem_append.1 he with h' | h'
    · exact h.1 e h'
    · exact h.2 e h'

theorem ReadsTo.append {P : Prog} {h0 : Nat → Option Cell} {L1 L2 : List Ev} (h1 : ReadsTo P h0 L1)
    (h2 : Harmless h0 L1 → ReadsTo P h0 L2) : ReadsTo P h0 (L2 ++ L1) := by
  intro post pre c o he hp
  rcases List.append_eq_append_iff.1 he with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
  · exact h1 a pre c o e2 hp
  · cases a with
    | nil =>
      exact h1 [] pre c o (by simpa using e2.symm) hp
    | cons x a =>
      simp only [List.cons_append, List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      rw [Harmless.append] at hp
      exact h2 hp.2 post a c o e1 hp.1

theorem ReadsTo.none {P : Prog} {h0 : Nat → Option Cell} {L : List Ev}
    (h : ∀ c o, Ev.rd c o ∈ L → h0 c = none) : ReadsTo P h0 L := by
  intro post pre c o he _ n o0 hv
  have := h c o (by rw [he]; simp)
  cases n with
  | zero => simp [value] at hv
  | succ n => simp [value, this] at hv

/-- What a run from `s` that ends with `x` does to the values of `h0`. -/
def Kept (P : Prog) (h0 : Nat → Option Cell) (s : St) (x : Out × St) : Prop :=
  Inv P s → (∀ c, h0 c ≠ none → c < s.next) → Good P [] h0 s.heap → ∀ L, x.2.tr = L ++ s.tr →
    ReadsTo P h0 L ∧ (Harmless h0 L → x.1 = .oom ∨ Good P [] h0 x.2.heap)

theorem Kept.refl (P : Prog) (h0 : Nat → Option Cell) (s : St) (o : Out) : Kept P h0 s (o, s) := by
  intro _ _ hg L hL
  have : L = [] := by simpa using hL
  subst this
  exact ⟨.none (by simp), fun _ => .inr hg⟩

theorem Kept.andThen {P : Prog} {h0 : Nat → Option Cell} {s : St} {x : Out × St} {k : Val → St → Out × St}
    (hr : Rel P s x.2) (hx : Kept P h0 s x) (hkr : ∀ v s', Rel P s' (k v s').2) (hk : ∀ v s', Kept P h0 s' (k v s')) :
    Kept P h0 s (Pkg05DerivedEffects09.andThen x k) := by
  obtain ⟨o, s1⟩ := x
  cases o with
  | exc v => exact hx
  | oom => exact hx
  | val v =>
    intro hi hb hg L hL
    obtain ⟨i1, x1⟩ := hr hi
    obtain ⟨L1, e1, _⟩ := x1.tr
    obtain ⟨_, x2⟩ := hkr v s1 i1
    obtain ⟨L2, e2, _⟩ := x2.tr
    have hLe : L = L2 ++ L1 := by
      have : L ++ s.tr = (L2 ++ L1) ++ s.tr := by
        rw [← hL, List.append_assoc, ← e1]; exact e2
      exact List.append_cancel_right this
    subst hLe
    obtain ⟨r1, g1⟩ := hx hi hb hg L1 e1
    have hb1 : ∀ c, h0 c ≠ none → c < s1.next := fun c hc => Nat.lt_of_lt_of_le (hb c hc) x1.next
    have key : Harmless h0 L1 → _ := fun h => hk v s1 i1 hb1 ((g1 h).resolve_left (by simp)) L2 e2
    exact ⟨r1.append fun h => (key h).1, fun h => (key (Harmless.append.1 h).2).2 (Harmless.append.1 h).1⟩

/-- A step that writes one event. -/
theorem Kept.one {P : Prog} {h0 : Nat → Option Cell} (s s' : St) (o : Out) (e : Ev) (ht : s'.tr = e :: s.tr)
    (he : ∀ c o, e = .rd c o → h0 c = none)
    (hg : (∀ c, h0 c ≠ none → c < s.next) → Good P [] h0 s.heap → Harmless h0 [e] → Good P [] h0 s'.heap) :
    Kept P h0 s (o, s') := by
  intro _ hb h L hL
  have : L = [e] := by
    have : L ++ s.tr = [e] ++ s.tr := by rw [← hL]; exact ht
    exact List.append_cancel_right this
  subst this
  exact ⟨.none fun c o hm => he c o (List.mem_singleton.1 hm).symm, fun hh => .inr (hg hb h hh)⟩

theorem writeB_kept {P : Prog} {h0 : Nat → Option Cell} (b : Option Bind) (v : Val) (s : St) :
    Kept P h0 s (writeB b v s) := by
  unfold writeB
  split
  · rename_i c
    split
    · rename_i w hc
      refine .one s _ _ _ rfl (by simp) fun _ hg hh => ?_
      intro d hd
      by_cases e : d = c
      · subst e
        rcases (hh _ List.mem_cons_self).1 d v rfl with h | h
        · exact .inl h
        · exact .inr (.inl (by simp [St.emit, St.put, upd, h]))
      · simpa [St.emit, St.put, upd, e] using hg d hd
    · rename_i f i b a k hc
      refine .one s _ _ _ rfl (by simp) fun _ hg hh => ?_
      intro d hd
      by_cases e : d = c
      · subst e
        rcases (hh _ List.mem_cons_self).2 d v rfl with h | ⟨f', i', b', k', h⟩
        · exact .inl h
        · rcases hg d hd with h1 | h1 | ⟨_, _, _, _, h1, _⟩
          · exact .inl h1
          · rw [h, hc] at h1
            cases h1
            exact .inr (.inl (by simp [St.emit, St.put, upd, h]))
          · rw [h] at h1; cases h1
      · simpa [St.emit, St.put, upd, e] using hg d hd
    · exact .one s _ _ (.miss c true) rfl (by simp) fun _ hg _ => hg
  · exact .refl P h0 _ _

theorem alloc_kept {P : Prog} {h0 : Nat → Option Cell} (s : St) (k : Cell) (e : Ev) (o : Out)
    (he : ∀ c o, e ≠ .rd c o) : Kept P h0 s (o, s.alloc k e) := by
  refine .one s _ _ e rfl (fun c o h => absurd h (he c o)) fun hb hg _ => ?_
  intro d hd
  by_cases e : d = s.next
  · subst e
    refine .inl ?_
    cases h : h0 s.next with
    | none => rfl
    | some k => exact absurd (hb s.next (by simp [h])) (Nat.lt_irrefl _)
  · simpa [St.alloc, upd, e] using hg d hd

theorem callV_kept {P : Prog} {h0 : Nat → Option Cell} {ev : Ev'} (hv : ∀ r env e s, Kept P h0 s (ev r env e s))
    (r : Bool) (f a : Val) (s : St) : Kept P h0 s (callV P ev r f a s) := by
  unfold callV
  split
  · split
    · exact hv _ _ _ _
    · exact .refl P h0 _ _
  · exact .refl P h0 _ _
  · exact .refl P h0 _ _

theorem readC_kept {P : Prog} {h0 : Nat → Option Cell} (hs : Settled P h0) (m : Nat)
    (hv : ∀ r env e s, Kept P h0 s (eval P m r env e s)) (r : Bool) (c : Nat) (s : St) :
    Kept P h0 s (readC P (eval P m) r c s) := by
  intro hi hb hg L hL
  cases h0c : h0 c with
  | some k =>
    obtain ⟨⟨n, o, hval⟩, _⟩ := hs c k h0c
    cases n with
    | zero => simp [value] at hval
    | succ n =>
      obtain ⟨⟨_, L', e', hR, _⟩, hr⟩ := readC_res (eval_agrees P h0 m) r n c o s hg hval
      have : L = L' := List.append_cancel_right (hL.symm.trans e')
      subst this
      refine ⟨fun post pre c o he _ => hR c o (by rw [he]; simp), fun _ => ?_⟩
      rcases hr with hr | hr
      · exact .inl hr.1
      · exact .inr hr.2.1
  | none =>
    have two : ∀ (o : Out) (s' : St), s'.tr = .rd c o :: .req c :: s.tr → s'.heap = s.heap → ∀ L,
        s'.tr = L ++ s.tr → ReadsTo P h0 L ∧ (Harmless h0 L → o = .oom ∨ Good P [] h0 s'.heap) := by
      intro o s' ht hh L hL
      have : L = [.rd c o, .req c] := List.append_cancel_right (hL.symm.trans ht)
      subst this
      refine ⟨.none fun d o' hm => ?_, fun _ => .inr (hh ▸ hg)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.rd.injEq, reduceCtorEq] at hm
      exact hm.1 ▸ h0c
    cases hc : s.heap c with
    | none =>
      have : readC P (eval P m) r c s = (.exc .host, s.emit (.miss c false)) := by
        unfold readC; simp only [hc]
      rw [this] at hL ⊢
      exact Kept.one s (s.emit (.miss c false)) _ (.miss c false) rfl (by simp) (fun _ hg _ => hg) hi hb hg L hL
    | some k =>
      cases k with
      | plain v =>
        have : readC P (eval P m) r c s = (.val v, s.emit (.gt c v)) := by unfold readC; simp only [hc]
        rw [this] at hL ⊢
        exact Kept.one s (s.emit (.gt c v)) _ (.gt c v) rfl (by simp) (fun _ hg _ => hg) hi hb hg L hL
      | der f i b a k =>
        cases a with
        | some w =>
          have : readC P (eval P m) r c s = (.val w, (s.emit (.req c)).emit (.rd c (.val w))) := by
            unfold readC; simp only [hc]
          rw [this] at hL ⊢
          exact two _ ((s.emit (.req c)).emit (.rd c (.val w))) rfl rfl L hL
        | none =>
          cases k with
          | some o =>
            have : readC P (eval P m) r c s = (o, (s.emit (.req c)).emit (.rd c o)) := by
              unfold readC; simp only [hc]
            rw [this] at hL ⊢
            exact two _ ((s.emit (.req c)).emit (.rd c o)) rfl rfl L hL
          | none =>
            cases b with
            | true =>
              have : readC P (eval P m) r c s = (.exc .host, (s.emit (.req c)).emit (.rd c (.exc .host))) := by
                unfold readC; simp only [hc, ite_true]
              rw [this] at hL ⊢
              exact two _ ((s.emit (.req c)).emit (.rd c (.exc .host))) rfl rfl L hL
            | false =>
              unfold readC at hL ⊢
              simp only [hc, Bool.false_eq_true, ite_false] at hL ⊢
              have hi2 := started_inv c f i s hc hi
              generalize hs2 : (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)) = s2 at hL hi2 ⊢
              have e2 : s2.heap = upd s.heap c (.der f i true none none) := by rw [← hs2]; rfl
              have t2 : s2.tr = [.beg c, .req c] ++ s.tr := by rw [← hs2]; rfl
              have n2 : s2.next = s.next := by rw [← hs2]; rfl
              have off : ∀ h h' : Nat → Option Cell, (∀ d, d ≠ c → h' d = h d) → Good P [] h0 h → Good P [] h0 h' := by
                intro h h' hh hg d hd
                by_cases e : d = c
                · exact .inl (e ▸ h0c)
                · rw [hh d e]; exact hg d hd
              have hk := callV_kept hv r f .undef s2 hi2 (n2 ▸ hb)
                (off _ _ (fun d hd => by simp [e2, upd, hd]) hg)
              obtain ⟨_, x3⟩ := callV_rel (eval_inv P m) r f .undef s2 hi2
              generalize callV P (eval P m) r f .undef s2 = x at hk x3 hL
              obtain ⟨o, s3⟩ := x
              dsimp only at hk x3 hL ⊢
              obtain ⟨L3, e3, _⟩ := x3.tr
              obtain ⟨r3, g3⟩ := hk L3 e3
              have hLe : L = [.rd c o, .fin c o] ++ (L3 ++ [.beg c, .req c]) := by
                have : L ++ s.tr = ([.rd c o, .fin c o] ++ (L3 ++ [.beg c, .req c])) ++ s.tr := by
                  rw [← hL]
                  split <;> simp [St.emit, St.put, e3, t2]
                exact List.append_cancel_right this
              subst hLe
              have q1 : ReadsTo P h0 ([.beg c, .req c] : List Ev) := .none (by simp)
              have q2 : ReadsTo P h0 ([.rd c o, .fin c o] : List Ev) := .none fun d o' hm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.rd.injEq, reduceCtorEq] at hm
                exact hm.1 ▸ h0c
              refine ⟨(q1.append fun _ => r3).append fun _ => q2, fun hh => ?_⟩
              have hh3 := (Harmless.append.1 (Harmless.append.1 hh).2).1
              refine (g3 hh3).imp id (off _ _ fun d hd => ?_)
              split <;> simp [St.emit, St.put, upd, hd]

theorem readB_kept {P : Prog} {h0 : Nat → Option Cell} (hs : Settled P h0) (m : Nat)
    (hv : ∀ r env e s, Kept P h0 s (eval P m r env e s)) (r : Bool) (b : Option Bind) (s : St) :
    Kept P h0 s (readB P (eval P m) r b s) := by
  unfold readB
  split
  · exact readC_kept hs m hv r _ s
  · exact .refl P h0 _ _
  · exact .refl P h0 _ _

/-- **Reads while nothing changed**: over any code, in any scope, during a render or not, every read of a derived
  that comes before the first change of a variable or an assigned value of `h0` gives the value that the derived
  had at the start. -/
theorem eval_kept {P : Prog} {h0 : Nat → Option Cell} (hs : Settled P h0) :
    ∀ m r env e s, Kept P h0 s (eval P m r env e s) := by
  intro m
  induction m with
  | zero => intro r env e s; exact .refl P h0 _ _
  | succ m ih =>
    intro r env e s
    have hv := eval_inv P m
    have hb := readB_kept hs m ih
    have hw := @writeB_kept P h0
    have hc := @callV_kept P h0 (eval P m) ih
    cases e with
    | var x => exact hb _ _ _
    | set x e => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => writeB_rel _ _ _) fun v s => hw _ _ _
    | fld e f => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => readB_rel hv _ _ _) fun v s => hb _ _ _
    | setFld e f v =>
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => writeB_rel _ _ _)
        fun _ _ => .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => writeB_rel _ _ _) fun v s => hw _ _ _
    | bin op a b =>
      refine .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => ?_)
        fun _ _ => .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => ?_) fun v s => ?_
      · split <;> exact .refl P _
      · split <;> exact .refl P _
      · split <;> exact .refl P h0 _ _
    | cond c a b => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => hv _ _ _ _) fun v s => ih _ _ _ _
    | call f a =>
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => callV_rel hv _ _ _ _)
        fun _ _ => .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => callV_rel hv _ _ _ _) fun v s => hc _ _ _ _
    | comp f a =>
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => callV_rel hv _ _ _ _)
        fun _ _ => .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => callV_rel hv _ _ _ _) fun v s => hc _ _ _ _
    | seq a b => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => hv _ _ _ _) fun v s => ih _ _ _ _
    | letc x e b => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => hv _ _ _ _) fun v s => ih _ _ _ _
    | letv x e b =>
      have ha : ∀ v (s : St), Rel P s (s.alloc (.plain v) (.wr s.next v)) := fun v s => .alloc s _ _ (.inl ⟨v, rfl, rfl⟩)
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun v s => (ha v s).trans (hv _ _ _ _)) fun v s =>
        .andThen (x := (.val .undef, s.alloc (.plain v) (.wr s.next v)))
          (k := fun _ s1 => eval P m r ((x, .cell s.next) :: env) b s1)
          (ha v s) (alloc_kept s _ _ _ (by simp)) (fun _ _ => hv _ _ _ _) fun _ _ => ih _ _ _ _
    | letd x e b =>
      have ha : ∀ v (s : St), Rel P s (s.alloc (.der v r false none none) (.new s.next r)) :=
        fun v s => .alloc s _ _ (.inr ⟨v, r, rfl, rfl⟩)
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun v s => (ha v s).trans (hv _ _ _ _)) fun v s =>
        .andThen (x := (.val .undef, s.alloc (.der v r false none none) (.new s.next r)))
          (k := fun _ s1 => eval P m r ((x, .cell s.next) :: env) b s1)
          (ha v s) (alloc_kept s _ _ _ (by simp)) (fun _ _ => hv _ _ _ _) fun _ _ => ih _ _ _ _
    | throw e => exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun _ _ => .refl P _) fun v s => .refl P h0 _ _
    | log e =>
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun v s => .emit s _ (.inl ⟨v, rfl⟩)) fun v s =>
        .one s _ _ _ rfl (by simp) fun _ hg _ => hg
    | text e =>
      exact .andThen (hv _ _ _ _) (ih _ _ _ _) (fun v s => .emit s _ (.inr (.inl ⟨_, rfl⟩))) fun v s =>
        .one s _ _ _ rfl (by simp) fun _ hg _ => hg
    | tryc a x b =>
      have h1 := hv r env a s
      have h2 := ih r env a s
      dsimp only [eval, step]
      generalize eval P m r env a s = y at h1 h2
      obtain ⟨o, s1⟩ := y
      cases o with
      | val v => exact h2
      | oom => exact h2
      | exc v =>
        have h2' : Kept P h0 s (.val v, s1) := by
          intro a b c L hL
          obtain ⟨p, q⟩ := h2 a b c L hL
          exact ⟨p, fun h => .inr ((q h).resolve_left (by simp))⟩
        exact .andThen (x := (.val v, s1)) (k := fun v s1 => eval P m r ((x, .val v) :: env) b s1) h1 h2'
          (fun _ _ => hv _ _ _ _) fun _ _ => ih _ _ _ _
    | _ => exact .refl P h0 _ _

end SvelteSSR.Pkg05DerivedEffects09
