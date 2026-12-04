/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the invariants of every reachable state of the
  runs of `R1920BOpts.lean` (sec-annex-d-elements-r1920b-opts): the DOM listener list with options
  is the list of triples of the composed host, keyed without duplicates (DOM add an event listener
  step 5), with distinct identities, and no listener of an aborted signal (DOM add an event
  listener steps 2 and 7); and the listener state of the component event registrations is the one
  that the trace determines, so every component event of the trace calls what `dispatchC` gives for
  it (`CompOK` of sec-annex-d-elements-r1920b), whatever the options, aborts and DOM events.
-/
import SvelteElements.R1920BOpts

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv proj tstate tstep key CompOK key_fold dispatchC_key xpost_key)

variable {V : Type}

/-! ## Basic facts on the operations -/

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem bind_ok {α β : Type} {m : Except V α} {f : α → Except V β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases hm : m with
  | error e => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

theorem xstep_add_eq {x x' : XHost V} {t : String} {l : Nat} {c : Bool}
    (h : xstep C O tpl css x (.add t l c) = .ok x') :
    x' = xpost C tpl css x x.h (.add t l c) := by
  obtain ⟨h', hs, rfl⟩ := xstep_ok h
  simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs
  subst hs; rfl

theorem xstep_rem_eq {x x' : XHost V} {t : String} {l : Nat} {c : Bool}
    (h : xstep C O tpl css x (.remove t l c) = .ok x') :
    x' = xpost C tpl css x x.h (.remove t l c) := by
  obtain ⟨h', hs, rfl⟩ := xstep_ok h
  simp only [hstep, pure, Except.pure, Except.ok.injEq] at hs
  subst hs; rfl

/-- `hadd` as three cases (DOM add an event listener steps 2, 5 and 6). -/
theorem hadd_ok {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool} {sig : Option Nat}
    (h : hadd C O tpl css s t l c once p sig = .ok s') :
    ∃ x', xstep C O tpl css s.x (.add t l c) = .ok x' ∧
      ((sigAborted s.aborted sig = true ∧ s' = { s with x := { x' with dom := s.x.dom } }) ∨
       (sigAborted s.aborted sig = false ∧ s.ls.any (·.key == (t, l, c)) = true ∧ s' = { s with x := x' }) ∨
       (sigAborted s.aborted sig = false ∧ s.ls.any (·.key == (t, l, c)) = false ∧
         s' = { s with x := x', ls := s.ls ++ [⟨t, l, c, once, p, sig, s.next⟩], next := s.next + 1 })) := by
  unfold hadd at h
  obtain ⟨x', hx, h2⟩ := bind_ok h
  refine ⟨x', hx, ?_⟩
  split at h2
  · next ha => exact Or.inl ⟨ha, (Except.ok.inj h2).symm⟩
  · next ha =>
    split at h2
    · next hk => exact Or.inr (Or.inl ⟨by simpa using ha, hk, (Except.ok.inj h2).symm⟩)
    · next hk => exact Or.inr (Or.inr ⟨by simpa using ha, by simpa using hk, (Except.ok.inj h2).symm⟩)

theorem hrem_ok {s s' : PHost V} {t : String} {l : Nat} {c : Bool}
    (h : hrem C O tpl css s t l c = .ok s') :
    ∃ x', xstep C O tpl css s.x (.remove t l c) = .ok x' ∧
      s' = { s with x := x', ls := s.ls.filter (·.key != (t, l, c)) } := by
  unfold hrem at h
  obtain ⟨x', hx, h2⟩ := bind_ok h
  exact ⟨x', hx, (Except.ok.inj h2).symm⟩

end

/-! ## The invariant of the DOM listeners -/

/-- The invariant of every reachable state: the triples of the listeners are the DOM listeners of
    the composed host, without two with the same type, callback and capture (DOM add an event
    listener step 5); identities are distinct and below `next`; no listener has an aborted signal
    (DOM add an event listener steps 2 and 7). -/
def Inv (s : PHost V) : Prop :=
  s.ls.map DL.key = s.x.dom ∧ (s.ls.map DL.key).Nodup ∧ (s.ls.map DL.uid).Nodup ∧
  (∀ e ∈ s.ls, e.uid < s.next) ∧ (∀ e ∈ s.ls, sigAborted s.aborted e.sig = false)

theorem Inv.new (cfg : ShadowCfg) (st : Bool) : Inv (PHost.new cfg st : PHost V) := by
  simp [Inv, PHost.new, XHost.new]

theorem map_key_filter (L : List DL) (k : String × Nat × Bool) :
    (L.filter (·.key != k)).map DL.key = (L.map DL.key).filter (· != k) := by
  rw [List.filter_map]; rfl

theorem nodup_map_filter {β : Type} (f : DL → β) (L : List DL) (p : DL → Bool)
    (h : (L.map f).Nodup) : ((L.filter p).map f).Nodup :=
  List.Nodup.sublist (List.Sublist.map f List.filter_sublist) h

theorem sigAborted_mono {ab : List Nat} {k : Nat} {sg : Option Nat}
    (h : sigAborted (k :: ab) sg = false) : sigAborted ab sg = false := by
  cases sg with
  | none => rfl
  | some j => simp [sigAborted] at h ⊢; exact h.2

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem hadd_inv {s s' : PHost V} {t : String} {l : Nat} {c once p : Bool} {sig : Option Nat}
    (hi : Inv s) (h : hadd C O tpl css s t l c once p sig = .ok s') :
    Inv s' ∧ s.next ≤ s'.next ∧ s'.aborted = s.aborted := by
  obtain ⟨x', hx, hc⟩ := hadd_ok h
  have hd := xstep_dom C O tpl css s.x x' _ hx
  simp only at hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  rcases hc with ⟨_, rfl⟩ | ⟨_, hk, rfl⟩ | ⟨ha, hk, rfl⟩
  · exact ⟨⟨h1, h2, h3, h4, h5⟩, Nat.le_refl _, rfl⟩
  · refine ⟨⟨?_, h2, h3, h4, h5⟩, Nat.le_refl _, rfl⟩
    simp only; rw [hd, ← h1]
    have : (s.ls.map DL.key).contains (t, l, c) = true := by
      obtain ⟨e, he, hek⟩ := List.any_eq_true.mp hk
      rw [List.contains_iff_mem]
      exact List.mem_map.mpr ⟨e, he, by simpa using hek⟩
    unfold addDom; simp only [this, ↓reduceIte]
  · have hnot : (t, l, c) ∉ s.ls.map DL.key := by
      intro hm
      obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
      have : s.ls.any (·.key == (t, l, c)) = true := List.any_eq_true.mpr ⟨e, he, by simp [hek]⟩
      rw [this] at hk; cases hk
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Nat.le_succ _, rfl⟩
    · simp only; rw [hd, ← h1]
      have : (s.ls.map DL.key).contains (t, l, c) = false := by
        cases hc : (s.ls.map DL.key).contains (t, l, c)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hnot
      unfold addDom; rw [this]; simp [DL.key]
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h2, (by simp), ?_⟩
      intro a ha b hb; simp at hb; subst hb
      intro hab; subst hab; exact hnot (by simpa [DL.key] using ha)
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨h3, (by simp), ?_⟩
      intro a ha b hb; simp at hb; subst hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact Nat.ne_of_lt (h4 e he)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (h4 e he)
      · simp at he; subst he; exact Nat.lt_succ_self _
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h5 e he
      · simp at he; subst he; exact ha

theorem hrem_inv {s s' : PHost V} {t : String} {l : Nat} {c : Bool}
    (hi : Inv s) (h : hrem C O tpl css s t l c = .ok s') :
    Inv s' ∧ s.next ≤ s'.next ∧ s'.aborted = s.aborted := by
  obtain ⟨x', hx, rfl⟩ := hrem_ok h
  have hd := xstep_dom C O tpl css s.x x' _ hx
  simp only at hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hi
  refine ⟨⟨?_, nodup_map_filter _ _ _ h2, nodup_map_filter _ _ _ h3, ?_, ?_⟩, Nat.le_refl _, rfl⟩
  · simp only; rw [hd, ← h1, map_key_filter, List.Nodup.erase_eq_filter h2]
  · intro e he; exact h4 e (List.mem_filter.mp he).1
  · intro e he; exact h5 e (List.mem_filter.mp he).1

theorem dropE_inv {s : PHost V} (u : DL) (hi : Inv s) :
    Inv (dropE s u) ∧ (dropE s u).next = s.next ∧ (dropE s u).aborted = s.aborted := by
  obtain ⟨_, h2, h3, h4, h5⟩ := hi
  refine ⟨⟨rfl, nodup_map_filter _ _ _ h2, nodup_map_filter _ _ _ h3, ?_, ?_⟩, rfl, rfl⟩
  · intro e he; exact h4 e (List.mem_filter.mp he).1
  · intro e he; exact h5 e (List.mem_filter.mp he).1

theorem abortK_inv {s : PHost V} (k : Nat) (hi : Inv s) :
    Inv (abortK s k) ∧ (abortK s k).next = s.next ∧ k ∈ (abortK s k).aborted ∧
      ∀ j ∈ s.aborted, j ∈ (abortK s k).aborted := by
  unfold abortK
  split
  · next hk => exact ⟨hi, rfl, List.contains_iff_mem.mp hk, fun _ h => h⟩
  · obtain ⟨_, h2, h3, h4, h5⟩ := hi
    refine ⟨⟨rfl, nodup_map_filter _ _ _ h2, nodup_map_filter _ _ _ h3, ?_, ?_⟩, rfl,
      List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h⟩
    · intro e he; exact h4 e (List.mem_filter.mp he).1
    · intro e he
      obtain ⟨he, hk⟩ := List.mem_filter.mp he
      have h5e := h5 e he
      cases hs : e.sig with
      | none => rfl
      | some j =>
        rw [hs] at h5e hk
        simp [sigAborted] at h5e ⊢
        refine ⟨?_, h5e⟩
        intro hj; subst hj; simp at hk

/-- What every reachable state keeps along a step (sec-host-addeventlistener step 3, DOM add an
    event listener steps 6 and 7, signal abort): the invariant, identities that only grow, and
    aborted signals that stay aborted. -/
def Mono (s s' : PHost V) : Prop :=
  Inv s' ∧ s.next ≤ s'.next ∧ ∀ j ∈ s.aborted, j ∈ s'.aborted

theorem Mono.trans {s1 s2 s3 : PHost V} (h1 : Mono s1 s2) (h2 : Mono s2 s3) : Mono s1 s3 :=
  ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, fun j hj => h2.2.2 j (h1.2.2 j hj)⟩

theorem Mono.refl {s : PHost V} (h : Inv s) : Mono s s := ⟨h, Nat.le_refl _, fun _ h => h⟩

theorem nstep_mono {s : PHost V} {o : NOp} {r : PHost V × List OEv} (hi : Inv s)
    (h : nstep C O tpl css s o = .ok r) : Mono s r.1 := by
  cases o with
  | add t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨a, b, c⟩ := hadd_inv hi hs
    exact ⟨a, b, by rw [c]; exact fun _ h => h⟩
  | remove t l c =>
    simp only [nstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨a, b, c⟩ := hrem_inv hi hs
    exact ⟨a, b, by rw [c]; exact fun _ h => h⟩

theorem nrun_mono : ∀ (os : List NOp) (s : PHost V) (r : PHost V × List OEv), Inv s →
    nrun C O tpl css s os = .ok r → Mono s r.1
  | [], s, r, hi, h => by
    simp only [nrun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Mono.refl hi
  | o :: os, s, r, hi, h => by
    simp only [nrun] at h
    obtain ⟨p, hp, h2⟩ := bind_ok h
    obtain ⟨q, hq, h3⟩ := bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3
    have m1 := nstep_mono hi hp
    exact m1.trans (nrun_mono os p.1 q m1.1 hq)

theorem invoke_mono (act : Nat → Act) (cn : Bool) :
    ∀ (cl : List DL) (st r : DSt (PHost V)), Inv st.1 →
      invoke (hostOps C O tpl css) act cn cl st = .ok r → Mono st.1 r.1
  | [], st, r, hi, h => by
    simp only [invoke, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Mono.refl hi
  | e :: es, (s, f, inv, tr), r, hi, h => by
    simp only [invoke] at h
    split at h
    · obtain ⟨p, hp, h2⟩ := bind_ok h
      have m0 : Mono s (if e.once then dropE s e else s) := by
        split
        · obtain ⟨a, b, c⟩ := dropE_inv e hi
          exact ⟨a, by rw [b]; exact Nat.le_refl _, by rw [c]; exact fun _ h => h⟩
        · exact Mono.refl hi
      have m1 := m0.trans (nrun_mono _ _ p m0.1 hp)
      split at h2
      · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact m1
      · exact m1.trans (invoke_mono act cn es _ r m1.1 h2)
    · exact invoke_mono act cn es _ r hi h

theorem domEvent_mono (act : Nat → Act) (cn : Bool) (t : String) {s : PHost V}
    {r : DSt (PHost V)} (hi : Inv s) (h : domEvent (hostOps C O tpl css) act cn t s = .ok r) :
    Mono s r.1 := by
  unfold domEvent at h
  obtain ⟨r1, h1, h2⟩ := bind_ok h
  have m1 := invoke_mono act cn _ _ r1 hi h1
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2; exact m1
  · exact m1.trans (invoke_mono act cn _ _ r m1.1 h2)

theorem pstep_mono {s : PHost V} {o : POp V} {r : PHost V × List OEv × PRes} (hi : Inv s)
    (h : pstep C O tpl css s o = .ok r) : Mono s r.1 := by
  cases o with
  | op x =>
    cases x with
    | add t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      obtain ⟨a, b, c⟩ := hadd_inv hi hs
      exact ⟨a, b, by rw [c]; exact fun _ h => h⟩
    | remove t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      obtain ⟨a, b, c⟩ := hrem_inv hi hs
      exact ⟨a, b, by rw [c]; exact fun _ h => h⟩
    | _ =>
      simp only [pstep] at h
      obtain ⟨x', hx, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      have hd := xstep_dom C O tpl css s.x x' _ hx
      simp only at hd
      obtain ⟨h1, h2, h3, h4, h5⟩ := hi
      exact ⟨⟨by simp only; rw [hd, h1], h2, h3, h4, h5⟩, Nat.le_refl _, fun _ h => h⟩
  | addOpts t l c once p sig =>
    simp only [pstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨a, b, c⟩ := hadd_inv hi hs
    exact ⟨a, b, by rw [c]; exact fun _ h => h⟩
  | abort k =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨a, b, _, d⟩ := abortK_inv k hi
    exact ⟨a, by rw [b]; exact Nat.le_refl _, d⟩
  | domFire t cn act =>
    simp only [pstep] at h
    obtain ⟨q, hq, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    exact domEvent_mono act cn t hi hq
  | compFire t =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Mono.refl hi

theorem prun_cons_ok {s : PHost V} {acc : List OEv} {o : POp V} {os : List (POp V)}
    {r : PHost V × List OEv × List PRes} (h : prun C O tpl css s acc (o :: os) = .ok r) :
    ∃ p q, pstep C O tpl css s o = .ok p ∧ prun C O tpl css p.1 (acc ++ p.2.1) os = .ok q ∧
      r = (q.1, q.2.1, p.2.2 :: q.2.2) := by
  simp only [prun] at h
  obtain ⟨p, hp, h2⟩ := bind_ok h
  obtain ⟨q, hq, h3⟩ := bind_ok h2
  simp only [pure, Except.pure, Except.ok.injEq] at h3
  exact ⟨p, q, hp, hq, h3.symm⟩

/-- **The invariant holds in every reachable state** (DOM add an event listener steps 2, 5, 6 and
    7, remove an event listener, inner invoke step 2.5, sec-host-addeventlistener step 3,
    sec-host-removeeventlistener step 1). For every program from a new element, with options,
    aborts, DOM events whose listeners add and remove listeners, and component events, the final
    state satisfies `Inv`, and the identities and aborted signals of the start are kept. -/
theorem prun_mono : ∀ (os : List (POp V)) (s : PHost V) (acc : List OEv)
    (r : PHost V × List OEv × List PRes), Inv s → prun C O tpl css s acc os = .ok r → Mono s r.1
  | [], s, acc, r, hi, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Mono.refl hi
  | o :: os, s, acc, r, hi, h => by
    obtain ⟨p, q, hp, hq, rfl⟩ := prun_cons_ok h
    have m1 := pstep_mono hi hp
    exact m1.trans (prun_mono os p.1 _ q m1.1 hq)

theorem prun_inv (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r) :
    Inv r.1 :=
  (prun_mono os _ [] r (Inv.new cfg st) h).1

end

end SvelteElements.CE.R1920BOpts
