/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: theorems about boundaries in hydration
  (`Pkg16SpecialElements14Client.lean`; sec-svelte-boundary-hydration, sec-hydration-mismatch, async.hydrate.pending).
-/
import SvelteSSR.Pkg16SpecialElements14Client

namespace SvelteSSR.Pkg16SpecialElements14

open SvelteSSR (DNode Str)
open SvelteSSR.Api (Exc hydrateApi)

variable {X V : Type}

/-! ## The calls of `onerror` that are to come -/

/-- The numbers of the reset functions of the boundaries that still have to call `onerror` for a hydrated `failed` snippet. -/
def rs : Inst X V → List Nat
  | .nil | .text .. | .run .. => []
  | .seq a b => rs a ++ rs b
  | .el _ _ c | .grp _ c => rs c
  | .bnd _ st on off => (match st with
      | .onerr _ r => [r]
      | _ => []) ++ (rs on ++ rs off)

/-- Whether `onerror` with the value `f` is a function that is called (sec-boundaryfail step 4). -/
def Host.callable (H : Host X V) (f : V) : Bool := !H.nullish f && (H.call f).isSome

/-- The calls of `onerror` that hydrated `failed` snippets still ask for: the function, the value and the number of the reset function. -/
def asks (H : Host X V) : Inst X V → List (V × V × Nat)
  | .nil | .text .. | .run .. => []
  | .seq a b => asks H a ++ asks H b
  | .el _ _ c | .grp _ c => asks H c
  | .bnd d st on off => (match st with
      | .onerr v r => if H.callable d.b.onerror then [(d.b.onerror, v, r)] else []
      | _ => []) ++ (asks H on ++ asks H off)

/-- The calls of `onerror` in a log that got the reset function number `r`. -/
def calls (r : Nat) (l : List (Ev V)) : List (Ev V) := l.filter fun e => match e with
  | .onerror _ _ r' => r' == r
  | _ => false

theorem calls_append (r : Nat) (a b : List (Ev V)) : calls r (a ++ b) = calls r a ++ calls r b := List.filter_append ..

theorem calls_says (r : Nat) (l : List String) : calls r (says l : List (Ev V)) = [] := by
  simp [calls, says]

@[simp] theorem calls_nil (r : Nat) : calls r ([] : List (Ev V)) = [] := rfl

@[simp] theorem calls_transform (r : Nat) (e : V) (l : List (Ev V)) : calls r (.transform e :: l) = calls r l := rfl

theorem asks_rs (H : Host X V) {i : Inst X V} {f v : V} {r : Nat} (h : (f, v, r) ∈ asks H i) : r ∈ rs i := by
  induction i with
  | nil | text | run => simp [asks] at h
  | seq a b iha ihb => simp only [asks, rs, List.mem_append] at h ⊢; exact h.imp iha ihb
  | el _ _ c ih | grp _ c ih => exact ih h
  | bnd d st on off ih1 ih2 =>
    simp only [asks, rs, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) (·.imp ih1 ih2)
    cases st <;> simp at h ⊢
    exact h.2.2.2

/-- Numbers between two bounds, each once. -/
def Fresh (lo hi : Nat) (l : List Nat) : Prop := l.Nodup ∧ ∀ r ∈ l, lo ≤ r ∧ r < hi

theorem Fresh.nil {lo hi : Nat} : Fresh lo hi [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Fresh.app {a b c : Nat} {l l' : List Nat} (h : Fresh a b l) (h' : Fresh b c l') (ab : a ≤ b) (bc : b ≤ c) : Fresh a c (l ++ l') := by
  refine ⟨List.nodup_append.2 ⟨h.1, h'.1, fun x hx y hy e => ?_⟩, fun r m => ?_⟩
  · have := h.2 x hx; have := h'.2 y hy; omega
  · rcases List.mem_append.1 m with m | m
    · have := h.2 r m; omega
    · have := h'.2 r m; omega

/-! ## Creating asks for nothing -/

/-- What creating does: it calls no `onerror`, numbers go up, and no boundary of the instance has a hydrated `failed` snippet. -/
structure Quiet (n : Nat) (m : Mk X V) : Prop where
  le : n ≤ m.2.1
  log : ∀ r, calls r m.1 = []
  rs : ∀ i, m.2.2 = .ok i → rs i = []

theorem takes_ok {H : Host X V} {d : Bnd X V} {e : V} {i : Inst X V} (h : takes H d e = .ok i) : H.able d.b = true ∧ i = .bnd d (.fail e) .nil .nil := by
  unfold takes at h; split at h <;> simp_all

theorem takes_error {H : Host X V} {d : Bnd X V} {e e' : V} (h : takes H d e = .error e') : H.able d.b = false ∧ e' = e := by
  unfold takes at h; split at h <;> simp_all

theorem callP_quiet (H : Host X V) (pv : PVal V) (f : Nat → Nat → Mk X V) (n : Nat) (h : ∀ i, Quiet n (f i n)) : Quiet n (callP H pv f n) := by
  cases pv
  · exact ⟨Nat.le_refl _, fun _ => rfl, fun i h => by cases h; rfl⟩
  · exact h _
  · exact ⟨Nat.le_refl _, fun _ => rfl, fun i h => by cases h⟩

theorem mk_quiet (H : Host X V) (t : C X V) (ρ : Nat → V) (n : Nat) : Quiet n (mk H t ρ n) := by
  induction t generalizing ρ n with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl, fun i h => by cases h; rfl⟩
  | text s => exact ⟨Nat.le_refl _, fun _ => rfl, fun i h => by cases h; rfl⟩
  | seq a b iha ihb =>
    have ha := iha ρ n
    unfold mk
    rcases ea : mk H a ρ n with ⟨l, n1, e | i⟩ <;> rw [ea] at ha
    · exact ⟨ha.le, ha.log, fun _ h => by cases h⟩
    · have hb := ihb ρ n1
      dsimp only
      rcases eb : mk H b ρ n1 with ⟨l', n2, e | i'⟩ <;> rw [eb] at hb
      · exact ⟨Nat.le_trans ha.le hb.le, fun r => by rw [calls_append, ha.log, hb.log]; rfl, fun _ h => by cases h⟩
      · refine ⟨Nat.le_trans ha.le hb.le, fun r => by rw [calls_append, ha.log, hb.log]; rfl, fun j h => ?_⟩
        cases h
        simp [rs, ha.rs i rfl, hb.rs i' rfl]
  | expr aw x =>
    cases aw
    · unfold mk
      rcases H.eval x ρ with ⟨l, e | v⟩
      · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ h => by cases h⟩
      · dsimp only
        cases H.text v
        · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ h => by cases h⟩
        · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ h => by cases h; rfl⟩
    · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ h => by cases h; rfl⟩
  | ifb x c a ihc iha =>
    unfold mk
    rcases H.eval x ρ with ⟨l, e | v⟩
    · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ h => by cases h⟩
    · have key : ∀ (m : Mk X V) (o : Str), Quiet n m → Quiet n (says l ++ m.1, m.2.1, m.2.2.map (.grp o)) := by
        intro m o q
        refine ⟨q.le, fun r => by rw [calls_append, calls_says, q.log]; rfl, fun i h => ?_⟩
        rcases m with ⟨l', n', e | j⟩
        · cases h
        · cases h; exact q.rs j rfl
      dsimp only
      split
      · exact key _ _ (ihc ρ n)
      · exact key _ _ (iha ρ n)
  | el tag cs ih =>
    have q := ih ρ n
    unfold mk
    refine ⟨q.le, q.log, fun i h => ?_⟩
    rcases em : mk H cs ρ n with ⟨l', n', e | j⟩ <;> rw [em] at h q
    · cases h
    · cases h; exact q.rs j rfl
  | bnd b snips cs ihs ih =>
    have q := ih ρ n
    have tk : ∀ (e : V) (l : List (Ev V)) (n' : Nat), n ≤ n' → (∀ r, calls r l = []) → Quiet n (l, n', takes H ⟨b, snips, cs, ρ⟩ e) := by
      intro e l n' hn hl
      exact ⟨hn, hl, fun i h => by obtain ⟨-, rfl⟩ := takes_ok h; rfl⟩
    unfold mk
    rcases em : mk H cs ρ n with ⟨l, n1, e | c⟩ <;> rw [em] at q
    · exact tk _ _ _ q.le q.log
    · have hc := q.rs c rfl
      dsimp only
      have main : Quiet n (l, n1, .ok (.bnd ⟨b, snips, cs, ρ⟩ .main c .nil)) := ⟨q.le, q.log, fun i h => by cases h; simp [rs, hc]⟩
      split
      · exact main
      · exact main
      · rename_i pv _ _
        have qs := callP_quiet H (H.prop b.pending) (fun i => mk H (snips i) ρ) n1 fun i => ihs i ρ n1
        split <;> rename_i es <;> rw [es] at qs
        · exact tk _ _ _ (Nat.le_trans q.le qs.le) fun r => by rw [calls_append, q.log, qs.log]; rfl
        · refine ⟨Nat.le_trans q.le qs.le, fun r => by rw [calls_append, q.log, qs.log]; rfl, fun i h => ?_⟩
          cases h
          simp [rs, hc, qs.rs _ rfl]

/-! ## Hydrating asks, and calls nothing -/

/-- What hydrating does: it calls no `onerror`, and the reset functions of the hydrated `failed` snippets are different new ones. -/
structure Hushed (n : Nat) (c : Cl X V) : Prop where
  le : n ≤ c.2.1
  log : ∀ r, calls r c.1 = []
  rs : ∀ i Y, c.2.2 = .ok i Y → Fresh n c.2.1 (rs i)

theorem close_ok {f : Inst X V → Inst X V} {c : Claim X V} {i : Inst X V} {Y : List (DNode Unit)} (h : c.close f = .ok i Y) :
    ∃ j, c = .ok j (.comment mE :: Y) ∧ i = f j := by
  unfold Claim.close at h
  split at h
  · split at h
    · rename_i hm; cases h; exact ⟨_, by rw [hm], rfl⟩
    · cases h
  all_goals cases h

theorem claimText_ok {mkI : Bool → Inst X V} {em : Bool} {Y Y' : List (DNode Unit)} {i : Inst X V} (h : claimText mkI em Y = .ok i Y') :
    i = mkI true ∨ (em = true ∧ i = mkI false ∧ Y' = Y ∧ ∀ s Z, Y ≠ .text s :: Z) := by
  unfold claimText at h
  split at h
  · cases h; exact .inl rfl
  · rename_i hn
    split at h
    · rename_i he; cases h; exact .inr ⟨he, rfl, rfl, fun s Z e => hn _ _ e⟩
    · cases h

theorem claimTakes_ok {H : Host X V} {d : Bnd X V} {Y Y' : List (DNode Unit)} {c : Claim X V} {i : Inst X V} (h : claimTakes H d Y c = .ok i Y') :
    c = .ok i Y' ∨ ∃ e, c = .thr e ∧ H.able d.b = true ∧ i = .bnd d (.fail e) .nil .nil := by
  cases c with
  | ok j Z => exact .inl h
  | mis => cases h
  | thr e =>
    right
    simp only [claimTakes] at h
    split at h
    · rename_i j _ ht _; cases h; obtain ⟨a, rfl⟩ := takes_ok ht; exact ⟨e, rfl, a, rfl⟩
    all_goals cases h

theorem claim_el_cases (H : Host X V) (tag : Str) (cs : C X V) (ρ : Nat → V) (Y : List (DNode Unit)) (n : Nat) :
    (∃ ns t' at' ls Z Y1, Y = .element ns t' at' ls Z :: Y1) ∨ claim H (.el tag cs) ρ Y n = ([], n, .mis) := by
  rcases Y with _ | ⟨y, Y⟩
  · right; simp [claim]
  · cases y with
    | element ns t' at' ls Z => exact .inl ⟨ns, t', at', ls, Z, Y, rfl⟩
    | _ => right; simp [claim]

theorem claim_bnd_cases (H : Host X V) (b : CProps V) (snips : Nat → C X V) (cs : C X V) (ρ : Nat → V) (Y : List (DNode Unit)) (n : Nat) :
    (∃ m Y1, Y = .comment m :: Y1) ∨ claim H (.bnd b snips cs) ρ Y n = ([], n, .mis) := by
  rcases Y with _ | ⟨y, Y⟩
  · right; simp [claim]
  · cases y with
    | comment m => exact .inl ⟨m, Y, rfl⟩
    | _ => right; simp [claim]

theorem claim_hushed (H : Host X V) (t : C X V) (ρ : Nat → V) (Y : List (DNode Unit)) (n : Nat) : Hushed n (claim H t ρ Y n) := by
  have txt : ∀ (l : List (Ev V)) (mkI : Bool → Inst X V) (em : Bool) (Y : List (DNode Unit)) (n : Nat), (∀ r, calls r l = []) → (∀ b, rs (mkI b) = []) →
      Hushed n (l, n, claimText mkI em Y) := by
    intro l mkI em Y n hl hm
    refine ⟨Nat.le_refl _, hl, fun i Y' h => ?_⟩
    have : rs i = [] := by rcases claimText_ok h with rfl | ⟨-, rfl, -⟩ <;> exact hm _
    rw [this]; exact .nil
  induction t generalizing ρ Y n with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl, fun i _ h => by cases h; exact .nil⟩
  | text s => exact txt _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  | seq a b iha ihb =>
    have ha := iha ρ Y n
    unfold claim
    rcases ea : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [ea] at ha
    cases r with
    | mis => exact ⟨ha.le, ha.log, fun _ _ h => by cases h⟩
    | thr e => exact ⟨ha.le, ha.log, fun _ _ h => by cases h⟩
    | ok i Y1 =>
      have hb := ihb ρ Y1 n1
      dsimp only
      rcases eb : claim H b ρ Y1 n1 with ⟨l', n2, r⟩
      rw [eb] at hb
      have hl : ∀ r, calls r (l ++ l') = [] := fun r => by rw [calls_append, ha.log, hb.log]; rfl
      cases r with
      | mis => exact ⟨Nat.le_trans ha.le hb.le, hl, fun _ _ h => by cases h⟩
      | thr e => exact ⟨Nat.le_trans ha.le hb.le, hl, fun _ _ h => by cases h⟩
      | ok i' Y2 => exact ⟨Nat.le_trans ha.le hb.le, hl, fun _ _ h => by cases h; exact (ha.rs i Y1 rfl).app (hb.rs i' Y2 rfl) ha.le hb.le⟩
  | expr aw x =>
    cases aw
    · unfold claim
      rcases H.eval x ρ with ⟨l, e | v⟩
      · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
      · dsimp only
        cases H.text v
        · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
        · exact txt _ _ _ _ _ (fun _ => calls_says ..) (fun _ => rfl)
    · exact txt _ _ _ _ _ (fun _ => calls_says ..) (fun _ => rfl)
  | ifb x c a ihc iha =>
    unfold claim
    rcases H.eval x ρ with ⟨l, e | v⟩
    · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
    · have key : ∀ (m : Cl X V) (o : Str), Hushed n m → Hushed n (says l ++ m.1, m.2.1, m.2.2.close (.grp o)) := by
        intro m o q
        refine ⟨q.le, fun r => by rw [calls_append, calls_says, q.log]; rfl, fun i Y' h => ?_⟩
        obtain ⟨j, hj, rfl⟩ := close_ok h
        exact q.rs j _ hj
      dsimp only
      split
      · split <;> split
        · exact key _ _ (ihc ..)
        · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
        · exact key _ _ (iha ..)
        · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
      · exact ⟨Nat.le_refl _, fun _ => calls_says .., fun _ _ h => by cases h⟩
  | el tag cs ih =>
    rcases claim_el_cases H tag cs ρ Y n with ⟨ns, t', at', ls, Z, Y1, rfl⟩ | h
    · simp only [claim]
      split
      · have q := ih ρ Z n
        refine ⟨q.le, q.log, fun i Y' h => ?_⟩
        dsimp only at h
        split at h
        · rename_i j hj; cases h; exact q.rs j _ hj
        · cases h
        · rename_i hn; exact absurd h (by intro h; cases hq : (claim H cs ρ Z n).2.2 <;> simp_all)
      · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩
    · rw [h]; exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩
  | bnd b snips cs ihs ih =>
    have tk : ∀ (m : Cl X V) (st : St V) (Y : List (DNode Unit)), Hushed n m → (∀ v r, st ≠ .onerr v r) →
        Hushed n (m.1, m.2.1, claimTakes H ⟨b, snips, cs, ρ⟩ Y (m.2.2.close (.bnd ⟨b, snips, cs, ρ⟩ st · .nil))) := by
      intro m st Y q hs
      refine ⟨q.le, q.log, fun i Y' h => ?_⟩
      rcases claimTakes_ok h with h | ⟨e, -, -, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := close_ok h
        have := q.rs j _ hj
        cases st <;> simp_all [rs]
      · exact .nil
    have qp : ∀ (pv : PVal V) (f : Nat → Cl X V) (n : Nat), (∀ i, Hushed n (f i)) → Hushed n (claimP H pv f n) := by
      intro pv f n hf
      cases pv
      · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩
      · exact hf _
      · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩
    rcases claim_bnd_cases H b snips cs ρ Y n with ⟨m, Y1, rfl⟩ | h
    · simp only [claim]
      split
      · exact tk _ _ _ (ih ..) (fun _ _ h => by cases h)
      · split
        · exact tk _ _ _ (qp _ _ _ fun i => ihs i ..) (fun _ _ h => by cases h)
        · split
          · exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩
          · rename_i v _
            have q := qp (H.prop b.failed) (fun i => claim H (snips i) (H.failedEnv b ρ v n) Y1 (n + 1)) (n + 1) fun i => ihs i ..
            refine ⟨Nat.le_trans (Nat.le_succ n) q.le, q.log, fun i Y' h => ?_⟩
            obtain ⟨j, hj, rfl⟩ := close_ok h
            have f := q.rs j _ hj
            have le := q.le
            have one : Fresh n (n + 1) [n] := ⟨by simp, fun r h => by simp at h; omega⟩
            simpa [rs] using one.app f (Nat.le_succ n) q.le
    · rw [h]; exact ⟨Nat.le_refl _, fun _ => rfl, fun _ _ h => by cases h⟩

/-! ## A round of tasks -/

/-- For the reset function number `r`: `onerror` is not called with it, or it is called once, as `A` asks, and will not be again. -/
def Per (A : List (V × V × Nat)) (r : Nat) (l : List (Ev V)) (out : List Nat) : Prop :=
  calls r l = [] ∨ ∃ f v, (f, v, r) ∈ A ∧ calls r l = [.onerror f v r] ∧ r ∉ out

/-- The condition under which `round` stops. -/
theorem bust {a : Bool} {l : List V} (h1 : a = true) (h2 : l ≠ []) : (a && !l.isEmpty) = true := by
  subst h1; cases l <;> simp_all

/-- What a round does to the calls of `onerror` that are to come. -/
structure Turn (H : Host X V) (able : Bool) (i : Inst X V) (n : Nat) (R : Rd X V) : Prop where
  le : n ≤ R.n
  sub : (rs R.inst).Sublist (rs i)
  per : ∀ r, r < n → Per (asks H i) r R.log (rs R.inst)
  done : rs R.inst = [] ∨ (able = true ∧ R.exc ≠ [])

theorem Per.quiet {A : List (V × V × Nat)} {r : Nat} {l : List (Ev V)} {o : List Nat} (h : calls r l = []) : Per A r l o := .inl h

/-- Two parts, whose numbers are different. -/
theorem Per.app {A B : List (V × V × Nat)} {r : Nat} {l l' : List (Ev V)} {a b o o' : List Nat} (h : Per A r l o) (h' : Per B r l' o')
    (ha : ∀ f v r, (f, v, r) ∈ A → r ∈ a) (hb : ∀ f v r, (f, v, r) ∈ B → r ∈ b) (nd : (a ++ b).Nodup) (oa : ∀ r ∈ o, r ∈ a) (ob : ∀ r ∈ o', r ∈ b) :
    Per (A ++ B) r (l ++ l') (o ++ o') := by
  have dj := (List.nodup_append.1 nd).2.2
  rcases h with h | ⟨f, v, m, h, no⟩ <;> rcases h' with h' | ⟨f', v', m', h', no'⟩
  · left; rw [calls_append, h, h']; rfl
  · right
    refine ⟨f', v', List.mem_append.2 (.inr m'), by rw [calls_append, h, h']; rfl, fun q => ?_⟩
    rcases List.mem_append.1 q with q | q
    · exact dj _ (oa _ q) _ (hb _ _ _ m') rfl
    · exact no' q
  · right
    refine ⟨f, v, List.mem_append.2 (.inl m), by rw [calls_append, h, h']; rfl, fun q => ?_⟩
    rcases List.mem_append.1 q with q | q
    · exact no q
    · exact dj _ (ha _ _ _ m) _ (ob _ q) rfl
  · exact absurd rfl (dj _ (ha _ _ _ m) _ (hb _ _ _ m'))

theorem Per.mono {A : List (V × V × Nat)} {r : Nat} {l : List (Ev V)} {o o' : List Nat} (h : Per A r l o) (s : ∀ r ∈ o', r ∈ o) : Per A r l o' :=
  h.imp id fun ⟨f, v, m, e, no⟩ => ⟨f, v, m, e, fun q => no (s _ q)⟩

theorem Turn.same {H : Host X V} {able : Bool} {i j : Inst X V} {n : Nat} {l : List (Ev V)} (le : (rs j).Sublist (rs i)) (hi : rs j = [])
    {n' : Nat} (hn : n ≤ n') {ex : List V} (hl : ∀ r, r < n → calls r l = []) : Turn H able i n ⟨l, n', j, ex⟩ :=
  ⟨hn, le, fun r h => .inl (hl r h), .inl hi⟩

theorem callOnerror_calls (H : Host X V) (f v : V) (r r' : Nat) :
    calls r' (callOnerror H f v r).1 = if r' = r ∧ H.callable f = true then [.onerror f v r] else [] := by
  unfold callOnerror Host.callable
  cases H.nullish f
  · cases H.call f with
    | none => simp
    | some g =>
      by_cases h : r = r'
      · subst h; simpa [calls] using calls_says r (V := V) _
      · have h' : ¬ r' = r := fun e => h e.symm
        simpa [calls, h, h'] using calls_says r' (V := V) _
  · simp

theorem handle_turn (H : Host X V) (tf : V → Except V V) (d : Bnd X V) (e : V) (n : Nat) :
    n ≤ (handle H tf d e n).n ∧ (∀ r, r < n → calls r (handle H tf d e n).log = []) ∧ rs (handle H tf d e n).inst = [] := by
  unfold handle
  split
  · exact ⟨Nat.le_succ n, fun _ _ => rfl, rfl⟩
  · rename_i v _
    have hc : ∀ r, r < n → calls r (callOnerror H d.b.onerror v n).1 = [] := fun r h => by
      rw [callOnerror_calls, ite_eq_right (by omega)]
    split <;> rename_i eo <;> rw [eo] at hc
    · exact ⟨Nat.le_succ n, hc, rfl⟩
    · have q := callP_quiet H (H.prop d.b.failed) (fun i => mk H (d.snips i) (H.failedEnv d.b d.ρ v n)) (n + 1) fun i => mk_quiet ..
      split <;> rename_i em <;> rw [em] at q
      · refine ⟨Nat.le_trans (Nat.le_succ n) q.le, fun r h => ?_, by simp [rs, q.rs _ rfl]⟩
        dsimp only
        rw [List.cons_append, calls_transform, calls_append, hc r h, q.log]; rfl
      · refine ⟨Nat.le_trans (Nat.le_succ n) q.le, fun r h => ?_, rfl⟩
        dsimp only
        rw [List.cons_append, calls_transform, calls_append, hc r h, q.log]; rfl

theorem own_turn {H : Host X V} {able : Bool} {d : Bnd X V} {on : Inst X V} {n : Nat} {R : Rd X V} (t : Turn H (able || H.able d.b) on n R)
    (f : Inst X V → Inst X V) (hf : ∀ j, rs (f j) = rs j) : Turn H able on n (own H d R f) := by
  unfold own
  split
  · refine ⟨t.le, List.nil_sublist _, fun r h => (t.per r h).mono fun _ m => (by cases m), .inl rfl⟩
  · rename_i hn
    refine ⟨t.le, by rw [hf]; exact t.sub, fun r h => by rw [hf]; exact t.per r h, ?_⟩
    rw [hf]
    refine t.done.imp id fun ⟨ha, he⟩ => ⟨?_, he⟩
    cases hd : H.able d.b
    · simpa [hd] using ha
    · cases hx : R.exc with
      | nil => exact absurd hx he
      | cons e es => exact absurd hd (hn e es hx)

theorem round_turn (H : Host X V) (tf : V → Except V V) (i : Inst X V) (able : Bool) (n : Nat) (nd : (rs i).Nodup) (lt : ∀ r ∈ rs i, r < n) :
    Turn H able i n (round H tf able i n) := by
  have AR : ∀ (i : Inst X V) f v r, (f, v, r) ∈ asks H i → r ∈ rs i := fun i f v r h => asks_rs H h
  induction i generalizing able n with
  | nil | text | run => exact .same (List.Sublist.refl _) rfl (Nat.le_refl _) fun _ _ => rfl
  | el o t c ih => exact ⟨(ih able n nd lt).le, (ih able n nd lt).sub, (ih able n nd lt).per, (ih able n nd lt).done⟩
  | grp o c ih => exact ⟨(ih able n nd lt).le, (ih able n nd lt).sub, (ih able n nd lt).per, (ih able n nd lt).done⟩
  | seq a b iha ihb =>
    simp only [rs] at nd lt
    have ndA := (List.nodup_append.1 nd).1
    have ndB := (List.nodup_append.1 nd).2.1
    have ta := iha able n ndA fun r h => lt r (List.mem_append.2 (.inl h))
    have tb := ihb able (round H tf able a n).n ndB fun r h => Nat.lt_of_lt_of_le (lt r (List.mem_append.2 (.inr h))) ta.le
    simp only [round]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      refine ⟨ta.le, List.Sublist.append ta.sub (List.Sublist.refl _), fun r hr => ?_, .inr h⟩
      have := (ta.per r hr).app (B := asks H b) (l' := []) (o' := rs b) (.inl rfl) (AR a) (AR b) nd (fun r h => ta.sub.subset h) (fun _ h => h)
      rwa [List.append_nil] at this
    · rename_i h
      refine ⟨Nat.le_trans ta.le tb.le, List.Sublist.append ta.sub tb.sub, fun r hr => ?_, ?_⟩
      · exact (ta.per r hr).app (tb.per r (Nat.lt_of_lt_of_le hr ta.le)) (AR a) (AR b) nd (fun r h => ta.sub.subset h) (fun r h => tb.sub.subset h)
      · have ha : rs (round H tf able a n).inst = [] := ta.done.elim id fun ⟨h1, h2⟩ => absurd (bust h1 h2) h
        rcases tb.done with hb | ⟨h1, h2⟩
        · left; simp only [rs, ha, hb, List.append_nil]
        · exact .inr ⟨h1, by simp [h2]⟩
  | bnd d st on off ih1 ih2 =>
    simp only [rs] at nd lt
    have ndR := (List.nodup_append.1 nd).2.1
    have nd1 := (List.nodup_append.1 ndR).1
    have nd2 := (List.nodup_append.1 ndR).2.1
    have lt1 : ∀ r ∈ rs on, r < n := fun r h => lt r (by simp [h])
    have lt2 : ∀ r ∈ rs off, r < n := fun r h => lt r (by simp [h])
    -- what is asked for by the part that is shown is asked for by the whole
    have up : ∀ (st' : St V) (R : Rd X V), Turn H able on n R → (∀ v r, st ≠ .onerr v r) → Turn H able (.bnd d st on off) n R := by
      intro st' R t hs
      refine ⟨t.le, ?_, fun r hr => ?_, t.done⟩
      · simp only [rs]
        exact t.sub.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
      · refine (t.per r hr).imp id fun ⟨f, v, m, h⟩ => ⟨f, v, ?_, h⟩
        simp only [asks, List.mem_append]; exact .inr (.inl m)
    cases st with
    | main =>
      simp only [round]
      exact up .main _ (own_turn (ih1 _ n nd1 lt1) _ fun j => by simp [rs]) (fun _ _ h => by cases h)
    | failed r0 =>
      simp only [round]
      exact up .main _ (own_turn (ih1 _ n nd1 lt1) _ fun j => by simp [rs]) (fun _ _ h => by cases h)
    | fail e =>
      simp only [round]
      obtain ⟨h1, h2, h3⟩ := handle_turn H tf d e n
      exact ⟨h1, by rw [h3]; exact List.nil_sublist _, fun r hr => .inl (h2 r hr), .inl h3⟩
    | load =>
      have t := ih1 able n nd1 lt1
      have q := mk_quiet H d.cs d.ρ (round H tf able on n).n
      have key : ∀ (l : List (Ev V)) (n1 : Nat) (j : Inst X V) (ex : List V), (round H tf able on n).n ≤ n1 → (∀ r, calls r l = []) →
          (rs j).Sublist (rs (round H tf able on n).inst) → (rs j = [] ∨ (able = true ∧ ex ≠ [])) →
          Turn H able on n ⟨(round H tf able on n).log ++ l, n1, j, ex⟩ := by
        intro l n1 j ex h1 h2 h3 h4
        refine ⟨Nat.le_trans t.le h1, h3.trans t.sub, fun r hr => ?_, h4⟩
        have p := (t.per r hr).mono fun r h => h3.subset h
        unfold Per at p ⊢
        simpa only [calls_append, h2, List.append_nil] using p
      simp only [round]
      refine up .main _ ?_ (fun _ _ h => by cases h)
      split
      · exact ⟨t.le, by simpa [rs] using t.sub, by simpa [rs] using t.per, by simpa [rs] using t.done⟩
      · rename_i hx
        have hr : rs (round H tf able on n).inst = [] := t.done.elim id fun ⟨h1, h2⟩ => absurd (bust h1 h2) hx
        split <;> rename_i em <;> rw [em] at q
        · split
          · rename_i ht
            obtain ⟨-, rfl⟩ := takes_ok ht
            exact key _ _ _ _ q.le q.log (List.nil_sublist _) (.inl rfl)
          · exact key _ _ _ _ (Nat.le_succ_of_le q.le) q.log (by simp [rs]) (.inl (by simp [rs, hr]))
        · have hc := q.rs _ rfl
          refine key _ _ _ _ q.le q.log ?_ (.inl ?_) <;> split <;> simp [rs, hc, hr]
    | onerr v r0 =>
      have t := own_turn (ih1 (able || H.able d.b) n nd1 lt1) (.bnd d (.failed r0) · .nil) fun j => by simp [rs]
      have hc := callOnerror_calls H d.b.onerror v r0
      -- the call of this boundary, then the rest
      have key : ∀ (l : List (Ev V)) (r : Nat) (o : List Nat), (∀ r ∈ o, r ∈ rs on) → Per (asks H on) r l o →
          Per (asks H (.bnd d (.onerr v r0) on off)) r ((callOnerror H d.b.onerror v r0).1 ++ l) o := by
        intro l r o ho hp
        have h0 : Per (if H.callable d.b.onerror then [(d.b.onerror, v, r0)] else []) r (callOnerror H d.b.onerror v r0).1 [] := by
          unfold Per
          rw [hc]
          by_cases h : r = r0 ∧ H.callable d.b.onerror = true
          · right; obtain ⟨rfl, h⟩ := h; exact ⟨d.b.onerror, v, by simp [h], by simp [h], by simp⟩
          · left; rw [ite_eq_right h]
        have hp' : Per (asks H on ++ asks H off) r l o := hp.imp id fun ⟨f, v, m, h⟩ => ⟨f, v, List.mem_append.2 (.inl m), h⟩
        have := h0.app hp' (a := [r0]) (b := rs on ++ rs off) (fun f v r h => by split at h <;> simp_all) (fun f v r h => by
          rcases List.mem_append.1 h with h | h
          · simp [AR _ _ _ _ h]
          · simp [AR _ _ _ _ h]) nd (by simp) (fun r h => by simp [ho r h])
        simpa [asks] using this
      have sub1 : ∀ {l : List Nat}, l.Sublist (rs on) → l.Sublist (rs (.bnd d (.onerr v r0) on off)) := fun h => by
        simp only [rs]; exact h.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
      rcases ec : callOnerror H d.b.onerror v r0 with ⟨l, o⟩
      rw [ec] at key
      simp only [round, ec]
      split
      · rename_i heq
        cases heq
        refine ⟨Nat.le_refl _, by simp [rs], fun r hr => ?_, .inr ⟨rfl, by simp⟩⟩
        simpa [rs] using key [] r (rs on) (fun _ h => h) (.inl rfl)
      · rename_i heq _
        cases heq
        refine ⟨t.le, sub1 t.sub, fun r hr => key _ r _ (fun r h => t.sub.subset h) (t.per r hr), t.done.imp id fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩⟩
    | apart =>
      have t := ih2 (able || H.able d.b) n nd2 lt2
      simp only [List.nil_append] at nd
      have sub2 : ∀ {l : List Nat}, l.Sublist (rs off) → l.Sublist (rs (.bnd d .apart on off)) := fun h => by
        simp only [rs, List.nil_append]; exact h.trans (List.sublist_append_right _ _)
      have per2 : ∀ {r : Nat} {l : List (Ev V)} {o : List Nat}, Per (asks H off) r l o → Per (asks H (.bnd d .apart on off)) r l o := fun h =>
        h.imp id fun ⟨f, v, m, h⟩ => ⟨f, v, by simp [asks, m], h⟩
      simp only [round]
      split
      · exact ⟨t.le, List.nil_sublist _, fun r hr => (per2 (t.per r hr)).mono fun _ m => (by cases m), .inl rfl⟩
      · rename_i hn
        have dj := (List.nodup_append.1 nd).2.2
        have nd' : (rs off ++ rs on).Nodup := List.nodup_append.2 ⟨nd2, nd1, fun a ha b hb e => dj b hb a ha e.symm⟩
        have perS : ∀ {r : Nat} {l l' : List (Ev V)} {o o' : List Nat}, Per (asks H off) r l o → Per (asks H on) r l' o' → (∀ r ∈ o, r ∈ rs off) → (∀ r ∈ o', r ∈ rs on) →
            Per (asks H (.bnd d .apart on off)) r (l ++ l') (o' ++ o) := fun h h' s s' =>
          ((h.app h' (AR off) (AR on) nd' s s').mono fun r h => by simpa [or_comm] using h).imp id fun ⟨f, v, m, h⟩ => ⟨f, v, by simpa [asks, or_comm] using m, h⟩
        split
        · rename_i hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
          refine ⟨t.le, ?_, fun r hr => ?_, .inr hx⟩
          · simp only [rs, List.nil_append]; exact List.Sublist.append (List.Sublist.refl _) t.sub
          · have := perS (t.per r hr) (l' := []) (o' := rs on) (.inl rfl) (fun r h => t.sub.subset h) (fun _ h => h)
            simpa [rs] using this
        · rename_i hx
          have hr : rs (round H tf (able || H.able d.b) off n).inst = [] := t.done.elim id fun ⟨h1, h2⟩ => by
            cases ha : able
            · cases hd : H.able d.b
              · simp [ha, hd] at h1
              · cases he : (round H tf (able || H.able d.b) off n).exc with
                | nil => exact absurd he h2
                | cons e es => exact absurd hd (hn e es he)
            · exact absurd (bust ha h2) hx
          split
          · have t1 := ih1 able (round H tf (able || H.able d.b) off n).n nd1 fun r h => Nat.lt_of_lt_of_le (lt1 r h) t.le
            refine ⟨Nat.le_trans t.le t1.le, ?_, fun r hr => ?_, ?_⟩
            · simp only [rs, List.nil_append]; exact List.Sublist.append t1.sub t.sub
            · have := perS (t.per r hr) (t1.per r (Nat.lt_of_lt_of_le hr t.le)) (fun r h => t.sub.subset h) (fun r h => t1.sub.subset h)
              simpa [rs] using this
            · rcases t1.done with h | ⟨h1, h2⟩
              · left; simp [rs, h, hr]
              · exact .inr ⟨h1, by simp [h2]⟩
          · exact ⟨t.le, by simpa [rs] using sub2 t.sub, fun r hr => by simpa [rs] using per2 (t.per r hr), .inl (by simp [rs, hr])⟩

/-! ## When the call is made -/

/-- No task of the instance throws: neither an `onerror` that is to be called, nor the creation of the content of a hydrated `pending` snippet; and no
    boundary has an exception to handle. -/
def Calm (H : Host X V) : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Calm H a ∧ Calm H b
  | .el _ _ c | .grp _ c => Calm H c
  | .bnd d st on off => (match st with
      | .onerr v r => (callOnerror H d.b.onerror v r).2 = none
      | .load => ∀ n, ∃ c, (mk H d.cs d.ρ n).2.2 = .ok c
      | .fail _ => False
      | _ => True) ∧ Calm H on ∧ Calm H off

/-- No boundary that is able to handle errors has the boundary with the reset function number `r` in it, except when nothing in it throws: then
    nothing destroys that boundary before its `onerror` is called. -/
def Safe (H : Host X V) (r : Nat) : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Safe H r a ∧ Safe H r b
  | .el _ _ c | .grp _ c => Safe H r c
  | .bnd d _ on off => (H.able d.b = true → r ∈ rs on ++ rs off → Calm H on ∧ Calm H off) ∧ Safe H r on ∧ Safe H r off

/-- Hydrated `failed` snippets are only in what a boundary has a task for: not in content that is apart behind a hydrated snippet, nor in a `pending`
    snippet in front of content that is apart; and no boundary has made its call. Every instance that hydration gives is so (`claim_tidy`). -/
def Tidy : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Tidy a ∧ Tidy b
  | .el _ _ c | .grp _ c => Tidy c
  | .bnd _ st on off => (match st with
      | .apart => rs on = []
      | .fail _ => rs on = [] ∧ rs off = []
      | .failed _ => False
      | _ => rs off = []) ∧ Tidy on ∧ Tidy off

theorem own_nil {H : Host X V} {d : Bnd X V} {R : Rd X V} {f : Inst X V → Inst X V} (h : R.exc = []) : (own H d R f).exc = [] := by
  unfold own; rw [h]

theorem own_log (H : Host X V) (d : Bnd X V) (R : Rd X V) (f : Inst X V → Inst X V) : (own H d R f).log = R.log := by
  unfold own; split <;> rfl

theorem calm_round (H : Host X V) (tf : V → Except V V) (i : Inst X V) (able : Bool) (n : Nat) (h : Calm H i) : (round H tf able i n).exc = [] := by
  induction i generalizing able n with
  | nil | text | run => rfl
  | el _ _ _ ih | grp _ _ ih => exact ih able n h
  | seq a b iha ihb =>
    have ha := iha able n h.1
    simp only [round, ha, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ihb able _ h.2, List.append_nil]
  | bnd d st on off ih1 ih2 =>
    obtain ⟨hs, h1, h2⟩ := h
    cases st with
    | main | failed => exact own_nil (ih1 _ n h1)
    | fail e => exact hs.elim
    | onerr v r =>
      simp only at hs
      simp only [round]
      split
      · rename_i heq; rw [heq] at hs; cases hs
      · rename_i heq _; rw [heq] at hs; cases hs; simp [own_nil (ih1 _ n h1)]
    | load =>
      have he := ih1 able n h1
      obtain ⟨c, hc⟩ := hs (round H tf able on n).n
      simp only [round, he, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      split
      · rename_i em; rw [em] at hc; cases hc
      · rfl
    | apart =>
      have he := ih2 (able || H.able d.b) n h2
      simp only [round, he, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      split
      · exact ih1 able _ h1
      · rfl

/-- **A call that is asked for is made in the next round**, unless a boundary around it may take an exception before. -/
theorem round_calls (H : Host X V) (tf : V → Except V V) (i : Inst X V) (able : Bool) (n : Nat) (f v : V) (r : Nat) (hc : able = true → Calm H i) (hs : Safe H r i)
    (ht : Tidy i) (h : (f, v, r) ∈ asks H i) : Ev.onerror f v r ∈ (round H tf able i n).log := by
  induction i generalizing able n with
  | nil | text | run => simp [asks] at h
  | el _ _ _ ih | grp _ _ ih => exact ih able n hc hs ht h
  | seq a b iha ihb =>
    have hx : (able && !(round H tf able a n).exc.isEmpty) = false := by
      cases able
      · rfl
      · simp [calm_round H tf a true n (hc rfl).1]
    simp only [round, hx, Bool.false_eq_true, ite_false]
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append.2 (.inl (iha able n (fun e => (hc e).1) hs.1 ht.1 h))
    · exact List.mem_append.2 (.inr (ihb able _ (fun e => (hc e).2) hs.2 ht.2 h))
  | bnd d st on off ih1 ih2 =>
    obtain ⟨ha, s1, s2⟩ := hs
    obtain ⟨hp, t1, t2⟩ := ht
    simp only [asks, List.mem_append] at h
    have cal : r ∈ rs on ++ rs off → (able || H.able d.b) = true → Calm H on ∧ Calm H off := fun m e => by
      cases hb : able
      · rw [hb] at e; exact ha (by simpa using e) m
      · exact (hc hb).2
    have in1 : (f, v, r) ∈ asks H on → Ev.onerror f v r ∈ (round H tf (able || H.able d.b) on n).log := fun m =>
      ih1 _ n (fun e => (cal (List.mem_append.2 (.inl (asks_rs H m))) e).1) s1 t1 m
    have no : ∀ {j : Inst X V}, rs j = [] → (f, v, r) ∈ asks H j → False := fun e m => by have := asks_rs H m; rw [e] at this; cases this
    cases st with
    | failed => exact hp.elim
    | main =>
      rcases h with h | h | h
      · cases h
      · simp only [round]; rw [own_log]; exact in1 h
      · exact (no hp h).elim
    | fail e =>
      rcases h with h | h | h
      · cases h
      · exact (no hp.1 h).elim
      · exact (no hp.2 h).elim
    | onerr v0 r0 =>
      simp only at h
      simp only [round]
      split
      · rename_i heq
        have := (hc rfl).1; simp only at this; rw [heq] at this; cases this
      · rename_i heq _
        rcases h with h | h | h
        · refine List.mem_append.2 (.inl ?_)
          split at h
          · rename_i hcb
            simp only [List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have := callOnerror_calls H d.b.onerror v r r
            rw [heq, ite_eq_left ⟨rfl, hcb⟩] at this
            exact (List.mem_filter.1 (by unfold calls at this; rw [this]; simp)).1
          · cases h
        · refine List.mem_append.2 (.inr ?_); rw [own_log]; exact in1 h
        · exact (no hp h).elim
    | load =>
      rcases h with h | h | h
      · cases h
      · have m := ih1 able n (fun e => (hc e).2.1) s1 t1 h
        simp only [round]
        split
        · exact m
        · split
          · split <;> exact List.mem_append.2 (.inl m)
          · exact List.mem_append.2 (.inl m)
      · exact (no hp h).elim
    | apart =>
      rcases h with h | h | h
      · cases h
      · exact (no hp h).elim
      · have m := ih2 (able || H.able d.b) n (fun e => (cal (List.mem_append.2 (.inr (asks_rs H h))) e).2) s2 t2 h
        simp only [round]
        split
        · exact m
        · split
          · exact m
          · split
            · exact List.mem_append.2 (.inl m)
            · exact m

/-! ## Everything that happens after `hydrate` -/

theorem round_done (H : Host X V) (tf : V → Except V V) (i : Inst X V) (n : Nat) (nd : (rs i).Nodup) (lt : ∀ r ∈ rs i, r < n) :
    rs (round H tf false i n).inst = [] :=
  (round_turn H tf i false n nd lt).done.elim id fun h => by cases h.1

theorem settled_rs (H : Host X V) (o : Bool) (s : Str) (w : Except V V) : rs (settled H o s w).1 = [] := by
  unfold settled
  dsimp only
  repeat' split
  all_goals rfl

theorem ownS_sub (H : Host X V) (d : Bnd X V) (r : Inst X V × List V) (f : Inst X V → Inst X V) :
    (rs (ownS H d r f).1).Sublist (rs (f r.1)) ∧ ∀ a ∈ asks H (ownS H d r f).1, a ∈ asks H (f r.1) := by
  unfold ownS
  split
  · exact ⟨List.nil_sublist _, fun a h => by simp [asks] at h⟩
  · exact ⟨List.Sublist.refl _, fun _ h => h⟩

theorem settle_sub (H : Host X V) (p : V → Bool) (i : Inst X V) :
    (rs (settle H p i).1).Sublist (rs i) ∧ ∀ a ∈ asks H (settle H p i).1, a ∈ asks H i := by
  induction i with
  | nil | text => exact ⟨List.Sublist.refl _, fun _ h => h⟩
  | run o s w =>
    have : rs (settle H p (.run o s w)).1 = [] := by
      unfold settle
      repeat' split
      all_goals first | exact settled_rs .. | rfl
    exact ⟨by rw [this]; exact List.nil_sublist _, fun ⟨f, v, r⟩ h => by have := asks_rs H h; simp_all⟩
  | el _ _ _ ih | grp _ _ ih => exact ih
  | seq a b iha ihb =>
    refine ⟨List.Sublist.append iha.1 ihb.1, fun a h => ?_⟩
    simp only [settle, asks, List.mem_append] at h ⊢
    exact h.imp (iha.2 a) (ihb.2 a)
  | bnd d st on off ih1 ih2 =>
    have own1 : ∀ st, (rs (ownS H d (settle H p on) (.bnd d st · off)).1).Sublist (rs (.bnd d st on off)) ∧
        ∀ a ∈ asks H (ownS H d (settle H p on) (.bnd d st · off)).1, a ∈ asks H (.bnd d st on off) := by
      intro st
      obtain ⟨h1, h2⟩ := ownS_sub H d (settle H p on) (.bnd d st · off)
      refine ⟨h1.trans ?_, fun a h => ?_⟩
      · exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.append ih1.1 (List.Sublist.refl _))
      · have := h2 a h
        simp only [asks, List.mem_append] at this ⊢
        exact this.imp id (·.imp (ih1.2 a) id)
    cases st with
    | main | onerr | fail | failed => exact own1 _
    | load =>
      refine ⟨List.Sublist.append (List.Sublist.refl _) (List.Sublist.append ih1.1 (List.Sublist.refl _)), fun a h => ?_⟩
      simp only [settle, asks, List.mem_append] at h ⊢
      exact h.imp id (·.imp (ih1.2 a) id)
    | apart =>
      obtain ⟨h1, h2⟩ := ownS_sub H d (settle H p off) (.bnd d .apart (settle H p on).1)
      refine ⟨h1.trans ?_, fun a h => ?_⟩
      · exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.append ih1.1 ih2.1)
      · have := h2 a h
        simp only [asks, List.mem_append] at this ⊢
        exact this.imp id (·.imp (ih1.2 a) (ih2.2 a))

/-- `onerror` was called once with `f`, `v` and `r` and is not called with `r` again (`true`), or it was not called and only this call can come. -/
structure Once (H : Host X V) (f v : V) (r : Nat) (made : Bool) (s : State X V) : Prop where
  nodup : (rs s.inst).Nodup
  lt : ∀ r ∈ rs s.inst, r < s.n
  num : r < s.n
  st : if made = true then calls r s.log = [.onerror f v r] ∧ r ∉ rs s.inst
    else calls r s.log = [] ∧ ∀ f' v', (f', v', r) ∈ asks H s.inst → f' = f ∧ v' = v

theorem Once.round {H : Host X V} {f v : V} {r : Nat} {m : Bool} {s : State X V} (h : Once H f v r m s) (tf : V → Except V V) :
    ∃ m', (m = true → m' = true) ∧ Once H f v r m' (s.round H tf) := by
  have t := round_turn H tf s.inst false s.n h.nodup h.lt
  have e := round_done H tf s.inst s.n h.nodup h.lt
  have mk' : ∀ m', (if m' = true then calls r (s.log ++ (Pkg16SpecialElements14.round H tf false s.inst s.n).log) = [Ev.onerror f v r] else
      calls r (s.log ++ (Pkg16SpecialElements14.round H tf false s.inst s.n).log) = []) → Once H f v r m' (s.round H tf) := by
    intro m' h'
    refine ⟨by simp [State.round, e], by simp [State.round, e], Nat.lt_of_lt_of_le h.num t.le, ?_⟩
    cases m'
    · exact ⟨h', fun f' v' q => by have := asks_rs H q; simp [State.round, e] at this⟩
    · exact ⟨h', by simp [State.round, e]⟩
  have hs := h.st
  rcases t.per r h.num with p | ⟨f', v', a, p, -⟩
  · refine ⟨m, id, mk' m ?_⟩
    cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs ⊢ <;> rw [calls_append, hs.1, p] <;> rfl
  · cases m
    · obtain ⟨rfl, rfl⟩ := hs.2 f' v' a
      exact ⟨true, fun _ => rfl, mk' true (by simp only [ite_true]; rw [calls_append, hs.1, p]; rfl)⟩
    · exact absurd (asks_rs H a) hs.2

theorem Once.drain {H : Host X V} {f v : V} {r : Nat} (tf : V → Except V V) (k : Nat) {m : Bool} {s : State X V} (h : Once H f v r m s) :
    ∃ m', (m = true → m' = true) ∧ Once H f v r m' (drain H tf k s) := by
  induction k generalizing m s with
  | zero => exact ⟨m, id, h⟩
  | succ k ih =>
    obtain ⟨m1, i1, h1⟩ := h.round tf
    obtain ⟨m2, i2, h2⟩ := ih h1
    exact ⟨m2, fun e => i2 (i1 e), h2⟩

theorem Once.step {H : Host X V} {f v : V} {r : Nat} (tf : V → Except V V) (op : Op V) {m : Bool} {s : State X V} (h : Once H f v r m s) :
    ∃ m', (m = true → m' = true) ∧ Once H f v r m' (step H tf s op) := by
  cases op with
  | micro k | flush k => exact h.drain tf (k + 1)
  | settle p =>
    obtain ⟨h1, h2⟩ := settle_sub H p s.inst
    refine ⟨m, id, h1.nodup h.nodup, fun r hr => h.lt r (h1.subset hr), h.num, ?_⟩
    have hs := h.st
    cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs ⊢
    · exact ⟨hs.1, fun f' v' q => hs.2 f' v' (h2 _ q)⟩
    · exact ⟨hs.1, fun q => hs.2 (h1.subset q)⟩
  | unmount =>
    refine ⟨m, id, List.nodup_nil, fun _ hr => (by cases hr), h.num, ?_⟩
    have hs := h.st
    cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs ⊢
    · exact ⟨hs.1, fun _ _ q => by cases q⟩
    · exact ⟨hs.1, fun q => by cases q⟩

theorem Once.ops {H : Host X V} {f v : V} {r : Nat} (tf : V → Except V V) (ops : List (Op V)) {m : Bool} {s : State X V} (h : Once H f v r m s) :
    ∃ m', (m = true → m' = true) ∧ Once H f v r m' (runOps H tf s ops) := by
  induction ops generalizing m s with
  | nil => exact ⟨m, id, h⟩
  | cons op ops ih =>
    obtain ⟨m1, i1, h1⟩ := h.step tf op
    obtain ⟨m2, i2, h2⟩ := ih h1
    exact ⟨m2, fun e => i2 (i1 e), h2⟩

/-- Two calls with the same reset function are the same call. -/
theorem asks_one (H : Host X V) {i : Inst X V} (nd : (rs i).Nodup) {f v f' v' : V} {r : Nat} (h : (f, v, r) ∈ asks H i) (h' : (f', v', r) ∈ asks H i) :
    f' = f ∧ v' = v := by
  induction i with
  | nil | text | run => simp [asks] at h
  | el _ _ _ ih | grp _ _ ih => exact ih nd h h'
  | seq a b iha ihb =>
    simp only [rs] at nd
    have dj := (List.nodup_append.1 nd).2.2
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact iha (List.nodup_append.1 nd).1 h h'
    · exact absurd rfl (dj _ (asks_rs H h) _ (asks_rs H h'))
    · exact absurd rfl (dj _ (asks_rs H h') _ (asks_rs H h))
    · exact ihb (List.nodup_append.1 nd).2.1 h h'
  | bnd d st on off ih1 ih2 =>
    simp only [rs] at nd
    have dj := (List.nodup_append.1 nd).2.2
    have nd' := (List.nodup_append.1 nd).2.1
    have dj' := (List.nodup_append.1 nd').2.2
    have own : ∀ {f v}, (f, v, r) ∈ (match st with
        | .onerr v r => if H.callable d.b.onerror then [(d.b.onerror, v, r)] else []
        | _ => []) → r ∈ (match st with
        | .onerr _ r => [r]
        | _ => []) ∧ ∀ {f' v'}, (f', v', r) ∈ (match st with
          | .onerr v r => if H.callable d.b.onerror then [(d.b.onerror, v, r)] else []
          | _ => []) → f' = f ∧ v' = v := by
      intro f v h
      cases st <;> simp at h ⊢
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, fun _ a b _ => ⟨a, b⟩⟩
    have more : ∀ {f v}, (f, v, r) ∈ asks H on ++ asks H off → r ∈ rs on ++ rs off := fun h => by
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append.2 (.inl (asks_rs H h))
      · exact List.mem_append.2 (.inr (asks_rs H h))
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact (own h).2 h'
    · exact absurd rfl (dj _ (own h).1 _ (more h'))
    · exact absurd rfl (dj _ (own h').1 _ (more h))
    · rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
      · exact ih1 (List.nodup_append.1 nd').1 h h'
      · exact absurd rfl (dj' _ (asks_rs H h) _ (asks_rs H h'))
      · exact absurd rfl (dj' _ (asks_rs H h') _ (asks_rs H h))
      · exact ih2 (List.nodup_append.1 nd').2.1 h h'

/-! ## What hydration reaches -/

/-- Hydrating `t` over the nodes `Y` reaches its part `t'` with the environment `ρ'` at the nodes `Y'`, when the next reset function has the number `n'`. The
    way goes into the content or the `pending` snippet of a boundary only as far as `K` allows for this boundary and for what hydrating that part gives. -/
inductive At (H : Host X V) (K : Bnd X V → Claim X V → Prop) (t' : C X V) (ρ' : Nat → V) (Y' : List (DNode Unit)) (n' : Nat) :
    C X V → (Nat → V) → List (DNode Unit) → Nat → Prop where
  | here : At H K t' ρ' Y' n' t' ρ' Y' n'
  | left {a b ρ Y n} : At H K t' ρ' Y' n' a ρ Y n → At H K t' ρ' Y' n' (.seq a b) ρ Y n
  | right {a b ρ Y n l n1 i Y1} : claim H a ρ Y n = (l, n1, .ok i Y1) → At H K t' ρ' Y' n' b ρ Y1 n1 → At H K t' ρ' Y' n' (.seq a b) ρ Y n
  | cons {x c a ρ Y n l v} : H.eval x ρ = (l, .ok v) → H.truthy v = true → At H K t' ρ' Y' n' c ρ Y n → At H K t' ρ' Y' n' (.ifb x c a) ρ (.comment mC :: Y) n
  | alt {x c a ρ Y n l v} : H.eval x ρ = (l, .ok v) → H.truthy v = false → At H K t' ρ' Y' n' a ρ Y n → At H K t' ρ' Y' n' (.ifb x c a) ρ (.comment mP :: Y) n
  | el {t cs ρ ns ats ls Z Y n} : At H K t' ρ' Y' n' cs ρ Z n → At H K t' ρ' Y' n' (.el t cs) ρ (.element ns t ats ls Z :: Y) n
  | main {b snips cs ρ Y n} : K ⟨b, snips, cs, ρ⟩ (claim H cs ρ Y n).2.2 → At H K t' ρ' Y' n' cs ρ Y n →
      At H K t' ρ' Y' n' (.bnd b snips cs) ρ (.comment mC :: Y) n
  | pend {b snips cs ρ Y n i} : H.prop b.pending = .snip i → K ⟨b, snips, cs, ρ⟩ (claim H (snips i) ρ Y n).2.2 → At H K t' ρ' Y' n' (snips i) ρ Y n →
      At H K t' ρ' Y' n' (.bnd b snips cs) ρ (.comment mP :: Y) n
  | failed {b snips cs ρ m Y n i v} : m ≠ mC → m ≠ mP → H.parse m = some v → H.prop b.failed = .snip i →
      At H K t' ρ' Y' n' (snips i) (H.failedEnv b ρ v n) Y (n + 1) → At H K t' ρ' Y' n' (.bnd b snips cs) ρ (.comment m :: Y) n

theorem mP_ne : mP ≠ mC := by decide

/-- A hydration mismatch passes everything around it, with all boundaries. -/
theorem at_mis {H : Host X V} {t t' : C X V} {ρ ρ' : Nat → V} {Y Y' : List (DNode Unit)} {n n' : Nat} (h : At H (fun _ _ => True) t' ρ' Y' n' t ρ Y n)
    (hm : (claim H t' ρ' Y' n').2.2 = .mis) : (claim H t ρ Y n).2.2 = .mis := by
  induction h with
  | here => exact hm
  | @left a b ρ Y n _ ih =>
    rcases e : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [e] at ih; simp only at ih; subst ih
    simp only [claim, e]
  | @right a b ρ Y n l n1 i Y1 e _ ih =>
    rcases e2 : claim H b ρ Y1 n1 with ⟨l2, n2, r⟩
    rw [e2] at ih; simp only at ih; subst ih
    simp only [claim, e, e2]
  | cons e v _ ih => simp [claim, e, v, ih, Claim.close]
  | alt e v _ ih => simp [claim, e, v, ih, Claim.close]
  | el _ ih => simp [claim, ih]
  | main _ _ ih => simp [claim, ih, Claim.close, claimTakes]
  | pend e _ _ ih => simp [claim, mP_ne, e, claimP, ih, Claim.close, claimTakes]
  | failed m1 m2 e p _ ih => simp [claim, m1, m2, e, p, claimP, ih, Claim.close]

/-- A user exception passes the boundaries around it that are not able to handle errors. -/
theorem at_thr {H : Host X V} {t t' : C X V} {ρ ρ' : Nat → V} {Y Y' : List (DNode Unit)} {n n' : Nat} {e : V}
    (h : At H (fun d _ => H.able d.b = false) t' ρ' Y' n' t ρ Y n) (hm : (claim H t' ρ' Y' n').2.2 = .thr e) : (claim H t ρ Y n).2.2 = .thr e := by
  induction h with
  | here => exact hm
  | @left a b ρ Y n _ ih =>
    rcases e : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [e] at ih; simp only at ih; subst ih
    simp only [claim, e]
  | @right a b ρ Y n l n1 i Y1 e _ ih =>
    rcases e2 : claim H b ρ Y1 n1 with ⟨l2, n2, r⟩
    rw [e2] at ih; simp only at ih; subst ih
    simp only [claim, e, e2]
  | cons e v _ ih => simp [claim, e, v, ih, Claim.close]
  | alt e v _ ih => simp [claim, e, v, ih, Claim.close]
  | el _ ih => simp [claim, ih]
  | main a _ ih => simp [claim, ih, Claim.close, claimTakes, takes, a]
  | pend e a _ ih => simp [claim, mP_ne, e, claimP, ih, Claim.close, claimTakes, takes, a]
  | failed m1 m2 e p _ ih => simp [claim, m1, m2, e, p, claimP, ih, Claim.close]

/-- A boundary whose content or `pending` snippet did not throw. -/
def Kept (_ : Bnd X V) (c : Claim X V) : Prop := ∀ e, c ≠ .thr e

theorem kept_ok {H : Host X V} {d : Bnd X V} {Y Y' : List (DNode Unit)} {c : Claim X V} {f : Inst X V → Inst X V} {i : Inst X V} (k : Kept d c)
    (h : claimTakes H d Y (c.close f) = .ok i Y') : ∃ j Y1, c = .ok j Y1 ∧ i = f j := by
  rcases claimTakes_ok h with h | ⟨e, h, -, -⟩
  · obtain ⟨j, hj, hi⟩ := close_ok h; exact ⟨j, _, hj, hi⟩
  · cases c with
    | thr e' => exact absurd rfl (k e')
    | mis => cases h
    | ok j Y =>
      unfold Claim.close at h
      split at h
      · split at h <;> cases h
      all_goals simp_all [claimTakes]

/-- **svelte-boundary.hydrate.failed-onerror: the call that is to come.** Where hydration finds the marker of a `failed` snippet with the value `v` and gives an instance in which the boundary
    is, the boundary still has to call its `onerror` with `v` and the reset function that its snippet has got (`claim_failed`). -/
theorem at_asks {H : Host X V} {t : C X V} {ρ ρ' : Nat → V} {Y Y' : List (DNode Unit)} {n n' : Nat} {b : CProps V} {snips : Nat → C X V} {cs : C X V} {m : Str} {v : V}
    (h : At H Kept (.bnd b snips cs) ρ' (.comment m :: Y') n' t ρ Y n) (m1 : m ≠ mC) (m2 : m ≠ mP) (hp : H.parse m = some v)
    (hc : H.callable b.onerror = true) {i : Inst X V} {rest : List (DNode Unit)} (ok : (claim H t ρ Y n).2.2 = .ok i rest) :
    (b.onerror, v, n') ∈ asks H i := by
  induction h generalizing i rest with
  | here =>
    simp only [claim, m1, m2, hp, ite_false] at ok
    obtain ⟨j, -, rfl⟩ := close_ok ok
    simp [asks, hc]
  | @left a b ρ Y n _ ih =>
    rcases e : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [e] at ih
    simp only [claim, e] at ok
    cases r with
    | mis => cases ok
    | thr => cases ok
    | ok i1 Y1 =>
      simp only at ok
      rcases e2 : claim H b ρ Y1 n1 with ⟨l2, n2, r⟩
      rw [e2] at ok
      cases r with
      | mis => cases ok
      | thr => cases ok
      | ok i2 Y2 => cases ok; simp only [asks, List.mem_append]; exact .inl (ih rfl)
  | @right a b ρ Y n l n1 i1 Y1 e _ ih =>
    simp only [claim, e] at ok
    rcases e2 : claim H b ρ Y1 n1 with ⟨l2, n2, r⟩
    rw [e2] at ok ih
    cases r with
    | mis => cases ok
    | thr => cases ok
    | ok i2 Y2 => cases ok; simp only [asks, List.mem_append]; exact .inr (ih rfl)
  | cons e v _ ih =>
    simp only [claim, e, v, ite_true] at ok
    obtain ⟨j, hj, rfl⟩ := close_ok ok
    exact (ih hj : _ ∈ asks H j)
  | alt e v _ ih =>
    simp only [claim, e, v, Bool.false_eq_true, ite_false, ite_true] at ok
    obtain ⟨j, hj, rfl⟩ := close_ok ok
    exact (ih hj : _ ∈ asks H j)
  | el _ ih =>
    simp only [claim, ite_true] at ok
    split at ok
    · rename_i j hj; cases ok; exact (ih hj : _ ∈ asks H j)
    · cases ok
    · rename_i hn; exact (hn _ _ ok).elim
  | main k _ ih =>
    simp only [claim, ite_true] at ok
    obtain ⟨j, Y1, hj, rfl⟩ := kept_ok k ok
    simp only [asks, List.mem_append]; exact .inr (.inl (ih hj))
  | pend e k _ ih =>
    simp only [claim, mP_ne, ite_true, ite_false, e, claimP] at ok
    obtain ⟨j, Y1, hj, rfl⟩ := kept_ok k ok
    simp only [asks, List.mem_append]; exact .inr (.inl (ih hj))
  | failed m1 m2 e p _ ih =>
    simp only [claim, m1, m2, e, p, claimP, ite_false] at ok
    obtain ⟨j, hj, rfl⟩ := close_ok ok
    simp only [asks, List.mem_append]; exact .inr (.inl (ih hj))

/-- The snippet that hydration shows for the marker of a `failed` snippet has the arguments `v` and the reset function number `n`; the boundary keeps both for the call of
    `onerror`, and nothing of its content is evaluated. -/
theorem claim_failed {H : Host X V} {b : CProps V} {snips : Nat → C X V} (cs : C X V) {ρ : Nat → V} {m : Str} {Y rest : List (DNode Unit)} {n n1 k : Nat} {v : V} {l : List (Ev V)} {j : Inst X V}
    (m1 : m ≠ mC) (m2 : m ≠ mP) (hp : H.parse m = some v) (hf : H.prop b.failed = .snip k)
    (h : claim H (snips k) (upd (upd ρ b.x v) b.r (H.reset n)) Y (n + 1) = (l, n1, .ok j (.comment mE :: rest))) :
    claim H (.bnd b snips cs) ρ (.comment m :: Y) n = (l, n1, .ok (.bnd ⟨b, snips, cs, ρ⟩ (.onerr v n) j .nil) rest) := by
  simp only [claim, m1, m2, hp, hf, claimP, ite_false, Host.failedEnv, h, Claim.close, ite_true]

/-- What creating gives: the nodes of a client, and boundaries that show their content or their `pending` snippet, or have just taken an exception; none with a
    `failed` snippet or with a hydrated snippet. -/
def New : Inst X V → Prop
  | .nil => True
  | .text o _ | .run o _ _ => o = false
  | .seq a b => New a ∧ New b
  | .el o _ c => o = false ∧ New c
  | .grp _ c => New c
  | .bnd _ st on off => (match st with
      | .main | .apart | .fail _ => True
      | _ => False) ∧ New on ∧ New off

theorem callP_new (H : Host X V) (pv : PVal V) (f : Nat → Nat → Mk X V) (n : Nat) (h : ∀ i j, (f i n).2.2 = .ok j → New j) {j : Inst X V} (e : (callP H pv f n).2.2 = .ok j) :
    New j := by
  cases pv
  · cases e; exact trivial
  · exact h _ _ e
  · cases e

theorem mk_new (H : Host X V) (t : C X V) (ρ : Nat → V) (n : Nat) {i : Inst X V} (h : (mk H t ρ n).2.2 = .ok i) : New i := by
  induction t generalizing ρ n i with
  | nil | text => cases h; simp [New]
  | seq a b iha ihb =>
    have ha := @iha ρ n
    unfold mk at h
    rcases ea : mk H a ρ n with ⟨l, n1, e | i1⟩ <;> rw [ea] at ha h
    · cases h
    · have hb := @ihb ρ n1
      dsimp only at h
      rcases eb : mk H b ρ n1 with ⟨l', n2, e | i2⟩ <;> rw [eb] at hb h
      · cases h
      · cases h; exact ⟨ha rfl, hb rfl⟩
  | expr aw x =>
    cases aw
    · unfold mk at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl
    · cases h; rfl
  | ifb x c a ihc iha =>
    have key : ∀ (m : Mk X V) (o : Str), (∀ j, m.2.2 = .ok j → New j) → m.2.2.map (.grp o) = .ok i → New i := by
      intro m o hm e
      rcases m with ⟨l', n', e' | j⟩
      · cases e
      · cases e; exact hm j rfl
    unfold mk at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · exact key _ _ (fun j => ihc ρ n) h
      · exact key _ _ (fun j => iha ρ n) h
  | el tag cs ih =>
    have q := @ih ρ n
    unfold mk at h
    rcases em : mk H cs ρ n with ⟨l', n', e | j⟩ <;> rw [em] at h q
    · cases h
    · cases h; exact ⟨rfl, q rfl⟩
  | bnd b snips cs ihs ih =>
    have q := @ih ρ n
    unfold mk at h
    rcases em : mk H cs ρ n with ⟨l, n1, e | c⟩ <;> rw [em] at q h
    · obtain ⟨-, rfl⟩ := takes_ok h; exact ⟨trivial, trivial, trivial⟩
    · dsimp only at h
      split at h
      · cases h; exact ⟨trivial, q rfl, trivial⟩
      · cases h; exact ⟨trivial, q rfl, trivial⟩
      · have qs := @callP_new _ _ H (H.prop b.pending) (fun i => mk H (snips i) ρ) n1 (fun i j => ihs i ρ n1)
        split at h <;> rename_i es <;> rw [es] at qs
        · obtain ⟨-, rfl⟩ := takes_ok h; exact ⟨trivial, trivial, trivial⟩
        · cases h; exact ⟨trivial, qs rfl, q rfl⟩

theorem claim_tidy (H : Host X V) (t : C X V) (ρ : Nat → V) (Y : List (DNode Unit)) (n : Nat) {i : Inst X V} {rest : List (DNode Unit)}
    (h : (claim H t ρ Y n).2.2 = .ok i rest) : Tidy i := by
  have txt : ∀ {mkI : Bool → Inst X V} {em : Bool} {Y rest : List (DNode Unit)} {i : Inst X V}, claimText mkI em Y = .ok i rest → (∀ b, Tidy (mkI b)) → Tidy i := by
    intro mkI em Y rest i h hm
    rcases claimText_ok h with rfl | ⟨-, rfl, -⟩ <;> exact hm _
  induction t generalizing ρ Y n i rest with
  | nil => cases h; exact trivial
  | text s => simp only [claim] at h; exact txt h fun _ => trivial
  | seq a b iha ihb =>
    have ha := @iha ρ Y n
    unfold claim at h
    rcases ea : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [ea] at ha h
    cases r with
    | mis => cases h
    | thr e => cases h
    | ok i1 Y1 =>
      have hb := @ihb ρ Y1 n1
      dsimp only at h
      rcases eb : claim H b ρ Y1 n1 with ⟨l', n2, r⟩
      rw [eb] at hb h
      cases r with
      | mis => cases h
      | thr e => cases h
      | ok i2 Y2 => cases h; exact ⟨ha rfl, hb rfl⟩
  | expr aw x =>
    cases aw
    · unfold claim at h
      split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h; exact txt h fun _ => trivial
    · simp only [claim] at h; exact txt h fun _ => trivial
  | ifb x c a ihc iha =>
    unfold claim at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · split at h <;> split at h
        · dsimp only at h; obtain ⟨j, hj, rfl⟩ := close_ok h; exact (ihc _ _ _ hj : Tidy j)
        · cases h
        · dsimp only at h; obtain ⟨j, hj, rfl⟩ := close_ok h; exact (iha _ _ _ hj : Tidy j)
        · cases h
      · cases h
  | el tag cs ih =>
    rcases claim_el_cases H tag cs ρ Y n with ⟨ns, t', at', ls, Z, Y1, rfl⟩ | e
    · simp only [claim] at h
      split at h
      · dsimp only at h
        split at h
        · rename_i j hj; cases h; exact (ih _ _ _ hj : Tidy j)
        · cases h
        · rename_i hn; exact (hn _ _ h).elim
      · cases h
    · rw [e] at h; cases h
  | bnd b snips cs ihs ih =>
    have pp : ∀ {pv : PVal V} {f : Nat → Cl X V} {n : Nat} {j : Inst X V} {rest : List (DNode Unit)}, (claimP H pv f n).2.2 = .ok j rest →
        (∀ i, (f i).2.2 = .ok j rest → Tidy j) → Tidy j := by
      intro pv f n j rest h hf
      cases pv with
      | absent => cases h
      | snip i => exact hf i h
      | junk v => cases h
    rcases claim_bnd_cases H b snips cs ρ Y n with ⟨m, Y1, rfl⟩ | e
    · simp only [claim] at h
      split at h
      · rcases claimTakes_ok h with h | ⟨e, -, -, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := close_ok h; exact ⟨rfl, ih _ _ _ hj, trivial⟩
        · exact ⟨⟨rfl, rfl⟩, trivial, trivial⟩
      · split at h
        · rcases claimTakes_ok h with h | ⟨e, -, -, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := close_ok h; exact ⟨rfl, pp hj fun i h => ihs i _ _ _ h, trivial⟩
          · exact ⟨⟨rfl, rfl⟩, trivial, trivial⟩
        · split at h
          · cases h
          · obtain ⟨j, hj, rfl⟩ := close_ok h; exact ⟨rfl, pp hj fun i h => ihs i _ _ _ h, trivial⟩
    · rw [e] at h; cases h

/-! ## `hydrate` -/

/-- `hydrate` returns the instance that hydrating the root gives, when it takes every node up to the end marker. -/
theorem hydrate_ok {H : Host X V} (rec : Option Bool) {t : C X V} {Y : List (DNode Unit)} {i : Inst X V} (h : rootOf (claim H t H.env0 Y 0).2.2 = .ok i) :
    hydrate H rec t (.comment mC :: Y) = ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ := by
  simp only [hydrate, ite_true, h, hydrateApi, Bool.not_true, Bool.false_eq_true, ite_false]

theorem rootOf_ok {c : Claim X V} {i : Inst X V} (h : rootOf c = .ok i) : c = .ok i [.comment mE] := by
  unfold rootOf at h
  split at h
  · split at h
    · split at h
      · rename_i hm; cases h; rw [hm]
      · cases h
    · cases h
  all_goals cases h

/-- The state in which `hydrate` leaves the page when it returns the instance `i`. -/
def Hyd.state (h : Hyd X V) (i : Inst X V) : State X V := ⟨i, h.n, h.log, []⟩

/-- **svelte-boundary.hydrate.failed-onerror, at most once and not before.** Let hydration find the marker of a `failed` snippet with the value `v`, and let `hydrate` return an instance that has the
    boundary. `hydrate` has called no `onerror` at all. Whatever happens afterwards (microtasks, `flushSync()`, settlements, unmounting), the `onerror` of the boundary is called with its
    reset function at most once, and then with `v`. -/
theorem failed_onerror_once {H : Host X V} (tf : V → Except V V) (rec : Option Bool) {t : C X V} {Y Y' : List (DNode Unit)} {ρ : Nat → V} {n : Nat} {b : CProps V}
    {snips : Nat → C X V} {cs : C X V} {m : Str} {v : V} {i : Inst X V} (hr : rootOf (claim H t H.env0 Y 0).2.2 = .ok i)
    (h : At H Kept (.bnd b snips cs) ρ (.comment m :: Y') n t H.env0 Y 0) (m1 : m ≠ mC) (m2 : m ≠ mP) (hp : H.parse m = some v) (hc : H.callable b.onerror = true)
    (ops : List (Op V)) :
    let s := (hydrate H rec t (.comment mC :: Y)).state i
    (hydrate H rec t (.comment mC :: Y)).out = .returned i [] none ∧ (∀ r, calls r s.log = []) ∧
      (calls n (runOps H tf s ops).log = [] ∨ calls n (runOps H tf s ops).log = [.onerror b.onerror v n]) := by
  have q := claim_hushed H t H.env0 Y 0
  have e := rootOf_ok hr
  have f := q.rs i _ e
  have a := at_asks h m1 m2 hp hc e
  rw [hydrate_ok rec hr]
  refine ⟨rfl, q.log, ?_⟩
  have o : Once H b.onerror v n false (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i) :=
    ⟨f.1, fun r hr => (f.2 r hr).2, (f.2 n (asks_rs H a)).2, by simpa [Hyd.state] using ⟨q.log n, fun f' v' a' => asks_one H f.1 a a'⟩⟩
  obtain ⟨m', -, o'⟩ := o.ops tf ops
  have := o'.st
  cases m'
  · exact .inl this.1
  · exact .inr this.1

/-- **svelte-boundary.hydrate.failed-onerror.** The same call is made, exactly once, in the first microtask or `flushSync()` after `hydrate`, whatever comes after it, unless a boundary around this one that is
    able to handle errors takes an exception before the call and so destroys the boundary (`Safe`). -/
theorem failed_onerror {H : Host X V} (tf : V → Except V V) (rec : Option Bool) {t : C X V} {Y Y' : List (DNode Unit)} {ρ : Nat → V} {n : Nat} {b : CProps V}
    {snips : Nat → C X V} {cs : C X V} {m : Str} {v : V} {i : Inst X V} (hr : rootOf (claim H t H.env0 Y 0).2.2 = .ok i)
    (h : At H Kept (.bnd b snips cs) ρ (.comment m :: Y') n t H.env0 Y 0) (m1 : m ≠ mC) (m2 : m ≠ mP) (hp : H.parse m = some v) (hc : H.callable b.onerror = true)
    (hs : Safe H n i) (k : Nat) (op : Op V) (hop : op = .micro k ∨ op = .flush k) (ops : List (Op V)) :
    calls n (runOps H tf ((hydrate H rec t (.comment mC :: Y)).state i) (op :: ops)).log = [.onerror b.onerror v n] := by
  have q := claim_hushed H t H.env0 Y 0
  have e := rootOf_ok hr
  have f := q.rs i _ e
  have a := at_asks h m1 m2 hp hc e
  rw [hydrate_ok rec hr]
  have o : Once H b.onerror v n false (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i) :=
    ⟨f.1, fun r hr => (f.2 r hr).2, (f.2 n (asks_rs H a)).2, by simpa [Hyd.state] using ⟨q.log n, fun f' v' a' => asks_one H f.1 a a'⟩⟩
  -- the first round makes the call
  have c := round_calls H tf i false (claim H t H.env0 Y 0).2.1 b.onerror v n (fun h => by cases h) hs (claim_tidy H t _ Y 0 e) a
  obtain ⟨m0, -, o0⟩ := o.round tf
  have e0 : m0 = true := by
    cases m0
    · have := o0.st.1
      have c' : Ev.onerror b.onerror v n ∈ calls n (State.round H tf (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i)).log :=
        List.mem_filter.2 ⟨List.mem_append.2 (.inr c), by simp⟩
      rw [this] at c'; cases c'
    · rfl
  subst e0
  obtain ⟨m1, i1, o1⟩ := o0.drain tf k
  obtain ⟨m2, i2, o2⟩ := o1.ops tf ops
  have := o2.st
  rw [i2 (i1 rfl)] at this
  rcases hop with rfl | rfl <;> exact this.1

/-- **svelte-boundary.hydrate.mismatch.** When hydrating any part of the component, in any boundaries, finds a mismatch, `hydrate` has called no `onerror` and warns. With `recover: false` it
    throws `hydration_failed`; otherwise it mounts the component as `mount` does (`mk`): what it returns has only new nodes (`New`), and no hydrated `failed` snippet that has a call of
    `onerror` to come, or it throws what mounting throws. -/
theorem mismatch {H : Host X V} (rec : Option Bool) {t t' : C X V} {Y Y' : List (DNode Unit)} {ρ' : Nat → V} {n' : Nat}
    (h : At H (fun _ _ => True) t' ρ' Y' n' t H.env0 Y 0) (hm : (claim H t' ρ' Y' n').2.2 = .mis) :
    let r := hydrate H rec t (.comment mC :: Y)
    (∀ k, calls k r.log = []) ∧
    (rec = some false → r.out = .threw (.svelte "hydration_failed") ["hydration_mismatch"]) ∧
    (rec ≠ some false → ∃ n, match (mk H t H.env0 n).2.2 with
      | .ok i => r.out = .returned i ["hydration_mismatch"] (some false) ∧ New i ∧ rs i = []
      | .error e => r.out = .threw (.user e) ["hydration_mismatch"]) := by
  have e := at_mis h hm
  have q := claim_hushed H t H.env0 Y 0
  have qm := mk_quiet H t H.env0 (claim H t H.env0 Y 0).2.1
  by_cases hr : rec = some false
  · subst hr
    simp only [hydrate, ite_true, e, rootOf, hydrateApi, Api.recoverWith, Bool.not_true, Bool.false_eq_true, ite_false, decide_true]
    refine ⟨q.log, ?_, ?_⟩ <;> simp
  · simp only [hydrate, ite_true, e, rootOf, hydrateApi, Api.recoverWith, Bool.not_true, Bool.false_eq_true, ite_false, hr, decide_false, Option.getD_none]
    refine ⟨fun k => by rw [calls_append, q.log, qm.log]; rfl, fun h => h.elim, fun _ => ⟨(claim H t H.env0 Y 0).2.1, ?_⟩⟩
    simp only [mountC]
    rcases em : (mk H t H.env0 (claim H t H.env0 Y 0).2.1).2.2 with x | i
    · rfl
    · exact ⟨rfl, mk_new H t _ _ em, qm.rs i em⟩

/-- **svelte-boundary.hydrate.mismatch, user exceptions.** A user exception that a part of the content throws while it is hydrated is taken by the nearest boundary that is able to handle errors, past those that are
    not: hydration goes on after the end marker of the boundary, and the boundary is in the state in which creating its content leaves it when that throws `e` (second part), so the same task
    (`handle`) calls `transformError`, `onerror` and the `failed` snippet. -/
theorem user_exception {H : Host X V} {b : CProps V} {snips : Nat → C X V} {cs t' : C X V} {ρ ρ' : Nat → V} {Y Y' rest : List (DNode Unit)} {n n' : Nat} {e : V}
    (hb : H.able b = true) (h : At H (fun d _ => H.able d.b = false) t' ρ' Y' n' cs ρ Y n) (he : (claim H t' ρ' Y' n').2.2 = .thr e) (hk : skip H 0 Y = some rest) :
    (claim H (.bnd b snips cs) ρ (.comment mC :: Y) n).2.2 = .ok (.bnd ⟨b, snips, cs, ρ⟩ (.fail e) .nil .nil) rest ∧
    ∀ k, (mk H cs ρ k).2.2 = .error e → (mk H (.bnd b snips cs) ρ k).2.2 = .ok (.bnd ⟨b, snips, cs, ρ⟩ (.fail e) .nil .nil) := by
  have e1 := at_thr h he
  refine ⟨by simp [claim, e1, Claim.close, claimTakes, takes, hb, hk], fun k hk => ?_⟩
  unfold mk
  rcases em : mk H cs ρ k with ⟨l, n1, x | c⟩ <;> rw [em] at hk <;> cases hk
  simp [takes, hb]

/-- **svelte-boundary.catch.update, the last part.** An exception that a part of the `pending` snippet throws while the snippet is hydrated is taken by its own boundary, if that is able to
    handle errors and no able boundary in the snippet is around that part: hydration goes on after the end marker, and the task of the boundary is that of `user_exception`. -/
theorem pending_exception {H : Host X V} {b : CProps V} {snips : Nat → C X V} (cs : C X V) {t' : C X V} {ρ ρ' : Nat → V} {Y Y' rest : List (DNode Unit)} {n n' k : Nat} {e : V}
    (hb : H.able b = true) (hp : H.prop b.pending = .snip k) (h : At H (fun d _ => H.able d.b = false) t' ρ' Y' n' (snips k) ρ Y n) (he : (claim H t' ρ' Y' n').2.2 = .thr e)
    (hk : skip H 0 Y = some rest) :
    (claim H (.bnd b snips cs) ρ (.comment mP :: Y) n).2.2 = .ok (.bnd ⟨b, snips, cs, ρ⟩ (.fail e) .nil .nil) rest := by
  simp [claim, mP_ne, hp, claimP, at_thr h he, Claim.close, claimTakes, takes, hb, hk]

/-- What the task of a boundary that took the exception `e` does, when `transformError` returns `v`: `onerror` gets `v` and a new reset function. -/
theorem exception_handled (H : Host X V) {tf : V → Except V V} (d : Bnd X V) {e v : V} (n : Nat) (able : Bool) (on off : Inst X V) (ht : tf e = .ok v) (hc : H.callable d.b.onerror = true) :
    ∃ l, (round H tf able (.bnd d (.fail e) on off) n).log = .transform e :: .onerror d.b.onerror v n :: l := by
  simp only [round, handle, ht]
  unfold Host.callable at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hc
  obtain ⟨h1, g, h2⟩ := hc
  simp only [callOnerror, h1, h2, Bool.false_eq_true, ite_false]
  split <;> rename_i heq
  · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, -⟩ := heq; exact ⟨_, rfl⟩
  · simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, -⟩ := heq; split <;> exact ⟨_, rfl⟩

/-! ## `pending` -/

/-- **svelte-boundary.hydrate.pending: the snippet is hydrated.** Where the server rendered the `pending` snippet, hydration claims its nodes with the snippet, and shows them; of the content, whatever it is, nothing is
    evaluated (the log is that of the snippet), and creating it is a task of the boundary (`load`). -/
theorem claim_pending {H : Host X V} {b : CProps V} {snips : Nat → C X V} (cs : C X V) {ρ : Nat → V} {Y rest : List (DNode Unit)} {n n1 k : Nat} {l : List (Ev V)} {j : Inst X V}
    (hp : H.prop b.pending = .snip k) (h : claim H (snips k) ρ Y n = (l, n1, .ok j (.comment mE :: rest))) :
    claim H (.bnd b snips cs) ρ (.comment mP :: Y) n = (l, n1, .ok (.bnd ⟨b, snips, cs, ρ⟩ .load j .nil) rest) ∧
      doc (.bnd ⟨b, snips, cs, ρ⟩ .load j .nil) = doc j := by
  simp [claim, mP_ne, hp, claimP, h, Claim.close, claimTakes, doc]

/-- Every node is one of the server, except empty texts, for which the server writes none. -/
def Old : Inst X V → Prop
  | .nil => True
  | .text o s | .run o s _ => o = true ∨ s = []
  | .seq a b => Old a ∧ Old b
  | .el o _ c => o = true ∧ Old c
  | .grp _ c => Old c
  | .bnd _ _ on _ => Old on

/-- Hydration creates no node: what it shows, `pending` and `failed` snippets included, has the nodes of the server. -/
theorem claim_old (H : Host X V) (t : C X V) (ρ : Nat → V) (Y : List (DNode Unit)) (n : Nat) {i : Inst X V} {rest : List (DNode Unit)}
    (h : (claim H t ρ Y n).2.2 = .ok i rest) : Old i := by
  induction t generalizing ρ Y n i rest with
  | nil => cases h; exact trivial
  | text s => simp only [claim] at h; rcases claimText_ok h with rfl | ⟨h, rfl, -⟩ <;> simp_all [Old]
  | seq a b iha ihb =>
    have ha := @iha ρ Y n
    unfold claim at h
    rcases ea : claim H a ρ Y n with ⟨l, n1, r⟩
    rw [ea] at ha h
    cases r with
    | mis => cases h
    | thr e => cases h
    | ok i1 Y1 =>
      have hb := @ihb ρ Y1 n1
      dsimp only at h
      rcases eb : claim H b ρ Y1 n1 with ⟨l', n2, r⟩
      rw [eb] at hb h
      cases r with
      | mis => cases h
      | thr e => cases h
      | ok i2 Y2 => cases h; exact ⟨ha rfl, hb rfl⟩
  | expr aw x =>
    cases aw
    · unfold claim at h
      split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h; rcases claimText_ok h with rfl | ⟨h, rfl, -⟩ <;> simp_all [Old]
    · simp only [claim] at h; rcases claimText_ok h with rfl | ⟨-, rfl, -, hY⟩
      · exact .inl rfl
      · right
        split
        · rename_i s Z; exact absurd rfl (hY s Z)
        · rfl
  | ifb x c a ihc iha =>
    unfold claim at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · split at h <;> split at h
        · dsimp only at h; obtain ⟨j, hj, rfl⟩ := close_ok h; exact (ihc _ _ _ hj : Old j)
        · cases h
        · dsimp only at h; obtain ⟨j, hj, rfl⟩ := close_ok h; exact (iha _ _ _ hj : Old j)
        · cases h
      · cases h
  | el tag cs ih =>
    rcases claim_el_cases H tag cs ρ Y n with ⟨ns, t', at', ls, Z, Y1, rfl⟩ | e
    · simp only [claim] at h
      split at h
      · dsimp only at h
        split at h
        · rename_i j hj; cases h; exact ⟨rfl, ih _ _ _ hj⟩
        · cases h
        · rename_i hn; exact (hn _ _ h).elim
      · cases h
    · rw [e] at h; cases h
  | bnd b snips cs ihs ih =>
    have pp : ∀ {pv : PVal V} {f : Nat → Cl X V} {n : Nat} {j : Inst X V} {rest : List (DNode Unit)}, (claimP H pv f n).2.2 = .ok j rest →
        (∀ i, (f i).2.2 = .ok j rest → Old j) → Old j := by
      intro pv f n j rest h hf
      cases pv with
      | absent => cases h
      | snip i => exact hf i h
      | junk v => cases h
    rcases claim_bnd_cases H b snips cs ρ Y n with ⟨m, Y1, rfl⟩ | e
    · simp only [claim] at h
      split at h
      · rcases claimTakes_ok h with h | ⟨e, -, -, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := close_ok h; exact (ih _ _ _ hj : Old j)
        · exact trivial
      · split at h
        · rcases claimTakes_ok h with h | ⟨e, -, -, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := close_ok h; exact (pp hj fun i h => ihs i _ _ _ h : Old j)
          · exact trivial
        · split at h
          · cases h
          · obtain ⟨j, hj, rfl⟩ := close_ok h; exact (pp hj fun i h => ihs i _ _ _ h : Old j)
    · rw [e] at h; cases h

/-- **svelte-boundary.hydrate.pending: the content is created and replaces the snippet.** The round of tasks after hydration creates the content (`mk`), whose nodes are new (`mk_new`), after the tasks in the snippet. If the
    content waits for nothing it takes the place of the snippet; if it does, the snippet stays and the content is apart. -/
theorem load_step (H : Host X V) (tf : V → Except V V) (able : Bool) (d : Bnd X V) (j : Inst X V) (n : Nat) (hx : able = true → (round H tf able j n).exc = [])
    {l : List (Ev V)} {n1 : Nat} {c : Inst X V} (hm : mk H d.cs d.ρ (round H tf able j n).n = (l, n1, .ok c)) :
    let r := round H tf able (.bnd d .load j .nil) n
    r.log = (round H tf able j n).log ++ l ∧
    (waits c = false → r.inst = .bnd d .main c .nil ∧ doc r.inst = doc c) ∧
    (waits c = true → r.inst = .bnd d .apart (round H tf able j n).inst c ∧ doc r.inst = doc (round H tf able j n).inst) := by
  have hb : (able && !(round H tf able j n).exc.isEmpty) = false := by
    cases able
    · rfl
    · simp [hx rfl]
  simp only [round, hb, hm, Bool.false_eq_true, ite_false]
  refine ⟨by first | rfl | trivial, fun h => ?_, fun h => ?_⟩ <;> simp [h, doc]

/-- An instance without tasks and async work does not change; the text of a hydrated `pending` snippet, for example. -/
def Still : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Still a ∧ Still b
  | .el _ _ c | .grp _ c => Still c
  | .bnd .. => False

theorem still_round (H : Host X V) (tf : V → Except V V) (able : Bool) (i : Inst X V) (n : Nat) (h : Still i) : round H tf able i n = ⟨[], n, i, []⟩ := by
  induction i generalizing n with
  | nil | text | run => rfl
  | seq a b iha ihb => simp [round, iha n h.1, ihb n h.2]
  | el _ _ _ ih | grp _ _ ih => simp only [round, ih n h]
  | bnd => exact h.elim

/-- **svelte-boundary.hydrate.pending: once the content has no pending async work.** Every round looks at content that is apart: when none of its async work is pending any more, it replaces the snippet; as
    long as some is, the snippet stays. -/
theorem apart_step (H : Host X V) (tf : V → Except V V) (able : Bool) (d : Bnd X V) (j c : Inst X V) (n : Nat) (hx : (round H tf (able || H.able d.b) c n).exc = []) :
    let c' := (round H tf (able || H.able d.b) c n).inst
    let r := (round H tf able (.bnd d .apart j c) n).inst
    (waits c' = false → r = .bnd d .main c' .nil ∧ doc r = doc c') ∧
    (waits c' = true → ∃ n', r = .bnd d .apart (round H tf able j n').inst c') := by
  simp only [round, hx, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  exact ⟨fun h => by simp [h, doc], fun h => ⟨_, by simp only [h, ite_true]; rfl⟩⟩

/-- No boundary has still to create its content, and content that is apart has pending async work. -/
def Ready : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Ready a ∧ Ready b
  | .el _ _ c | .grp _ c => Ready c
  | .bnd _ st on off => (match st with
      | .load => False
      | .apart => waits off = true
      | _ => True) ∧ Ready on ∧ Ready off

theorem mk_ready (H : Host X V) (t : C X V) (ρ : Nat → V) (n : Nat) {i : Inst X V} (h : (mk H t ρ n).2.2 = .ok i) : Ready i := by
  induction t generalizing ρ n i with
  | nil | text => cases h; exact trivial
  | seq a b iha ihb =>
    have ha := @iha ρ n
    unfold mk at h
    rcases ea : mk H a ρ n with ⟨l, n1, e | i1⟩ <;> rw [ea] at ha h
    · cases h
    · have hb := @ihb ρ n1
      dsimp only at h
      rcases eb : mk H b ρ n1 with ⟨l', n2, e | i2⟩ <;> rw [eb] at hb h
      · cases h
      · cases h; exact ⟨ha rfl, hb rfl⟩
  | expr aw x =>
    cases aw
    · unfold mk at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact trivial
    · cases h; exact trivial
  | ifb x c a ihc iha =>
    have key : ∀ (m : Mk X V) (o : Str), (∀ j, m.2.2 = .ok j → Ready j) → m.2.2.map (.grp o) = .ok i → Ready i := by
      intro m o hm e
      rcases m with ⟨l', n', e' | j⟩
      · cases e
      · cases e; exact hm j rfl
    unfold mk at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · exact key _ _ (fun j => ihc ρ n) h
      · exact key _ _ (fun j => iha ρ n) h
  | el tag cs ih =>
    have q := @ih ρ n
    unfold mk at h
    rcases em : mk H cs ρ n with ⟨l', n', e | j⟩ <;> rw [em] at h q
    · cases h
    · cases h; exact (q rfl : Ready j)
  | bnd b snips cs ihs ih =>
    have q := @ih ρ n
    unfold mk at h
    rcases em : mk H cs ρ n with ⟨l, n1, e | c⟩ <;> rw [em] at q h
    · obtain ⟨-, rfl⟩ := takes_ok h; exact ⟨trivial, trivial, trivial⟩
    · dsimp only at h
      split at h
      · cases h; exact ⟨trivial, q rfl, trivial⟩
      · cases h; exact ⟨trivial, q rfl, trivial⟩
      · rename_i pv hw _
        have qs : ∀ j, (callP H (H.prop b.pending) (fun i => mk H (snips i) ρ) n1).2.2 = .ok j → Ready j := by
          intro j e
          cases hp : H.prop b.pending <;> rw [hp] at e
          · cases e; exact trivial
          · exact ihs _ ρ n1 e
          · cases e
        split at h <;> rename_i es <;> rw [es] at qs
        · obtain ⟨-, rfl⟩ := takes_ok h; exact ⟨trivial, trivial, trivial⟩
        · cases h; exact ⟨hw, qs _ rfl, q rfl⟩

theorem handle_ready (H : Host X V) (tf : V → Except V V) (d : Bnd X V) (e : V) (n : Nat) : Ready (handle H tf d e n).inst := by
  unfold handle
  split
  · exact ⟨trivial, trivial, trivial⟩
  · split
    · exact ⟨trivial, trivial, trivial⟩
    · split
      · rename_i em
        refine ⟨trivial, ?_, trivial⟩
        cases hp : H.prop d.b.failed <;> rw [hp] at em
        · cases em; exact trivial
        · exact mk_ready H _ _ _ (by simp only [callP] at em; rw [em])
        · cases em
      · exact ⟨trivial, trivial, trivial⟩

/-- After a round every boundary is ready, unless a boundary around is about to destroy the instance. -/
theorem round_ready (H : Host X V) (tf : V → Except V V) (i : Inst X V) (able : Bool) (n : Nat) :
    Ready (round H tf able i n).inst ∨ (able = true ∧ (round H tf able i n).exc ≠ []) := by
  have own' : ∀ (able : Bool) (d : Bnd X V) (R : Rd X V) (f : Inst X V → Inst X V), (∀ j, Ready j → Ready (f j)) →
      (Ready R.inst ∨ ((able || H.able d.b) = true ∧ R.exc ≠ [])) → Ready (own H d R f).inst ∨ (able = true ∧ (own H d R f).exc ≠ []) := by
    intro able d R f hf h
    unfold own
    split
    · exact .inl ⟨trivial, trivial, trivial⟩
    · rename_i hn
      refine h.imp (hf _) fun ⟨h1, h2⟩ => ⟨?_, h2⟩
      cases hd : H.able d.b
      · simpa [hd] using h1
      · cases hx : R.exc with
        | nil => exact absurd hx h2
        | cons e es => exact absurd hd (hn e es hx)
  induction i generalizing able n with
  | nil | text | run => exact .inl trivial
  | el _ _ _ ih | grp _ _ ih => exact ih able n
  | seq a b iha ihb =>
    simp only [round]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      exact .inr h
    · rename_i h
      have ha : Ready (round H tf able a n).inst := (iha able n).elim id fun ⟨h1, h2⟩ => absurd (bust h1 h2) h
      exact (ihb able _).imp (fun h => ⟨ha, h⟩) fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩
  | bnd d st on off ih1 ih2 =>
    cases st with
    | main =>
      simp only [round]
      exact own' able d _ _ (fun j h => ⟨trivial, h, trivial⟩) (ih1 _ n)
    | failed r =>
      simp only [round]
      exact own' able d _ _ (fun j h => ⟨trivial, h, trivial⟩) (ih1 _ n)
    | fail e => exact .inl (handle_ready ..)
    | onerr v r =>
      simp only [round]
      split
      · exact .inr ⟨rfl, by simp⟩
      · exact (own' _ d _ (.bnd d (.failed r) · .nil) (fun j h => ⟨trivial, h, trivial⟩) (ih1 _ n)).imp id fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩
    | load =>
      simp only [round]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        exact .inr h
      · rename_i h
        have ha : Ready (round H tf able on n).inst := (ih1 able n).elim id fun ⟨h1, h2⟩ => absurd (bust h1 h2) h
        left
        split <;> rename_i em
        · split
          · rename_i ht; obtain ⟨-, rfl⟩ := takes_ok ht; exact ⟨trivial, trivial, trivial⟩
          · exact ⟨trivial, ha, trivial⟩
        · rename_i c
          have hc : Ready c := mk_ready H _ _ _ (by rw [em])
          dsimp only
          split
          · rename_i hw; exact ⟨hw, ha, hc⟩
          · exact ⟨trivial, hc, trivial⟩
    | apart =>
      have h2 := ih2 (able || H.able d.b) n
      simp only [round]
      split
      · exact .inl ⟨trivial, trivial, trivial⟩
      · rename_i hn
        split
        · rename_i hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
          exact .inr hx
        · rename_i hx
          have hc : Ready (round H tf (able || H.able d.b) off n).inst := h2.elim id fun ⟨h1, h2⟩ => by
            cases ha : able
            · cases hd : H.able d.b
              · simp [ha, hd] at h1
              · cases he : (round H tf (able || H.able d.b) off n).exc with
                | nil => exact absurd he h2
                | cons e es => exact absurd hd (hn e es he)
            · exact absurd (bust ha h2) hx
          split
          · rename_i hw
            exact (ih1 able _).imp (fun h => ⟨hw, h, hc⟩) fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩
          · exact .inl ⟨trivial, hc, trivial⟩

theorem drain_ready (H : Host X V) (tf : V → Except V V) (k : Nat) (s : State X V) : Ready (drain H tf (k + 1) s).inst := by
  induction k generalizing s with
  | zero => exact (round_ready H tf s.inst false s.n).elim id fun h => by cases h.1
  | succ k ih => exact ih (s.round H tf)

/-- **svelte-boundary.hydrate.pending: when.** Whatever has happened since `hydrate`, after the next microtask or before the next `flushSync()` returns no boundary has still to create its content, and each boundary that shows its
    `pending` snippet in front of its content waits for async work of this content (`Ready`). -/
theorem pending_ready (H : Host X V) (tf : V → Except V V) (s : State X V) (ops : List (Op V)) (k : Nat) (op : Op V) (hop : op = .micro k ∨ op = .flush k) :
    Ready (runOps H tf s (ops ++ [op])).inst := by
  simp only [runOps, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases hop with rfl | rfl <;> exact drain_ready ..

/-- No async expression is pending. -/
def Idle : Inst X V → Prop
  | .nil | .text .. => True
  | .run .. => False
  | .seq a b => Idle a ∧ Idle b
  | .el _ _ c | .grp _ c => Idle c
  | .bnd _ _ on off => Idle on ∧ Idle off

/-- No boundary shows its `pending` snippet: each shows its content or has failed. -/
def Shown : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Shown a ∧ Shown b
  | .el _ _ c | .grp _ c => Shown c
  | .bnd _ st on off => (match st with
      | .load | .apart => False
      | _ => True) ∧ Shown on ∧ Shown off

theorem idle_waits {i : Inst X V} (h : Idle i) : waits i = false := by
  induction i with
  | nil | text => rfl
  | run => exact h.elim
  | seq a b iha ihb => simp [waits, iha h.1, ihb h.2]
  | el _ _ _ ih | grp _ _ ih => exact ih h
  | bnd _ _ _ _ ih1 _ => exact ih1 h.1

/-- When nothing is pending, the content of every boundary has replaced its snippet. -/
theorem ready_shown {i : Inst X V} (h : Ready i) (hi : Idle i) : Shown i := by
  induction i with
  | nil | text | run => exact trivial
  | seq a b iha ihb => exact ⟨iha h.1 hi.1, ihb h.2 hi.2⟩
  | el _ _ _ ih | grp _ _ ih => exact ih h hi
  | bnd d st on off ih1 ih2 =>
    refine ⟨?_, ih1 h.2.1 hi.1, ih2 h.2.2 hi.2⟩
    have := h.1
    cases st <;> simp_all [idle_waits hi.2]

/-- The promises that the async expressions of the instance wait for settle, all with values that `p` has. -/
def Ends (H : Host X V) (p : V → Bool) : Inst X V → Prop
  | .nil | .text .. => True
  | .run _ _ w => match w with
    | .error _ => True
    | .ok v => p v = true ∧ (match H.thn v with
      | .promise .never | .other .never => False
      | _ => True)
  | .seq a b => Ends H p a ∧ Ends H p b
  | .el _ _ c | .grp _ c => Ends H p c
  | .bnd _ st on off => Ends H p on ∧ match st with
    | .apart => Ends H p off
    | _ => Idle off

/-- Settled work is no longer pending. -/
theorem settle_idle (H : Host X V) (p : V → Bool) (i : Inst X V) (h : Ends H p i) : Idle (settle H p i).1 := by
  have own' : ∀ (d : Bnd X V) (r : Inst X V × List V) (f : Inst X V → Inst X V), Idle (f r.1) → Idle (ownS H d r f).1 := by
    intro d r f h
    unfold ownS
    split
    · exact ⟨trivial, trivial⟩
    · exact h
  induction i with
  | nil | text => exact trivial
  | run o s w =>
    unfold settle
    cases w with
    | error e => exact trivial
    | ok v =>
      obtain ⟨h1, h2⟩ := h
      simp only [h1, ite_true]
      unfold settled
      dsimp only
      repeat' split
      all_goals first | exact trivial | (exfalso; simp_all)
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | el _ _ _ ih | grp _ _ ih => exact ih h
  | bnd d st on off ih1 ih2 =>
    cases st with
    | load => exact ⟨ih1 h.1, h.2⟩
    | apart => exact own' _ _ _ ⟨ih1 h.1, ih2 h.2⟩
    | main | onerr | fail | failed => exact own' _ _ _ ⟨ih1 h.1, h.2⟩

/-- **svelte-boundary.hydrate.pending: the content is shown.** After the next microtask or `flushSync()`, if no async expression is pending (`settle_idle`), every boundary whose `pending` snippet was hydrated has replaced it with its
    content, or has failed. -/
theorem pending_shown (H : Host X V) (tf : V → Except V V) (s : State X V) (ops : List (Op V)) (k : Nat) (op : Op V) (hop : op = .micro k ∨ op = .flush k)
    (hi : Idle (runOps H tf s (ops ++ [op])).inst) : Shown (runOps H tf s (ops ++ [op])).inst :=
  ready_shown (pending_ready H tf s ops k op hop) hi

/-! ## A call that is not made -/

/-- The numbers of the reset functions of the boundaries that show, or have to show, a `failed` snippet, whether they have called `onerror` or not. -/
def ids : Inst X V → List Nat
  | .nil | .text .. | .run .. => []
  | .seq a b => ids a ++ ids b
  | .el _ _ c | .grp _ c => ids c
  | .bnd _ st on off => (match st with
      | .onerr _ r | .failed r => [r]
      | _ => []) ++ (ids on ++ ids off)

/-- A boundary with the reset function number `r` still has to call `f` with `v`. -/
def Due (f v : V) (r : Nat) : Inst X V → Prop
  | .nil | .text .. | .run .. => True
  | .seq a b => Due f v r a ∧ Due f v r b
  | .el _ _ c | .grp _ c => Due f v r c
  | .bnd d st on off => (match st with
      | .onerr v' r' => r' = r → d.b.onerror = f ∧ v' = v
      | .failed r' => r' ≠ r
      | _ => True) ∧ Due f v r on ∧ Due f v r off

theorem new_ids {i : Inst X V} (h : New i) : ids i = [] := by
  induction i with
  | nil | text | run => rfl
  | seq a b iha ihb => simp [ids, iha h.1, ihb h.2]
  | el _ _ _ ih => exact ih h.2
  | grp _ _ ih => exact ih h
  | bnd d st on off ih1 ih2 => cases st <;> simp_all [ids, New]

theorem rs_ids {i : Inst X V} {r : Nat} (h : r ∈ rs i) : r ∈ ids i := by
  induction i with
  | nil | text | run => cases h
  | seq a b iha ihb => simp only [rs, ids, List.mem_append] at h ⊢; exact h.imp iha ihb
  | el _ _ _ ih | grp _ _ ih => exact ih h
  | bnd d st on off ih1 ih2 =>
    simp only [rs, ids, List.mem_append] at h ⊢
    refine h.imp (fun h => ?_) (·.imp ih1 ih2)
    cases st <;> simp_all

theorem tidy_due_none {f v : V} {r : Nat} {i : Inst X V} (t : Tidy i) (h : r ∉ rs i) : Due f v r i := by
  induction i with
  | nil | text | run => trivial
  | seq a b iha ihb => simp only [rs, List.mem_append, not_or] at h; exact ⟨iha t.1 h.1, ihb t.2 h.2⟩
  | el _ _ _ ih | grp _ _ ih => exact ih t h
  | bnd d st on off ih1 ih2 =>
    simp only [rs, List.mem_append, not_or] at h
    refine ⟨?_, ih1 t.2.1 h.2.1, ih2 t.2.2 h.2.2⟩
    cases st with
    | onerr v' r' => intro e; subst e; simp at h
    | failed r' => exact t.1.elim
    | _ => trivial

theorem tidy_due (H : Host X V) {f v : V} {r : Nat} {i : Inst X V} (t : Tidy i) (nd : (rs i).Nodup) (h : (f, v, r) ∈ asks H i) : Due f v r i := by
  induction i with
  | nil | text | run => trivial
  | el _ _ _ ih | grp _ _ ih => exact ih t nd h
  | seq a b iha ihb =>
    obtain ⟨n1, n2, dj⟩ := List.nodup_append.1 nd
    rcases List.mem_append.1 h with h | h
    · exact ⟨iha t.1 n1 h, tidy_due_none t.2 fun m => dj _ (asks_rs H h) _ m rfl⟩
    · exact ⟨tidy_due_none t.1 fun m => dj _ m _ (asks_rs H h) rfl, ihb t.2 n2 h⟩
  | bnd d st on off ih1 ih2 =>
    simp only [rs] at nd
    obtain ⟨-, nd', dj⟩ := List.nodup_append.1 nd
    obtain ⟨n1, n2, dj'⟩ := List.nodup_append.1 nd'
    simp only [asks, List.mem_append] at h
    have here : r ∈ rs on ++ rs off → Due f v r (.bnd d st .nil .nil) := fun m => by
      refine ⟨?_, trivial, trivial⟩
      cases st with
      | onerr v' r' => intro e; subst e; exact absurd rfl (dj _ (by simp) _ m)
      | failed r' => exact t.1.elim
      | _ => trivial
    rcases h with h | h | h
    · have own : r ∉ rs on ++ rs off := fun m => by
        cases st <;> simp at h
        exact dj r (by simp [h.2.2.2]) _ m rfl
      simp only [List.mem_append, not_or] at own
      refine ⟨?_, tidy_due_none t.2.1 own.1, tidy_due_none t.2.2 own.2⟩
      cases st <;> simp at h ⊢
      intro _; exact ⟨h.2.1.symm, h.2.2.1.symm⟩
    · have m := asks_rs H h
      exact ⟨(here (List.mem_append.2 (.inl m))).1, ih1 t.2.1 n1 h, tidy_due_none t.2.2 fun q => dj' _ m _ q rfl⟩
    · have m := asks_rs H h
      exact ⟨(here (List.mem_append.2 (.inr m))).1, tidy_due_none t.2.1 fun q => dj' _ q _ m rfl, ih2 t.2.2 n2 h⟩

/-- What a round does to a boundary with the reset function number `r` that is there after it: it was there before, and if it had a call to make, it has made it, unless a
    boundary around the instance is about to destroy it. -/
def Stays (f v : V) (r : Nat) (able : Bool) (i : Inst X V) (n : Nat) (R : Rd X V) : Prop :=
  n ≤ R.n ∧ (r < n → r ∈ ids R.inst → r ∈ ids i ∧ (Due f v r i → Ev.onerror f v r ∈ R.log ∨ (able = true ∧ R.exc ≠ [])))

theorem own_stays {H : Host X V} {f v : V} {r : Nat} {able : Bool} {d : Bnd X V} {i : Inst X V} {n : Nat} {R : Rd X V}
    (t : Stays f v r (able || H.able d.b) i n R) (g : Inst X V → Inst X V) :
    n ≤ (own H d R g).n ∧ (r < n → r ∈ ids (own H d R g).inst → (own H d R g).inst = g R.inst ∧
      (r ∈ ids R.inst → r ∈ ids i ∧ (Due f v r i → Ev.onerror f v r ∈ (own H d R g).log ∨ (able = true ∧ (own H d R g).exc ≠ [])))) := by
  unfold own
  split
  · exact ⟨t.1, fun _ h => by simp [ids] at h⟩
  · rename_i hn
    refine ⟨t.1, fun hr _ => ⟨rfl, fun h => ?_⟩⟩
    obtain ⟨h1, h2⟩ := t.2 hr h
    refine ⟨h1, fun q => (h2 q).imp id fun ⟨ha, he⟩ => ⟨?_, he⟩⟩
    cases hd : H.able d.b
    · simpa [hd] using ha
    · cases hx : R.exc with
      | nil => exact absurd hx he
      | cons e es => exact absurd hd (hn e es hx)

theorem handle_ids (H : Host X V) (tf : V → Except V V) (d : Bnd X V) (e : V) (n : Nat) : ids (handle H tf d e n).inst = [n] := by
  unfold handle
  split
  · rfl
  · split
    · rfl
    · split <;> rename_i em
      · simp [ids, new_ids (callP_new H _ (fun i => mk H (d.snips i) _) _ (fun i j h => mk_new H _ _ _ h) (congrArg (·.2.2) em))]
      · rfl

theorem round_stays (H : Host X V) (tf : V → Except V V) {f : V} (hf : H.callable f = true) (v : V) (r : Nat) (i : Inst X V) (able : Bool) (n : Nat) :
    Stays f v r able i n (round H tf able i n) := by
  induction i generalizing able n with
  | nil | text | run => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | el _ _ _ ih | grp _ _ ih => exact ih able n
  | seq a b iha ihb =>
    have ta := iha able n
    have tb := ihb able (round H tf able a n).n
    simp only [round]
    split
    · rename_i hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
      refine ⟨ta.1, fun hr h => ⟨?_, fun _ => .inr hx⟩⟩
      simp only [ids, List.mem_append] at h ⊢
      exact h.imp (fun h => (ta.2 hr h).1) id
    · rename_i hx
      refine ⟨Nat.le_trans ta.1 tb.1, fun hr h => ?_⟩
      simp only [ids, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := ta.2 hr h
        exact ⟨.inl h1, fun q => (h2 q.1).imp .inl fun ⟨x, y⟩ => absurd (bust x y) hx⟩
      · obtain ⟨h1, h2⟩ := tb.2 (Nat.lt_of_lt_of_le hr ta.1) h
        exact ⟨.inr h1, fun q => (h2 q.2).imp .inr fun ⟨x, y⟩ => ⟨x, by simp [y]⟩⟩
  | bnd d st on off ih1 ih2 =>
    cases st with
    | main =>
      have t := own_stays (ih1 (able || H.able d.b) n) (.bnd d .main · .nil)
      simp only [round]
      refine ⟨t.1, fun hr h => ?_⟩
      obtain ⟨e, t⟩ := t.2 hr h
      rw [e] at h
      obtain ⟨h1, h2⟩ := t (by simpa [ids] using h)
      exact ⟨by simp [ids, h1], fun q => h2 q.2.1⟩
    | failed r' =>
      have t := own_stays (ih1 (able || H.able d.b) n) (.bnd d (.failed r') · .nil)
      simp only [round]
      refine ⟨t.1, fun hr h => ?_⟩
      obtain ⟨e, t⟩ := t.2 hr h
      rw [e] at h
      simp only [ids, List.append_nil, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | h
      · exact ⟨.inl h, fun q => absurd h.symm q.1⟩
      · exact ⟨.inr (.inl (t h).1), fun q => (t h).2 q.2.1⟩
    | fail e =>
      simp only [round]
      refine ⟨(handle_turn H tf d e n).1, fun hr h => ?_⟩
      rw [handle_ids, List.mem_singleton] at h
      omega
    | onerr v' r' =>
      have t := own_stays (ih1 (able || H.able d.b) n) (.bnd d (.failed r') · .nil)
      rcases ec : callOnerror H d.b.onerror v' r' with ⟨l, o⟩
      -- the call of this boundary
      have made : r = r' → Due f v r (.bnd d (.onerr v' r') on off) → Ev.onerror f v r ∈ l := fun e q => by
        subst e
        obtain ⟨rfl, rfl⟩ := q.1 rfl
        have := callOnerror_calls H d.b.onerror v' r r
        rw [ec, ite_eq_left ⟨rfl, hf⟩] at this
        exact (List.mem_filter.1 (by unfold calls at this; rw [this]; simp)).1
      simp only [round, ec]
      split
      · rename_i heq
        refine ⟨Nat.le_refl _, fun hr h => ⟨?_, fun _ => .inr ⟨rfl, by simp⟩⟩⟩
        simp only [ids, List.append_nil, List.mem_append] at h ⊢
        exact h.imp id .inl
      · rename_i heq _
        cases heq
        refine ⟨t.1, fun hr h => ?_⟩
        obtain ⟨e, t⟩ := t.2 hr h
        rw [e] at h
        simp only [ids, List.append_nil, List.mem_append, List.mem_singleton] at h ⊢
        rcases h with h | h
        · exact ⟨.inl h, fun q => .inl (.inl (made h q))⟩
        · exact ⟨.inr (.inl (t h).1), fun q => ((t h).2 q.2.1).imp .inr fun ⟨x, y⟩ => ⟨x, by simp [y]⟩⟩
    | load =>
      have t := ih1 able n
      have q := mk_quiet H d.cs d.ρ (round H tf able on n).n
      simp only [round]
      split
      · rename_i hx
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
        refine ⟨t.1, fun hr h => ⟨?_, fun _ => .inr hx⟩⟩
        simp only [ids, List.append_nil, List.nil_append, List.mem_append] at h ⊢
        exact .inl (t.2 hr h).1
      · rename_i hx
        have snip : r < n → r ∈ ids (round H tf able on n).inst → r ∈ ids (.bnd d .load on off) ∧ ∀ (l : List (Ev V)) (ex : List V),
            Due f v r (.bnd d .load on off) → Ev.onerror f v r ∈ (round H tf able on n).log ++ l ∨ (able = true ∧ ex ≠ []) := fun hr h => by
          obtain ⟨h1, h2⟩ := t.2 hr h
          exact ⟨by simp [ids, h1], fun l ex q => (h2 q.2.1).elim (fun m => .inl (List.mem_append.2 (.inl m))) fun ⟨x, y⟩ => absurd (bust x y) hx⟩
        split <;> rename_i em <;> rw [em] at q
        · split
          · rename_i ht
            obtain ⟨-, rfl⟩ := takes_ok ht
            exact ⟨Nat.le_trans t.1 q.le, fun _ h => by simp [ids] at h⟩
          · refine ⟨Nat.le_succ_of_le (Nat.le_trans t.1 q.le), fun hr h => ?_⟩
            have hl : n ≤ _ := Nat.le_trans t.1 q.le
            simp only [ids, List.append_nil, List.mem_append, List.mem_singleton] at h
            rcases h with h | h
            · dsimp only at hl; omega
            · exact ⟨(snip hr h).1, (snip hr h).2 _ _⟩
        · have hn := new_ids (mk_new H d.cs d.ρ _ (congrArg (·.2.2) em))
          refine ⟨Nat.le_trans t.1 q.le, fun hr h => ?_⟩
          dsimp only at h
          split at h
          · simp only [ids, hn, List.append_nil, List.nil_append] at h
            exact ⟨(snip hr h).1, (snip hr h).2 _ _⟩
          · simp [ids, hn] at h
    | apart =>
      have t := ih2 (able || H.able d.b) n
      simp only [round]
      split
      · exact ⟨t.1, fun _ h => by simp [ids] at h⟩
      · rename_i hn
        have part : r < n → r ∈ ids (round H tf (able || H.able d.b) off n).inst → r ∈ ids off ∧ (Due f v r (.bnd d .apart on off) →
            Ev.onerror f v r ∈ (round H tf (able || H.able d.b) off n).log ∨ (able = true ∧ (round H tf (able || H.able d.b) off n).exc ≠ [])) := fun hr h => by
          obtain ⟨h1, h2⟩ := t.2 hr h
          refine ⟨h1, fun q => (h2 q.2.2).imp id fun ⟨x, y⟩ => ⟨?_, y⟩⟩
          cases hd : H.able d.b
          · simpa [hd] using x
          · cases hx : (round H tf (able || H.able d.b) off n).exc with
            | nil => exact absurd hx y
            | cons e es => exact absurd hd (hn e es hx)
        split
        · rename_i hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
          refine ⟨t.1, fun hr h => ⟨?_, fun _ => .inr hx⟩⟩
          simp only [ids, List.nil_append, List.mem_append] at h ⊢
          exact h.imp id fun h => (part hr h).1
        · split
          · have t1 := ih1 able (round H tf (able || H.able d.b) off n).n
            refine ⟨Nat.le_trans t.1 t1.1, fun hr h => ?_⟩
            simp only [ids, List.nil_append, List.mem_append] at h ⊢
            rcases h with h | h
            · obtain ⟨h1, h2⟩ := t1.2 (Nat.lt_of_lt_of_le hr t.1) h
              exact ⟨.inl h1, fun q => (h2 q.2.1).imp .inr fun ⟨x, y⟩ => ⟨x, by simp [y]⟩⟩
            · exact ⟨.inr (part hr h).1, fun q => ((part hr h).2 q).imp .inl fun ⟨x, y⟩ => ⟨x, by simp [y]⟩⟩
          · refine ⟨t.1, fun hr h => ?_⟩
            simp only [ids, List.nil_append, List.append_nil, List.mem_append] at h ⊢
            exact ⟨.inr (part hr h).1, (part hr h).2⟩

theorem drain_ids (H : Host X V) (tf : V → Except V V) {f : V} (hf : H.callable f = true) {r : Nat} (k : Nat) {s : State X V} (hr : r < s.n)
    (h : r ∈ ids (drain H tf k s).inst) : r ∈ ids s.inst := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    have t := round_stays H tf hf f r s.inst false s.n
    exact (t.2 hr (ih (Nat.lt_of_lt_of_le hr t.1) h)).1

/-- When no boundary has to call `onerror` with the reset function number `r`, there is no such call later. -/
theorem ops_none (H : Host X V) (tf : V → Except V V) {r : Nat} (ops : List (Op V)) {s : State X V} (nd : (rs s.inst).Nodup) (lt : ∀ r ∈ rs s.inst, r < s.n)
    (hr : r < s.n) (h : r ∉ rs s.inst) : calls r (runOps H tf s ops).log = calls r s.log := by
  have rnd : ∀ (k : Nat) {s : State X V}, (rs s.inst).Nodup → (∀ r ∈ rs s.inst, r < s.n) → r < s.n → r ∉ rs s.inst →
      let s' := drain H tf k s
      (rs s'.inst).Nodup ∧ (∀ r ∈ rs s'.inst, r < s'.n) ∧ r < s'.n ∧ r ∉ rs s'.inst ∧ calls r s'.log = calls r s.log := by
    intro k
    induction k with
    | zero => intro s nd lt hr h; exact ⟨nd, lt, hr, h, rfl⟩
    | succ k ih =>
      intro s nd lt hr h
      have t := round_turn H tf s.inst false s.n nd lt
      obtain ⟨a, b, c, d, e⟩ := ih (s := s.round H tf) (t.sub.nodup nd) (fun r m => Nat.lt_of_lt_of_le (lt r (t.sub.subset m)) t.le) (Nat.lt_of_lt_of_le hr t.le)
        fun m => h (t.sub.subset m)
      refine ⟨a, b, c, d, e.trans ?_⟩
      rcases t.per r hr with p | ⟨_, _, m, -⟩
      · simp only [State.round, calls_append, p, List.append_nil]
      · exact absurd (asks_rs H m) h
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | micro k | flush k =>
      obtain ⟨a, b, c, d, e⟩ := rnd (k + 1) nd lt hr h
      exact (ih a b c d).trans e
    | settle p =>
      obtain ⟨h1, -⟩ := settle_sub H p s.inst
      exact ih (s := step H tf s (.settle p)) (h1.nodup nd) (fun r m => lt r (h1.subset m)) hr fun m => h (h1.subset m)
    | unmount => exact ih (s := step H tf s .unmount) List.nodup_nil (fun _ m => by cases m) hr fun m => by cases m

/-- **svelte-boundary.hydrate.failed-onerror, without a condition.** The first microtask or `flushSync()` after `hydrate` makes the call, once, whatever comes after it; or the boundary is no longer there when it ends, because
    a boundary around it has destroyed it (`ids`), and the call is never made. A hydrated boundary that stays never misses its call. -/
theorem failed_onerror_or_destroyed {H : Host X V} (tf : V → Except V V) (rec : Option Bool) {t : C X V} {Y Y' : List (DNode Unit)} {ρ : Nat → V} {n : Nat} {b : CProps V}
    {snips : Nat → C X V} {cs : C X V} {m : Str} {v : V} {i : Inst X V} (hr : rootOf (claim H t H.env0 Y 0).2.2 = .ok i)
    (h : At H Kept (.bnd b snips cs) ρ (.comment m :: Y') n t H.env0 Y 0) (m1 : m ≠ mC) (m2 : m ≠ mP) (hp : H.parse m = some v) (hc : H.callable b.onerror = true)
    (k : Nat) (op : Op V) (hop : op = .micro k ∨ op = .flush k) :
    let s := step H tf ((hydrate H rec t (.comment mC :: Y)).state i) op
    (∀ ops, calls n (runOps H tf s ops).log = [.onerror b.onerror v n]) ∨ (n ∉ ids s.inst ∧ ∀ ops, calls n (runOps H tf s ops).log = []) := by
  have q := claim_hushed H t H.env0 Y 0
  have e := rootOf_ok hr
  have fr := q.rs i _ e
  have a := at_asks h m1 m2 hp hc e
  rw [hydrate_ok rec hr]
  have hd : step H tf (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i) op =
      drain H tf k (State.round H tf (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i)) := by
    rcases hop with rfl | rfl <;> rfl
  simp only [hd]
  have o : Once H b.onerror v n false (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i) :=
    ⟨fr.1, fun r hr => (fr.2 r hr).2, (fr.2 n (asks_rs H a)).2, by simpa [Hyd.state] using ⟨q.log n, fun f' v' a' => asks_one H fr.1 a a'⟩⟩
  have t1 := round_stays H tf hc v n i false (claim H t H.env0 Y 0).2.1
  obtain ⟨m0, -, o0⟩ := o.round tf
  obtain ⟨m', i1, o1⟩ := o0.drain tf k
  cases m' with
  | true =>
    refine .inl fun ops => ?_
    obtain ⟨m2, i2, o2⟩ := o1.ops tf ops
    have := o2.st
    rw [i2 rfl] at this
    exact this.1
  | false =>
    have gone : n ∉ ids (drain H tf k (State.round H tf (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i))).inst := by
      intro hm
      have h1 := drain_ids H tf hc k o0.num hm
      have ev : Ev.onerror b.onerror v n ∈ (round H tf false i (claim H t H.env0 Y 0).2.1).log :=
        ((t1.2 (fr.2 n (asks_rs H a)).2 h1).2 (tidy_due H (claim_tidy H t _ Y 0 e) fr.1 a)).elim id fun x => by cases x.1
      cases m0 with
      | true => cases i1 rfl
      | false =>
        have c' : Ev.onerror b.onerror v n ∈ calls n (State.round H tf (Hyd.state ⟨(claim H t H.env0 Y 0).1, (claim H t H.env0 Y 0).2.1, .returned i [] none⟩ i)).log :=
          List.mem_filter.2 ⟨List.mem_append.2 (.inr ev), by simp⟩
        rw [o0.st.1] at c'; cases c'
    exact .inr ⟨gone, fun ops => (ops_none H tf ops o1.nodup o1.lt o1.num fun m => gone (rs_ids m)).trans o1.st.1⟩

end SvelteSSR.Pkg16SpecialElements14
