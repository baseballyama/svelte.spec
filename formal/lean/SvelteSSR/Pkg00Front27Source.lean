/-
  Annex D.7 (SvelteSSR), work package 00-front-27: a dispatch by the meaning of the handlers of the source (conformance.runtime.client).

  `client_event_z` speaks about statements of the machine. Here `HA.exZ` is the meaning of a statement of a handler on the whole machine: it
  evaluates an expression as JavaScript does, up to the first exception (`grd`, with `throws_ok` of package 00-front-26), an assignment to
  the reset function of a boundary calls it, and an exception ends the function. `low_enc_ok`: the machine, which runs guards and jumps
  (`encL`, `lowFn`, `execZ`), does the same. `client_event_source_z`: in every state that a component reaches, the functions of the
  stations of an event are functions of the source, and the dispatch does what they mean.
-/
import SvelteSSR.Pkg00Front27Batch

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Evt sub HA encL El Key Station Fields stations fieldsOf passiveTypes)
open SvelteSSR.Pkg00Front26 (W WOk Halt Bnd guardL thrown er vl lowAct lowFn Rho)

set_option autoImplicit false

/-! ## The meaning of a handler -/

/-- Reading an expression changes only what its deriveds have cached. -/
def look (c : CE) (w : W) : W := { w with S := (Pkg00Front22.run c w.S).1 }

/-- What a function has done: the machine, the event, its side effects, and the exception that ended it. -/
structure ResZ where
  w : W
  q : Evt
  evs : List Ev
  err : Option Val

section
variable (env : Env) (r : Rho) (F : Bool → Nat → Val) (pas : Bool)

/-- What the expression `e` throws, if it does (`throws_ok`), and the machine after it was evaluated so far. -/
def probe (e : Exp) (q : Evt) (w : W) : W × Option Val := match er r e with
  | none => (w, none)
  | some g => let c := sub (F q.prevented) (g.close env); (look c w, thrown (Pkg00Front22.run c w.S).2.1.v)

/-- The boundary `b` takes the exception `v` of a derived, and the function goes on; an exception of the teardown functions that run then, which leaves everything, is one of the function. -/
def heldZ (b : Bnd) (v : Val) (q : Evt) (w : W) : ResZ :=
  let a := hold b v w
  match a.1.halt with
  | some (.threw v) => ⟨{ a.1 with halt := none }, q, a.2, some v⟩
  | _ => ⟨a.1, q, a.2, none⟩

/-- **The evaluation of `e`** as far as its exceptions: it throws nothing; or the boundary around the owner of the derived that threw takes the exception, and the function goes on
    (step 4 of sec-handleerror, svelte-boundary.catch.update-outside-derived), or nothing does because the owner is destroyed (`orphan`); or the exception ends the function. -/
def grd (e : Exp) (q : Evt) (w : W) : ResZ :=
  let g := probe env r F e q w
  match g.2 with
  | none => ⟨g.1, q, [], none⟩
  | some v => match heldBy g.1 v with
    | some b => heldZ b v q g.1
    | none => ⟨g.1, q, [], if g.1.orphan v then none else some (Pkg00Front26.plain v)⟩

/-- `k` after `a`, if no exception ended `a` (and the machine is not at its bound). -/
def ResZ.andThen (a : ResZ) (k : W → ResZ) : ResZ := match a.err, a.w.halt with
  | none, none => let b := k a.w; { b with evs := a.evs ++ b.evs }
  | _, _ => a

/-- Its value, if it throws nothing, as an expression of the machine. -/
def vlC (e : Exp) (q : Evt) : CE := sub (F q.prevented) ((vl r e).close env)

/-- An assignment to a variable: a `$state` variable gets the value, and one that has the reset function of a boundary calls it (`act`). An exception
    of the content that `reset()` creates is one of the function. -/
def setZ (s : Src) (c : CE) (q : Evt) (w : W) : ResZ :=
  let a := act (.set s c) w
  match a.1.halt with
  | some (.threw v) => ⟨{ a.1 with halt := none }, q, a.2, some v⟩
  | _ => ⟨a.1, q, a.2, none⟩

/-- `flushSync()`: an exception that leaves the flush is one of the function (sec-flushsync). -/
def flushZ (q : Evt) (w : W) : ResZ :=
  let a := alone syncH w
  match a.1.halt with
  | some (.threw v) => ⟨{ a.1 with halt := none }, q, a.2, some v⟩
  | _ => ⟨a.1, q, a.2, none⟩

mutual
/-- **The meaning of a statement of a handler** on the machine: `HA.ex` of package 00-front-25 with exceptions of expressions and with `reset()`. -/
def exZ : HA → Evt → W → ResZ
  | .log l e, q, w => (grd env r F e q w).andThen fun w => if l = syncL then flushZ q w else
    ⟨look (vlC env r F e q) w, q, [.log none l (Pkg00Front22.run (vlC env r F e q) w.S).2.1.v], none⟩
  | .set x e, q, w => (grd env r F e q w).andThen fun w => match env[(r[x]?.map (·.ix)).getD Pkg00Front26.awaitM]? with
    | some (.get s) => setZ s (vlC env r F e q) q w
    | _ => ⟨w, q, [], none⟩
  | .stop, q, w => ⟨w, { q with stop := true }, [], none⟩
  | .stopNow, q, w => ⟨w, { q with stop := true, now := true }, [], none⟩
  | .prevent, q, w => ⟨w, { q with prevented := q.prevented || !pas }, [], none⟩
  | .fail l, q, w => ⟨w, q, [], some (.num l)⟩
  | .ite c a b, q, w => (grd env r F c q w).andThen fun w =>
    if (Pkg00Front22.run (vlC env r F c q) w.S).2.1.v.truthy then exZL a q (look (vlC env r F c q) w) else exZL b q (look (vlC env r F c q) w)

/-- The meaning of a function: its statements one after the other, until one throws (or the machine is at its bound). -/
def exZL : List HA → Evt → W → ResZ
  | [], q, w => ⟨w, q, [], none⟩
  | h :: hs, q, w =>
    let a := exZ h q w
    match a.err, a.w.halt with
    | none, none => let b := exZL hs a.q a.w; { b with evs := a.evs ++ b.evs }
    | _, _ => a
end
end

mutual
/-- The labels of the logs are below those of the translation, or that of `flushSync()`. -/
def smallH : HA → Bool
  | .log l _ => l < 536870910 || l = syncL
  | .ite _ a b => smallL a && smallL b
  | _ => true

/-- `smallH` of each statement. -/
def smallL : List HA → Bool
  | [] => true
  | h :: hs => smallH h && smallL hs
end

/-! ## The machine does what the source means -/

theorem act_log (l : Nat) (c : CE) (w : W) : act (.log l c) w = (look c w, ownLogs [.log none l (Pkg00Front22.run c w.S).2.1.v]) := by
  have h : act (.log l c) w = (let x := alone (fun w => (Pkg00Front26.callE [.log l c] w).1) w; (x.1, ownLogs x.2)) := rfl
  rw [h]
  simp only [alone, Pkg00Front26.callE, Pkg00Front26.cut_one, runFn, List.isEmpty_nil, ite_true, W.add, W.put, look, List.nil_append, List.filter_cons, List.filter_nil]
  by_cases hl : l = guardL
  · subst hl; simp [ownLogs]
  · simp only [bne_iff_ne, ne_eq, hl, not_false_eq_true, ite_true]

theorem look_lit (v : Val) (w : W) : look (.lit v) w = w := rfl

/-- The outcome of the statements `d` that did `a`, and then of others. -/
def thenZ (d : List CAct) (a : ResZ) (k : Evt → W → OutZ) : OutZ := match a.err, a.w.halt with
  | none, none => let o := k a.q a.w; ⟨o.w, o.q, d ++ o.done, a.evs ++ o.evs, o.err⟩
  | _, _ => ⟨a.w, a.q, d, a.evs, a.err⟩

section
variable {env : Env} {r : Rho} {F : Bool → Nat → Val} {pas : Bool}

theorem low_append (as bs : List Act) : lowFn r (as ++ bs) = lowFn r as ++ lowFn r bs := List.flatMap_append

/-- A jump counts the statements of the source, not their guards. -/
theorem execZ_skip (q : Evt) (w : W) (bs : List CAct) : ∀ as : List Act, (∀ l e, Act.log l e ∈ as → l ≠ guardL) →
    execZ F pas as.length ((lowFn r as).map (Act.close env) ++ bs) q w = execZ F pas 0 bs q w
  | [], _ => rfl
  | a :: as, h => by
    have ih := execZ_skip q w bs as fun l e he => h l e (List.mem_cons_of_mem _ he)
    have guard : ∀ (e : Exp) (n : Nat) (cs : List CAct), execZ F pas (n + 1) ((((er r e).toList.map (Act.log guardL)).map (Act.close env)) ++ cs) q w =
        execZ F pas (n + 1) cs q w := by
      intro e n cs
      cases er r e with
      | none => rfl
      | some g => simp only [Option.toList, List.map_cons, List.map_nil, Act.close, List.cons_append, List.nil_append, execZ, ite_true]
    rw [show lowFn r (a :: as) = lowAct r a ++ lowFn r as from rfl]
    cases a with
    | log l e =>
      have hl := h l e List.mem_cons_self
      simp only [lowAct, List.map_append, List.append_assoc, List.length_cons, guard]
      simp only [List.map_cons, List.map_nil, Act.close, List.cons_append, List.nil_append, execZ, hl, ite_false]
      exact ih
    | set x e =>
      simp only [lowAct, List.map_append, List.append_assoc, List.length_cons, guard]
      simp only [List.map_cons, List.map_nil, Act.close, List.cons_append, List.nil_append]
      split <;> (simp only [execZ]; exact ih)

theorem probe_halt {e : Exp} {q : Evt} {w : W} (h : w.halt = none) : (probe env r F e q w).1.halt = none := by
  unfold probe; split <;> exact h

theorem grd_q (e : Exp) (q : Evt) (w : W) : (grd env r F e q w).q = q := by
  unfold grd heldZ; dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem thenZ_ok {d : List CAct} {a : ResZ} {k : Evt → W → OutZ} (h : a.err = none) (h' : a.w.halt = none) :
    thenZ d a k = ⟨(k a.q a.w).w, (k a.q a.w).q, d ++ (k a.q a.w).done, a.evs ++ (k a.q a.w).evs, (k a.q a.w).err⟩ := by simp only [thenZ, h, h']

theorem thenZ_end {d : List CAct} {a : ResZ} {k : Evt → W → OutZ} (h : ¬(a.err = none ∧ a.w.halt = none)) : thenZ d a k = ⟨a.w, a.q, d, a.evs, a.err⟩ := by
  unfold thenZ; split
  · rename_i h1 h2; exact absurd ⟨h1, h2⟩ h
  · rfl

/-- The guard of a statement. -/
theorem guard_step (e : Exp) (q : Evt) (w : W) (hh : w.halt = none) : ∃ d, ∀ bs, execZ F pas 0 ((((er r e).toList.map (Act.log guardL)).map (Act.close env)) ++ bs) q w =
    thenZ d (grd env r F e q w) fun q w => execZ F pas 0 bs q w := by
  have h0 := probe_halt (env := env) (r := r) (F := F) (e := e) (q := q) hh
  unfold grd
  unfold probe at h0 ⊢
  cases hg : er r e with
  | none => exact ⟨[], fun _ => by simp only [thenZ, hh]; rfl⟩
  | some g =>
    refine ⟨[.log guardL (sub (F q.prevented) (g.close env))], fun bs => ?_⟩
    simp only [hg] at h0
    have ho : ∀ v, ownLogs [.log none guardL v] = [] := fun v => by simp [ownLogs]
    have hg' : guardL ≠ flushM := by decide
    simp only [Option.toList, List.map_cons, List.map_nil, Act.close, List.cons_append, List.nil_append, execZ, hg', ite_false, ite_true, act_log, ho, OutZ.after]
    generalize thrown _ = y
    cases y with
    | none => simp only [thenZ, h0]; rfl
    | some v =>
      dsimp only
      cases hb : heldBy (look (sub (F q.prevented) (g.close env)) w) v with
      | none =>
        dsimp only
        by_cases ho : (look (sub (F q.prevented) (g.close env)) w).orphan v = true
        · simp only [ho, ite_true, thenZ, h0]; rfl
        · simp only [ho]; rfl
      | some b =>
        dsimp only [heldZ]
        cases hx : (hold b v (look (sub (F q.prevented) (g.close env)) w)).1.halt with
        | none => simp only [thenZ, hx]; rfl
        | some y => cases y with
          | threw v => simp only [thenZ, OutZ.caught, hx]
          | depth => simp only [thenZ, OutZ.caught, hx]

/-- The guard of a statement and what follows it. -/
theorem guard_then (e : Exp) (q : Evt) (w : W) (hh : w.halt = none) (X : List CAct) (k : W → ResZ)
    (hk : ∀ w', w'.halt = none → ∃ d, ∀ bs, execZ F pas 0 (X ++ bs) q w' = thenZ d (k w') fun q w => execZ F pas 0 bs q w) :
    ∃ d, ∀ bs, execZ F pas 0 ((((er r e).toList.map (Act.log guardL)).map (Act.close env)) ++ (X ++ bs)) q w =
      thenZ d ((grd env r F e q w).andThen k) fun q w => execZ F pas 0 bs q w := by
  obtain ⟨d, hd⟩ := guard_step (env := env) (r := r) (F := F) (pas := pas) e q w hh
  by_cases h : (grd env r F e q w).err = none ∧ (grd env r F e q w).w.halt = none
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨d', hd'⟩ := hk _ h2
    refine ⟨d ++ d', fun bs => ?_⟩
    rw [hd, thenZ_ok h1 h2, grd_q, hd']
    simp only [ResZ.andThen, h1, h2]
    by_cases h' : (k (grd env r F e q w).w).err = none ∧ (k (grd env r F e q w).w).w.halt = none
    · rw [thenZ_ok h'.1 h'.2]
      refine Eq.trans ?_ (thenZ_ok (a := { k (grd env r F e q w).w with evs := (grd env r F e q w).evs ++ (k (grd env r F e q w).w).evs }) h'.1 h'.2).symm
      simp only [List.append_assoc]
    · rw [thenZ_end h']
      exact (thenZ_end (a := { k (grd env r F e q w).w with evs := (grd env r F e q w).evs ++ (k (grd env r F e q w).w).evs }) h').symm
  · refine ⟨d, fun bs => ?_⟩
    have ha : (grd env r F e q w).andThen k = grd env r F e q w := by
      unfold ResZ.andThen; split
      · rename_i h1 h2; exact absurd ⟨h1, h2⟩ h
      · rfl
    rw [hd, ha, thenZ_end h, thenZ_end h]

theorem flush_ne {n k : Nat} (hk : 0 < k) (hk' : k < 8) : 8 * n + k ≠ flushM := by unfold flushM; omega

theorem label_ne {n k : Nat} (hk : 0 < k) (hk' : k < 8) : 8 * n + k ≠ guardL := by unfold guardL; omega

mutual
theorem enc_labels : ∀ h : HA, smallH h = true → ∀ l e, Act.log l e ∈ h.enc → l ≠ guardL
  | .log n e, hs, l, e', h => by
    simp only [HA.enc, List.mem_singleton, Act.log.injEq] at h
    simp only [smallH, Bool.or_eq_true, decide_eq_true_eq] at hs
    rw [h.1]; unfold guardL; unfold syncL at hs; omega
  | .set .., _, l, e', h => by simp [HA.enc] at h
  | .stop, _, l, e', h | .stopNow, _, l, e', h | .prevent, _, l, e', h => by
    simp only [HA.enc, List.mem_singleton, Act.log.injEq] at h; rw [h.1]; unfold guardL; omega
  | .fail n, _, l, e', h => by
    simp only [HA.enc, List.mem_singleton, Act.log.injEq] at h; rw [h.1]; exact label_ne (by omega) (by omega)
  | .ite c a b, hs, l, e', h => by
    simp only [smallH, Bool.and_eq_true] at hs
    simp only [HA.enc, List.mem_cons, List.mem_append, Act.log.injEq] at h
    rcases h with h | h | h | h
    · rw [h.1]; exact label_ne (by omega) (by omega)
    · exact enc_labelsL a hs.1 l e' h
    · rw [h.1]; exact label_ne (by omega) (by omega)
    · exact enc_labelsL b hs.2 l e' h

theorem enc_labelsL : ∀ hs : List HA, smallL hs = true → ∀ l e, Act.log l e ∈ encL hs → l ≠ guardL
  | [], _, _, _, h => by cases h
  | x :: hs, h, l, e, hm => by
    simp only [smallL, Bool.and_eq_true] at h
    rcases List.mem_append.mp hm with hm | hm
    · exact enc_labels x h.1 l e hm
    · exact enc_labelsL hs h.2 l e hm
end

/-- The machine does for a statement what `a` says. -/
def Means (env : Env) (r : Rho) (F : Bool → Nat → Val) (pas : Bool) (as : List Act) (q : Evt) (w : W) (a : ResZ) : Prop :=
  ∃ d, ∀ bs, execZ F pas 0 ((lowFn r as).map (Act.close env) ++ bs) q w = thenZ d a fun q w => execZ F pas 0 bs q w

/-- A statement that is an operation, whose expression is a literal. -/
theorem means_op {l : Nat} {q q' : Evt} {w : W} {er : Option Val} (hh : w.halt = none) (h : ∀ bs, execZ F pas 0 (.log l (.lit .undef) :: bs) q w =
    match er with
      | some v => ⟨w, q', [.log l (.lit .undef)], [], some v⟩
      | none => (execZ F pas 0 bs q' w).after (.log l (.lit .undef)) []) :
    Means env r F pas [.log l (.lit .undef)] q w ⟨w, q', [], er⟩ := by
  refine ⟨[.log l (.lit .undef)], fun bs => (h bs).trans ?_⟩
  cases er <;> simp only [thenZ, hh] <;> rfl

theorem own_none {l : Nat} (v : Val) (h : l % 8 ≠ 0) : ownLogs [.log none l v] = [] := by simp [ownLogs, h]

mutual
/-- **The translation of a statement keeps its meaning.** -/
theorem low_one : ∀ (h : HA) (q : Evt) (w : W), smallH h = true → w.halt = none → Means env r F pas h.enc q w (exZ env r F pas h q w)
  | .log l e, q, w, hs, hh => by
    simp only [smallH, Bool.or_eq_true, decide_eq_true_eq] at hs
    by_cases hf : l = syncL
    · subst hf
      obtain ⟨d, hd⟩ := guard_then (env := env) (r := r) (F := F) (pas := pas) e q w hh [.log (8 * syncL) ((vl r e).close env)]
        (fun w => if syncL = syncL then flushZ q w else ⟨look (vlC env r F e q) w, q, [.log none syncL (Pkg00Front22.run (vlC env r F e q) w.S).2.1.v], none⟩) (fun w' h' => by
          refine ⟨[.log flushM (vlC env r F e q)], fun bs => ?_⟩
          simp only [List.cons_append, List.nil_append, ite_true, flushZ]
          rw [execZ]
          simp only [show 8 * syncL = flushM from rfl, ite_true]
          rw [show sub (F q.prevented) ((vl r e).close env) = vlC env r F e q from rfl]
          cases hx : (alone syncH w').1.halt with
          | none => simp only [thenZ, hx, OutZ.after]; rfl
          | some y => cases y with
            | threw v => simp only [thenZ, OutZ.caught, hx]
            | depth => simp only [thenZ, OutZ.caught, hx])
      refine ⟨d, fun bs => ?_⟩
      simp only [HA.enc, lowFn, List.flatMap_cons, List.flatMap_nil, List.append_nil, lowAct, List.map_append, List.append_assoc]
      exact hd bs
    have hs : l < 536870910 := hs.resolve_right hf
    have h1 : 8 * l ≠ guardL := by unfold guardL; omega
    have h5 : 8 * l ≠ flushM := by unfold flushM syncL; omega
    have h2 : 8 * l % 8 = 0 := by omega
    have h3 : ∀ v, ownLogs [.log none (8 * l) v] = [.log none l v] := fun v => by
      have : 8 * l < guardL := by unfold guardL; omega
      have h4 : 8 * l / 8 = l := by omega
      simp [ownLogs, this, h4]
    obtain ⟨d, hd⟩ := guard_then (env := env) (r := r) (F := F) (pas := pas) e q w hh [.log (8 * l) ((vl r e).close env)]
      (fun w => if l = syncL then flushZ q w else ⟨look (vlC env r F e q) w, q, [.log none l (Pkg00Front22.run (vlC env r F e q) w.S).2.1.v], none⟩) (fun w' h' => by
        refine ⟨[.log (8 * l) (vlC env r F e q)], fun bs => ?_⟩
        simp only [List.cons_append, List.nil_append, execZ, h1, h5, hf, ite_false, h2, act_log, h3, OutZ.after, thenZ, look, h']
        rfl)
    refine ⟨d, fun bs => ?_⟩
    simp only [HA.enc, lowFn, List.flatMap_cons, List.flatMap_nil, List.append_nil, lowAct, List.map_append, List.append_assoc]
    exact hd bs
  | .set x e, q, w, _, hh => by
    have hc : ∀ w' : W, w'.halt = none → ∃ d, ∀ bs, execZ F pas 0 ([(Act.set ((r[x]?.map (·.ix)).getD Pkg00Front26.awaitM) (vl r e)).close env] ++ bs) q w' =
        thenZ d (match env[(r[x]?.map (·.ix)).getD Pkg00Front26.awaitM]? with
          | some (.get s) => setZ s (vlC env r F e q) q w'
          | _ => ⟨w', q, [], none⟩) fun q w => execZ F pas 0 bs q w := fun w' h' => by
      simp only [Act.close]
      split
      · rename_i s hs
        refine ⟨[.set s (vlC env r F e q)], fun bs => ?_⟩
        rw [hs]
        simp only [List.cons_append, List.nil_append, execZ, setZ]
        rw [show sub (F q.prevented) ((vl r e).close env) = vlC env r F e q from rfl]
        cases hx : (act (.set s (vlC env r F e q)) w').1.halt with
        | none => simp only [thenZ, hx, OutZ.after]; rfl
        | some y => cases y with
          | threw v => simp only [thenZ, OutZ.caught, hx]
          | depth => simp only [thenZ, OutZ.caught, hx]
      · rename_i hs
        refine ⟨[], fun bs => ?_⟩
        split
        · rename_i s h1; exact absurd h1 (hs s)
        · simp only [List.cons_append, List.nil_append, execZ, thenZ, h']
    obtain ⟨d, hd⟩ := guard_then (env := env) (r := r) (F := F) (pas := pas) e q w hh _ _ hc
    refine ⟨d, fun bs => ?_⟩
    simp only [HA.enc, lowFn, List.flatMap_cons, List.flatMap_nil, List.append_nil, lowAct, List.map_append, List.append_assoc]
    exact hd bs
  | .stop, q, w, _, hh => by
    refine means_op (q' := { q with stop := true }) (er := none) hh fun bs => ?_
    simp only [execZ, sub, act_log, look_lit, own_none (l := 1) _ (by decide)]; rfl
  | .stopNow, q, w, _, hh => by
    refine means_op (q' := { q with stop := true, now := true }) (er := none) hh fun bs => ?_
    simp only [execZ, sub, act_log, look_lit, own_none (l := 2) _ (by decide)]; rfl
  | .prevent, q, w, _, hh => by
    refine means_op (q' := { q with prevented := q.prevented || !pas }) (er := none) hh fun bs => ?_
    simp only [execZ, sub, act_log, look_lit, own_none (l := 3) _ (by decide)]; rfl
  | .fail l, q, w, _, hh => by
    have h1 : (8 * l + 4) % 8 = 4 := by omega
    have h2 : (8 * l + 4) / 8 = l := by omega
    refine means_op (q' := q) (er := some (.num l)) hh fun bs => ?_
    simp only [execZ, sub, act_log, look_lit, own_none (l := 8 * l + 4) _ (by omega), label_ne (n := l) (k := 4) (by omega) (by omega), flush_ne (n := l) (k := 4) (by omega) (by omega), ite_false, h1, h2]
  | .ite c a b, q, w, hs, hh => by
    simp only [smallH, Bool.and_eq_true] at hs
    have h1 : ∀ n, (8 * n + 5) % 8 = 5 := fun n => by omega
    have h2 : ∀ n, (8 * n + 5) / 8 = n := fun n => by omega
    have h3 : ∀ n, (8 * n + 6) % 8 = 6 := fun n => by omega
    have h4 : ∀ n, (8 * n + 6) / 8 = n := fun n => by omega
    have l5 := fun n => label_ne (n := n) (k := 5) (by omega) (by omega)
    have l6 := fun n => label_ne (n := n) (k := 6) (by omega) (by omega)
    have m5 : ∀ n, 8 * n + 5 ≠ flushM := fun n => flush_ne (by omega) (by omega)
    have m6 : ∀ n, 8 * n + 6 ≠ flushM := fun n => flush_ne (by omega) (by omega)
    have o5 := fun n v => own_none (l := 8 * n + 5) v (by omega)
    have o6 := fun n v => own_none (l := 8 * n + 6) v (by omega)
    let X : List CAct := .log (8 * ((encL a).length + 1) + 5) ((vl r c).close env) ::
      ((lowFn r (encL a)).map (Act.close env) ++ .log (8 * (encL b).length + 6) (.lit .undef) :: (lowFn r (encL b)).map (Act.close env))
    have hk : ∀ w' : W, w'.halt = none → ∃ d, ∀ bs, execZ F pas 0 (X ++ bs) q w' =
        thenZ d (if (Pkg00Front22.run (vlC env r F c q) w'.S).2.1.v.truthy then exZL env r F pas a q (look (vlC env r F c q) w') else exZL env r F pas b q (look (vlC env r F c q) w'))
          fun q w => execZ F pas 0 bs q w := fun w' h0 => by
      let c1 := vlC env r F c q
      let w1 := look c1 w'
      have hw1 : w1.halt = none := h0
      let j : CAct := .log (8 * (encL b).length + 6) (.lit .undef)
      have start : ∀ bs, execZ F pas 0 (X ++ bs) q w' =
          let o := execZ F pas (if (Pkg00Front22.run c1 w'.S).2.1.v.truthy then 0 else (encL a).length + 1)
            ((lowFn r (encL a)).map (Act.close env) ++ j :: ((lowFn r (encL b)).map (Act.close env) ++ bs)) q w1
          ⟨o.w, o.q, .log (8 * ((encL a).length + 1) + 5) c1 :: o.done, o.evs, o.err⟩ := by
        intro bs
        simp only [X, List.cons_append, List.append_assoc, execZ, l5, m5, ite_false, h1, h2, act_log, o5, OutZ.after]
        rfl
      cases ht : (Pkg00Front22.run c1 w'.S).2.1.v.truthy with
      | true =>
        rw [ite_eq_left rfl]
        change ∃ d, ∀ bs, execZ F pas 0 (X ++ bs) q w' = thenZ d (exZL env r F pas a q w1) fun q w => execZ F pas 0 bs q w
        obtain ⟨da, ha⟩ := low_list a q w1 hs.1 hw1
        cases he : (exZL env r F pas a q w1).err with
        | some v =>
          refine ⟨.log (8 * ((encL a).length + 1) + 5) c1 :: da, fun bs => ?_⟩
          simp only [start, ht, ite_true, ha, thenZ, he]
        | none =>
          cases hw : (exZL env r F pas a q w1).w.halt with
          | some y =>
            refine ⟨.log (8 * ((encL a).length + 1) + 5) c1 :: da, fun bs => ?_⟩
            simp only [start, ht, ite_true, ha, thenZ, he, hw]
          | none =>
            refine ⟨.log (8 * ((encL a).length + 1) + 5) c1 :: (da ++ [j]), fun bs => ?_⟩
            have hj : ∀ q w, execZ F pas 0 (j :: ((lowFn r (encL b)).map (Act.close env) ++ bs)) q w =
                (execZ F pas 0 bs q w).after j [] := fun q w => by
              simp only [j, execZ, sub, l6, m6, ite_false, h3, h4, act_log, look_lit, o6, execZ_skip q w bs (encL b) (enc_labelsL b hs.2)]
            simp only [start, ht, ite_true, ha, thenZ, he, hw, hj, OutZ.after]
            simp [List.append_assoc]
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        change ∃ d, ∀ bs, execZ F pas 0 (X ++ bs) q w' = thenZ d (exZL env r F pas b q w1) fun q w => execZ F pas 0 bs q w
        obtain ⟨db, hb⟩ := low_list b q w1 hs.2 hw1
        refine ⟨.log (8 * ((encL a).length + 1) + 5) c1 :: db, fun bs => ?_⟩
        have hj : execZ F pas ((encL a).length + 1) ((lowFn r (encL a)).map (Act.close env) ++ j :: ((lowFn r (encL b)).map (Act.close env) ++ bs)) q w1 =
            execZ F pas 0 ((lowFn r (encL b)).map (Act.close env) ++ bs) q w1 := by
          have := execZ_skip (env := env) (r := r) (F := F) (pas := pas) q w1 ((lowFn r (encL b)).map (Act.close env) ++ bs)
            (encL a ++ [.log (8 * (encL b).length + 6) (.lit .undef)]) (fun l e h => by
              rcases List.mem_append.mp h with h | h
              · exact enc_labelsL a hs.1 l e h
              · simp only [List.mem_singleton, Act.log.injEq] at h; rw [h.1]; exact l6 _)
          rw [low_append, List.map_append, List.append_assoc, List.length_append] at this
          exact this
        simp only [start, ht, Bool.false_eq_true, ite_false, hj, hb, thenZ]
        split <;> simp
    obtain ⟨d, hd⟩ := guard_then (env := env) (r := r) (F := F) (pas := pas) c q w hh X _ hk
    refine ⟨d, fun bs => ?_⟩
    have := hd bs
    rw [show lowFn r (HA.ite c a b).enc = lowAct r (.log (8 * ((encL a).length + 1) + 5) c) ++ lowFn r (encL a ++ .log (8 * (encL b).length + 6) (.lit .undef) :: encL b) from rfl,
      low_append, show lowFn r (.log (8 * (encL b).length + 6) (.lit .undef) :: encL b) = .log (8 * (encL b).length + 6) (.lit .undef) :: lowFn r (encL b) from rfl]
    simp only [lowAct, List.map_append]
    simp only [List.map_cons, List.map_nil, Act.close, Exp.close]
    simp only [exZ]
    simpa only [X, List.cons_append, List.nil_append, List.append_assoc] using this

theorem low_list : ∀ (hs : List HA) (q : Evt) (w : W), smallL hs = true → w.halt = none → Means env r F pas (encL hs) q w (exZL env r F pas hs q w)
  | [], q, w, _, hh => ⟨[], fun bs => by simp only [encL, lowFn, List.flatMap_nil, List.map_nil, List.nil_append, exZL, thenZ, hh]⟩
  | h :: hs, q, w, hs', hh => by
    simp only [smallL, Bool.and_eq_true] at hs'
    obtain ⟨d, hd⟩ := low_one h q w hs'.1 hh
    have key : ∀ bs, execZ F pas 0 ((lowFn r (encL (h :: hs))).map (Act.close env) ++ bs) q w =
        thenZ d (exZ env r F pas h q w) fun q w => execZ F pas 0 ((lowFn r (encL hs)).map (Act.close env) ++ bs) q w := fun bs => by
      rw [encL, low_append, List.map_append, List.append_assoc, hd]
    cases he : (exZ env r F pas h q w).err with
    | some v => exact ⟨d, fun bs => by rw [key]; simp only [exZL, he, thenZ]⟩
    | none =>
      cases hw : (exZ env r F pas h q w).w.halt with
      | some y => exact ⟨d, fun bs => by rw [key]; simp only [exZL, he, hw, thenZ]⟩
      | none =>
        obtain ⟨d', hd'⟩ := low_list hs (exZ env r F pas h q w).q (exZ env r F pas h q w).w hs'.2 hw
        refine ⟨d ++ d', fun bs => ?_⟩
        rw [key]
        simp only [thenZ, he, hw, hd', exZL]
        split <;> simp [List.append_assoc]
end

/-- **A handler on the machine does what it means** (event.handler.reevaluated, sec-event-attributes-client): the guards and jumps of the machine leave the machine and the
    event as the function of the source does, have its side effects, and end with its exception. -/
theorem low_enc_ok (hs : List HA) (q : Evt) (w : W) (h : smallL hs = true) (hh : w.halt = none) :
    let a := exZL env r F pas hs q w
    let o := execZ F pas 0 ((lowFn r (encL hs)).map (Act.close env)) q w
    o.w = a.w ∧ o.q = a.q ∧ o.evs = a.evs ∧ o.err = a.err := by
  obtain ⟨d, hd⟩ := low_list (env := env) (r := r) (F := F) (pas := pas) hs q w h hh
  have := hd []
  rw [List.append_nil] at this
  simp only [this, thenZ]
  split
  · rename_i h1 _; exact ⟨rfl, rfl, List.append_nil _, h1.symm⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
end

/-! ## The expressions of a handler -/

/-- An expression in which the fields of the event have the values `G`. -/
def put (G : Nat → Val) : Exp → Exp
  | .un f e => if f = Pkg00Front25.mark then match e with
      | .lit (.num k) => .lit (G k)
      | e => .un f (put G e)
    else .un f (put G e)
  | .add a b => .add (put G a) (put G b)
  | .cat a b => .cat (put G a) (put G b)
  | .eq a b => .eq (put G a) (put G b)
  | .cond c a b => .cond (put G c) (put G a) (put G b)
  | e => e

/-- The mark of a field is only in `Fld.exp`. -/
def fields : Exp → Bool
  | .un f e => if f = Pkg00Front25.mark then match e with
      | .lit (.num _) => true
      | _ => false
    else fields e
  | .add a b | .cat a b | .eq a b => fields a && fields b
  | .cond c a b => fields c && fields a && fields b
  | _ => true

theorem put_un (G : Nat → Val) {f : Un} (h : ¬ f = Pkg00Front25.mark) (e : Exp) : put G (.un f e) = .un f (put G e) := by
  rw [put.eq_def]; simp only [h, ite_false]

theorem sub_un (G : Nat → Val) {f : Un} (h : ¬ f = Pkg00Front25.mark) (e : CE) : sub G (.un f e) = .un f (sub G e) := by
  rw [sub.eq_def]; simp only [h, ite_false]

theorem mark_throw : ¬ Un.throw = Pkg00Front25.mark := by unfold Pkg00Front25.mark; simp

theorem andThen_put (G : Nat → Val) (x y : Option Exp) : Pkg00Front26.andThen (x.map (put G)) (y.map (put G)) = (Pkg00Front26.andThen x y).map (put G) := by
  cases x <;> cases y <;> simp [Pkg00Front26.andThen, put]

theorem getD_put (G : Nat → Val) (x : Option Exp) : ((x.map (put G)).getD (.lit .undef)) = put G (x.getD (.lit .undef)) := by cases x <;> rfl

theorem either_put (G : Nat → Val) (c : Exp) (x y : Option Exp) : Pkg00Front26.either (put G c) (x.map (put G)) (y.map (put G)) = (Pkg00Front26.either c x y).map (put G) := by
  cases x <;> cases y <;> simp [Pkg00Front26.either, put]

/-- The translation of an expression and the values of the fields do not disturb each other. -/
theorem low_put (r : Rho) (G : Nat → Val) : ∀ e : Exp, fields e = true → er r (put G e) = (er r e).map (put G) ∧ vl r (put G e) = put G (vl r e) ∧
    fields (vl r e) = true ∧ ∀ g, er r e = some g → fields g = true
  | .lit _, _ => ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  | .var i, _ => by
    simp only [put, Pkg00Front26.er, vl]
    cases r[i]? with
    | none => exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
    | some x =>
      cases hx : x.er with
      | none => simp only [Option.bind_some, hx, Option.map_none]; exact ⟨trivial, rfl, rfl, fun _ h => by cases h⟩
      | some j => simp only [Option.bind_some, hx, Option.map_some]; exact ⟨rfl, rfl, rfl, fun _ h => by cases h; rfl⟩
  | .add a b, h | .cat a b, h | .eq a b, h => by
    simp only [fields, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3, a4⟩ := low_put r G a h.1
    obtain ⟨b1, b2, b3, b4⟩ := low_put r G b h.2
    refine ⟨by simp only [put, Pkg00Front26.er, a1, b1, andThen_put], by simp only [put, vl, a2, b2], by simp only [vl, fields, a3, b3, Bool.and_self], fun g hg => ?_⟩
    exact and_fields a4 b4 g hg
  | .cond c a b, h => by
    simp only [fields, Bool.and_eq_true] at h
    obtain ⟨c1, c2, c3, c4⟩ := low_put r G c h.1.1
    obtain ⟨a1, a2, a3, a4⟩ := low_put r G a h.1.2
    obtain ⟨b1, b2, b3, b4⟩ := low_put r G b h.2
    refine ⟨by simp only [put, Pkg00Front26.er, c1, c2, a1, b1, either_put, andThen_put], by simp only [put, vl, c2, a2, b2], by simp only [vl, fields, a3, b3, c3, Bool.and_self], fun g hg => ?_⟩
    refine and_fields c4 (fun g hg => ?_) g hg
    cases ha : er r a <;> cases hb : er r b <;> rw [ha, hb] at hg <;> cases hg <;> simp only [Option.getD, fields, c3, Bool.true_and, Bool.and_true]
    · exact b4 _ hb
    · exact a4 _ ha
    · rw [a4 _ ha, b4 _ hb]; rfl
  | .un f e, h => by
    by_cases hf : f = Pkg00Front25.mark
    · subst hf
      simp only [fields, ite_true] at h
      split at h
      · exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
      · cases h
    · simp only [fields, hf, ite_false] at h
      obtain ⟨e1, e2, e3, e4⟩ := low_put r G e h
      by_cases ht : f = .throw
      · subst ht
        refine ⟨?_, by rw [put_un G mark_throw]; rfl, rfl, fun g hg => ?_⟩
        · rw [put_un G mark_throw]; simp only [Pkg00Front26.er, e1, e2, ← andThen_put, Option.map_some, put_un G mark_throw]
        · refine and_fields e4 (fun g hg => ?_) g hg
          cases hg; simp only [fields, mark_throw, ite_false, e3]
      · have h1 : ∀ e, er r (.un f e) = er r e := fun e => by cases f <;> first | rfl | exact absurd rfl ht
        have h2 : ∀ e, vl r (.un f e) = .un f (vl r e) := fun e => by cases f <;> first | rfl | exact absurd rfl ht
        rw [put_un G hf]
        simp only [h1, h2, e1, e2, put_un G hf, fields, hf, ite_false, e3]
        exact ⟨trivial, trivial, trivial, e4⟩
where
  and_fields {x y : Option Exp} (hx : ∀ g, x = some g → fields g = true) (hy : ∀ g, y = some g → fields g = true) :
      ∀ g, Pkg00Front26.andThen x y = some g → fields g = true := by
    intro g hg
    cases x with
    | none => exact hy g hg
    | some a => cases y with
      | none => cases hg; exact hx _ rfl
      | some b => cases hg; simp only [fields, hx _ rfl, hy _ rfl, Bool.and_self]

/-- The scope has no field of an event in it: its variables are those of the component. -/
def Plain (env : Env) : Prop := ∀ G : Nat → Val, ∀ c ∈ env, sub G c = c

theorem sub_close {env : Env} (h : Plain env) (G : Nat → Val) : ∀ e : Exp, fields e = true → sub G (e.close env) = (put G e).close env
  | .lit _, _ => rfl
  | .var i, _ => by
    simp only [put, Exp.close]
    cases hi : env[i]? with
    | none => rfl
    | some c => exact h G c (List.mem_of_getElem? hi)
  | .add a b, hf | .cat a b, hf | .eq a b, hf => by
    simp only [fields, Bool.and_eq_true] at hf
    simp only [Exp.close, sub, put, sub_close h G a hf.1, sub_close h G b hf.2]
  | .cond c a b, hf => by
    simp only [fields, Bool.and_eq_true] at hf
    simp only [Exp.close, sub, put, sub_close h G c hf.1.1, sub_close h G a hf.1.2, sub_close h G b hf.2]
  | .un f e, hf => by
    by_cases hm : f = Pkg00Front25.mark
    · subst hm
      simp only [fields, ite_true] at hf
      split at hf
      · simp only [Exp.close, sub, put, ite_true]
      · cases hf
    · simp only [fields, hm, ite_false] at hf
      rw [put_un G hm, Exp.close, sub_un G hm, sub_close h G e hf]; rfl

/-- **What an expression of a handler gives** (sec-svelte-boundary, event.handler.reevaluated): with the current values of the signals and of the fields of the event it throws the
    exception that JavaScript throws first, or has its value (`evE` of package 00-front-26). What `grd` makes of the
    exception depends on the owner of the derived that threw it. -/
theorem value_ok {env : Env} {r : Rho} (F : Bool → Nat → Val) {e : Exp} (hf : fields e = true) (hp : Plain env) (q : Evt) {w : W} (hw : Wf w.S)
    (hr : Pkg00Front26.RhoOk (probe env r F e q w).1.S env r) (hr' : Pkg00Front26.RhoOk (look (vlC env r F e q) (probe env r F e q w).1).S env r) : match (probe env r F e q w).2 with
    | some v => Pkg00Front26.evE (probe env r F e q w).1.S env r (put (F q.prevented) e) = .error v
    | none => Pkg00Front26.evE (look (vlC env r F e q) (probe env r F e q w).1).S env r (put (F q.prevented) e) =
        .ok (Pkg00Front22.run (vlC env r F e q) (probe env r F e q w).1.S).2.1 := by
  obtain ⟨p1, p2, p3, p4⟩ := low_put r (F q.prevented) e hf
  have hv : vlC env r F e q = (vl r (put (F q.prevented) e)).close env := by unfold vlC; rw [sub_close hp _ _ p3, p2]
  have key : ∀ S, Pkg00Front26.RhoOk S env r → Pkg00Front26.thOf S env (er r (put (F q.prevented) e)) = none →
      Pkg00Front26.evE S env r (put (F q.prevented) e) = .ok (pv S (vlC env r F e q)) := fun S hS hn => by
    rw [(Pkg00Front26.throws_ok hS _).2, hn, hv]; rfl
  cases hg : er r e with
  | none =>
    have h1 : probe env r F e q w = (w, none) := by unfold probe; rw [hg]
    rw [h1] at hr' ⊢
    have h := run_ok (e := vlC env r F e q) hw
    show _ = Except.ok (Pkg00Front22.run (vlC env r F e q) w.S).2.1
    rw [← h.val]; exact key _ hr' (by rw [p1, hg]; rfl)
  | some g =>
    have hc : sub (F q.prevented) (g.close env) = (put (F q.prevented) g).close env := sub_close hp _ _ (p4 g hg)
    have h1 : probe env r F e q w = (look ((put (F q.prevented) g).close env) w,
        thrown (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).2.1.v) := by unfold probe; rw [hg]; simp only [hc]
    have h := run_ok (e := (put (F q.prevented) g).close env) hw
    have hw1 := h.step.wf hw
    have ht : Pkg00Front26.thOf (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1 env (er r (put (F q.prevented) e)) =
        thrown (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).2.1.v := by rw [p1, hg, ← h.val]; rfl
    rw [h1] at hr hr' ⊢
    cases hx : thrown (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).2.1.v with
    | some v =>
      show Pkg00Front26.evE (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1 env r (put (F q.prevented) e) = _
      refine (Pkg00Front26.throws_ok hr _).2.trans ?_
      show Pkg00Front26.res (Pkg00Front26.thOf (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1 env _) _ = _
      rw [ht, hx]; rfl
    | none =>
      have h' := run_ok (e := vlC env r F e q) hw1
      have e1 : pv (Pkg00Front22.run (vlC env r F e q) (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1).1 ((put (F q.prevented) g).close env) =
          pv (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1 ((put (F q.prevented) g).close env) :=
        (pv_congr fun c hc => by
          obtain ⟨n, hn⟩ := h.sigs c hc
          have := h'.step.same (h.held _ hn).2
          exact ⟨this.1, this.2.1⟩).1
      show _ = Except.ok (Pkg00Front22.run (vlC env r F e q) (Pkg00Front22.run ((put (F q.prevented) g).close env) w.S).1).2.1
      rw [← h'.val]
      exact key _ hr' (by rw [p1, hg]; exact (congrArg (fun x : V => thrown x.v) (e1.trans h.val)).trans hx)

end SvelteSSR.Pkg00Front27
