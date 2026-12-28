/-
  Annex D.7 (SvelteSSR), work package 00-front-26: whole runs with promises and exceptions on the client (conformance.runtime.client).
-/
import SvelteSSR.Pkg00Front22Hydrate
import SvelteSSR.Pkg00Front22Mount
import SvelteSSR.Pkg00Front26

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Every step keeps the tree good -/

theorem todo_ok (u : Bool) (S : Sto) {m : Mk} (hr : ∀ r, ∃ b, m.r r = { r with x := { r.x with todo := b } })
    (hb : ∀ r, ∃ b, m.b r = { r with x := { r.x with todo := b } }) (he : ∀ x, ∃ b, m.e x = { x with x := { x.x with todo := b } }) :
    MkOk u u S S m := by
  refine ⟨fun e r h => ?_, fun e r h => ?_, fun p x h => ?_⟩
  · obtain ⟨b, hb⟩ := hr r; rw [hb]; exact ⟨⟨h.same, h.hist, h.held⟩, rfl, rfl⟩
  · obtain ⟨b, hb⟩ := hb r; rw [hb]; exact ⟨⟨h.same, h.hist, h.held⟩, rfl⟩
  · obtain ⟨b, hb⟩ := he x; rw [hb]; exact ⟨⟨h.kind, h.known, h.ran, h.held, h.last⟩, rfl⟩

theorem aim_ok (u : Bool) (S : Sto) (s : Src) : MkOk u u S S (aimM s) :=
  todo_ok u S (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩

theorem wake_ok (S : Sto) (s : Spec) : MkOk true true S S (wakeM s) := by
  have h0 := todo_ok true S (m := todoM false) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
  refine ⟨h0.r, h0.b, fun pre x h => ?_⟩
  simp only [wakeM]
  split
  · refine ⟨⟨h.kind, ?_, fun hd => h.ran (open_st hd), fun q => ?_, fun hr => ?_⟩, rfl⟩
    · simp only [open_deps]; exact h.known
    · simp only [open_deps]; exact h.held (open_quiet ⟨q.1, by simp⟩)
    · obtain ⟨S0, a, b, c⟩ := h.last hr
      exact ⟨S0, a, b, by simp only [open_deps]; exact c⟩
  · exact h0.e pre x h

variable {t : Tm} {u : Bool}

theorem wr_ok {p : Phase} (hp : p = .user → u = true) (s : Src) (v : Val) {m : M} (h : Inv u t m) : Inv u t (wr p s v m) := by
  have g := set_step (c := .get s) rfl ⟨v, none⟩ h.wf
  exact inv_map h (g.wf h.wf) (mark_ok hp h.wf g) (keep_gets g fun c hc => by cases set_ws hc; exact ⟨s, rfl⟩)

theorem go_ok {p : Phase} (hp : p = .user → u = true) : ∀ (n : Nat) {m : M}, Inv u t m → Inv u t (go p n m).1
  | 0, _, h => h
  | n + 1, m, h => by
    simp only [go]
    split
    · exact h
    · rename_i q hq; exact go_ok hp n (step_inv h hq hp)

theorem switch_ok {p : Phase} (hp : p = .user → u = true) (ws : List (Src × Val)) (s : Src) {m : M} (h : Inv u t m) :
    Inv u t (switch p ws s m).1 := by
  have h1 : Inv u t (ws.foldl (fun m x => wr p x.1 x.2 m) m) := by
    clear s
    induction ws generalizing m with
    | nil => exact h
    | cons x xs ih => exact ih (wr_ok hp x.1 x.2 h)
  exact go_ok hp _ (inv_map h1 h1.wf (aim_ok u _ s) fun _ _ _ => rfl)

/-- **What every step keeps**: the signals are consistent and the tree is good (`Inv` of package 00-front-22). -/
abbrev WOk (u : Bool) (t : Tm) (w : W) : Prop := Inv u t w.m

@[simp] theorem push_m (w : W) (x : Task) : (w.push x).m = w.m := rfl
@[simp] theorem add_m (w : W) (x : List Ev) : (w.add x).m = w.m := rfl
@[simp] theorem at_m (w : W) (m : M) : (w.at m).m = ⟨m.S.sync m.t, m.t⟩ := rfl
@[simp] theorem put_m (w : W) (m : M) : (w.put m).m = m := rfl
@[simp] theorem ensure_m (w : W) : w.ensure.m = w.m := by unfold W.ensure; split; · rfl
                                                          · dsimp only; split <;> rfl
@[simp] theorem listen_m (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).m = w.m := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

/-- The lists of [[Reactions]] do not matter for `Inv`. -/
theorem at_ok {m : M} (h : Inv u t m) : Inv u t ⟨m.S.sync m.t, m.t⟩ := inv_sync h

theorem takes_ok {p : Phase} (hp : p = .user → u = true) (b : Bnd) (v : Val) {w : W} (h : WOk u t w) : WOk u t (takes p b v w) :=
  at_ok (switch_ok hp _ _ h)

theorem raise_ok {p : Phase} (hp : p = .user → u = true) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w : W}
    (h : WOk u t w) : WOk u t (raise p o no ex P v w) := by
  unfold raise; split
  · exact h
  · exact takes_ok hp _ _ h

theorem fold_ok {α : Type} {f : W → α → W} (hf : ∀ w x, WOk u t w → WOk u t (f w x)) : ∀ (xs : List α) {w : W}, WOk u t w → WOk u t (xs.foldl f w)
  | [], _, h => h
  | x :: xs, w, h => fold_ok hf xs (hf w x h)

theorem hear_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : ∀ o evs w, WOk u t w → WOk u t (f o evs w))
    (hy : Bool) {w : W} (x : Path × Val) (h : WOk u t w) : WOk u t (hear f hy p w x) := by
  unfold hear
  split
  · split
    · show Inv u t (W.listen _ _ _ _).m
      rw [listen_m]; exact h
    · dsimp only
      split
      · exact h
      · split
        · exact wr_ok hp _ _ (wr_ok hp _ _ (m := ⟨w.S, w.t⟩) h)
        · exact hf _ _ _ (at_ok (switch_ok hp _ _ (m := ⟨w.S, w.t⟩) h))
  · exact h

theorem deed_ok {p : Phase} (hp : p = .user → u = true) {f : Nd → List Ev → W → W} (hf : ∀ o evs w, WOk u t w → WOk u t (f o evs w))
    (hy : Bool) (news : List Bnd) {w : W} (e : Ev) (h : WOk u t w) : WOk u t (deed f hy p news w e) := by
  unfold deed
  split
  · split
    · split
      · exact takes_ok hp _ _ h
      · exact h
    · split
      · exact hear_ok hp hf hy _ h
      · exact h
  · exact h

theorem absorb_ok (hy : Bool) {p : Phase} (hp : p = .user → u = true) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) {w : W},
    WOk u t w → WOk u t (absorb hy p k o no evs w)
  | 0, _, _, _, _, h => h
  | k + 1, o, no, evs, w, h => by
    simp only [absorb]
    split
    · exact h
    · have h1 : ∀ (news : List Bnd) (xs : List Ev) (w : W), WOk u t w → WOk u t (xs.foldl (deed (fun o evs w => absorb hy p k o none evs w) hy p news) w) :=
        fun news xs w => fold_ok (fun w e hw => deed_ok hp (fun o evs w hw => absorb_ok hy hp k o none evs hw) hy news e hw) xs
      split
      · exact raise_ok hp _ _ _ _ _ (h1 _ _ _ h)
      · exact h1 _ _ _ h

theorem visitsE_ok : ∀ (n : Nat) (w : W) (c : List Spec) (a : Bool), WOk false t w → WOk false t (visitsE n w c a).1
  | 0, _, _, _, h => h
  | n + 1, w, c, a, h => by
    simp only [visitsE]
    split
    · exact h
    · rename_i q hq
      have h1 := at_ok (step_inv (p := .trav) h hq (by simp))
      split
      · exact absorb_ok false (by simp) _ _ _ _ h1
      · exact visitsE_ok n _ _ _ h1

/-- The rounds: if they end without an exception, nothing in the tree waits outside of the branches that are skipped. -/
theorem roundsE_ok : ∀ (n : Nat) {w : W}, WOk false t w → WOk false t (roundsE n w).1 ∧ ((roundsE n w).1.halt = none → (roundsE n w).1.t.waitT = false)
  | 0, w, h => ⟨h, by simp [roundsE]⟩
  | n + 1, w, h => by
    have h1 : WOk false t (visitsE w.t.size { w with t := resN (w.t.any fun _ x => x.busy) w.t } [] false).1 :=
      visitsE_ok _ _ _ _ ⟨h.wf, res_good t [] [] w.t _ h.good⟩
    simp only [roundsE]
    split
    · rename_i hh; exact ⟨h1, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact roundsE_ok n h1
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact ⟨h1, fun _ => hc.2⟩

/-- A function that throws nothing runs to its end. -/
theorem cutFn_all : ∀ (as : List CAct) (S : Sto), (cutFn as S).2 = none → (cutFn as S).1 = as
  | [], _, _ => rfl
  | .log l e :: as, S, h => by
    simp only [cutFn] at h ⊢
    split at h
    · cases h
    · exact congrArg _ (cutFn_all as _ h)
  | .set s e :: as, S, h => by simp only [cutFn] at h ⊢; exact congrArg _ (cutFn_all as _ h)
  | .skip :: as, S, h => by simp only [cutFn] at h ⊢; exact congrArg _ (cutFn_all as _ h)

theorem eagerE_ok : ∀ (n : Nat) (o : List BName) {w : W}, WOk true t w → WOk true t (eagerE n o w)
  | 0, _, _, h => h
  | n + 1, o, w, h => by
    simp only [eagerE]
    split
    · exact h
    · split
      · exact eagerE_ok n _ (raise_ok (fun _ => rfl) _ _ _ _ _ h)
      split
      · rename_i s _
        exact eagerE_ok n _ (absorb_ok false (fun _ => rfl) _ _ _ _ (at_ok (go_ok (fun _ => rfl) 1
          (inv_map h h.wf (wake_ok w.S s) fun _ _ _ => rfl))))
      · split
        · exact h
        · split
          · exact h
          · rename_i q hq
            exact eagerE_ok n _ (absorb_ok false (fun _ => rfl) _ _ _ _ (at_ok (step_inv (p := .user) h hq fun _ => rfl)))

theorem turnE_ok (s : Spec) {w : W} (h : WOk true t w) : WOk true t (turnE w s) := by
  unfold turnE
  split
  · exact h
  split
  · exact h
  rename_i x hf
  obtain ⟨hx, hs⟩ := find_mem s t [] [] w.t x h.good hf
  have hw : Wf w.S := h.wf
  obtain ⟨d0, _, _⟩ : Step [] w.S (dec x.e x.x w.S).1 ∧ _ := dec_ok hw hx.known
  have d1 := d0.then (sync_step (dec x.e x.x w.S).1 w.t)
  have hw1 := d1.wf hw
  dsimp only
  split
  · exact at_ok (turn_ok h s).1
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hc
  have hk : s.k ≠ .pre := fun hk => by have := hx.kind.mp (hs ▸ hk); cases this
  obtain ⟨f1, f2, f3, _⟩ := runFn_ok (some s.t) true (cutFn s.fn ((dec x.e x.x w.S).1.sync w.t)).1 _ hw1
  have key : ∀ o w', WOk true t w' → WOk true t { eagerE (eagers w') o w' with t := (eagerE (eagers w') o w').t.map calmM } := fun o w' h' =>
    have e := eagerE_ok (eagers w') o h'
    inv_map e e.wf (calm_ok _) fun _ _ _ => rfl
  refine key _ _ ?_
  split
  · rename_i hn
    have he : x.e = fnExp s.fn := by rw [← hs]; rfl
    rw [cutFn_all _ _ hn] at f1 f2 f3 ⊢
    refine at_ok (inv_map h (f1.wf hw1) (with_ok (mark_after hw1 d1 f1) hk ?_) fun c ha hc => ?_)
    · refine ⟨by simp [hk], fun d hd => ?_, fun _ => rfl, fun q => self_ok (keep_clean (q.2 rfl)), fun _ => ⟨_, hw1, f1.grow, by simp only [depsOf, hk, ite_false]⟩⟩
      by_cases hu : s.k = .user
      · exact f2 d (by simpa only [hu, ite_true] using hd)
      · simp only [hu, ite_false] at hd; cases hd
    · exact (keep_gets f1 f3 c ha hc).trans (by rw [src_kept d1 hc (by simp)])
  · refine raise_ok (fun _ => rfl) _ _ _ _ _ ?_
    exact at_ok (inv_map h (f1.wf hw1) (mark_after hw1 d1 f1) fun c ha hc => (keep_gets f1 f3 c ha hc).trans (by rw [src_kept d1 hc (by simp)]))

theorem open_inv {w : W} (h : WOk true t w) : WOk false t { w with t := w.t.map openM } := inv_map h h.wf (open_ok _) fun _ _ _ => rfl

theorem batchE_ok (k : Nat) {w : W} (h : WOk true t w) : WOk true t (batchE k w) := by
  have h1 := (roundsE_ok k (open_inv h)).1
  simp only [batchE]
  split
  · exact inv_true h1
  · exact fold_ok (fun w s => turnE_ok s) _ (at_ok (inv_true (m := ⟨_, _⟩) ⟨h1.wf, com_good t [] [] _ h1.good⟩))

/-- **A flush** (sec-flushbatch): when it ends without an exception, there is no batch and nothing waits. -/
theorem flushE_ok (r : Nat) : ∀ (k : Nat) {w : W}, WOk true t w → WOk true t (flushE r k w) ∧
    ((flushE r k w).halt = none → (flushE r k w).batch = false ∧ (flushE r k w).t.waits = false)
  | 0, w, h => by
    simp only [flushE]; split
    · exact ⟨h, by simp⟩
    · rename_i hw; exact ⟨h, fun _ => ⟨rfl, by simpa using hw⟩⟩
  | k + 1, w, h => by
    simp only [flushE]; split
    · rename_i hh; exact ⟨h, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact flushE_ok r k (batchE_ok r h)
      · rename_i hw; exact ⟨h, fun _ => ⟨rfl, by simpa using hw⟩⟩

theorem idle_at {m : M} {S' : Sto} (h : Inv true t m) (k : Step [] m.S S') : Inv true t ⟨S', m.t⟩ := by
  have := inv_map h (k.wf h.wf) (idle_ok k) (keep_gets k (by simp))
  rwa [map_id] at this

theorem callE_ok (fn : List CAct) {w : W} (h : WOk true t w) : WOk true t (callE fn w).1 := by
  obtain ⟨g1, _, g3, _⟩ := runFn_ok none true (cutFn fn w.S).1 w.S h.wf
  simp only [callE]
  split
  · rename_i he
    rw [List.isEmpty_iff.mp he] at g1
    exact idle_at h g1
  · exact inv_map h (g1.wf h.wf) (mark_ok (by simp) h.wf g1) (keep_gets g1 g3)

theorem reveal_ok (no : Option Path) (b : Bnd) (i : Nat) {w : W} (h : WOk true t w) : WOk true t (reveal no b i w) :=
  absorb_ok false (by simp) _ _ _ _ (at_ok (switch_ok (by simp) _ _ h))

theorem ens_ok {w : W} (h : WOk u t w) : WOk u t w.ensure := by show Inv u t _; rw [ensure_m]; exact h

theorem task_ok {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (k : Nat) (x : Task) {w : W} (h : WOk true t w) : WOk true t (task f k w x) := by
  unfold task
  split
  · exact h
  split
  · split
    · exact (flushE_ok k k h).1
    · exact h
  · split
    · split
      · exact hf _ (absorb_ok false (by simp) _ _ _ _ (at_ok (switch_ok (by simp) _ _ h)))
      · exact h
    · exact h
  · split
    · exact reveal_ok _ _ _ h
    · exact h
  · split
    · exact h
    · rename_i v _ b _
      have h1 : WOk true t (w.ensure.at (wr .out b.err v w.m)) := at_ok (wr_ok (by simp) _ _ h)
      cases b.onerror with
      | none =>
        dsimp only
        split
        · exact reveal_ok _ _ _ h1
        · exact h1
      | some fn =>
        dsimp only
        have h2 := callE_ok fn h1
        split
        · exact raise_ok (by simp) _ _ _ _ _ h2
        · split
          · exact reveal_ok _ _ _ h2
          · exact h2

theorem drain_ok {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (k : Nat) {w : W} (h : WOk true t w) : WOk true t (drain f k w) := fold_ok (fun _ x => task_ok hf k x) _ h

/-- **What `flushSync()` leaves**: no task and no batch, unless an exception left it. -/
theorem syncE_ok (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → WOk true t (syncE k n w) ∧
    ((syncE k n w).halt = none → (syncE k n w).tasks = [] ∧ (syncE k n w).batch = false)
  | 0, w, h => by
    simp only [syncE]; split
    · rename_i hc; simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc; exact ⟨h, fun _ => hc⟩
    · exact ⟨h, by simp⟩
  | n + 1, w, h => by
    simp only [syncE]; split
    · rename_i hh; exact ⟨h, fun h => by rw [h] at hh; cases hh⟩
    · split
      · exact syncE_ok k n (drain_ok (f := id) (fun _ h => h) k h)
      · rename_i ht
        split
        · exact syncE_ok k n (flushE_ok k k h).1
        · rename_i hb; exact ⟨h, fun _ => ⟨by simpa using ht, by simpa using hb⟩⟩

theorem flushSync_ok (k : Nat) {w : W} (h : WOk true t w) : WOk true t (flushSync k w) ∧
    ((flushSync k w).halt = none → (flushSync k w).tasks = [] ∧ (flushSync k w).batch = false) := syncE_ok k k (w := { w with sync := true }) h

theorem arrive_ok (a : Awt) (ok : Bool) (v : Val) {w : W} (h : WOk true t w) : WOk true t (arrive a ok v w) := by
  have h1 := absorb_ok false (p := .out) (by simp) deepest w.t none (switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m).2
    (w := w.ensure.at (switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m).1) (at_ok (switch_ok (by simp) _ _ h))
  have key : ∀ (b : Bool) (w' : W), WOk true t w' → WOk true t (if b then w' else raise .out w'.t none [] a.L v w') := fun b w' h => by
    split
    · exact h
    · exact raise_ok (by simp) _ _ _ _ _ h
  exact key _ _ h1

theorem settledE_ok (k n : Nat) (L : Path) (i : Nat) {w : W} (h : WOk true t w) : WOk true t (settled k n L i w) := by
  unfold settled
  split
  · split
    · exact h
    · rename_i a _ ok v _ _ _ _
      exact (flushSync_ok k (w := { arrive a ok v (w.finish L) with halt := none }) (arrive_ok a ok v (w := w.finish L) h)).1
  · exact h

theorem microE_ok (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → WOk true t (microE k n w)
  | 0, w, h => by simp only [microE]; split <;> exact h
  | n + 1, w, h => by
    simp only [microE]; split
    · exact h
    · split
      · exact h
      · exact microE_ok k n (settledE_ok _ _ _ _ h)
      · split
        · exact microE_ok k n (drain_ok (f := flushSync k) (fun _ h => (flushSync_ok k h).1) k h)
        · exact microE_ok k n h

theorem reset_ok (b : Bnd) {w : W} (h : WOk true t w) : WOk true t (reset b w) := by
  unfold reset; split
  · exact reveal_ok _ _ _ (at_ok (switch_ok (by simp) _ _ h))
  · exact h

theorem handler_ok : ∀ (as : List CAct) {w : W}, WOk true t w → WOk true t (handler as w)
  | [], _, h => h
  | a :: as, w, h => by
    simp only [handler]; split
    · exact h
    · split
      · split
        · exact handler_ok as (reset_ok _ h)
        · exact handler_ok as (callE_ok _ h)
      · exact handler_ok as (callE_ok _ h)

/-- **Every operation keeps the state good**, also one that ends with an exception. -/
theorem op_okE (o : OpE) {w : W} (h : WOk true t w) : WOk true t (o.run w) := by
  unfold OpE.run
  split
  · exact h
  split
  · exact (flushSync_ok _ h).1
  · exact microE_ok _ _ h
  · split <;> exact h
  · split <;> exact h
  · split
    · exact h
    · exact wr_ok (by simp) _ _ h
  · split
    · exact handler_ok _ h
    · exact h

theorem runE_ok : ∀ (os : List OpE) {w : W}, WOk true t w → WOk true t (runE os w).1
  | [], _, h => h
  | o :: os, w, h => runE_ok os (op_okE o (w := { w with evs := [] }) h)

theorem begin_ok (hy : Bool) (h : Src) {S : Sto} {n : Nd} (evs : List Ev) (g : Inv true t ⟨S, n⟩) : WOk true t (begin hy h S n evs) := by
  have h1 : WOk true t (absorb hy .out deepest bare none evs ({ S := S, t := n : W }).ensure) := absorb_ok hy (by simp) _ _ _ _ (ens_ok g)
  simp only [begin]
  split
  · exact fold_ok (fun w b hw => by split <;> exact hw) _ (at_ok (wr_ok (by simp) _ _ h1))
  · exact h1

theorem mountE_ok (hy thr : Bool) (p : AppY) : WOk true (p.lower hy thr).lower.tm (mountE hy thr p) := by
  obtain ⟨h1, _, h3⟩ := inst_ok (u := true) (p.lower hy thr).lower.tm [] [] .empty wf_empty
  exact begin_ok hy _ _ (inv_sync ⟨h1.wf wf_empty, h3⟩)

/-! ## A change always has a batch -/

/-- If no exception has left an operation, then either there is a batch, which a microtask or `flushSync()` flushes, or nothing
    in the tree waits. -/
def Live (w : W) : Prop := w.halt = none → w.dead = false → w.batch = true ∨ w.t.waits = false

@[simp] theorem push_b (w : W) (x : Task) : (w.push x).batch = w.batch := rfl
@[simp] theorem add_b (w : W) (x : List Ev) : (w.add x).batch = w.batch := rfl
@[simp] theorem at_b (w : W) (m : M) : (w.at m).batch = w.batch := rfl
@[simp] theorem put_b (w : W) (m : M) : (w.put m).batch = w.batch := rfl
@[simp] theorem ensure_b (w : W) : w.ensure.batch = true := by
  unfold W.ensure; split
  · assumption
  · dsimp only; split <;> rfl
@[simp] theorem listen_b (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).batch = w.batch := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

theorem takes_b (p : Phase) (b : Bnd) (v : Val) (w : W) : (takes p b v w).batch = w.batch := rfl

theorem raise_b (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) :
    (raise p o no ex P v w).batch = w.batch := by unfold raise; split <;> rfl

theorem fold_b {α : Type} {f : W → α → W} (hf : ∀ w x, (f w x).batch = w.batch) : ∀ (xs : List α) (w : W), (xs.foldl f w).batch = w.batch
  | [], _ => rfl
  | x :: xs, w => (fold_b hf xs (f w x)).trans (hf w x)

theorem hear_b {f : Nd → List Ev → W → W} (hf : ∀ o evs w, (f o evs w).batch = w.batch) (hy : Bool) (p : Phase) (w : W) (x : Path × Val) :
    (hear f hy p w x).batch = w.batch := by
  unfold hear
  split
  · split
    · exact listen_b ..
    · dsimp only
      split
      · rfl
      · split
        · rfl
        · exact hf _ _ _
  · rfl

theorem deed_b {f : Nd → List Ev → W → W} (hf : ∀ o evs w, (f o evs w).batch = w.batch) (hy : Bool) (p : Phase) (news : List Bnd) (w : W) (e : Ev) :
    (deed f hy p news w e).batch = w.batch := by
  unfold deed
  split
  · split
    · split
      · exact takes_b ..
      · rfl
    · split
      · exact hear_b hf hy p w _
      · rfl
  · rfl

theorem absorb_b (hy : Bool) (p : Phase) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) (w : W), (absorb hy p k o no evs w).batch = w.batch
  | 0, _, _, _, _ => rfl
  | k + 1, o, no, evs, w => by
    have h1 : ∀ (news : List Bnd) (xs : List Ev) (w : W), (xs.foldl (deed (fun o evs w => absorb hy p k o none evs w) hy p news) w).batch = w.batch :=
      fun news xs w => fold_b (fun w e => deed_b (fun o evs w => absorb_b hy p k o none evs w) hy p news w e) xs w
    simp only [absorb]
    split
    · rfl
    · split
      · rw [raise_b, h1]; rfl
      · rw [h1]; rfl

theorem reveal_b (no : Option Path) (b : Bnd) (i : Nat) (w : W) : (reveal no b i w).batch = true := by
  unfold reveal; rw [absorb_b]; simp

theorem callE_b (fn : List CAct) (w : W) : (callE fn w).1.batch = true ∨ ((callE fn w).1.batch = w.batch ∧ (callE fn w).1.t = w.t) := by
  simp only [callE]; split
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl (by simp)

theorem task_live {f : W → W} (hl' : ∀ w, WOk true t w → Live w → Live (f w)) (k : Nat) (x : Task) {w : W} (h : WOk true t w) (hl : Live w) : Live (task f k w x) := by
  unfold task
  split
  · exact hl
  split
  · split
    · exact fun hn _ => .inr ((flushE_ok k k h).2 hn).2
    · exact hl
  · split
    · split
      · exact hl' _ (absorb_ok false (by simp) _ _ _ _ (at_ok (switch_ok (by simp) _ _ h))) fun _ _ => .inl (by rw [absorb_b]; simp)
      · exact hl
    · exact hl
  · split
    · exact fun _ _ => .inl (reveal_b ..)
    · exact hl
  · split
    · exact hl
    · rename_i v _ b _
      cases b.onerror with
      | none =>
        dsimp only
        split
        · exact fun _ _ => .inl (reveal_b ..)
        · exact fun _ _ => .inl (by simp)
      | some fn =>
        dsimp only
        have h2 : (callE fn (w.ensure.at (wr .out b.err v w.m))).1.batch = true := by
          rcases callE_b fn (w.ensure.at (wr .out b.err v w.m)) with h | h
          · exact h
          · rw [h.1]; simp
        split
        · exact fun _ _ => .inl (by rw [raise_b]; exact h2)
        · split
          · exact fun _ _ => .inl (reveal_b ..)
          · exact fun _ _ => .inl h2

theorem drain_live {f : W → W} (hf : ∀ w, WOk true t w → WOk true t (f w)) (hl' : ∀ w, WOk true t w → Live w → Live (f w)) (k : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (drain f k w) := by
  have : ∀ (xs : List Task) {w : W}, WOk true t w → Live w → Live (xs.foldl (task f k) w) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun h hl => ih (task_ok hf k x h) (task_live hl' k x h hl)
  exact this _ (w := { w with tasks := [], gen := w.gen + 1 }) h hl

theorem syncE_live (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → Live w → Live (syncE k n w)
  | 0, w, h, hl => by
    simp only [syncE]; split
    · exact hl
    · exact fun h => by simp at h
  | n + 1, w, h, hl => by
    simp only [syncE]; split
    · exact hl
    · split
      · exact syncE_live k n (drain_ok (f := id) (fun _ h => h) k h) (drain_live (f := id) (fun _ h => h) (fun _ _ h => h) k h hl)
      · split
        · exact syncE_live k n (flushE_ok k k h).1 fun hn _ => .inr ((flushE_ok k k h).2 hn).2
        · exact hl

theorem flushSync_live (k : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (flushSync k w) :=
  syncE_live k k (w := { w with sync := true }) h hl

theorem arrive_b (a : Awt) (ok : Bool) (v : Val) (w : W) : (arrive a ok v w).batch = true := by
  have key : ∀ (b : Bool) (w' : W), w'.batch = true → (if b then w' else raise .out w'.t none [] a.L v w').batch = true := fun b w' h => by
    split
    · exact h
    · rw [raise_b]; exact h
  exact key _ _ (by rw [absorb_b]; simp)

theorem settledE_live (k n : Nat) (L : Path) (i : Nat) {w : W} (h : WOk true t w) (hl : Live w) : Live (settled k n L i w) := by
  unfold settled
  split
  · split
    · exact hl
    · rename_i a _ ok v _ _ _ _
      have g := flushSync_live k (w := { arrive a ok v (w.finish L) with halt := none }) (arrive_ok a ok v (w := w.finish L) h)
        (fun _ _ => .inl (arrive_b a ok v _))
      intro hn hd
      refine g ?_ hd
      cases ha : (arrive a ok v (w.finish L)).halt with
      | none => simpa [ha] using hn
      | some x => simp [ha] at hn
  · exact hl

theorem microE_live (k : Nat) : ∀ (n : Nat) {w : W}, WOk true t w → Live w → Live (microE k n w)
  | 0, w, h, hl => by
    simp only [microE]; split
    · exact hl
    · exact fun h => by simp at h
  | n + 1, w, h, hl => by
    simp only [microE]; split
    · exact hl
    · split
      · exact hl
      · rename_i q _
        exact microE_live k n (settledE_ok _ _ _ _ (w := { w with queue := q }) h) (settledE_live _ _ _ _ (w := { w with queue := q }) h hl)
      · rename_i q _
        split
        · exact microE_live k n (drain_ok (f := flushSync k) (fun _ h => (flushSync_ok k h).1) k (w := { w with queue := q }) h)
            (drain_live (f := flushSync k) (fun _ h => (flushSync_ok k h).1) (fun _ h hl => flushSync_live k h hl) k (w := { w with queue := q }) h hl)
        · exact microE_live k n (w := { w with queue := q }) h hl

theorem callE_live (fn : List CAct) {w : W} (hl : Live w) : Live (callE fn w).1 := by
  rcases callE_b fn w with h | h
  · exact fun _ _ => .inl h
  · intro hn hd
    have e : (callE fn w).1.halt = w.halt ∧ (callE fn w).1.dead = w.dead := by
      simp only [callE]; split
      · exact ⟨rfl, rfl⟩
      · unfold W.ensure; split
        · exact ⟨rfl, rfl⟩
        · dsimp only; split <;> exact ⟨rfl, rfl⟩
    rw [h.1, h.2]; exact hl (e.1 ▸ hn) (e.2 ▸ hd)

theorem reset_live (b : Bnd) {w : W} (hl : Live w) : Live (reset b w) := by
  unfold reset; split
  · exact fun _ _ => .inl (reveal_b ..)
  · exact hl

theorem handler_live : ∀ (as : List CAct) {w : W}, Live w → Live (handler as w)
  | [], _, h => h
  | a :: as, w, h => by
    simp only [handler]; split
    · exact h
    · split
      · split
        · exact handler_live as (reset_live _ h)
        · exact handler_live as (callE_live _ h)
      · exact handler_live as (callE_live _ h)

theorem op_live (o : OpE) {w : W} (h : WOk true t w) (hl : Live w) : Live (o.run w) := by
  unfold OpE.run
  split
  · exact hl
  split
  · exact flushSync_live _ h hl
  · exact microE_live _ _ h hl
  · split <;> exact hl
  · split
    · exact hl
    · exact fun _ hd => by simp at hd
  · split
    · exact hl
    · exact fun _ _ => .inl (by simp)
  · split
    · exact handler_live _ hl
    · exact hl

theorem begin_live (hy : Bool) (h : Src) (S : Sto) (n : Nd) (evs : List Ev) : Live (begin hy h S n evs) := by
  refine fun _ _ => .inl ?_
  simp only [begin]
  split
  · rw [fold_b (fun w b => by split <;> rfl)]; simp [absorb_b]
  · simp [absorb_b]

theorem runE_live : ∀ (os : List OpE) {w : W}, WOk true t w → Live w → Live (runE os w).1
  | [], _, _, h => h
  | o :: os, w, h, hl => runE_live os (op_okE o (w := { w with evs := [] }) h) (op_live o (w := { w with evs := [] }) h hl)

/-- A state that a component reaches: after `mount` (or the start of `hydrate`, `hy`) and operations. -/
def ReachedE (hy thr : Bool) (p : AppY) (w : W) : Prop := ∃ os, w = (runE os (mountE hy thr p)).1

/-- **Any component on the client, after `flushSync()`** (conformance.runtime.client): a component with `{#await}` blocks, boundaries and
    expressions that throw is in some state that it reaches by any events, writes, promises that settle and microtasks. If
    `flushSync()` returns and throws nothing, then no task and no batch is left, and the component is settled: the DOM, the
    effects and the handlers are those for the current values, among which are the state of each `{#await}` and the mode of each
    boundary, and no effect has read something that changed since. -/
theorem client_finished {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) :
    (flushSync k w).tasks = [] ∧ (flushSync k w).batch = false ∧
      Settled (p.lower hy thr).lower.tm (flushSync k w).S (flushSync k w).t := by
  obtain ⟨os, rfl⟩ := h
  have h1 := runE_ok os (mountE_ok hy thr p)
  have h2 := runE_live os (mountE_ok hy thr p) (begin_live hy _ _ _ _)
  obtain ⟨g1, g2⟩ := flushSync_ok k h1
  obtain ⟨a, b⟩ := g2 hn
  refine ⟨a, b, settled_ok g1 ?_⟩
  rcases flushSync_live k h1 h2 hn hd with h | h
  · rw [b] at h; cases h
  · exact h

/-- The same for the source text: the DOM and the effects of `AppX.sem` (package 00-front-19) for the current values. -/
theorem client_dom {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) : (flushSync k w).dom = ((p.lower hy thr).sem (seeA (flushSync k w).S)).dom ∧
      (flushSync k w).t.ends.map (·.spec) = ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs := by
  obtain ⟨_, _, g⟩ := client_finished h k hd hn
  have g := settled_source g
  exact ⟨by rw [← g.1]; simp only [W.dom, hd]; rfl, g.2.2⟩

/-- **`unmount`** (conformance.runtime.client): after such a flush it empties the target and calls the teardown functions of all effects for the
    current values, each once, in the order of the effect tree. -/
theorem client_unmountE {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) :
    ((OpE.op .unmount).run (flushSync k w)).evs = (flushSync k w).evs ++ teardowns ((p.lower hy thr).sem (seeA (flushSync k w).S)).effs ∧
      ((OpE.op .unmount).run (flushSync k w)).dom = [] := by
  obtain ⟨_, _, g⟩ := client_finished h k hd hn
  have h3 := (settled_source g).2.2
  have : (OpE.op .unmount).run (flushSync k w) = { (flushSync k w).add (flushSync k w).t.stop with dead := true, batch := false } := by
    simp [OpE.run, hn, hd]
  rw [this]
  refine ⟨?_, rfl⟩
  show _ ++ (flushSync k w).t.stop = _
  rw [stop_ends, ran_stop _ fun x hx => (g.ran x hx).1, h3]

end SvelteSSR.Pkg00Front26
