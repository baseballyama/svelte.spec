/-
  Annex D.7 (SvelteSSR), work package 00-front-23: the fuel of recursive snippets in whole runs (conformance.runtime.client,
  conformance.profile.hydration).

  `Enough p ops` is what the command checks: neither when a flush or one of its batches starts, nor when the tree has been
  traversed, a snippet renders itself more often than the fuel allows. `client_fuel`: then the run of the machine is one that
  `RunsW` allows for the component with any larger fuel. The depth may depend on the state, and effects may write.
-/
import SvelteSSR.Pkg00Front23

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19

set_option autoImplicit false

/-- The fuel is enough in each batch of a flush that starts with the sources `S` and the tree `n`. -/
def enoughN (p : AppX) : Nat → Store → Node → Bool
  | 0, S, _ => decide (Shallow p S)
  | k + 1, S, n => decide (Shallow p S) &&
    if waits S n then decide (Shallow p (trav n S).1) && enoughN p k (batch S n).1 (batch S n).2.2 else true

/-- The fuel is enough in each flush of the operations. -/
def enoughOps (p : AppX) : List Op → Pkg00Front11.St → Bool
  | [], _ => true
  | o :: os, st =>
    (match o, st.tree with
      | .flush k, some n => enoughN p k st.S n
      | _, _ => true) && enoughOps p os (o.run st).1

/-- The fuel is enough for `mount` and the operations after it. -/
def Enough (p : AppX) (ops : List Op) : Prop :=
  Shallow p (mountApp p.lower).1.S ∧ enoughOps p ops (mountApp p.lower).1 = true

instance (p : AppX) (ops : List Op) : Decidable (Enough p ops) := inferInstanceAs (Decidable (_ ∧ _))

section
variable {p : AppX} {m : Nat}

theorem view_fuel (hm : p.fuel ≤ m) {S : Store} (h : Shallow p S) : AppX.view { p with fuel := m } S = p.view S :=
  congrArg Sem.dom (sem_enough p hm _ _ h h)

theorem batch_fuel (hm : p.fuel ≤ m) {b b' : Past} {S S' : Store} {evs : List Ev} (h0 : Shallow p b.S0) (h : Shallow p S)
    (h1 : Shallow p b'.S0) (hb : BatchW p b S evs b' S') : BatchW { p with fuel := m } b S evs b' S' := by
  unfold BatchW at hb ⊢
  rw [view_fuel hm h1, sem_enough p hm _ _ h0 h]
  simp only [AppX.at] at hb ⊢
  rw [sem_enough p hm _ _ h0 h1]
  exact hb

theorem still_fuel (hm : p.fuel ≤ m) {b : Past} {S : Store} (h0 : Shallow p b.S0) (h : Shallow p S) (hs : Still p b S) :
    Still { p with fuel := m } b S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [view_fuel hm h0, view_fuel hm h]; exact hs.view
  · rw [fuel_enough p hm _ h0 h]; exact hs.upd
  · rw [fuel_enough p hm _ h0 h]; exact hs.user

theorem flush_fuel (hm : p.fuel ≤ m) : ∀ (k : Nat) {b : Past} {S : Store} {n : Node}, LeftW p.lower b S n → Ext b.S0 S →
    Shallow p b.S0 → enoughN p k S n = true →
    ∃ b', FlushW { p with fuel := m } k b S (flushN k S n).1.2.1 b' (flushN k S n).1.1 (flushN k S n).2 ∧
      LeftW p.lower b' (flushN k S n).1.1 (flushN k S n).1.2.2 ∧ Ext b'.S0 (flushN k S n).1.1 ∧ Shallow p b'.S0
  | 0, b, S, n, h, he, h0, hs => by
    refine ⟨b, ?_, h, he, h0⟩
    simp only [flushN]
    cases hw : waits S n with
    | false => exact .still (still_fuel hm h0 (by simpa [enoughN] using hs) (still_w h he hw))
    | true => exact .bound
  | k + 1, b, S, n, h, he, h0, hs => by
    simp only [enoughN, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [flushN]
    split
    · rename_i hw
      simp only [hw, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs2
      obtain ⟨b1, h1, h2, h3, h4⟩ := batch_w h he
      have h5 : Shallow p b1.S0 := h4 ▸ hs2.1
      obtain ⟨b', g1, g2, g3, g4⟩ := flush_fuel hm k h2 h3 h5 hs2.2
      exact ⟨b', .batch (batch_fuel hm h0 hs1 h5 h1) g1, g2, g3, g4⟩
    · rename_i hw
      exact ⟨b, .still (still_fuel hm h0 hs1 (still_w h he (by simpa using hw))), h, he, h0⟩

theorem runs_fuel (hm : p.fuel ≤ m) : ∀ (ops : List Op) (b : Past) (S : Store) (n : Node), LeftW p.lower b S n → Ext b.S0 S →
    Shallow p b.S0 → enoughOps p ops ⟨S, some n, [], []⟩ = true →
    RunsW { p with fuel := m } (some b) S ops (plain (runOps ops ⟨S, some n, [], []⟩).2)
  | [], _, _, _, _, _, _, _ => .nil
  | o :: ops, b, S, n, h, he, h0, hs => by
    have hd : ∀ S, stripList (St.dom ⟨S, some n, [], []⟩) = AppX.view { p with fuel := m } b.S0 := fun S => by
      rw [view_fuel hm h0]
      simpa [St.dom] using (rep_view (K := sett b.S0 (KnownAt b _)) (fun _ _ _ h => h.2) _ _ _ _ h).trans (view_lower p _)
    simp only [enoughOps, Bool.and_eq_true] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hev : ∀ e, o.fires = some e →
        RunsW { p with fuel := m } (some b) S (o :: ops) (plain (runOps (o :: ops) ⟨S, some n, [], []⟩).2) := by
      intro e ho
      have hc := clicks_ok (K := sett b.S0 (KnownAt b S)) (fun _ _ _ h => h.2) _ _ _ _ [] h
      have hx := runActs_ext none true (dispatch e (handlers [] n)).flatten S
      have hc' : (AppX.at { p with fuel := m } b.late b.S0 S).clicks [] = handlers [] n := by
        rw [AppX.at, (sem_old p hm _ _ S h0).2, ← AppX.at, app_sem]; exact hc.symm
      rw [run_fires ho] at hs2
      have := RunsW.event (p := { p with fuel := m }) (b := b) (S := S)
        (r := runActs none true (dispatch e (handlers [] n)).flatten S) ho
        (by rw [hc']) (runs_fuel hm ops b _ n (h.next hx) (he.trans hx) h0 hs2)
      simpa only [runOps, run_fires ho, fire, plain, List.map_cons, hd] using this
    cases o with
    | click i => exact hev _ rfl
    | event e => exact hev _ rfl
    | write s v =>
      have := RunsW.write (s := s) (v := v) (runs_fuel hm ops b _ n (h.next (ext_set S s v)) (he.trans (ext_set S s v)) h0 hs2)
      simpa only [runOps, Op.run, plain, List.map_cons, hd] using this
    | flush k =>
      obtain ⟨b', h1, h2, h3, h4⟩ := flush_fuel hm k h he h0 hs1
      have := RunsW.flush h1 (runs_fuel hm ops b' _ _ h2 h3 h4 hs2)
      have hd' : stripList (St.dom ⟨(flushN k S n).1.1, some (flushN k S n).1.2.2, [], []⟩) =
          AppX.view { p with fuel := m } b'.S0 := by
        rw [view_fuel hm h4]
        have hv := (rep_view (K := sett b'.S0 (KnownAt b' _)) (fun _ _ _ h => h.2) _ _ _ _ h2).trans (view_lower p _)
        simpa [St.dom] using hv
      simpa only [runOps, Op.run, plain, List.map_cons, hd'] using this
    | unmount =>
      have := RunsW.unmount (b := b) (gone_w (p := { p with fuel := m }) ops S)
      rw [(sem_old p hm _ _ S h0).1, ← AppX.at, app_sem] at this
      dsimp only at this
      rw [← stop_ok (K := sett b.S0 (KnownAt b S)) (fun _ _ _ h => h.2) (fun _ h => h.1) _ _ _ _ h] at this
      simpa [runOps, Op.run, plain, St.dom, stripList] using this
end

/-- **Recursive snippets in whole runs** (conformance.runtime.client, snippet.scope.recursion): if the fuel is enough on the way
    (`Enough`, which the command checks), what the machine does is a run that `RunsW` allows for the component with any larger
    fuel. So the bound is not visible: the run is also one of the snippet without a bound. -/
theorem client_fuel (p : AppX) {m : Nat} (hm : p.fuel ≤ m) (ops : List Op) (h : Enough p ops) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      plain (runClient p.lower ops).2 = (evs, AppX.view { p with fuel := m } S) :: tr ∧ CreatedX { p with fuel := m } S evs ∧
        RunsW { p with fuel := m } (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨-, h2, h3, h4, -⟩ := inst_ok p.lower.tm [] [] .empty root_env
  have hl : LeftW p.lower ⟨false, (mountApp p.lower).1.S, fun _ => .empty⟩ (mountApp p.lower).1.S
      (inst p.lower.tm [] [] .empty).2.2 :=
    rep_moves _ _ _ _ root_env (now_sett _ fun _ h => ⟨h.1, by simpa using h.2.2⟩) h2
  refine ⟨(mountApp p.lower).1.S, (mountApp p.lower).2, _, ?_, ⟨?_, ?_⟩, runs_fuel hm ops _ _ _ hl (.refl _) h.1 h.2⟩
  · simp only [runClient, plain, List.map_cons, client_mount]
    rw [view_fuel hm h.1, ← view_lower]
    rfl
  · rw [fuel_enough p hm _ h.1 h.1, app_sem]; exact h3
  · rw [fuel_enough p hm _ h.1 h.1, app_sem]; exact h4

/-- `client_fuel` for what the user sees, on the client and after hydration (conformance.runtime.client,
    conformance.profile.hydration). -/
theorem page_fuel (M : Markers) (p : AppX) {m : Nat} (hm : p.fuel ≤ m) (ops : List Op) (h : Enough (page p) ops)
    (hr : ReadBack M (page p)) :
    let q := page { p with fuel := m }
    ∃ r S evs tr, hydrateOn M (page p) (Pkg00Front11.render M (page p).lower) (renderHead M (page p).lower) ops = some r ∧
      shown (plain r.2) = shown (plain (runClient (page p).lower ops).2) ∧
      shown (plain r.2) = ⟨evs.map seenEv, bodyOf q S, headOf q S⟩ :: shown tr ∧
      CreatedX q S evs ∧ RunsW q (some ⟨false, S, fun _ => .empty⟩) S ops tr := by
  obtain ⟨r, h1, h2⟩ := hydrate_html M (page p) hr ops
  obtain ⟨S, evs, tr, h3, h4, h5⟩ := client_fuel (page p) (m := m) hm ops h
  exact ⟨r, S, evs, tr, h1, by rw [h2], by rw [h2, h3]; rfl, h4, h5⟩

end SvelteSSR.Pkg00Front23
