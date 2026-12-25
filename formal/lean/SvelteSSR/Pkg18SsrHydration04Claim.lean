/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: what an instantiation that claims the nodes of
  a server output does (sec-hydrateroot, sec-hydration-mismatch).

  * `inst_warn`, `instL_warn`: over any nodes, an instantiation emits the warning `hydration_mismatch`
    once, as its last warning, when it fails with a mismatch, and never otherwise
    (hydrate.mismatch.warning);
  * `srvL`: the trees that a server output of a template has, whatever its texts are and whatever
    branch the server selected; `takesL`: the same, where the nodes that follow do not start with a
    text that an empty text run would claim (`takesL_or`: otherwise that text belongs to the output);
    `inst_takes`, `instL_takes`: over such trees, a template claims exactly them, and its outcome is that of its evaluation: an exception that the component throws in the
    browser only is the outcome of the hydration;
  * `instL_wrong`: a node of the wrong kind where a marker or an element is needed is a mismatch.
-/
import SvelteSSR.Pkg18SsrHydration04Mount

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-! ## The warnings -/

/-- The warnings `w` are all `hydration_html_changed`, which only development mode emits. -/
def Html (dev : Bool) (w : List String) : Prop := ∀ s ∈ w, s = "hydration_html_changed" ∧ dev = true

/-- The last warning of a result: `hydration_mismatch` for a mismatch, otherwise none. -/
def mark : Except Fail Cur → List String
  | .error .mismatch => [hm]
  | _ => []

/-- What a result added to the warnings. -/
def Warn (dev : Bool) (st : St) (r : R) : Prop :=
  ∃ w, Html dev w ∧ r.1.warns = st.warns ++ w ++ mark r.2

theorem html_nil (dev : Bool) : Html dev [] := by simp [Html]

theorem html_append {dev : Bool} {a b : List String} (h : Html dev a) (g : Html dev b) : Html dev (a ++ b) := by
  intro s hs; rcases List.mem_append.mp hs with hs | hs
  · exact h s hs
  · exact g s hs

theorem html_if (dev b : Bool) : Html dev (if dev && b then ["hydration_html_changed"] else []) := by
  cases dev <;> cases b <;> simp [Html]

theorem Warn.same {dev : Bool} {st st' : St} {o : Except Fail Cur} (h : st'.warns = st.warns)
    (ho : mark o = []) : Warn dev st (st', o) := ⟨[], html_nil _, by simp [h, ho]⟩

theorem Warn.mism {dev : Bool} {st st' : St} {w : List String} (hw : Html dev w)
    (h : st'.warns = st.warns ++ w) : Warn dev st (mism st') :=
  ⟨w, hw, by simp [Pkg18SsrHydration04.mism, h, mark]⟩

theorem Warn.next {dev : Bool} {st : St} {r : R} {f : Cur → St → R} (h : Warn dev st r)
    (hf : ∀ c, Warn dev r.1 (f c r.1)) : Warn dev st (r.next f) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨w, h1, h2⟩ := h
  cases o with
  | error e => exact ⟨w, h1, h2⟩
  | ok c =>
    obtain ⟨w', g1, g2⟩ := hf c
    refine ⟨w ++ w', html_append h1 g1, ?_⟩
    simp only [R.next] at g2 ⊢
    rw [g2, h2]
    simp only [mark, List.append_assoc, List.nil_append]

theorem Warn.from {dev : Bool} {st st1 : St} {r : R} (h : Warn dev st1 r) (e : st1.warns = st.warns) :
    Warn dev st r := by
  obtain ⟨w, h1, h2⟩ := h; exact ⟨w, h1, by rw [h2, e]⟩

theorem Warn.close {dev : Bool} {x : Env} {st : St} {r : R} (h : Warn dev st r) : Warn dev st (close x r) := by
  refine h.next fun c => ?_
  split
  · exact .same rfl rfl
  · exact .same rfl rfl
  · exact .mism (html_nil _) (by simp)

mutual
/-- **The warnings of an instantiation** (hydrate.mismatch.warning), in both modes and over any
    nodes. -/
theorem inst_warn : ∀ (t : Tm) (x : Env) (c : Cur) (st : St), Warn x.dev st (inst x t c st)
  | .text e, x, c, st => by
    simp only [inst]; split
    · exact .same (by rw [(bind_log _ _ _ _).2]; rfl) rfl
    · exact .same (by rw [(bind_log _ _ _ _).2]; rfl) rfl
  | .html s, x, c, st => by
    simp only [inst]; split
    · exact .same rfl rfl
    · split
      · exact ⟨_, html_if x.dev _, by simp only [St.claim, mark, List.append_nil]; rfl⟩
      · exact .mism (html_nil _) (by simp)
    · exact .mism (html_nil _) (by simp)
  | .on _ _ _, x, c, st => by simp only [inst]; exact .same rfl rfl
  | .eff _, x, c, st => by simp only [inst]; exact .same rfl rfl
  | .say s, x, c, st => by simp only [inst]; exact .same rfl rfl
  | .throws e, x, c, st => by simp only [inst]; exact .same rfl rfl
  | .keys ks, x, c, st => by simp only [inst]; split <;> exact .same rfl rfl
  | .el tag tr kids, x, c, st => by
    simp only [inst]; split
    · refine Warn.next (Warn.from (instL_warn kids { x with p := st.len, before := none } none _)
        (by rw [(sched_log _ _ _ _).2]; rfl)) fun c => .same rfl rfl
    · rename_i i _ S r
      refine Warn.next (Warn.from (instL_warn kids { x with p := i, before := none } (some S) _)
        (by rw [(sched_log _ _ _ _).2]; rfl)) fun c => ?_
      split
      · exact .same rfl rfl
      · exact .mism (html_nil _) (by simp)
    · exact .mism (html_nil _) (by simp)
  | .block b kids, x, c, st => by
    simp only [inst]; split
    · exact Warn.from (instL_warn kids { x with e := st.nextE, inner := some false } none (st.cont x)) rfl
    · rename_i i b' r
      split
      · exact Warn.close (Warn.from (instL_warn kids { x with e := st.nextE, inner := some false } (some r)
          ((st.claim x i).cont x)) rfl)
      · split
        · rename_i S j r' _
          exact Warn.next (Warn.from (instL_warn kids { x with e := st.nextE, inner := some false, before := some j }
            none ((((st.claim x i).claim x j).detach (deepL S)).cont x)) rfl) fun c => .same rfl rfl
        · exact .mism (html_nil _) (by simp)
    · exact .mism (html_nil _) (by simp)
  | .comp kids, x, c, st => by simp only [inst]; exact instL_warn kids x c st
  | .bound kids f, x, c, st => by
    simp only [inst]; split
    · have ih := instL_warn kids { x with e := st.nextE } none (st.cont x)
      split
      · rename_i st' e hr
        rw [hr] at ih
        obtain ⟨w, h1, h2⟩ := ih
        simp only [mark, List.append_nil] at h2
        exact ⟨w, h1, by simp only [mark, List.append_nil]; exact h2⟩
      · exact Warn.from ih rfl
    · rename_i i r
      have ih := instL_warn kids { x with e := st.nextE } (some r) ((st.claim x i).cont x)
      split
      · rename_i st' e hr
        rw [hr] at ih
        obtain ⟨w, h1, h2⟩ := ih
        simp only [mark, List.append_nil] at h2
        split
        · exact ⟨w, h1, by simp only [mark, List.append_nil]; exact h2⟩
        · exact .mism h1 h2
      · exact Warn.close (Warn.from ih rfl)
    · exact .mism (html_nil _) (by simp)
  | .wait a b, x, c, st => by
    simp only [inst]; split
    · exact .same rfl rfl
    · split
      · exact .same rfl rfl
      · exact .mism (html_nil _) (by simp)
    · exact .mism (html_nil _) (by simp)
/-- `inst_warn` for a fragment. -/
theorem instL_warn : ∀ (ts : List Tm) (x : Env) (c : Cur) (st : St), Warn x.dev st (instL x ts c st)
  | [], x, c, st => by simp only [instL]; exact .same rfl rfl
  | t :: ts, x, c, st => by
    simp only [instL]
    exact (inst_warn t x c st).next fun c => instL_warn ts x c _
end

/-! ## Server outputs of a template -/

/-- The markers of the nodes are balanced: `skip` passes over them. -/
def Bal (S : List DT) : Prop :=
  ∀ (d : Nat) (l : List DT), skip d (S ++ l) = (skip d l).map fun x => (S ++ x.1, x.2)

theorem bal_nil : Bal [] := fun d l => by simp

theorem bal_append {S T : List DT} (h : Bal S) (g : Bal T) : Bal (S ++ T) := fun d l => by
  rw [List.append_assoc, h, g, Option.map_map]; congr 1; funext x; simp

theorem bal_text (i : Nat) (s : String) : Bal [.text i s] := fun d l => by simp [skip]

theorem bal_el (i : Nat) (t : String) (ks : List DT) : Bal [.el i t ks] := fun d l => by simp [skip]

theorem bal_block {S : List DT} (i b j : Nat) (h : Bal S) : Bal (.start i b :: S ++ [.stop j]) := fun d l => by
  have := h (d + 1) (.stop j :: l)
  simp only [List.cons_append, List.append_assoc, List.nil_append, skip, this, Option.map_map]
  congr 1

theorem Bal.skip {S : List DT} (h : Bal S) (j : Nat) (r : List DT) :
    skip 0 (S ++ .stop j :: r) = some (S, j, r) := by
  rw [h]; simp [Pkg18SsrHydration04.skip]

mutual
/-- `S` are the nodes that a server output has for a node of a template, after the HTML parser: the
    texts may be any (an empty one has no node), the server may have selected another branch of a
    block, element names are not compared, and what waits or has markup inside may be anything with
    balanced markers. Scripts, listeners and exceptions leave nothing. -/
def srvT : Tm → List DT → Prop
  | .text _, S => S = [] ∨ ∃ i s, S = [.text i s]
  | .html _, S | .wait _ _, S => ∃ i j I, S = .start i 0 :: I ++ [.stop j] ∧ Bal I
  | .el _ _ kids, S => ∃ i tag I, S = [.el i tag I] ∧ srvL kids I
  | .block b kids, S => ∃ i b' j I, S = .start i b' :: I ++ [.stop j] ∧ Bal I ∧ (b' = b → srvL kids I)
  | .comp kids, S => srvL kids S
  | .bound kids _, S => ∃ i j I, S = .start i 0 :: I ++ [.stop j] ∧ srvL kids I
  | .on _ _ _, S | .eff _, S | .say _, S | .throws _, S | .keys _, S => S = []
/-- `srvT` of each node, in order. -/
def srvL : List Tm → List DT → Prop
  | [], S => S = []
  | t :: ts, S => ∃ S1 S2, S = S1 ++ S2 ∧ srvT t S1 ∧ srvL ts S2
end

/-- Whether the nodes start with a text. -/
def startsT : List DT → Bool
  | .text _ _ :: _ => true
  | _ => false

mutual
/-- Whether the server nodes of a node, followed by nodes that start with a text when `next` is
    true, may start with a text. -/
def headT : Tm → Bool → Bool
  | .text _, _ => true
  | .on _ _ _, n | .eff _, n | .say _, n | .throws _, n | .keys _, n => n
  | .comp kids, n => headL kids n
  | .el _ _ _, _ | .html _, _ | .block _ _, _ | .bound _ _, _ | .wait _ _, _ => false
/-- `headT` for a fragment. -/
def headL : List Tm → Bool → Bool
  | [], n => n
  | t :: ts, n => headT t (headL ts n)
end

mutual
/-- No text run is followed by another one: a component that the compiler produces has one text run for
    adjacent texts and expressions, and the HTML parser makes one node of adjacent texts
    (sec-expression-tag-runtime). `next`: whether a text may follow the node. -/
def sepT : Tm → Bool → Bool
  | .text _, n => !n
  | .el _ _ kids, _ | .block _ kids, _ | .bound kids _, _ => sepL kids false
  | .comp kids, n => sepL kids n
  | .html _, _ | .wait _ _, _ | .on _ _ _, _ | .eff _, _ | .say _, _ | .throws _, _ | .keys _, _ => true
/-- `sepT` for a fragment. -/
def sepL : List Tm → Bool → Bool
  | [], _ => true
  | t :: ts, n => sepT t (headL ts n) && sepL ts n
end

mutual
theorem srvT_bal : ∀ (t : Tm) (S : List DT), srvT t S → Bal S
  | .text _, S, h => by
    simp only [srvT] at h
    rcases h with rfl | ⟨i, s, rfl⟩
    · exact bal_nil
    · exact bal_text i s
  | .html _, S, h | .wait _ _, S, h => by
    simp only [srvT] at h; obtain ⟨i, j, I, rfl, h⟩ := h; exact bal_block i 0 j h
  | .el _ _ kids, S, h => by simp only [srvT] at h; obtain ⟨i, t, I, rfl, _⟩ := h; exact bal_el i t I
  | .block b kids, S, h => by
    simp only [srvT] at h; obtain ⟨i, b', j, I, rfl, h, _⟩ := h; exact bal_block i b' j h
  | .comp kids, S, h => by simp only [srvT] at h; exact srvL_bal kids S h
  | .bound kids _, S, h => by
    simp only [srvT] at h; obtain ⟨i, j, I, rfl, h⟩ := h; exact bal_block i 0 j (srvL_bal kids I h)
  | .on _ _ _, S, h | .eff _, S, h | .say _, S, h | .throws _, S, h | .keys _, S, h => by
    simp only [srvT] at h; subst h; exact bal_nil
/-- The markers of a server output are balanced. -/
theorem srvL_bal : ∀ (ts : List Tm) (S : List DT), srvL ts S → Bal S
  | [], S, h => by simp only [srvL] at h; subst h; exact bal_nil
  | t :: ts, S, h => by
    simp only [srvL] at h; obtain ⟨S1, S2, rfl, h1, h2⟩ := h
    exact bal_append (srvT_bal t S1 h1) (srvL_bal ts S2 h2)
end

mutual
theorem headT_srv : ∀ (t : Tm) (S R : List DT) (n : Bool), srvT t S → (startsT R = true → n = true) →
    startsT (S ++ R) = true → headT t n = true
  | .text _, S, R, n, _, _, _ => by simp [headT]
  | .on _ _ _, S, R, n, h, hR, hs | .eff _, S, R, n, h, hR, hs | .say _, S, R, n, h, hR, hs
  | .throws _, S, R, n, h, hR, hs | .keys _, S, R, n, h, hR, hs => by
    simp only [srvT] at h; subst h; simp only [headT]; exact hR hs
  | .comp kids, S, R, n, h, hR, hs => by
    simp only [srvT] at h; simp only [headT]; exact headL_srv kids S R n h hR hs
  | .el _ _ _, S, R, n, h, hR, hs => by
    simp only [srvT] at h; obtain ⟨i, t, I, rfl, _⟩ := h; simp [startsT] at hs
  | .html _, S, R, n, h, hR, hs | .wait _ _, S, R, n, h, hR, hs | .bound _ _, S, R, n, h, hR, hs => by
    simp only [srvT] at h; obtain ⟨i, j, I, rfl, _⟩ := h; simp [startsT] at hs
  | .block _ _, S, R, n, h, hR, hs => by
    simp only [srvT] at h; obtain ⟨i, b', j, I, rfl, _⟩ := h; simp [startsT] at hs
theorem headL_srv : ∀ (ts : List Tm) (S R : List DT) (n : Bool), srvL ts S → (startsT R = true → n = true) →
    startsT (S ++ R) = true → headL ts n = true
  | [], S, R, n, h, hR, hs => by simp only [srvL] at h; subst h; simp only [headL]; exact hR hs
  | t :: ts, S, R, n, h, hR, hs => by
    simp only [srvL] at h; obtain ⟨S1, S2, rfl, h1, h2⟩ := h
    simp only [headL]
    rw [List.append_assoc] at hs
    exact headT_srv t S1 (S2 ++ R) _ h1 (headL_srv ts S2 R n h2 hR) hs
end

/-! ## Claiming a server output -/

/-- A result has the outcome and the log of an evaluation. -/
def OutC (e : Ev) (c : Cur) (st : St) (r : R) : Prop := r.2 = outcome e c ∧ r.1.log = st.log ++ e.1

theorem Out.toC {e : Ev} {c : Cur} {st : St} {r : R} (h : Out e c st r) : OutC e c st r := ⟨h.1, h.2.1⟩

theorem OutC.seq {e1 e2 : Ev} {c1 c2 : Cur} {st : St} {r : R} {f : Cur → St → R} (h : OutC e1 c1 st r)
    (hf : OutC e2 c2 r.1 (f c1 r.1)) : OutC (e1.seq e2) c2 st (r.next f) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨l1, x⟩ := e1
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  cases x with
  | some y => subst h1; exact ⟨rfl, h2⟩
  | none =>
    subst h1
    obtain ⟨g1, g2⟩ := hf
    exact ⟨g1, by simp only [outcome, R.next] at g2 ⊢; rw [g2, h2, List.append_assoc]; rfl⟩

/-- After a success with the cursor `c`, a step that only changes the cursor. -/
theorem OutC.then {e : Ev} {c c' : Cur} {st : St} {r : R} {f : Cur → St → R} (h : OutC e c st r)
    (hf : ∀ st, (f c st).2 = .ok c' ∧ (f c st).1.log = st.log) : OutC e c' st (r.next f) := by
  obtain ⟨b, o⟩ := r
  obtain ⟨l1, x⟩ := e
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  cases x with
  | some y => subst h1; exact ⟨rfl, h2⟩
  | none =>
    subst h1
    exact ⟨by simp only [outcome, R.next]; exact (hf b).1, by simp only [outcome, R.next]; rw [(hf b).2, h2]⟩

mutual
/-- `S` are the nodes that a server output has for a node, and the node claims exactly them when `R`
    follows: like `srvT`, but a text run that has no node, because its text was empty on the
    server, is not followed by a text, which it would claim instead (hydrate.text.repair). -/
def takesT : Tm → List DT → List DT → Prop
  | .text _, S, R => (S = [] ∧ startsT R = false) ∨ ∃ i s, S = [.text i s]
  | .html _, S, _ | .wait _ _, S, _ => ∃ i j I, S = .start i 0 :: I ++ [.stop j] ∧ Bal I
  | .el _ _ kids, S, _ => ∃ i tag I, S = [.el i tag I] ∧ takesL kids I []
  | .block b kids, S, R =>
    ∃ i b' j I, S = .start i b' :: I ++ [.stop j] ∧ Bal I ∧ (b' = b → takesL kids I (.stop j :: R))
  | .comp kids, S, R => takesL kids S R
  | .bound kids _, S, R => ∃ i j I, S = .start i 0 :: I ++ [.stop j] ∧ Bal I ∧ takesL kids I (.stop j :: R)
  | .on _ _ _, S, _ | .eff _, S, _ | .say _, S, _ | .throws _, S, _ | .keys _, S, _ => S = []
/-- `takesT` of each node, in order. -/
def takesL : List Tm → List DT → List DT → Prop
  | [], S, _ => S = []
  | t :: ts, S, R => ∃ S1 S2, S = S1 ++ S2 ∧ takesT t S1 (S2 ++ R) ∧ takesL ts S2 R
end

mutual
theorem takesT_srv : ∀ (t : Tm) (S R : List DT), takesT t S R → srvT t S
  | .text _, S, R, h => by
    simp only [takesT] at h; simp only [srvT]
    rcases h with ⟨h, _⟩ | h
    · exact .inl h
    · exact .inr h
  | .html _, S, R, h | .wait _ _, S, R, h => by simp only [takesT] at h; simp only [srvT]; exact h
  | .el _ _ kids, S, R, h => by
    simp only [takesT] at h; obtain ⟨i, t, I, e, h⟩ := h
    simp only [srvT]; exact ⟨i, t, I, e, takesL_srv kids I _ h⟩
  | .block b kids, S, R, h => by
    simp only [takesT] at h; obtain ⟨i, b', j, I, e, hb, h⟩ := h
    simp only [srvT]; exact ⟨i, b', j, I, e, hb, fun hh => takesL_srv kids I _ (h hh)⟩
  | .comp kids, S, R, h => by simp only [takesT] at h; simp only [srvT]; exact takesL_srv kids S R h
  | .bound kids _, S, R, h => by
    simp only [takesT] at h; obtain ⟨i, j, I, e, _, h⟩ := h
    simp only [srvT]; exact ⟨i, j, I, e, takesL_srv kids I _ h⟩
  | .on _ _ _, S, R, h | .eff _, S, R, h | .say _, S, R, h | .throws _, S, R, h | .keys _, S, R, h => by
    simp only [takesT] at h; simp only [srvT]; exact h
/-- What a template takes is a server output of it. -/
theorem takesL_srv : ∀ (ts : List Tm) (S R : List DT), takesL ts S R → srvL ts S
  | [], S, R, h => by simp only [takesL] at h; simp only [srvL]; exact h
  | t :: ts, S, R, h => by
    simp only [takesL] at h; obtain ⟨S1, S2, e, h1, h2⟩ := h
    simp only [srvL]; exact ⟨S1, S2, e, takesT_srv t S1 _ h1, takesL_srv ts S2 R h2⟩
end

mutual
theorem takesT_sep : ∀ (t : Tm) (S R : List DT) (n : Bool), srvT t S → sepT t n = true →
    (startsT R = true → n = true) → takesT t S R
  | .text _, S, R, n, h, hs, hR => by
    simp only [srvT] at h
    simp only [sepT, Bool.not_eq_true'] at hs
    subst hs
    simp only [takesT]
    rcases h with h | h
    · exact .inl ⟨h, by cases hh : startsT R <;> simp_all⟩
    · exact .inr h
  | .html _, S, R, n, h, _, _ | .wait _ _, S, R, n, h, _, _ => by
    simp only [srvT] at h; simp only [takesT]; exact h
  | .el _ _ kids, S, R, n, h, hs, _ => by
    simp only [srvT] at h; obtain ⟨i, t, I, e, h⟩ := h
    simp only [sepT] at hs
    simp only [takesT]; exact ⟨i, t, I, e, takesL_sep kids I [] false h hs (by simp [startsT])⟩
  | .block b kids, S, R, n, h, hs, _ => by
    simp only [srvT] at h; obtain ⟨i, b', j, I, e, hb, h⟩ := h
    simp only [sepT] at hs
    simp only [takesT]
    exact ⟨i, b', j, I, e, hb, fun hh => takesL_sep kids I _ false (h hh) hs (by simp [startsT])⟩
  | .comp kids, S, R, n, h, hs, hR => by
    simp only [srvT] at h; simp only [sepT] at hs; simp only [takesT]; exact takesL_sep kids S R n h hs hR
  | .bound kids _, S, R, n, h, hs, _ => by
    simp only [srvT] at h; obtain ⟨i, j, I, e, h⟩ := h
    simp only [sepT] at hs
    simp only [takesT]
    exact ⟨i, j, I, e, srvL_bal kids I h, takesL_sep kids I _ false h hs (by simp [startsT])⟩
  | .on _ _ _, S, R, n, h, _, _ | .eff _, S, R, n, h, _, _ | .say _, S, R, n, h, _, _
  | .throws _, S, R, n, h, _, _ | .keys _, S, R, n, h, _, _ => by
    simp only [srvT] at h; simp only [takesT]; exact h
/-- A template without adjacent text runs takes each of its server outputs, unless it may end with a
    text and a text follows. -/
theorem takesL_sep : ∀ (ts : List Tm) (S R : List DT) (n : Bool), srvL ts S → sepL ts n = true →
    (startsT R = true → n = true) → takesL ts S R
  | [], S, R, n, h, _, _ => by simp only [srvL] at h; simp only [takesL]; exact h
  | t :: ts, S, R, n, h, hs, hR => by
    simp only [srvL] at h; obtain ⟨S1, S2, e, h1, h2⟩ := h
    simp only [sepL, Bool.and_eq_true] at hs
    simp only [takesL]
    exact ⟨S1, S2, e, takesT_sep t S1 (S2 ++ R) (headL ts n) h1 hs.1 (headL_srv ts S2 R n h2 hR),
      takesL_sep ts S2 R n h2 hs.2 hR⟩
end

mutual
theorem headT_mono : ∀ (t : Tm), headT t false = true → headT t true = true
  | .text _, _ | .on _ _ _, _ | .eff _, _ | .say _, _ | .throws _, _ | .keys _, _ => rfl
  | .comp kids, h => by simp only [headT] at h ⊢; exact headL_mono kids h
  | .el _ _ _, h | .html _, h | .block _ _, h | .bound _ _, h | .wait _ _, h => by simp [headT] at h
theorem headL_mono : ∀ (ts : List Tm), headL ts false = true → headL ts true = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [headL] at h ⊢
    cases h1 : headL ts false with
    | true => rw [headL_mono ts h1]; rw [h1] at h; exact h
    | false =>
      rw [h1] at h
      cases headL ts true with
      | true => exact headT_mono t h
      | false => exact h
end

mutual
theorem sepT_mono : ∀ (t : Tm), sepT t true = true → sepT t false = true
  | .text _, _ => rfl
  | .comp kids, h => by simp only [sepT] at h ⊢; exact sepL_mono kids h
  | .el _ _ _, h | .block _ _, h | .bound _ _, h => by simpa only [sepT] using h
  | .html _, _ | .wait _ _, _ | .on _ _ _, _ | .eff _, _ | .say _, _ | .throws _, _ | .keys _, _ => rfl
theorem sepL_mono : ∀ (ts : List Tm), sepL ts true = true → sepL ts false = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [sepL, Bool.and_eq_true] at h ⊢
    refine ⟨?_, sepL_mono ts h.2⟩
    cases h1 : headL ts false with
    | true => rw [headL_mono ts h1] at h; exact h.1
    | false =>
      cases h2 : headL ts true with
      | true => rw [h2] at h; exact sepT_mono t h.1
      | false => rw [h2] at h; exact h.1
end

mutual
theorem takesT_or : ∀ (t : Tm) (S R : List DT) (i : Nat) (s : String), srvT t S → sepT t false = true →
    takesT t S (.text i s :: R) ∨ srvT t (S ++ [.text i s])
  | .text _, S, R, i, s, h, _ => by
    simp only [srvT] at h
    rcases h with rfl | ⟨j, u, rfl⟩
    · right; simp [srvT]
    · left; simp [takesT]
  | .comp kids, S, R, i, s, h, hs => by
    simp only [srvT] at h; simp only [sepT] at hs; simp only [takesT, srvT]; exact takesL_or kids S R i s h hs
  | .el a b c, S, R, i, s, h, hs => .inl (takesT_sep (.el a b c) S _ true h (by simpa only [sepT] using hs) fun _ => rfl)
  | .block a b, S, R, i, s, h, hs => .inl (takesT_sep (.block a b) S _ true h (by simpa only [sepT] using hs) fun _ => rfl)
  | .bound a b, S, R, i, s, h, hs => .inl (takesT_sep (.bound a b) S _ true h (by simpa only [sepT] using hs) fun _ => rfl)
  | .html a, S, R, i, s, h, _ => .inl (takesT_sep (.html a) S _ true h rfl fun _ => rfl)
  | .wait a b, S, R, i, s, h, _ => .inl (takesT_sep (.wait a b) S _ true h rfl fun _ => rfl)
  | .on a b c, S, R, i, s, h, _ => .inl (takesT_sep (.on a b c) S _ true h rfl fun _ => rfl)
  | .eff a, S, R, i, s, h, _ => .inl (takesT_sep (.eff a) S _ true h rfl fun _ => rfl)
  | .say a, S, R, i, s, h, _ => .inl (takesT_sep (.say a) S _ true h rfl fun _ => rfl)
  | .throws a, S, R, i, s, h, _ => .inl (takesT_sep (.throws a) S _ true h rfl fun _ => rfl)
  | .keys a, S, R, i, s, h, _ => .inl (takesT_sep (.keys a) S _ true h rfl fun _ => rfl)
/-- **A text after a server output** (hydrate.mismatch.trailing): the template claims its server output
    and stops before the text; or the text is itself the server node of the last text run of the
    template, whose text was empty in the output: the output with the text is a server output of the
    same template for another value, and no node follows its content. -/
theorem takesL_or : ∀ (ts : List Tm) (S R : List DT) (i : Nat) (s : String), srvL ts S → sepL ts false = true →
    takesL ts S (.text i s :: R) ∨ srvL ts (S ++ [.text i s])
  | [], S, R, i, s, h, _ => by simp only [srvL] at h; simp only [takesL]; exact .inl h
  | t :: ts, S, R, i, s, h, hs => by
    simp only [srvL] at h; obtain ⟨S1, S2, rfl, h1, h2⟩ := h
    simp only [sepL, Bool.and_eq_true] at hs
    simp only [takesL, srvL]
    rcases takesL_or ts S2 R i s h2 hs.2 with g | g
    · cases S2 with
      | nil =>
        have hf : sepT t false = true := by
          cases hh : headL ts false with
          | true => rw [hh] at hs; exact sepT_mono t hs.1
          | false => rw [hh] at hs; exact hs.1
        rcases takesT_or t S1 R i s h1 hf with k | k
        · exact .inl ⟨S1, [], rfl, k, g⟩
        · exact .inr ⟨S1 ++ [.text i s], [], by simp, k, h2⟩
      | cons d S2 =>
        refine .inl ⟨S1, d :: S2, rfl, takesT_sep t S1 _ (headL ts false) h1 hs.1 fun hh => ?_, g⟩
        exact headL_srv ts (d :: S2) [] false h2 (by simp [startsT]) (by cases d <;> simp_all [startsT])
    · exact .inr ⟨S1, S2 ++ [.text i s], by simp, h1, g⟩
end

mutual
/-- **Claiming a server output** (sec-hydrateroot): over the nodes `S` that a server output has for a
    node, followed by any nodes `R`, the instantiation claims `S`, stops before `R`, and has the
    outcome and the log of the evaluation of the node in the browser. -/
theorem inst_takes : ∀ (t : Tm) (x : Env) (S R : List DT) (st : St), takesT t S R → OutC (ev t) (some R) st (inst x t (some (S ++ R)) st)
  | .text e, x, S, R, st, h => by
    simp only [takesT] at h
    rcases h with ⟨rfl, hR⟩ | ⟨i, s, rfl⟩
    · simp only [List.nil_append, inst]
      split
      · rename_i i s r hc
        simp only [Option.some.injEq] at hc; subst hc; simp [startsT] at hR
      · exact ⟨rfl, by rw [(bind_log _ _ _ _).1]; simp [St.add, ev]⟩
    · simp only [List.cons_append, List.nil_append, inst]
      exact ⟨rfl, by rw [(bind_log _ _ _ _).1]; simp [St.claim, ev]⟩
  | .html s, x, S, R, st, h => by
    simp only [takesT] at h; obtain ⟨i, j, I, rfl, hb⟩ := h
    simp only [List.cons_append, List.append_assoc, List.nil_append, inst, hb.skip]
    exact ⟨rfl, by simp [St.claim, ev]⟩
  | .wait a b, x, S, R, st, h => by
    simp only [takesT] at h; obtain ⟨i, j, I, rfl, hb⟩ := h
    simp only [List.cons_append, List.append_assoc, List.nil_append, inst, hb.skip]
    exact ⟨rfl, by simp [St.claim, ev]⟩
  | .on _ _ _, x, S, R, st, h | .eff _, x, S, R, st, h => by
    simp only [takesT] at h; subst h; simp only [List.nil_append, inst]; exact ⟨rfl, by simp [ev]⟩
  | .say s, x, S, R, st, h => by
    simp only [takesT] at h; subst h; simp only [List.nil_append, inst]; exact ⟨rfl, by simp [ev]⟩
  | .throws e, x, S, R, st, h => by
    simp only [takesT] at h; subst h; simp only [inst]; exact ⟨rfl, by simp [ev]⟩
  | .keys ks, x, S, R, st, h => by
    simp only [takesT] at h; subst h; simp only [List.nil_append, inst]
    split <;> rename_i h <;> exact ⟨by simp [ev, h, outcome], by simp [ev]⟩
  | .el tag tr kids, x, S, R, st, h => by
    simp only [takesT] at h; obtain ⟨i, tg, I, rfl, hk⟩ := h
    simp only [List.cons_append, List.nil_append, inst, ev]
    have ih := instL_takes kids { x with p := i, before := none } I [] ((st.claim x i).sched x tag tr) hk
    rw [List.append_nil] at ih
    refine OutC.then ⟨ih.1, ?_⟩ fun st => ⟨rfl, rfl⟩
    rw [ih.2, (sched_log _ _ _ _).1]; rfl
  | .comp kids, x, S, R, st, h => by
    simp only [takesT] at h
    simp only [inst, ev]
    exact instL_takes kids x S R st h
  | .block b kids, x, S, R, st, h => by
    simp only [takesT] at h; obtain ⟨i, b', j, I, rfl, hb, hk⟩ := h
    simp only [List.cons_append, List.append_assoc, List.nil_append, inst, ev]
    split
    · rename_i hbb
      have ih := instL_takes kids { x with e := (st.claim x i).nextE, inner := some false } I (.stop j :: R)
        ((st.claim x i).cont x) (hk hbb)
      exact OutC.then ⟨ih.1, ih.2⟩ fun st => ⟨rfl, rfl⟩
    · simp only [hb.skip]
      have ih := (instL_out kids { x with e := st.nextE, inner := some false, before := some j }
        ((((st.claim x i).claim x j).detach (deepL I)).cont x)).toC
      exact OutC.then ⟨ih.1, ih.2⟩ fun st => ⟨rfl, rfl⟩
  | .bound kids f, x, S, R, st, h => by
    simp only [takesT] at h; obtain ⟨i, j, I, rfl, hb, hk⟩ := h
    simp only [List.cons_append, List.append_assoc, List.nil_append, inst, ev]
    have ih := instL_takes kids { x with e := st.nextE } I (.stop j :: R) ((st.claim x i).cont x) hk
    cases hr : instL { x with e := st.nextE } kids (some (I ++ .stop j :: R)) ((st.claim x i).cont x) with
    | mk b o =>
      rw [hr] at ih
      obtain ⟨h1, h2⟩ := ih
      cases he : (evL kids).2 with
      | none =>
        simp only [outcome, he] at h1; subst h1
        exact ⟨rfl, h2⟩
      | some e =>
        simp only [outcome, he] at h1; subst h1
        simp only [hb.skip]
        exact ⟨rfl, h2⟩
/-- `inst_takes` for a fragment. -/
theorem instL_takes : ∀ (ts : List Tm) (x : Env) (S R : List DT) (st : St), takesL ts S R →
    OutC (evL ts) (some R) st (instL x ts (some (S ++ R)) st)
  | [], x, S, R, st, h => by
    simp only [takesL] at h; subst h; simp only [instL, List.nil_append]; exact ⟨rfl, by simp [evL]⟩
  | t :: ts, x, S, R, st, h => by
    simp only [takesL] at h; obtain ⟨S1, S2, rfl, h1, h2⟩ := h
    simp only [instL, List.append_assoc]
    exact (inst_takes t x S1 (S2 ++ R) st h1).seq (instL_takes ts x S2 R _ h2)
end

/-! ## Nodes of the wrong kind -/

/-- Whether a node of a template can claim the first node of `S`: an element claims an element, a
    block, a boundary, an `{@html}` tag and waiting content claim a start marker. -/
def fits : Tm → List DT → Bool
  | .el _ _ _, .el _ _ _ :: _ => true
  | .block _ _, .start _ _ :: _ => true
  | .html _, .start _ 0 :: _ | .bound _ _, .start _ 0 :: _ | .wait _ _, .start _ 0 :: _ => true
  | .el _ _ _, _ | .block _ _, _ | .html _, _ | .bound _ _, _ | .wait _ _, _ => false
  | _, _ => true

/-- **A node of the wrong kind** (sec-hydration-mismatch): after server nodes `S1` of the nodes before
    it, a node of a template that needs an element or a marker and finds something else, or nothing,
    is a hydration mismatch. -/
theorem instL_wrong (ts : List Tm) (t : Tm) (us : List Tm) (x : Env) (S1 T : List DT) (st : St)
    (h1 : takesL ts S1 T) (he : (evL ts).2 = none) (hf : fits t T = false) :
    (instL x (ts ++ t :: us) (some (S1 ++ T)) st).2 = .error .mismatch := by
  have happ : ∀ (as bs : List Tm) (c : Cur) (st : St), instL x (as ++ bs) c st =
      (instL x as c st).next fun c st => instL x bs c st := by
    intro as
    induction as with
    | nil => intro bs c st; simp [instL, R.next]
    | cons a as ih =>
      intro bs c st
      simp only [List.cons_append, instL]
      rcases inst x a c st with ⟨b, _ | c'⟩
      · rfl
      · simp only [R.next]; rw [ih]; rfl
  have h := instL_takes ts x S1 T st h1
  rw [happ]
  cases hr : instL x ts (some (S1 ++ T)) st with
  | mk b o =>
    rw [hr] at h
    have h := h.1
    simp only [outcome, he] at h; subst h
    simp only [R.next, instL]
    have hw : (inst x t (some T) b).2 = .error .mismatch := by
      cases t with
      | text _ | on _ _ _ | eff _ | say _ | throws _ | keys _ | comp _ => simp [fits] at hf
      | el _ _ _ | block _ _ =>
        rcases T with _ | ⟨n, T⟩
        · simp [inst, mism]
        · cases n <;> simp [fits] at hf <;> simp [inst, mism]
      | html _ | bound _ _ | wait _ _ =>
        rcases T with _ | ⟨n, T⟩
        · simp [inst, mism]
        · cases n with
          | start i k =>
            cases k with
            | zero => simp [fits] at hf
            | succ k => simp [inst, mism]
          | _ => simp [inst, mism]
    rcases hx : inst x t (some T) b with ⟨b', o⟩
    rw [hx] at hw
    simp only at hw; subst hw; rfl

end SvelteSSR.Pkg18SsrHydration04
