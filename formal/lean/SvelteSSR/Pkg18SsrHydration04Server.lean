/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: the documents of the executable model.

  * `load` puts trees into the document of a state; `load_good`: the state stays well formed, so the
    hypothesis `Good` of the theorems holds for every state that the command `hydrate-fail` starts
    from;
  * `serveL` is the server output of a template (sec-server-rendering); `serve_srv`: nodes that form
    this output satisfy the hypothesis `srvL` (and `takesL`, by `takesL_sep`) of the theorems about hydration;
  * `mount_unmount`, `recovered_unmount`: the container that `mount` or `hydrate` returned is that of
    the live instance: destroying it removes all that the call made (api.hydrate.mismatch-recover).
-/
import SvelteSSR.Pkg18SsrHydration04Hydrate

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-- A tree of nodes without handles. -/
inductive HT where
  | text (s : String)
  | el (tag : String) (kids : List HT)
  | start (b : Nat)
  | stop
  | other
deriving Repr, BEq, Inhabited

/-- Append a new node, which no effect owns, to the children of `p`. -/
def St.put (st : St) (p : Nat) (k : NK) : St :=
  { st with len := st.len + 1, kind := upd st.kind st.len k, kids := upd st.kids p (st.kids p ++ [st.len]) }

mutual
/-- Append a tree to the children of `p`. -/
def load (p : Nat) : HT → St → St
  | .text s, st => st.put p (.text s)
  | .el tag ks, st => loadL st.len ks (st.put p (.el tag))
  | .start b, st => st.put p (.start b)
  | .stop, st => st.put p .stop
  | .other, st => st.put p .other
/-- Append trees to the children of `p`. -/
def loadL (p : Nat) : List HT → St → St
  | [], st => st
  | t :: ts, st => loadL p ts (load p t st)
end

/-- A new node without a parent, such as a target. -/
def St.target (st : St) (tag : String) : St := { st with len := st.len + 1, kind := upd st.kind st.len (.el tag) }

theorem grow_good {st st' : St} (hg : Good st) (hl : st.len ≤ st'.len) (hk : ∀ q n, n ∈ st'.kids q → q < n ∧ n < st'.len)
    (h1 : st'.nextE = st.nextE) (h2 : st'.lists = st.lists) : Good st' := by
  simp only [St.lists, Prod.mk.injEq] at h2
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h2
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l1, h1]; exact hg.conts
  · rw [l2, h1]; exact fun o ho => ⟨(hg.own o ho).1, Nat.lt_of_lt_of_le (hg.own o ho).2 hl⟩
  · rw [l3, h1]; exact fun o ho => ⟨(hg.binds o ho).1, Nat.lt_of_lt_of_le (hg.binds o ho).2 hl⟩
  · rw [l4, h1]; exact hg.lis
  · rw [l5, h1]; exact hg.queue
  · rw [l6, h1]
    intro o ho
    have h := hg.tasks o ho
    exact ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2.1 hl, fun j hj => Nat.lt_of_lt_of_le (h.2.2.2.1 j hj) hl,
      okC_mono hl _ h.2.2.2.2⟩

theorem target_good {st : St} (tag : String) (hg : Good st) : Good (st.target tag) :=
  grow_good hg (Nat.le_succ _) (fun q n hn => ⟨(hg.kids q n hn).1, Nat.lt_succ_of_lt (hg.kids q n hn).2⟩) rfl rfl

theorem put_good {st : St} {p : Nat} (k : NK) (hg : Good st) (hp : p < st.len) : Good (st.put p k) := by
  refine grow_good hg (Nat.le_succ _) (fun q n hn => ?_) rfl rfl
  simp only [St.put, upd] at hn ⊢
  split at hn
  · rename_i hq; subst hq
    rcases List.mem_append.mp hn with hn | hn
    · have := hg.kids q n hn; omega
    · simp only [List.mem_singleton] at hn; omega
  · have := hg.kids q n hn; omega

mutual
theorem load_good : ∀ (t : HT) (p : Nat) (st : St), Good st → p < st.len →
    Good (load p t st) ∧ st.len ≤ (load p t st).len
  | .text s, p, st, hg, hp => ⟨put_good _ hg hp, Nat.le_succ _⟩
  | .start b, p, st, hg, hp => ⟨put_good _ hg hp, Nat.le_succ _⟩
  | .stop, p, st, hg, hp => ⟨put_good _ hg hp, Nat.le_succ _⟩
  | .other, p, st, hg, hp => ⟨put_good _ hg hp, Nat.le_succ _⟩
  | .el tag ks, p, st, hg, hp => by
    have h := loadL_good ks st.len (st.put p (.el tag)) (put_good _ hg hp) (Nat.lt_succ_self _)
    exact ⟨h.1, Nat.le_trans (Nat.le_succ _) h.2⟩
/-- `load` keeps states well formed. -/
theorem loadL_good : ∀ (ts : List HT) (p : Nat) (st : St), Good st → p < st.len →
    Good (loadL p ts st) ∧ st.len ≤ (loadL p ts st).len
  | [], p, st, hg, _ => ⟨hg, Nat.le_refl _⟩
  | t :: ts, p, st, hg, hp => by
    have h1 := load_good t p st hg hp
    have h2 := loadL_good ts p _ h1.1 (Nat.lt_of_lt_of_le hp h1.2)
    exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩
end

/-! ## The server output of a template -/

mutual
/-- The nodes that the browser makes from the server output of a node (sec-server-rendering), with the
    values `cells` of the state variables on the server: an empty text has no node, scripts,
    listeners and `$effect` leave nothing, and an exception does not happen on the server. -/
def serve (cells : String → String) : Tm → List HT
  | .text e => if e.val cells = "" then [] else [.text (e.val cells)]
  | .html s => .start 0 :: (if s = "" then [] else [.text s]) ++ [.stop]
  | .el tag _ kids => [.el tag (serveL cells kids)]
  | .block b kids => .start b :: serveL cells kids ++ [.stop]
  | .comp kids => serveL cells kids
  | .bound kids _ => .start 0 :: serveL cells kids ++ [.stop]
  | .wait a _ => .start 0 :: serveL cells a ++ [.stop]
  | .on _ _ _ | .eff _ | .say _ | .throws _ | .keys _ => []
/-- `serve` of each node. -/
def serveL (cells : String → String) : List Tm → List HT
  | [] => []
  | t :: ts => serve cells t ++ serveL cells ts
end

mutual
/-- A tree without its handles. -/
def er : DT → HT
  | .text _ s => .text s
  | .el _ tag ks => .el tag (erL ks)
  | .start _ b => .start b
  | .stop _ => .stop
  | .other _ => .other
/-- `er` of each tree. -/
def erL : List DT → List HT
  | [] => []
  | t :: ts => er t :: erL ts
end

theorem erL_append : ∀ (S : List DT) (a b : List HT), erL S = a ++ b →
    ∃ S1 S2, S = S1 ++ S2 ∧ erL S1 = a ∧ erL S2 = b
  | S, [], b, h => ⟨[], S, rfl, rfl, h⟩
  | [], x :: a, b, h => by simp [erL] at h
  | t :: S, x :: a, b, h => by
    simp only [erL, List.cons_append, List.cons.injEq] at h
    obtain ⟨S1, S2, rfl, h1, h2⟩ := erL_append S a b h.2
    exact ⟨t :: S1, S2, rfl, by simp [erL, h.1, h1], h2⟩

theorem erL_nil {S : List DT} (h : erL S = []) : S = [] := by cases S <;> simp [erL] at h ⊢

theorem erL_stop {S : List DT} (h : erL S = [.stop]) : ∃ j, S = [.stop j] := by
  cases S with
  | nil => simp [erL] at h
  | cons t S =>
    simp only [erL, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases t <;> simp [er] at h1
    exact ⟨_, by rw [erL_nil h2]⟩

theorem erL_text {S : List DT} {s : String} (h : erL S = [.text s]) : ∃ i, S = [.text i s] := by
  cases S with
  | nil => simp [erL] at h
  | cons t S =>
    simp only [erL, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases t <;> simp [er] at h1
    exact ⟨_, by rw [erL_nil h2, h1]⟩

theorem erL_block {S : List DT} {b : Nat} {a : List HT} (h : erL S = .start b :: a ++ [.stop]) :
    ∃ i I j, S = .start i b :: I ++ [.stop j] ∧ erL I = a := by
  cases S with
  | nil => simp [erL] at h
  | cons t S =>
    simp only [erL, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases t <;> simp [er] at h1
    obtain ⟨I, J, rfl, h3, h4⟩ := erL_append S a _ h2
    obtain ⟨j, rfl⟩ := erL_stop h4
    exact ⟨_, I, j, by rw [h1]; rfl, h3⟩

mutual
theorem serveT_srv (cells : String → String) : ∀ (t : Tm) (S : List DT), erL S = serve cells t → srvT t S
  | .text e, S, h => by
    simp only [serve] at h
    simp only [srvT]
    split at h
    · exact .inl (erL_nil h)
    · obtain ⟨i, rfl⟩ := erL_text h; exact .inr ⟨i, _, rfl⟩
  | .html s, S, h => by
    simp only [serve] at h
    obtain ⟨i, I, j, rfl, hI⟩ := erL_block h
    simp only [srvT]
    refine ⟨i, j, I, rfl, ?_⟩
    split at hI
    · rw [erL_nil hI]; exact bal_nil
    · obtain ⟨k, rfl⟩ := erL_text hI; exact bal_text _ _
  | .el tag tr kids, S, h => by
    simp only [serve] at h
    cases S with
    | nil => simp [erL] at h
    | cons t S =>
      simp only [erL, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases t <;> simp only [er, HT.el.injEq, reduceCtorEq] at h1
      simp only [srvT]
      exact ⟨_, _, _, by rw [erL_nil h2], serve_srv cells kids _ h1.2⟩
  | .block b kids, S, h => by
    simp only [serve] at h
    obtain ⟨i, I, j, rfl, hI⟩ := erL_block h
    simp only [srvT]
    have := serve_srv cells kids I hI
    exact ⟨i, b, j, I, rfl, srvL_bal _ _ this, fun _ => this⟩
  | .bound kids f, S, h => by
    simp only [serve] at h
    obtain ⟨i, I, j, rfl, hI⟩ := erL_block h
    simp only [srvT]
    exact ⟨i, j, I, rfl, serve_srv cells kids I hI⟩
  | .wait a b, S, h => by
    simp only [serve] at h
    obtain ⟨i, I, j, rfl, hI⟩ := erL_block h
    simp only [srvT]
    exact ⟨i, j, I, rfl, srvL_bal _ _ (serve_srv cells a I hI)⟩
  | .comp kids, S, h => by simp only [serve] at h; simp only [srvT]; exact serve_srv cells kids S h
  | .on _ _ _, S, h | .eff _, S, h | .say _, S, h | .throws _, S, h | .keys _, S, h => by
    simp only [serve] at h; simp only [srvT]; exact erL_nil h
/-- **The server output of a template** satisfies `srvL` (the hypothesis of `Output`), whatever the
    values of the state variables were on the server. -/
theorem serve_srv (cells : String → String) : ∀ (ts : List Tm) (S : List DT), erL S = serveL cells ts → srvL ts S
  | [], S, h => by simp only [serveL] at h; simp only [srvL]; exact erL_nil h
  | t :: ts, S, h => by
    simp only [serveL] at h
    obtain ⟨S1, S2, rfl, h1, h2⟩ := erL_append S _ _ h
    simp only [srvL]
    exact ⟨S1, S2, rfl, serveT_srv cells t S1 h1, serve_srv cells ts S2 h2⟩
end

/-! ## The returned instance -/

/-- Destroying the container that `mount` returned removes all that the mount made. -/
theorem mount_unmount (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len) (hb : ∀ j, before = some j → j < st.len) (he : (evL b).2 = none) :
    ∃ r, (mount m p before b st).2 = .ok r ∧ ((mount m p before b st).1.destroy r).lists = st.lists ∧
      ∀ q, q < st.len → ((mount m p before b st).1.destroy r).kids q = st.kids q := by
  have h2 := (instL_step b ⟨p, st.nextE, before, m.intro, m.dev, none⟩ none st.root (good_root hg)
    (by simp [St.root]) hp hb trivial).1
  have h1 := (mount_ok m p before b st hg hp hb he).1
  refine ⟨st.nextE, h1, ?_⟩
  unfold mount at h1 ⊢
  rcases hr : instL ⟨p, st.nextE, before, m.intro, m.dev, none⟩ b none st.root with ⟨st', (_ | _) | _⟩ <;>
    rw [hr] at h1 h2
  · simp at h1
  · simp at h1
  · obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg h2
    exact ⟨by simp only [St.lists, d1, d2, d3, d4, d5, d6], fun q hq => (destroy_exact hg h2 q hq).1⟩

/-- **The returned object is that of the mounted instance** (api.hydrate.mismatch-recover): after a
    recovery, destroying the root container that `hydrate` returned leaves the target empty, and the
    listeners, callbacks, text effects and waiting content as they were before the call. -/
theorem recovered_unmount {dev : Bool} {intro rec : Option Bool} {p : Nat} {a : List Tm} {st : St} (b : List Tm)
    (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) (hr : rec ≠ some false)
    (hb : (evL b).2 = none) :
    ∃ st' r, hydrate dev intro rec p a b st = (st', .ok r) ∧ (st'.destroy r).lists = st.lists ∧
      (st'.destroy r).kids p = [] := by
  obtain ⟨st1, h1, h2, h3, h4, h5, h6, h7⟩ := recovers b hg hp h hr
  obtain ⟨r, m1, m2, m3⟩ := mount_unmount (modeOf dev intro) p none b st1 h2 (by omega) (by simp) hb
  exact ⟨(mount (modeOf dev intro) p none b st1).1, r, by rw [h1, ← m1], m2.trans h4, (m3 p (by omega)).trans h3⟩

end SvelteSSR.Pkg18SsrHydration04
