/-
  Annex D.1, package 07-reactivity-09: the invariants of the machine.

  * `InvL`: a run record and the stored [[Deps]] of a reaction agree with the log. The signals recorded by a run are those that
    it read outside `untrack` and did not create (reactivity.owned.derived, reactivity.owned.effect-sync,
    reactivity.owned.nested-effect).
  * `InvV`: an effect of which a source among the dependencies has another version than the recorded one is not clean, and
    it is scheduled (reactivity.set.effects-may-write, reactivity.owned.nested-effect).

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Steps

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-! ### The log -/

/-- The events that say nothing about signals. -/
def quiet : Ev V → Bool
  | .own _ _ | .read _ _ _ => false
  | _ => true

/-- What the log says that run `r` records: it read `s` outside `untrack` and did not create it. -/
def Records (log : List (Ev V)) (r : Nat) (s : Sig) : Prop := Ev.read r s false ∈ log ∧ Ev.own r s ∉ log

/-- The stored dependencies `ps` are those of the run `last`, which has ended. -/
def Stored (st : St V) (ps : List Dp) (last : Option Nat) : Prop :=
  match last with
  | none => ps = []
  | some r => r < st.nr ∧ r ∉ st.runs.map (·.id) ∧ ∀ s, hasSig ps s = true ↔ Records st.log r s

/-- The records of the runs in progress and the stored dependencies agree with the log. -/
structure InvL (st : St V) : Prop where
  nodup : (st.runs.map (·.id)).Nodup
  idlt : ∀ F ∈ st.runs, F.id < st.nr
  ownlt : ∀ r s, Ev.own r s ∈ st.log → r < st.nr ∧ st.has s = true
  readlt : ∀ r s u, Ev.read r s u ∈ st.log → r < st.nr ∧ st.has s = true
  own : ∀ F ∈ st.runs, ∀ s, s ∈ F.own ↔ Ev.own F.id s ∈ st.log
  acc : ∀ F ∈ st.runs, ∀ s, hasSig F.acc s = true ↔ Records st.log F.id s
  uniq : ∀ r r' s, Ev.own r s ∈ st.log → Ev.own r' s ∈ st.log → r = r'
  effs : ∀ e, Stored st (st.effs e).deps (st.effs e).last
  ders : ∀ d, Stored st (st.ders d).deps (st.ders d).last

/-- The fields of a run that `InvL` is about. -/
def Run.core (F : Run) : Nat × List Dp × List Sig := (F.id, F.acc, F.own)

theorem core_mem {l l' : List Run} (h : l'.map Run.core = l.map Run.core) {F : Run} (hF : F ∈ l') :
    ∃ G ∈ l, G.id = F.id ∧ G.acc = F.acc ∧ G.own = F.own := by
  have : F.core ∈ l.map Run.core := h ▸ List.mem_map_of_mem hF
  obtain ⟨G, hG, he⟩ := List.mem_map.mp this
  simp only [Run.core, Prod.mk.injEq] at he
  exact ⟨G, hG, he⟩

theorem core_ids {l l' : List Run} (h : l'.map Run.core = l.map Run.core) : l'.map (·.id) = l.map (·.id) := by
  have := congrArg (List.map (fun x : Nat × List Dp × List Sig => x.1)) h
  simpa [List.map_map, Function.comp_def, Run.core] using this

theorem has_mono {a b : St V} (hn : a.ns ≤ b.ns) (hd : a.nd ≤ b.nd) {s : Sig} (h : a.has s = true) : b.has s = true := by
  cases s <;> simp only [St.has, decide_eq_true_eq] at h ⊢ <;> omega

/-- `InvL` depends on few things: the identities, reads and owned signals of the runs, the stored dependencies, and the
  events about signals. -/
theorem InvL.keep {a b : St V} (h : InvL a) (hr : b.runs.map Run.core = a.runs.map Run.core) (hn : b.nr = a.nr)
    (hs : a.ns ≤ b.ns) (hd : a.nd ≤ b.nd) {l : List (Ev V)} (hl : b.log = a.log ++ l) (hq : ∀ e ∈ l, quiet e = true)
    (he : ∀ e, ((b.effs e).deps = (a.effs e).deps ∧ (b.effs e).last = (a.effs e).last) ∨ ((b.effs e).deps = [] ∧ (b.effs e).last = none))
    (hds : ∀ d, ((b.ders d).deps = (a.ders d).deps ∧ (b.ders d).last = (a.ders d).last) ∨ ((b.ders d).deps = [] ∧ (b.ders d).last = none)) :
    InvL b := by
  have ho : ∀ r s, Ev.own r s ∈ b.log ↔ Ev.own r s ∈ a.log := by
    intro r s; rw [hl, List.mem_append]
    exact ⟨fun h => h.resolve_right (fun h => by have := hq _ h; cases this), .inl⟩
  have hrd : ∀ r s u, Ev.read r s u ∈ b.log ↔ Ev.read r s u ∈ a.log := by
    intro r s u; rw [hl, List.mem_append]
    exact ⟨fun h => h.resolve_right (fun h => by have := hq _ h; cases this), .inl⟩
  have hrec : ∀ r s, Records b.log r s ↔ Records a.log r s := by intro r s; unfold Records; rw [ho, hrd]
  have hst : ∀ ps last, Stored a ps last → Stored b ps last := by
    intro ps last hs'
    cases last with
    | none => exact hs'
    | some r =>
      obtain ⟨h1, h2, h3⟩ := hs'
      exact ⟨by rw [hn]; exact h1, by rw [core_ids hr]; exact h2, fun s => by rw [hrec]; exact h3 s⟩
  refine ⟨by rw [core_ids hr]; exact h.nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF; obtain ⟨G, hG, e1, _, _⟩ := core_mem hr hF; rw [hn, ← e1]; exact h.idlt G hG
  · intro r s hx; obtain ⟨h1, h2⟩ := h.ownlt r s ((ho r s).mp hx); exact ⟨by rw [hn]; exact h1, has_mono hs hd h2⟩
  · intro r s u hx; obtain ⟨h1, h2⟩ := h.readlt r s u ((hrd r s u).mp hx); exact ⟨by rw [hn]; exact h1, has_mono hs hd h2⟩
  · intro F hF s; obtain ⟨G, hG, e1, _, e3⟩ := core_mem hr hF; rw [← e1, ← e3, ho]; exact h.own G hG s
  · intro F hF s; obtain ⟨G, hG, e1, e2, _⟩ := core_mem hr hF; rw [← e1, ← e2, hrec]; exact h.acc G hG s
  · intro r r' s h1 h2; exact h.uniq r r' s ((ho r s).mp h1) ((ho r' s).mp h2)
  · intro e
    rcases he e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact hst _ _ (h.effs e)
    · rw [e1, e2]; rfl
  · intro d
    rcases hds d with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact hst _ _ (h.ders d)
    · rw [e1, e2]; rfl

theorem hasSig_append (ps qs : List Dp) (s : Sig) : hasSig (ps ++ qs) s = (hasSig ps s || hasSig qs s) := by
  simp [hasSig, List.any_append]

theorem hasSig_iff {ps : List Dp} {s : Sig} : hasSig ps s = true ↔ ∃ p ∈ ps, p.sig = s := by
  simp [hasSig, List.any_eq_true]

/-- The creation of a signal that does not exist, by the innermost run. -/
theorem InvL.ownS {a : St V} (h : InvL a) {s : Sig} (hs : a.has s = false) {c : St V} (h1 : c.runs = a.runs) (h2 : c.nr = a.nr)
    (h3 : a.ns ≤ c.ns) (h4 : a.nd ≤ c.nd) (h5 : c.log = a.log) (hc : c.has s = true) (h6 : c.effs = a.effs)
    (h7 : ∀ d, ((c.ders d).deps = (a.ders d).deps ∧ (c.ders d).last = (a.ders d).last) ∨ ((c.ders d).deps = [] ∧ (c.ders d).last = none)) :
    InvL (Pkg07Reactivity09.ownS s c) := by
  have hcI : InvL c := h.keep (by rw [h1]) h2 h3 h4 (l := []) (by rw [h5]; simp) (by simp) (fun e => .inl (by rw [h6]; exact ⟨rfl, rfl⟩)) h7
  have hnew : ∀ r, Ev.own r s ∉ c.log := by
    intro r hx; rw [h5] at hx; rw [(h.ownlt r s hx).2] at hs; cases hs
  have hnr : ∀ r u, Ev.read r s u ∉ c.log := by
    intro r u hx; rw [h5] at hx; rw [(h.readlt r s u hx).2] at hs; cases hs
  unfold Pkg07Reactivity09.ownS
  split
  · rename_i F rest hr
    have hF : F ∈ c.runs := by rw [hr]; exact List.mem_cons_self
    have hid : ∀ G ∈ rest, G.id ≠ F.id := by
      have := hcI.nodup; rw [hr] at this
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
      exact fun G hG => this.1 G hG
    have hrec : ∀ r t, Records (c.log ++ [Ev.own F.id s]) r t ↔ Records c.log r t := by
      intro r t
      simp only [Records, List.mem_append, List.mem_singleton, reduceCtorEq, or_false, Ev.own.injEq]
      constructor
      · rintro ⟨x, y⟩; exact ⟨x, fun hh => y (.inl hh)⟩
      · rintro ⟨x, y⟩; exact ⟨x, fun hh => hh.elim y (fun e => hnr r false (e.2 ▸ x))⟩
    have hst : ∀ ps last, Stored c ps last →
        Stored ({ c with runs := { F with own := s :: F.own } :: rest }.emit (.own F.id s)) ps last := by
      intro ps last hs'
      cases last with
      | none => exact hs'
      | some r =>
        obtain ⟨x, y, z⟩ := hs'
        rw [hr] at y
        exact ⟨x, y, fun t => by simp only [St.emit]; rw [hrec]; exact z t⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hcI.nodup; rw [hr] at this; exact this
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hG
      · exact hcI.idlt F hF
      · exact hcI.idlt G (by rw [hr]; exact List.mem_cons_of_mem _ hG)
    · intro r t hx
      simp only [St.emit, List.mem_append, List.mem_singleton, Ev.own.injEq] at hx
      rcases hx with hx | ⟨rfl, rfl⟩
      · exact hcI.ownlt r t hx
      · exact ⟨hcI.idlt F hF, hc⟩
    · intro r t u hx
      simp only [St.emit, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hx
      exact hcI.readlt r t u hx
    · intro G hG t
      simp only [St.emit, List.mem_append, List.mem_singleton, Ev.own.injEq]
      rcases List.mem_cons.mp hG with rfl | hG
      · simp only [List.mem_cons, hcI.own F hF t]
        exact ⟨fun h => h.elim (fun h => .inr ⟨trivial, h⟩) .inl, fun h => h.elim .inr (fun h => .inl h.2)⟩
      · rw [hcI.own G (by rw [hr]; exact List.mem_cons_of_mem _ hG) t]
        exact ⟨.inl, fun h => h.resolve_right (fun h => hid G hG h.1)⟩
    · intro G hG t
      simp only [St.emit]; rw [hrec]
      rcases List.mem_cons.mp hG with rfl | hG
      · exact hcI.acc F hF t
      · exact hcI.acc G (by rw [hr]; exact List.mem_cons_of_mem _ hG) t
    · intro r r' t h1 h2
      simp only [St.emit, List.mem_append, List.mem_singleton, Ev.own.injEq] at h1 h2
      rcases h1 with h1 | ⟨rfl, rfl⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
      · exact hcI.uniq r r' t h1 h2
      · subst h2; exact absurd h1 (hnew _)
      · exact absurd h2 (hnew _)
      · rfl
    · exact fun e => hst _ _ (hcI.effs e)
    · exact fun d => hst _ _ (hcI.ders d)
  · exact hcI

/-- A read by the innermost run. -/
theorem InvL.record {a : St V} (h : InvL a) {s : Sig} (hs : a.has s = true) (u : Bool) : InvL (Pkg07Reactivity09.record u s a) := by
  unfold Pkg07Reactivity09.record
  split
  · rename_i F rest hr
    have hF : F ∈ a.runs := by rw [hr]; exact List.mem_cons_self
    have hG : ∀ G ∈ rest, G ∈ a.runs := fun G hG => by rw [hr]; exact List.mem_cons_of_mem _ hG
    have hid : ∀ G ∈ rest, G.id ≠ F.id := by
      have := h.nodup; rw [hr] at this
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
      exact fun G hG => this.1 G hG
    have hown : ∀ r t, Ev.own r t ∈ a.log ++ [Ev.read F.id s u] ↔ Ev.own r t ∈ a.log := by
      intro r t; simp
    have hrec : ∀ r t, r ≠ F.id → (Records (a.log ++ [Ev.read F.id s u]) r t ↔ Records a.log r t) := by
      intro r t hne
      simp only [Records, hown, List.mem_append, List.mem_singleton, Ev.read.injEq, hne, false_and, or_false]
    have hst : ∀ ps last, Stored a ps last → Stored
        ({ a with runs := { F with acc := if (u || F.own.contains s || hasSig F.acc s) = true then F.acc
            else F.acc ++ [(⟨s, a.curVer s⟩ : Dp)] } :: rest }.emit (.read F.id s u)) ps last := by
      intro ps last hs'
      cases last with
      | none => exact hs'
      | some r =>
        obtain ⟨x, y, z⟩ := hs'
        rw [hr] at y
        have hne : r ≠ F.id := fun e => y (by simp [e])
        refine (⟨x, y, fun t => ?_⟩ : _ ∧ _ ∧ _)
        simp only [St.emit]; rw [hrec r t hne]; exact z t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e => hst _ _ (h.effs e), fun d => hst _ _ (h.ders d)⟩
    · have := h.nodup; rw [hr] at this; exact this
    · intro G hG'
      rcases List.mem_cons.mp hG' with rfl | hG'
      · exact h.idlt F hF
      · exact h.idlt G (hG G hG')
    · intro r t hx; simp only [St.emit] at hx; rw [hown] at hx; exact h.ownlt r t hx
    · intro r t w hx
      simp only [St.emit, List.mem_append, List.mem_singleton, Ev.read.injEq] at hx
      rcases hx with hx | ⟨rfl, rfl, _⟩
      · exact h.readlt r t w hx
      · exact ⟨h.idlt F hF, hs⟩
    · intro G hG' t
      simp only [St.emit]; rw [hown]
      rcases List.mem_cons.mp hG' with rfl | hG'
      · exact h.own F hF t
      · exact h.own G (hG G hG') t
    · intro G hG' t
      simp only [St.emit]
      rcases List.mem_cons.mp hG' with rfl | hG'
      · have e1 := h.acc F hF t
        have e2 := h.acc F hF s
        have e3 := h.own F hF s
        simp only [Records, hown, List.mem_append, List.mem_singleton, Ev.read.injEq, true_and]
        by_cases hc : (u || F.own.contains s || hasSig F.acc s) = true
        · rw [ite_eq_left hc, e1]
          refine ⟨fun x => ⟨.inl x.1, x.2⟩, fun x => ⟨?_, x.2⟩⟩
          rcases x.1 with y | ⟨rfl, y⟩
          · exact y
          · simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
            rcases hc with (hc | hc) | hc
            · rw [← y] at hc; cases hc
            · exact absurd (e3.mp hc) x.2
            · exact (e2.mp hc).1
        · rw [ite_eq_right hc]
          simp only [Bool.or_eq_true, List.contains_iff_mem, not_or, Bool.not_eq_true] at hc
          rw [hasSig_append, Bool.or_eq_true, e1]
          constructor
          · rintro (x | x)
            · exact ⟨.inl x.1, x.2⟩
            · obtain ⟨p, hp, hq⟩ := hasSig_iff.mp x
              rw [List.mem_singleton] at hp; subst hp; dsimp only at hq; subst hq
              exact ⟨.inr ⟨rfl, hc.1.1.symm⟩, fun y => hc.1.2 (e3.mpr y)⟩
          · rintro ⟨x | ⟨rfl, _⟩, y⟩
            · exact .inl ⟨x, y⟩
            · exact .inr (hasSig_iff.mpr ⟨_, List.mem_singleton.mpr rfl, rfl⟩)
      · rw [hrec G.id t (hid G hG')]; exact h.acc G (hG G hG') t
    · intro r r' t h1 h2; simp only [St.emit] at h1 h2; rw [hown] at h1 h2; exact h.uniq r r' t h1 h2
  · exact h

/-- The start of a run. -/
theorem InvL.push {a b : St V} (h : InvL a) {F : Run} (h1 : F.id = a.nr) (h2 : F.acc = []) (h3 : F.own = []) (hr : b.runs = F :: a.runs)
    (hn : b.nr = a.nr + 1) (hs : b.ns = a.ns) (hd : b.nd = a.nd) {e : Ev V} (hl : b.log = a.log ++ [e]) (hq : quiet e = true)
    (he : ∀ e, (b.effs e).deps = (a.effs e).deps ∧ (b.effs e).last = (a.effs e).last) (hds : b.ders = a.ders) : InvL b := by
  have hhas : ∀ s, b.has s = a.has s := by intro s; cases s <;> simp only [St.has, hs, hd]
  have ho : ∀ r s, Ev.own r s ∈ b.log ↔ Ev.own r s ∈ a.log := by
    intro r s; rw [hl, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.resolve_right (fun h => by rw [← h] at hq; cases hq), .inl⟩
  have hrd : ∀ r s u, Ev.read r s u ∈ b.log ↔ Ev.read r s u ∈ a.log := by
    intro r s u; rw [hl, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.resolve_right (fun h => by rw [← h] at hq; cases hq), .inl⟩
  have hrec : ∀ r s, Records b.log r s ↔ Records a.log r s := by intro r s; unfold Records; rw [ho, hrd]
  have hst : ∀ ps last, Stored a ps last → Stored b ps last := by
    intro ps last hs'
    cases last with
    | none => exact hs'
    | some r =>
      obtain ⟨x, y, z⟩ := hs'
      refine ⟨by omega, ?_, fun s => by rw [hrec]; exact z s⟩
      rw [hr, List.map_cons, List.mem_cons, not_or]
      exact ⟨by omega, y⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, h.nodup⟩
    obtain ⟨G, hG, e1⟩ := List.mem_map.mp hx
    have := h.idlt G hG; omega
  · intro G hG; rw [hr] at hG
    rcases List.mem_cons.mp hG with rfl | hG
    · omega
    · have := h.idlt G hG; omega
  · intro r s hx; rw [ho] at hx; rw [hhas]; have := h.ownlt r s hx; exact ⟨by omega, this.2⟩
  · intro r s u hx; rw [hrd] at hx; rw [hhas]; have := h.readlt r s u hx; exact ⟨by omega, this.2⟩
  · intro G hG s; rw [hr] at hG; rw [ho]
    rcases List.mem_cons.mp hG with rfl | hG
    · rw [h3, h1]; exact ⟨fun h => absurd h List.not_mem_nil, fun hx => absurd (h.ownlt _ _ hx).1 (Nat.lt_irrefl _)⟩
    · exact h.own G hG s
  · intro G hG s; rw [hr] at hG; rw [hrec]
    rcases List.mem_cons.mp hG with rfl | hG
    · rw [h2, h1]; exact ⟨fun hx => (by cases hx), fun hx => absurd (h.readlt _ _ _ hx.1).1 (Nat.lt_irrefl _)⟩
    · exact h.acc G hG s
  · intro r r' s x y; exact h.uniq r r' s ((ho r s).mp x) ((ho r' s).mp y)
  · intro e; rw [(he e).1, (he e).2]; exact hst _ _ (h.effs e)
  · intro d; rw [hds]; exact hst _ _ (h.ders d)

/-- The end of the innermost run `F`, whose reads become the dependencies of a reaction. -/
theorem InvL.pop {a b : St V} (h : InvL a) {F : Run} {rest : List Run} (hr : a.runs = F :: rest)
    (hrb : b.runs.map Run.core = rest.map Run.core) (hn : b.nr = a.nr) (hs : b.ns = a.ns) (hd : b.nd = a.nd) {l : List (Ev V)}
    (hl : b.log = a.log ++ l) (hq : ∀ e ∈ l, quiet e = true)
    (he : ∀ e, ((b.effs e).deps = (a.effs e).deps ∧ (b.effs e).last = (a.effs e).last) ∨
      ((∀ s, hasSig (b.effs e).deps s = hasSig F.acc s) ∧ (b.effs e).last = some F.id))
    (hds : ∀ d, ((b.ders d).deps = (a.ders d).deps ∧ (b.ders d).last = (a.ders d).last) ∨
      ((∀ s, hasSig (b.ders d).deps s = hasSig F.acc s) ∧ (b.ders d).last = some F.id)) : InvL b := by
  have hF : F ∈ a.runs := by rw [hr]; exact List.mem_cons_self
  have hhas : ∀ s, b.has s = a.has s := by intro s; cases s <;> simp only [St.has, hs, hd]
  have ho : ∀ r s, Ev.own r s ∈ b.log ↔ Ev.own r s ∈ a.log := by
    intro r s; rw [hl, List.mem_append]
    exact ⟨fun h => h.resolve_right (fun h => by have := hq _ h; cases this), .inl⟩
  have hrd : ∀ r s u, Ev.read r s u ∈ b.log ↔ Ev.read r s u ∈ a.log := by
    intro r s u; rw [hl, List.mem_append]
    exact ⟨fun h => h.resolve_right (fun h => by have := hq _ h; cases this), .inl⟩
  have hrec : ∀ r s, Records b.log r s ↔ Records a.log r s := by intro r s; unfold Records; rw [ho, hrd]
  have hnd := h.nodup; rw [hr, List.map_cons, List.nodup_cons] at hnd
  have hst : ∀ ps last, Stored a ps last → Stored b ps last := by
    intro ps last hs'
    cases last with
    | none => exact hs'
    | some r =>
      obtain ⟨x, y, z⟩ := hs'
      rw [hr, List.map_cons, List.mem_cons, not_or] at y
      exact ⟨by omega, by rw [core_ids hrb]; exact y.2, fun s => by rw [hrec]; exact z s⟩
  have hnew : ∀ ps last, (∀ s, hasSig ps s = hasSig F.acc s) → last = some F.id → Stored b ps last := by
    intro ps last h1 h2; subst h2
    exact ⟨by rw [hn]; exact h.idlt F hF, by rw [core_ids hrb]; exact hnd.1, fun s => by rw [hrec, h1]; exact h.acc F hF s⟩
  have hG : ∀ G ∈ b.runs, ∃ G' ∈ a.runs, G'.id = G.id ∧ G'.acc = G.acc ∧ G'.own = G.own := by
    intro G hG; obtain ⟨G', h1, h2⟩ := core_mem hrb hG; exact ⟨G', by rw [hr]; exact List.mem_cons_of_mem _ h1, h2⟩
  refine ⟨by rw [core_ids hrb]; exact hnd.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G h'; obtain ⟨G', h1, e1, _, _⟩ := hG G h'; rw [hn, ← e1]; exact h.idlt G' h1
  · intro r s hx; rw [ho] at hx; rw [hhas, hn]; exact h.ownlt r s hx
  · intro r s u hx; rw [hrd] at hx; rw [hhas, hn]; exact h.readlt r s u hx
  · intro G h' s; obtain ⟨G', h1, e1, _, e3⟩ := hG G h'; rw [ho, ← e1, ← e3]; exact h.own G' h1 s
  · intro G h' s; obtain ⟨G', h1, e1, e2, _⟩ := hG G h'; rw [hrec, ← e1, ← e2]; exact h.acc G' h1 s
  · intro r r' s x y; exact h.uniq r r' s ((ho r s).mp x) ((ho r' s).mp y)
  · intro e
    rcases he e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact hst _ _ (h.effs e)
    · exact hnew _ _ e1 e2
  · intro d
    rcases hds d with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact hst _ _ (h.ders d)
    · exact hnew _ _ e1 e2

theorem pass_core (ws : List Nat) (l : List Run) : (pass ws l).map Run.core = l.map Run.core := by cases l <;> rfl

theorem noteWrite_core (i : Nat) (st : St V) : (noteWrite i st).runs.map Run.core = st.runs.map Run.core := by
  unfold noteWrite; split
  · rename_i h; rw [h]; rfl
  · rfl

/-- What a change of [[Status]], of the tree and of the lists of effects leaves. -/
theorem noteWrite_rest (i : Nat) (st : St V) : (noteWrite i st).effs = st.effs ∧ (noteWrite i st).ders = st.ders ∧ (noteWrite i st).log = st.log ∧
    (noteWrite i st).nr = st.nr ∧ (noteWrite i st).ns = st.ns ∧ (noteWrite i st).nd = st.nd ∧ (noteWrite i st).ne = st.ne ∧
    (noteWrite i st).sver = st.sver ∧ (noteWrite i st).sval = st.sval ∧ (noteWrite i st).wv = st.wv ∧ (noteWrite i st).sched = st.sched ∧
    (noteWrite i st).coll = st.coll := by
  unfold noteWrite; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `InvL` for a change that touches no run and no stored dependency. -/
theorem InvL.quietly {a b : St V} (h : InvL a) (hr : b.runs = a.runs) (hn : b.nr = a.nr) (hs : b.ns = a.ns) (hd : b.nd = a.nd)
    (hl : b.log = a.log) (he : ∀ e, (b.effs e).deps = (a.effs e).deps ∧ (b.effs e).last = (a.effs e).last) (hds : b.ders = a.ders) : InvL b :=
  h.keep (by rw [hr]) hn (Nat.le_of_eq hs.symm) (Nat.le_of_eq hd.symm) (l := []) (by rw [hl]; simp) (by simp) (fun e => .inl (he e))
    (fun d => .inl (by rw [hds]; exact ⟨rfl, rfl⟩))

theorem fset_same_fields {α β : Type} (g : α → β) (f : Nat → α) (e : Nat) (r : α) (h : g r = g (f e)) (x : Nat) : g (fset f e r x) = g (f x) := by
  by_cases hx : x = e
  · subst hx; rw [fset_same]; exact h
  · rw [fset_ne _ _ hx]

theorem fset_dl (f : Nat → ER V) (e : Nat) (r : ER V) (h1 : r.deps = (f e).deps) (h2 : r.last = (f e).last) (x : Nat) :
    (fset f e r x).deps = (f x).deps ∧ (fset f e r x).last = (f x).last :=
  ⟨fset_same_fields (·.deps) f e r h1 x, fset_same_fields (·.last) f e r h2 x⟩

theorem mark_dl (i : Nat) (st : St V) (x : Nat) :
    ((mark i st).effs x).deps = (st.effs x).deps ∧ ((mark i st).effs x).last = (st.effs x).last := by
  show (if hits i st x then { st.effs x with status := marked i (st.effs x) } else st.effs x).deps = _ ∧
    (if hits i st x then { st.effs x with status := marked i (st.effs x) } else st.effs x).last = _
  split <;> exact ⟨rfl, rfl⟩

theorem kill_dl (self : Bool) (e : Nat) (st : St V) (x : Nat) :
    ((kill self e st).effs x).deps = (st.effs x).deps ∧ ((kill self e st).effs x).last = (st.effs x).last := by
  unfold kill; dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem drop_invL {a : St V} (h : InvL a) (e : Nat) : InvL (drop e a) := by
  unfold drop; split
  · exact h.quietly rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl
  · exact h

theorem step_invL {fl : Bool} {a b : St V} (m : Step cf fl a b) (h : InvL a) : InvL b := by
  cases m with
  | say v => exact h.keep rfl rfl (Nat.le_refl _) (Nat.le_refl _) (l := [.say v]) rfl (by simp [quiet]) (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => .inl ⟨rfl, rfl⟩)
  | newSrc v =>
    exact h.ownS (s := .src a.ns) (by simp [St.has]) rfl rfl (Nat.le_succ _) (Nat.le_refl _) rfl (by simp [St.has]) rfl (fun _ => .inl ⟨rfl, rfl⟩)
  | newDer fn =>
    refine h.ownS (s := .der a.nd) (by simp [St.has]) rfl rfl (Nat.le_refl _) (Nat.le_succ _) rfl (by simp [St.has]) rfl (fun d => ?_)
    by_cases hd : d = a.nd
    · subst hd; exact .inr (by simp)
    · exact .inl (by simp [fset_ne _ _ hd])
  | newEff kind fn =>
    refine h.keep rfl rfl (Nat.le_refl _) (Nat.le_refl _) (l := []) (by simp [newEff]) (by simp) (fun e => ?_) (fun _ => .inl ⟨rfl, rfl⟩)
    by_cases he : e = a.ne
    · subst he; exact .inr (by simp [newEff])
    · exact .inl (by simp [newEff, fset_ne _ _ he])
  | attach e =>
    unfold attach; split
    · rename_i p _
      exact h.quietly rfl rfl rfl rfl rfl (fset_dl a.effs p _ rfl rfl) rfl
    · exact h
  | record u s hs => exact h.record hs u
  | wr i v hi =>
    unfold wr
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := noteWrite_rest i (mark i (put i v a))
    refine h.keep (noteWrite_core i _) e4 (Nat.le_of_eq e5.symm) (Nat.le_of_eq e6.symm) (l := [.wrote a.ae i v]) e3 (by simp [quiet]) (fun e => .inl ?_)
      (fun d => .inl (by rw [e2]; exact ⟨rfl, rfl⟩))
    rw [e1]; exact mark_dl i (put i v a) e
  | beginD d => exact h.push (F := { id := a.nr, rx := .der d, ae := (a.ders d).owner, start := a.wv }) rfl rfl rfl rfl rfl rfl rfl (e := .start a.nr (.der d)) rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl
  | beginE e _ _ =>
    exact h.push (F := { id := a.nr, rx := .eff e, ae := some e, start := a.wv }) rfl rfl rfl rfl rfl rfl rfl (e := .start a.nr (.eff e)) rfl rfl
      (fset_dl a.effs e _ rfl rfl) rfl
  | endD v =>
    unfold endD; split
    · rename_i id d ae s acc own ws rest hr
      refine h.pop hr (b := _) ?_ rfl rfl rfl (l := []) (by simp) (by simp) (fun _ => .inl ⟨rfl, rfl⟩) (fun x => ?_)
      · dsimp only; split
        · exact pass_core _ _
        · rfl
      · by_cases hx : x = d
        · subst hx; refine .inr ⟨fun t => ?_, by simp⟩
          simp [hasSig, List.any_map, Function.comp_def]
        · exact .inl (by simp [fset_ne _ _ hx])
    · exact h
  | endE =>
    unfold endE; split
    · rename_i F rest hr
      split
      · rename_i e _
        refine h.pop hr (pass_core _ _) rfl rfl rfl (l := []) (by simp) (by simp) (fun x => ?_) (fun _ => .inl ⟨rfl, rfl⟩)
        by_cases hx : x = e
        · subst hx; exact .inr (by simp)
        · exact .inl (by simp [fset_ne _ _ hx])
      · exact h
    · exact h
  | endErr =>
    unfold endErr; split
    · rename_i F rest hr
      split
      · rename_i e _
        refine h.pop hr rfl rfl rfl rfl (l := [.fail e]) rfl (by simp [quiet]) (fun x => ?_) (fun _ => .inl ⟨rfl, rfl⟩)
        by_cases hx : x = e
        · subst hx; exact .inr (by simp [St.emit])
        · exact .inl (by simp [St.emit, fset_ne _ _ hx])
      · exact h
    · exact h
  | kill self e =>
    exact h.quietly rfl rfl rfl rfl rfl (kill_dl self e a) rfl
  | drop e => exact drop_invL h e
  | settle e =>
    unfold settle; split
    · exact drop_invL (InvL.quietly (b := a.setE e { a.effs e with status := .clean }) h rfl rfl rfl rfl rfl
        (fset_dl a.effs e _ rfl rfl) rfl) e
    · exact h
  | prune => exact h.quietly rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl
  | takeUsers => exact h.quietly rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl

theorem Steps.invL {fl : Bool} {a b : St V} (m : Steps cf fl a b) (h : InvL a) : InvL b := by
  induction m with
  | refl => exact h
  | snoc _ s ih => exact step_invL s ih

end SvelteReactivity.Pkg07Reactivity09
