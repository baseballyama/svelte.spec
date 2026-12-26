/-
  Annex D.6 (SvelteRender), package 15-components-07: the invariant of the machine (`Inv`, `inv_reach`).

  * `Frames`: the current component context, ActiveReaction and the active effect are those of the
    innermost activity on the control stack (an initialization, a run of a reaction, ...), at every depth
    (the active effect in a run of a reaction is the effect itself, or the parent of the derived);
    so each operation restores what was current before it (sec-instantiatecomponent step 6, sec-mount
    step 2.e, sec-updatereaction step 9).
  * `Core`: the context maps (`Maps`), and that every function that belongs to the content of a snippet is
    stored with the component context of the component that renders the snippet.
  * [[Initialized]] is false exactly for the contexts whose initialization is on the control stack.
-/
import SvelteRender.Pkg15Components07Maps

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-- Code that is part of the content of a snippet runs while the context of the component that renders the
    snippet is current (context.snippet-content). -/
def hostOk (e : Env) (c : Option Nat) : Prop := ∀ b, e.host = some b → c = some b

/-- The current component context `c`, ActiveReaction `q` and the active effect `f` agree with the control
    stack, and the saved values with what is below. -/
def Frames (rs : List Reac) (ini : List Bool) (home : List (Option Nat)) :
    List Instr → Option Nat → Option Nat → Option Nat → Prop
  | [], c, q, f => c = none ∧ q = none ∧ f = none
  | .stmt _ e :: t, c, q, f => hostOk e c ∧ Frames rs ini home t c q f
  | .script _ e i :: t, c, q, f => (hostOk e c ∧ c = some i) ∧ Frames rs ini home t c q f
  | .legacyInit i :: t, c, q, f => c = some i ∧ Frames rs ini home t c q f
  | .endInit i p r :: t, c, q, f =>
    (c = some i ∧ q = none ∧ ini[i]? = some false ∧ home[i]? = some f) ∧ Frames rs ini home t p r f
  | .endMount i p r g :: t, c, q, _ => (c = some i ∧ q = none ∧ ini[i]? = some false) ∧ Frames rs ini home t p r g
  | .endRun i p r g :: t, c, q, f =>
    ((∃ R, rs[i]? = some R ∧ c = R.ctx ∧ f = if R.kind = .derived then R.parent else some i) ∧ q = some i) ∧
      Frames rs ini home t p r g
  | .endBranch _ r g :: t, c, q, _ => q = none ∧ Frames rs ini home t c r g
  | .endTears r :: t, c, q, f => q = none ∧ Frames rs ini home t c r f
  | .resume i _ e :: t, c, q, f =>
    (ini[i]? = some true ∧ hostOk e (some i) ∧ c = none ∧ q = none ∧ f = none) ∧ Frames rs ini home t none none none
  | .endResume i :: t, c, q, _ => (c = some i ∧ q = none ∧ ini[i]? = some true) ∧ Frames rs ini home t none none none
  | .refresh _ :: t, c, q, f | .scan _ _ :: t, c, q, f | .dep _ :: t, c, q, f | .cmp _ _ _ _ :: t, c, q, f
  | .tears _ :: t, c, q, f | .start _ :: t, c, q, f | .kill _ :: t, c, q, f | .passR :: t, c, q, f
  | .passU :: t, c, q, f | .flush :: t, c, q, f => Frames rs ini home t c q f

/-- The contexts whose initialization has not finished, innermost first. -/
def inits : List Instr → List Nat
  | [] => []
  | .endInit i _ _ :: t | .endMount i _ _ _ :: t => i :: inits t
  | _ :: t => inits t

/-- The invariant of the control stack. -/
structure Code (rs : List Reac) (ini : List Bool) (home : List (Option Nat)) (code : List Instr)
    (c q f : Option Nat) : Prop where
  frames : Frames rs ini home code c q f
  unfinished : ∀ i : Nat, ini[i]? = some false → i ∈ inits code
  desc : (inits code).Pairwise (· > ·)

/-- What a step never changes of a reaction. -/
def Reac.fixed (R : Reac) : Kind × Option Nat × List Clo × Option Nat × Bool := (R.kind, R.ctx, R.fn, R.parent, R.track)

/-- The reactions stay, with their kind, [[Context]], function and parent (sec-updatereaction). -/
def Ext (rs rs' : List Reac) : Prop :=
  ∀ (i : Nat) (R : Reac), rs[i]? = some R → ∃ R', rs'[i]? = some R' ∧ R'.fixed = R.fixed

/-- What holds of a reaction when there are `n` component contexts. -/
def ROk (n : Nat) (R : Reac) : Prop :=
  (∀ c, R.ctx = some c → c < n) ∧ (∀ f ∈ R.fn, hostOk f.env R.ctx) ∧ ∀ f ∈ R.teardowns, f.env.host = none

/-- The invariant of the rest of the state. -/
structure Core (x : Ctx) (born : List Nat) (runes ini : List Bool) (home : List (Option Nat)) (rs : List Reac)
    (deferred : List Deferred) (legacy : List (Nat × LKind × Clo)) (waiting : List (Nat × List Stmt × Env))
    (handlers : List Clo) : Prop where
  maps : Maps x born
  lenR : runes.length = x.recs.length
  lenI : ini.length = x.recs.length
  lenH : home.length = x.recs.length
  rs : ∀ R ∈ rs, ROk x.recs.length R
  defs : ∀ d ∈ deferred, ∀ f ∈ d.fn, hostOk f.env (some d.ctx)
  legs : ∀ e ∈ legacy, hostOk e.2.2.env (some e.1)
  wait : ∀ w ∈ waiting, w.1 < x.recs.length ∧ hostOk w.2.2 (some w.1)
  hand : ∀ h ∈ handlers, h.env.host = none

/-- The invariant of the machine. -/
structure Inv (s : St) : Prop where
  core : Core s.x s.born s.runes s.inited s.home s.rs s.deferred s.legacy s.waiting s.handlers
  code : Code s.rs s.inited s.home s.code s.x.cur s.run s.eff

theorem inv_init : Inv {} := by
  refine ⟨⟨maps_init, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩⟩ <;> simp [inits]

/-! ## Reactions -/

theorem ext_refl (rs : List Reac) : Ext rs rs := fun _ R h => ⟨R, h, rfl⟩

theorem ext_trans {a b c : List Reac} (h : Ext a b) (h' : Ext b c) : Ext a c := by
  intro i R hR
  obtain ⟨R', h1, h2⟩ := h i R hR
  obtain ⟨R'', h3, h4⟩ := h' i R' h1
  exact ⟨R'', h3, h4.trans h2⟩

theorem ext_append (rs l : List Reac) : Ext rs (rs ++ l) := by
  intro i R h
  exact ⟨R, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, rfl⟩

theorem ext_modify (rs : List Reac) (i : Nat) (f : Reac → Reac) (hf : ∀ R, (f R).fixed = R.fixed) :
    Ext rs (rs.modify i f) := by
  intro j R h
  rw [List.getElem?_modify]
  by_cases e : i = j
  · exact ⟨f R, by simp [e, h], hf R⟩
  · exact ⟨R, by simp [e, h], rfl⟩

theorem ext_map (rs : List Reac) (f : Reac → Reac) (hf : ∀ R, (f R).fixed = R.fixed) : Ext rs (rs.map f) := by
  intro j R h
  exact ⟨f R, by simp [h], hf R⟩

theorem detach_fixed (r : Nat) (R : Reac) : (detach r R).fixed = R.fixed := by
  unfold detach; split <;> rfl

theorem rok_mono {n m : Nat} (h : n ≤ m) {R : Reac} (hR : ROk n R) : ROk m R :=
  ⟨fun c hc => Nat.lt_of_lt_of_le (hR.1 c hc) h, hR.2⟩

theorem rok_modify {n : Nat} {rs : List Reac} (h : ∀ R ∈ rs, ROk n R) (i : Nat) (f : Reac → Reac)
    (hf : ∀ R, ROk n R → ROk n (f R)) : ∀ R ∈ rs.modify i f, ROk n R := by
  intro R hR
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hR
  rw [List.getElem?_modify] at hj
  cases hq : rs[j]? with
  | none => simp [hq] at hj
  | some Q =>
    have hQ := h Q (List.mem_of_getElem? hq)
    by_cases e : i = j
    · simp [e, hq] at hj; subst hj; exact hf Q hQ
    · simp [e, hq] at hj; subst hj; exact hQ

theorem rok_detach {n : Nat} (r : Nat) {R : Reac} (h : ROk n R) : ROk n (detach r R) := by
  unfold detach; split <;> exact h

/-! ## The control stack -/

/-- An instruction that belongs to no activity of its own: the operations of the scheduler. -/
def Instr.quiet : Instr → Bool
  | .refresh _ | .scan _ _ | .dep _ | .cmp _ _ _ _ | .tears _ | .start _ | .kill _ | .passR | .passU | .flush => true
  | _ => false

section stack
variable {rs : List Reac} {ini : List Bool} {home : List (Option Nat)}

theorem frames_quiet {i : Instr} (h : i.quiet = true) (t : List Instr) (c q f : Option Nat) :
    Frames rs ini home (i :: t) c q f = Frames rs ini home t c q f := by
  cases i <;> simp [Instr.quiet] at h <;> rfl

theorem inits_quiet {i : Instr} (h : i.quiet = true) (t : List Instr) : inits (i :: t) = inits t := by
  cases i <;> simp [Instr.quiet] at h <;> rfl

theorem code_quiet {l t : List Instr} {c q f : Option Nat} (hl : ∀ i ∈ l, i.quiet = true) :
    Code rs ini home (l ++ t) c q f ↔ Code rs ini home t c q f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := hl i (by simp)
    rw [← ih fun j hj => hl j (by simp [hj])]
    constructor
    · intro h
      exact ⟨by have := h.frames; rwa [List.cons_append, frames_quiet hi] at this,
        by have := h.unfinished; rwa [List.cons_append, inits_quiet hi] at this,
        by have := h.desc; rwa [List.cons_append, inits_quiet hi] at this⟩
    · intro h
      exact ⟨by rw [List.cons_append, frames_quiet hi]; exact h.frames,
        by rw [List.cons_append, inits_quiet hi]; exact h.unfinished,
        by rw [List.cons_append, inits_quiet hi]; exact h.desc⟩

theorem code_quiet_cons {i : Instr} {t : List Instr} {c q f : Option Nat} (hi : i.quiet = true) :
    Code rs ini home (i :: t) c q f ↔ Code rs ini home t c q f :=
  code_quiet (l := [i]) (by simpa using hi)

theorem code_stmt {a : Stmt} {e : Env} {t : List Instr} {c q f : Option Nat} :
    Code rs ini home (.stmt a e :: t) c q f ↔ hostOk e c ∧ Code rs ini home t c q f :=
  ⟨fun h => ⟨h.frames.1, h.frames.2, h.unfinished, h.desc⟩, fun h => ⟨⟨h.1, h.2.frames⟩, h.2.unfinished, h.2.desc⟩⟩

theorem code_stmts {as : List Stmt} {e : Env} {t : List Instr} {c q f : Option Nat} (he : hostOk e c)
    (h : Code rs ini home t c q f) : Code rs ini home (stmts as e ++ t) c q f := by
  induction as with
  | nil => exact h
  | cons a as ih => exact code_stmt.mpr ⟨he, ih⟩

theorem code_bodies {cs : List Clo} {t : List Instr} {c q f : Option Nat} (he : ∀ g ∈ cs, hostOk g.env c)
    (h : Code rs ini home t c q f) : Code rs ini home (bodies cs ++ t) c q f := by
  induction cs with
  | nil => exact h
  | cons g cs ih =>
    simp only [bodies, List.flatMap_cons, List.append_assoc]
    exact code_stmts (he g (by simp)) (ih fun g' hg => he g' (by simp [hg]))

theorem frames_ext {rs' : List Reac} (hx : Ext rs rs') {ini' : List Bool} {home' : List (Option Nat)} :
    ∀ (code : List Instr) (c q f : Option Nat),
    (∀ i ∈ inits code, ini[i]? = some false → ini'[i]? = some false) →
    (∀ i : Nat, ini[i]? = some true → ini'[i]? = some true) →
    (∀ (i : Nat) (h : Option Nat), home[i]? = some h → home'[i]? = some h) →
    Frames rs ini home code c q f → Frames rs' ini' home' code c q f := by
  intro code
  induction code with
  | nil => intro c q f _ _ _ h; exact h
  | cons i t ih =>
    intro c q f h1 h2 h3 h
    cases i with
    | endInit j p r =>
      exact ⟨⟨h.1.1, h.1.2.1, h1 j (by simp [inits]) h.1.2.2.1, h3 _ _ h.1.2.2.2⟩,
        ih _ _ _ (fun i hi => h1 i (by simp [inits, hi])) h2 h3 h.2⟩
    | endMount j p r g =>
      exact ⟨⟨h.1.1, h.1.2.1, h1 j (by simp [inits]) h.1.2.2⟩,
        ih _ _ _ (fun i hi => h1 i (by simp [inits, hi])) h2 h3 h.2⟩
    | endRun j p r g =>
      obtain ⟨⟨⟨R, hR, hc, hg⟩, hq⟩, ht⟩ := h
      obtain ⟨R', hR', hf⟩ := hx j R hR
      simp only [Reac.fixed, Prod.mk.injEq] at hf
      exact ⟨⟨⟨R', hR', by rw [hc, hf.2.1], by rw [hg, hf.1, hf.2.2.2.1]⟩, hq⟩, ih _ _ _ h1 h2 h3 ht⟩
    | resume j as e => exact ⟨⟨h2 _ h.1.1, h.1.2⟩, ih _ _ _ h1 h2 h3 h.2⟩
    | endResume j => exact ⟨⟨h.1.1, h.1.2.1, h2 _ h.1.2.2⟩, ih _ _ _ h1 h2 h3 h.2⟩
    | stmt | script | legacyInit | endBranch | endTears => exact ⟨h.1, ih _ _ _ h1 h2 h3 h.2⟩
    | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih _ _ _ h1 h2 h3 h

theorem code_ext {rs' : List Reac} (hx : Ext rs rs') {code : List Instr} {c q f : Option Nat}
    (h : Code rs ini home code c q f) : Code rs' ini home code c q f :=
  ⟨frames_ext hx _ _ _ _ (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) h.frames, h.unfinished, h.desc⟩

theorem inits_lt {code : List Instr} : ∀ {c q f : Option Nat}, Frames rs ini home code c q f →
    ∀ i ∈ inits code, ini[i]? = some false := by
  induction code with
  | nil => intro c q f _ i hi; simp [inits] at hi
  | cons a t ih =>
    intro c q f h i hi
    cases a with
    | endInit j p r =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1.2.2.1
      · exact ih h.2 i hi
    | endMount j p r g =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1.2.2
      · exact ih h.2 i hi
    | stmt | script | legacyInit | endBranch | endTears | endRun | resume | endResume => exact ih h.2 i hi
    | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih h i hi

/-- The current component context exists. -/
theorem cur_lt {n : Nat} (hn : ini.length = n) (hr : ∀ R ∈ rs, ROk n R) :
    ∀ {code : List Instr} {c q f : Option Nat}, Frames rs ini home code c q f → ∀ i, c = some i → i < n := by
  intro code
  have hi : ∀ {i : Nat} {b : Bool}, ini[i]? = some b → i < n := fun h => hn ▸ (List.getElem?_eq_some_iff.mp h).1
  induction code with
  | nil => intro c q f h i hc; rw [h.1] at hc; cases hc
  | cons a t ih =>
    intro c q f h i hc
    cases a with
    | endInit j p r => rw [h.1.1] at hc; cases hc; exact hi h.1.2.2.1
    | endMount j p r g => rw [h.1.1] at hc; cases hc; exact hi h.1.2.2
    | endRun j p r g =>
      obtain ⟨⟨⟨R, hR, hc', _⟩, _⟩, _⟩ := h
      exact (hr R (List.mem_of_getElem? hR)).1 i (by rw [← hc', hc])
    | resume j as e => rw [h.1.2.2.1] at hc; cases hc
    | endResume j => rw [h.1.1] at hc; cases hc; exact hi h.1.2.2
    | stmt | script | legacyInit | endBranch | endTears => exact ih h.2 i hc
    | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih h i hc

theorem get_append_some {α : Type} {l : List α} {i : Nat} {a : α} (b : α) (h : l[i]? = some a) :
    (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem frames_grow {code : List Instr} {c q f : Option Nat} (g : Option Nat) (h : Frames rs ini home code c q f) :
    Frames rs (ini ++ [false]) (home ++ [g]) code c q f :=
  frames_ext (ext_refl rs) _ _ _ _ (fun _ _ h => get_append_some _ h) (fun _ h => get_append_some _ h)
    (fun _ _ h => get_append_some _ h) h

theorem unfinished_grow {code : List Instr} (h : ∀ i : Nat, ini[i]? = some false → i ∈ inits code) :
    ∀ i : Nat, (ini ++ [false])[i]? = some false → i ∈ ini.length :: inits code := by
  intro i hi
  by_cases e : i < ini.length
  · rw [List.getElem?_append_left e] at hi; exact List.mem_cons_of_mem _ (h i hi)
  · have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    have : i = ini.length := by omega
    simp [this]

theorem desc_grow {code : List Instr} {c q f : Option Nat} (h : Code rs ini home code c q f) :
    (ini.length :: inits code).Pairwise (· > ·) :=
  List.pairwise_cons.mpr ⟨fun i hi => (List.getElem?_eq_some_iff.mp (inits_lt h.frames i hi)).1, h.desc⟩

/-- The initialization of an instance begins (sec-instantiatecomponent steps 1-3). -/
theorem code_init {t : List Instr} {p r f : Option Nat} (h : Code rs ini home t p r f)
    (hl : home.length = ini.length) :
    Code rs (ini ++ [false]) (home ++ [f]) (.endInit ini.length p r :: t) (some ini.length) none f :=
  ⟨⟨⟨rfl, rfl, by simp, by simp [← hl]⟩, frames_grow f h.frames⟩, unfinished_grow h.unfinished, desc_grow h⟩

/-- The root context of a `mount` call becomes current (sec-mount step 2.b). -/
theorem code_root {t : List Instr} {p r g : Option Nat} (f : Option Nat) (h : Code rs ini home t p r g) :
    Code rs (ini ++ [false]) (home ++ [f]) (.endMount ini.length p r g :: t) (some ini.length) none f :=
  ⟨⟨⟨rfl, rfl, by simp⟩, frames_grow f h.frames⟩, unfinished_grow h.unfinished, desc_grow h⟩

/-- An initialization ends: [[Initialized]] becomes true (sec-instantiatecomponent step 5). -/
theorem code_done {t : List Instr} {i : Nat} {c q f : Option Nat} (hf : Frames rs ini home t c q f)
    (hd : (i :: inits t).Pairwise (· > ·)) (hu : ∀ j : Nat, ini[j]? = some false → j ∈ i :: inits t) :
    Code rs (ini.set i true) home t c q f := by
  have hne : ∀ j ∈ inits t, j ≠ i := fun j hj => by
    have := (List.pairwise_cons.mp hd).1 j hj
    omega
  refine ⟨frames_ext (ext_refl rs) _ _ _ _ ?_ ?_ (fun _ _ h => h) hf, ?_, (List.pairwise_cons.mp hd).2⟩
  · intro j hj h
    rw [List.getElem?_set_ne (hne j hj).symm]; exact h
  · intro j h
    by_cases e : i = j
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]
    · rw [List.getElem?_set_ne e]; exact h
  · intro j h
    by_cases e : i = j
    · subst e
      rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp h).1)] at h
      cases h
    · rw [List.getElem?_set_ne e] at h
      exact (List.mem_cons.mp (hu j h)).resolve_left fun q => e q.symm

end stack

end SvelteRender.Pkg15Components07
