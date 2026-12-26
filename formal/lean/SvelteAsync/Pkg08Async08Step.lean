/-
  Annex D.9 (SvelteAsync), work package 08-async-08: every reachable state satisfies the invariants
  (`reach_inv`).
-/
import SvelteAsync.Pkg08Async08Inv

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Changes that do not concern the scripts -/

def Thread.isScript (t : Thread V) : Bool := t.kind = .script

/-- The suspended scripts. -/
def W.scripts (w : W V) : List (Thread V) := w.threads.filter Thread.isScript

/-- Nothing has happened to the scripts, except that components may have been destroyed. -/
structure Fr (w w' : W V) : Prop where
  sacts : ∀ c, sacts c w'.log = sacts c w.log
  rep : ∀ c x, .report c x ∈ w'.log ↔ .report c x ∈ w.log
  made : ∀ c, (w'.comps c).made = (w.comps c).made
  inited : ∀ c, (w'.comps c).inited = (w.comps c).inited
  fin : ∀ c, (w'.comps c).fin = (w.comps c).fin
  dead : ∀ c, (w.comps c).dead = true → (w'.comps c).dead = true
  scripts : w'.scripts = w.scripts
  log : ∃ l, w'.log = w.log ++ l

theorem Fr.refl (w : W V) : Fr w w := ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, rfl, [], by simp⟩

theorem Fr.trans {a b c : W V} (h : Fr a b) (g : Fr b c) : Fr a c :=
  ⟨fun x => (g.sacts x).trans (h.sacts x), fun x y => (g.rep x y).trans (h.rep x y), fun x => (g.made x).trans (h.made x),
    fun x => (g.inited x).trans (h.inited x), fun x => (g.fin x).trans (h.fin x), fun x y => g.dead x (h.dead x y), g.scripts.trans h.scripts, by
      obtain ⟨l, hl⟩ := h.log; obtain ⟨m, hm⟩ := g.log; exact ⟨l ++ m, by rw [hm, hl, List.append_assoc]⟩⟩

theorem scripts_append_func (l l' : List (Thread V)) (h : ∀ t ∈ l', t.kind ≠ .script) :
    (l ++ l').filter Thread.isScript = l.filter Thread.isScript := by
  have : l'.filter Thread.isScript = [] := List.filter_eq_nil_iff.2 (by intro t ht; simp [Thread.isScript, h t ht])
  rw [List.filter_append, this, List.append_nil]

/-- What an execution changes besides the actions of the script. -/
theorem Same.fr {w w' : W V} (h : Same w w') (hs : ∀ c, sacts c w'.log = sacts c w.log) : Fr w w' := by
  obtain ⟨l, hl, hl2⟩ := h.log
  obtain ⟨m, hm, hm2⟩ := h.threads
  refine ⟨hs, fun c x => ?_, h.made, h.inited, h.fin, fun c hc => (h.dead c).trans hc, ?_, l, hl⟩
  · rw [hl, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨t, a, he⟩ := hl2 _ h1; cases he
    · exact .inl
  · unfold W.scripts; rw [hm]; exact scripts_append_func _ _ (fun t ht => by simp [hm2 t ht])

theorem exec_fr (srv : Bool) (own : Nat) (kd : Kind) (pos : Pos) (code : Code V) (w : W V) (h : kd ≠ .script) :
    Fr w (exec srv own kd pos code w).1 :=
  (exec_same srv own code kd pos w).fr (fun c => exec_sacts_other srv own c code kd pos w (fun hc => h hc.2))

theorem fr_act (w : W V) (t : Tag) (a : Act V) (h : t.kind ≠ .script) : Fr w (w.act t a) :=
  (same_act w t a).fr (fun c => by rw [sacts_act]; simp [h])

theorem fr_emit (w : W V) {e : Ent V} (h : ∀ c, sactOf c e = none) (h2 : ∀ c x, e ≠ .report c x) : Fr w (w.emit e) :=
  { Fr.refl w with
    sacts := fun c => by simp [W.emit, Pkg08Async08.sacts, h]
    rep := fun c x => by simp [W.emit, (Ne.symm (h2 c x))]
    log := ⟨[e], rfl⟩ }

/-! ## The invariant of the scripts -/

/-- What the log says of a suspended script: its path ends at an await, the last frame is what follows it, and it waits for what
  the last action says; if that is a function that has returned, the log says so. -/
def RestOk (P : Prog V) (l : List (Ent V)) (c : Nat) (wt : Wait V) (fs : List (Frame V)) : Prop :=
  ∃ g R, fs.getLast? = some g ∧ Path false (P.script c) (sacts c l) (.susp g R) ∧ WaitOk R wt fs (sacts c l).getLast? ∧ DoneIn l c wt

theorem RestOk.mono {P : Prog V} {l l' : List (Ent V)} {c : Nat} {wt : Wait V} {fs : List (Frame V)} (h : RestOk P l c wt fs) (hl : ∃ m, l' = l ++ m)
    (hs : sacts c l' = sacts c l) : RestOk P l' c wt fs := by
  obtain ⟨m, rfl⟩ := hl
  obtain ⟨g, R, h1, h2, h3, h4⟩ := h
  exact ⟨g, R, h1, by rw [hs]; exact h2, by rw [hs]; exact h3, h4.mono hs⟩

/-- A suspended script holds what follows the await at which its path ends, and the context of its component. -/
structure ThOk (P : Prog V) (w : W V) (t : Thread V) : Prop where
  made : (w.comps t.own).made = true
  saved : t.saved = ⟨some t.own, true⟩
  rest : RestOk P w.log t.own t.wait t.frames

/-- What the end of the path of a script says of the state. -/
def Ended (w : W V) (c : Nat) : End V → Prop
  | .fin _ => (w.comps c).fin = true
  | .err x => .report c x ∈ w.log ∧ (w.comps c).dead = true
  | .susp _ _ => (w.comps c).dead = true ∨ ∃ t ∈ w.scripts, t.own = c

/-- The invariant of the scripts, but for that of the component `ex`. -/
structure KX (P : Prog V) (ex : Option Nat) (w : W V) : Prop where
  thr : ∀ t ∈ w.scripts, ex ≠ some t.own ∧ ThOk P w t
  nodup : (w.scripts.map Thread.own).Nodup
  path : ∀ c, ex ≠ some c → (w.comps c).made = true → ∃ e, Path false (P.script c) (sacts c w.log) e ∧ Ended w c e
  unmade : ∀ c, (w.comps c).made = false → sacts c w.log = [] ∧ ∀ x, .report c x ∉ w.log
  ex : ∀ c, ex = some c → (w.comps c).made = true

theorem KX.fr {P : Prog V} {ex : Option Nat} {w w' : W V} (h : KX P ex w) (f : Fr w w') : KX P ex w' := by
  refine ⟨?_, by rw [f.scripts]; exact h.nodup, ?_, ?_, fun c hc => by rw [f.made]; exact h.ex c hc⟩
  · intro t ht
    rw [f.scripts] at ht
    obtain ⟨h0, h1, h2, h3⟩ := h.thr t ht
    exact ⟨h0, by rw [f.made]; exact h1, h2, h3.mono f.log (f.sacts _)⟩
  · intro c hc hm
    rw [f.made] at hm
    obtain ⟨e, h1, h2⟩ := h.path c hc hm
    refine ⟨e, by rw [f.sacts]; exact h1, ?_⟩
    cases e with
    | fin r => exact (f.fin c).trans h2
    | err x => exact ⟨(f.rep c x).2 h2.1, f.dead c h2.2⟩
    | susp g _ =>
      rcases h2 with h2 | h2
      · exact .inl (f.dead c h2)
      · exact .inr (by rw [f.scripts]; exact h2)
  · intro c hc
    rw [f.made] at hc
    obtain ⟨h1, h2⟩ := h.unmade c hc
    exact ⟨(f.sacts c).trans h1, fun x hx => h2 x ((f.rep c x).1 hx)⟩

theorem KX.amb {P : Prog V} {ex : Option Nat} {w : W V} (h : KX P ex w) (a : Amb) : KX P ex { w with amb := a } :=
  h.fr ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, rfl, [], by simp⟩

/-- The path of the script of `c` ends as its execution did. -/
def EndF (P : Prog V) (w : W V) (c : Nat) : Out V → Prop
  | .fin r => Path false (P.script c) (sacts c w.log) (.fin r)
  | .susp wt fs => RestOk P w.log c wt fs
  | .err e => Path false (P.script c) (sacts c w.log) (.err e) ∨ ∃ g R, Path false (P.script c) (sacts c w.log) (.susp g R)
  | .stop => (w.comps c).dead = true ∧ ∃ g R, Path false (P.script c) (sacts c w.log) (.susp g R)

/-- `finish` establishes the invariant of the script that ran. -/
theorem finish_K {P : Prog V} {c : Nat} {w : W V} {o : Out V} {sv : Option Amb} (h : KX P (some c) w) (e : EndF P w c o)
    (hs : ∀ wt fs, o = .susp wt fs → sv.getD w.amb = ⟨some c, true⟩) : KX P none (finish c .script sv (w, o)) := by
  have hm := h.ex c rfl
  have hne : ∀ t ∈ w.scripts, t.own ≠ c := fun t ht he => (h.thr t ht).1 (by rw [he])
  cases o with
  | fin r =>
    simp only [finish, ite_true]
    have f : ∀ (a : Nat), ((w.upd c (fun s => { s with fin := true })).comps a).made = (w.comps a).made ∧ ((w.upd c (fun s => { s with fin := true })).comps a).dead = (w.comps a).dead := by
      intro a; simp only [W.upd]; split <;> exact ⟨rfl, rfl⟩
    refine ⟨fun t ht => ⟨by simp, ?_⟩, h.nodup, ?_, ?_, by simp⟩
    · obtain ⟨-, h1, h2, h3⟩ := h.thr t ht
      exact ⟨(f _).1.trans h1, h2, h3⟩
    · intro a _ ha
      by_cases hac : a = c
      · subst hac; exact ⟨_, e, by simp [Ended, W.upd]⟩
      · obtain ⟨x, h1, h2⟩ := h.path a (by simpa using Ne.symm hac) ((f a).1.symm.trans ha)
        refine ⟨x, h1, ?_⟩
        cases x with
        | fin r => simp only [Ended, W.upd, hac, ite_false]; exact h2
        | err x => exact ⟨h2.1, (f a).2.trans h2.2⟩
        | susp g _ => exact h2.elim (fun h2 => .inl ((f a).2.trans h2)) .inr
    · intro a ha; exact h.unmade a ((f a).1.symm.trans ha)
  | susp wt fs =>
    obtain ⟨g, R, g1, g2, g3⟩ := e
    simp only [finish]
    have hsc : ({ w with threads := w.threads ++ [⟨c, .script, wt, fs, sv.getD w.amb⟩] } : W V).scripts = w.scripts ++ [⟨c, .script, wt, fs, sv.getD w.amb⟩] := by
      simp [W.scripts, List.filter_append, Thread.isScript]
    refine ⟨?_, ?_, ?_, h.unmade, by simp⟩
    · intro t ht
      rw [hsc, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · obtain ⟨-, h1, h2, h3⟩ := h.thr t ht; exact ⟨by simp, h1, h2, h3⟩
      · exact ⟨by simp, hm, hs wt fs rfl, g, R, g1, g2, g3⟩
    · rw [hsc, List.map_append, List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rw [hb]; exact hne t ht
    · intro a _ ha
      by_cases hac : a = c
      · subst hac; exact ⟨_, g2, .inr ⟨_, by rw [hsc]; exact List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩⟩
      · obtain ⟨x, h1, h2⟩ := h.path a (by simpa using Ne.symm hac) ha
        refine ⟨x, h1, ?_⟩
        cases x with
        | fin r => exact h2
        | err x => exact h2
        | susp g _ =>
          refine h2.elim .inl (fun ⟨t, t1, t2⟩ => .inr ⟨t, by rw [hsc]; exact List.mem_append_left _ t1, t2⟩)
  | err x =>
    simp only [finish, ite_true]
    have hsa : ∀ a, sacts a (w.emit (.report c x)).log = sacts a w.log := by intro a; simp [W.emit, sacts, sactOf]
    refine ⟨fun t ht => ⟨by simp, ?_⟩, h.nodup, ?_, ?_, by simp⟩
    · obtain ⟨-, h1, h2, h3⟩ := h.thr t ht
      exact ⟨h1, h2, h3.mono ⟨_, rfl⟩ (hsa _)⟩
    · intro a _ ha
      show ∃ e, Path _ _ (sacts a (w.emit _).log) e ∧ _
      rw [hsa]
      by_cases hac : a = c
      · subst hac
        rcases e with e | ⟨g, R, e⟩
        · exact ⟨_, e, by simp [Ended, W.emit]⟩
        · exact ⟨_, e, .inl rfl⟩
      · obtain ⟨y, h1, h2⟩ := h.path a (by simpa using Ne.symm hac) ha
        refine ⟨y, h1, ?_⟩
        cases y with
        | fin r => exact h2
        | err y => exact ⟨List.mem_append_left _ h2.1, rfl⟩
        | susp g _ => exact .inl rfl
    · intro a ha
      obtain ⟨h1, h2⟩ := h.unmade a ha
      refine ⟨(hsa a).trans h1, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact h2 y hy
      · cases List.mem_singleton.1 hy
        rw [show (w.comps c).made = false from ha] at hm; cases hm
  | stop =>
    obtain ⟨e1, g, R, e2⟩ := e
    refine ⟨fun t ht => ⟨by simp, (h.thr t ht).2⟩, h.nodup, ?_, h.unmade, by simp⟩
    intro a _ ha
    by_cases hac : a = c
    · subst hac; exact ⟨_, e2, .inl e1⟩
    · exact h.path a (by simpa using Ne.symm hac) ha

/-! ## The description of the state -/

/-- `J` does not depend on the rest of the state. -/
theorem J.congr {P : Prog V} {w w' : W V} (h : J P w) (h1 : w'.log = w.log) (h2 : w'.tbl = w.tbl) (h3 : w'.ders = w.ders)
    (h4 : ∀ c, (w'.comps c).map = (w.comps c).map) (h5 : ∀ c, (w'.comps c).bind = (w.comps c).bind)
    (h6 : ∀ c, (w.comps c).inited = true → (w'.comps c).inited = true) (h7 : ∀ c, (w'.comps c).made = (w.comps c).made)
    (h8 : ∀ c, (w'.comps c).chain = (w.comps c).chain) : J P w' := by
  refine ⟨by rw [h1]; exact h.good, ?_, ?_, ?_, fun c i hc => h6 c (h.plc c i (by rw [h1] at hc; exact hc)), ?_, ?_, ?_, ?_, ?_⟩
  · intro c k; rw [h1, h4]; exact h.map c k
  · intro c k; rw [h1, h5]; exact h.bind c k
  · intro c r hr; rw [h1] at hr; exact h6 c (h.got c r hr)
  · intro c hc; rw [h7] at hc; rw [h8, h1]; exact h.chain c hc
  · rw [h1, h2]; exact h.tbl
  · rw [h1, h3]; exact h.der
  · rw [h3]; exact h.req
  · rw [h1, h3]; exact h.new

theorem finish_J {P : Prog V} {own : Nat} {kd : Kind} {sv : Option Amb} {w : W V} {o : Out V} (h : J P w) : J P (finish own kd sv (w, o)) := by
  cases o with
  | fin r =>
    simp only [finish]; split
    · refine h.congr rfl rfl rfl ?_ ?_ ?_ ?_ ?_ <;> (intro c; simp only [W.upd]; split <;> simp)
    · exact h
  | susp wt fs => exact h.threads _
  | err e =>
    simp only [finish]; split
    · have := h.emit (e := .report own e) trivial (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])
      exact this.congr rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ h => h) (fun _ => rfl) (fun _ => rfl)
    · exact h.emit (e := .reject own e) trivial (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])
  | stop => exact h

/-! ## The resumption of a thread -/

/-- The value with which a thread resumes fits the last action of its script. -/
def Resumes (w : W V) (own : Nat) (r : Ref V) (fs : List (Frame V)) : Prop :=
  match fs with
  | [_] => Prov w.log own r
  | _ => lastOf (sactOf own) w.log = some .callA

theorem resumeF_script {P : Prog V} {c : Nat} : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V) {g : Frame V} {R : Ref V → Prop}, J P w → KX P (some c) w →
    (w.comps c).inited = true → w.amb = {} → fs.getLast? = some g → Path false (P.script c) (sacts c w.log) (.susp g R) → (∀ r', Chain fs.dropLast r r' → R r') → Resumes w c r fs →
    let x := resumeF P.srv c .script ⟨some c, true⟩ r fs w
    J P x.1 ∧ KX P (some c) x.1 ∧ EndF P x.1 c x.2 ∧ ∀ a, (x.1.comps a).made = (w.comps a).made ∧ (x.1.comps a).inited = (w.comps a).inited
  | [], _, _, _, _, _, _, _, _, hg, _, _, _ => by cases hg
  | [k], r, w, g, R, hj, hk, hi, ha, hg, hp, hR, hr => by
    cases hg
    have hR : R r := hR r .nil
    simp only [resumeF, ite_true]
    split
    · rename_i hd; exact ⟨hj, hk, ⟨hd, _, _, hp⟩, fun _ => ⟨rfl, rfl⟩⟩
    · have ht : TagOk ⟨c, .script, .step c⟩ := rfl
      have hm := hk.ex c rfl
      have j1 : J P (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r)) :=
        (hj.amb _).act ht (fun _ => hr) (by simp) (by simp) (by simp) (fun _ _ _ => hi)
      have a1 : AmbOk c (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r)) (.step c) := ⟨rfl, rfl, hm⟩
      have j2 := exec_J P c (k r) .script (.step c) _ j1 a1 ht
      have hs := exec_same P.srv c (k r) .script (.step c) (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r))
      obtain ⟨as, p1, p2⟩ := exec_path P.srv c (k r) (.step c) _ a1 (by simp)
      rw [sacts_act] at p1
      simp only [and_self, ite_true, List.append_assoc, List.singleton_append] at p1
      rw [show (((({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r)).comps c).inited) = true from hi] at p2
      refine ⟨j2, ?_, ?_, fun a => ⟨hs.made a, hs.inited a⟩⟩
      · -- the other scripts
        have so : ∀ a, a ≠ c → sacts a (exec P.srv c .script (.step c) (k r) (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r))).1.log = sacts a w.log := by
          intro a hac
          rw [exec_sacts_other _ _ _ _ _ _ _ (by simpa using Ne.symm hac), sacts_act]
          simp [Ne.symm hac]
        obtain ⟨l, hl, hl2⟩ := hs.log
        obtain ⟨m, hm1, hm2⟩ := hs.threads
        have hsc : (exec P.srv c .script (.step c) (k r) (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r))).1.scripts = w.scripts := by
          unfold W.scripts; rw [hm1]; exact scripts_append_func _ _ (fun t ht => by simp [hm2 t ht])
        have hrep : ∀ a x, .report a x ∈ (exec P.srv c .script (.step c) (k r) (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r))).1.log ↔ .report a x ∈ w.log := by
          intro a x
          rw [hl]
          simp only [W.act, W.emit, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
          constructor
          · rintro (h1 | h1)
            · exact h1
            · obtain ⟨t, y, he⟩ := hl2 _ h1; cases he
          · exact .inl
        refine ⟨?_, by rw [hsc]; exact hk.nodup, ?_, ?_, fun a ha => (hs.made a).trans (hk.ex a ha)⟩
        · intro t ht'
          rw [hsc] at ht'
          obtain ⟨h0, h1, h2, h3⟩ := hk.thr t ht'
          exact ⟨h0, (hs.made _).trans h1, h2, h3.mono ⟨_, by rw [hl]; exact List.append_assoc _ _ _⟩ (so _ (fun h => h0 (by rw [h])))⟩
        · intro a ha hma
          obtain ⟨e, h1, h2⟩ := hk.path a ha ((hs.made a).symm.trans hma)
          refine ⟨e, by rw [so a (fun h => ha (by rw [h]))]; exact h1, ?_⟩
          cases e with
          | fin r => exact (hs.fin a).trans h2
          | err x => exact ⟨(hrep a x).2 h2.1, (hs.dead a).trans h2.2⟩
          | susp g _ => exact h2.elim (fun h => .inl ((hs.dead a).trans h)) (fun h => .inr (by rw [hsc]; exact h))
        · intro a ha
          have hma : (w.comps a).made = false := (hs.made a).symm.trans ha
          have : a ≠ c := fun h => by rw [h, hm] at hma; cases hma
          rw [so a this]
          exact ⟨(hk.unmade a hma).1, fun x hx => (hk.unmade a hma).2 x ((hrep a x).1 hx)⟩
      · cases ho : (exec P.srv c .script (.step c) (k r) (({ w with amb := ⟨some c, true⟩ } : W V).act ⟨c, .script, .step c⟩ (.got r))).2 with
        | fin r' => rw [ho] at p2; simp only [EndF]; rw [p1]; exact hp.resume hR p2
        | err e => rw [ho] at p2; simp only [EndF]; rw [p1]; exact .inl (hp.resume hR p2)
        | stop => rw [ho] at p2; exact p2.elim
        | susp wt gs =>
          have dn := exec_doneIn _ _ _ _ _ _ ho
          rw [ho] at p2
          obtain ⟨g, R', g1, g2, g3⟩ := p2
          simp only [EndF, RestOk]; rw [p1]
          refine ⟨g, R', g1, hp.resume hR g2, ?_, dn⟩
          rw [List.getLast?_append, getLast?_cons_ne _ g2.ne]
          cases hl : as.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 hl) g2.ne
          | some a => rw [hl] at g3; exact g3
  | k :: k2 :: fs, r, w, g, R, hj, hk, hi, ha, hg, hp, hR, hr => by
    have ht : TagOk ⟨c, .func, .lost⟩ := by simp [TagOk]
    have j1 : J P (w.act ⟨c, .func, .lost⟩ (.got r)) := hj.act ht (by simp [GoodAct]) (by simp) (by simp) (by simp) (by simp)
    have j2 := exec_J P c (k r) .func .lost _ j1 ha ht
    have f : Fr w (exec P.srv c .func .lost (k r) (w.act ⟨c, .func, .lost⟩ (.got r))).1 :=
      (fr_act w _ _ (by simp)).trans (exec_fr P.srv c .func .lost (k r) _ (by simp))
    have k2' := hk.fr f
    have am := exec_amb P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r)) (by simp)
    have hg' : (k2 :: fs).getLast? = some g := by simpa using hg
    have hne := fun wt fs => exec_susp_ne P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r)) (wt := wt) (fs := fs)
    have hns := exec_not_stop P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))
    have hrt := exec_returns P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))
    have hla := (exec_last P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r))).1
    have hdi := fun wt fs => exec_doneIn P.srv c (k r) .func .lost (w.act ⟨c, .func, .lost⟩ (.got r)) (wt := wt) (fs := fs)
    simp only [resumeF]
    generalize exec P.srv c .func .lost (k r) (w.act ⟨c, .func, .lost⟩ (.got r)) = x at j2 f k2' am hne hns hrt hla hdi
    obtain ⟨w1, o⟩ := x
    simp only at j2 f k2' am hne hns hrt hla hdi
    have hr' : lastOf (sactOf c) w.log = some .callA := hr
    cases o with
    | fin r' =>
      have := resumeF_script (k2 :: fs) r' w1 (g := g) (R := R) j2 k2' ((f.inited c).trans hi) (am.trans ha) hg' (by rw [f.sacts]; exact hp) (fun r'' h => hR r'' (.cons (hrt.1 r' rfl) h)) (by
        have hl : lastOf (sactOf c) w1.log = some .callA := by
          show (sacts c w1.log).getLast? = _; rw [f.sacts]; exact hr'
        cases fs with
        | nil =>
          simp only [Resumes, Prov, hl]
          obtain ⟨l, p, hl2⟩ := hla r' rfl
          rw [hl2]; exact doneAfter_last
        | cons a fs => exact hl)
      obtain ⟨t1, t2, t3, t4⟩ := this
      exact ⟨t1, t2, t3, fun a => ⟨(t4 a).1.trans (f.made a), (t4 a).2.trans (f.inited a)⟩⟩
    | susp wt gs =>
      refine ⟨j2, k2', ⟨g, R, by rw [List.getLast?_append, hg']; rfl, by rw [f.sacts]; exact hp, ⟨?_, fun r0 r1 h1 h2 => ?_⟩, hdi wt gs rfl⟩, fun a => ⟨f.made a, f.inited a⟩⟩
      · rw [f.sacts]
        have hr2 : (sacts c w.log).getLast? = some .callA := hr'
        cases gs with
        | nil => exact absurd rfl (hne wt [] rfl)
        | cons a gs => cases gs <;> exact hr2
      · rw [List.dropLast_append_of_ne_nil (by simp)] at h2
        obtain ⟨s, h3, h4⟩ := h2.split
        exact hR r1 (.cons (hrt.2 wt gs rfl r0 s h1 h3) h4)
    | err e =>
      simp only [true_and]
      split
      · rename_i hd; exact ⟨j2, k2', ⟨hd, g, R, by rw [f.sacts]; exact hp⟩, fun a => ⟨f.made a, f.inited a⟩⟩
      · exact ⟨j2, k2', .inr ⟨g, R, by rw [f.sacts]; exact hp⟩, fun a => ⟨f.made a, f.inited a⟩⟩
    | stop => exact absurd rfl hns

/-- A thread that is not a script. -/
theorem resumeF_other {P : Prog V} {own : Nat} {kd : Kind} {sv : Amb} (hkd : kd ≠ .script) : ∀ (fs : List (Frame V)) (r : Ref V) (w : W V),
    J P w → w.amb = {} → J P (resumeF P.srv own kd sv r fs w).1 ∧ Fr w (resumeF P.srv own kd sv r fs w).1
  | [], _, w, hj, _ => ⟨hj, Fr.refl w⟩
  | [k], r, w, hj, ha => by
    have ht : TagOk ⟨own, kd, .lost⟩ := hkd
    simp only [resumeF, hkd, ite_false]
    exact ⟨exec_J P own (k r) kd .lost _ (hj.act ht (fun h => absurd h hkd) (by simp) (by simp) (by simp) (fun _ _ h => absurd h hkd)) ha ht,
      (fr_act w _ _ hkd).trans (exec_fr _ _ _ _ _ _ hkd)⟩
  | k :: k2 :: fs, r, w, hj, ha => by
    have ht : TagOk ⟨own, .func, .lost⟩ := by simp [TagOk]
    have j2 := exec_J P own (k r) .func .lost _ (hj.act ht (by simp [GoodAct]) (by simp) (by simp) (by simp) (by simp) : J P (w.act ⟨own, .func, .lost⟩ (.got r))) ha ht
    have f : Fr w (exec P.srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r))).1 :=
      (fr_act w _ _ (by simp)).trans (exec_fr P.srv own .func .lost (k r) _ (by simp))
    have am := exec_amb P.srv own (k r) .func .lost (w.act ⟨own, .func, .lost⟩ (.got r)) (by simp)
    simp only [resumeF]
    generalize exec P.srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) = x at j2 f am
    obtain ⟨w1, o⟩ := x
    simp only at j2 f am
    cases o with
    | fin r' =>
      obtain ⟨h1, h2⟩ := resumeF_other hkd (k2 :: fs) r' w1 j2 (am.trans ha)
      exact ⟨h1, f.trans h2⟩
    | susp wt gs => exact ⟨j2, f⟩
    | err e => exact ⟨j2, f⟩
    | stop => exact ⟨j2, f⟩

theorem finish_fr {own : Nat} {kd : Kind} {sv : Option Amb} {w : W V} {o : Out V} (h : kd ≠ .script) : Fr w (finish own kd sv (w, o)) := by
  cases o with
  | fin r => simp only [finish, h, ite_false]; exact Fr.refl w
  | susp wt fs =>
    refine { Fr.refl w with scripts := ?_, log := ⟨[], (List.append_nil _).symm⟩ }
    exact scripts_append_func _ _ (by simp [h])
  | err e => simp only [finish, h, ite_false]; exact fr_emit w (by simp [sactOf]) (by simp)
  | stop => exact Fr.refl w

/-! ## The invariant of the reachable states -/

/-- The invariant between two events. -/
structure Inv (P : Prog V) (w : W V) : Prop where
  j : J P w
  k : KX P none w
  amb : w.amb = {}
  mi : ∀ c, (w.comps c).made = (w.comps c).inited

theorem Inv.fr {P : Prog V} {w w' : W V} (h : Inv P w) (hj : J P w') (f : Fr w w') (ha : w'.amb = {}) : Inv P w' :=
  ⟨hj, h.k.fr f, ha, fun c => by rw [f.made, f.inited]; exact h.mi c⟩

theorem init_inv (P : Prog V) (src : Nat → V) : Inv P (init src) := by
  refine ⟨⟨?_, by simp [init, lastOf], by simp [init, lastOf], by simp [init, sacts], by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], by simp [init]⟩,
    ⟨by simp [init, W.scripts], by simp [init, W.scripts], by simp [init], by simp [init, sacts], by simp⟩, rfl, fun _ => rfl⟩
  intro l1 e l2 h; simp [init] at h

/-- The initialisation of a component. -/
theorem create_inv {P : Prog V} {c : Nat} {w : W V} (hj : J P w) (hk : KX P none w) (hmi : ∀ a, (w.comps a).made = (w.comps a).inited)
    (hm : (w.comps c).made = false) (hc : Anc P w.log c (c :: (match w.amb.comp with | some p => (w.comps p).chain | none => []))) :
    J P (create P c w) ∧ KX P none (create P c w) ∧ ∀ a, ((create P c w).comps a).made = ((create P c w).comps a).inited := by
  have ht : TagOk ⟨c, .script, .pre c⟩ := rfl
  obtain ⟨hs0, hr0⟩ := hk.unmade c hm
  simp only [create]
  generalize hch : (c :: (match w.amb.comp with | some p => (w.comps p).chain | none => []) : List Nat) = ch at hc
  have hi : (w.comps c).inited = false := (hmi c).symm.trans hm
  -- the state in which the script starts
  have j1 : J P { (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ } := by
    have j0 := hj.emit (e := .create c) ⟨ch, hc⟩ (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])
    refine ⟨j0.good, ?_, ?_, ?_, ?_, ?_, j0.tbl, j0.der, j0.req, j0.new⟩
    · intro a k; simp only [W.upd]; rw [← j0.map a k]; split <;> rfl
    · intro a k; simp only [W.upd]; rw [← j0.bind a k]; split <;> rfl
    · intro a r hr; have := j0.got a r hr; simp only [W.upd]; split <;> exact this
    · intro a i hr; have := j0.plc a i hr; simp only [W.upd]; split <;> exact this
    · intro a ha; simp only [W.upd] at ha ⊢
      split at ha
      · rename_i h; rw [ite_eq_left h, h]; exact hc.append
      · rename_i h; rw [ite_eq_right h]; exact j0.chain a ha
  generalize hw1 : ({ (w.emit (.create c)).upd c (fun s => { s with made := true, chain := ch }) with amb := ⟨some c, false⟩ } : W V) = w1 at j1
  have c1 : w1.comps = fun a => if a = c then { w.comps a with made := true, chain := ch } else w.comps a := by rw [← hw1]; rfl
  have l1 : w1.log = w.log ++ [.create c] := by rw [← hw1]; rfl
  have a1 : AmbOk c w1 (.pre c) := ⟨rfl, by rw [← hw1], by rw [c1]; simp [hi], by rw [c1]; simp⟩
  have s1 : ∀ a, sacts a w1.log = sacts a w.log := by intro a; rw [l1]; simp [sacts, sactOf]
  have t1 : w1.scripts = w.scripts := by rw [← hw1]; rfl
  have j2 := exec_J P c (P.script c) .script (.pre c) w1 j1 a1 ht
  have hs := exec_same P.srv c (P.script c) .script (.pre c) w1
  obtain ⟨as, p1, p2⟩ := exec_path P.srv c (P.script c) (.pre c) w1 a1 (by simp)
  rw [s1, hs0, List.nil_append] at p1
  rw [show (w1.comps c).inited = false from a1.2.2.1] at p2
  have sa := fun wt fs => exec_susp_amb P.srv c (P.script c) (.pre c) w1 (wt := wt) (fs := fs)
  have dn := fun wt fs => exec_doneIn P.srv c (P.script c) .script (.pre c) w1 (wt := wt) (fs := fs)
  have so : ∀ a, a ≠ c → sacts a (exec P.srv c .script (.pre c) (P.script c) w1).1.log = sacts a w.log := by
    intro a hac; rw [exec_sacts_other _ _ _ _ _ _ _ (by simpa using Ne.symm hac), s1]
  generalize exec P.srv c .script (.pre c) (P.script c) w1 = x at j2 hs p1 p2 sa so dn
  obtain ⟨w2, o⟩ := x
  simp only at j2 hs p1 p2 sa so dn
  obtain ⟨l, hl, hl2⟩ := hs.log
  obtain ⟨m, hm1, hm2⟩ := hs.threads
  have hsc : w2.scripts = w.scripts := by
    rw [← t1]; unfold W.scripts; rw [hm1]; exact scripts_append_func _ _ (fun t ht => by simp [hm2 t ht])
  have hrep : ∀ a x, .report a x ∈ w2.log ↔ .report a x ∈ w.log := by
    intro a x
    rw [hl, l1]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨t, y, he⟩ := hl2 _ h1; cases he
    · exact .inl
  have hma : ∀ a, a ≠ c → (w2.comps a).made = (w.comps a).made := by intro a ha; rw [hs.made, c1]; simp [ha]
  have hmc : (w2.comps c).made = true := by rw [hs.made]; exact a1.2.2.2
  have kx : KX P (some c) w2 := by
    refine ⟨?_, by rw [hsc]; exact hk.nodup, ?_, ?_, fun a ha => by cases ha; exact hmc⟩
    · intro t ht'
      rw [hsc] at ht'
      obtain ⟨-, h1, h2, h3⟩ := hk.thr t ht'
      have : t.own ≠ c := fun h => by rw [h, hm] at h1; cases h1
      exact ⟨by simpa using Ne.symm this, (hma _ this).trans h1, h2, h3.mono ⟨_, by rw [hl, l1, List.append_assoc]⟩ (so _ this)⟩
    · intro a ha hma'
      have hac : a ≠ c := fun h => ha (by rw [h])
      obtain ⟨e, h1, h2⟩ := hk.path a (by simp) ((hma a hac).symm.trans hma')
      refine ⟨e, by rw [so a hac]; exact h1, ?_⟩
      have cc : ∀ {β : Type} (f : Comp V → β), (∀ a, f (w2.comps a) = f (w1.comps a)) → f (w2.comps a) = f (w.comps a) := by
        intro β f h; rw [h a, c1]; simp [hac]
      cases e with
      | fin r => exact (cc Comp.fin hs.fin).trans h2
      | err x => exact ⟨(hrep a x).2 h2.1, (cc Comp.dead hs.dead).trans h2.2⟩
      | susp g _ => exact h2.elim (fun h => .inl ((cc Comp.dead hs.dead).trans h)) (fun h => .inr (by rw [hsc]; exact h))
    · intro a ha
      have hac : a ≠ c := fun h => by rw [h, hmc] at ha; cases ha
      rw [so a hac]
      have := hk.unmade a ((hma a hac).symm.trans ha)
      exact ⟨this.1, fun x hx => this.2 x ((hrep a x).1 hx)⟩
  have ef : EndF P w2 c o := by
    cases o with
    | fin r => simp only [EndF, p1]; exact p2
    | err e => simp only [EndF, p1]; exact .inl p2
    | stop => exact p2.elim
    | susp wt fs =>
      obtain ⟨g, R, q1, q2, q3⟩ := p2
      simp only [EndF, RestOk, p1]; exact ⟨g, R, q1, q2, q3, dn wt fs rfl⟩
  have k3 := finish_K (sv := none) kx ef (fun wt fs h => by
    simp only [Option.getD_none]; rw [sa wt fs h, a1.2.1])
  have j3 : J P (finish c .script none (w2, o)) := finish_J j2
  have fm : ∀ a, ((finish c .script none (w2, o)).comps a).made = (w2.comps a).made ∧ ((finish c .script none (w2, o)).comps a).inited = (w2.comps a).inited := by
    intro a
    cases o with
    | fin r => simp only [finish, ite_true, W.upd]; split <;> exact ⟨rfl, rfl⟩
    | err e => exact ⟨rfl, rfl⟩
    | stop => exact ⟨rfl, rfl⟩
    | susp wt fs => exact ⟨rfl, rfl⟩
  generalize finish c .script none (w2, o) = w3 at k3 j3 fm
  have cu : ∀ {β : Type} (f : Comp V → β), (∀ s, f { s with inited := true } = f s) → ∀ a, f ((w3.upd c (fun s => { s with inited := true })).comps a) = f (w3.comps a) := by
    intro β f h a; simp only [W.upd]; split
    · exact h _
    · rfl
  refine ⟨j3.congr rfl rfl rfl (cu Comp.map (fun _ => rfl)) (cu Comp.bind (fun _ => rfl)) ?_ (cu Comp.made (fun _ => rfl)) (cu Comp.chain (fun _ => rfl)), ?_, ?_⟩
  · intro a ha; simp only [W.upd]; split
    · rfl
    · exact ha
  · refine ⟨?_, k3.nodup, ?_, ?_, by simp⟩
    · intro t ht'
      obtain ⟨h0, h1, h2, h3⟩ := k3.thr t ht'
      exact ⟨h0, (cu Comp.made (fun _ => rfl) _).trans h1, h2, h3⟩
    · intro a ha hma'
      obtain ⟨e, h1, h2⟩ := k3.path a ha ((cu Comp.made (fun _ => rfl) a).symm.trans hma')
      refine ⟨e, h1, ?_⟩
      cases e with
      | fin r => exact (cu Comp.fin (fun _ => rfl) a).trans h2
      | err x => exact ⟨h2.1, (cu Comp.dead (fun _ => rfl) a).trans h2.2⟩
      | susp g _ => exact h2.elim (fun h => .inl ((cu Comp.dead (fun _ => rfl) a).trans h)) .inr
    · intro a ha; exact k3.unmade a ((cu Comp.made (fun _ => rfl) a).symm.trans ha)
  · intro a
    by_cases hac : a = c
    · subst hac
      have : (w3.comps a).made = true := (fm a).1.trans hmc
      simp [W.upd, this]
    · simp only [W.upd, hac, ite_false]
      rw [(fm a).1, (fm a).2, hs.made, hs.inited, c1]
      simp only [hac, ite_false]; exact hmi a

theorem deliver_J {P : Prog V} {w : W V} (h : J P w) : J P (deliver w) := by
  have hl : ∀ (d : Nat) (s : Der V), (deliver w).ders[d]? = some s → ∃ s0, w.ders[d]? = some s0 ∧ s.p = s0.p ∧ s.own = s0.own ∧ s.req = s0.req ∧
      (∀ v, s.val = some v → s0.val = some v ∨ w.tbl s0.req = some (.ok v)) ∧ (∀ v, s.err = some v → s0.err = some v ∨ w.tbl s0.req = some (.error v)) := by
    intro d s hs
    simp only [deliver, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨s0, h0, h1⟩ := hs
    refine ⟨s0, h0, ?_⟩
    split at h1
    · subst h1; exact ⟨rfl, rfl, rfl, fun _ h => .inl h, fun _ h => .inl h⟩
    · split at h1
      · rename_i v ht; subst h1; exact ⟨rfl, rfl, rfl, fun _ h => .inr (by cases h; exact ht), fun _ h => .inl h⟩
      · rename_i v ht; subst h1; exact ⟨rfl, rfl, rfl, fun _ h => .inl h, fun _ h => .inr (by cases h; exact ht)⟩
      · subst h1; exact ⟨rfl, rfl, rfl, fun _ h => .inl h, fun _ h => .inl h⟩
  refine ⟨h.good, h.map, h.bind, h.got, h.plc, h.chain, h.tbl, ?_, ?_, ?_⟩
  · intro d s hs
    obtain ⟨s0, h0, h1, -, -, h2, h3⟩ := hl d s hs
    obtain ⟨a, b⟩ := h.der d s0 h0
    rw [h1]
    exact ⟨fun v hv => (h2 v hv).elim (a v) (fun ht => ⟨s0.req, h.req d s0 h0, (h.tbl _ _).1 ht⟩),
      fun v hv => (h3 v hv).elim (b v) (fun ht => ⟨s0.req, h.req d s0 h0, (h.tbl _ _).1 ht⟩)⟩
  · intro d s hs
    obtain ⟨s0, h0, h1, -, h4, -⟩ := hl d s hs
    rw [h1, h4]; exact h.req d s0 h0
  · intro t d q hq
    obtain ⟨s0, h0, h1, h2⟩ := h.new t d q hq
    have : ∃ s, (deliver w).ders[d]? = some s := by simp [deliver, h0]
    obtain ⟨s, hs⟩ := this
    obtain ⟨s0', h0', h3, h4, -⟩ := hl d s hs
    rw [h0] at h0'; cases h0'
    exact ⟨s, hs, h4.trans h1, h3.trans h2⟩

theorem emits_J {P : Prog V} : ∀ (l : List (Ent V)) {w : W V}, J P w → (∀ e ∈ l, ∃ d q, e = .rerun d q) → J P { w with log := w.log ++ l }
  | [], w, h, _ => by simpa using h
  | e :: l, w, h, hl => by
    obtain ⟨d, q, rfl⟩ := hl e List.mem_cons_self
    have h1 := h.emit (e := .rerun d q) trivial (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])
    have := emits_J l h1 (fun e he => hl e (List.mem_cons_of_mem _ he))
    simpa [W.emit] using this

theorem getElem?_split {α : Type} : ∀ (l : List α) (n : Nat) {t : α}, l[n]? = some t → ∃ a b, l = a ++ t :: b ∧ l.eraseIdx n = a ++ b
  | [], _, _, h => by simp at h
  | x :: l, 0, t, h => by cases h; exact ⟨[], l, rfl, rfl⟩
  | x :: l, n + 1, t, h => by
    obtain ⟨a, b, h1, h2⟩ := getElem?_split l n (by simpa using h)
    exact ⟨x :: a, b, by rw [h1]; rfl, by rw [List.eraseIdx_cons_succ, h2]; rfl⟩

/-- The resumption of a script. -/
theorem resume_script {P : Prog V} {w : W V} (h : Inv P w) {n : Nat} {t : Thread V} (ht : w.threads[n]? = some t) (hk : t.kind = .script)
    {r : Except (Er V) (Ref V)} (hr : w.result t.wait = some r) :
    J P (resume P.srv t r { w with threads := w.threads.eraseIdx n }) ∧ KX P none (resume P.srv t r { w with threads := w.threads.eraseIdx n }) ∧
      ∀ a, ((resume P.srv t r { w with threads := w.threads.eraseIdx n }).comps a).made = (w.comps a).made ∧
        ((resume P.srv t r { w with threads := w.threads.eraseIdx n }).comps a).inited = (w.comps a).inited := by
  obtain ⟨a, b, e1, e2⟩ := getElem?_split _ _ ht
  have tm : t ∈ w.scripts := List.mem_filter.2 ⟨List.mem_of_getElem? ht, by simp [Thread.isScript, hk]⟩
  obtain ⟨-, m1, m2, g, R, m3, m4, ⟨m5, m6⟩, m7⟩ := h.k.thr t tm
  have j0 : J P { w with threads := w.threads.eraseIdx n } := h.j.threads _
  have sc : w.scripts = a.filter Thread.isScript ++ t :: b.filter Thread.isScript := by
    unfold W.scripts; rw [e1, List.filter_append, List.filter_cons_of_pos (by simp [Thread.isScript, hk])]
  have nd := h.k.nodup
  rw [sc, List.map_append, List.map_cons, List.nodup_append] at nd
  obtain ⟨n1, n2, n3⟩ := nd
  rw [List.nodup_cons] at n2
  have sc' : ({ w with threads := w.threads.eraseIdx n } : W V).scripts = a.filter Thread.isScript ++ b.filter Thread.isScript := by
    simp only [W.scripts, e2, List.filter_append]
  have mem' : ∀ u ∈ ({ w with threads := w.threads.eraseIdx n } : W V).scripts, u ∈ w.scripts ∧ u.own ≠ t.own := by
    intro u hu
    rw [sc', List.mem_append] at hu
    rcases hu with hu | hu
    · exact ⟨by rw [sc]; exact List.mem_append_left _ hu, fun he => n3 _ (List.mem_map.2 ⟨u, hu, rfl⟩) _ (List.mem_cons_self) he⟩
    · exact ⟨by rw [sc]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu), fun he => n2.1 (List.mem_map.2 ⟨u, hu, he⟩)⟩
  have k0 : KX P (some t.own) { w with threads := w.threads.eraseIdx n } := by
    refine ⟨?_, ?_, ?_, h.k.unmade, fun c hc => by cases hc; exact m1⟩
    · intro u hu
      obtain ⟨u1, u2⟩ := mem' u hu
      obtain ⟨-, q1, q2, q3⟩ := h.k.thr u u1
      exact ⟨by simpa using Ne.symm u2, q1, q2, q3⟩
    · rw [sc', List.map_append, List.nodup_append]
      exact ⟨n1, n2.2, fun x hx y hy => n3 x hx y (List.mem_cons_of_mem _ hy)⟩
    · intro c hc hm
      obtain ⟨e, q1, q2⟩ := h.k.path c (by simp) hm
      refine ⟨e, q1, ?_⟩
      cases e with
      | fin r => exact q2
      | err x => exact q2
      | susp g _ =>
        refine q2.elim .inl (fun ⟨u, u1, u2⟩ => .inr ⟨u, ?_, u2⟩)
        rw [sc'] ; rw [sc, List.mem_append, List.mem_cons] at u1
        rcases u1 with u1 | rfl | u1
        · exact List.mem_append_left _ u1
        · exact absurd (by rw [u2]) hc
        · exact List.mem_append_right _ u1
  have ini : (w.comps t.own).inited = true := (h.mi _).symm.trans m1
  cases r with
  | error e =>
    simp only [resume, hk, true_and]
    split
    · rename_i hd
      refine ⟨j0, ?_, fun _ => ⟨rfl, rfl⟩⟩
      exact finish_K (sv := none) k0 (o := .stop) ⟨hd, g, R, m4⟩ (by simp)
    · refine ⟨finish_J j0, finish_K k0 (.inr ⟨g, R, m4⟩) (by simp), fun _ => ⟨rfl, rfl⟩⟩
  | ok r =>
    have rs : Resumes w t.own r t.frames := by
      unfold Resumes
      split
      · rename_i k hf
        rw [hf] at m5
        have hl : lastOf (sactOf t.own) w.log = (sacts t.own w.log).getLast? := rfl
        simp only [WaitsFor] at m5
        simp only [Prov, hl]
        split at m5
        · rename_i wt q hw hq
          subst m5
          rw [hw] at hr; rw [hq]
          simp only [W.result, Option.map_eq_some_iff] at hr
          obtain ⟨x, x1, x2⟩ := hr
          cases x with
          | error v => cases x2
          | ok v => cases x2; exact ⟨v, rfl, (h.j.tbl _ _).1 x1⟩
        · rename_i wt d q hw hq
          subst m5
          rw [hw] at hr; rw [hq]
          simp only [W.result] at hr
          split at hr
          · rename_i s hs
            split at hr
            · cases hr
            · split at hr
              · cases hr
              · rename_i v e0 hv
                cases hr
                obtain ⟨q', q1, q2⟩ := (h.j.der _ s hs).1 v hv
                have hm : (.derNew wt q : Act V) ∈ sacts t.own w.log := List.mem_of_getLast? hq
                obtain ⟨x, hx, hx2⟩ := List.mem_filterMap.1 hm
                cases x with
                | act u y =>
                  simp only [sactOf] at hx2
                  split at hx2
                  · cases hx2
                    obtain ⟨s', s1, -, s3⟩ := h.j.new _ _ _ hx
                    rw [hs] at s1; cases s1
                    exact ⟨rfl, v, q', q1.trans s3, q2⟩
                  · cases hx2
                | _ => cases hx2
              · cases hr
          · cases hr
        · rename_i x hw hq
          rw [hw] at hr; cases hr
          rw [hq]; exact m7 r hw
        · exact m5.elim
      · rename_i hf
        unfold WaitsFor at m5
        split at m5
        · rename_i k hk'; exact absurd hk' (hf k)
        · exact m5
    have := resumeF_script (P := P) t.frames r { w with threads := w.threads.eraseIdx n } j0 k0 ini h.amb m3 m4 (fun r' h' => m6 r r' (result_gives hr) h') rs
    simp only [resume, hk, m2]
    obtain ⟨q1, q2, q3, q4⟩ := this
    generalize resumeF P.srv t.own .script ⟨some t.own, true⟩ r t.frames { w with threads := w.threads.eraseIdx n } = x at q1 q2 q3 q4
    obtain ⟨w1, o⟩ := x
    refine ⟨finish_J q1, finish_K q2 q3 (by simp), fun c => ?_⟩
    have := q4 c
    cases o with
    | fin r => simp only [finish, ite_true, W.upd]; split <;> exact this
    | err e => exact this
    | stop => exact this
    | susp wt fs => exact this

theorem step_inv {P : Prog V} {w : W V} (h : Inv P w) (e : Ev V) : Inv P (step P w e) := by
  have lost : ∀ (own : Nat) (kd : Kind) (code : Code V), kd ≠ .script → Inv P (finish own kd none (exec P.srv own kd .lost code w)) := by
    intro own kd code hk
    refine h.fr (finish_J (exec_J P own code kd .lost w h.j h.amb hk)) ((exec_fr _ _ _ _ _ _ hk).trans (finish_fr hk)) ?_
    have : (exec P.srv own kd .lost code w).1.amb = {} := (exec_amb _ _ _ _ _ _ hk).trans h.amb
    generalize exec P.srv own kd .lost code w = x at this
    obtain ⟨w1, o⟩ := x
    cases o <;> simp only [finish, hk, ite_false] <;> exact this
  cases e with
  | mount =>
    simp only [step]; split
    · exact h
    · rename_i hm
      have hm : (w.comps 0).made = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm; exact hm.1
      obtain ⟨a, b, c⟩ := create_inv h.j h.k h.mi hm (by rw [h.amb]; exact .root)
      exact ⟨a, b, h.amb, c⟩
  | handler c f =>
    simp only [step]; split
    · exact h
    · exact lost c .func f (by simp)
  | module m f => exact lost m .mod f (by simp)
  | reveal =>
    simp only [step]; split
    · exact h
    · have f := fr_emit w (e := .reveal) (by simp [sactOf]) (by simp)
      refine h.fr ?_ ⟨f.sacts, f.rep, f.made, f.inited, f.fin, f.dead, f.scripts, f.log⟩ h.amb
      exact (h.j.emit (e := .reveal) trivial (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])).congr
        rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ h => h) (fun _ => rfl) (fun _ => rfl)
  | destroy c =>
    simp only [step]; split
    · exact h
    · have j1 := h.j.emit (e := .destroy c) trivial (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf])
      have f := fr_emit w (e := .destroy c) (by simp [sactOf]) (by simp)
      have cu : ∀ {β : Type} (f : Comp V → β), (∀ s, f { s with dead := true } = f s) → ∀ a,
          f (if a = c ∨ c ∈ (w.comps a).chain then { w.comps a with dead := true } else w.comps a) = f (w.comps a) := by
        intro β f h a; split
        · exact h _
        · rfl
      refine h.fr (j1.congr rfl rfl rfl (cu Comp.map (fun _ => rfl)) (cu Comp.bind (fun _ => rfl)) (fun a ha => (cu Comp.inited (fun _ => rfl) a).trans ha) (cu Comp.made (fun _ => rfl)) (cu Comp.chain (fun _ => rfl)))
        ⟨f.sacts, f.rep, cu Comp.made (fun _ => rfl), cu Comp.inited (fun _ => rfl), cu Comp.fin (fun _ => rfl), ?_, f.scripts, f.log⟩ h.amb
      intro a ha
      show (if _ then _ else _ : Comp V).dead = true
      split
      · rfl
      · exact ha
  | settle q r =>
    simp only [step]; split
    · exact h
    · rename_i hn
      have hn : w.tbl q = none := by simpa using hn
      have f := fr_emit w (e := .settle q r) (by simp [sactOf]) (by simp)
      refine h.fr (deliver_J ?_) ⟨f.sacts, f.rep, f.made, f.inited, f.fin, f.dead, f.scripts, f.log⟩ h.amb
      refine ⟨h.j.good.snoc ?_, ?_, ?_, ?_, fun c i hc => (List.mem_append.1 hc).elim (h.j.plc c i) (by simp), fun c hc => (h.j.chain c hc).append, ?_, ?_, h.j.req, ?_⟩
      · intro r' hr'; rw [(h.j.tbl q r').2 hr'] at hn; cases hn
      · intro c k; simp only [W.emit, lastOf_snoc, setOf, Option.none_or]; exact h.j.map c k
      · intro c k; simp only [W.emit, lastOf_snoc, expOf, Option.none_or]; exact h.j.bind c k
      · intro c r' hr'; exact h.j.got c r' (by rw [← f.sacts]; exact hr')
      · intro p r'
        simp only [W.emit, List.mem_append, List.mem_singleton]
        split
        · rename_i hp; subst hp
          constructor
          · intro he; cases he; exact .inr rfl
          · rintro (he | he)
            · rw [(h.j.tbl _ _).2 he] at hn; cases hn
            · cases he; rfl
        · rename_i hp
          rw [h.j.tbl]
          constructor
          · exact .inl
          · rintro (he | he)
            · exact he
            · cases he; exact absurd rfl hp
      · intro d s hs
        obtain ⟨a, b⟩ := h.j.der d s hs
        exact ⟨fun v hv => by obtain ⟨q, q1, q2⟩ := a v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩,
          fun v hv => by obtain ⟨q, q1, q2⟩ := b v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩⟩
      · intro t d q' hq'
        rcases List.mem_append.1 hq' with hq' | hq'
        · exact h.j.new t d q' hq'
        · simp at hq'
  | write i v =>
    simp only [step]; split
    · exact h
    · split
      · exact h
      · have hall : ∀ e ∈ (w.ders.zipIdx.filter (fun s => s.1.hit w i)).map (fun s => (.rerun s.2 (s.1.p, some v) : Ent V)), ∃ d q, e = .rerun d q := by
          intro e he; obtain ⟨s, -, rfl⟩ := List.mem_map.1 he; exact ⟨_, _, rfl⟩
        generalize (w.ders.zipIdx.filter (fun s => s.1.hit w i)).map (fun s => (.rerun s.2 (s.1.p, some v) : Ent V)) = l at hall
        have j1 := emits_J l h.j hall
        have fs : ∀ c, sacts c (w.log ++ l) = sacts c w.log := by
          intro c; rw [sacts_append]
          have : sacts c l = [] := by
            refine List.filterMap_eq_nil_iff.2 (fun e he => ?_)
            obtain ⟨d, q, rfl⟩ := hall e he; rfl
          rw [this, List.append_nil]
        refine h.fr (deliver_J ?_) ⟨fs, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, rfl, l, rfl⟩ h.amb
        · have hl : ∀ (d : Nat) (s : Der V), (w.ders.map (fun s => if s.hit w i then { s with req := (s.p, some v) } else s))[d]? = some s →
              ∃ s0, w.ders[d]? = some s0 ∧ s.p = s0.p ∧ s.own = s0.own ∧ s.val = s0.val ∧ s.err = s0.err ∧ (s.req = s0.req ∨ s.req.1 = s0.p) := by
            intro d s hs
            simp only [List.getElem?_map, Option.map_eq_some_iff] at hs
            obtain ⟨s0, h0, h1⟩ := hs
            refine ⟨s0, h0, ?_⟩
            split at h1 <;> subst h1
            · exact ⟨rfl, rfl, rfl, rfl, .inr rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
          refine ⟨j1.good, j1.map, j1.bind, j1.got, j1.plc, j1.chain, j1.tbl, ?_, ?_, ?_⟩
          · intro d s hs
            obtain ⟨s0, h0, h1, -, h3, h4, -⟩ := hl d s hs
            rw [h1, h3, h4]; exact j1.der d s0 h0
          · intro d s hs
            obtain ⟨s0, h0, h1, -, -, -, h5⟩ := hl d s hs
            rcases h5 with h5 | h5
            · rw [h5, h1]; exact h.j.req d s0 h0
            · rw [h5, h1]
          · intro t d q hq
            obtain ⟨s0, h0, h1, h2⟩ := j1.new t d q hq
            have : ∃ s, (w.ders.map (fun s => if s.hit w i then { s with req := (s.p, some v) } else s))[d]? = some s := by
              have h0 : w.ders[d]? = some s0 := h0
              simp [h0]
            obtain ⟨s, hs⟩ := this
            obtain ⟨s0', h0', h3, h4, -⟩ := hl d s hs
            rw [show w.ders[d]? = some s0 from h0] at h0'; cases h0'
            exact ⟨s, hs, h4.trans h1, h3.trans h2⟩
        · intro c x
          show _ ∈ w.log ++ l ↔ _
          rw [List.mem_append]
          constructor
          · rintro (h1 | h1)
            · exact h1
            · obtain ⟨d, q, he⟩ := hall _ h1; cases he
          · exact .inl
  | resume n =>
    simp only [step]; split
    · exact h
    · rename_i t ht
      split
      · exact h
      · rename_i r hr
        by_cases hk : t.kind = .script
        · obtain ⟨q1, q2, q3⟩ := resume_script h ht hk hr
          refine ⟨q1.amb _, q2.amb _, rfl, fun a => ?_⟩
          · exact (q3 a).1.trans ((h.mi a).trans (q3 a).2.symm)
        · obtain ⟨a, b, e1, e2⟩ := getElem?_split _ _ ht
          have f0 : Fr w { w with threads := w.threads.eraseIdx n } := by
            refine { Fr.refl w with scripts := ?_, log := ⟨[], by simp⟩ }
            simp only [W.scripts, e2]
            rw [e1, List.filter_append, List.filter_append, List.filter_cons_of_neg (by simp [Thread.isScript, hk])]
          have key : J P (resume P.srv t r { w with threads := w.threads.eraseIdx n }) ∧ Fr w (resume P.srv t r { w with threads := w.threads.eraseIdx n }) := by
            cases r with
            | error e => simp only [resume, hk, false_and, ite_false]; exact ⟨finish_J (h.j.threads _), f0.trans (finish_fr hk)⟩
            | ok r =>
              obtain ⟨h1, h2⟩ := resumeF_other (P := P) (own := t.own) (sv := t.saved) hk t.frames r _ (h.j.threads (w.threads.eraseIdx n)) h.amb
              exact ⟨finish_J h1, (f0.trans h2).trans (finish_fr hk)⟩
          exact h.fr (key.1.amb _) ⟨key.2.sacts, key.2.rep, key.2.made, key.2.inited, key.2.fin, key.2.dead, key.2.scripts, key.2.log⟩ rfl
  | place c i =>
    simp only [step]; split
    · exact h
    · rename_i it hit
      split
      · rename_i hp
        simp only [W.placeable, Bool.and_eq_true, List.all_eq_true] at hp
        obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
        have g : Good P w.log (.place c i) := ⟨it, hit, fun x hx => by
          have := p5 x hx
          rw [h.j.bind] at this
          exact Option.isSome_iff_exists.1 this⟩
        have j1 := h.j.emit (e := .place c i) g (by simp [setOf]) (by simp [expOf]) (by simp) (by simp) (by simp [sactOf]) (by simp [p2])
        have f1 := fr_emit w (e := .place c i) (by simp [sactOf]) (by simp)
        have cu : ∀ {β : Type} (f : Comp V → β), (∀ s j, f { s with placed := j } = f s) → ∀ a,
            f (((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).comps a) = f (w.comps a) := by
          intro β f h a; simp only [W.upd]; split
          · exact h _ _
          · rfl
        have iw : Inv P ((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })) :=
          h.fr (j1.congr rfl rfl rfl (cu Comp.map (fun _ _ => rfl)) (cu Comp.bind (fun _ _ => rfl)) (fun a ha => (cu Comp.inited (fun _ _ => rfl) a).trans ha) (cu Comp.made (fun _ _ => rfl)) (cu Comp.chain (fun _ _ => rfl)))
            ⟨f1.sacts, f1.rep, cu Comp.made (fun _ _ => rfl), cu Comp.inited (fun _ _ => rfl), cu Comp.fin (fun _ _ => rfl), fun a ha => (cu Comp.dead (fun _ _ => rfl) a).trans ha, f1.scripts, f1.log⟩ h.amb
        have mc := (cu Comp.made (fun _ _ => rfl) c).trans p1
        have pl : .place c i ∈ ((w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })).log := by simp [W.emit, W.upd]
        generalize (w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j }) = w1 at iw mc pl
        cases it with
        | text x => exact iw
        | child a needs =>
          simp only
          split
          · exact iw
          · rename_i hm
            have hm : (w1.comps a).made = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm; exact hm.1
            obtain ⟨q1, q2, q3⟩ := create_inv (w := { w1 with amb := ⟨some c, false⟩ }) (iw.j.amb _) (iw.k.amb _) iw.mi hm
              (.child (iw.j.chain c mc) hit pl)
            exact ⟨q1.amb _, q2.amb _, h.amb, q3⟩
      · exact h

/-- Every reachable state satisfies the invariant. -/
theorem reach_inv {P : Prog V} {src : Nat → V} {w : W V} (h : Reach P src w) : Inv P w := by
  induction h with
  | init => exact init_inv P src
  | step e _ ih => exact step_inv ih e

end

end SvelteAsync.Pkg08Async08
