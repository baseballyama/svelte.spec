/-
  Annex D.7 (SvelteSSR), work package 00-front-27: the batches of a flush, and when user effects run (conformance.runtime.client).

  `client_batches` of package 00-front-22 speaks about a machine without exceptions and promises. Here the same is stated for the machine of
  the joined language, on which boundaries take exceptions and `{#await}` blocks run in every phase: a flush is a sequence of
  batches (`flush_batches_z`); in each one the user effects run in the order in which the last round collected them, each at most once
  (`batch_order_z`), and see the finished document (`batch_sees_z`).
-/
import SvelteSSR.Pkg00Front27Run

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26

set_option autoImplicit false

/-! ## Only the turn of a user effect runs one -/

theorem seen_nil {evs : List Ev} : seen evs = [] ↔ ∀ e ∈ evs, seen [e] = [] := by
  induction evs with
  | nil => simp [seen]
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl, seen_append, List.append_eq_nil_iff, ih]
    simp

theorem seen_sub {a b : List Ev} (h : ∀ e ∈ a, e ∈ b) (hb : seen b = []) : seen a = [] :=
  seen_nil.mpr fun e he => seen_nil.mp hb e (h e he)

theorem seen_split : ∀ {evs b c : List Ev} {x : Tag × Val}, splitMark evs = some (b, x, c) → seen evs = [] → seen b = [] ∧ seen c = [] := by
  intro evs b c x h hs
  obtain ⟨_, e, _, rfl⟩ := split_some h
  exact ⟨seen_sub (fun e he => List.mem_append_left _ he) hs, seen_sub (fun e he => List.mem_append_right _ (List.mem_cons_of_mem _ he)) hs⟩

theorem seen_scan (news : List Bnd) : ∀ (k : Nat) (a evs : List Ev), seen a = [] → seen evs = [] → seen (scan news k a evs).1 = []
  | 0, a, evs, ha, he => by simp only [scan, seen_append, ha, he, List.nil_append]
  | k + 1, a, evs, ha, he => by
    simp only [scan]
    split
    · simp only [seen_append, ha, he, List.nil_append]
    · rename_i b t v c hs
      obtain ⟨hb, hc⟩ := seen_split hs he
      split
      · simp only [seen_append, ha, hb, List.nil_append]
      · refine seen_scan news k _ _ ?_ (seen_sub (fun e h => (List.mem_filter.mp h).1) hc)
        simp only [seen_append, ha, hb, List.nil_append]; rfl

/-- The teardowns because of an exception are no runs. -/
theorem seen_outward (fs : List Scope) (P : Option Path) (xs : List ENd) : seen (outward fs P xs) = [] := by
  cases P with
  | none => exact seen_flat seen_stop _
  | some P => exact seen_flat (fun _ => seen_flat seen_stop _) _

theorem seen_go (p : Phase) : ∀ (n : Nat) (m : M), seen (go p n m).2 = []
  | 0, _ => rfl
  | n + 1, m => by
    simp only [go]; split
    · rfl
    · rename_i q hq; simp only [seen_append, seen_stp _ _ _ _ hq, seen_go p n, List.nil_append]

theorem fold_seen {α : Type} {f : W → α → W} (hf : ∀ w x, seen (f w x).evs = seen w.evs) : ∀ (xs : List α) (w : W), seen (xs.foldl f w).evs = seen w.evs
  | [], _ => rfl
  | x :: xs, w => (fold_seen hf xs (f w x)).trans (hf w x)

theorem listen_evs (w : W) (hy : Bool) (L : Path) (n : Nat) : (w.listen hy L n).evs = w.evs := by
  unfold W.listen; dsimp only; split <;> split <;> rfl

/-- What `f` adds is no run of a user effect. -/
def Hush (f : Nd → List Ev → W → W) : Prop := ∀ o evs w, seen evs = [] → seen (f o evs w).evs = seen w.evs

theorem seen_switch (p : Phase) (ws : List (Src × Val)) (s : Src) (m : M) : seen (switch p ws s m).2 = [] := by
  unfold switch; split
  · exact seen_go _ _ _
  · exact seen_go _ _ _

theorem seen_hear {f : Nd → List Ev → W → W} (hf : Hush f) (hy : Bool) (p : Phase) (w : W)
    (x : Path × Val) : seen (hear f hy p w x).evs = seen w.evs := by
  unfold hear
  split
  · split
    · rw [listen_evs]
    · dsimp only; split
      · rfl
      · split
        · rfl
        · exact hf _ _ _ (seen_switch _ _ _ _)
  · rfl

theorem seen_add {w : W} {xs : List Ev} (h : seen xs = []) : seen (w.add xs).evs = seen w.evs := by
  show seen (w.evs ++ xs) = _; rw [seen_append, h, List.append_nil]

theorem seen_ensure (w : W) : seen w.ensure.evs = seen w.evs := by rw [(ensure_keeps w).2.1]

theorem seen_catches {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) (w : W) :
    seen (catches f p o ex P b v w).evs = seen w.evs := by
  unfold catches
  split
  · rfl
  split
  · rfl
  have h1 := hf o (w.contentStops o b P ex) { w with dying := b.L :: w.dying } (seen_outward _ _ _)
  dsimp only
  split
  · exact h1
  · exact h1

theorem seen_raise {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) :
    seen (raise f p o no ex P v w).evs = seen w.evs := by
  unfold raise; split
  · exact seen_catches hf _ _ _ _ _ _ _
  · exact seen_catches hf _ _ _ _ _ _ _
  · rfl

theorem seen_refuse {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (P : Path) (y : Path × Val) (w : W) : seen (refuse f p P y w).evs = seen w.evs := by
  unfold refuse; split
  · exact seen_catches hf _ _ _ _ _ _ _
  · rfl

theorem seen_reset1 {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, seen evs = [] → seen (f o no evs w).evs = seen w.evs) (p : Phase) (b : Bnd) (w : W) :
    seen (reset1 f p b w).evs = seen w.evs := by
  unfold reset1; split
  · have h1 := hf w.t none (switch p [(b.mode, gone)] b.mode w.m).2 (w.at (switch p [(b.mode, gone)] b.mode w.m).1) (seen_switch _ _ _ _)
    dsimp only
    split
    · exact (seen_ensure _).trans h1
    · exact (hf _ _ _ _ (seen_switch _ _ _ _)).trans ((seen_ensure _).trans h1)
  · exact seen_add rfl

theorem saw_evs (S : Sto) : ∀ (ws : List CE) (w : W), (w.saw S ws).evs = w.evs
  | [], _ => rfl
  | c :: ws, w => saw_evs S ws { w with prev := if w.prev.ver c = 0 then copy c S w.prev else w.prev, seen := w.seen.map (copy c (if w.prev.ver c = 0 then copy c S w.prev else w.prev)) }

theorem look_evs (w : W) (td : Bool) (e : CE) : (w.look td e).1.evs = w.evs := by unfold W.look; split <;> rfl

theorem seen_assign (p : Phase) (td : Bool) (s : Src) (x : V) (w : W) : seen (w.assign p td s x).evs = seen w.evs := by
  have he : seen (if p = .out then w.ensure else w).evs = seen w.evs := by
    split
    · exact seen_ensure w
    · rfl
  unfold W.assign
  dsimp only
  split
  · exact he
  · show seen (W.saw _ _ _).evs = _
    rw [saw_evs]; exact he

theorem caught_evs (a : PS) : a.caught.w.evs = a.w.evs := by unfold PS.caught; split <;> rfl

theorem seen_execP {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (td : Bool) (P : Prg) : ∀ (as : List CAct) (k i : Nat) (a : PS),
    seen (execP f p td P k i as a).w.evs = seen a.w.evs
  | [], _, _, _ => by simp only [execP]
  | c :: as, k + 1, i, a => by simp only [execP]; exact seen_execP hf p td P as _ _ a
  | .skip :: as, 0, i, a => by simp only [execP]; exact seen_execP hf p td P as _ _ a
  | .set s e :: as, 0, i, a => by
    simp only [execP]
    split
    · rfl
    split
    · refine (seen_execP hf p td P as _ _ _).trans ?_
      rw [caught_evs]
      refine (hf _ _ _ ?_).trans rfl
      split <;> exact seen_switch _ _ _ _
    split
    · refine (seen_execP hf p td P as _ _ _).trans ?_
      rw [caught_evs]
      exact seen_reset1 (fun o _ evs w h => hf o evs w h) p _ a.w
    · refine (seen_execP hf p td P as _ _ _).trans ?_
      exact (seen_assign _ _ _ _ _).trans (by rw [look_evs])
  | .log l e :: as, 0, i, a => by
    simp only [execP]
    split
    · rfl
    split
    · split
      · exact (seen_execP hf p td P as _ _ _).trans (by rw [look_evs])
      · split
        · refine (seen_execP hf p td P as _ _ _).trans ?_
          exact (seen_catches hf _ _ _ _ _ _ _).trans (by rw [look_evs])
        split
        · exact (seen_execP hf p td P as _ _ _).trans (by rw [look_evs])
        · show seen (a.w.look td e).1.evs = _; rw [look_evs]
    · split
      · refine (seen_execP hf p td P as _ _ _).trans ?_
        exact (seen_add rfl).trans (by show seen (a.w.look td e).1.evs = _; rw [look_evs])
      · show seen (a.w.look td e).1.evs = _; rw [look_evs]
      · exact (seen_execP hf p td P as _ _ _).trans (by rw [look_evs])
      · exact (seen_execP hf p td P as _ _ _).trans (by rw [look_evs])
      · exact (seen_execP hf p td P as _ _ _).trans (by rw [look_evs])

theorem seen_runTd {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (w : W) (P : Prg) : seen (runTd f p w P).evs = seen w.evs := by
  unfold runTd; split
  · dsimp only; split
    · exact seen_execP hf p true P P.td 0 0 _
    · exact (seen_raise hf _ _ _ _ _ _ _).trans (seen_execP hf p true P P.td 0 0 _)
  · rfl

theorem track_evs (p : Phase) (s : Spec) (nx own : Option Stat) (w : W) : (w.track p s nx own).evs = w.evs := by unfold W.track; split <;> rfl

theorem cells_evs (p : Phase) (v : Val) : ∀ (ss : List Src) (w : W), (w.cells p ss v).evs = w.evs
  | [], _ => rfl
  | s :: ss, w => cells_evs p v ss (w.put (wr p s v w.m))

theorem settle_evs (P : Prg) (w : W) : (w.settle P).evs = w.evs := by unfold W.settle; split <;> rfl

theorem seen_finish {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (P : Prg) (s : Spec) (on : Bool) (err : Option Val) (w : W) :
    seen (finish f p P s on err w).evs = seen w.evs := by
  unfold finish
  split
  · split
    · rfl
    · exact seen_raise hf _ _ _ _ _ _ _
  · split
    · rfl
    · split
      · rw [settle_evs]; rfl
      · exact seen_runTd hf _ _ _

theorem seen_create {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (P : Prg) (w : W) : seen (w.create f p P).evs = seen w.evs := by
  unfold W.create; split
  · rfl
  · dsimp only
    split <;> exact hf _ _ _ (seen_switch _ _ _ _)

/-- Nothing that a program does inside of its turn is a run of another user effect. -/
theorem seen_runPrg {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (P : Prg) (s : Spec) (w : W) : seen (runPrg f p P s w).1.evs = seen w.evs := by
  have hb : ∀ nx, seen (before f p P s nx w).evs = seen w.evs := fun nx => by
    refine (seen_runTd hf p _ P).trans ((fold_seen (fun w i => ?_) _ _).trans (by rw [track_evs, cells_evs]))
    split
    · exact hf _ _ _ (seen_switch _ _ _ _)
    · rfl
  unfold runPrg
  dsimp only
  split
  · exact hb _
  · have hc : ∀ nx on (a : PS), seen (commitP p P s nx on a).evs = seen a.w.evs := fun nx on a => by
      unfold commitP; split
      · rw [track_evs, cells_evs]
      · rfl
    have he := fun nx => (seen_execP hf p false P P.code 0 0 { w := Pkg00Front26.before f p P s nx w }).trans (hb nx)
    have h1 := fun nx on on' err => (seen_finish hf p P s on' err _).trans ((hc nx on _).trans (he nx))
    split
    · exact (seen_create hf p P _).trans (h1 _ _ _ _)
    · exact h1 _ _ _ _

theorem latch_evs (p : Phase) (w : W) (t : Tag) (v : Val) : (latch p w t v).evs = w.evs := by unfold latch; split <;> (try split) <;> rfl

theorem seen_deed {f : Nd → List Ev → W → W} (hf : Hush f) (hy : Bool) (p : Phase) (o : Nd) (news : List Bnd) (w : W) {e : Ev} (he : seen [e] = []) :
    seen (deed f hy p o news w e).evs = seen w.evs := by
  unfold deed
  split
  · dsimp only
    split
    · split
      · exact seen_runPrg hf _ _ _ _
      · rfl
    · exact seen_add rfl
  · split
    · split
      · exact seen_runTd hf _ _ _
      · rfl
    · exact seen_add rfl
  · split
    · split
      · exact (seen_catches hf _ _ _ _ _ _ _).trans (seen_add (w := { w with ahead := _ :: w.ahead }) he)
      · exact seen_add rfl
    split
    · exact (seen_hear hf hy p _ _).trans (seen_add rfl)
    split
    · rw [latch_evs]
    split
    · unfold W.asks; split <;> rfl
    split
    · split
      · exact seen_catches hf _ _ _ _ _ _ _
      · rfl
    · exact seen_add rfl
  · exact seen_add he

theorem seen_last (o : Nd) (t : Option Tag) : seen (lastStop o t) = [] := by
  refine seen_nil.mpr fun e he => ?_
  simp only [lastStop, List.mem_filterMap] at he
  obtain ⟨x, hx, h⟩ := he
  split at h
  · cases h
    simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl
  · cases h

theorem seen_deeds {g : W → Ev → W} (hg : ∀ w e, seen [e] = [] → seen (g w e).evs = seen w.evs) (o : Nd) : ∀ (es : List Ev) (t : Option Tag) (w : W), seen es = [] →
    seen (deeds g o t es w).evs = seen w.evs
  | [], t, w, _ => by
    simp only [deeds]; split
    · rfl
    · exact seen_add (seen_last o t)
  | e :: es, t, w, h => by
    have h' := seen_nil.mp h
    have h1 := h' e List.mem_cons_self
    have h2 : seen es = [] := seen_nil.mpr fun x hx => h' x (List.mem_cons_of_mem _ hx)
    have h3 := seen_add (w := w) (seen_last o t)
    simp only [deeds]; split
    · rfl
    split
    · exact (seen_deeds hg o es t _ h2).trans (hg _ _ h1)
    split
    · exact (seen_deeds hg o es none _ h2).trans h3
    · exact (seen_deeds hg o es _ _ h2).trans ((hg _ _ h1).trans h3)

theorem seen_own (w : W) (o : Nd) (evs : List Ev) (h : seen evs = []) : seen (evs.map (w.ownEv o)) = [] := by
  refine seen_nil.mpr fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have := seen_nil.mp h x hx
  unfold W.ownEv
  split
  · split
    · rfl
    · exact this
  · exact this

theorem seen_fall {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (w0 : W) (x : Tag × Val) (w : W) :
    seen (fall f p o no ex w0 x w).evs = seen w.evs := by
  unfold fall; dsimp only
  have h1 : seen (w0.back (f w.t (W.newStops { w with ahead := x.1 :: w.ahead } o x.1.1) { w with ahead := x.1 :: w.ahead })).evs = seen w.evs := hf _ _ _ (seen_outward _ _ _)
  split
  · exact seen_raise hf _ _ _ _ _ _ _
  · split
    · exact h1
    · exact (seen_raise hf _ _ _ _ _ _ _).trans h1

theorem seen_close {f : Nd → List Ev → W → W} (hf : Hush f) (o : Nd) (w0 w : W) : seen (close f o w0 w).evs = seen w.evs := by
  unfold close; split
  · rfl
  · split
    · exact hf _ _ { w with halt := none } (seen_outward _ _ _)
    · rfl

theorem seen_absorb (hy : Bool) (p : Phase) : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) (w : W), seen evs = [] →
    seen (absorb hy p k o no evs w).evs = seen w.evs
  | 0, _, _, _, _, _ => rfl
  | k + 1, o, no, evs, w, he => by
    have hf : Hush (fun o evs w => absorb hy p k o none evs w) := fun o evs w h => seen_absorb hy p k o none evs w h
    have h1 : ∀ (news : List Bnd) (evs xs : List Ev), seen xs = [] → seen (deeds (deed (fun o evs w => absorb hy p k o none evs w) hy p o news) w.t none xs (w.start o evs)).evs = seen w.evs :=
      fun news evs xs h => seen_deeds (fun w e he => seen_deed hf hy p o news w he) _ xs none _ h
    simp only [absorb]
    have hq : seen (if hy = true then w.early evs else evs) = [] := by
      split
      · exact seen_sub (fun e h => (List.mem_filter.mp h).1) he
      · exact he
    generalize (if hy = true then w.early evs else evs) = evs at hq
    split
    · exact seen_add hq
    · refine (seen_close hf o w _).trans ?_
      have h2 := fun news => h1 news evs _ (seen_scan ((w.holders w.t).filter fun b => !(bnds o).any (·.L == b.L)) evs.length [] _ rfl (seen_own w o evs hq))
      split
      · exact (seen_fall hf p _ _ _ _ _ _).trans (h2 _)
      · exact h2 _

theorem hush_after (hy : Bool) (p : Phase) : Hush (after hy p) := fun o evs w h => seen_absorb hy p _ o none evs w h

theorem renew_evs (k : BName) (w : W) : (renew k w).evs = w.evs := by unfold renew; split <;> (try split) <;> rfl

theorem seen_visits : ∀ (n : Nat) (w : W) (c : List Spec) (a : Bool), seen (visitsE n w c a).1.evs = seen w.evs
  | 0, _, _, _ => rfl
  | n + 1, w, c, a => by
    simp only [visitsE]; split
    · rfl
    · rename_i q hq
      have hs := seen_stp _ _ _ _ hq
      split
      · have h1 : ∀ (y : Path × Path × Val) (w' : W), seen (refuse (fun o evs w => absorb false .trav deepest o none evs w) .trav y.1 y.2 w').evs = seen w'.evs :=
          fun (y : Path × Path × Val) w' => seen_refuse (fun o evs w h => seen_absorb _ _ _ _ _ _ _ h) _ _ _ _
        split
        · exact h1 _ _
        · exact (seen_visits n _ _ _).trans (h1 _ _)
      · split
        · split
          · exact seen_absorb _ _ _ _ _ _ _ hs
          · exact (seen_visits n _ _ _).trans (seen_absorb _ _ _ _ _ _ _ hs)
        · rw [seen_visits n]; exact seen_add hs

/-- No user effect runs in the rounds of a batch. -/
theorem seen_rounds : ∀ (n : Nat) (w : W), seen (roundsE n w).1.evs = seen w.evs
  | 0, _ => rfl
  | n + 1, w => by
    have h := seen_visits w.t.size { w with t := enter w.t, more := false, wrote := false } [] false
    simp only [roundsE]; split
    · exact h
    · split
      · exact (seen_rounds n _).trans h
      · exact h

theorem seen_eager : ∀ (n : Nat) (o : List BName) (w : W), seen (eagerE n o w).evs = seen w.evs
  | 0, _, _ => rfl
  | n + 1, o, w => by
    simp only [eagerE]; split
    · rfl
    · split
      · rw [seen_eager n, seen_raise (hush_after _ _)]
      · split
        · rw [seen_eager n, seen_absorb _ _ _ _ _ _ _ (seen_go _ _ _)]; rfl
        · split
          · rfl
          · split
            · rw [renew_evs]
            · rename_i q hq; rw [seen_eager n, seen_absorb _ _ _ _ _ _ _ (seen_stp _ _ _ _ hq)]
              show seen (renew _ w).evs = _; rw [renew_evs]

theorem seen_tell {f : Nd → List Ev → W → W} (hf : Hush f) (p : Phase) (s : Spec) (rs : List (Nat × Bnd)) : ∀ (evs : List Ev) (i : Nat) (w : W), seen evs = [] →
    seen (tell f p s i rs evs w).evs = seen w.evs := by
  have hr : ∀ (l : List (Nat × Bnd)) (w : W), seen (l.foldl (fun w x => if w.halt.isSome then w else reset1 (fun o _ evs w => f o (evs.filter (notOf s.t)) w) p x.2 w) w).evs = seen w.evs :=
    fun l w => fold_seen (fun w x => by
      split
      · rfl
      · exact seen_reset1 (fun o _ evs w h => hf o _ w (seen_sub (fun e h => (List.mem_filter.mp h).1) h)) p _ w) l w
  intro evs
  induction evs with
  | nil =>
    intro i w _
    rw [tell_eq]; dsimp only; split
    · exact (seen_add rfl).trans (hr _ _)
    · exact hr _ _
  | cons e es ih =>
    intro i w h
    have h' := seen_nil.mp h
    have h2 : seen es = [] := seen_nil.mpr fun x hx => h' x (List.mem_cons_of_mem _ hx)
    rw [tell_eq]; dsimp only; split
    · exact hr _ _
    · refine (ih _ _ h2).trans (Eq.trans ?_ (hr (rs.filter fun x => x.1 = i) w))
      split
      · exact seen_add (h' e List.mem_cons_self)
      · split
        · exact seen_catches hf _ _ _ _ _ _ _
        · rfl

/-- **The turn of a user effect** runs this effect and no other, at most once. -/
theorem seen_turn (w : W) (s : Spec) : seen (turnE w s).evs = seen w.evs ∨ seen (turnE w s).evs = seen w.evs ++ [(s.t, s.l, w.t.dom)] := by
  unfold turnE
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i x _
  dsimp only
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact .inl (seen_refuse (hush_after _ _) _ _ _ _)
  right
  have h0 : ∀ (S : Sto), seen (({ w with S := S } : W).add [.run s.t s.l w.t.dom]).evs = seen w.evs ++ [(s.t, s.l, w.t.dom)] := fun S => by
    show seen (w.evs ++ _) = _; rw [seen_append]; rfl
  split
  · have h1 := (seen_runPrg (hush_after false .user) .user ‹Prg› s (({ w with S := (dec x.e x.x w.S).1.sync w.t } : W).add [.run s.t s.l w.t.dom])).trans (h0 _)
    dsimp only
    split
    · exact h1
    · exact (seen_eager _ _ _).trans h1
  · have h1 : ∀ (S : Sto) (ws : List CE) (m : M), seen (((w.saw S ws).add (x.stop ++ [.run s.t s.l w.t.dom])).at m).evs = seen w.evs ++ [(s.t, s.l, w.t.dom)] := fun S ws m => by
      show seen ((w.saw S ws).evs ++ (x.stop ++ [.run s.t s.l w.t.dom])) = _
      rw [saw_evs, seen_append, seen_append, seen_stop]; rfl
    refine (seen_eager _ _ _).trans ?_
    split
    · exact (seen_tell (hush_after _ _) _ _ _ _ _ _ (seen_fn _ _ _ _)).trans (h1 _ _ _)
    · have h2 := fun (S : Sto) (ws : List CE) (m : M) rs (as : List CAct) (S' : Sto) (v : Val) =>
        (seen_tell (hush_after false .user) .user { s with td := false } rs _ 0 _
          (seen_sub (fun e h => (List.mem_filter.mp h).1) (seen_fn (some s.t) true as S') : seen ((runFn (some s.t) true as S').evs.filter fun e => decide ((markOf e).map (·.2) ≠ some v)) = [])).trans (h1 S ws m)
      split
      · exact h2 _ _ _ _ _ _ _
      · exact (seen_raise (hush_after _ _) _ _ _ _ _ _ _).trans (h2 _ _ _ _ _ _ _)

theorem seen_turns : ∀ (ss : List Spec) (w : W), ∃ l, seen (ss.foldl turnE w).evs = seen w.evs ++ l ∧ (l.map fun x => (x.1, x.2.1)).Sublist (ss.map fun s => (s.t, s.l))
  | [], w => ⟨[], by simp, by simp⟩
  | s :: ss, w => by
    obtain ⟨l, h1, h2⟩ := seen_turns ss (turnE w s)
    rcases seen_turn w s with h | h
    · exact ⟨l, h1.trans (by rw [h]), h2.cons _⟩
    · exact ⟨(s.t, s.l, w.t.dom) :: l, h1.trans (by rw [h, List.append_assoc]; rfl), h2.cons_cons _⟩

mutual
theorem seen_comB (k : BName) : ∀ n : Nd, seen (comB k n).1 = []
  | .text _ => rfl
  | .el _ _ _ kids => seen_comBL k kids
  | .blk _ L _ n p _ items => by
    simp only [comB]; split
    · split
      · exact seen_stopL _
      · rfl
    · exact seen_comBL k items
  | .item _ _ _ h kids => by
    simp only [comB]; split
    · rfl
    · exact seen_comBL k kids
  | .inst _ _ _ tpl _ => seen_comBL k tpl

theorem seen_comBL (k : BName) : ∀ ns : List Nd, seen (comBL k ns).1 = []
  | [] => rfl
  | n :: ns => by simp only [comBL, seen_append, seen_comB k n, seen_comBL k ns, List.nil_append]
end

theorem seen_comEvs (cq : List BName) (n : Nd) : seen (comEvs cq n) = [] := by
  have : ∀ (cq : List BName) (r : List Ev × Nd), seen r.1 = [] → seen (cq.foldl (fun r k => let q := comB k r.2; (r.1 ++ q.1, q.2)) r).1 = [] := by
    intro cq
    induction cq with
    | nil => exact fun _ h => h
    | cons k ks ih => exact fun r h => ih _ (by simp only [seen_append, h, seen_comB, List.nil_append])
  have h := this cq ([], n) rfl
  simp only [comEvs, seen_append, seen_com, List.append_nil]
  exact h

/-! ## The batches of a flush -/

/-- **The order of user effects** (reactivity.effect.order-update, effect.order.siblings, sec-runusereffects): in a batch those that run do so in the order in
    which the last round of the traversal collected them, each at most once, also if exceptions are taken, promises are heard and teardown functions run
    in between. An effect that throws did run. -/
theorem batch_order_z (k : Nat) (w : W) : ∃ l, seen (batchE k w).evs = seen w.evs ++ l ∧
    (l.map fun x => (x.1, x.2.1)).Sublist ((roundsE k { w with t := w.t.map openM, seen := some w.prev }).2.map fun s => (s.t, s.l)) := by
  have hr := seen_rounds k { w with t := w.t.map openM, seen := some w.prev }
  simp only [batchE]
  split
  · exact ⟨[], by simpa using hr, by simp⟩
  · have h0 := (hush_after false .out (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t _ ({ (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1 with cq := [] }.at
      ⟨(roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.S, (comN (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t).2⟩)
      (seen_comEvs (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.cq (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t)).trans hr
    obtain ⟨l, h1, h2⟩ := seen_turns (roundsE k { w with t := w.t.map openM, seen := some w.prev }).2 { after false .out (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t (comEvs (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.cq (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t) ({ (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1 with cq := [] }.at
      ⟨(roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.S, (comN (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t).2⟩) with prev := _ }
    exact ⟨l, h1.trans (congrArg (· ++ l) h0), h2⟩

/-- The batches of a flush (sec-flushbatch): each starts in the state that the one before left, while something waits. -/
inductive BatchesZ (r : Nat) : W → List W → W → Prop
  | nil {w : W} : BatchesZ r w [] w
  | cons {w w' : W} {bs : List W} : w.halt = none → w.t.waits = true → BatchesZ r (batchE r w) bs w' → BatchesZ r w (w :: bs) w'

/-- A flush that no exception left is a sequence of batches, after which nothing waits. -/
theorem flush_batches_z (r : Nat) : ∀ (k : Nat) (w : W), (flushE r k w).halt = none →
    ∃ bs w', BatchesZ r w bs w' ∧ flushE r k w = { w' with batch := false, seen := none } ∧ w'.t.waits = false
  | 0, w, h => by
    simp only [flushE] at h ⊢; split at h
    · simp at h
    · rename_i hw; exact ⟨[], w, .nil, by simp [hw], by simpa using hw⟩
  | k + 1, w, h => by
    simp only [flushE] at h ⊢; split at h
    · rename_i hh; rw [h] at hh; cases hh
    · rename_i hh
      split at h
      · rename_i hw
        obtain ⟨bs, w', g1, g2, g3⟩ := flush_batches_z r k _ h
        exact ⟨w :: bs, w', .cons (by simpa using hh) hw g1, by simp only [hh, hw, Bool.false_eq_true, ite_false, ite_true, g2], g3⟩
      · rename_i hw; exact ⟨[], w, .nil, by simp [hh, hw], by simpa using hw⟩

theorem batches_ok {t : Tm} {r : Nat} {w w' : W} {bs : List W} (h : BatchesZ r w bs w') (hw : WOk true t w) : ∀ b ∈ bs, WOk true t b := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons _ _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hw
    · exact ih (batchE_ok r hw) b hb

/-- **The batches of any component** (conformance.runtime.client, sec-flushbatch, sec-processbatch): in every state that a component of the joined language
    reaches, the flush of its batch, if no exception leaves it, is a sequence of batches after which nothing waits. In each of them the user effects run in the order in
    which the last round collected them, each at most once; and if the rounds threw nothing, the document of the commit, `w1`, is the one that the source means for the values that the
    traversal left, `S1`, unless the function of a `$effect.pre` or a teardown function has written a variable during the traversal (`wrote`): the effects that had been visited before then follow in
    the next batch. Every user effect whose turn comes before one that disturbs this phase (`turnCalm`), and also the first one that does, sees the document after the teardown
    functions of the commit, `w2`, which is the same if none of them has statements. -/
theorem client_batches_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (k : Nat) (hn : (flushE k k z.w).halt = none) :
    ∃ bs w', BatchesZ k z.w bs w' ∧ flushE k k z.w = { w' with batch := false, seen := none } ∧ w'.t.waits = false ∧ ∀ b ∈ bs,
      let o := roundsE k { b with t := b.t.map openM, seen := some b.prev }
      (∃ l, seen (batchE k b).evs = seen b.evs ++ l ∧ (l.map fun x => (x.1, x.2.1)).Sublist (o.2.map fun s => (s.t, s.l))) ∧
      (o.1.halt = none →
        let w1 : W := { o.1 with cq := [] }.at ⟨o.1.S, (comN o.1.t).2⟩
        let w2 := after false .out o.1.t (comEvs o.1.cq o.1.t) w1
        batchE k b = o.2.foldl turnE { w2 with prev := w2.S } ∧
        (o.1.wrote = false → ∃ S1 : Sto, ((p.prog hy thr).sem (seeA S1)).cur ∧ w1.t.dom = ((p.prog hy thr).sem (seeA S1)).dom) ∧
        (loud (comEvs o.1.cq o.1.t) = false → w2.t.dom = w1.t.dom) ∧
        ∀ a s c, o.2 = a ++ s :: c → allCalm a { w2 with prev := w2.S } = true → (a.foldl turnE { w2 with prev := w2.S }).t.dom = w2.t.dom) := by
  obtain ⟨bs, w', h1, h2, h3⟩ := flush_batches_z k k z.w hn
  refine ⟨bs, w', h1, h2, h3, fun b hb => ⟨batch_order_z k b, fun hr => ?_⟩⟩
  obtain ⟨a1, a2, a4, a5⟩ := batch_sees (batches_ok h1 (reachedZ_ok h).1 b hb) hr
  refine ⟨a1, fun hw => ?_, a4, a5⟩
  obtain ⟨S1, x, y⟩ := a2 hw
  rw [app_ok] at x y
  exact ⟨S1, x, y⟩

end SvelteSSR.Pkg00Front27
