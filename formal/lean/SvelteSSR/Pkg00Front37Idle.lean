/-
  Annex D.7 (SvelteSSR), work package 00-front-37: while content is created or hydrated, no block waits for the commit of a batch.

  `Nd.pends` of package 00-front-22 says that some block has selected branches that the document does not show yet. This happens only in a batch. `absorb_idle`: what follows from the side
  effects of new content (`Pkg00Front26.absorb`: exceptions and boundaries, `{#await}`, effects with statements and what is behind them) leaves no such block, because it re-runs
  blocks with `Pkg00Front26.switch`, which changes the document at once. The proofs follow those of `Pkg00Front26Run` function by function.
-/
import SvelteSSR.Pkg00Front37

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23 SvelteSSR.Pkg00Front26
open SvelteSSR.Pkg00Front11 hiding inst instL Made

set_option autoImplicit false

/-! ## Trees -/

mutual
theorem pends_map (m : Mk) : ∀ n : Nd, (n.map m).pends = n.pends
  | .text _ => rfl
  | .el _ _ _ kids => by simp only [Nd.map, Nd.pends, pends_mapL m kids]
  | .blk _ _ _ _ _ _ items => by simp only [Nd.map, Nd.pends, pends_mapL m items]
  | .item _ _ _ _ kids => by simp only [Nd.map, Nd.pends, pends_mapL m kids]
  | .inst _ _ _ tpl _ => by simp only [Nd.map, Nd.pends, pends_mapL m tpl]

theorem pends_mapL (m : Mk) : ∀ ns : List Nd, pendsL (mapL m ns) = pendsL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, pendsL, pends_map m n, pends_mapL m ns]
end

theorem pendsL_iff : ∀ {ns : List Nd}, pendsL ns = false ↔ ∀ n ∈ ns, n.pends = false
  | [] => by simp [pendsL]
  | n :: ns => by simp [pendsL, pendsL_iff (ns := ns)]

theorem pends_keys {f : Nat → Sto → Made Nd} (hf : ∀ k S, (f k S).n.pends = false) : ∀ (ks : List Nat) (S : Sto), pendsL (mkKeys f ks S).n = false
  | [], _ => rfl
  | k :: ks, S => by simp only [mkKeys, pendsL, pends_map, hf k S, pends_keys hf ks, Bool.or_self]

mutual
/-- New content does not wait. -/
theorem pends_inst : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), (inst t L env S).n.pends = false
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by simp only [inst, Nd.pends]; exact pends_instL kids L 0 env _
  | .ifb c a b, L, env, S => by
    simp only [inst, Nd.pends, pendsL, Bool.false_or, Bool.or_false]
    split
    · exact pends_instL a _ 0 env _
    · exact pends_instL b _ 0 env _
  | .each keyed c body, L, env, S => by
    simp only [inst, Nd.pends, Bool.false_or]
    exact pends_keys (fun k S => by simp only [Nd.pends]; exact pends_instL body _ 0 _ _) _ _
  | .comp props script body, L, env, S => by simp only [inst, Nd.pends]; exact pends_instL body L 0 _ _

theorem pends_instL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), pendsL (instL ts L i env S).n = false
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by simp only [instL, pendsL, pends_map, pends_inst t, pends_instL ts, Bool.or_self]
end

theorem pends_pick {ks : List Nat} {ns : List Nd} (h : pendsL ns = false) : pendsL (pick ks ns) = false := by
  rw [pendsL_iff] at *
  intro n hn
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hn
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hk
  have := h m (List.mem_of_find?_eq_some hm)
  cases m <;> exact this

theorem pendsL_append {a b : List Nd} (h : pendsL a = false) (h' : pendsL b = false) : pendsL (a ++ b) = false := by
  rw [pendsL_iff] at *
  intro n hn
  exact (List.mem_append.mp hn).elim (h n) (h' n)

theorem runB_idle (ea : Option Nat) (b : Blk) (L : Path) (env : Env) (born : Nat) (r : Rec) {items : List Nd} (h : pendsL items = false) (S : Sto) (m : Mk) :
    ((runB false ea b L env born r items S).n m).pends = false := by
  simp only [runB, Bool.false_eq_true, ite_false, Nd.pends, Bool.false_or]
  refine pends_pick (pendsL_append (by rw [pends_mapL]; exact h) (pends_keys (fun k S => ?_) _ _))
  simp only [mkItem, Nd.pends]; exact pends_instL _ _ 0 _ _

theorem aims_none (b : BName) (r : Rec) (items : List Nd) : aims none b r items = false := by
  rfl

mutual
/-- A visit changes the document at once. -/
theorem stp_idle (S : Sto) : ∀ (n : Nd), n.pends = false → ∀ q, stp none S n = some q → ∀ m, (q.n m).pends = false
  | .text r, h, q, hq, m => by
    simp only [stp] at hq
    split at hq
    · cases hq; rfl
    · cases hq
  | .el tag as click kids, h, q, hq, m => by
    simp only [stp] at hq
    split at hq
    · cases hq; simp only [Nd.pends, pends_mapL]; exact h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      simp only [Nd.pends]; exact stpL_idle S kids h p hp m
  | .blk b L env born p r items, h, q, hq, m => by
    simp only [Nd.pends, Bool.or_eq_false_iff] at h
    simp only [stp, aims_none, Bool.false_eq_true, ite_false] at hq
    split at hq
    · split at hq
      · cases hq; exact runB_idle _ b L env born r h.2 _ m
      · cases hq; simp only [Nd.pends, pends_mapL, h.1, h.2, Bool.or_self]
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      simp only [Nd.pends, h.1, stpL_idle S items h.2 p' hp m, Bool.or_self]
  | .item k born s hh kids, h, q, hq, m => by
    simp only [stp] at hq
    split at hq
    · cases hq
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      simp only [Nd.pends]; exact stpL_idle S kids h p hp m
  | .inst L born pres tpl lates, h, q, hq, m => by
    simp only [stp] at hq
    split at hq
    · cases hq; simp only [Nd.pends, pends_mapL]; exact h
    · split at hq
      · rename_i p hp; cases hq; simp only [Nd.pends]; exact stpL_idle S tpl h p hp m
      · split at hq
        · cases hq; simp only [Nd.pends, pends_mapL]; exact h
        · cases hq

theorem stpL_idle (S : Sto) : ∀ (ns : List Nd), pendsL ns = false → ∀ q, stpL none S ns = some q → ∀ m, pendsL (q.n m) = false
  | [], _, q, hq, _ => by cases hq
  | n :: ns, h, q, hq, m => by
    simp only [pendsL, Bool.or_eq_false_iff] at h
    simp only [stpL] at hq
    split at hq
    · rename_i p hp; cases hq
      simp only [pendsL, stp_idle S n h.1 p hp m, pends_mapL, h.2, Bool.or_self]
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
      simp only [pendsL, pends_map, h.1, stpL_idle S ns h.2 p hp m, Bool.or_self]
end

mutual
theorem reborn_idle (k b : Nat) : ∀ n : Nd, (reborn k b n).pends = n.pends
  | .text _ => rfl
  | .el _ _ _ kids => by simp only [reborn, Nd.pends, rebornL_idle k b kids]
  | .blk _ _ _ _ _ _ items => by simp only [reborn, Nd.pends, rebornL_idle k b items]
  | .item _ _ _ _ kids => by simp only [reborn, Nd.pends, rebornL_idle k b kids]
  | .inst _ _ _ tpl _ => by simp only [reborn, Nd.pends, rebornL_idle k b tpl]

theorem rebornL_idle (k b : Nat) : ∀ ns : List Nd, pendsL (rebornL k b ns) = pendsL ns
  | [] => rfl
  | n :: ns => by simp only [rebornL, pendsL, reborn_idle k b n, rebornL_idle k b ns]
end

/-! ## The machine -/

/-- No block waits for a commit. -/
abbrev MI (m : M) : Prop := m.t.pends = false

/-- No block of the machine waits for a commit. -/
abbrev WI (w : W) : Prop := w.t.pends = false

theorem map_idle {S S' : Sto} {n : Nd} (m : Mk) (h : MI ⟨S, n⟩) : MI ⟨S', n.map m⟩ := (pends_map m n).trans h

theorem at_idle {m : M} (h : MI m) : MI m := h

theorem wr_idle {p : Phase} (s : Src) (v : Val) {m : M} (h : MI m) : MI (wr p s v m) := map_idle (S := m.S) _ h

theorem go_idle (p : Phase) : ∀ (k : Nat) {m : M}, MI m → MI (go p k m).1
  | 0, _, h => h
  | k + 1, m, h => by
    simp only [go]
    split
    · exact h
    · rename_i q hq; exact go_idle p k (stp_idle m.S m.t h q hq _)

theorem switch0_idle {p : Phase} (ws : List (Src × Val)) (s : Src) {m : M} (h : MI m) : MI (switch0 p ws s m).1 := by
  have h1 : ∀ (ws : List (Src × Val)) {m : M}, MI m → MI (ws.foldl (fun m x => wr p x.1 x.2 m) m) := by
    intro ws
    induction ws with
    | nil => exact fun h => h
    | cons x xs ih => exact fun h => ih (wr_idle _ _ h)
  exact go_idle p _ (map_idle (S := m.S) _ (h1 ws h))

theorem switch_idle {p : Phase} (ws : List (Src × Val)) (s : Src) {m : M} (h : MI m) : MI (switch p ws s m).1 := by
  unfold switch; split
  · exact map_idle (S := m.S) _ (switch0_idle ws s (map_idle (S := m.S) (S' := m.S) _ h))
  · exact switch0_idle ws s h

theorem ens_idle {w : W} (h : WI w) : WI w.ensure := by
  have : w.ensure.t = w.t := by
    unfold W.ensure; split
    · rfl
    · dsimp only; split <;> rfl
  exact (congrArg Nd.pends this).trans h

theorem saw_t (S : Sto) : ∀ (ws : List CE) (w : W), (w.saw S ws).t = w.t
  | [], _ => rfl
  | _ :: ws, _ => saw_t S ws _

theorem takes_idle {p : Phase} (b : Bnd) (v : Val) {w : W} (h : WI w) : WI (takes p b v w) :=
  at_idle (switch_idle _ _ h)

/-- What follows from side effects keeps the state good. -/
def KeepsI (f : Nd → List Ev → W → W) : Prop := ∀ o evs w, WI w → WI (f o evs w)

theorem catches_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) {w : W}
    (h : WI w) : WI (catches f p o ex P b v w) := by
  unfold catches
  split
  · exact h
  · split
    · exact h
    · have h1 : WI { f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying } with dying := w.dying } := hf o _ { w with dying := b.L :: w.dying } h
      dsimp only
      split
      · exact h1
      · exact takes_idle _ _ h1

theorem raise_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w : W}
    (h : WI w) : WI (raise f p o no ex P v w) := by
  unfold raise; split
  · exact catches_idle hf _ _ _ _ _ h
  · exact catches_idle hf _ _ _ _ _ h
  · exact h

theorem refuse_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (P : Path) (y : Path × Val) {w : W}
    (h : WI w) : WI (refuse f p P y w) := by
  unfold refuse; split
  · exact catches_idle hf _ _ _ _ _ h
  · exact h

theorem fold_idle {α : Type} {f : W → α → W} (hf : ∀ w x, WI w → WI (f w x)) : ∀ (xs : List α) {w : W}, WI w → WI (xs.foldl f w)
  | [], _, h => h
  | x :: xs, w, h => fold_idle hf xs (hf w x h)

theorem hear_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : ∀ o evs w, WI w → WI (f o evs w))
    (hy : Bool) {w : W} (x : Path × Val) (h : WI w) : WI (hear f hy p w x) := by
  unfold hear
  split
  · split
    · exact (congrArg (fun m : M => m.t.pends) (listen_m w hy x.1 _)).trans h
    · dsimp only
      split
      · exact h
      · split
        · exact wr_idle _ _ (wr_idle _ _ (m := ⟨w.S, w.t⟩) h)
        · exact hf _ _ _ (at_idle (switch_idle _ _ (m := ⟨w.S, w.t⟩) h))
  · exact h

theorem show1_idle {p : Phase} {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, WI w → WI (f o no evs w))
    (no : Option Path) (b : Bnd) (i : Nat) {w : W} (h : WI w) : WI (show1 f p no b i w) := hf _ _ _ _ (at_idle (switch_idle _ _ h))

theorem reset1_idle {p : Phase} {f : Nd → Option Path → List Ev → W → W} (hf : ∀ o no evs w, WI w → WI (f o no evs w))
    (b : Bnd) {w : W} (h : WI w) : WI (reset1 f p b w) := by
  unfold reset1; split
  · have h1 := hf w.t none (switch p [(b.mode, gone)] b.mode w.m).2 (w.at (switch p [(b.mode, gone)] b.mode w.m).1) (at_idle (switch_idle _ _ h))
    dsimp only
    split
    · exact ens_idle h1
    · exact show1_idle hf _ _ _ h1
  · exact h

theorem look_idle (w : W) (td : Bool) (e : CE) (h : WI w) : WI (w.look td e).1 := by
  unfold W.look; split
  · exact h
  · exact h

theorem assign_idle {p : Phase} (td : Bool) (s : Src) (x : V) {w : W} (h : WI w) : WI (w.assign p td s x) := by
  have h1 : WI (if p = .out then w.ensure else w) := by
    split
    · exact ens_idle h
    · exact h
  unfold W.assign; dsimp only; split <;> exact (pends_map _ _).trans h1

theorem caught_idle {a : PS} (h : WI a.w) : WI a.caught.w := by unfold PS.caught; split <;> exact h

theorem execP_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (td : Bool) (P : Prg) :
    ∀ (as : List CAct) (k i : Nat) (a : PS), WI a.w → WI (execP f p td P k i as a).w
  | [], k, i, a, h => by cases k <;> simpa only [execP] using h
  | c :: as, k + 1, i, a, h => by simp only [execP]; exact execP_idle hf td P as _ _ a h
  | .skip :: as, 0, i, a, h => by simp only [execP]; exact execP_idle hf td P as _ _ a h
  | .set s e :: as, 0, i, a, h => by
    simp only [execP]
    split
    · exact h
    · split
      · refine execP_idle hf td P as _ _ _ (caught_idle (hf _ _ _ (at_idle ?_)))
        have h1 := switch_idle (p := p) [(s, .num 1)] s (m := a.w.m) h
        split
        · exact (pends_map _ _).trans h1
        · exact h1
      · split
        · exact execP_idle hf td P as _ _ _ (caught_idle (reset1_idle (fun o _ evs w h => hf o evs w h) _ h))
        · exact execP_idle hf td P as _ _ _ (assign_idle td s _ (look_idle a.w td e h))
  | .log l e :: as, 0, i, a, h => by
    have h1 := look_idle a.w td e h
    simp only [execP]
    split
    · exact h
    · split
      · split
        · exact execP_idle hf td P as _ _ _ h1
        · split
          · exact execP_idle hf td P as _ _ _ (catches_idle hf _ _ _ _ _ h1)
          · split
            · exact execP_idle hf td P as _ _ _ h1
            · exact h1
      · split
        · exact execP_idle hf td P as _ _ _ h1
        · exact h1
        · exact execP_idle hf td P as _ _ _ h1
        · exact execP_idle hf td P as _ _ _ h1
        · exact execP_idle hf td P as _ _ _ h1

theorem runTd_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (w : W) (P : Prg) (h : WI w) :
    WI (runTd f p w P) := by
  unfold runTd; split
  · have h1 := execP_idle (p := p) hf true P P.td 0 0 { w := w.put (wr p (P.cell 1) .undef w.m) } (wr_idle _ _ h)
    dsimp only
    split
    · exact h1
    · exact raise_idle hf _ _ _ _ _ h1
  · exact h

theorem cells_idle {p : Phase} (ss : List Src) (v : Val) {w : W} (h : WI w) : WI (w.cells p ss v) :=
  fold_idle (f := fun w s => w.put (wr p s v w.m)) (fun _ s h => wr_idle s v h) ss h

theorem track_idle {p : Phase} (s : Spec) (nx own : Option Stat) {w : W} (h : WI w) : WI (w.track p s nx own) := by
  unfold W.track; split
  · exact (pends_map _ _).trans h
  · exact h

theorem settle_idle (P : Prg) {w : W} (h : WI w) : WI (w.settle P) := by
  unfold W.settle; split
  · exact (pends_map _ _).trans h
  · exact h

theorem before_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (P : Prg) (s : Spec) (nx : Option Stat) {w : W} (h : WI w) :
    WI (before f p P s nx w) := by
  refine runTd_idle hf _ P (fold_idle (fun w i hw => ?_) _ (track_idle s _ _ (cells_idle _ _ h)))
  split
  · exact hf _ _ _ (at_idle (switch_idle _ _ hw))
  · exact hw

theorem commitP_idle {p : Phase} (P : Prg) (s : Spec) (nx : Option Stat) (on : Bool) {a : PS} (h : WI a.w) : WI (commitP p P s nx on a) := by
  unfold commitP; split
  · exact track_idle s _ _ (cells_idle _ _ h)
  · exact h

theorem finish_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (P : Prg) (s : Spec) (on : Bool) (err : Option Val) {w : W} (h : WI w) :
    WI (finish f p P s on err w) := by
  unfold finish; split
  · split
    · exact h
    · exact raise_idle hf _ _ _ _ _ h
  · split
    · exact h
    · split
      · exact settle_idle P (wr_idle _ _ h)
      · exact runTd_idle hf _ P (wr_idle _ _ h)

theorem create_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (P : Prg) {w : W} (h : WI w) : WI (w.create f p P) := by
  have key : ∀ {w : W}, WI w → WI (f w.t (switch p [(P.stage, .num 1)] P.stage w.m).2 (w.at ⟨(switch p [(P.stage, .num 1)] P.stage w.m).1.S,
      reborn w.S.now ((bornN P.L w.t).getD 0) (switch p [(P.stage, .num 1)] P.stage w.m).1.t⟩)) := fun {w} h =>
    have h1 := switch_idle (p := p) [(P.stage, .num 1)] P.stage (m := w.m) h
    hf _ _ _ ((reborn_idle _ _ _).trans h1)
  unfold W.create; split
  · exact h
  · dsimp only
    split
    · exact key (w := w.at _) (at_idle (switch_idle _ _ h))
    · exact key h

theorem runPrg_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (P : Prg) (s : Spec) {w : W} (h : WI w) :
    WI (runPrg f p P s w).1 := by
  have h2 := before_idle (p := p) hf P s ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx)) h
  unfold runPrg
  dsimp only
  generalize before f p P s _ w = v at h2 ⊢
  split
  · exact h2
  · have h3 := fun on err => finish_idle (p := p) hf P s on err (commitP_idle (p := p) P s ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx)) on (execP_idle (p := p) hf false P P.code 0 0 { w := v } h2))
    split
    · exact create_idle hf P (h3 _ _)
    · exact h3 _ _

theorem runTds_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (Ps : List Prg) {w : W} (h : WI w) :
    WI (Ps.foldl (runTd f p) w) := fold_idle (fun w P => runTd_idle hf w P) Ps h

theorem latch_idle {p : Phase} (g : Tag) (v : Val) {w : W} (h : WI w) : WI (latch p w g v) := by
  unfold latch; split
  · split
    · exact wr_idle _ _ h
    · exact h
  · exact h

theorem asks_idle (g : Tag) (v : Val) {w : W} (h : WI w) : WI (w.asks g v) := by unfold W.asks; split <;> exact h

theorem deed_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f)
    (hy : Bool) (o : Nd) (news : List Bnd) {w : W} (e : Ev) (h : WI w) : WI (deed f hy p o news w e) := by
  unfold deed
  split
  · dsimp only
    split
    · split
      · exact runPrg_idle hf _ _ (w := { w with ahead := w.ahead.filter _ }) h
      · exact h
    · exact h
  · split
    · split
      · exact runTd_idle hf _ _ h
      · exact h
    · exact h
  · split
    · split
      · exact catches_idle hf _ _ _ _ _ (w := { w with ahead := _ :: w.ahead }.add _) h
      · exact h
    · split
      · exact hear_idle hf hy _ h
      · split
        · exact latch_idle _ _ h
        · split
          · exact asks_idle _ _ h
          · split
            · split
              · exact catches_idle hf _ _ _ _ _ h
              · exact h
            · exact h
  · exact h

theorem deeds_idle {g : W → Ev → W} (hg : ∀ w e, WI w → WI (g w e)) (o : Nd) : ∀ (es : List Ev) (x : Option Tag) {w : W}, WI w → WI (deeds g o x es w)
  | [], x, w, h => by unfold deeds; split <;> exact h
  | e :: es, x, w, h => by
    unfold deeds
    split
    · exact h
    · split
      · exact deeds_idle hg o es _ (hg _ _ h)
      · dsimp only
        split
        · exact deeds_idle hg o es _ (w := w.add _) h
        · exact deeds_idle hg o es _ (hg (w.add _) _ h)

theorem fall_idle {p : Phase} {f : Nd → List Ev → W → W} (hf : KeepsI f) (o : Nd) (no : Option Path) (ex : List Tag) (w0 : W) (x : Tag × Val) {w : W}
    (h : WI w) : WI (fall f p o no ex w0 x w) := by
  unfold fall; dsimp only
  split
  · exact raise_idle hf _ _ _ _ _ (w := { w with ahead := _ }) h
  · have h1 : WI (w0.back (f w.t (W.newStops { w with ahead := x.1 :: w.ahead } o x.1.1) { w with ahead := x.1 :: w.ahead })) := hf _ _ { w with ahead := _ } h
    split
    · exact h1
    · exact raise_idle hf _ _ _ _ _ h1

theorem close_idle {f : Nd → List Ev → W → W} (hf : KeepsI f) (o : Nd) (w0 : W) {w : W} (h : WI w) : WI (close f o w0 w) := by
  unfold close; split
  · exact h
  · split
    · exact hf _ _ { w with halt := none } h
    · exact h

theorem absorb_idle (hy : Bool) {p : Phase} : ∀ (k : Nat) (o : Nd) (no : Option Path) (evs : List Ev) {w : W},
    WI w → WI (absorb hy p k o no evs w)
  | 0, _, _, _, _, h => h
  | k + 1, o, no, evs, w, h => by
    have hf : KeepsI (fun o evs w => absorb hy p k o none evs w) := fun o evs w hw => absorb_idle hy k o none evs hw
    simp only [absorb]
    generalize (if hy = true then w.early evs else evs) = evs
    split
    · exact h
    · have h1 := fun news es => deeds_idle (g := deed (fun o evs w => absorb hy p k o none evs w) hy p o news) (fun w e hw => deed_idle hf hy o _ e hw) w.t es none (w := w.start o evs) h
      refine close_idle hf o w ?_
      split
      · exact fall_idle hf _ _ _ _ _ (h1 _ _)
      · exact h1 _ _

/-- **No block waits for a commit after a component was created or hydrated** (sec-mount, sec-hydrateroot). -/
theorem begin_idle (free : Bool) (i : Nat) (S : Sto) {n : Nd} (evs : List Ev) (h : n.pends = false) : WI (Pkg00Front34.beginH free i S n evs) := by
  have h1 : WI (absorb (!free) .out deepest bare none evs ({ S := S, t := n : W }).ensure) := absorb_idle _ _ _ _ _ (ens_idle h)
  unfold Pkg00Front34.beginH
  dsimp only
  split
  · exact h1
  · exact fold_idle (f := fun (w : W) b => if (w.S.val (.get b.mode)).v = .num 3 then w.shows b else w) (fun w b hw => by split <;> exact hw) _ (w := (absorb _ _ _ _ _ _ _).off _ _) h1

end SvelteSSR.Pkg00Front37
