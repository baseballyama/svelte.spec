/-
  Annex D.7 (SvelteSSR), work package 00-front-22: `mount` and `unmount` of any component, and the HTML of the server
  (conformance.runtime.client, conformance.profile.hydration).

  The first values of the signals of a component are written while its nodes are made. Nothing that was made before has read
  them (`inst_new`), since an expression only has the signals of its own scope. So `mount` leaves no node that waits, and
  the DOM is the one for the current values at once.
-/
import SvelteSSR.Pkg00Front22Hydrate

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The signals of an expression -/

/-- The property holds for the places of all signals in the expression, also inside deriveds. -/
def Pth (P : Src → Prop) : CE → Prop
  | .lit _ => True
  | .get s => P s
  | .memo s e => P s ∧ Pth P e
  | .prop e | .nth e _ | .un _ e => Pth P e
  | .add a b | .cat a b | .eq a b => Pth P a ∧ Pth P b
  | .cond c a b => Pth P c ∧ Pth P a ∧ Pth P b

theorem Pth.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) : ∀ {e : CE}, Pth P e → Pth Q e
  | .lit _, _ => trivial
  | .get _, h => hq _ h
  | .memo _ _, h => ⟨hq _ h.1, h.2.mono hq⟩
  | .prop e, h | .nth e _, h | .un _ e, h => Pth.mono (e := e) hq h
  | .add _ _, h | .cat _ _, h | .eq _ _, h => ⟨h.1.mono hq, h.2.mono hq⟩
  | .cond _ _ _, h => ⟨h.1.mono hq, h.2.1.mono hq, h.2.2.mono hq⟩

/-- The dependencies are signals of the expression. -/
def DepsIn (P : Src → Prop) (ds : Deps) : Prop := ∀ d ∈ ds, Pth P d.1

/-- Each derived has read signals of its expression only. -/
def Reads (S : Sto) : Prop := ∀ (P : Src → Prop) (c : CE) (ds : Deps), Pth P c → S.dd c = some ds → DepsIn P ds

theorem DepsIn.append {P : Src → Prop} {a b : Deps} (h : DepsIn P a) (h' : DepsIn P b) : DepsIn P (a ++ b) :=
  fun d hd => (List.mem_append.mp hd).elim (h d) (h' d)

theorem DepsIn.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) {ds : Deps} (h : DepsIn P ds) : DepsIn Q ds := fun d hd => (h d hd).mono hq

theorem ev_in (T : Tbl) {P : Src → Prop} : ∀ (e : CE) (S : Sto), Pth P e → DepsIn P (ev T e S).2.2
  | .lit _, _, _ => fun _ h => by cases h
  | .get s, _, h => fun d hd => by cases List.mem_singleton.mp hd; exact h
  | .memo s e, _, h => fun d hd => by cases List.mem_singleton.mp hd; exact h
  | .prop e, S, h | .nth e _, S, h | .un _ e, S, h => ev_in T e S h
  | .add a b, S, h | .cat a b, S, h | .eq a b, S, h => (ev_in T a S h.1).append (ev_in T b _ h.2)
  | .cond c a b, S, h => by
    simp only [ev]
    refine (ev_in T c S h.1).append ?_
    split
    · exact ev_in T a _ h.2.1
    · exact ev_in T b _ h.2.2

theorem ev_reads {T : Tbl} (hT : ∀ p ∈ T, ∀ S, Reads S → Reads (p.2 S)) : ∀ (e : CE) (S : Sto), Reads S → Reads (ev T e S).1
  | .lit _, _, h | .get _, _, h => h
  | .memo s e, S, h => op_reads hT _ S h
  | .prop e, S, h | .nth e _, S, h | .un _ e, S, h => ev_reads hT e S h
  | .add a b, S, h | .cat a b, S, h | .eq a b, S, h => ev_reads hT b _ (ev_reads hT a S h)
  | .cond c a b, S, h => by
    simp only [ev]
    split
    · exact ev_reads hT a _ (ev_reads hT c S h)
    · exact ev_reads hT b _ (ev_reads hT c S h)
where
  op_reads {T : Tbl} (hT : ∀ p ∈ T, ∀ S, Reads S → Reads (p.2 S)) (c : CE) (S : Sto) (h : Reads S) : Reads (T.op c S) := by
    unfold Tbl.op
    cases hl : List.lookup c T with
    | none => exact h
    | some f => exact hT _ (lookup_mem hl) S h

theorem chk_reads {T : Tbl} (hT : ∀ p ∈ T, ∀ S, Reads S → Reads (p.2 S)) : ∀ (ds : Deps) (S : Sto), Reads S → Reads (chk T ds S).1
  | [], _, h => h
  | d :: ds, S, h => by
    have := ev_reads.op_reads hT d.1 S h
    simp only [chk]
    split
    · exact chk_reads hT ds _ this
    · exact this

theorem bring_reads {T : Tbl} (hT : ∀ p ∈ T, ∀ S, Reads S → Reads (p.2 S)) (s : Src) (e : CE) (S : Sto) (h : Reads S) :
    Reads (bring T (.memo s e) e S) := by
  have key : ∀ r : Sto × Bool, Reads r.1 → Reads (if r.2 then commit (.memo s e) (ev T e r.1) else r.1) := fun r hr => by
    split
    · intro P c ds hc hd
      simp only [commit] at hd
      split at hd
      · rename_i he; subst he; cases hd; exact ev_in T e _ hc.2
      · exact ev_reads hT e r.1 hr P c ds hc hd
    · exact hr
  unfold bring
  cases hd : S.dd (.memo s e) with
  | none => exact key (S, true) h
  | some ds => exact key _ (chk_reads hT ds S h)

theorem subs_reads : ∀ e : CE, ∀ p ∈ subs e, ∀ S, Reads S → Reads (p.2 S)
  | .lit _, _, h | .get _, _, h => by cases h
  | .memo s e, p, h => by
    simp only [subs] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun S => bring_reads (subs_reads e) s e S
      · exact subs_reads e p h
  | .prop e, p, h | .nth e _, p, h | .un _ e, p, h => subs_reads e p h
  | .add a b, p, h | .cat a b, p, h | .eq a b, p, h => (List.mem_append.mp h).elim (subs_reads a p) (subs_reads b p)
  | .cond c a b, p, h => (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (subs_reads c p) (subs_reads a p)) (subs_reads b p)

theorem run_reads (e : CE) {S : Sto} (h : Reads S) : Reads (run e S).1 := ev_reads (subs_reads e) e S h

/-- What is written is elsewhere. -/
def Away (P : Src → Prop) (ws : List CE) : Prop := ∀ w ∈ ws, ¬ Pth P w

theorem hitT_away {S : Sto} (hS : Reads S) {P : Src → Prop} {ws : List CE} (ha : Away P ws) : ∀ e : CE, Pth P e → ∀ p ∈ hitT S ws e, p.2 = false
  | .lit _, _, _, h | .get _, _, _, h => by cases h
  | .memo s e, h, p, hp => by
    simp only [hitT] at hp
    split at hp
    · cases hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine List.any_eq_false.mpr fun d hd => ?_
        cases hs : S.dd (.memo s e) with
        | none => rw [hs] at hd; cases hd
        | some ds =>
          rw [hs] at hd
          have hw : ws.contains d.1 = false := by simpa using fun hw => ha _ hw (hS P _ ds h hs d hd)
          simp only [hw, Bool.false_or]
          cases hl : List.lookup d.1 (hitT S ws e) with
          | none => simp
          | some b => have := hitT_away hS ha e h.2 _ (lookup_mem hl); simp at this; simp [this]
      · exact hitT_away hS ha e h.2 p hp
  | .prop e, h, p, hp | .nth e _, h, p, hp | .un _ e, h, p, hp => hitT_away hS ha e h p hp
  | .add a b, h, p, hp | .cat a b, h, p, hp | .eq a b, h, p, hp =>
    (List.mem_append.mp hp).elim (hitT_away hS ha a h.1 p) (hitT_away hS ha b h.2 p)
  | .cond c a b, h, p, hp => (List.mem_append.mp hp).elim (fun hp => (List.mem_append.mp hp).elim (hitT_away hS ha c h.1 p)
      (hitT_away hS ha a h.2.1 p)) (hitT_away hS ha b h.2.2 p)

/-- A write marks nothing that has other signals. -/
theorem mark_away {S : Sto} (hS : Reads S) {P : Src → Prop} {ws : List CE} (ha : Away P ws) {e : CE} {x : Eff} (he : Pth P e) (hx : DepsIn P x.deps)
    (p : Phase) (b : Bool) : x.mark p b S ws e = x := by
  have : hits S ws e x.deps = false := by
    refine List.any_eq_false.mpr fun d hd => ?_
    have hw : ws.contains d.1 = false := by simpa using fun hw => ha _ hw (hx d hd)
    simp only [hw, Bool.false_or]
    cases hl : List.lookup d.1 (hitT S ws e) with
    | none => simp
    | some b => have := hitT_away hS ha e he _ (lookup_mem hl); simp at this; simp [this]
  simp [Eff.mark, this]

/-! ## New nodes -/

/-- The expression and the dependencies have signals with the property. -/
def In (P : Src → Prop) (e : CE) (x : Eff) : Prop := Pth P e ∧ DepsIn P x.deps

mutual
/-- A node that was just made: nothing in it waits but its user effects, its branches are in the document, and its effects
    have signals with the property. -/
def New (P : Src → Prop) : Nd → Prop
  | .text r => In P r.e r.x ∧ r.x.st = .clean
  | .el _ as _ kids => (∀ r ∈ as, In P r.e r.x ∧ r.x.st = .clean) ∧ NewL P kids
  | .blk _ _ _ _ p r items => p = false ∧ In P r.e r.x ∧ r.x.st = .clean ∧ NewL P items
  | .item _ _ _ _ kids => NewL P kids
  | .inst _ _ pres tpl lates => (∀ x ∈ pres, In P x.e x.x ∧ x.x.st = .clean) ∧ NewL P tpl ∧ ∀ x ∈ lates, In P x.e x.x

/-- `New` for each node. -/
def NewL (P : Src → Prop) : List Nd → Prop
  | [] => True
  | n :: ns => New P n ∧ NewL P ns
end

theorem In.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) {e : CE} {x : Eff} (h : In P e x) : In Q e x := ⟨h.1.mono hq, h.2.mono hq⟩

mutual
theorem New.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) : ∀ {n : Nd}, New P n → New Q n
  | .text _, h => ⟨h.1.mono hq, h.2⟩
  | .el _ _ _ _, h => ⟨fun r hr => ⟨(h.1 r hr).1.mono hq, (h.1 r hr).2⟩, NewL.mono hq h.2⟩
  | .blk _ _ _ _ _ _ _, h => ⟨h.1, h.2.1.mono hq, h.2.2.1, NewL.mono hq h.2.2.2⟩
  | .item _ _ _ _ kids, h => NewL.mono (ns := kids) hq h
  | .inst _ _ _ _ _, h => ⟨fun r hr => ⟨(h.1 r hr).1.mono hq, (h.1 r hr).2⟩, NewL.mono hq h.2.1, fun r hr => (h.2.2 r hr).mono hq⟩

theorem NewL.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) : ∀ {ns : List Nd}, NewL P ns → NewL Q ns
  | [], _ => trivial
  | _ :: _, h => ⟨h.1.mono hq, NewL.mono hq h.2⟩
end

theorem map_same {α : Type} {f : α → α} {xs : List α} (h : ∀ x ∈ xs, f x = x) : xs.map f = xs :=
  (List.map_congr_left h).trans (List.map_id _)

theorem away_e {S : Sto} (hS : Reads S) {P : Src → Prop} {ws : List CE} (ha : Away P ws) {x : ENd} (h : In P x.e x.x) (p : Phase) : (markM p S ws).e x = x := by
  simp only [markM, mark_away hS ha h.1 h.2]

mutual
theorem away_map {S : Sto} (hS : Reads S) {P : Src → Prop} {ws : List CE} (ha : Away P ws) (p : Phase) : ∀ n : Nd, New P n → n.map (markM p S ws) = n
  | .text r, h => by simp only [Nd.map, markM, mark_away hS ha h.1.1 h.1.2]
  | .el _ as _ kids, h => by
    simp only [Nd.map, away_mapL hS ha p kids h.2]
    rw [map_same fun r hr => by simp only [markM, mark_away hS ha (h.1 r hr).1.1 (h.1 r hr).1.2]]
  | .blk _ _ _ _ _ r items, h => by simp only [Nd.map, away_mapL hS ha p items h.2.2.2]; simp only [markM, mark_away hS ha h.2.1.1 h.2.1.2]
  | .item _ _ _ _ kids, h => by simp only [Nd.map, away_mapL hS ha p kids h]
  | .inst _ _ pres tpl lates, h => by
    simp only [Nd.map, away_mapL hS ha p tpl h.2.1]
    rw [map_same fun r hr => by simp only [markM, mark_away hS ha (h.1 r hr).1.1 (h.1 r hr).1.2],
      map_same fun r hr => by simp only [markM, mark_away hS ha (h.2.2 r hr).1 (h.2.2 r hr).2]]

theorem away_mapL {S : Sto} (hS : Reads S) {P : Src → Prop} {ws : List CE} (ha : Away P ws) (p : Phase) : ∀ ns : List Nd, NewL P ns → mapL (markM p S ws) ns = ns
  | [], _ => rfl
  | n :: ns, h => by simp only [mapL, away_map hS ha p n h.1, away_mapL hS ha p ns h.2]
end

mutual
theorem new_idle {P : Src → Prop} : ∀ n : Nd, New P n → n.waitT = false ∧ n.pends = false
  | .text r, h => ⟨by simp [Nd.waitT, Eff.busy, h.2], rfl⟩
  | .el _ as _ kids, h => by
    obtain ⟨a, b⟩ := new_idleL kids h.2
    refine ⟨?_, b⟩
    simp only [Nd.waitT, a, Bool.or_false]
    exact List.any_eq_false.mpr fun r hr => by simp [Eff.busy, (h.1 r hr).2]
  | .blk _ _ _ _ _ r items, h => by
    obtain ⟨a, b⟩ := new_idleL items h.2.2.2
    simp [Nd.waitT, Nd.pends, Eff.busy, h.1, h.2.2.1, a, b]
  | .item _ _ _ _ kids, h => by obtain ⟨a, b⟩ := new_idleL kids h; exact ⟨by simp [Nd.waitT, a], b⟩
  | .inst _ _ pres tpl _, h => by
    obtain ⟨a, b⟩ := new_idleL tpl h.2.1
    refine ⟨?_, b⟩
    simp only [Nd.waitT, a, Bool.or_false]
    exact List.any_eq_false.mpr fun r hr => by simp [Eff.busy, (h.1 r hr).2]

theorem new_idleL {P : Src → Prop} : ∀ ns : List Nd, NewL P ns → waitTL ns = false ∧ pendsL ns = false
  | [], _ => ⟨rfl, rfl⟩
  | n :: ns, h => by
    obtain ⟨a, b⟩ := new_idle n h.1
    obtain ⟨c, d⟩ := new_idleL ns h.2
    simp [waitTL, pendsL, a, b, c, d]
end

/-! ## Places -/

/-- A place at or below `L`. -/
def U (L : Path) (s : Src) : Prop := L <+: s.1

/-- A place in the fragment at `L` from position `i`. -/
def UF (L : Path) (i : Nat) (s : Src) : Prop := ∃ j, i ≤ j ∧ L ++ [j] <+: s.1

/-- The signals written have places with the property. -/
def WsIn (P : Src → Prop) (ws : List CE) : Prop := ∀ w ∈ ws, ∃ s, P s ∧ ∀ Q, Pth Q w → Q s

theorem WsIn.append {P : Src → Prop} {a b : List CE} (h : WsIn P a) (h' : WsIn P b) : WsIn P (a ++ b) :=
  fun d hd => (List.mem_append.mp hd).elim (h d) (h' d)

theorem WsIn.mono {P Q : Src → Prop} (hq : ∀ s, P s → Q s) {ws : List CE} (h : WsIn P ws) : WsIn Q ws := fun w hw => by
  obtain ⟨s, a, b⟩ := h w hw; exact ⟨s, hq s a, b⟩

theorem WsIn.away {P Q : Src → Prop} {ws : List CE} (h : WsIn P ws) (hd : ∀ s, Q s → ¬ P s) : Away Q ws := fun w hw hq => by
  obtain ⟨s, a, b⟩ := h w hw; exact hd s (b Q hq) a

theorem uf_u {L : Path} {i : Nat} {s : Src} (h : UF L i s) : U L s := by
  obtain ⟨j, _, h⟩ := h; exact (List.prefix_append L [j]).trans h

theorem sib_ne {L p : Path} {a b : Nat} (h : L ++ [a] <+: p) (h' : L ++ [b] <+: p) : a = b := by
  have := (List.prefix_of_prefix_length_le h h' (by simp)).eq_of_length (by simp)
  simpa using this

theorem uf_ne {L : Path} {i : Nat} {s : Src} (h : UF L i s) : s.1 ≠ L := fun he => by
  obtain ⟨j, _, h⟩ := h; have := h.length_le; rw [he] at this; simp only [List.length_append, List.length_singleton] at this; omega

theorem close_pth {P : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) : ∀ e : Exp, Pth P (e.close env)
  | .lit _ => trivial
  | .var i => by
    simp only [Exp.close]
    cases hi : env[i]? with
    | none => trivial
    | some e => exact h e (List.mem_of_getElem? hi)
  | .add a b | .cat a b | .eq a b => ⟨close_pth h a, close_pth h b⟩
  | .cond c a b => ⟨close_pth h c, close_pth h a, close_pth h b⟩
  | .un _ e => close_pth h e

theorem prop_pth {P : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) (ps : List (Exp × Bool)) : ∀ e ∈ propEnv env ps, Pth P e := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact close_pth h p.1
  · exact close_pth h p.1

theorem snoc_pth {P : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) {c : CE} (hc : Pth P c) : ∀ e ∈ env ++ [c], Pth P e := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases List.mem_singleton.mp hx; exact hc

theorem mono_pth {P Q : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) (hq : ∀ s, P s → Q s) : ∀ e ∈ env, Pth Q e := fun e he => (h e he).mono hq

theorem put_reads {S : Sto} (h : Reads S) (c : CE) (x : V) : Reads (S.put c x) := h

theorem newRec_new {P : Src → Prop} {e : CE} (he : Pth P e) (nm : String) {S : Sto} (hS : Reads S) :
    Reads (newRec nm e S).1 ∧ In P (newRec nm e S).2.e (newRec nm e S).2.x ∧ (newRec nm e S).2.x.st = .clean :=
  ⟨run_reads e hS, ⟨he, ev_in _ e S he⟩, rfl⟩

theorem newAs_new {P : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) : ∀ (as : List (String × Exp)) (S : Sto), Reads S →
    Reads (newAs env as S).1 ∧ ∀ r ∈ (newAs env as S).2, In P r.e r.x ∧ r.x.st = .clean
  | [], S, hS => ⟨hS, by simp [newAs]⟩
  | a :: as, S, hS => by
    obtain ⟨h1, h2⟩ := newRec_new (close_pth h a.2) a.1 hS
    obtain ⟨g1, g2⟩ := newAs_new h as _ h1
    exact ⟨g1, fun r hr => (List.mem_cons.mp hr).elim (fun he => he ▸ h2) (g2 r)⟩

theorem runFn_new {P : Src → Prop} (t : Option Tag) : ∀ (as : List CAct) (S : Sto), Pth P (fnExp as) → Reads S →
    Reads (runFn t false as S).S ∧ DepsIn P (runFn t false as S).deps
  | [], S, _, hS => ⟨hS, fun _ h => by cases h⟩
  | .log l e :: as, S, h, hS => by
    obtain ⟨g1, g2⟩ := runFn_new t as (run e S).1 h.2 (run_reads e hS)
    exact ⟨g1, (ev_in _ e S h.1).append g2⟩
  | .set s e :: as, S, h, hS => runFn_new t as S h.2 hS
  | .skip :: as, S, h, hS => runFn_new t as S h hS

theorem fn_pth {P : Src → Prop} {env : Env} (h : ∀ e ∈ env, Pth P e) : ∀ fn : List Act, Pth P (fnExp (fn.map (Act.close env)))
  | [] => trivial
  | .log l e :: as => ⟨close_pth h e, fn_pth h as⟩
  | .set x e :: as => by
    simp only [List.map_cons, Act.close]
    split
    · exact ⟨close_pth h e, fn_pth h as⟩
    · exact fn_pth h as

/-- The places of the signals of the instance at `L` before the variable `n`. -/
def Own (P : Src → Prop) (L : Path) (n : Nat) (s : Src) : Prop := P s ∨ (s.1 = L ∧ s.2 < n)

theorem runSc_new {P : Src → Prop} (L : Path) (hP : ∀ s, P s → ¬ U L s) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto),
    (∀ e ∈ env, Pth (Own P L env.length) e) → Reads S →
    Reads (runSc L j env ss S).S ∧ WsIn (fun s => s.1 = L ∧ env.length ≤ s.2) (runSc L j env ss S).ws ∧
      (∀ x ∈ (runSc L j env ss S).n.1, In (fun s => P s ∨ s.1 = L) x.e x.x ∧ x.x.st = .clean) ∧
      (∀ x ∈ (runSc L j env ss S).n.2, In (fun s => P s ∨ s.1 = L) x.e x.x) ∧ ∀ e ∈ scriptEnv L env ss, Pth (fun s => P s ∨ s.1 = L) e
  | [], j, env, S, he, hS => ⟨hS, by simp [runSc, WsIn], by simp [runSc], by simp [runSc], mono_pth he fun _ h => h.imp id And.left⟩
  | .state e :: ss, j, env, S, he, hS => by
    have he' : ∀ e ∈ env ++ [.get (L, env.length)], Pth (Own P L (env ++ [CE.get (L, env.length)]).length) e :=
      snoc_pth (mono_pth he fun _ h => h.imp id fun h => ⟨h.1, by simp; omega⟩) (.inr ⟨rfl, by simp⟩)
    obtain ⟨g1, g2, g3, g4, g5⟩ := runSc_new L hP ss (j + 1) _ ((run (e.close env) S).1.put (.get (L, env.length)) (run (e.close env) S).2.1) he' (run_reads _ hS)
    refine ⟨g1, fun w hw => ?_, g3, g4, g5⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨(L, env.length), ⟨rfl, Nat.le_refl _⟩, fun _ h => h⟩
    · exact g2.mono (fun s h => ⟨h.1, by have := h.2; simp at this; omega⟩) w hw
  | .derived e :: ss, j, env, S, he, hS => by
    have he' : ∀ e' ∈ env ++ [.memo (L, env.length) (e.close env)], Pth (Own P L (env ++ [CE.memo (L, env.length) (e.close env)]).length) e' := by
      have := mono_pth (Q := Own P L (env ++ [CE.memo (L, env.length) (e.close env)]).length) he fun _ h => h.imp id fun h => ⟨h.1, by simp; omega⟩
      exact snoc_pth this ⟨.inr ⟨rfl, by simp⟩, close_pth this e⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := runSc_new L hP ss (j + 1) _ S he' hS
    exact ⟨g1, g2.mono (fun s h => ⟨h.1, by have := h.2; simp at this; omega⟩), g3, g4, g5⟩
  | .log l e :: ss, j, env, S, he, hS => runSc_new L hP ss (j + 1) env _ he (run_reads (e.close env) hS)
  | .eff k l fn td :: ss, j, env, S, he, hS => by
    have hq : ∀ s, Own P L env.length s → P s ∨ s.1 = L := fun _ h => h.imp id And.left
    cases k with
    | pre =>
      obtain ⟨a1, a2⟩ := runFn_new (some (specOf L j env .pre l fn td).t) (specOf L j env .pre l fn td).fn S (fn_pth he fn) hS
      obtain ⟨g1, g2, g3, g4, g5⟩ := runSc_new L hP ss (j + 1) env (runP (specOf L j env .pre l fn td) S).1 he a1
      refine ⟨g1, g2, fun x hx => ?_, g4, g5⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · have hw : Away (Own P L env.length) (runSc L (j + 1) env ss (runP (specOf L j env .pre l fn td) S).1).ws := g2.away fun s h h' => by
          rcases h with h | h
          · exact hP s h (h'.1 ▸ List.prefix_refl _)
          · have := h.2; have := h'.2; omega
        have hi : In (Own P L env.length) (runP (specOf L j env .pre l fn td) S).2.2.e (runP (specOf L j env .pre l fn td) S).2.2.x := ⟨fn_pth he fn, a2⟩
        have key : ∀ y, y = (runP (specOf L j env .pre l fn td) S).2.2 → In (fun s => P s ∨ s.1 = L) y.e y.x ∧ y.x.st = .clean := by
          rintro _ rfl; exact ⟨hi.mono hq, rfl⟩
        exact key _ (away_e a1 hw hi .trav)
      · exact g3 x hx
    | user | mount | destroy =>
      obtain ⟨g1, g2, g3, g4, g5⟩ := runSc_new L hP ss (j + 1) env S he hS
      refine ⟨g1, g2, g3, fun x hx => ?_, g5⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨(fn_pth he fn).mono hq, fun _ h => by cases h⟩
      · exact g4 x hx

/-- What the creation of nodes gives, when the scope has signals with `P` and the new ones are at places with `W`. -/
structure NewOk {α : Type} (N : (Src → Prop) → α → Prop) (P W : Src → Prop) (r : Made α) : Prop where
  reads : Reads r.S
  ws : WsIn W r.ws
  new : N (fun s => P s ∨ W s) r.n

theorem keys_new {P : Src → Prop} {L : Path} (hP : ∀ s, P s → ¬ U L s) {f : Nat → Sto → Made Nd}
    (hf : ∀ k S, Reads S → NewOk New P (U (L ++ [k])) (f k S)) : ∀ (ks : List Nat) (S : Sto), ks.Nodup → Reads S →
    Reads (mkKeys f ks S).S ∧ WsIn (fun s => ∃ k ∈ ks, U (L ++ [k]) s) (mkKeys f ks S).ws ∧ NewL (fun s => P s ∨ U L s) (mkKeys f ks S).n
  | [], S, _, hS => ⟨hS, by simp [mkKeys, WsIn], trivial⟩
  | k :: ks, S, hn, hS => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1, h2, h3⟩ := hf k S hS
    obtain ⟨g1, g2, g3⟩ := keys_new hP hf ks _ hn h1
    have hu : ∀ j s, U (L ++ [j]) s → U L s := fun j s h => (List.prefix_append L [j]).trans h
    refine ⟨g1, (h2.mono fun s h => ⟨k, List.mem_cons_self, h⟩).append (g2.mono fun s ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩), ?_, g3⟩
    rw [away_map h1 (g2.away fun s h ⟨j, hj, h'⟩ => ?_) .trav _ h3]
    · exact h3.mono fun s h => h.imp id (hu k s)
    · rcases h with h | h
      · exact hP s h (hu j s h')
      · exact hk (sib_ne h h' ▸ hj)

mutual
/-- **Nothing that is made waits for what is made after it**: the signals of a component are read only in their scope. -/
theorem inst_new : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto) (P : Src → Prop), (∀ s, P s → ¬ U L s) → (∀ e ∈ env, Pth P e) → Reads S →
    NewOk New P (U L) (inst t L env S)
  | .text e, L, env, S, P, hP, he, hS => by
    obtain ⟨h1, h2, h3⟩ := newRec_new (close_pth he e) "" hS
    exact ⟨h1, by simp [inst, WsIn], h2.mono fun _ => .inl, h3⟩
  | .el tag as click kids, L, env, S, P, hP, he, hS => by
    obtain ⟨h1, h2⟩ := newAs_new he as S hS
    obtain ⟨g1, g2, g3⟩ := inst_newL kids L 0 env _ P (fun s h h' => hP s h (uf_u h')) he h1
    refine ⟨g1, g2.mono fun _ => uf_u, fun r hr => ?_, g3.mono fun s h => h.imp id uf_u⟩
    rw [map_same fun r hr => by simp only [markM, mark_away h1 (g2.away fun s h h' => hP s h (uf_u h')) (h2 r hr).1.1 (h2 r hr).1.2]] at hr
    exact ⟨(h2 r hr).1.mono fun _ => .inl, (h2 r hr).2⟩
  | .ifb c a b, L, env, S, P, hP, he, hS => by
    obtain ⟨h1, h2, h3⟩ := newRec_new (close_pth he c) "" hS
    have hu : ∀ j s, UF (L ++ [j]) 0 s → U L s := fun j s h => (List.prefix_append L [j]).trans (uf_u h)
    have key : ∀ (ts : List Tm) (j k : Nat), NewOk New P (U L) ⟨(instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1).S,
        (instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1).evs, .blk (.ifb a b) L env S.now false
          ((markM .trav (newRec "" (c.close env) S).1 (instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1).ws).b (newRec "" (c.close env) S).2)
          [.item k S.now true false (instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1).n], (instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1).ws⟩ ∨ ts ≠ a ∧ ts ≠ b := by
      intro ts j k
      by_cases ht : ts = a ∨ ts = b
      · left
        obtain ⟨g1, g2, g3⟩ : NewOk NewL P (UF (L ++ [j]) 0) (instL ts (L ++ [j]) 0 env (newRec "" (c.close env) S).1) := by
          rcases ht with rfl | rfl
          · exact inst_newL _ _ 0 env _ P (fun s h h' => hP s h (hu j s h')) he h1
          · exact inst_newL _ _ 0 env _ P (fun s h h' => hP s h (hu j s h')) he h1
        refine ⟨g1, g2.mono (hu j), rfl, ?_, ?_, g3.mono fun s h => h.imp id (hu j s), trivial⟩
        · simp only [markM, mark_away h1 (g2.away fun s h h' => hP s h (hu j s h')) h2.1 h2.2]; exact h2.mono fun _ => .inl
        · simp only [markM, mark_away h1 (g2.away fun s h h' => hP s h (hu j s h')) h2.1 h2.2]; exact h3
      · exact .inr (not_or.mp ht)
    simp only [inst]
    split
    · exact (key a 0 0).elim id fun h => absurd rfl h.1
    · exact (key b 1 1).elim id fun h => absurd rfl h.2
  | .each keyed c body, L, env, S, P, hP, he, hS => by
    obtain ⟨h1, h2, h3⟩ := newRec_new (close_pth he c) "" hS
    have hu : ∀ j s, U (L ++ [j]) s → U L s := fun j s h => (List.prefix_append L [j]).trans h
    obtain ⟨g1, g2, g3⟩ := keys_new (L := L) (P := P) hP
      (f := fun k S' =>
        let p := putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S'
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
        ⟨r.S, r.evs, .item k S'.now true false r.n, p.2 ++ r.ws⟩)
      (fun k S' hS' => by
        have hi : ∀ e ∈ env ++ [itemOf L keyed (c.close env) k], Pth (fun s => P s ∨ s.1 = L ++ [k]) e := by
          have := mono_pth (Q := fun s => P s ∨ s.1 = L ++ [k]) he fun _ => .inl
          refine snoc_pth this ?_
          unfold itemOf
          split
          · trivial
          · exact ⟨.inr rfl, close_pth this c⟩
        have hp : Reads (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1 ∧
            WsIn (U (L ++ [k])) (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').2 := by
          cases keyed with
          | true => exact ⟨hS', by simp [putVar, Blk.var, WsIn]⟩
          | false =>
            refine ⟨hS', fun w hw => ?_⟩
            have : w = .memo (L ++ [k], 0) (.nth (c.close env) k) := by simpa [putVar, Blk.var] using hw
            subst this
            exact ⟨(L ++ [k], 0), List.prefix_refl _, fun _ h => h.1⟩
        obtain ⟨a1, a2, a3⟩ := inst_newL body (L ++ [k]) 0 _ _ _ (fun s h h' => by
          rcases h with h | h
          · exact hP s h (hu k s (uf_u h'))
          · exact uf_ne h' h) hi hp.1
        exact ⟨a1, hp.2.append (a2.mono fun _ => uf_u), a3.mono fun s h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (h ▸ List.prefix_refl _)
          · exact .inr (uf_u h)⟩)
      (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1 (keysOf_nodup _ _) h1
    have g2' := g2.mono (Q := U L) fun s ⟨k, _, h⟩ => hu k s h
    refine ⟨g1, g2', rfl, ?_, ?_, g3⟩
    · simp only [markM, mark_away h1 (g2'.away hP) h2.1 h2.2]; exact h2.mono fun _ => .inl
    · simp only [markM, mark_away h1 (g2'.away hP) h2.1 h2.2]; exact h3
  | .comp props script body, L, env, S, P, hP, he, hS => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := runSc_new L hP script 0 (propEnv env props) S (mono_pth (prop_pth he props) fun _ => .inl) hS
    have hd : ∀ s, (P s ∨ s.1 = L) → ¬ UF L 0 s := fun s h h' => h.elim (fun h => hP s h (uf_u h')) (uf_ne h')
    obtain ⟨g1, g2, g3⟩ := inst_newL body L 0 _ (runSc L 0 (propEnv env props) script S).S _ hd h5 h1
    have hl : ∀ s : Src, s.1 = L → U L s := fun s h => by unfold U; rw [h]; exact List.prefix_refl _
    have hq : ∀ s, (P s ∨ s.1 = L) → P s ∨ U L s := fun s h => h.imp id (hl s)
    have ha := g2.away hd
    refine ⟨g1, (h2.mono fun s h => hl s h.1).append (g2.mono fun _ => uf_u), ?_, g3.mono fun s h => h.elim (hq s) fun h => .inr (uf_u h), ?_⟩
    · intro x hx
      rw [map_same fun r hr => by simp only [markM, mark_away h1 ha (h3 r hr).1.1 (h3 r hr).1.2]] at hx
      exact ⟨(h3 x hx).1.mono hq, (h3 x hx).2⟩
    · intro x hx
      rw [map_same fun r hr => by simp only [markM, mark_away h1 ha (h4 r hr).1 (h4 r hr).2]] at hx
      exact (h4 x hx).mono hq

theorem inst_newL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto) (P : Src → Prop), (∀ s, P s → ¬ UF L i s) → (∀ e ∈ env, Pth P e) →
    Reads S → NewOk NewL P (UF L i) (instL ts L i env S)
  | [], _, _, _, S, P, _, _, hS => ⟨hS, by simp [instL, WsIn], trivial⟩
  | t :: ts, L, i, env, S, P, hP, he, hS => by
    have h0 : ∀ s, U (L ++ [i]) s → UF L i s := fun s h => ⟨i, Nat.le_refl _, h⟩
    have h1 : ∀ s, UF L (i + 1) s → UF L i s := fun s ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
    obtain ⟨a1, a2, a3⟩ := inst_new t (L ++ [i]) env S P (fun s h h' => hP s h (h0 s h')) he hS
    obtain ⟨b1, b2, b3⟩ := inst_newL ts L (i + 1) env _ P (fun s h h' => hP s h (h1 s h')) he a1
    refine ⟨b1, (a2.mono h0).append (b2.mono h1), ?_, b3.mono fun s h => h.imp id (h1 s)⟩
    rw [away_map a1 (b2.away fun s h h' => ?_) .trav _ a3]
    · exact a3.mono fun s h => h.imp id (h0 s)
    · rcases h with h | h
      · exact hP s h (h1 s h')
      · obtain ⟨j, hj, h'⟩ := h'; have := sib_ne h h'; omega
end

/-! ## Mount and unmount -/

/-- **`mount` of any component** (conformance.runtime.client): at once the DOM is the one for the first values, before any flush, and
    the effects are those of the component for these values. -/
theorem client_mount (p : AppX) : ∃ n, (mountApp p.lower).1.tree = some n ∧ n.dom = (p.sem (seeA (mountApp p.lower).1.S)).dom ∧
    n.ends.map (·.spec) = (p.sem (seeA (mountApp p.lower).1.S)).effs ∧ (p.sem (seeA (mountApp p.lower).1.S)).cur := by
  obtain ⟨h1, _, h3⟩ := inst_ok (u := false) p.lower.tm [] [] .empty wf_empty
  have h := (inst_new p.lower.tm [] [] .empty (fun _ => False) (fun _ h => h.elim) (by simp) (fun P c ds _ h => by cases h)).new
  obtain ⟨g1, g2⟩ := new_idle _ h
  have hi := inv_sync (⟨h1.wf wf_empty, h3⟩ : Inv false p.lower.tm ⟨_, _⟩)
  obtain ⟨s1, s2, _, s3⟩ := see_ok hi.wf p.lower.tm [] [] _ (env_nil _) hi.good g1
  rw [com_idle _ g2] at s1 s2
  rw [← app_ok]
  exact ⟨_, rfl, s1, s2, s3⟩

/-- The teardown functions of effects that have run, and the callbacks of `onDestroy`. -/
def teardowns (ss : List Spec) : List Ev := ss.flatMap fun s => if s.td || s.k == .destroy then [.stop s.t s.l] else []

mutual
theorem stop_ends : ∀ n : Nd, n.stop = n.ends.flatMap ENd.stop
  | .text _ => rfl
  | .el _ _ _ kids => stop_endsL kids
  | .blk _ _ _ _ _ _ items => stop_endsL items
  | .item _ _ _ _ kids => stop_endsL kids
  | .inst _ _ pres tpl lates => by simp only [Nd.stop, Nd.ends, List.flatMap_append, stop_endsL tpl]

theorem stop_endsL : ∀ ns : List Nd, stopL ns = (endsL ns).flatMap ENd.stop
  | [] => rfl
  | n :: ns => by simp only [stopL, endsL, List.flatMap_append, stop_ends n, stop_endsL ns]
end

theorem ran_stop : ∀ xs : List ENd, (∀ x ∈ xs, x.ran = true) → xs.flatMap ENd.stop = teardowns (xs.map (·.spec))
  | [], _ => rfl
  | x :: xs, h => by
    have := ran_stop xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, this, teardowns, List.map_cons, ENd.stop, h x List.mem_cons_self, Bool.true_and]

/-- **`unmount` of any component** (conformance.runtime.client): after a flush that has ended it empties the target and calls the
    teardown functions of all effects of the component for the current values, each once, in the order of the effect tree. -/
theorem client_unmount {p : AppX} {s : St} {n : Nd} (hn : s.tree = some n) (h : Settled p.lower.tm s.S n) :
    (opRun .unmount s).1.2 = teardowns (p.sem (seeA s.S)).effs ∧ (opRun .unmount s).1.1.tree = none := by
  obtain ⟨S, tree, C, b, a⟩ := s
  dsimp only at hn h
  subst hn
  have h3 := (settled_source h).2.2
  refine ⟨?_, rfl⟩
  show n.stop = _
  rw [stop_ends, ran_stop _ fun x hx => (h.ran x hx).1, h3]

/-- **The HTML of any component** (conformance.profile.hydration): the nodes that the HTML parser makes of the text of `render`
    are, without comments, the DOM of the component for its first values, without empty texts. -/
theorem server_source (M : Markers) (p : AppX) (h : wfList .html (outNodes M p.lower) = true) :
    stripList (parseHtml (render M p.lower)) = trimL (p.sem (seeA (mountApp p.lower).1.S)).dom := by
  obtain ⟨h1, h2⟩ := server_html M p.lower h
  obtain ⟨n, g1, g2, _⟩ := client_mount p
  have hs : (mountApp p.lower).1.shown = n.dom := by unfold St.shown; rw [g1]
  rw [h1, h2, strip_dom, ← g2, hs]
  simp [mountApp, stripList]

/-- **A whole run of any component** (conformance.runtime.client): whatever its effects write, `mount` shows the DOM for the first
    values, and in every state that the component reaches a click or a write leaves the document as it is, a flush that ends
    leaves the component settled, and `unmount` after it calls the teardown functions. -/
theorem client_all (p : AppX) : (∃ n, (mountApp p.lower).1.tree = some n ∧ n.dom = (p.sem (seeA (mountApp p.lower).1.S)).dom) ∧
    ∀ s, Reached p.lower s → ∀ n, s.tree = some n →
      (∀ o, (∀ k, o ≠ .flush k) → o ≠ .unmount → (opRun o s).1.1.shown = s.shown) ∧
      ∀ k, (opRun (.flush k) s).2 = true → ∃ n', (opRun (.flush k) s).1.1.tree = some n' ∧
        Settled p.lower.tm (opRun (.flush k) s).1.1.S n' ∧ n'.dom = (p.sem (seeA (opRun (.flush k) s).1.1.S)).dom ∧
        (opRun .unmount (opRun (.flush k) s).1.1).1.2 = teardowns (p.sem (seeA (opRun (.flush k) s).1.1.S)).effs := by
  obtain ⟨n, h1, h2, _⟩ := client_mount p
  refine ⟨⟨n, h1, h2⟩, fun s hs n hn => ⟨fun o h h' => ?_, fun k he => ?_⟩⟩
  · obtain ⟨n', a, b⟩ := (op_ok (reach_ok hs) o).2 h h' n hn
    simp only [St.shown, a, hn, b]
  · obtain ⟨S, tree, C, b, a⟩ := s
    dsimp only at hn
    subst hn
    have g := client_settled hs rfl k he
    exact ⟨_, rfl, g, (settled_source g).1, (client_unmount (s := (opRun (.flush k) ⟨S, some n, C, b, a⟩).1.1) rfl g).1⟩

end SvelteSSR.Pkg00Front22
