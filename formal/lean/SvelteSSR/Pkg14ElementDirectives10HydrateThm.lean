/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: use.hydrate and attach.hydrate for every
  template and scope (`Pkg14ElementDirectives10Hydrate.lean`).

  `hydrated`: the page after hydration is the page after a mount with other identities: the elements of the document
  in place of the created ones, in document order; so the same functions are called in the same order, each with the
  element of the document in place of the created element (`hydrate_calls`), and it stays so in every later change and
  at the unmount. `hydrates`: hydration of the server output succeeds.
-/
import SvelteSSR.Pkg14ElementDirectives10Hydrate
import SvelteRender.Pkg14ElementDirectives09Steps

namespace SvelteSSR.Pkg14ElementDirectives10.Hyd

open SvelteRender (Ns EData Tree)
open SvelteRender
open SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## Other identities -/

/-- The effect with the identity `ρ x` for `x`. -/
def uren (ρ : Nat → Nat) (u : User) : User := { u with id := ρ u.id }
/-- The event with other identities. -/
def evren (ρ : Nat → Nat) : Ev → Ev
  | .pre i l => .pre (ρ i) l
  | .call u => .call (uren ρ u)
  | .tear u => .tear (uren ρ u)
/-- The line of the log with other identities. -/
def lren (ρ : Nat → Nat) (e : Entry V) : Entry V := { e with ev := evren ρ e.ev }
/-- The nodes with other identities; nothing else changes. -/
def ren (ρ : Nat → Nat) : N V σ → N V σ
  | .nil => .nil
  | .seq a b => .seq (ren ρ a) (ren ρ b)
  | .text s => .text s
  | .el f i ns t d ds c => .el f (ρ i) ns t d ds (ren ρ c)
  | .special i t ds => .special (ρ i) t ds
  | .block x => .block (ren ρ x)
  | .item k c r => .item k (ren ρ c) (ren ρ r)
  | .comp i p e d c => .comp (ρ i) p e d (ren ρ c)

/-- The elements among the identities, in document order. -/
def els : N V σ → List Nat
  | .nil => []
  | .seq a b => els a ++ els b
  | .text _ => []
  | .el _ i _ _ _ _ c => i :: els c
  | .special _ _ _ => []
  | .block x => els x
  | .item _ c r => els c ++ els r
  | .comp _ _ _ _ c => els c
/-- The other identities: special elements and components. -/
def oth : N V σ → List Nat
  | .nil => []
  | .seq a b => oth a ++ oth b
  | .text _ => []
  | .el _ _ _ _ _ _ c => oth c
  | .special i _ _ => [i]
  | .block x => oth x
  | .item _ c r => oth c ++ oth r
  | .comp i _ _ _ c => i :: oth c

/-- The nodes without their identities. -/
def shape : N V σ → N V σ := ren fun _ => 0

theorem ids_perm (n : N V σ) : n.ids.Perm (els n ++ oth n) := by
  have join : ∀ {a b c d a' b' : List Nat}, a'.Perm (a ++ b) → b'.Perm (c ++ d) →
      (a' ++ b').Perm ((a ++ c) ++ (b ++ d)) := by
    intro a b c d a' b' h1 h2
    refine (h1.append h2).trans ?_
    rw [List.append_assoc, List.append_assoc]
    refine .append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  induction n with
  | nil => exact .refl _
  | seq a b iha ihb => exact join iha ihb
  | text s => exact .refl _
  | el f i ns t d ds c ih => exact ih.cons _
  | special i t ds => exact .refl _
  | block x ih => exact ih
  | item k c r ihc ihr => exact join ihc ihr
  | comp i p e d c ih => exact (ih.cons _).trans (List.perm_middle.symm)

/-- Nodes of the same shape differ in the identities only. -/
theorem ren_of_shape (ρ : Nat → Nat) : ∀ n m : N V σ, shape m = shape n → n.ids.map ρ = m.ids → m = ren ρ n := by
  have len : ∀ n m : N V σ, shape m = shape n → n.ids.length = m.ids.length := by
    intro n
    induction n <;> intro m h <;> cases m <;> simp only [shape, ren] at h <;> first | cases h | skip
    all_goals simp only [N.ids, List.length_append, List.length_cons, List.length_nil]
    case seq.seq iha ihb _ _ => injection h with h1 h2; rw [iha _ h1, ihb _ h2]
    case el.el ih _ _ _ _ _ _ _ => injection h with _ _ _ _ _ _ h1; rw [ih _ h1]
    case block.block ih _ => injection h with h1; exact ih _ h1
    case item.item iha ihb _ _ _ => injection h with _ h1 h2; rw [iha _ h1, ihb _ h2]
    case comp.comp ih _ _ _ _ _ => injection h with _ _ _ _ h1; rw [ih _ h1]
  intro n
  induction n <;> intro m h hi <;> cases m <;> simp only [shape, ren] at h <;> first | cases h | skip
  all_goals simp only [N.ids, List.map_append, List.map_cons, List.map_nil] at hi
  all_goals simp only [ren]
  case special.special => injection hi with h1; rw [h1]
  case seq.seq iha ihb _ _ =>
    injection h with h1 h2
    obtain ⟨e1, e2⟩ := List.append_inj hi (by rw [List.length_map]; exact len _ _ h1)
    rw [← iha _ h1 e1, ← ihb _ h2 e2]
  case el.el ih _ _ _ _ _ _ _ =>
    injection h with e1 _ e2 e3 e4 e5 h1; injection hi with e6 e7
    rw [← ih _ h1 e7, e1, e2, e3, e4, e5, e6]
  case block.block ih _ => injection h with h1; rw [← ih _ h1 hi]
  case item.item iha ihb _ _ _ =>
    injection h with e h1 h2
    obtain ⟨e1, e2⟩ := List.append_inj hi (by rw [List.length_map]; exact len _ _ h1)
    rw [← iha _ h1 e1, ← ihb _ h2 e2, e]
  case comp.comp ih _ _ _ _ _ =>
    injection h with _ e1 e2 e3 h1; injection hi with e6 e7
    rw [← ih _ h1 e7, e1, e2, e3, e6]

section ren
variable (ρ : Nat → Nat)

theorem ren_ids (n : N V σ) : (ren ρ n).ids = n.ids.map ρ := by
  induction n <;> simp_all [ren, N.ids]
theorem ren_els (n : N V σ) : els (ren ρ n) = (els n).map ρ := by
  induction n <;> simp_all [ren, els]
theorem ren_pres (n : N V σ) : (ren ρ n).pres = n.pres.map fun p => (ρ p.1, p.2) := by
  induction n <;> simp_all [ren, N.pres, Function.comp_def]
theorem ren_dom (n : N V σ) : (ren ρ n).dom = n.dom := by
  induction n <;> simp_all [ren, N.dom]
theorem ren_settle (n : N V σ) : (ren ρ n).settle = ren ρ n.settle := by
  induction n <;> simp_all [ren, N.settle]
theorem ren_find (hρ : ∀ a b, ρ a = ρ b → a = b) (x : Nat) (n : N V σ) : (ren ρ n).find (ρ x) = n.find x := by
  induction n with
  | el f i ns t d ds c ih =>
    simp only [ren, N.find, ih, ren_dom]
    by_cases h : i = x
    · rw [ite_eq_left h, ite_eq_left (congrArg ρ h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hρ _ _ h')]
  | _ => simp_all [ren, N.find]

/-- The effects with other identities. -/
def eren : Eff → Eff
  | .nil => .nil
  | .seq a b => .seq (eren a) (eren b)
  | .node k u c => .node k (u.map (uren ρ)) (eren c)

theorem eren_runs (e : Eff) : (eren ρ e).runs = e.runs.map (uren ρ) := by
  induction e with
  | node k u c ih => cases u <;> simp [eren, Eff.runs, ih]
  | _ => simp_all [eren, Eff.runs]
theorem eren_tears (e : Eff) : (eren ρ e).tears = e.tears.map (uren ρ) := by
  induction e with
  | node k u c ih => cases u <;> simp [eren, Eff.tears, ih]
  | _ => simp_all [eren, Eff.tears]

theorem ren_user (i : Nat) (h : Host) (d : DSt σ) : d.user (ρ i) h = (d.user i h).map (uren ρ) := by
  unfold DSt.user; cases d.cur <;> rfl

theorem ren_dirs (i : Nat) (h : Host) : ∀ ds : List (DSt σ), dirsEff (ρ i) h ds = eren ρ (dirsEff i h ds)
  | [] => rfl
  | d :: ds => by
    simp only [dirsEff, eren, ren_dirs i h ds]
    congr 1
    unfold DSt.eff
    rw [ren_user]
    split
    · cases d.user i h <;> rfl
    · rfl

theorem ren_effs (i : Nat) (due : Bool) : ∀ (k : Nat) (l : List String),
    effsEff (ρ i) due k l = eren ρ (effsEff i due k l)
  | _, [] => rfl
  | k, l :: ls => by simp only [effsEff, eren, ren_effs i due (k + 1) ls]; rfl

theorem ren_eff (n : N V σ) : (ren ρ n).eff = eren ρ n.eff := by
  induction n with
  | el f i ns t d ds c ih =>
    simp only [ren, N.eff, ih, ren_dirs]
    split <;> rfl
  | _ => simp_all [ren, N.eff, eren, ren_dirs, ren_effs]

theorem ren_users (n : N V σ) : (ren ρ n).users = n.users.map (uren ρ) := by
  unfold N.users; rw [ren_eff, eren_runs]

theorem ren_ofList : ∀ xs : List (Key V × N V σ), ren ρ (N.ofList xs) = N.ofList (xs.map fun p => (p.1, ren ρ p.2))
  | [] => rfl
  | (k, c) :: r => by simp only [N.ofList, ren, ren_ofList r, List.map_cons]
theorem ren_list (n : N V σ) : (ren ρ n).list = n.list.map fun p => (p.1, ren ρ p.2) := by
  induction n <;> simp_all [ren, N.list]

/-! ## The page does the same with other identities -/

/-- `S'` is `S` with other identities. The new identities correspond too. -/
structure SRel (S S' : PSt V) : Prop where
  next : ∀ i, ρ (S.next + i) = S'.next + i
  live : S'.live = S.live.map ρ
  log : S'.log = S.log.map (lren ρ)
  created : S'.created = S.created.map (uren ρ)

variable {ρ}

theorem SRel.head {S S' : PSt V} (h : SRel ρ S S') : S'.next = ρ S.next := (h.next 0).symm
theorem SRel.succ {S S' : PSt V} (h : SRel ρ S S') : ∀ i, ρ (S.next + 1 + i) = S'.next + 1 + i := by
  intro i; have := h.next (1 + i); rw [← Nat.add_assoc, ← Nat.add_assoc] at this; exact this

/-- `mapS` in two states. -/
theorem mapS_ren {α α' β β' γ : Type} {f : α → γ → β × γ} {f' : α' → γ → β' × γ} {R : γ → γ → Prop} {h : α → α'}
    {g : β → β'} (H : ∀ a S S', R S S' → (f' (h a) S').1 = g (f a S).1 ∧ R (f a S).2 (f' (h a) S').2) :
    ∀ (as : List α) (S S' : γ), R S S' → (mapS f' (as.map h) S').1 = (mapS f as S).1.map g ∧
      R (mapS f as S).2 (mapS f' (as.map h) S').2
  | [], _, _, r => ⟨rfl, r⟩
  | a :: as, S, S', r => by
    obtain ⟨h1, h2⟩ := H a S S' r
    obtain ⟨h3, h4⟩ := mapS_ren H as _ _ h2
    exact ⟨by simp only [mapS, List.map_cons, h1, h3], h4⟩

theorem mk_ren (t : T V σ) : ∀ (s : σ) (S S' : PSt V), SRel ρ S S' →
    (mk t s S').1 = ren ρ (mk t s S).1 ∧ SRel ρ (mk t s S).2 (mk t s S').2 := by
  induction t with
  | nil => intro s S S' h; exact ⟨rfl, h⟩
  | seq a b iha ihb =>
    intro s S S' h
    obtain ⟨h1, h2⟩ := iha s S S' h
    obtain ⟨h3, h4⟩ := ihb s _ _ h2
    exact ⟨by simp only [mk, ren, h1, h3], h4⟩
  | text f => intro s S S' h; exact ⟨rfl, h⟩
  | el first ns tag data dirs c ih =>
    intro s S S' h
    obtain ⟨h1, h2⟩ := ih s { S with next := S.next + 1 } { S' with next := S'.next + 1 }
      ⟨h.succ, h.live, h.log, h.created⟩
    exact ⟨by simp only [mk, ren, ← h.head, h1], h2⟩
  | special t dirs =>
    intro s S S' h
    exact ⟨by simp only [mk, ren, h.head], h.succ, h.live, h.log, h.created⟩
  | block sel body ih =>
    intro s S S' h
    obtain ⟨h1, h2⟩ := mapS_ren (f := mkStep body) (f' := mkStep body) (R := SRel ρ) (h := id)
      (g := fun p => (p.1, ren ρ p.2)) (fun a S S' r => by
        obtain ⟨g1, g2⟩ := ih a.1 a.2 S S' r
        exact ⟨by simp only [mkStep, id, g1], g2⟩) (sel s) S S' h
    rw [List.map_id] at h1 h2
    refine ⟨?_, h2⟩
    show N.block (N.ofList (mapS (mkStep body) (sel s) S').1) = .block (ren ρ (N.ofList (mapS (mkStep body) (sel s) S).1))
    rw [ren_ofList, h1]
  | comp props pre effs c ih =>
    intro s S S' h
    obtain ⟨h1, h2⟩ := ih (props s) { S with
        next := S.next + 1, log := S.log ++ pre.map (fun l => ⟨.pre S.next l, false, none⟩) } { S' with
        next := S'.next + 1, log := S'.log ++ pre.map (fun l => ⟨.pre S'.next l, false, none⟩) }
      ⟨h.succ, h.live, by
        show S'.log ++ _ = _
        rw [List.map_append, h.log, List.map_map, h.head]; rfl, h.created⟩
    exact ⟨by simp only [mk, ren, ← h.head, h1], h2⟩

theorem insert_ren {n : N V σ} {S S' : PSt V} (h : SRel ρ S S') : SRel ρ (Pkg14ElementDirectives09.insert n S) (Pkg14ElementDirectives09.insert (ren ρ n) S') :=
  ⟨h.next, by simp [Pkg14ElementDirectives09.insert, ren_ids, h.live], h.log, by simp [Pkg14ElementDirectives09.insert, ren_users, h.created]⟩

variable (hρ : ∀ a b, ρ a = ρ b → a = b)
include hρ

theorem contains_ren (l : List Nat) (x : Nat) : (l.map ρ).contains (ρ x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; rwa [← hρ _ _ e], List.mem_map_of_mem⟩

theorem destroy_ren {n : N V σ} {S S' : PSt V} (h : SRel ρ S S') : SRel ρ (destroy S n) (destroy S' (ren ρ n)) := by
  have hl : S'.live.filter (fun x => !(ren ρ n).ids.contains x) =
      (S.live.filter (fun x => !n.ids.contains x)).map ρ := by
    rw [h.live, List.filter_map, ren_ids]
    congr 1
    exact List.filter_congr fun x _ => by simp only [Function.comp, contains_ren hρ]
  refine ⟨h.next, hl, ?_, h.created⟩
  simp only [destroy]
  rw [hl, h.log, List.map_append, ren_eff, eren_tears, List.filter_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, lren, evren]
  rw [show (uren ρ u).id = ρ u.id from rfl, contains_ren hρ]

theorem foldl_destroy_ren : ∀ (ms : List (N V σ)) (S S' : PSt V), SRel ρ S S' →
    SRel ρ (ms.foldl destroy S) ((ms.map (ren ρ)).foldl destroy S')
  | [], _, _, h => h
  | _ :: ms, _, _, h => foldl_destroy_ren ms _ _ (destroy_ren hρ h)

section up
variable [DecidableEq V]

omit hρ in
theorem takeKey_ren (k : Key V) : ∀ xs : List (Key V × N V σ), takeKey k (xs.map fun p => (p.1, ren ρ p.2)) =
    (takeKey k xs).map fun q => (ren ρ q.1, q.2.map fun p => (p.1, ren ρ p.2))
  | [] => rfl
  | (k', c) :: r => by
    simp only [List.map_cons, takeKey, takeKey_ren k r]
    split
    · rfl
    · cases takeKey k r <;> rfl

omit hρ in
theorem plan_ren : ∀ (ks : List (Key V × σ)) (xs : List (Key V × N V σ)),
    plan ks (xs.map fun p => (p.1, ren ρ p.2)) =
      ((plan ks xs).1.map fun p => (p.1, p.2.1, p.2.2.map (ren ρ)), (plan ks xs).2.map fun p => (p.1, ren ρ p.2))
  | [], _ => rfl
  | (k, s) :: ks, xs => by
    simp only [plan, takeKey_ren]
    cases takeKey k xs with
    | none => simp only [Option.map_none, plan_ren ks xs, List.map_cons]
    | some q => obtain ⟨c, r⟩ := q; simp only [Option.map_some, plan_ren ks r, List.map_cons]

omit [DecidableEq V] in
theorem upHost_ren {s : σ} {i : Nat} {h : Host} {ds : List (DSt σ)} {S S' : PSt V} (r : SRel ρ S S') :
    SRel ρ (upHost s i h ds S) (upHost s (ρ i) h ds S') := by
  have hu : ∀ l : List (DSt σ), l.filterMap (DSt.user (ρ i) h) = (l.filterMap (DSt.user i h)).map (uren ρ) := by
    intro l
    rw [List.map_filterMap]
    exact congrArg (List.filterMap · l) (funext fun d => ren_user ρ i h d)
  refine ⟨r.next, r.live, ?_, ?_⟩
  · simp only [upHost, upTears]
    rw [r.log, List.map_append, hu, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp, lren, evren]
    rw [show (uren ρ u).id = ρ u.id from rfl, r.live, contains_ren hρ]
  · simp only [upHost, upUsers]
    rw [r.created, List.map_append, hu]

theorem up_ren (t : T V σ) : ∀ (s : σ) (n : N V σ) (S S' : PSt V), SRel ρ S S' →
    (up t s (ren ρ n) S').1 = ren ρ (up t s n S).1 ∧ SRel ρ (up t s n S).2 (up t s (ren ρ n) S').2 := by
  induction t with
  | nil => intro s n S S' h; cases n <;> exact ⟨rfl, h⟩
  | seq a b iha ihb =>
    intro s n S S' h
    cases n <;> try exact ⟨rfl, h⟩
    obtain ⟨h1, h2⟩ := iha s _ S S' h
    obtain ⟨h3, h4⟩ := ihb s _ _ _ h2
    exact ⟨by simp only [ren, up, h1, h3], h4⟩
  | text f => intro s n S S' h; cases n <;> exact ⟨rfl, h⟩
  | el first ns tag data dirs c ih =>
    intro s n S S' h
    cases n <;> try exact ⟨rfl, h⟩
    rename_i f i ns' tag' d ds x
    cases f with
    | true =>
      obtain ⟨h1, h2⟩ := ih s x _ _ (upHost_ren hρ (s := s) (i := i) (h := .element) (ds := ds) h)
      exact ⟨by simp only [ren, up, ite_true, h1], h2⟩
    | false =>
      obtain ⟨h1, h2⟩ := ih s x _ _ h
      exact ⟨by simp only [ren, up, Bool.false_eq_true, ite_false, h1], upHost_ren hρ h2⟩
  | special t dirs =>
    intro s n S S' h
    cases n <;> try exact ⟨rfl, h⟩
    exact ⟨rfl, upHost_ren hρ h⟩
  | block sel body ih =>
    intro s n S S' h
    cases n <;> try exact ⟨rfl, h⟩
    rename_i x
    have e : ∀ (x : N V σ) (S : PSt V), up (.block sel body) s (.block x) S =
        let pl := plan (sel s) x.list
        let r1 := mapS (createStep body) pl.1 S
        let r3 := mapS (keepStep body) r1.1 ((pl.2.map (·.2)).foldl destroy r1.2)
        (.block (N.ofList r3.1), r3.2) := fun x S => by rw [up]; rfl
    show (up _ s (.block (ren ρ x)) S').1 = _ ∧ SRel ρ _ (up _ s (.block (ren ρ x)) S').2
    rw [e, e, ren_list, plan_ren]
    dsimp only
    obtain ⟨a1, a2⟩ := mapS_ren (f := createStep body) (f' := createStep body) (R := SRel ρ)
      (h := fun p : Key V × σ × Option (N V σ) => (p.1, p.2.1, p.2.2.map (ren ρ)))
      (g := fun p : Key V × σ × N V σ × Bool => (p.1, p.2.1, ren ρ p.2.2.1, p.2.2.2)) (fun a S S' r => by
        obtain ⟨k, s, c⟩ := a
        cases c with
        | some c => exact ⟨rfl, r⟩
        | none =>
          obtain ⟨g1, g2⟩ := mk_ren (body k) s S S' r
          refine ⟨by simp only [createStep, Option.map_none, g1], ?_⟩
          simp only [createStep, Option.map_none, g1]
          exact insert_ren g2) (plan (sel s) x.list).1 S S' h
    have a3 := foldl_destroy_ren hρ ((plan (sel s) x.list).2.map (·.2)) _ _ a2
    obtain ⟨b1, b2⟩ := mapS_ren (f := keepStep body) (f' := keepStep body) (R := SRel ρ)
      (h := fun p : Key V × σ × N V σ × Bool => (p.1, p.2.1, ren ρ p.2.2.1, p.2.2.2))
      (g := fun p => (p.1, ren ρ p.2)) (fun a S S' r => by
        obtain ⟨k, s, c, new⟩ := a
        cases new with
        | true => exact ⟨rfl, r⟩
        | false =>
          obtain ⟨g1, g2⟩ := ih k s c S S' r
          exact ⟨by simp only [keepStep, Bool.false_eq_true, ite_false, g1], by
            simpa only [keepStep, Bool.false_eq_true, ite_false] using g2⟩)
      (mapS (createStep body) (plan (sel s) x.list).1 S).1 _ _ a3
    rw [List.map_map] at b1 b2
    rw [a1, List.map_map]
    refine ⟨?_, b2⟩
    rw [ren, ren_ofList]
    exact congrArg (fun l => N.block (N.ofList l)) b1
  | comp props pre effs c ih =>
    intro s n S S' h
    cases n <;> try exact ⟨rfl, h⟩
    obtain ⟨h1, h2⟩ := ih (props s) _ S S' h
    exact ⟨by simp only [ren, up, h1], h2⟩

end up

/-! ## Pages -/

/-- `q` is the page `p` with other identities. -/
def PRel (ρ : Nat → Nat) (p q : Page V σ) : Prop := q.n = ren ρ p.n ∧ SRel ρ p.st q.st

theorem flush_ren {p q : Page V σ} (h : PRel ρ p q) : PRel ρ (flush p) (flush q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp only [flush, h1, ren_settle], h2.next, h2.live, ?_, rfl⟩
  simp only [flush]
  rw [h2.log, h2.created, List.map_append, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, callEntry, lren, evren]
  rw [show (uren ρ u).id = ρ u.id from rfl, h2.live, contains_ren hρ, h1, ren_find ρ hρ]

theorem set_ren [DecidableEq V] {t : T V σ} {s : σ} {p q : Page V σ} (h : PRel ρ p q) :
    PRel ρ (setPage t s p) (setPage t s q) := by
  obtain ⟨h1, h2⟩ := h
  refine flush_ren hρ ?_
  obtain ⟨g1, g2⟩ := up_ren hρ t s p.n _ _ h2
  unfold changedPage
  rw [h1]
  exact ⟨g1, g2⟩

theorem sets_ren [DecidableEq V] {t : T V σ} : ∀ (ss : List σ) {p q : Page V σ}, PRel ρ p q →
    PRel ρ (ss.foldl (fun p s => setPage t s p) p) (ss.foldl (fun p s => setPage t s p) q)
  | [], _, _, h => h
  | _ :: ss, _, _, h => sets_ren ss (set_ren hρ h)

theorem unmount_ren {p q : Page V σ} (h : PRel ρ p q) : PRel ρ (unmountPage p) (unmountPage q) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨rfl, by unfold unmountPage; rw [h1]; exact destroy_ren hρ h2⟩

end ren

/-! ## What hydration makes -/

/-- What the hydration of a part has done. -/
structure HySpec (n m : N V σ) (c c' : List HN) (S S' : PSt V) : Prop where
  shape : shape n = shape m
  els : hids c = els n ++ hids c'
  made : Mk (oth n) n.pres S S'

theorem shape_ofList (xs : List (Key V × N V σ)) :
    shape (N.ofList xs) = N.ofList (xs.map fun p => (p.1, shape p.2)) := ren_ofList _ xs

theorem between_some {α : Type} {c : List HN} {f : List HN → Res α V} {a : α} {c' : List HN} {S : PSt V}
    (h : between c f = some (a, c', S)) : ∃ r r', hids c = hids r ∧ hids r' = hids c' ∧ f r = some (a, r', S) := by
  unfold between at h
  split at h <;> try cases h
  rename_i m r
  split at h <;> try cases h
  cases hf : f r with
  | none => rw [hf] at h; cases h
  | some x =>
    obtain ⟨a', r1, S1⟩ := x
    rw [hf] at h
    simp only [Option.bind_some] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨r, _, by simp [hids, HN.ids], by simp [hids, HN.ids], hf⟩

theorem hy_spec (t : T V σ) : ∀ (s : σ) (c : List HN) (S : PSt V) {n : N V σ} {c' : List HN} {S' : PSt V},
    hy t s c S = some (n, c', S') → ∀ S0 : PSt V, HySpec n (mk t s S0).1 c c' S S' := by
  induction t with
  | nil => intro s c S n c' S' h S0; cases h; exact ⟨rfl, rfl, .refl _⟩
  | seq a b iha ihb =>
    intro s c S n c' S' h S0
    unfold hy at h
    cases ha : hy a s c S with
    | none => rw [ha] at h; cases h
    | some x =>
      obtain ⟨x1, x2, x3⟩ := x
      rw [ha] at h
      simp only [Option.bind_some] at h
      cases hb : hy b s x2 x3 with
      | none => rw [hb] at h; cases h
      | some y =>
        obtain ⟨y1, y2, y3⟩ := y
        rw [hb] at h; cases h
        have h1 := iha s c S ha S0
        have h2 := ihb s x2 x3 hb (mk a s S0).2
        exact ⟨by have a := h1.shape; have b := h2.shape; simp only [shape] at a b ⊢; simp only [mk, ren, a, b],
          by rw [h1.els, h2.els]; simp [els], h1.made.trans h2.made⟩
  | text f => intro s c S n c' S' h S0; cases h; exact ⟨rfl, rfl, .refl _⟩
  | el first ns tag data dirs c0 ih =>
    intro s c S n c' S' h S0
    unfold hy at h
    split at h <;> try cases h
    rename_i id ns' tag' ks r
    split at h <;> try cases h
    rename_i hm
    cases hc : hy c0 s ks S with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨x1, x2, x3⟩ := x
      rw [hc] at h
      simp only [Option.bind_some] at h
      split at h <;> cases h
      rename_i he
      have h1 := ih s ks S hc { S0 with next := S0.next + 1 }
      have he' : x2 = [] := List.isEmpty_iff.mp he
      subst he'
      exact ⟨by have a := h1.shape; simp only [shape] at a ⊢; simp only [mk, ren, a],
        by simp [hids, HN.ids, h1.els, els], h1.made⟩
  | special t dirs => intro s c S n c' S' h S0; cases h; exact ⟨rfl, rfl, Mk.new S⟩
  | block sel body ih =>
    intro s c S n c' S' h S0
    unfold hy at h
    cases hb : (between c fun r => hyItems (fun p r S => hy (body p.1) p.2 r S) (sel s) r S) with
    | none => rw [hb] at h; cases h
    | some x =>
      obtain ⟨x1, x2, x3⟩ := x
      rw [hb] at h; cases h
      obtain ⟨r, r', e1, e2, hf⟩ := between_some hb
      have key : ∀ (ks : List (Key V × σ)) (c : List HN) (S S0 : PSt V) {xs : List (Key V × N V σ)} {c' : List HN}
          {S' : PSt V}, hyItems (fun p r S => hy (body p.1) p.2 r S) ks c S = some (xs, c', S') →
          xs.map (fun p => (p.1, shape p.2)) = (mapS (mkStep body) ks S0).1.map (fun p => (p.1, shape p.2)) ∧
          hids c = els (N.ofList xs) ++ hids c' ∧ Mk (oth (N.ofList xs)) (N.ofList xs).pres S S' := by
        intro ks
        induction ks with
        | nil => intro c S S0 xs c' S' h; cases h; exact ⟨rfl, rfl, .refl _⟩
        | cons p ks ihk =>
          intro c S S0 xs c' S' h
          unfold hyItems at h
          split at h <;> try cases h
          split at h <;> try cases h
          rename_i m r hm
          cases ha : hy (body p.1) p.2 r S with
          | none => rw [ha] at h; cases h
          | some x =>
            obtain ⟨x1, x2, x3⟩ := x
            rw [ha] at h
            simp only [Option.bind_some] at h
            cases hb : hyItems (fun p r S => hy (body p.1) p.2 r S) ks x2 x3 with
            | none => rw [hb] at h; cases h
            | some y =>
              obtain ⟨y1, y2, y3⟩ := y
              rw [hb] at h; cases h
              have h1 := ih p.1 p.2 r S ha S0
              obtain ⟨g1, g2, g3⟩ := ihk x2 x3 (mk (body p.1) p.2 S0).2 hb
              refine ⟨by simp only [mapS, List.map_cons, g1, h1.shape]; rfl, ?_, h1.made.trans g3⟩
              simp only [hids, HN.ids, List.nil_append, h1.els, g2, N.ofList, els, List.append_assoc]
      obtain ⟨g1, g2, g3⟩ := key (sel s) r S S0 hf
      refine ⟨?_, by rw [e1, g2, e2]; rfl, g3⟩
      show N.block (shape (N.ofList x1)) = .block (shape (N.ofList (mapS (mkStep body) (sel s) S0).1))
      rw [shape_ofList, shape_ofList, g1]
  | comp props pre effs c0 ih =>
    intro s c S n c' S' h S0
    unfold hy at h
    cases hb : (between c fun r => hy c0 (props s) r { S with
      next := S.next + 1
      log := S.log ++ pre.map (fun l => ⟨.pre S.next l, false, none⟩) }) with
    | none => rw [hb] at h; cases h
    | some x =>
      obtain ⟨x1, x2, x3⟩ := x
      rw [hb] at h; cases h
      obtain ⟨r, r', e1, e2, hf⟩ := between_some hb
      have h1 := ih (props s) r _ hf { S0 with
        next := S0.next + 1, log := S0.log ++ pre.map (fun l => ⟨.pre S0.next l, false, none⟩) }
      exact ⟨by have a := h1.shape; simp only [shape] at a ⊢; simp only [mk, ren, a],
        by rw [e1, h1.els, e2]; rfl, (Mk.one S pre).trans h1.made⟩

/-- Every number that a mount takes from the counter is an identity. -/
theorem mk_full (t : T V σ) : ∀ (s : σ) (S : PSt V) (x : Nat), S.next ≤ x → x < (mk t s S).2.next →
    x ∈ (mk t s S).1.ids := by
  induction t with
  | nil => intro s S x h1 h2; exact absurd h2 (Nat.not_lt.mpr h1)
  | seq a b iha ihb =>
    intro s S x h1 h2
    refine List.mem_append.mpr ?_
    by_cases h : x < (mk a s S).2.next
    · exact .inl (iha s S x h1 h)
    · exact .inr (ihb s _ x (Nat.not_lt.mp h) h2)
  | text f => intro s S x h1 h2; exact absurd h2 (Nat.not_lt.mpr h1)
  | el first ns tag data dirs c ih =>
    intro s S x h1 h2
    by_cases h : x = S.next
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih s _ x (by show S.next + 1 ≤ x; omega) h2)
  | special t dirs =>
    intro s S x h1 h2
    have h2 : x < S.next + 1 := h2
    exact List.mem_singleton.mpr (by omega)
  | block sel body ih =>
    intro s S x h1 h2
    show x ∈ (N.ofList (mapS (mkStep body) (sel s) S).1).ids
    replace h2 : x < (mapS (mkStep body) (sel s) S).2.next := h2
    rw [ids_ofList]
    generalize sel s = ks at h2 ⊢
    induction ks generalizing S with
    | nil => exact absurd h2 (Nat.not_lt.mpr h1)
    | cons p ks ihk =>
      refine List.mem_append.mpr ?_
      by_cases h : x < (mk (body p.1) p.2 S).2.next
      · exact .inl (ih p.1 p.2 S x h1 h)
      · exact .inr (ihk _ (Nat.not_lt.mp h) h2)
  | comp props pre effs c ih =>
    intro s S x h1 h2
    by_cases h : x = S.next
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ _ x (by show S.next + 1 ≤ x; omega) h2)

/-! ## The identities that correspond -/

/-- A list without repetition of the numbers below `k` and another of the same length with numbers below `k'`: there is an
    injective function that maps the one to the other, and `k + i` to `k' + i`. -/
theorem exists_ren {l l' : List Nat} {k k' : Nat} (hl : l.Nodup) (hl' : l'.Nodup) (hlen : l.length = l'.length)
    (h1 : ∀ x, x < k ↔ x ∈ l) (h2 : ∀ x ∈ l', x < k') :
    ∃ ρ : Nat → Nat, (∀ a b, ρ a = ρ b → a = b) ∧ l.map ρ = l' ∧ ∀ i, ρ (k + i) = k' + i := by
  have hi : ∀ x, x < k → l.idxOf x < l'.length := fun x hx => hlen ▸ List.idxOf_lt_length_iff.mpr ((h1 x).mp hx)
  refine ⟨fun x => if x < k then l'[l.idxOf x]?.getD 0 else x - k + k', ?_, ?_, ?_⟩
  · intro a b h
    dsimp only at h
    have low : ∀ x, x < k → l'[l.idxOf x]?.getD 0 < k' := fun x hx => by
      rw [List.getElem?_eq_getElem (hi x hx)]; exact h2 _ (List.getElem_mem _)
    split at h <;> split at h
    · rename_i ha hb
      rw [List.getElem?_eq_getElem (hi a ha), List.getElem?_eq_getElem (hi b hb)] at h
      simp only [Option.getD_some] at h
      have h := congrArg l'.idxOf h
      rw [hl'.idxOf_getElem _ (hi a ha), hl'.idxOf_getElem _ (hi b hb)] at h
      have e1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((h1 a).mp ha))
      have e2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((h1 b).mp hb))
      rw [← e1, ← e2]; congr 1
    · rename_i ha hb; have := low a ha; omega
    · rename_i ha hb; have := low b hb; omega
    · omega
  · refine List.ext_getElem (by rw [List.length_map]; exact hlen) fun i a b => ?_
    have hi' : i < l.length := by rwa [List.length_map] at a
    rw [List.getElem_map, ite_eq_left ((h1 _).mpr (List.getElem_mem _)), hl.idxOf_getElem i hi',
      List.getElem?_eq_getElem b]; rfl
  · intro i
    dsimp only
    rw [ite_eq_right (by omega)]; omega

/-! ## use.hydrate and attach.hydrate -/

/-- The page before the flush. -/
theorem claimed {t : T V σ} {s : σ} {D : List HN} {next : Nat} (hD : (hids D).Nodup) (hn : ∀ x ∈ hids D, x < next)
    {q : Page V σ} (h : claimPage t s D next = some q) :
    ∃ ρ : Nat → Nat, (∀ a b, ρ a = ρ b → a = b) ∧ (els (builtPage t s).n).map ρ = hids D ∧
      PRel ρ (builtPage t s) q := by
  unfold claimPage at h
  cases hy1 : hy t s D ⟨next, [], [], []⟩ with
  | none => rw [hy1] at h; cases h
  | some x =>
    obtain ⟨n, c, T⟩ := x
    rw [hy1] at h
    simp only [Option.bind_some] at h
    split at h <;> cases h
    rename_i he
    have he : c = [] := List.isEmpty_iff.mp he
    subst he
    have sp := hy_spec t s D _ hy1 ⟨0, [], [], []⟩
    have m := mk_spec t s (⟨0, [], [], []⟩ : PSt V)
    have hels : hids D = els n := by rw [sp.els]; simp [hids]
    have hnd : n.ids.Nodup := by
      rw [(ids_perm n).nodup_iff]
      refine List.nodup_append.mpr ⟨hels ▸ hD, sp.made.nodup, fun a ha b hb e => ?_⟩
      have h1 := hn a (hels ▸ ha); have h2 : next ≤ b := (sp.made.range b hb).1; omega
    have hlt : ∀ x ∈ n.ids, x < T.next := by
      intro x hx
      have h3 : next ≤ T.next := sp.made.next
      rcases List.mem_append.mp ((ids_perm n).mem_iff.mp hx) with h | h
      · have := hn x (hels ▸ h); omega
      · exact (sp.made.range x h).2
    have hlen : (mk t s (⟨0, [], [], []⟩ : PSt V)).1.ids.length = n.ids.length := by
      have := congrArg (fun m => m.ids.length) sp.shape
      simpa [shape, ren_ids] using this.symm
    obtain ⟨ρ, h1, h2, h3⟩ := exists_ren m.nodup hnd hlen
      (fun x => ⟨mk_full t s _ x (Nat.zero_le _), fun h => (m.range x h).2⟩) hlt
    have hr := ren_of_shape ρ _ _ sp.shape h2
    refine ⟨ρ, h1, ?_, hr, ?_⟩
    · show (els (mk t s _).1).map ρ = _
      rw [← ren_els, ← hr, hels]
    · show SRel ρ (Pkg14ElementDirectives09.insert (mk t s _).1 (mk t s _).2) (Pkg14ElementDirectives09.insert n T)
      rw [hr]
      refine insert_ren ⟨h3, ?_, ?_, ?_⟩
      · rw [m.live, sp.made.live]; rfl
      · rw [m.log, sp.made.log, hr, ren_pres]
        simp only [List.nil_append, List.map_map]; rfl
      · rw [m.created, sp.made.created]; rfl

/-- **use.hydrate, attach.hydrate**: whenever hydration over the nodes `D` succeeds, there is a one-to-one map `ρ` of
    the identities such that the elements that a mount creates (`els`, in document order) are mapped to the elements that
    were in the document before hydration (`hids D`), one after the other, and such that after the hydration, after any
    changes `ss` of the state, and after the unmount, the page is that of a mount with `ρ x` in place of `x`:
    the same nodes, the same elements in the document, and the same log (`PRel`). So hydration runs the same `$effect.pre`
    callbacks, and calls the same actions and attachments in the same order with the same attributes and
    content, each with the existing element at the place of the created one, and their teardowns run as on the
    client. -/
theorem hydrated [DecidableEq V] {t : T V σ} {s : σ} {D : List HN} {next : Nat} (hD : (hids D).Nodup)
    (hn : ∀ x ∈ hids D, x < next) {q : Page V σ} (h : hydratePage t s D next = some q) :
    ∃ ρ : Nat → Nat, (∀ a b, ρ a = ρ b → a = b) ∧ (els (builtPage t s).n).map ρ = hids D ∧
      PRel ρ (mountPage t s) q ∧ ∀ ss, ∃ q', hydrateRun t s D next ss = some q' ∧ PRel ρ (Pkg14ElementDirectives09.run t s ss) q' ∧
        PRel ρ (unmountPage (Pkg14ElementDirectives09.run t s ss)) (unmountPage q') := by
  unfold hydratePage at h
  cases hc : claimPage t s D next with
  | none => rw [hc] at h; cases h
  | some q0 =>
    rw [hc] at h; cases h
    obtain ⟨ρ, h1, h2, h3⟩ := claimed hD hn hc
    have h4 := flush_ren h1 h3
    refine ⟨ρ, h1, h2, h4, fun ss => ⟨_, by unfold hydrateRun hydratePage; rw [hc]; rfl, ?_, ?_⟩⟩
    · exact sets_ren h1 ss h4
    · exact unmount_ren h1 (sets_ren h1 ss h4)

theorem user_el (n : N V σ) : ∀ u ∈ n.users, u.host = .element → u.id ∈ els n := by
  have dirs : ∀ (i : Nat) (h : Host) (ds : List (DSt σ)), ∀ u ∈ (dirsEff i h ds).runs, u.id = i ∧ u.host = h := by
    intro i h ds
    induction ds with
    | nil => intro u hu; cases hu
    | cons d ds ih =>
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · unfold DSt.eff DSt.user at hu
        cases hc : d.cur <;> rw [hc] at hu <;> split at hu <;> simp [Eff.runs] at hu <;> subst hu <;> exact ⟨rfl, rfl⟩
      · exact ih u hu
  have effs : ∀ (i : Nat) (due : Bool) (l : List String) (k : Nat), ∀ u ∈ (effsEff i due k l).runs, u.host = .component := by
    intro i due l
    induction l with
    | nil => intro k u hu; cases hu
    | cons a l ih =>
      intro k u hu
      rcases List.mem_append.mp hu with hu | hu
      · simp [Eff.runs] at hu; subst hu; rfl
      · exact ih _ u hu
  unfold N.users
  induction n with
  | nil => intro u hu; cases hu
  | seq a b iha ihb =>
    intro u hu hh
    exact (List.mem_append.mp hu).elim (fun h => List.mem_append_left _ (iha u h hh)) fun h => List.mem_append_right _ (ihb u h hh)
  | text s => intro u hu; cases hu
  | el f i ns t d ds c ih =>
    intro u hu hh
    have : u ∈ (dirsEff i .element ds).runs ∨ u ∈ c.eff.runs := by
      unfold N.eff at hu
      split at hu
      · exact List.mem_append.mp hu
      · exact (List.mem_append.mp hu).symm
    rcases this with h | h
    · rw [(dirs _ _ _ u h).1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih u h hh)
  | special i t ds => intro u hu hh; rw [(dirs _ _ _ u hu).2] at hh; cases hh
  | block x ih => intro u hu hh; exact ih u hu hh
  | item k c r ihc ihr =>
    intro u hu hh
    exact (List.mem_append.mp hu).elim (fun h => List.mem_append_left _ (ihc u h hh)) fun h => List.mem_append_right _ (ihr u h hh)
  | comp i p e d c ih =>
    intro u hu hh
    rcases List.mem_append.mp hu with h | h
    · exact ih u h hh
    · rw [effs _ _ _ _ u h] at hh; cases hh

/-- **The calls of the hydration** (use.hydrate, attach.hydrate): an action or attachment of an element that
    hydration calls is called with an element that was in the document before, and that is still there. -/
theorem hydrate_calls {t : T V σ} {s : σ} {D : List HN} {next : Nat} {q : Page V σ}
    (h : hydratePage t s D next = some q) : ∀ e ∈ q.st.log, ∀ u, e.ev = .call u → u.host = .element →
      u.id ∈ hids D ∧ e.live = true := by
  unfold hydratePage claimPage at h
  cases hy1 : hy t s D ⟨next, [], [], []⟩ with
  | none => rw [hy1] at h; cases h
  | some x =>
    obtain ⟨n, c, T⟩ := x
    rw [hy1] at h
    simp only [Option.bind_some] at h
    split at h <;> cases h
    have sp := hy_spec t s D _ hy1 ⟨0, [], [], []⟩
    intro e he u hu hh
    have he : e ∈ T.log ++ (T.created ++ n.users).map (callEntry ⟨n, Pkg14ElementDirectives09.insert n T⟩) := he
    rw [sp.made.log, sp.made.created] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ((List.mem_append.mp he).resolve_left (by intro h; cases h))
      cases hu
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      cases hu
      have hv := user_el n u ((List.mem_append.mp hv).resolve_left (by intro h; cases h)) hh
      refine ⟨by rw [sp.els]; exact List.mem_append_left _ hv, ?_⟩
      show (n.ids ++ T.live).contains u.id = true
      rw [List.contains_iff_mem]
      exact List.mem_append_left _ ((ids_perm n).mem_iff.mpr (List.mem_append_left _ hv))

/-! ## Hydration of the server output succeeds -/

/-- The scope `r` of the server and the scope `s` of the client show the same blocks (sec-hydration-mismatch
    otherwise). Texts and attributes may differ. -/
def Same : T V σ → σ → σ → Prop
  | .nil, _, _ => True
  | .seq a b, r, s => Same a r s ∧ Same b r s
  | .text _, _, _ => True
  | .el _ _ _ _ _ c, r, s => Same c r s
  | .special _ _, _, _ => True
  | .block sel body, r, s => Rel2 (fun p q => p.1 = q.1 ∧ Same (body p.1) p.2 q.2) (sel r) (sel s)
  | .comp props _ _ c, r, s => Same c (props r) (props s)

theorem same_refl (t : T V σ) : ∀ s, Same t s s := by
  induction t with
  | nil => intro s; trivial
  | seq a b iha ihb => intro s; exact ⟨iha s, ihb s⟩
  | text f => intro s; trivial
  | el f ns tag data dirs c ih => intro s; exact ih s
  | special t ds => intro s; trivial
  | block sel body ih =>
    intro s
    refine (rel2_refl (sel s)).imp fun a b _ h => ?_
    subst h; exact ⟨rfl, ih _ _⟩
  | comp props pre effs c ih => intro s; exact ih _

theorem label_append (k : Nat) : ∀ (a b : List (DNode Unit)) , label k (a ++ b) =
    ((label k a).1 ++ (label (label k a).2 b).1, (label (label k a).2 b).2)
  | [], b => by simp [label]
  | x :: a, b => by simp only [List.cons_append, label, label_append _ a b, List.append_assoc]

theorem label_join (k : Nat) : ∀ l : List (DNode Unit), label k (joinT l) = label k l
  | [] => rfl
  | x :: l => by
    have ih := fun k => label_join k l
    unfold joinT
    split
    · rename_i a b l' e
      have := ih k
      rw [e] at this
      simp only [label, labN, List.nil_append] at this ⊢
      exact this
    · simp only [label, ih]

theorem hy_srv (t : T V σ) : ∀ (r s : σ) (k : Nat) (rest : List HN) (S : PSt V), Same t r s →
    ∃ n S', hy t s ((label k (srv t r)).1 ++ rest) S = some (n, rest, S') := by
  induction t with
  | nil => intro r s k rest S _; exact ⟨_, _, rfl⟩
  | seq a b iha ihb =>
    intro r s k rest S h
    obtain ⟨n1, S1, h1⟩ := iha r s k ((label (label k (srv a r)).2 (srv b r)).1 ++ rest) S h.1
    obtain ⟨n2, S2, h2⟩ := ihb r s (label k (srv a r)).2 rest S1 h.2
    refine ⟨.seq n1 n2, S2, ?_⟩
    simp only [srv, label_append, hy, List.append_assoc]
    rw [h1]; simp only [Option.bind_some]
    rw [h2]; rfl
  | text f =>
    intro r s k rest S _
    refine ⟨.text (f s), S, ?_⟩
    simp only [srv]
    split <;> simp only [label, labN, List.nil_append] <;> rfl
  | el f ns tag data dirs c ih =>
    intro r s k rest S h
    obtain ⟨n1, S1, h1⟩ := ih r s (k + 1) [] S h
    refine ⟨.el f k ns tag (data s) (mkDirs s 0 dirs) n1, S1, ?_⟩
    rw [List.append_nil] at h1
    simp only [srv, label, labN, List.append_nil, List.cons_append, List.nil_append, hy, label_join, h1]
    simp
  | special t dirs => intro r s k rest S _; exact ⟨_, _, rfl⟩
  | block sel body ih =>
    intro r s k rest S h
    have key : ∀ (xs ys : List (Key V × σ)) (k : Nat) (rest : List HN) (S : PSt V),
        Rel2 (fun p q => p.1 = q.1 ∧ Same (body p.1) p.2 q.2) xs ys →
        ∃ ns S', hyItems (fun p r S => hy (body p.1) p.2 r S) ys
          ((label k (xs.flatMap fun p => .comment itemM :: srv (body p.1) p.2)).1 ++ rest) S = some (ns, rest, S') := by
      intro xs
      induction xs with
      | nil =>
        intro ys k rest S h
        cases ys with
        | nil => exact ⟨_, _, rfl⟩
        | cons => exact h.elim
      | cons p xs ihx =>
        intro ys k rest S h
        cases ys with
        | nil => exact h.elim
        | cons q ys =>
          obtain ⟨⟨e, h1⟩, h2⟩ := h
          obtain ⟨n1, S1, g1⟩ := ih p.1 p.2 q.2 k ((label (label k (srv (body p.1) p.2)).2
            (xs.flatMap fun p => .comment itemM :: srv (body p.1) p.2)).1 ++ rest) S h1
          obtain ⟨n2, S2, g2⟩ := ihx ys (label k (srv (body p.1) p.2)).2 rest S1 h2
          refine ⟨(q.1, n1) :: n2, S2, ?_⟩
          simp only [List.flatMap_cons, List.cons_append, label, labN, List.nil_append, label_append,
            List.append_assoc, hyItems, ite_true]
          rw [← e, g1]; simp only [Option.bind_some]
          rw [g2]; rfl
    obtain ⟨ns, S1, g⟩ := key (sel r) (sel s) k (.comment closeM :: rest) S h
    refine ⟨.block (N.ofList ns), S1, ?_⟩
    simp only [srv, List.cons_append, label, labN, List.nil_append, label_append, List.append_assoc, hy, between,
      ite_true]
    rw [g]; simp
  | comp props pre effs c ih =>
    intro r s k rest S h
    obtain ⟨n1, S1, g⟩ := ih (props r) (props s) k (.comment closeM :: rest) { S with
      next := S.next + 1
      log := S.log ++ pre.map (fun l => ⟨.pre S.next l, false, none⟩) } h
    refine ⟨.comp S.next pre effs true n1, S1, ?_⟩
    simp only [srv, List.cons_append, label, labN, List.nil_append, label_append, List.append_assoc, hy, between,
      ite_true]
    rw [g]; simp

mutual
/-- The identities of a document are the numbers from `k` on, in document order. -/
theorem labN_ids : ∀ (k : Nat) (x : DNode Unit), hids (labN k x).1 = List.range' k ((labN k x).2 - k) ∧ k ≤ (labN k x).2
  | k, .text _ => by simp [labN, hids]
  | k, .raw _ => by simp [labN, hids]
  | k, .comment _ => by simp [labN, hids, HN.ids]
  | k, .element ns n a l ks => by
    obtain ⟨h1, h2⟩ := label_ids (k + 1) ks
    simp only [labN, hids, HN.ids, List.append_nil, h1]
    refine ⟨?_, by omega⟩
    rw [show (label (k + 1) ks).2 - k = ((label (k + 1) ks).2 - (k + 1)) + 1 by omega, List.range'_succ]
theorem label_ids : ∀ (k : Nat) (l : List (DNode Unit)),
    hids (label k l).1 = List.range' k ((label k l).2 - k) ∧ k ≤ (label k l).2
  | k, [] => by simp [label, hids]
  | k, x :: l => by
    obtain ⟨h1, h2⟩ := labN_ids k x
    obtain ⟨h3, h4⟩ := label_ids (labN k x).2 l
    have ha : ∀ a b : List HN, hids (a ++ b) = hids a ++ hids b := by
      intro a b; induction a with
      | nil => rfl
      | cons x a ih => simp only [List.cons_append, hids, ih, List.append_assoc]
    simp only [label, ha, h1, h3]
    refine ⟨?_, by omega⟩
    have := List.range'_append_1 (s := k) (m := (labN k x).2 - k) (n := (label (labN k x).2 l).2 - (labN k x).2)
    rw [show k + ((labN k x).2 - k) = (labN k x).2 by omega] at this
    rw [this]; congr 1; omega
end

/-- **Hydration of the server output** (use.hydrate, attach.hydrate): the document for the HTML that the server renders in
    a scope `r` is hydrated in every scope `s` that shows the same blocks (`Same`; in particular `r` itself), and the
    page is as `hydrated` says, `docOf` numbering the elements of the document from 0 on. `wfList` is what the
    parsing model covers. -/
theorem hydrates [DecidableEq V] (t : T V σ) (r s : σ) (h : Same t r s)
    (hw : wfList (L := Unit) .html (serve t r) = true) :
    let D := docOf (serList (serve t r))
    ∃ q, hydratePage t s D.1 D.2 = some q ∧ hids D.1 = List.range D.2 ∧
      ∃ ρ : Nat → Nat, (∀ a b, ρ a = ρ b → a = b) ∧ (els (builtPage t s).n).map ρ = List.range D.2 ∧
        PRel ρ (mountPage t s) q ∧ ∀ ss, ∃ q', hydrateRun t s D.1 D.2 ss = some q' ∧ PRel ρ (Pkg14ElementDirectives09.run t s ss) q' ∧
          PRel ρ (unmountPage (Pkg14ElementDirectives09.run t s ss)) (unmountPage q') := by
  intro D
  have hD : D = label 0 (srv t r) := by
    show label 0 (parseHtml (serList (serve t r))) = _
    rw [parse_serialize _ hw]; exact label_join 0 _
  have hi : hids D.1 = List.range D.2 := by
    rw [hD, (label_ids 0 _).1, Nat.sub_zero, List.range_eq_range']
  obtain ⟨n, S', hy1⟩ := hy_srv t r s 0 [] ⟨D.2, [], [], []⟩ h
  rw [List.append_nil, ← hD] at hy1
  have hq : hydratePage t s D.1 D.2 = some (flush ⟨n, Pkg14ElementDirectives09.insert n S'⟩) := by
    unfold hydratePage claimPage; rw [hy1]; rfl
  refine ⟨_, hq, hi, ?_⟩
  have := hydrated (hi ▸ List.nodup_range) (fun x hx => List.mem_range.mp (hi ▸ hx)) hq
  rwa [hi] at this

end SvelteSSR.Pkg14ElementDirectives10.Hyd
