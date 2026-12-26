/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the invariant of the transition managers and of
  `inert`, and what PauseTransitions and ResumeTransitions do to TransitionsOf.
-/
import SvelteRender.Pkg13Transitions09Ids

namespace SvelteRender.Pkg13Transitions09

open MotionU (Val)

/-- The content of a construct is a list of units. -/
def chain : N → Bool
  | .nil => true
  | .unit _ _ _ _ n => chain n
  | _ => false

/-- Whether a manager has an outro that is not aborted, in content with the mode `c`: `none` for shown
    content, and `some d` for content of a unit that is being removed, where `d` says that it is directly
    in the unit. The outros are those of TransitionsOf the unit. -/
def expect (c : Option Bool) (m : Mgr) : Bool :=
  match c with
  | none => false
  | some d => sel d m && m.d.isOut

/-- The invariant of the managers and of the `inert` property. -/
def Ok (c : Option Bool) : N → Prop
  | .nil => True
  | .el _ r i ms a b =>
    (∀ m ∈ ms, m.outing = expect c m) ∧ i = (r.inert0 || ms.any Mgr.outing) ∧ Ok c a ∧ Ok c b
  | .slot s us n => chain us = true ∧ Ok (inner s.k c) us ∧ Ok c n
  | .unit _ _ st a n => Ok (modeOf c st) a ∧ Ok c n

@[simp] theorem tout_d (now : Nat) (m : Mgr) : (m.tout now).d = m.d := by unfold Mgr.tout; split <;> rfl

@[simp] theorem tin_d (now : Nat) (m : Mgr) : (m.tin now).d = m.d := rfl

theorem tout_outing (now : Nat) (m : Mgr) : (m.tout now).outing = (m.d.isOut || m.outing) := by
  unfold Mgr.tout; split <;> simp_all [Mgr.outing]

theorem tin_outing (now : Nat) (m : Mgr) : (m.tin now).outing = false := by
  unfold Mgr.tin; cases h : m.d.isIn <;> simp [Mgr.outing]

theorem sel_congr {m m' : Mgr} (h : m'.d = m.d) (d : Bool) : sel d m' = sel d m := by simp [sel, h]

theorem any_outing_none {ms : List Mgr} (h : ∀ m ∈ ms, m.outing = false) : ms.any Mgr.outing = false := by
  simpa using h

theorem ok_pause {now : Nat} {d : Bool} {t : N} (h : Ok none t) : Ok (some d) (pause now d t) := by
  induction t generalizing d with
  | nil => trivial
  | el e r i ms a b iha ihb =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have key : ∀ m ∈ ms, (if sel d m then m.tout now else m).outing = (sel d m && m.d.isOut) := by
      intro m hm
      have := h₁ m hm
      simp only [expect] at this
      split <;> simp_all [tout_outing]
    refine ⟨?_, ?_, iha h₃, ihb h₄⟩
    · intro m hm
      obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
      rw [key m₀ hm₀]
      simp only [expect]
      split <;> simp_all [sel]
    · rw [h₂, any_outing_none (fun m hm => h₁ m hm), List.any_map, Bool.or_false]
      congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor <;> rintro ⟨m, hm, h⟩ <;> refine ⟨m, hm, ?_⟩ <;> have := key m hm <;>
        simp_all [Function.comp]
  | slot s us nx iha ihb =>
    refine ⟨?_, iha h.2.1, ihb h.2.2⟩
    have := h.1
    clear h iha ihb
    induction us <;> simp_all [pause, chain]
  | unit u key st a nx iha ihb =>
    cases st with
    | on => exact ⟨by simpa [modeOf] using iha h.1, ihb h.2⟩
    | leaving g vw => exact ⟨by simpa [modeOf] using h.1, ihb h.2⟩

theorem ok_resume_el {now : Nat} {rs : Option Bool} {r : Rec} {i : Bool} {ms : List Mgr}
    (h₁ : ∀ m ∈ ms, m.outing = expect rs m) (h₂ : i = (r.inert0 || ms.any Mgr.outing)) :
    (∀ m ∈ msIn now rs ms, m.outing = false) ∧
      inertIn rs r i ms = (r.inert0 || (msIn now rs ms).any Mgr.outing) := by
  have hk : ∀ m ∈ msIn now rs ms, m.outing = false := by
    cases rs with
    | none => exact h₁
    | some d =>
      intro m hm
      obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
      split
      · exact tin_outing _ _
      · have := h₁ m₀ hm₀
        simp_all [expect]
  refine ⟨hk, ?_⟩
  rw [any_outing_none hk, Bool.or_false]
  cases rs with
  | none => rw [h₂, any_outing_none h₁]; simp [inertIn]
  | some d =>
    simp only [inertIn]
    split
    · rfl
    · rename_i hn
      rw [h₂, any_outing_none, Bool.or_false]
      intro m hm
      have := h₁ m hm
      simp_all [expect]

theorem chain_resume {now : Nat} {rs : Option Bool} {t : N} (h : chain t = true) :
    chain (resume now rs t) = true := by
  induction t <;> simp_all [resume, chain]

theorem ok_resume {now : Nat} {rs : Option Bool} {t : N} (h : Ok rs t) : Ok none (resume now rs t) := by
  induction t generalizing rs with
  | nil => trivial
  | el e r i ms a b iha ihb =>
    have := ok_resume_el (now := now) h.1 h.2.1
    exact ⟨this.1, this.2, iha h.2.2.1, ihb h.2.2.2⟩
  | slot s us nx iha ihb => exact ⟨chain_resume h.1, iha h.2.1, ihb h.2.2⟩
  | unit u key st a nx iha ihb =>
    cases st with
    | on => exact ⟨by simpa [modeOf] using iha h.1, ihb h.2⟩
    | leaving g vw => exact ⟨by simpa [modeOf] using h.1, ihb h.2⟩

theorem ok_append {c : Option Bool} {a b : N} (ha : Ok c a) (hb : Ok c b) : Ok c (append a b) := by
  induction a with
  | nil => exact hb
  | el e r i ms x y _ ih => exact ⟨ha.1, ha.2.1, ha.2.2.1, ih ha.2.2.2⟩
  | slot s us nx _ ih => exact ⟨ha.1, ha.2.1, ih ha.2.2⟩
  | unit u key st x nx _ ih => exact ⟨ha.1, ih ha.2⟩

theorem chain_append {a b : N} (ha : chain a = true) (hb : chain b = true) :
    chain (append a b) = true := by
  induction a <;> simp_all [append, chain]

theorem ok_sweep {c : Option Bool} {p : U → Bool} {lk : Env → Nat → Val} {t : N} (h : Ok c t) :
    Ok c (sweep p lk t).1 := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a nx _ ih =>
    simp only [sweep]
    split
    · exact ih h.2
    · exact ⟨h.1, ih h.2⟩

theorem chain_sweep {p : U → Bool} {lk : Env → Nat → Val} {t : N} (h : chain t = true) :
    chain (sweep p lk t).1 = true := by
  induction t with
  | nil | el | slot => exact h
  | unit u key st a nx _ ih => simp only [sweep]; split <;> exact ih h

theorem ok_keys {g : Val → Nat → Out} (h : ∀ key n, Ok none (g key n).t) (ks : List Val) (n : Nat) :
    Ok none (instKeys g ks n).t ∧ chain (instKeys g ks n).t = true := by
  induction ks generalizing n with
  | nil => exact ⟨trivial, rfl⟩
  | cons key ks ih => exact ⟨⟨h _ _, (ih _).1⟩, (ih _).2⟩

theorem ok_inst (cx : Cx) (ie : Bool) (P : T) (d : Bool) (path : List Nat) (n : Nat) :
    Ok none (inst cx ie P d path n).t := by
  induction P generalizing d path n with
  | nil => trivial
  | el id dirs i0 td kids next iha ihb =>
    have h : ∀ m ∈ dirs.map (newMgr cx.now ie d), m.outing = false := by
      intro m hm
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm
      simp only [newMgr, Mgr.outing]
      split
      · rfl
      · rename_i heq
        split at heq <;> simp at heq
        all_goals (obtain ⟨_, rfl⟩ := heq; rfl)
    exact ⟨h, by rw [any_outing_none h, Bool.or_false], iha _ _ _, ihb _ _ _⟩
  | slot k v body next iha ihb =>
    have := ok_keys (fun key n => iha key (d && !k.scoping) (ext k path key) n)
      (k.wants (valOf cx.env v)) (n + 1)
    exact ⟨this.2, this.1, ihb _ _ _⟩

theorem ok_fill (cx : Cx) (s : Sd) (us : N) {X : Out} (h : Ok none X.t) (hc : chain X.t = true) :
    Ok none (fill cx s us X).t ∧ chain (fill cx s us X).t = true := by
  have := ok_keys (fun key n => ok_inst cx (!replaces s.k (valOf cx.env s.v) us) (s.body key) true
    (ext s.k s.path key) n) (missing s.k (valOf cx.env s.v) us) X.n
  exact ⟨ok_append (ok_sweep h) this.1, chain_append (chain_sweep hc) this.2⟩

theorem chain_upd {cx : Cx} {rs : Option Bool} {q : Kind × Val} {n : Nat} {t : N} (h : chain t = true) :
    chain (upd cx rs q n t).t = true := by
  induction t generalizing n with
  | nil => rfl
  | el => simp [chain] at h
  | slot => simp [chain] at h
  | unit u key st a nx _ ih =>
    simp only [chain] at h
    simp only [upd]
    split
    · exact ih h
    · split
      · exact ih h
      · split <;> exact ih h

theorem ok_upd (cx : Cx) {rs : Option Bool} (q : Kind × Val) (n : Nat) {t : N} (h : Ok rs t) :
    Ok none (upd cx rs q n t).t := by
  induction t generalizing rs q n with
  | nil => trivial
  | el e r i ms a b iha ihb =>
    have := ok_resume_el (now := cx.now) h.1 h.2.1
    exact ⟨this.1, this.2, iha _ _ h.2.2.1, ihb _ _ h.2.2.2⟩
  | slot s us nx iha ihb =>
    have := ok_fill cx s us (iha (s.k, valOf cx.env s.v) n h.2.1) (chain_upd h.1)
    exact ⟨this.2, this.1, ihb _ _ h.2.2⟩
  | unit u key st a nx iha ihb =>
    simp only [upd]
    split
    · exact ⟨iha _ _ h.1, ihb _ _ h.2⟩
    · split
      · exact ⟨h.1, ihb _ _ h.2⟩
      · split
        · exact ihb _ _ h.2
        · exact ⟨ok_pause (ok_resume h.1), ihb _ _ h.2⟩

theorem ok_settle {env : Env} {now : Nat} {c : Option Bool} {t : N} (h : Ok c t) :
    Ok c (settle env now t).1 ∧ (chain t = true → chain (settle env now t).1 = true) := by
  induction t generalizing c with
  | nil => exact ⟨trivial, id⟩
  | el e r i ms a b iha ihb => exact ⟨⟨h.1, h.2.1, (iha h.2.2.1).1, (ihb h.2.2.2).1⟩, by simp [chain]⟩
  | slot s us nx iha ihb =>
    have := iha h.2.1
    exact ⟨⟨chain_sweep (this.2 h.1), ok_sweep this.1, (ihb h.2.2).1⟩, by simp [chain]⟩
  | unit u key st a nx iha ihb => exact ⟨⟨(iha h.1).1, (ihb h.2).1⟩, fun hc => (ihb h.2).2 hc⟩

/-- The invariant holds in every reachable state. -/
theorem Reach.ok {P : T} {W : World} (h : Reach P W) : Ok none W.tree :=
  h.ind (motive := fun W => Ok none W.tree) (fun _ _ => ok_inst _ _ _ _ _ _) (fun W o _ ih => by
    cases o with
    | flush ws => exact ok_upd _ _ _ ih
    | frame dt => exact (ok_settle ih).1)

/-! ## TransitionsOf after PauseTransitions and ResumeTransitions -/

/-- The managers of TransitionsOf with their directives only. -/
def dirsOf (d : Bool) (t : N) : List (Nat × Nat × Dir) := (tOf d t).map (fun x => (x.1, x.2.1, x.2.2.d))

theorem mOf_map {g : Mgr → Mgr} (hg : ∀ m, (g m).d = m.d) (d : Bool) (e : Nat) (ms : List Mgr) :
    mOf d e (ms.map g) = (mOf d e ms).map (fun x => (x.1, x.2.1, g x.2.2)) := by
  unfold mOf
  rw [List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact sel_congr (hg x.1) d

theorem mOf_sel {d : Bool} {e : Nat} {ms : List Mgr} {x : Nat × Nat × Mgr} (h : x ∈ mOf d e ms) :
    sel d x.2.2 = true := by
  unfold mOf at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact (List.mem_filter.1 hy).2

theorem dirsOf_pause (now : Nat) (d d' : Bool) (t : N) : dirsOf d (pause now d' t) = dirsOf d t := by
  unfold dirsOf
  induction t generalizing d d' with
  | nil => rfl
  | el e r i ms a b iha ihb =>
    simp only [pause, tOf, List.map_append, iha, ihb]
    rw [mOf_map (by intro m; split <;> simp), List.map_map]
    congr 2
    funext x; simp only [Function.comp]; split <;> simp
  | slot s us nx iha ihb => simp only [pause, tOf, List.map_append, iha, ihb]
  | unit u key st a nx iha ihb => cases st <;> simp [pause, tOf, iha, ihb]

theorem dirsOf_resume (now : Nat) (d : Bool) (rs : Option Bool) (t : N) :
    dirsOf d (resume now rs t) = dirsOf d t := by
  unfold dirsOf
  induction t generalizing d rs with
  | nil => rfl
  | el e r i ms a b iha ihb =>
    simp only [resume, tOf, List.map_append, iha, ihb]
    cases rs with
    | none => rfl
    | some d' =>
      simp only [msIn]
      rw [mOf_map (by intro m; split <;> simp), List.map_map]
      congr 2
      funext x; simp only [Function.comp]; split <;> simp
  | slot s us nx iha ihb => simp only [resume, tOf, List.map_append, iha, ihb]
  | unit u key st a nx iha ihb => cases st <;> simp [resume, tOf, iha, ihb]

/-- PauseTransitions performs TransitionOut for each manager of TransitionsOf the unit. -/
theorem tOf_pause (now : Nat) (d : Bool) (t : N) :
    tOf d (pause now d t) = (tOf d t).map (fun x => (x.1, x.2.1, x.2.2.tout now)) := by
  induction t generalizing d with
  | nil => rfl
  | el e r i ms a b iha ihb =>
    simp only [pause, tOf, List.map_append, iha, ihb]
    rw [mOf_map (by intro m; split <;> simp)]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [mOf_sel hx]
  | slot s us nx iha ihb => simp only [pause, tOf, List.map_append, iha, ihb]
  | unit u key st a nx iha ihb => cases st <;> simp [pause, tOf, iha, ihb]

theorem tOf_sweep {p : U → Bool} {lk : Env → Nat → Val} (hp : ∀ x, x.st = .on → p x = false)
    (d : Bool) (t : N) : tOf d (sweep p lk t).1 = tOf d t := by
  induction t with
  | nil | el | slot => rfl
  | unit u key st a nx _ ih =>
    simp only [sweep]
    split
    · rename_i h
      cases st with
      | on => rw [hp _ rfl] at h; cases h
      | leaving => simp [tOf, ih]
    · simp only [tOf, ih]

theorem ready_on {now : Nat} {us : N} {x : U} (h : x.st = .on) : ready now us x = false := by
  simp [ready, h]

theorem tOf_settle (env : Env) (now : Nat) (d : Bool) (t : N) : tOf d (settle env now t).1 = tOf d t := by
  induction t generalizing d with
  | nil => rfl
  | el e r i ms a b iha ihb => simp only [settle, tOf, iha, ihb]
  | slot s us nx iha ihb => simp only [settle, tOf, tOf_sweep (fun _ => ready_on), iha, ihb]
  | unit u key st a nx iha ihb => simp only [settle, tOf, iha, ihb]

theorem done_settle (env : Env) (now now' : Nat) (t : N) : done now' (settle env now t).1 = done now' t := by
  simp only [done, tOf_settle]

/-! ## The declarative form of TransitionsOf -/

/-- The element `e` with the manager `m` of its directive `i` is in the content, outside the units that
    are being removed; `d` says that no scoping block encloses it (it is directly in the unit,
    sec-transition-scopes). -/
inductive InOn : N → Bool → Nat → Nat → Mgr → Prop where
  | here {e r i ms a b j m} : (m, j) ∈ ms.zipIdx → InOn (.el e r i ms a b) true e j m
  | kids {e r i ms a b d e' j m} : InOn a d e' j m → InOn (.el e r i ms a b) d e' j m
  | elNext {e r i ms a b d e' j m} : InOn b d e' j m → InOn (.el e r i ms a b) d e' j m
  | inside {s us n d d' e' j m} : InOn us d e' j m → d' = (d && !s.k.scoping) →
      InOn (.slot s us n) d' e' j m
  | slotNext {s us n d e' j m} : InOn n d e' j m → InOn (.slot s us n) d e' j m
  | unit {u key a n d e' j m} : InOn a d e' j m → InOn (.unit u key .on a n) d e' j m
  | unitNext {u key st a n d e' j m} : InOn n d e' j m → InOn (.unit u key st a n) d e' j m

/-- TransitionsOf (sec-transitionsof) has exactly the managers of the elements in the content that are
    global or whose element is directly in it, without the content that is already being removed. -/
theorem mem_tOf {c : Bool} {t : N} {e j : Nat} {m : Mgr} :
    (e, j, m) ∈ tOf c t ↔ ∃ d, InOn t d e j m ∧ (m.d.global = true ∨ (d && c) = true) := by
  constructor
  · intro h
    induction t generalizing c with
    | nil => simp [tOf] at h
    | el e' r i ms a b iha ihb =>
      simp only [tOf, List.mem_append] at h
      rcases h with h | h | h
      · simp only [mOf, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
        obtain ⟨⟨m', j'⟩, ⟨h₁, h₂⟩, rfl, rfl, rfl⟩ := h
        exact ⟨true, .here h₁, by simpa [sel] using h₂⟩
      · obtain ⟨d, h₁, h₂⟩ := iha h; exact ⟨d, .kids h₁, h₂⟩
      · obtain ⟨d, h₁, h₂⟩ := ihb h; exact ⟨d, .elNext h₁, h₂⟩
    | slot s us n iha ihb =>
      simp only [tOf, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨d, h₁, h₂⟩ := iha h
        refine ⟨_, .inside h₁ rfl, h₂.imp id (fun h => ?_)⟩
        revert h; cases d <;> cases c <;> cases s.k.scoping <;> simp
      · obtain ⟨d, h₁, h₂⟩ := ihb h; exact ⟨d, .slotNext h₁, h₂⟩
    | unit u key st a n iha ihb =>
      simp only [tOf, List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i hs; subst hs
          obtain ⟨d, h₁, h₂⟩ := iha h; exact ⟨d, .unit h₁, h₂⟩
        · simp at h
      · obtain ⟨d, h₁, h₂⟩ := ihb h; exact ⟨d, .unitNext h₁, h₂⟩
  · rintro ⟨d, h, hs⟩
    induction h generalizing c with
    | here h => 
      simp only [tOf, mOf, List.mem_append, List.mem_map, List.mem_filter]
      exact .inl ⟨_, ⟨h, by simpa [sel] using hs⟩, rfl⟩
    | kids _ ih => simp only [tOf, List.mem_append]; exact .inr (.inl (ih hs))
    | elNext _ ih => simp only [tOf, List.mem_append]; exact .inr (.inr (ih hs))
    | @inside s us n d d' e' j m _ hd ih =>
      subst hd
      simp only [tOf, List.mem_append]
      refine .inl (ih (hs.imp id (fun h => ?_)))
      revert h; cases d <;> cases c <;> cases s.k.scoping <;> simp
    | slotNext _ ih => simp only [tOf, List.mem_append]; exact .inr (ih hs)
    | unit _ ih => simp only [tOf, List.mem_append]; exact .inl (by simpa using ih hs)
    | unitNext _ ih => simp only [tOf, List.mem_append]; exact .inr (ih hs)

theorem mem_tOf_true {t : N} {e j : Nat} {m : Mgr} :
    (e, j, m) ∈ tOf true t ↔ ∃ d, InOn t d e j m ∧ (m.d.global = true ∨ d = true) := by
  simp [mem_tOf]

theorem InOn.mem_els {t : N} {d : Bool} {e j : Nat} {m : Mgr} (h : InOn t d e j m) : e ∈ els t := by
  induction h <;> simp_all [els]

theorem els_sub_ids {t : N} {e : Nat} (h : e ∈ els t) : e ∈ ids t := by
  induction t with
  | nil => simp [els] at h
  | el _ _ _ _ _ _ iha ihb =>
    simp only [els, ids, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp id (Or.imp iha ihb)
  | slot _ _ _ iha ihb =>
    simp only [els, ids, List.mem_cons, List.mem_append] at h ⊢
    exact .inr (h.imp iha ihb)
  | unit _ _ _ _ _ iha ihb =>
    simp only [els, ids, List.mem_cons, List.mem_append] at h ⊢
    exact .inr (h.imp iha ihb)

theorem InOn.mem_ids {t : N} {d : Bool} {e j : Nat} {m : Mgr} (h : InOn t d e j m) : e ∈ ids t :=
  els_sub_ids h.mem_els

/-- An element is at one place, and has one manager for each directive. -/
theorem InOn.unique {t : N} (hd : (ids t).Nodup) {d d' : Bool} {e j : Nat} {m m' : Mgr}
    (h : InOn t d e j m) (h' : InOn t d' e j m') : d = d' ∧ m = m' := by
  induction h generalizing d' with
  | here h₁ =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or] at hd
    cases h' with
    | here h₂ =>
      have a := List.mem_zipIdx' h₁
      have b := List.mem_zipIdx' h₂
      exact ⟨rfl, a.2.trans b.2.symm⟩
    | kids h₂ => exact absurd h₂.mem_ids hd.1.1
    | elNext h₂ => exact absurd h₂.mem_ids hd.1.2
  | kids h ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | here h₂ => exact absurd h.mem_ids hd.1.1
    | kids h₂ => exact ih hd.2.1 h₂
    | elNext h₂ => exact absurd rfl (hd.2.2.2 _ h.mem_ids _ h₂.mem_ids)
  | elNext h ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | here h₂ => exact absurd h.mem_ids hd.1.2
    | kids h₂ => exact absurd rfl (hd.2.2.2 _ h₂.mem_ids _ h.mem_ids)
    | elNext h₂ => exact ih hd.2.2.1 h₂
  | inside h e ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | inside h₂ e₂ => obtain ⟨rfl, rfl⟩ := ih hd.2.1 h₂; exact ⟨e.trans e₂.symm, rfl⟩
    | slotNext h₂ => exact absurd rfl (hd.2.2.2 _ h.mem_ids _ h₂.mem_ids)
  | slotNext h ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | inside h₂ e₂ => exact absurd rfl (hd.2.2.2 _ h₂.mem_ids _ h.mem_ids)
    | slotNext h₂ => exact ih hd.2.2.1 h₂
  | unit h ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | unit h₂ => exact ih hd.2.1 h₂
    | unitNext h₂ => exact absurd rfl (hd.2.2.2 _ h.mem_ids _ h₂.mem_ids)
  | unitNext h ih =>
    simp only [ids, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    cases h' with
    | unit h₂ => exact absurd rfl (hd.2.2.2 _ h₂.mem_ids _ h.mem_ids)
    | unitNext h₂ => exact ih hd.2.2.1 h₂

end SvelteRender.Pkg13Transitions09
