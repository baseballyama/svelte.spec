/-
  Annex D.6 (SvelteRender), package 15-components-07: what the execution never changes, and what a step
  creates (`grow_step`, `grow_later`). A reaction keeps the component context that was current in the step
  that created it (sec-createeffect), and a component context keeps its [[Parent]], its mode and the effect
  in which the instance was created.
-/
import SvelteRender.Pkg15Components07Steps

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-- The context records stay, with their `context` option and [[Parent]]. -/
def RecExt (recs recs' : List Rec) : Prop :=
  ∀ (i : Nat) (r : Rec), recs[i]? = some r → ∃ r', recs'[i]? = some r' ∧ r'.given = r.given ∧ r'.parent = r.parent

/-- The elements of a list stay at their places. -/
def Pre {α : Type} (l l' : List α) : Prop := ∀ (i : Nat) (a : α), l[i]? = some a → l'[i]? = some a

theorem recExt_refl (recs : List Rec) : RecExt recs recs := fun _ r h => ⟨r, h, rfl, rfl⟩

theorem recExt_of {recs recs' : List Rec} (h : ∀ i : Nat, (recs'[i]?.map fun r : Rec => (r.given, r.parent)) =
    recs[i]?.map fun r : Rec => (r.given, r.parent)) : RecExt recs recs' := by
  intro i r hr
  have := h i
  rw [hr] at this
  obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp this
  exact ⟨r', h1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩

theorem recExt_append (recs l : List Rec) : RecExt recs (recs ++ l) := by
  intro i r h
  exact ⟨r, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, rfl, rfl⟩

theorem pre_refl {α : Type} (l : List α) : Pre l l := fun _ _ h => h

theorem pre_append {α : Type} (l l' : List α) : Pre l (l ++ l') := by
  intro i r h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- What holds between a state and a later one. -/
structure Grow (s t : St) : Prop where
  rs : Ext s.rs t.rs
  recs : RecExt s.x.recs t.x.recs
  runes : Pre s.runes t.runes
  home : Pre s.home t.home
  inited : ∀ i : Nat, s.inited[i]? = some true → t.inited[i]? = some true

theorem grow_refl (s : St) : Grow s s := ⟨ext_refl _, recExt_refl _, pre_refl _, pre_refl _, fun _ h => h⟩

theorem grow_trans {a b c : St} (h : Grow a b) (h' : Grow b c) : Grow a c :=
  ⟨ext_trans h.rs h'.rs,
    fun i r hr => by
      obtain ⟨r', h1, h2, h3⟩ := h.recs i r hr
      obtain ⟨r'', h4, h5, h6⟩ := h'.recs i r' h1
      exact ⟨r'', h4, h5.trans h2, h6.trans h3⟩,
    fun i a h1 => h'.runes i a (h.runes i a h1), fun i a h1 => h'.home i a (h.home i a h1),
    fun i h1 => h'.inited i (h.inited i h1)⟩

/-- The reactions of `rs'` after those of `rs` have the component context `c`. -/
def News (rs rs' : List Reac) (c : Option Nat) : Prop :=
  ∀ (r : Nat) (R : Reac), rs'[r]? = some R → rs.length ≤ r → R.ctx = c

theorem news_len {rs rs' : List Reac} (h : rs'.length = rs.length) (c : Option Nat) : News rs rs' c := by
  intro r R hr hl
  have := (List.getElem?_eq_some_iff.mp hr).1
  omega

theorem news_append {rs rs' l : List Reac} {c : Option Nat} (hr : rs'.length = rs.length) (hl : ∀ R ∈ l, R.ctx = c) :
    News rs (rs' ++ l) c := by
  intro r R h h1
  rw [List.getElem?_append_right (by omega)] at h
  exact hl R (List.mem_of_getElem? h)

theorem addDep_len (s : St) (d : Dep) : (addDep s d).rs.length = s.rs.length := by
  unfold addDep; split <;> simp

/-- A step: what stays, and the context of the reactions that it creates (sec-createeffect). -/
structure Made (s t : St) : Prop where
  grow : Grow s t
  news : News s.rs t.rs s.x.cur

theorem made_same {s t : St} (hr : t.rs = s.rs) (hx : RecExt s.x.recs t.x.recs) (h1 : t.runes = s.runes)
    (h2 : t.home = s.home) (h3 : t.inited = s.inited) : Made s t :=
  ⟨⟨by rw [hr]; exact ext_refl _, hx, by rw [h1]; exact pre_refl _, by rw [h2]; exact pre_refl _,
    by rw [h3]; exact fun _ h => h⟩, news_len (by rw [hr]) _⟩

theorem made_rs {s t : St} (hr : Ext s.rs t.rs) (hn : News s.rs t.rs s.x.cur) (hx : t.x.recs = s.x.recs)
    (h1 : t.runes = s.runes) (h2 : t.home = s.home) (h3 : t.inited = s.inited) : Made s t :=
  ⟨⟨hr, by rw [hx]; exact recExt_refl _, by rw [h1]; exact pre_refl _, by rw [h2]; exact pre_refl _,
    by rw [h3]; exact fun _ h => h⟩, hn⟩

theorem userEffect_made (s : St) (k : Kind) (fn : List Clo) (tr : Bool) : Made s (userEffect s k fn tr) := by
  have hn : Made s { create s k fn tr with dirty := true } :=
    made_rs (ext_append _ _) (news_append rfl (by simp)) rfl rfl rfl rfl
  unfold userEffect
  split
  · exact made_same rfl (recExt_refl _) rfl rfl rfl
  · split
    · exact hn
    · exact made_same rfl (recExt_refl _) rfl rfl rfl
  · exact hn

theorem lifecycle_made (cfg : Cfg) (s : St) (h : Hook) (fn : Clo) : Made s (lifecycle cfg s h fn).1 := by
  have hs : Made s s := made_same rfl (recExt_refl _) rfl rfl rfl
  unfold lifecycle
  split
  · exact hs
  · split
    · exact hs
    · split
      · split
        · exact hs
        · exact userEffect_made s _ _ _
      · exact made_same rfl (recExt_refl _) rfl rfl rfl

theorem made_exec (cfg : Cfg) {s : St} (h : Inv s) (a : Stmt) (e : Env) (t : List Instr) :
    Made s (exec cfg s e t a) := by
  have hsame : ∀ (code : List Instr) (l : List (Nat × Out)), Made s { s with code := code, log := l } :=
    fun _ _ => made_same rfl (recExt_refl _) rfl rfl rfl
  have hnew : ∀ (k : Kind) (fn : List Clo) (tr : Bool), News s.rs (create s k fn tr).rs s.x.cur :=
    fun k fn tr => news_append rfl (by simp)
  cases a with
  | read l q => exact made_same rfl (recExt_of (query_moves h.core.maps h.lt q).gp) rfl rfl rfl
  | set l k v => exact made_same rfl (recExt_of (set_moves cfg h.core.maps h.lt k.val v.val).gp) rfl rfl rfl
  | hook l k fn =>
    have m := lifecycle_made cfg s k ⟨fn, e⟩
    exact ⟨⟨m.grow.rs, m.grow.recs, m.grow.runes, m.grow.home, m.grow.inited⟩, m.news⟩
  | say l => exact hsame _ _
  | state i =>
    simp only [exec]; rw [addDep_rs]
    exact made_rs (addDep_fixed _ _) (news_len (addDep_len _ _) _) rfl rfl rfl rfl
  | inc i => exact made_same rfl (recExt_refl _) rfl rfl rfl
  | derived d fn => exact made_rs (ext_append _ _) (hnew _ _ _) rfl rfl rfl rfl
  | use d => simp only [exec]; split <;> exact hsame _ _
  | effect k fn =>
    simp only [exec]
    split
    · exact hsame _ _
    · split
      · have m := userEffect_made s (.eff k) [⟨fn, e⟩] true
        exact ⟨⟨m.grow.rs, m.grow.recs, m.grow.runes, m.grow.home, m.grow.inited⟩, m.news⟩
      · split <;> exact made_rs (ext_append _ _) (hnew _ _ _) rfl rfl rfl rfl
  | guard i odd body =>
    simp only [exec]
    split
    · exact hsame _ _
    · split
      · exact hsame _ _
      · have hx := addDep_fixed s (.state i (s.states.getD i 0))
        have hl := addDep_len s (.state i (s.states.getD i 0))
        rw [addDep_rs]
        split
        · exact made_rs (ext_trans hx (ext_append _ _)) (news_append hl (by simp)) rfl rfl rfl rfl
        · exact made_rs hx (news_len hl _) rfl rfl rfl rfl
        · exact made_rs hx (news_len hl _) rfl rfl rfl rfl
  | teardown fn =>
    simp only [exec]
    split
    · exact hsame _ _
    · exact made_rs (ext_modify _ _ _ fun R => rfl) (news_len (by simp) _) rfl rfl rfl rfl
  | call fn => exact hsame _ _
  | handler fn => exact made_same rfl (recExt_refl _) rfl rfl rfl
  | await => exact hsame _ _
  | comp runes script template children =>
    exact ⟨⟨ext_refl _, recExt_append _ _, pre_append _ _, pre_append _ _, fun i h => pre_append _ _ i true h⟩, news_len rfl _⟩
  | render => simp only [exec]; split <;> exact hsame _ _
  | mount opt runes script template =>
    simp only [exec]
    split
    · exact hsame _ _
    · exact ⟨⟨ext_append _ _, recExt_append _ _, pre_append _ _, pre_append _ _, fun i h => pre_append _ _ i true h⟩, hnew _ _ _⟩

theorem set_true {ini : List Bool} (c : Nat) : ∀ i : Nat, ini[i]? = some true → (ini.set c true)[i]? = some true := by
  intro i h
  by_cases e : c = i
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]
  · rw [List.getElem?_set_ne e]; exact h

theorem made_step (cfg : Cfg) {s : St} (h : Inv s) : Made s (step cfg s) := by
  have hrs : ∀ {t : St} (r : Nat) (f : Reac → Reac), (∀ R, (f R).fixed = R.fixed) → t.rs = s.rs.modify r f →
      t.x.recs = s.x.recs → t.runes = s.runes → t.home = s.home → t.inited = s.inited → Made s t := by
    intro t r f hf h1 h2 h3 h4 h5
    exact made_rs (by rw [h1]; exact ext_modify _ _ _ hf) (news_len (by rw [h1]; simp) _) h2 h3 h4 h5
  have hsame : ∀ {t : St}, t.rs = s.rs → t.x.recs = s.x.recs → t.runes = s.runes → t.home = s.home →
      t.inited = s.inited → Made s t := fun h1 h2 h3 h4 h5 => made_same h1 (by rw [h2]; exact recExt_refl _) h3 h4 h5
  cases hs : s.code with
  | nil => simp only [step, hs]; exact hsame rfl rfl rfl rfl rfl
  | cons i t =>
    cases i with
    | stmt a e => simp only [step, hs]; exact made_exec cfg h a e t
    | script as e c => simp only [step, hs]; split <;> exact hsame rfl rfl rfl rfl rfl
    | legacyInit c =>
      simp only [step, hs, legacyInit]
      split
      · exact hsame rfl rfl rfl rfl rfl
      · exact made_rs (ext_append _ _) (news_append rfl (by simp)) rfl rfl rfl rfl
    | endInit c p q =>
      simp only [step, hs]
      refine ⟨⟨ext_append _ _, recExt_refl _, pre_refl _, pre_refl _, set_true c⟩, news_append rfl ?_⟩
      intro R hR
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hR
      rfl
    | endMount c p q f =>
      simp only [step, hs]
      exact ⟨⟨ext_refl _, recExt_refl _, pre_refl _, pre_refl _, set_true c⟩, news_len rfl _⟩
    | endRun r p q f => simp only [step, hs]; exact hrs r (fun R => { R with ver := R.ver + 1 }) (fun R => rfl) rfl rfl rfl rfl rfl
    | endBranch | endTears | resume | endResume | passR | passU =>
      simp only [step, hs]; exact hsame rfl rfl rfl rfl rfl
    | refresh r =>
      simp only [step, hs]
      split
      · exact hsame rfl rfl rfl rfl rfl
      · split
        · exact hsame rfl rfl rfl rfl rfl
        · split <;> exact hsame rfl rfl rfl rfl rfl
    | scan r ds => simp only [step, hs]; split <;> exact hsame rfl rfl rfl rfl rfl
    | dep r =>
      simp only [step, hs]; rw [addDep_rs]
      exact made_rs (addDep_fixed _ _) (news_len (addDep_len _ _) _) rfl rfl rfl rfl
    | cmp r d v ds => simp only [step, hs]; split <;> exact hsame rfl rfl rfl rfl rfl
    | tears r =>
      simp only [step, hs]
      split
      · exact hsame rfl rfl rfl rfl rfl
      · exact made_rs (ext_trans (ext_modify s.rs r (fun R => { R with teardowns := [] }) fun R => rfl)
          (ext_map _ _ (detach_fixed r))) (news_len (by simp) _) rfl rfl rfl rfl
    | start r =>
      simp only [step, hs]
      split
      · exact hsame rfl rfl rfl rfl rfl
      · exact hrs r (fun R => { R with deps := [], ran := true }) (fun R => rfl) rfl rfl rfl rfl rfl
    | kill r =>
      simp only [step, hs]
      split
      · exact hrs r (fun R => { R with alive := false }) (fun R => rfl) rfl rfl rfl rfl rfl
      · exact hsame rfl rfl rfl rfl rfl
    | flush => simp only [step, hs]; split <;> exact hsame rfl rfl rfl rfl rfl

theorem grow_event (s : St) (ev : Event) : Grow s (dispatch s ev) := by 
  cases ev <;> exact ⟨ext_refl _, recExt_refl _, pre_refl _, pre_refl _, fun _ h => h⟩

/-- A state that the execution reaches from a reachable state is reachable. -/
theorem Later.reach {cfg : Cfg} {s t : St} (hs : Reach cfg s) (h : Later cfg s t) : Reach cfg t := by
  induction h with
  | refl => exact hs
  | step _ ih => exact .step ih
  | event ev _ hc ih => exact .event ev ih hc

/-- **What the execution never changes** (sec-createeffect, sec-instantiatecomponent). -/
theorem grow_later {cfg : Cfg} {s t : St} (hs : Reach cfg s) (h : Later cfg s t) : Grow s t := by
  induction h with
  | refl => exact grow_refl s
  | step h' ih => exact grow_trans ih (made_step cfg (inv_reach (h'.reach hs))).grow
  | event ev _ _ ih => exact grow_trans ih (grow_event _ ev)

/-- The execution of a program goes through reachable states. -/
theorem settle_reach {cfg : Cfg} : ∀ (n : Nat) {s : St}, Reach cfg s → Reach cfg (settle cfg n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [settle]
    split
    · exact h
    · exact settle_reach n (.step h)

/-- **The states that `context-run` computes are reachable**, so the theorems about reachable states hold
    for them. -/
theorem play_reach (cfg : Cfg) (n : Nat) (evs : List Event) : Reach cfg (play cfg n evs) := by
  have : ∀ {s : St}, Reach cfg s →
      Reach cfg (evs.foldl (fun s ev => if s.code.isEmpty then settle cfg n (dispatch s ev) else s) s) := by
    induction evs with
    | nil => exact fun h => h
    | cons ev evs ih =>
      intro s h
      simp only [List.foldl_cons]
      apply ih
      split
      · next hc => exact settle_reach n (.event ev h (List.isEmpty_iff.mp hc))
      · exact h
  exact this .init

end SvelteRender.Pkg15Components07
