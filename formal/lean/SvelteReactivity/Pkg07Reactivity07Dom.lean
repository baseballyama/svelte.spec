/-
  Annex D.1, package 07-reactivity-07: which effects change the text of an element (`exec_txt`, `trace_txt`), and the order
  of the effects of a component (`Blt`, `exec_blt`).

  Clause references: sec-traverseeffecttree, sec-createeffect.
-/
import SvelteReactivity.Pkg07Reactivity07Coll
import SvelteReactivity.Pkg07Reactivity07Comp

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-- The function sets no text of an element with label `n` itself (the effects that it creates have it as their parent,
  and set the texts of its own elements only). -/
def Fn.Quiet (n : Nat) : Fn V X → Prop
  | .ret _ => True
  | .read _ k => ∀ r, (k r).Quiet n
  | .readU _ k => ∀ r, (k r).Quiet n
  | .write _ _ next => next.Quiet n
  | .say _ next => next.Quiet n
  | .look _ k => ∀ r, (k r).Quiet n
  | .elem _ _ next => next.Quiet n
  | .text m _ next => m ≠ n ∧ next.Quiet n
  | .spawn _ _ _ next => next.Quiet n
  | .pick _ _ => True

/-- The texts of the elements with label `n` that the template of `o` created. -/
def txt (s : St V X) (o n : Nat) : List V := (s.els.filter (fun x => x.own == o && x.lab == n)).map (·.txt)

variable [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

theorem finish_els (e : Nat) (r : Run V X) (s : St V X) : (finish e r s).els = s.els := by
  have h1 : ∀ t : St V X, (recheck e t).els = t.els := by
    intro t; unfold recheck; dsimp only; split <;> rfl
  have h2 : ∀ (r' : Run V X) (t : St V X), (selfInval e r' t).els = t.els := by
    intro r' t; unfold selfInval; dsimp only
    repeat' split
    all_goals rfl
  have h3 : ∀ (r' : Run V X) (t : St V X), (weaken e r' t).els = t.els := by
    intro r' t; unfold weaken; split <;> rfl
  unfold finish
  dsimp only
  exact ((h1 _).trans (h2 _ _)).trans (h3 _ _)

theorem write_els (act : Option Nat) (i : Nat) (v : V) (s : St V X) : (write g act i v s).els = s.els := by
  unfold write; split
  · rfl
  · unfold mark; dsimp only
    split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem select_els (e : Nat) (ks : List Nat) (s : St V X) : (select g e ks s).els = s.els := by
  have h0 : ∀ cs : List Nat, (revalid cs s).els = s.els := by
    intro cs; unfold revalid; dsimp only; split <;> rfl
  unfold select
  dsimp only
  split
  · split
    · rfl
    · exact h0 _
  · split
    · rfl
    · exact h0 _

theorem enlist_els (c : Nat) (s : St V X) : (enlist c s).els = s.els := by
  unfold enlist; split
  · rfl
  · split <;> rfl

theorem prep_els (e : Nat) (s : St V X) : (prep g e s).els = s.els := by
  unfold prep; dsimp only; split <;> rfl

theorem txt_of {s t : St V X} (h : t.els = s.els) (o n : Nat) : txt t o n = txt s o n := by unfold txt; rw [h]

/-- **Only the function of a child of `o` that sets a text with label `n` changes such a text of `o`.** -/
theorem exec_txt (hg : g.Acyclic) {o n : Nat} : ∀ (f : Fn V X) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → o < s.next → o ≠ e →
    ((s.effs e).parent = some o → f.Quiet n) → txt (exec g f e r s).1 o n = txt s o n := by
  have ch : ∀ {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X}, (∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → o < s.next → o ≠ e →
      ((s.effs e).parent = some o → body.Quiet n) → txt (exec g body e r s).1 o n = txt s o n) → kd ≠ .user → WF s → Live s e →
      (∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) → ((s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) → o < s.next → o ≠ e →
      txt (child g kd nm body e k s).1 o n = txt s o n := by
    intro body kd nm e k s ih hu w he hk hc ho hoe
    have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
    have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    refine (txt_of (finish_els _ _ _) o n).trans (ih s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
      (Nat.lt_of_lt_of_le ho h1.1.next) (by omega) (fun hp => ?_))
    rw [begin_self, create_new he.1] at hp
    exact absurd (Option.some.inj hp).symm hoe
  intro f
  induction f with
  | ret td => intro e r s _ _ _ _ _; rfl
  | read sg k ih =>
    intro e r s w he ho hoe hq
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact ih _ e _ _ h1.2 (h1.live he) ho hoe (fun h => hq h _)
  | readU sg k ih =>
    intro e r s w he ho hoe hq
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact ih _ e _ _ h1.2 (h1.live he) ho hoe (fun h => hq h _)
  | write i v next ih =>
    intro e r s w he ho hoe hq
    have h0 := soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)
    have h1 := h0.go w
    refine (ih e _ _ h1.2 (h1.live he) (by rw [h0.next]; exact ho) hoe (fun h => hq ((h0.same e).parent.symm.trans h))).trans
      (txt_of (write_els _ _ _ _) o n)
  | say l0 next ih =>
    intro e r s w he ho hoe hq
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l0]).go w
    exact ih e r _ h1.2 (h1.live he) ho hoe hq
  | look m k ih => intro e r s w he ho hoe hq; exact ih _ e r s w he ho hoe (fun h => hq h _)
  | elem m v next ih =>
    intro e r s w he ho hoe hq
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, m, v⟩])).go w
    refine (ih e r _ h1.2 (h1.live he) ho hoe hq).trans ?_
    unfold txt
    dsimp only
    rw [List.filter_append, List.filter_cons, ite_eq_right (by simp [Ne.symm hoe]), List.filter_nil, List.append_nil]
  | text m v next ih =>
    intro e r s w he ho hoe hq
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = m then { x with txt := v } else x))).go w
    refine (ih e r _ h1.2 (h1.live he) ho hoe (fun h => (hq h).2)).trans ?_
    unfold txt
    dsimp only
    generalize s.els = l
    induction l with
    | nil => rfl
    | cons x l ihl =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      by_cases hc : some x.own = (s.effs e).parent ∧ x.lab = m
      · rw [ite_eq_left hc]
        have : ¬ (x.own == o && x.lab == n) = true := by
          intro h
          rw [Bool.and_eq_true] at h
          have h1 : x.own = o := by simpa using h.1
          have h2 : x.lab = n := by simpa using h.2
          exact (hq (by rw [← hc.1, h1])).1 (hc.2.symm.trans h2)
        dsimp only
        rw [ite_eq_right this, ite_eq_right this]; exact ihl
      · rw [ite_eq_right hc]
        split
        · rw [List.map_cons, List.map_cons, ihl]
        · exact ihl
  | spawn kd nm body next ihb ihn =>
    intro e r s w he ho hoe hq
    rw [exec_spawn]
    split
    · exact ihn e r s w he ho hoe hq
    · rename_i hk
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        refine (ihn e r _ h1.2 (h1.live he) (Nat.lt_of_lt_of_le ho h1.1.next) hoe (fun h => hq ((h1.1.stat e he.1).parent.symm.trans h))).trans ?_
        exact txt_of (enlist_els _ _) o n
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) (exec_go hg body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        refine (ihn e _ _ h1.2 (h1.live he) (Nat.lt_of_lt_of_le ho h1.1.next) hoe (fun h => hq ((h1.1.stat e he.1).parent.symm.trans h))).trans ?_
        exact ch ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _) ho hoe
  | pick ks content ih =>
    intro e r s w he ho hoe hq
    rw [exec_pick]
    split
    · rename_i hk
      refine (txt_of (select_els _ _ _) o n).trans ?_
      have : ∀ (l : List Nat) (s : St V X), WF s → Live s e → o < s.next → (s.effs e).kind = .block →
          txt (l.foldl (pickStep g content e) s) o n = txt s o n := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ _ => rfl
        | cons k l ihl =>
          intro s w he ho hk
          rw [List.foldl_cons]
          have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
          refine (ihl _ h1.2 (h1.live he) (Nat.lt_of_lt_of_le ho h1.1.next) ((h1.1.stat e he.1).kind.trans hk)).trans ?_
          unfold pickStep
          split
          · rfl
          · rename_i hh
            exact ch (ih k) (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h) ho hoe
      exact this _ s w he ho hk
    · rfl

theorem rerun_txt (hg : g.Acyclic) {o n e : Nat} {s : St V X} (w : WF s) (he : Live s e) (ho : o < s.next) (hoe : o ≠ e)
    (hq : (s.effs e).parent = some o → (s.effs e).fn.Quiet n) : txt (rerun g e s) o n = txt s o n := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have h12 := h1.seq w h2 he
  refine (txt_of (finish_els _ _ _) o n).trans ((exec_txt hg _ e _ _ h2.2 (h2.live (h1.live he)) (Nat.lt_of_lt_of_le ho h12.1.next) hoe
    (fun h => hq ((h12.1.stat e he.1).parent.symm.trans h))).trans (txt_of (prep_els (g := g) e s) o n))

/-- **An effect sees the texts as they were at the start of the traversal**, if the effects that set them are not earlier
  in tree order than it is. -/
theorem trace_txt (hg : g.Acyclic) {o n : Nat} : ∀ (m : Nat) (w : List Nat) (s : St V X), TI w s → ∀ e sv, (e, sv) ∈ trace g m (w, s) →
    o < s.next → (∀ so, (o, so) ∈ trace g m (w, s) → ¬ Runs g o so) →
    (∀ t < sv.next, (sv.effs t).parent = some o → ¬ ((sv.effs t).fn.Quiet n) → ¬ Prec (sv.effs t).path (sv.effs e).path) →
    txt sv o n = txt s o n := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ h => nomatch h
  | succ m ih =>
    intro w s i e sv hm ho hro hq
    cases w with
    | nil => exact nomatch hm
    | cons a w =>
      have ha := i.lt a List.mem_cons_self
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf ha
      have hst := trace_stat hg i hm
      have hord := trace_order hg (m + 1) (a :: w) s i
      rw [trace_cons, heq] at hm hro hord
      rcases List.mem_cons.mp hm with hm | hm
      · rw [← (Prod.mk.inj hm).2]
      · have hbef := (List.pairwise_cons.mp hord).1 _ hm
        refine (ih _ t (h.ti i) e sv hm (Nat.lt_of_lt_of_le ho h.go.1.next) (fun so hso => hro so (List.mem_cons_of_mem _ hso)) hq).trans ?_
        by_cases hr : Runs g a s
        · rw [h.run hr]
          have w1 := (isDirty_soft hg a s).go i.wf
          have hsm := (isDirty_soft hg a s).same a
          have hoa : o ≠ a := by
            intro hh; subst hh; exact hro s List.mem_cons_self hr
          refine (rerun_txt hg w1.2 (w1.live ⟨ha, hr.1⟩) (Nat.lt_of_lt_of_le ho w1.1.next) hoa (fun hp => ?_)).trans
            (txt_of (isDirty_same a s).2.2.1 o n)
          rw [hsm.fn]
          have hs := (hst.2.2.2 a ha).1
          refine Classical.byContradiction (fun hnq => ?_)
          refine hq a (Nat.lt_of_lt_of_le ha hst.2.2.1) (hs.parent.trans (hsm.parent.symm.trans hp)) (by rw [hs.fn]; exact hnq) ?_
          rw [hs.path]; exact hbef
        · exact txt_of (h.norun hr).2.2 o n

/-! ### The effects of a component -/

/-- The effects that the operations create, in order. -/
def effOps : List (TOp V X) → List (Kd × Nat × Fn V X)
  | [] => []
  | .elem _ _ :: l => effOps l
  | .eff kd nm body :: l => (kd, nm, body) :: effOps l

/-- The effects below branch `o` are those that the operations of its function create, in order (if its function is given
  by operations): the key of a child is the number of the operation. -/
def Blt (s : St V X) (o : Nat) : Prop := (s.effs o).kind = .branch → ∀ ops, (s.effs o).fn = toFn ops →
  ∀ c < s.next, (s.effs c).parent = some o → (effOps ops)[(s.effs c).key]? = some ((s.effs c).kind, (s.effs c).nm, (s.effs c).fn)

/-- `Blt` for all branches. -/
def BLT (s : St V X) : Prop := ∀ o < s.next, Blt s o

theorem BLT.of {s t : St V X} (h : BLT s) (hn : t.next = s.next) (hs : ∀ v < s.next, SameS (s.effs v) (t.effs v)) : BLT t := by
  intro o ho hk ops hf c hc hp
  rw [hn] at ho hc
  rw [(hs o ho).kind] at hk
  rw [(hs o ho).fn] at hf
  rw [(hs c hc).parent] at hp
  rw [(hs c hc).key, (hs c hc).kind, (hs c hc).nm, (hs c hc).fn]
  exact h o ho hk ops hf c hc hp

theorem effOps_append (a b : List (TOp V X)) : effOps (a ++ b) = effOps a ++ effOps b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [effOps, ih]

/-- What is left of the function of a branch that runs: `f` is what the operations do that are left. -/
def Rest (s : St V X) (e : Nat) (f : Fn V X) : Prop := (s.effs e).kind = .branch → ∀ ops, (s.effs e).fn = toFn ops →
  ∃ a b, ops = a ++ b ∧ f = toFn b ∧ (s.effs e).cnt = (effOps a).length

theorem Rest.of {s t : St V X} {e : Nat} {f : Fn V X} (h : Rest s e f) (hs : SameS (s.effs e) (t.effs e)) (hc : (t.effs e).cnt = (s.effs e).cnt) :
    Rest t e f := by
  intro hk ops hf
  rw [hs.kind] at hk; rw [hs.fn] at hf; rw [hc]; exact h hk ops hf

/-- A function that does not start with an operation is not given by operations. -/
theorem Rest.vac {s : St V X} {e : Nat} {f f' : Fn V X} (h : Rest s e f) (hn : ∀ b, f ≠ toFn b) : Rest s e f' := by
  intro hk ops hf
  obtain ⟨a, b, _, h', _⟩ := h hk ops hf
  exact absurd h' (hn b)

theorem create_blt {kd : Kd} {nm : Nat} {body : Fn V X} {e k : Nat} {s : St V X} (w : WF s) (h : BLT s) (he : e < s.next)
    (hm : (s.effs e).kind = .branch → ∀ ops, (s.effs e).fn = toFn ops → (effOps ops)[k]? = some (kd, nm, body)) : BLT (create kd nm body e k s) := by
  intro o ho hk ops hf c hc hp
  have ho : o < s.next + 1 := ho
  have hc : c < s.next + 1 := hc
  by_cases hon : o = s.next
  · subst hon
    exfalso
    -- a new effect has no child yet
    by_cases hcn : c = s.next
    · subst hcn; rw [create_new he] at hp; have := Option.some.inj hp; omega
    · have hco : c < s.next := by omega
      rw [(create_sameS hco).parent] at hp
      have := (w.par c hco _ hp).1
      omega
  · have hos : o < s.next := by omega
    have so := create_sameS (kd := kd) (nm := nm) (f := body) (e := e) (k := k) hos
    rw [so.kind] at hk; rw [so.fn] at hf
    by_cases hcn : c = s.next
    · subst hcn
      rw [create_new he] at hp ⊢
      obtain rfl := Option.some.inj hp
      exact hm hk ops hf
    · have sc := create_sameS (kd := kd) (nm := nm) (f := body) (e := e) (k := k) (show c < s.next by omega)
      rw [sc.parent] at hp
      rw [sc.key, sc.kind, sc.nm, sc.fn]
      exact h o hos hk ops hf c (by omega) hp

/-- The functions of effects keep `BLT`. -/
theorem exec_blt (hg : g.Acyclic) : ∀ (f : Fn V X) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → BLT s → Rest s e f →
    BLT (exec g f e r s).1 := by
  have ch : ∀ {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X}, (∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → BLT s → Rest s e body →
      BLT (exec g body e r s).1) → kd ≠ .user → WF s → Live s e →
      (∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) → ((s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) → BLT s →
      ((s.effs e).kind = .branch → ∀ ops, (s.effs e).fn = toFn ops → (effOps ops)[k]? = some (kd, nm, body)) →
      BLT (child g kd nm body e k s).1 := by
    intro body kd nm e k s ih hu w he hk hc h hm
    have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
    have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    have hb := create_blt w h he.1 hm
    have sb := soft_begin (g := g) (E := (· = s.next)) (create kd nm body e k s) s.next rfl
    have g2 := exec_go hg body s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
    have h3 := ih s.next (Run.new (create kd nm body e k s)) _ h1.2 hl (hb.of rfl (fun v _ => (sb.same v).toSameS)) (by
      intro _ ops hf
      rw [begin_self, create_new he.1] at hf ⊢
      exact ⟨[], ops, rfl, hf, rfl⟩)
    have sf := soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e k s))
      (begin s.next (create kd nm body e k s))).2 rfl (g2.live hl).1
    exact h3.of sf.next (fun v _ => (sf.same v).toSameS)
  intro f
  induction f with
  | ret td =>
    intro e r s _ _ h _
    have hs := soft_up (g := g) (E := (· = e)) s e (fun x => { x with td := td }) rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => h) (Or.inl rfl)
    exact h.of rfl (fun v _ => (hs.same v).toSameS)
  | read sg k ih =>
    intro e r s w he h hr
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    refine ih _ e _ _ h1.2 (h1.live he) (h.of rfl (fun _ _ => SameS.refl _)) ((hr.vac (fun b hb => ?_)).of (SameS.refl _) rfl)
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | readU sg k ih =>
    intro e r s w he h hr
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    refine ih _ e _ _ h1.2 (h1.live he) (h.of rfl (fun _ _ => SameS.refl _)) ((hr.vac (fun b hb => ?_)).of (SameS.refl _) rfl)
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | write i v next ih =>
    intro e r s w he h hr
    have h0 := soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)
    have h1 := h0.go w
    refine ih e _ _ h1.2 (h1.live he) (h.of h0.next (fun v _ => (h0.same v).toSameS)) ((hr.vac (fun b hb => ?_)).of (h0.same e).toSameS (h0.same e).cnt)
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | say l0 next ih =>
    intro e r s w he h hr
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l0]).go w
    refine ih e _ _ h1.2 (h1.live he) (h.of rfl (fun _ _ => SameS.refl _)) ((hr.vac (fun b hb => ?_)).of (SameS.refl _) rfl)
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | look m k ih =>
    intro e r s w he h hr
    refine ih _ e _ _ w he h (hr.vac (fun b hb => ?_))
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | elem m v next ih =>
    intro e r s w he h hr
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, m, v⟩])).go w
    refine ih e _ _ h1.2 (h1.live he) (h.of rfl (fun _ _ => SameS.refl _)) ?_
    intro hk ops hf
    obtain ⟨a, b, h1, h2, h3⟩ := hr hk ops hf
    cases b with
    | nil => exact nomatch h2
    | cons x b =>
      cases x with
      | elem m' v' =>
        have h2 := h2
        injection h2 with _ _ h2
        exact ⟨a ++ [.elem m' v'], b, by rw [h1, List.append_assoc]; rfl, h2, by rw [effOps_append]; simpa [effOps] using h3⟩
      | eff kd nm body => exact nomatch h2
  | text m v next ih =>
    intro e r s w he h hr
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = m then { x with txt := v } else x))).go w
    refine ih e _ _ h1.2 (h1.live he) (h.of rfl (fun _ _ => SameS.refl _)) ((hr.vac (fun b hb => ?_)).of (SameS.refl _) rfl)
    cases b with
    | nil => exact nomatch hb
    | cons x b => cases x <;> exact nomatch hb
  | spawn kd nm body next ihb ihn =>
    intro e r s w he h hr
    rw [exec_spawn]
    split
    · rename_i hk; exact ihn e r s w he h (fun hb => absurd (hk.symm.trans hb) (by decide))
    · rename_i hk
      -- the operation that this is
      have op : (s.effs e).kind = .branch → ∀ ops, (s.effs e).fn = toFn ops →
          ∃ a b, ops = a ++ .eff kd nm body :: b ∧ next = toFn b ∧ (s.effs e).cnt = (effOps a).length := by
        intro hb ops hf
        obtain ⟨a, b, h1, h2, h3⟩ := hr hb ops hf
        cases b with
        | nil => exact nomatch h2
        | cons x b =>
          cases x with
          | elem _ _ => exact nomatch h2
          | eff kd' nm' body' =>
            injection h2 with q1 q2 q3 q4
            subst q1; subst q2; subst q3
            exact ⟨a, b, h1, q4, h3⟩
      have hm : (s.effs e).kind = .branch → ∀ ops, (s.effs e).fn = toFn ops → (effOps ops)[(s.effs e).cnt]? = some (kd, nm, body) := by
        intro hb ops hf
        obtain ⟨a, b, h1, _, h3⟩ := op hb ops hf
        rw [h1, effOps_append, h3]
        simp [effOps]
      have rest : ∀ t : St V X, SameS (s.effs e) (t.effs e) → (t.effs e).cnt = (s.effs e).cnt + 1 → Rest t e next := by
        intro t hs hc hb ops hf
        obtain ⟨a, b, h1, h2, h3⟩ := op (hs.kind.symm.trans hb) ops (hs.fn.symm.trans hf)
        exact ⟨a ++ [.eff kd nm body], b, by rw [h1, List.append_assoc]; rfl, h2, by rw [hc, h3, effOps_append]; simp [effOps]⟩
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have e1 : (enlist s.next (create .user nm body e (s.effs e).cnt s)).effs = (create .user nm body e (s.effs e).cnt s).effs ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).next = (create .user nm body e (s.effs e).cnt s).next := by
          unfold enlist; split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
        refine ihn e _ _ h1.2 (h1.live he) ((create_blt w h he.1 hm).of e1.2 (fun v _ => by rw [e1.1]; exact SameS.refl _)) (rest _ (h1.1.stat e he.1) ?_)
        rw [e1.1, create_par]
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) (exec_go hg body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have h2 := ch (kd := kd) (nm := nm) ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _) h hm
        refine ihn e _ _ h1.2 (h1.live he) h2 (rest _ (h1.1.stat e he.1) ?_)
        have g1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have hl : Live (begin s.next (create kd nm body e (s.effs e).cnt s)) s.next := by
          refine ⟨Nat.lt_succ_self _, ?_⟩
          rw [begin_self]; exact (create_live he.1).2
        have g2 := exec_go hg body s.next (Run.new (create kd nm body e (s.effs e).cnt s)) _ g1.2 hl
        have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e (s.effs e).cnt s))
          (begin s.next (create kd nm body e (s.effs e).cnt s))).2 rfl (g2.live hl).1).go g2.2
        have g4 := g2.seq g1.2 g3 hl
        have hne : e ≠ s.next := by have := he.1; omega
        refine (g4.1.cnt e (Nat.lt_of_lt_of_le he.1 g1.1.next) hne).trans ?_
        rw [begin_other _ hne, create_par]
  | pick ks content ih =>
    intro e r s w he h hr
    rw [exec_pick]
    split
    · rename_i hk
      have : ∀ (l : List Nat) (s : St V X), WF s → Live s e → BLT s → (s.effs e).kind = .block → BLT (l.foldl (pickStep g content e) s) := by
        intro l
        induction l with
        | nil => exact fun _ _ _ h _ => h
        | cons k l ihl =>
          intro s w he h hk
          rw [List.foldl_cons]
          have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
          refine ihl _ h1.2 (h1.live he) ?_ ((h1.1.stat e he.1).kind.trans hk)
          unfold pickStep
          split
          · exact h
          · rename_i hh
            exact ch (ih k) (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h) h
              (fun hb => absurd (hk.symm.trans hb) (by decide))
      have h1 := this (sortKeys ks) s w he h hk
      have g1 := picks_go (fun k => exec_go hg (content k)) (sortKeys ks) w he hk
      have g2 := select_go (g := g) e ks g1.2 (g1.live he)
      refine h1.of ?_ (fun v hv => g2.1.stat v hv)
      generalize ((sortKeys ks).foldl (pickStep g content e) s) = x
      have h0 : ∀ cs : List Nat, (revalid cs x).next = x.next := by
        intro cs; unfold revalid; dsimp only; split <;> rfl
      unfold select
      dsimp only
      split
      · split
        · rfl
        · exact h0 _
      · split
        · rfl
        · exact h0 _
    · exact h

theorem rerun_blt (hg : g.Acyclic) {e : Nat} {s : St V X} (w : WF s) (he : Live s e) (hk : (s.effs e).kind ≠ .branch) (h : BLT s) :
    BLT (rerun g e s) := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have h12 := h1.seq w h2 he
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
  have b1 := exec_blt hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
    (h.of (show (begin e (prep g e s)).next = s.next from (prep_same (g := g) e s).2) (fun v hv => h12.1.stat v hv))
    (fun hb => absurd ((h12.1.stat e he.1).kind.symm.trans hb) hk)
  have sf := soft_finish (g := g) (E := (· = e)) (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).1 e
    (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2 rfl (h3.live (h2.live (h1.live he))).1
  exact b1.of sf.next (fun v _ => (sf.same v).toSameS)

theorem isDirty_blt (hg : g.Acyclic) (e : Nat) {s : St V X} (h : BLT s) : BLT (isDirty g e s).2 :=
  let hs := isDirty_soft hg e s
  h.of hs.next (fun v _ => (hs.same v).toSameS)

/-! ### Batches keep the order of components -/

theorem trav_blt (hg : g.Acyclic) (n : Nat) (w : List Nat) (s : St V X) (i : TI w s) (hd : BLT s) :
    BLT (trav g n (w, s)).2 ∧ ∀ e sv, (e, sv) ∈ trace g n (w, s) → BLT sv := by
  obtain ⟨_, a, b⟩ := trav_ind hg (P := fun _ s => BLT s) (Q := fun _ s => BLT s) (fun e w s ks t hi hp hv => by
    have he := hi.lt e List.mem_cons_self
    by_cases hr : Runs g e s
    · rw [hv.run hr]
      have h0 := (isDirty_soft hg e s).go hi.wf
      exact rerun_blt hg h0.2 (h0.live ⟨he, hr.1⟩) (by rw [((isDirty_soft hg e s).same e).kind]; exact hr.2.1) (isDirty_blt hg e hp)
    · exact hp.of (hv.norun hr).1 (fun v hv' => hv.go.1.stat v hv')) (fun _ _ _ _ h => h) n w s i hd
  exact ⟨a, fun e sv h => (b e sv h).1⟩

theorem round_blt (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RJ g s) (hd : BLT s) : BLT (resolve s) ∧ BLT (round g n s) := by
  have m := resolve_mk i
  have h1 : BLT (resolve s) := hd.of (by rw [m.next]) (fun v _ => (m.same v).toSameS)
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have h2 := (trav_blt hg n [0] _ ti h1).1
  refine ⟨h1, ?_⟩
  rw [round_eq]; split <;> exact h2

theorem rounds_blt (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → BLT s → BLT (rounds g n m s) ∧ ∀ r ∈ starts g n m s, BLT r
  | 0, s, _, h => by unfold rounds; exact ⟨h, fun _ h => nomatch h⟩
  | m + 1, s, i, h => by
    unfold rounds starts
    split
    · exact ⟨h, fun _ h => nomatch h⟩
    · obtain ⟨a, b⟩ := rounds_blt hg n m _ (round_rj hg n i) (round_blt hg n i h).2
      refine ⟨a, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr; exact h
      · exact b r hr

theorem acts_next : ∀ (l : List (Act V)) (t : St V X), (l.foldl (applyAct g) t).next = t.next
  | [], _ => rfl
  | a :: l, t => by
    rw [List.foldl_cons, acts_next l]
    unfold applyAct; split <;> rfl

theorem eagerRun_blt (hg : g.Acyclic) {s : St V X} (w : WF s) {c : Nat} (hc : c < s.next) (hk : (s.effs c).kind = .block) (h : BLT s) :
    BLT (eagerRun g s c) := by
  unfold eagerRun
  split
  · exact h
  · rename_i hh
    refine rerun_blt hg w ⟨hc, ?_⟩ (by rw [hk]; decide) h
    cases hd : (s.effs c).dead with
    | false => rfl
    | true => rw [hd] at hh; exact absurd rfl hh

theorem chain_blt (hg : g.Acyclic) : ∀ (l : List Nat) (s : St V X), WF s → (∀ c ∈ l, c < s.next ∧ (s.effs c).kind = .block) → BLT s →
    BLT (l.foldl (eagerRun g) s)
  | [], _, _, _, h => h
  | c :: l, s, w, hl, h => by
    rw [List.foldl_cons]
    have hc := hl c List.mem_cons_self
    have h1 := eagerRun_go hg w hc.1
    exact chain_blt hg l _ h1.2 (fun d hd => by
      have := hl d (List.mem_cons_of_mem _ hd)
      exact ⟨Nat.lt_of_lt_of_le this.1 h1.1.next, (h1.1.stat d this.1).kind.trans this.2⟩) (eagerRun_blt hg w hc.1 hc.2 h)

theorem estep_blt (hg : g.Acyclic) {s : St V X} (w : WF s) (hb : Ebk s) (h : BLT s) : BLT (estep g s) := by
  unfold estep
  split
  · rename_i b t d hs
    dsimp only
    split
    · exact h
    · refine chain_blt hg _ _ (w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) (fun c hc => ?_) h
      show c < s.next ∧ (s.effs c).kind = .block
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.mem_reverse, List.mem_filter] at hc
        have := hc.2
        rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
        exact hb _ _ hs c (this.imp (List.mem_cons_of_mem _) id)
      · rw [List.mem_singleton] at hc; subst hc; exact hb _ _ hs c (Or.inl List.mem_cons_self)
  · exact h

theorem eagerLoop_blt (hg : g.Acyclic) : ∀ (n : Nat) (s : St V X), WF s → Ebk s → BLT s → BLT (eagerLoop g n s)
  | 0, _, _, _, h => h
  | n + 1, s, w, hb, h => by
    unfold eagerLoop
    split
    · rename_i b t d hs
      have hn : s.eag ≠ none := by rw [hs]; exact fun h => nomatch h
      obtain ⟨g1, g2, _⟩ := estep_go hg (P := fun _ => False) w hb hn (fun _ h => h.elim)
      exact eagerLoop_blt hg n _ g1.2.ofnz g2 (estep_blt hg w hb h)
    · exact h

theorem userVisit_blt (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hk : (s.effs e).kind ≠ .branch) (h : BLT s) :
    BLT (userVisit g n s e) := by
  by_cases hd : ((s.effs e).dead || skipped s e) = true
  · unfold userVisit; rw [ite_eq_left hd]; exact h
  · have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
    by_cases hi : (isDirty g e s).1 = true
    · obtain ⟨h0, h1, w1, h2, _⟩ := urun_spec hg i he hd'.1
      have d1 : BLT (urun g e s) := rerun_blt hg w1 (h0.live ⟨he, hd'.1⟩)
        (by show ((isDirty g e s).2.effs e).kind ≠ _; rw [((isDirty_soft hg e s).same e).kind]; exact hk) (isDirty_blt hg e h)
      have w2 := h1.2
      rw [userVisit_run ⟨hd'.1, hd'.2, hi⟩]
      dsimp only
      generalize urun g e s = u at h2 d1 w2 ⊢
      have := eagerLoop_blt hg n { u with dfr := some s.early } (w2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) h2 d1
      exact this
    · unfold userVisit; rw [ite_eq_right hd, ite_eq_right hi]; exact isDirty_blt hg e h

theorem users_blt (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next ∧ (s.effs e).kind ≠ .branch) → BLT s →
    BLT (l.foldl (userVisit g n) s)
  | [], _, _, _, h => h
  | a :: l, s, i, hl, h => by
    have ha := hl a List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i ha.1
    refine users_blt hg n l _ h1 (fun d hd => ?_) (userVisit_blt hg n i ha.1 ha.2 h)
    have := hl d (List.mem_cons_of_mem _ hd)
    exact ⟨Nat.lt_of_lt_of_le this.1 h2.1.next, by
      have hh : ((userVisit g n s a).effs d).kind = (s.effs d).kind := (h2.1.stat d this.1).kind
      rw [hh]; exact this.2⟩

theorem process_blt (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (h : BLT s) :
    (∀ r ∈ starts g n n (openB s), BLT r) ∧ BLT (process g n s) := by
  have h1 : BLT (openB s) := h.of rfl (fun v _ => (openB_same s v).1.toSameS)
  have j := (openB_rj i).1
  obtain ⟨h2, h2'⟩ := rounds_blt hg n n _ j h1
  have rj := rounds_rj hg n n _ j
  obtain ⟨_, u, lt, _⟩ := process_spec hg n i
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have g1 := (acts_foldl (g := g) _ _ w rj.acl).1
  have h3 : BLT (commitB g (afterTrav g n s)) :=
    BLT.of (s := closeB (afterTrav g n s)) h2 (acts_next _ _) (fun v hv => g1.1.stat v hv)
  refine ⟨h2', users_blt hg n _ _ u (fun e he => ⟨lt e he, ?_⟩) h3⟩
  have := rj.lst e (Or.inr (Or.inr (Or.inr he)))
  have hk : ((commitB g (afterTrav g n s)).effs e).kind = ((afterTrav g n s).effs e).kind := (g1.1.stat e this.1).kind
  exact fun h => this.2 (hk.symm.trans h)

theorem batches_blt (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), PI g s → BLT s → BLT (batches g n m s)
  | 0, _, _, h => h
  | m + 1, s, i, h => by
    unfold batches
    split
    · exact batches_blt hg n m _ (process_spec hg n i).2.2.2.2.1 (process_blt hg n i h).2
    · exact h

theorem reach_blt (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Reach g f vals n s) : BLT s := by
  induction h with
  | mount =>
    have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
      fset_same (St.init (X := X) vals).effs 0 _
    obtain ⟨w, _⟩ := mount_go (g := g) hg f vals
    have sb := soft_begin (g := g) (E := (· = 0)) (root0 f vals) 0 rfl
    have h1 := sb.go w
    have hl : Live (begin 0 (root0 f vals)) 0 := h1.live ⟨Nat.one_pos, by rw [e0]⟩
    have h0 : BLT (root0 f vals) := fun o ho _ ops _ c hc hp => by
      have hc : c < 1 := hc
      have : c = 0 := by omega
      subst this; rw [e0] at hp; exact nomatch hp
    have a := exec_blt hg f 0 (Run.new (root0 f vals)) _ h1.2 hl (h0.of rfl (fun v _ => (sb.same v).toSameS)) (by
      intro _ ops hf
      rw [begin_self, e0] at hf ⊢
      exact ⟨[], ops, rfl, hf, rfl⟩)
    have h2 := exec_go hg f 0 (Run.new (root0 f vals)) _ h1.2 hl
    have sf := soft_finish (g := g) (E := (· = 0)) _ 0 (exec g f 0 (Run.new (root0 f vals)) (begin 0 (root0 f vals))).2 rfl (h2.live hl).1
    have b := a.of sf.next (fun v _ => (sf.same v).toSameS)
    rw [mount_eq]
    generalize finish 0 _ _ = u at b ⊢
    refine b.of rfl (fun v _ => ?_)
    by_cases hv : v = 0
    · subst hv; rw [up_self]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [up_other _ hv]; exact SameS.refl _
  | step op hr ih =>
    obtain ⟨i, _⟩ := reach_pi hg hr
    cases op with
    | set j v =>
      have hs := soft_write (g := g) (E := fun _ => False) none j v _ i.wf (fun _ h => nomatch h)
      exact ih.of hs.next (fun v _ => (hs.same v).toSameS)
    | flush =>
      show BLT (flush g n _)
      unfold flush
      split
      · rename_i s _ _
        exact batches_blt hg n n { s with view := some s.prev } ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos,
          i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩ ih
      · exact ih

theorem batch_blt (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Batch g f vals n s) : BLT s := by
  induction h with
  | first h _ => exact (reach_blt hg h).of rfl (fun _ _ => SameS.refl _)
  | next hb _ ih => exact (process_blt hg n (batch_pi hg hb) ih).2

end SvelteReactivity.Pkg07Reactivity07
