/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the instances of snippets are independent
  (snippet.render.instances), and the server output (render.server, snippet.server).

  * `Sep`, `reach_sep`: the scope of a fragment does not see the state cells of the declaration tags of
    the fragments inside it;
  * `vis_from`: what an instance sees is visible in the scope around it, or in the scope that a snippet
    that it shows closes over, or is its own state;
  * `update_events`: the effects that run in a flush are those of the instance, or new ones;
  * `state_separate`: a change of the state of one instance does not touch another one;
  * `mount_server`, `server_client`, `server_tag`: the server.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Reqs

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-! ## The state cells of inner fragments -/

mutual
/-- In every fragment of the instance, the scope does not see the state cells of the fragments inside. -/
def Sep : In V → Prop
  | .text _ _ => True
  | .el _ _ _ _ _ k => Sep k
  | .blk _ ks => SepL ks
  | .fr env _ ks => (∀ c ∈ ownedL ks, c ∉ envCells env) ∧ SepL ks
  | .none => True
/-- `Sep` for each instance of a list. -/
def SepL : List (In V) → Prop
  | [] => True
  | x :: xs => Sep x ∧ SepL xs
end

theorem below_new {st st' : St V} {l m : List Nat} (h : New st st' l m) {env : Env V}
    (hb : Below st.toHp env) : ∀ c ∈ m, c ∉ envCells env := fun c hc hc' => by
  have := (h.2.mem c hc).1; have := hb c hc'; omega

theorem mount_sep (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)), Wf st.toHp → Below st.toHp env →
      mL O n env ns st = .ok (xs, st') → SepL xs) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V), Wf st.toHp → Below st.toHp env →
      mN O n env nd st = .ok (x, st') → Sep x) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V), Wf st.toHp → Below st.toHp env →
      mF O n env ns st = .ok (x, st') → Sep x) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)), Wf st.toHp →
      (∀ e ∈ envs, Below st.toHp e) → mFs O n envs ns st = .ok (xs, st') → SepL xs) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs hw hb h => ?_, fun env nd st st' x hw hb h => ?_,
      fun env ns st st' x hw hb h => ?_, fun envs ns st st' xs hw hb h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; trivial
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨_, a2, a3⟩ := (mount_shows n).2.1 _ _ _ _ _ hw hb h1
        exact ⟨i2 _ _ _ _ _ hw hb h1, i1 _ _ _ _ _ a3 (hb.ext a2) h2⟩
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h; trivial
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, _⟩ := attach_spec h1
        simp only at a1
        exact (show Sep k from i3 _ _ _ _ _ (a1 ▸ hw) (a1 ▸ hb) h2)
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨i3 _ _ _ _ _ hw hb h2, trivial⟩
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ hw (below_items hb) h2
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨r, h1, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; trivial
        | some r =>
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact ⟨i3 _ _ _ _ _ hw (below_param hw hb (target_some h1).1 _) h2, trivial⟩
      | snippet => simp only [mN] at h; cases E.pure_ok h; trivial
      | const => simp only [mN] at h; cases E.pure_ok h; trivial
      | state => simp only [mN] at h; cases E.pure_ok h; trivial
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨a3, a4⟩ := openF_wf O h1 hw hb
      exact ⟨below_new ((mount_new n).1 _ _ _ _ _ h2) a4, i1 _ _ _ _ _ a3 a4 h2⟩
    · cases envs with
      | nil => simp only [mFs] at h; cases h; trivial
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨_, a2, a3⟩ := (mount_shows n).2.2.1 _ _ _ _ _ hw (hb _ (.head _)) h1
        exact ⟨i3 _ _ _ _ _ hw (hb _ (.head _)) h1,
          i4 _ _ _ _ _ a3 (fun e hm => (hb e (.tail _ hm)).ext a2) h2⟩

section
variable [DecidableEq V]

theorem update_owned {n : Nat} {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)} {st st' : St V}
    (h : uL O n env ns xs st = .ok (xs', st')) : ∀ c ∈ ownedL xs', c ∈ ownedL xs ∨ st.cells.length ≤ c := by
  -- by `update_new` without its hypotheses on the old numbers, which only the order of them needs
  suffices H : ∀ n,
      (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
        uL O n env ns xs st = .ok (xs', st') → st.cells.length ≤ st'.cells.length ∧
          ∀ c ∈ ownedL xs', c ∈ ownedL xs ∨ st.cells.length ≤ c) ∧
      (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
        uN O n env nd x st = .ok (x', st') → st.cells.length ≤ st'.cells.length ∧
          ∀ c ∈ owned x', c ∈ owned x ∨ st.cells.length ≤ c) ∧
      (∀ (ns : List (Nd V)) (x x' : In V) (st st' : St V),
        uF O n ns x st = .ok (x', st') → st.cells.length ≤ st'.cells.length ∧
          ∀ c ∈ owned x', c ∈ owned x ∨ st.cells.length ≤ c) ∧
      (∀ (envs : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
        uFs O n envs ns xs st = .ok (xs', st') → st.cells.length ≤ st'.cells.length ∧
          ∀ c ∈ ownedL xs', c ∈ ownedL xs ∨ st.cells.length ≤ c) ∧
      (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
        uSlot O n key ks key' env ns st = .ok (x', st') → st.cells.length ≤ st'.cells.length ∧
          ∀ c ∈ owned x', c ∈ ownedL ks ∨ st.cells.length ≤ c) from
    ((H n).1 _ _ _ _ _ _ h).2
  clear h n env ns xs xs' st st'
  have new : ∀ {st st' : St V} {l m : List Nat} (old : List Nat), New st st' l m →
      st.cells.length ≤ st'.cells.length ∧ ∀ c ∈ m, c ∈ old ∨ st.cells.length ≤ c := fun _ h =>
    ⟨h.2.le, fun c hc => .inr (h.2.mem c hc).1⟩
  have app : ∀ {a b c : Nat} {l l' m m' : List Nat}, (a ≤ b ∧ ∀ i ∈ l', i ∈ l ∨ a ≤ i) →
      (b ≤ c ∧ ∀ i ∈ m', i ∈ m ∨ b ≤ i) → a ≤ c ∧ ∀ i ∈ l' ++ m', i ∈ l ++ m ∨ a ≤ i := by
    intro a b c l l' m m' h h'
    refine ⟨Nat.le_trans h.1 h'.1, fun i hi => ?_⟩
    rw [List.mem_append]
    rcases List.mem_append.mp hi with hi | hi
    · exact (h.2 i hi).elim (fun h => .inl (.inl h)) .inr
    · exact (h'.2 i hi).elim (fun h => .inl (.inr h)) (fun h2 => .inr (Nat.le_trans h.1 h2))
  have rfl' : ∀ {a : Nat} {l : List Nat}, a ≤ a ∧ ∀ i ∈ l, i ∈ l ∨ a ≤ i := ⟨Nat.le_refl _, fun _ h => .inl h⟩
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' h => ?_, fun env nd x x' st st' h => ?_,
      fun ns x x' st st' h => ?_, fun envs ns xs xs' st st' h => ?_,
      fun key key' env ns ks x' st st' h => ?_⟩
    · cases ns <;> cases xs <;> simp only [uL] at h
      · cases h; exact rfl'
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact app (i2 _ _ _ _ _ _ h3) (i1 _ _ _ _ _ _ h4)
    · simp only [uN] at h
      split at h
      · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact rfl'
      · obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h5 : st1.cells = st.cells := by
          unfold reattach at h3
          split at h3
          · obtain ⟨v, _, h3⟩ := E.bind_ok h3
            split at h3 <;> cases E.pure_ok h3 <;> rfl
          · cases h3; rfl
        have := i3 _ _ _ _ _ h4
        rw [h5] at this; exact this
      · obtain ⟨v, _, h⟩ := E.bind_ok h; exact i5 _ _ _ _ _ _ _ _ h
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h; exact i4 _ _ _ _ _ _ h4
      · obtain ⟨r, _, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          split <;> exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | some r => exact i5 _ _ _ _ _ _ _ _ h
      · cases E.pure_ok h; exact rfl'
      · cases E.pure_ok h; exact rfl'
      · cases E.pure_ok h; exact rfl'
      · cases h
    · cases x <;> simp only [uF] at h
      case fr =>
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact app (l := _) (b := st.cells.length) rfl' (i1 _ _ _ _ _ _ h3)
      all_goals cases h
    · cases envs with
      | nil => simp only [uFs] at h; cases h; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons e es =>
        cases xs with
        | nil => simp only [uFs] at h; exact new _ ((mount_new (n + 1)).2.2.2 _ _ _ _ _ h)
        | cons x xs =>
          simp only [uFs] at h
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact app (i3 _ _ _ _ _ h3) (i4 _ _ _ _ _ _ h4)
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) →
          st.cells.length ≤ st'.cells.length ∧ ∀ c ∈ owned x', c ∈ ownedL ks ∨ st.cells.length ≤ c := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h5 := new (st := st.destroy ks) (ownedL ks) ((mount_new n).2.2.1 _ _ _ _ _ h3)
        exact ⟨h5.1, fun c hc => h5.2 c (by simpa [owned, ownedL] using hc)⟩
      simp only [uSlot] at h
      split at h
      · split at h
        · obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simpa only [owned, ownedL, List.append_nil] using i3 _ _ _ _ _ h3
        · exact fresh h
      · exact fresh h

theorem update_sep (n : Nat) (h0 : Hp V) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V), ShL O h0 env ns xs →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → SepL xs → uL O n env ns xs st = .ok (xs', st') →
      SepL xs') ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V), ShN O h0 env nd x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Sep x → uN O n env nd x st = .ok (x', st') →
      Sep x') ∧
    (∀ (env : Env V) (ns : List (Nd V)) (x x' : In V) (st st' : St V), ShF O h0 env ns x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Sep x → uF O n ns x st = .ok (x', st') →
      Sep x') ∧
    (∀ (envs envs' : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      ShFs O h0 envs ns xs → Agree envs envs' → Later h0 st.toHp → Wf st.toHp →
      (∀ e ∈ envs', Below st.toHp e) → SepL xs → uFs O n envs' ns xs st = .ok (xs', st') → SepL xs') ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      (key = key' → ∀ k, ks = [k] → ShF O h0 env ns k) → Later h0 st.toHp → Wf st.toHp → Below st.toHp env →
      SepL ks → uSlot O n key ks key' env ns st = .ok (x', st') → Sep x') := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' hs hl hw hb hp h => ?_, fun env nd x x' st st' hs hl hw hb hp h => ?_,
      fun env ns x x' st st' hs hl hw hb hp h => ?_, fun envs envs' ns xs xs' st st' hs ha hl hw hb hp h => ?_,
      fun key key' env ns ks x' st st' hs hl hw hb hp h => ?_⟩
    · cases hs with
      | nil => simp only [uL] at h; cases h; trivial
      | cons h1 h2 =>
        simp only [uL] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨_, a2, a3⟩ := (update_shows n h0).2.1 _ _ _ _ _ _ h1 hl hw hb h3
        exact ⟨i2 _ _ _ _ _ _ h1 hl hw hb hp.1 h3, i1 _ _ _ _ _ _ h2 (hl.ext a2) a3 (hb.ext a2) hp.2 h4⟩
    · cases hs with
      | text _ =>
        simp only [uN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h; trivial
      | el h1 h2 =>
        simp only [uN] at h
        obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, _⟩ := reattach_spec h1 h3
        exact (show Sep k from i3 _ _ _ _ _ _ h2 (a1 ▸ hl) (a1 ▸ hw) (a1 ▸ hb) hp h4)
      | @ifb _ t c a v0 k h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        exact i5 _ _ _ _ _ _ _ _ (by
          intro he k hk
          cases hk
          have : O.truthy v0 = O.truthy v := by
            cases h5 : O.truthy v0 <;> cases h6 : O.truthy v <;> simp [h5, h6] at he ⊢
          rw [← this]; exact h2) hl hw hb hp h
      | each h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ _ _ h2 (agree_items _ _) hl hw (below_items hb) hp h4
      | @render _ callee opt args i s k h1 h2 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; trivial
        | some r =>
          obtain ⟨i', s'⟩ := r
          exact i5 _ _ _ _ _ _ _ _ (by
            intro he k hk
            cases hk
            cases Nat.succ.inj he
            have h5 := hl.snip (target_some h1).1
            rw [(target_some h3).1] at h5
            cases h5; exact h2) hl hw (below_param hw hb (target_some h3).1 _) hp h
      | empty h1 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; trivial
        | some r =>
          exact i5 _ _ _ _ _ _ _ _ (fun _ _ hk => by cases hk) hl hw
            (below_param hw hb (target_some h3).1 _) hp h
      | snippet => simp only [uN] at h; cases E.pure_ok h; trivial
      | const => simp only [uN] at h; cases E.pure_ok h; trivial
      | state => simp only [uN] at h; cases E.pure_ok h; trivial
    · cases hs with
      | mk h1 h2 =>
        simp only [uF] at h
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h4 := (hl.opened h1).below hb
        refine ⟨fun c hc hc' => ?_, i1 _ _ _ _ _ _ h2 hl hw h4 hp.2 h3⟩
        rcases update_owned h3 c hc with h5 | h5
        · exact hp.1 c h5 hc'
        · have := h4 c hc'; omega
    · cases envs' with
      | nil => simp only [uFs] at h; cases h; trivial
      | cons e es =>
        cases hs with
        | nil => simp only [uFs] at h; exact (mount_sep (n + 1)).2.2.2 _ _ _ _ _ hw hb h
        | cons h1 h2 =>
          simp only [uFs] at h
          obtain ⟨rfl, ha⟩ := ha
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨_, a2, a3⟩ := (update_shows n h0).2.2.1 _ _ _ _ _ _ h1 hl hw (hb _ (.head _)) h3
          exact ⟨i3 _ _ _ _ _ _ h1 hl hw (hb _ (.head _)) hp.1 h3,
            i4 _ _ _ _ _ _ _ h2 ha (hl.ext a2) a3 (fun e hm => (hb e (.tail _ hm)).ext a2) hp.2 h4⟩
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) → Sep x' := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨(mount_sep n).2.2.1 _ _ (st.destroy ks) _ _ hw hb h3, trivial⟩
      simp only [uSlot] at h
      split at h
      · rename_i k
        split at h
        · rename_i he
          obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact ⟨i3 _ _ _ _ _ _ (hs he k rfl) hl hw hb hp.1 h3, trivial⟩
        · exact fresh h
      · exact fresh h

theorem reach_sep {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (h : Reach O env ns st0 x st) : Sep x := by
  induction h with
  | mount hm => exact (mount_sep _).2.2.1 _ _ _ _ _ hw0 hb0 hm
  | flush ws hr hu ih =>
    obtain ⟨h1, h2, h3⟩ := reach_shows hw0 hb0 hr
    exact (update_sep _ _).2.2.1 _ _ _ _ _ _ h1 (write_later _ ws) (write_wf h2 ws)
      (fun c hc => by rw [write_length]; exact h3 c hc) ih hu
end

theorem SepL.mem : ∀ {xs : List (In V)} {x : In V}, SepL xs → x ∈ xs → Sep x
  | _ :: _, _, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact SepL.mem h.2 hm

theorem frag_sep {h : Hp V} {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hf : Frag h ns x E N K) : Sep x → ∀ c ∈ ownedL K, c ∉ envCells E := by
  induction hf with
  | here => exact fun hs => hs.1
  | el _ h2 _ ih =>
    intro hs
    have h3 := SepL.mem hs.2 (List.mem_of_getElem? h2)
    exact ih h3
  | ifb _ h2 _ ih | render _ h2 _ _ ih => exact fun hs => ih (hs.2.mem (List.mem_of_getElem? h2)).1
  | each _ h2 hm _ ih =>
    exact fun hs => ih (SepL.mem (show SepL _ from hs.2.mem (List.mem_of_getElem? h2)) hm)

/-! ## What an instance sees -/

mutual
/-- The snippets that an instance shows, at any depth. -/
def shown : In V → List Nat
  | .el _ _ _ _ _ k => shown k
  | .blk key ks => (match key with | 0 => [] | i + 1 => [i]) ++ shownL ks
  | .fr _ _ ks => shownL ks
  | _ => []
/-- `shown` for a list of instances. -/
def shownL : List (In V) → List Nat
  | [] => []
  | x :: xs => shown x ++ shownL xs
end

/-- A state cell that an instance `x` in the scope `env` can see: one that is visible in `env`, one of
    its own, or one that is visible in the scope that a snippet it shows closes over. (The branch 1 of an
    if block has the key of the snippet 0; this only adds a scope.) -/
def Source (h : Hp V) (env : Env V) (own sn : List Nat) (c : Nat) : Prop :=
  c ∈ envCells env ∨ c ∈ own ∨ ∃ i ∈ sn, ∃ s, h.snips[i]? = some s ∧ c ∈ envCells s.env

theorem Source.mono {h : Hp V} {env : Env V} {own own' sn sn' : List Nat} {c : Nat}
    (hs : Source h env own sn c) (h1 : ∀ c ∈ own, c ∈ own') (h2 : ∀ i ∈ sn, i ∈ sn') :
    Source h env own' sn' c := by
  rcases hs with hs | hs | ⟨i, hi, hs⟩
  · exact .inl hs
  · exact .inr (.inl (h1 c hs))
  · exact .inr (.inr ⟨i, h2 i hi, hs⟩)

mutual
theorem visN {h : Hp V} : ∀ {env : Env V} {nd : Nd V} {x : In V}, ShN O h env nd x →
    ∀ c ∈ vis x, Source h env (owned x) (shown x) c
  | _, _, _, .text _, c, hc => by cases hc
  | _, _, _, .el _ h2, c, hc => visF h2 c hc
  | _, _, _, .ifb _ h2, c, hc => (visF h2 c (by simpa [vis, visL] using hc)).mono
      (by simp [owned, ownedL]) (by simp only [shown, shownL]; intro i hi; simp [hi])
  | _, _, _, .each _ h2, c, hc => by
    obtain ⟨e, he, hs⟩ := visFs h2 c hc
    exact (show Source _ _ _ _ _ from hs.elim (fun h => .inl (itemEnvs_cells O he c h)) .inr)
  | _, _, _, .render h1 h2, c, hc => by
    have hs := visF h2 c (by simpa [vis, visL] using hc)
    rcases hs with hs | hs
    · rcases paramScope_cells O _ _ _ _ c hs with hs | hs
      · exact .inl hs
      · exact .inr (.inr ⟨_, by simp [shown], _, (target_some h1).1, hs⟩)
    · exact (show Source _ _ _ _ _ from .inr hs).mono (by simp [owned, ownedL])
        (by simp only [shown, shownL]; intro i hi; simp [hi])
  | _, _, _, .empty _, c, hc => by cases hc
  | _, _, _, .snippet, c, hc => by cases hc
  | _, _, _, .const, c, hc => by cases hc
  | _, _, _, .state, c, hc => by cases hc
theorem visLs {h : Hp V} : ∀ {env : Env V} {ns : List (Nd V)} {xs : List (In V)}, ShL O h env ns xs →
    ∀ c ∈ visL xs, Source h env (ownedL xs) (shownL xs) c
  | _, _, _, .nil, c, hc => by cases hc
  | _, _, _, .cons h1 h2, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact (visN h1 c hc).mono (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
    · exact (visLs h2 c hc).mono (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
theorem visF {h : Hp V} : ∀ {env : Env V} {ns : List (Nd V)} {x : In V}, ShF O h env ns x →
    ∀ c ∈ vis x, Source h env (owned x) (shown x) c
  | _, _, _, .mk h1 h2, c, hc => by
    have hs : Source h _ _ _ c := (List.mem_append.mp hc).elim .inl (visLs h2 c)
    rcases hs with hs | hs
    · rcases h1.cells c hs with hs | hs
      · exact .inl hs
      · exact .inr (.inl (List.mem_append_left _ hs))
    · exact (show Source _ _ _ _ _ from .inr hs).mono (fun _ h => List.mem_append_right _ h) (fun _ h => h)
theorem visFs {h : Hp V} : ∀ {envs : List (Env V)} {ns : List (Nd V)} {xs : List (In V)},
    ShFs O h envs ns xs → ∀ c ∈ visL xs, ∃ e ∈ envs, Source h e (ownedL xs) (shownL xs) c
  | _, _, _, .nil, c, hc => by cases hc
  | _, _, _, .cons h1 h2, c, hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact ⟨_, .head _, (visF h1 c hc).mono (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_left _ h)⟩
    · obtain ⟨e, he, hs⟩ := visFs h2 c hc
      exact ⟨e, .tail _ he, hs.mono (fun _ h => List.mem_append_right _ h)
        (fun _ h => List.mem_append_right _ h)⟩
end

/-! ## The effects that run -/

/-- The effect of an event. -/
def Ev.id : Ev V → Nat
  | .run i _ | .stop i _ => i

mutual
theorem stops_ids : ∀ (x : In V), ∀ ev ∈ stops x, ev.id ∈ ids x
  | .text _ _, _, h | .none, _, h => by cases h
  | .el id tag a env acts k, ev, h => by
    rw [ids_el]
    simp only [stops, List.mem_append] at h
    rcases h with h | h
    · cases a with
      | none => cases h
      | some a =>
        obtain ⟨i, t, v⟩ := a
        cases List.mem_singleton.mp h
        simp [attIds, Ev.id]
    · have := stops_ids k ev h; simp [this]
  | .blk _ ks, ev, h | .fr _ _ ks, ev, h => stopsL_ids ks ev h
theorem stopsL_ids : ∀ (xs : List (In V)), ∀ ev ∈ stopsL xs, ev.id ∈ idsL xs
  | [], _, h => by cases h
  | x :: xs, ev, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (stops_ids x ev h)
    · exact List.mem_append_right _ (stopsL_ids xs ev h)
end

/-- The events of a step from `st` to `st'` are those of effects in `old`, or of effects created in the
    step; `next` does not go back. -/
def Runs (st st' : St V) (old : List Nat) : Prop :=
  st.next ≤ st'.next ∧ ∃ evs, st'.log = st.log ++ evs ∧ ∀ ev ∈ evs, ev.id ∈ old ∨ st.next ≤ ev.id

theorem Runs.refl (st : St V) (old : List Nat) : Runs st st old :=
  ⟨Nat.le_refl _, [], by simp, fun _ h => by cases h⟩

theorem Runs.trans {a b c : St V} {l m k : List Nat} (h : Runs a b l) (h' : Runs b c m)
    (h1 : ∀ i ∈ l, i ∈ k) (h2 : ∀ i ∈ m, i ∈ k) : Runs a c k := by
  obtain ⟨h3, e1, h4, h5⟩ := h
  obtain ⟨h6, e2, h7, h8⟩ := h'
  refine ⟨Nat.le_trans h3 h6, e1 ++ e2, by rw [h7, h4, List.append_assoc], fun ev hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact (h5 ev hm).imp (h1 _) id
  · exact (h8 ev hm).imp (h2 _) (Nat.le_trans h3)

theorem Runs.append {a b c : St V} {l m : List Nat} (h : Runs a b l) (h' : Runs b c m) :
    Runs a c (l ++ m) :=
  h.trans h' (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)

theorem Runs.mono {a b : St V} {l k : List Nat} (h : Runs a b l) (h1 : ∀ i ∈ l, i ∈ k) : Runs a b k :=
  (h.trans (.refl b []) h1 (fun _ h => by cases h))

theorem runs_same {st st' : St V} (h1 : st.next ≤ st'.next) (h2 : st'.log = st.log) (old : List Nat) :
    Runs st st' old := ⟨h1, [], by simp [h2], fun _ h => by cases h⟩

theorem destroy_runs (st : St V) (xs : List (In V)) : Runs st (st.destroy xs) (idsL xs) :=
  ⟨Nat.le_refl _, stopsL xs, rfl, fun ev h => .inl (stopsL_ids xs ev h)⟩

theorem attach_runs {env : Env V} {att : Option (Rd V V)} {st st' : St V}
    {a : Option (Nat × List (Sg V) × V)} (h : attach O env att st = .ok (a, st')) : Runs st st' [] := by
  cases att with
  | none => cases h; exact .refl _ _
  | some e =>
    simp only [attach] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨Nat.le_succ _, [.run st.next v], rfl, fun ev h => ?_⟩
    cases List.mem_singleton.mp h
    exact .inr (Nat.le_refl _)

theorem mount_runs (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mL O n env ns st = .ok (xs, st') → Runs st st' []) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V),
      mN O n env nd st = .ok (x, st') → Runs st st' []) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V),
      mF O n env ns st = .ok (x, st') → Runs st st' []) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mFs O n envs ns st = .ok (xs, st') → Runs st st' []) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs h => ?_, fun env nd st st' x h => ?_,
      fun env ns st st' x h => ?_, fun envs ns st st' xs h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; exact .refl _ _
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i2 _ _ _ _ _ h1).append (i1 _ _ _ _ _ h2)
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact runs_same (st' := { st with next := st.next + 1 }) (Nat.le_succ st.next) rfl _
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h3 : Runs st { st with next := st.next + 1 } [] :=
          runs_same (st' := { st with next := st.next + 1 }) (Nat.le_succ st.next) rfl _
        exact h3.append ((attach_runs h1).append (i3 _ _ _ _ _ h2))
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i3 _ _ _ _ _ h2
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ h2
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨r, h1, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; exact .refl _ _
        | some r =>
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact i3 _ _ _ _ _ h2
      | snippet => simp only [mN] at h; cases E.pure_ok h; exact .refl _ _
      | const => simp only [mN] at h; cases E.pure_ok h; exact .refl _ _
      | state => simp only [mN] at h; cases E.pure_ok h; exact .refl _ _
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      have h3 := i1 _ _ _ _ _ h2
      exact h3
    · cases envs with
      | nil => simp only [mFs] at h; cases h; exact .refl _ _
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i3 _ _ _ _ _ h1).append (i4 _ _ _ _ _ h2)

section
variable [DecidableEq V]

theorem reattach_runs {env : Env V} {att : Option (Rd V V)} {a a' : Option (Nat × List (Sg V) × V)}
    {st st' : St V} (h : reattach O env att a st = .ok (a', st')) : Runs st st' (attIds a) := by
  unfold reattach at h
  split at h
  · rename_i i t w
    obtain ⟨v, _, h⟩ := E.bind_ok h
    split at h <;> cases E.pure_ok h
    · exact .refl _ _
    · refine ⟨Nat.le_refl _, _, rfl, fun ev hm => .inl ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [Ev.id, attIds]
  · cases h; exact .refl _ _

/-- **The effects of a flush**: they are effects of the instance, or effects that the flush creates. -/
theorem update_events (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uL O n env ns xs st = .ok (xs', st') → Runs st st' (idsL xs)) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
      uN O n env nd x st = .ok (x', st') → Runs st st' (ids x)) ∧
    (∀ (ns : List (Nd V)) (x x' : In V) (st st' : St V),
      uF O n ns x st = .ok (x', st') → Runs st st' (ids x)) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uFs O n envs ns xs st = .ok (xs', st') → Runs st st' (idsL xs)) ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      uSlot O n key ks key' env ns st = .ok (x', st') → Runs st st' (idsL ks)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' h => ?_, fun env nd x x' st st' h => ?_,
      fun ns x x' st st' h => ?_, fun envs ns xs xs' st st' h => ?_,
      fun key key' env ns ks x' st st' h => ?_⟩
    · cases ns <;> cases xs <;> simp only [uL] at h
      · cases h; exact .refl _ _
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i2 _ _ _ _ _ _ h3).append (i1 _ _ _ _ _ _ h4)
    · simp only [uN] at h
      split at h
      · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .refl _ _
      · obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [ids_el]
        exact ((reattach_runs h3).append (i3 _ _ _ _ _ h4)).mono (fun _ h => List.mem_append_right _ h)
      · obtain ⟨v, _, h⟩ := E.bind_ok h; exact i5 _ _ _ _ _ _ _ _ h
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h; exact i4 _ _ _ _ _ _ h4
      · obtain ⟨r, _, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          split
          · exact .refl _ _
          · exact destroy_runs _ _
        | some r => exact i5 _ _ _ _ _ _ _ _ h
      · cases E.pure_ok h; exact .refl _ _
      · cases E.pure_ok h; exact .refl _ _
      · cases E.pure_ok h; exact .refl _ _
      · cases h
    · cases x <;> simp only [uF] at h
      case fr =>
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i1 _ _ _ _ _ _ h3
      all_goals cases h
    · cases envs with
      | nil => simp only [uFs] at h; cases h; exact destroy_runs _ _
      | cons e es =>
        cases xs with
        | nil => simp only [uFs] at h; exact (mount_runs (n + 1)).2.2.2 _ _ _ _ _ h
        | cons x xs =>
          simp only [uFs] at h
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact (i3 _ _ _ _ _ h3).append (i4 _ _ _ _ _ _ h4)
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) → Runs st st' (idsL ks) := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (destroy_runs st ks).trans ((mount_runs n).2.2.1 _ _ _ _ _ h3) (fun _ h => h)
          (fun _ h => by cases h)
      simp only [uSlot] at h
      split at h
      · split at h
        · obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simpa only [idsL, List.append_nil] using i3 _ _ _ _ _ h3
        · exact fresh h
      · exact fresh h

/-- A flush of a fragment leaves the node number `j` as it is, and runs no effect of it, when the state
    cells that the node and the scope see have the values that it shows. -/
theorem uL_unaffected (h0 : Hp V) (y : In V) : ∀ (n : Nat) {env : Env V} {ns : List (Nd V)}
    {xs xs' : List (In V)} {st st' : St V} {j : Nat}, ShL O h0 env ns xs → Later h0 st.toHp →
    Wf st.toHp → Below st.toHp env → (idsL xs).Nodup → (∀ i ∈ ids y, i < st.next) → xs[j]? = some y →
    (∀ c ∈ envCells env ++ vis y, c < st.cells.length ∧ st.cells[c]? = h0.cells[c]?) → uL O n env ns xs st = .ok (xs', st') →
    xs'[j]? = some y ∧ ∃ evs, st'.log = st.log ++ evs ∧ ∀ ev ∈ evs, ev.id ∉ ids y
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp only [uL] at h; cases h
  | n + 1, env, ns, xs, xs', st, st', j, hs, hl, hw, hb, hn, hi, hj, hc, h => by
    cases hs with
    | nil => simp at hj
    | @cons _ nd ns x xs h1 h2 =>
      simp only [uL] at h
      obtain ⟨⟨x1, st1⟩, h3, h⟩ := E.bind_ok h
      obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨_, a2, a3⟩ := (update_shows n h0).2.1 _ _ _ _ _ _ h1 hl hw hb h3
      have hd := (List.nodup_append.mp (show (ids x ++ idsL xs).Nodup from hn)).2.2
      obtain ⟨b1, e1, b2, b3⟩ := (update_events n).2.1 _ _ _ _ _ _ h3
      have b1 : st.next ≤ st1.next := b1
      obtain ⟨b4, e2, b5, b6⟩ := (update_events n).1 _ _ _ _ _ _ h4
      cases j with
      | zero =>
        simp at hj; subst hj
        obtain ⟨rfl, rfl⟩ := (update_same n h0).2.1 _ _ _ _ _ _ h1 hl (fun c h => (hc c h).2) h3
        refine ⟨by simp, e2, b5, fun ev hm hm' => ?_⟩
        rcases b6 ev hm with h | h
        · exact hd _ hm' _ h rfl
        · have := hi _ hm'
          have h : st1.next ≤ ev.id := h
          omega
      | succ j =>
        simp at hj
        have hy := (idsL_get (List.mem_of_getElem? hj)).subset
        have hc1 : ∀ c ∈ envCells env ++ vis y, c < st1.cells.length ∧ st1.cells[c]? = h0.cells[c]? :=
          fun c hm => by
            obtain ⟨h5, h6⟩ := hc c hm
            exact ⟨Nat.lt_of_lt_of_le h5 a2.le, by rw [← a2.cell h5, h6]⟩
        obtain ⟨c1, e3, c2, c3⟩ := uL_unaffected h0 y n h2 (hl.ext a2) a3 (hb.ext a2)
          (List.nodup_append.mp (show (ids x ++ idsL xs).Nodup from hn)).2.1
          (fun i hm => Nat.lt_of_lt_of_le (hi i hm) b1) hj hc1 h4
        · refine ⟨by simpa using c1, e1 ++ e3, by rw [c2, b2, List.append_assoc], fun ev hm hm' => ?_⟩
          rcases List.mem_append.mp hm with hm | hm
          · rcases b3 ev hm with h | h
            · exact hd _ h _ (hy hm') rfl
            · have := hi _ hm'; omega
          · exact c3 ev hm hm'

omit [DecidableEq V] in
theorem write_get (st : St V) (ws : List (Nat × V)) {c : Nat} (hc : ∀ w ∈ ws, w.1 ≠ c) :
    (st.write ws).cells[c]? = st.cells[c]? := by
  simp only [St.write]
  generalize st.cells = σ
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih (fun w' h => hc w' (.tail _ h)), List.getElem?_set_ne (hc w (.head _))]

/-- **[snippet.render.instances]**, independent state and effects. `x` and `y` are two different nodes of a
    fragment of a reachable instance, for example two render tags, which can show the same snippet. An event
    handler assigns any values to state cells that declaration tags created in `x`. Then a flush of the
    fragment leaves `y` as it is, with its DOM and its scopes; no effect in `y` runs, and the state of `y`
    has the values that it had. The hypothesis `hc` is that `y` shows no snippet that closes over the
    assigned state, which a program can have only when it passes a snippet declared in `x` out of `x`:
    nothing else in `y` can see the state of `x`, which is a part of the theorem. -/
theorem state_separate {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {r : In V} {st : St V} (hr : Reach O env ns st0 r st)
    {E : Env V} {N : List (Nd V)} {K : List (In V)} (hf : Frag st.toHp ns r E N K) {i j : Nat} {x y : In V}
    (hij : i ≠ j) (hx : K[i]? = some x) (hy : K[j]? = some y) {ws : List (Nat × V)}
    (hws : ∀ w ∈ ws, w.1 ∈ owned x)
    (hc : ∀ w ∈ ws, ∀ i ∈ shown y, ∀ s, st.snips[i]? = some s → w.1 ∉ envCells s.env)
    {n : Nat} {K' : List (In V)} {st' : St V} (hu : uL O n E N K (st.write ws) = .ok (K', st')) :
    K'[j]? = some y ∧ (∃ evs, st'.log = st.log ++ evs ∧ ∀ ev ∈ evs, ev.id ∉ ids y) ∧
      ∀ c ∈ owned y, st'.cells[c]? = st.cells[c]? := by
  obtain ⟨h1, h2, h3⟩ := reach_shows hw0 hb0 hr
  obtain ⟨h4, h5⟩ := frag_shows h2 hf h1 h3
  obtain ⟨_, _, h6⟩ := instances_separate hr
  obtain ⟨_, h7⟩ := h6 hf hij hx hy
  obtain ⟨h8, h9⟩ := reach_distinct hr
  obtain ⟨h10, h11⟩ := frag_sub hf
  have h12 := frag_sep hf (reach_sep hw0 hb0 hr)
  have hyK := (idsL_get (List.mem_of_getElem? hy)).trans h10
  have hyO := (ownedL_get (List.mem_of_getElem? hy)).trans h11
  have hlt : j < N.length := by
    rw [h4.length]; exact (List.getElem?_eq_some_iff.mp hy).1
  have hN := h4.get (List.getElem?_eq_getElem hlt) hy
  have hE : ∀ w ∈ ws, w.1 ∉ envCells E := fun w hw =>
    h12 _ ((ownedL_get (List.mem_of_getElem? hx)).subset (hws w hw))
  have hsee : ∀ c ∈ envCells E ++ vis y, c < st.cells.length ∧ ∀ w ∈ ws, w.1 ≠ c := by
    intro c hm
    have hs : Source st.toHp E (owned y) (shown y) c :=
      (List.mem_append.mp hm).elim .inl (visN hN c)
    rcases hs with hs | hs | ⟨i, hi, s, hs, hs'⟩
    · exact ⟨h5 c hs, fun w hw e => hE w hw (e ▸ hs)⟩
    · exact ⟨h9.2 c (hyO.subset hs), fun w hw e => h7 _ (hws w hw) (e ▸ hs)⟩
    · exact ⟨h2 s (List.mem_of_getElem? hs) c hs', fun w hw e => hc w hw i hi s hs (e ▸ hs')⟩
  have hb : Below (st.write ws).toHp E := fun c hc => by rw [write_length]; exact h5 c hc
  obtain ⟨a1, a2⟩ := uL_unaffected st.toHp y n h4 (write_later st ws) (write_wf h2 ws) hb
    (h10.nodup h8.1) (fun i hi => h8.2 i (hyK.subset hi)) hy (fun c hm => by
      obtain ⟨b1, b2⟩ := hsee c hm
      exact ⟨by rw [write_length]; exact b1, write_get st ws b2⟩) hu
  refine ⟨a1, a2, fun c hm => ?_⟩
  obtain ⟨_, b2, _⟩ := (update_shows n st.toHp).1 _ _ _ _ _ _ h4 (write_later st ws) (write_wf h2 ws) hb hu
  have b3 := h9.2 c (hyO.subset hm)
  rw [← b2.cell (by rw [write_length]; exact b3), write_get st ws (fun w hw e => h7 _ (hws w hw) (e ▸ hm))]

end

/-! ## The server -/

theorem viewL_one (key : Nat) (k : In V) : view (.blk key [k]) = view k := by simp [view, viewL]

theorem attach_hp {env : Env V} {att : Option (Rd V V)} {st st' : St V}
    {a : Option (Nat × List (Sg V) × V)} (h : attach O env att st = .ok (a, st')) : st'.toHp = st.toHp :=
  (attach_spec h).1

/-- **The server output is the DOM that the client creates** (sec-ssr, snippet.server, render.server): for
    every template in every scope and store that the client instantiates, the server succeeds, creates the
    same state cells and snippets, and outputs the text and the elements of the instance. -/
theorem mount_server (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mL O n env ns st = .ok (xs, st') → sL O n env ns st.toHp = .ok (viewL xs, st'.toHp)) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V),
      mN O n env nd st = .ok (x, st') → sN O n env nd st.toHp = .ok (view x, st'.toHp)) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V),
      mF O n env ns st = .ok (x, st') → sF O n env ns st.toHp = .ok (view x, st'.toHp)) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mFs O n envs ns st = .ok (xs, st') → sFs O n envs ns st.toHp = .ok (viewL xs, st'.toHp)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs h => ?_, fun env nd st st' x h => ?_,
      fun env ns st st' x h => ?_, fun envs ns st st' xs h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; rfl
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [sL, i2 _ _ _ _ _ h1, i1 _ _ _ _ _ h2, bind, Except.bind, pure, Except.pure, viewL]
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [sN, h1, bind, Except.bind, pure, Except.pure, view]
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h3 := i3 _ _ _ _ _ h2
        have h4 := attach_hp h1
        simp only at h3 h4
        rw [h4] at h3
        simp only [sN, h3, bind, Except.bind, pure, Except.pure, view]
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [sN, h1, i3 _ _ _ _ _ h2, bind, Except.bind, viewL_one]
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [sN, h1, i4 _ _ _ _ _ h2, bind, Except.bind, view]
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨r, h1, h⟩ := E.bind_ok h
        cases r with
        | none =>
          cases E.pure_ok h
          simp only [sN, h1, bind, Except.bind, pure, Except.pure, view, viewL]
        | some r =>
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [sN, h1, i3 _ _ _ _ _ h2, bind, Except.bind, viewL_one]
      | snippet => simp only [mN] at h; cases E.pure_ok h; rfl
      | const => simp only [mN] at h; cases E.pure_ok h; rfl
      | state => simp only [mN] at h; cases E.pure_ok h; rfl
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      simp only [sF, h1, bind, Except.bind, view]
      exact i1 _ _ _ _ _ h2
    · cases envs with
      | nil => simp only [mFs] at h; cases h; rfl
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        simp only [sFs, i3 _ _ _ _ _ h1, i4 _ _ _ _ _ h2, bind, Except.bind, pure, Except.pure, viewL]

theorem sL_split (n : Nat) {env : Env V} {nd : Nd V} {post : List (Nd V)} : ∀ (pre : List (Nd V)) {h h' : Hp V}
    {out : List Ht}, sL O n env (pre ++ nd :: post) h = .ok (out, h') →
    ∃ m a b c h1 h2, out = a ++ (b ++ c) ∧ sL O n env pre h = .ok (a, h1) ∧
      sN O m env nd h1 = .ok (b, h2) ∧ sL O m env post h2 = .ok (c, h') := by
  induction n with
  | zero => intro pre _ _ _ h; simp only [sL] at h; cases h
  | succ n ih =>
    intro pre h h' out hs
    cases pre with
    | nil =>
      simp only [List.nil_append, sL] at hs
      obtain ⟨⟨a, h1⟩, h2, hs⟩ := E.bind_ok hs
      obtain ⟨⟨b, h3⟩, h4, hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      exact ⟨n, [], a, b, h, h1, rfl, by simp only [sL], h2, h4⟩
    | cons p pre =>
      simp only [List.cons_append, sL] at hs
      obtain ⟨⟨a, h1⟩, h2, hs⟩ := E.bind_ok hs
      obtain ⟨⟨b, h3⟩, h4, hs⟩ := E.bind_ok hs
      cases E.pure_ok hs
      obtain ⟨m, a', b', c', k1, k2, rfl, k3, k4, k5⟩ := ih pre h4
      exact ⟨m, a ++ a', b', c', k1, k2, by simp,
        by simp only [sL, h2, k3, bind, Except.bind, pure, Except.pure], k4, k5⟩

/-- **[render.server], [snippet.server]**: the server output of a fragment with a render tag is the output of
    the nodes before the tag, then the output `b` of the tag, then the output of the nodes after it. When the
    callee, any expression, evaluates to a snippet, `b` is the output of the body of this snippet in the
    snippet scope of the arguments (sec-rendersnippet: `param_value` for a parameter that is an
    identifier, `param_read` with default values and destructuring patterns); for an optional tag whose
    callee is nullish it is empty. -/
theorem server_tag {n : Nat} {E : Env V} {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool}
    {args : List (Rd V V)} {h h' : Hp V} {out : List Ht}
    (hs : sL O n E (pre ++ .render callee opt args :: post) h = .ok (out, h')) :
    ∃ m a b c h1 h2, out = a ++ (b ++ c) ∧ sL O n E pre h = .ok (a, h1) ∧ sL O m E post h2 = .ok (c, h') ∧
      ∃ v, (eval O h1.cells E callee).2 = .ok v ∧
        ((∃ i s m', O.snip? v = some i ∧ h1.snips[i]? = some s ∧
            sF O m' (paramScope O E s.params args s.env) s.body h1 = .ok (b, h2)) ∨
          (O.snip? v = none ∧ opt = true ∧ O.nullish v = true ∧ b = [] ∧ h2 = h1)) := by
  obtain ⟨m, a, b, c, h1, h2, h3, h4, h5, h6⟩ := sL_split n pre hs
  refine ⟨m, a, b, c, h1, h2, h3, h4, h6, ?_⟩
  cases m with
  | zero => simp only [sN] at h5; cases h5
  | succ m =>
    simp only [sN] at h5
    obtain ⟨r, h7, h5⟩ := SvelteRender.E.bind_ok h5
    cases r with
    | none =>
      cases SvelteRender.E.pure_ok h5
      obtain ⟨v, k1, k2, k3, k4⟩ := target_none h7
      exact ⟨v, k1, .inr ⟨k2, k3, k4, rfl, rfl⟩⟩
    | some r =>
      obtain ⟨i, s⟩ := r
      obtain ⟨k1, v, k2, k3⟩ := target_some h7
      exact ⟨v, k2, .inl ⟨i, s, m, k3, k1, h5⟩⟩

/-- **[render.server], [snippet.server]**, the content of the output: when the client instantiates the
    component, the server output of the component is the DOM of an instance `x` in which every render tag
    whose callee evaluates to a snippet shows the body of this snippet with the parameters bound to the
    arguments, at the position of the tag: `tag_renders` for the instance whose DOM the server writes. -/
theorem server_client {n : Nat} {env : Env V} {ns : List (Nd V)} {st0 st : St V} {x : In V}
    (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env) (hm : mF O n env ns st0 = .ok (x, st)) :
    sF O n env ns st0.toHp = .ok (view x, st.toHp) ∧
      ∀ {E : Env V} {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
        {K : List (In V)}, Frag st.toHp ns x E (pre ++ .render callee opt args :: post) K →
        ∀ {v : V}, (eval O st.cells E callee).2 = .ok v → ∀ {i : Nat}, O.snip? v = some i →
        ∃ s before k after, st.snips[i]? = some s ∧
          viewL K = viewL before ++ (view k ++ viewL after) ∧
          ShL O st.toHp E pre before ∧ ShL O st.toHp E post after ∧
          ShF O st.toHp (paramScope O E s.params args s.env) s.body k := by
  refine ⟨(mount_server n).2.2.1 _ _ _ _ _ hm, fun hf v hv i hi => ?_⟩
  obtain ⟨a1, a2, a3⟩ := (mount_shows n).2.2.1 _ _ _ _ _ hw0 hb0 hm
  obtain ⟨s, bf, k, af, h1, _, h2, h3, h4, h5⟩ := tag_shown a1 a3 (hb0.ext a2) hf hv hi
  exact ⟨s, bf, k, af, h1, h4, h2, h3, h5⟩

end SvelteRender.Pkg10TemplateTags06
