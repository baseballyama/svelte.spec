/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the effects in the bodies of rendered snippets really
  run (sec-runeffect).

  `ShF` says that the record of every attachment has the present value of its expression, and `update_events`
  that a flush runs no other effects than those of the instance. Here the record is connected with the log:

  * `reach_logged`: in every reachable instance, the last thing that every attachment did is a run with the
    value of its record;
  * `effect_current`: so the last run of every attachment had the present value of its expression, for
    example of a parameter of the snippet (snippet.params.reactive).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Flush

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-- The effect of an attachment and the value of its last run, as recorded in the instance. -/
def attRuns (a : Option (Nat × List (Sg V) × V)) : List (Nat × V) :=
  match a with | some (i, _, v) => [(i, v)] | none => []

mutual
/-- The attachments of an instance, at any depth, each with the value of its record. -/
def atts : In V → List (Nat × V)
  | .text _ _ => []
  | .el _ _ a _ _ k => attRuns a ++ atts k
  | .blk _ ks => attsL ks
  | .fr _ _ ks => attsL ks
  | .none => []
/-- `atts` for a list of instances. -/
def attsL : List (In V) → List (Nat × V)
  | [] => []
  | x :: xs => atts x ++ attsL xs
end

/-- For each effect and value of `l`: the last event of the effect in the log is a run with this value, so it
    has run, and has not been torn down since. -/
def Logged (st : St V) (l : List (Nat × V)) : Prop :=
  ∀ p ∈ l, ∃ a b, st.log = a ++ .run p.1 p.2 :: b ∧ ∀ ev ∈ b, ev.id ≠ p.1

theorem Logged.nil (st : St V) : Logged st [] := fun _ h => by cases h

theorem Logged.append {st : St V} {l m : List (Nat × V)} (h : Logged st l) (h' : Logged st m) :
    Logged st (l ++ m) := fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

theorem Logged.left {st : St V} {l m : List (Nat × V)} (h : Logged st (l ++ m)) : Logged st l :=
  fun p hp => h p (List.mem_append_left _ hp)

theorem Logged.right {st : St V} {l m : List (Nat × V)} (h : Logged st (l ++ m)) : Logged st m :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem Logged.quiet {st st' : St V} {l : List (Nat × V)} {m : List Nat} (h : Logged st l)
    (hq : Quiet st st' m) (hm : ∀ p ∈ l, p.1 ∈ m) : Logged st' l := by
  intro p hp
  obtain ⟨a, b, h1, h2⟩ := h p hp
  obtain ⟨_, evs, h3, h4⟩ := hq
  refine ⟨a, b ++ evs, by rw [h3, h1]; simp, fun ev he e => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact h2 ev he e
  · exact h4 ev he (e ▸ hm p hp)

theorem attRuns_ids (a : Option (Nat × List (Sg V) × V)) : ∀ p ∈ attRuns a, p.1 ∈ attIds a := by
  intro p hp
  cases a with
  | none => cases hp
  | some a => cases List.mem_singleton.mp hp; exact .head _

mutual
theorem atts_ids : ∀ (x : In V), ∀ p ∈ atts x, p.1 ∈ ids x
  | .text _ _, _, h | .none, _, h => by cases h
  | .el id tag a env acts k, p, h => by
    rw [ids_el]
    rcases List.mem_append.mp h with h | h
    · simp [attRuns_ids a p h]
    · simp [atts_ids k p h]
  | .blk _ ks, p, h | .fr _ _ ks, p, h => attsL_ids ks p h
theorem attsL_ids : ∀ (xs : List (In V)), ∀ p ∈ attsL xs, p.1 ∈ idsL xs
  | [], _, h => by cases h
  | x :: xs, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (atts_ids x p h)
    · exact List.mem_append_right _ (attsL_ids xs p h)
end

theorem atts_one (key : Nat) (k : In V) : atts (.blk key [k]) = atts k := by simp [atts, attsL]

/-- What was logged stays logged while only new effects are created. -/
theorem Logged.mount {st st' : St V} {l : List (Nat × V)} {m : List Nat} (h : Logged st l)
    (hr : Runs st st' []) (hm : ∀ p ∈ l, p.1 ∈ m) (hl : ∀ i ∈ m, i < st.next) : Logged st' l :=
  h.quiet (hr.quiet (fun _ h => by cases h) hl) hm

theorem attach_logged {env : Env V} {att : Option (Rd V V)} {st st' : St V}
    {a : Option (Nat × List (Sg V) × V)} (h : attach O env att st = .ok (a, st')) :
    Logged st' (attRuns a) := by
  cases att with
  | none => cases h; exact .nil _
  | some e =>
    simp only [attach] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro p hp
    cases List.mem_singleton.mp hp
    exact ⟨st.log, [], rfl, fun _ h => by cases h⟩

/-- An instantiation runs every attachment that it creates (sec-createeffect). -/
theorem mount_logged (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mL O n env ns st = .ok (xs, st') → Logged st' (attsL xs)) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V),
      mN O n env nd st = .ok (x, st') → Logged st' (atts x)) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V),
      mF O n env ns st = .ok (x, st') → Logged st' (atts x)) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      mFs O n envs ns st = .ok (xs, st') → Logged st' (attsL xs)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs h => ?_, fun env nd st st' x h => ?_,
      fun env ns st st' x h => ?_, fun envs ns st st' xs h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; exact .nil _
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ((i2 _ _ _ _ _ h1).mount ((mount_runs n).1 _ _ _ _ _ h2) (atts_ids x)
          (fun i hi => (((mount_new n).2.1 _ _ _ _ _ h1).1.mem i hi).2)).append (i1 _ _ _ _ _ h2)
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .nil _
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ((attach_logged h1).mount ((mount_runs n).2.2.1 _ _ _ _ _ h2) (attRuns_ids a)
          (fun i hi => ((attach_new h1).1.mem i hi).2)).append (i3 _ _ _ _ _ h2)
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [atts_one]; exact i3 _ _ _ _ _ h2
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
        | none => cases E.pure_ok h; exact .nil _
        | some r =>
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          rw [atts_one]; exact i3 _ _ _ _ _ h2
      | snippet => simp only [mN] at h; cases E.pure_ok h; exact .nil _
      | const => simp only [mN] at h; cases E.pure_ok h; exact .nil _
      | state => simp only [mN] at h; cases E.pure_ok h; exact .nil _
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact i1 _ _ _ _ _ h2
    · cases envs with
      | nil => simp only [mFs] at h; cases h; exact .nil _
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ((i3 _ _ _ _ _ h1).mount ((mount_runs n).2.2.2 _ _ _ _ _ h2) (atts_ids x)
          (fun i hi => (((mount_new n).2.2.1 _ _ _ _ _ h1).1.mem i hi).2)).append (i4 _ _ _ _ _ h2)

section
variable [DecidableEq V]

theorem reattach_logged {env : Env V} {att : Option (Rd V V)} {a a' : Option (Nat × List (Sg V) × V)}
    {st st' : St V} (hl : Logged st (attRuns a)) (h : reattach O env att a st = .ok (a', st')) :
    Logged st' (attRuns a') := by
  unfold reattach at h
  split at h
  · rename_i e i t w
    obtain ⟨v, _, h⟩ := E.bind_ok h
    split at h <;> cases E.pure_ok h
    · exact hl
    · intro p hp
      cases List.mem_singleton.mp hp
      exact ⟨st.log ++ [.stop i w], [], by simp, fun _ h => by cases h⟩
  · cases h; exact hl

/-- What a step from `st` to `st'` of an instance with the identities `l`, the state cells `m` and the
    attachments `as` gives: the attachments `as'` are logged after it. -/
def Logs (st st' : St V) (l m : List Nat) (as as' : List (Nat × V)) : Prop :=
  Used st.next l → Used st.cells.length m → Logged st as → Logged st' as'

omit [DecidableEq V] in
/-- Two steps after each other. -/
theorem Logs.append {a b c : St V} {l m l' m' k n : List Nat} {as as' bs bs' : List (Nat × V)}
    (h : Logs a b l m as as') (h' : Logs b c k n bs bs') (hk : Kept a b l m l' m') (r : Runs a b l)
    (r' : Runs b c k) (h1 : ∀ p ∈ as', p.1 ∈ l') (h2 : ∀ p ∈ bs, p.1 ∈ k) :
    Logs a c (l ++ k) (m ++ n) (as ++ bs) (as' ++ bs') := fun hl hm hg => by
  have hd := (List.nodup_append.mp hl.1).2.2
  obtain ⟨u1, u2⟩ := hk hl.left hm.left
  have g1 := h hl.left hm.left hg.left
  have g2 : Logged b bs := hg.right.quiet (r.quiet (fun i hi hi' => hd i hi i hi' rfl) hl.right.2) h2
  refine .append (g1.quiet (r'.quiet (l := l') (fun i hi hi' => ?_) (u1.used hl.left).2) h1)
    (h' (hl.right.mono u1.le) (hm.right.mono u2.le) g2)
  rcases u1.mem i hi' with h3 | h3
  · exact hd i h3 i hi rfl
  · have := hl.right.2 i hi; omega

/-- A flush runs every attachment again whose reads have changed, and creates no attachment without a run
    (sec-runeffect). -/
theorem update_logged (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uL O n env ns xs st = .ok (xs', st') → Logs st st' (idsL xs) (ownedL xs) (attsL xs) (attsL xs')) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
      uN O n env nd x st = .ok (x', st') → Logs st st' (ids x) (owned x) (atts x) (atts x')) ∧
    (∀ (ns : List (Nd V)) (x x' : In V) (st st' : St V),
      uF O n ns x st = .ok (x', st') → Logs st st' (ids x) (owned x) (atts x) (atts x')) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uFs O n envs ns xs st = .ok (xs', st') → Logs st st' (idsL xs) (ownedL xs) (attsL xs) (attsL xs')) ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      uSlot O n key ks key' env ns st = .ok (x', st') →
      Logs st st' (idsL ks) (ownedL ks) (attsL ks) (atts x')) := by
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
      · cases h; exact fun _ _ h => h
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact (i2 _ _ _ _ _ _ h3).append (i1 _ _ _ _ _ _ h4) ((update_new n).2.1 _ _ _ _ _ _ h3)
          ((update_events n).2.1 _ _ _ _ _ _ h3) ((update_events n).1 _ _ _ _ _ _ h4) (atts_ids _) (attsL_ids _)
    · simp only [uN] at h
      split at h
      · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact fun _ _ h => h
      · obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        intro hu hm hg
        rw [ids_el] at hu
        refine Logs.append (l := attIds _) (m := []) (l' := attIds _) (m' := []) (fun _ _ hg => reattach_logged hg h3)
          (i3 _ _ _ _ _ h4) (reattach_kept h3).2 (reattach_runs h3) ((update_events n).2.2.1 _ _ _ _ _ h4)
          (attRuns_ids _) (atts_ids _) hu.right hm hg
      · obtain ⟨v, _, h⟩ := E.bind_ok h; exact i5 _ _ _ _ _ _ _ _ h
      · obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact i4 _ _ _ _ _ _ h4
      · obtain ⟨r, _, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; exact fun _ _ _ => .nil _
        | some r => exact i5 _ _ _ _ _ _ _ _ h
      · cases E.pure_ok h; exact fun _ _ h => h
      · cases E.pure_ok h; exact fun _ _ h => h
      · cases E.pure_ok h; exact fun _ _ h => h
      · cases h
    · cases x <;> simp only [uF] at h
      case fr env own ks =>
        obtain ⟨⟨ks', st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact fun hu hm hg => i1 _ _ _ _ _ _ h3 hu (show Used _ (own ++ ownedL ks) from hm).right hg
      all_goals cases h
    · cases envs with
      | nil => simp only [uFs] at h; cases h; exact fun _ _ _ => .nil _
      | cons e es =>
        cases xs with
        | nil => simp only [uFs] at h; exact fun _ _ _ => (mount_logged (n + 1)).2.2.2 _ _ _ _ _ h
        | cons x xs =>
          simp only [uFs] at h
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact (i3 _ _ _ _ _ h3).append (i4 _ _ _ _ _ _ h4) ((update_new n).2.2.1 _ _ _ _ _ h3)
            ((update_events n).2.2.1 _ _ _ _ _ h3) ((update_events n).2.2.2.1 _ _ _ _ _ _ h4)
            (atts_ids _) (attsL_ids _)
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) → Logged st' (atts x') := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        rw [atts_one]
        exact (mount_logged n).2.2.1 _ _ _ _ _ h3
      simp only [uSlot] at h
      split at h
      · rename_i k
        split at h
        · obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          rw [atts_one]
          simpa only [idsL, ownedL, attsL, List.append_nil] using i3 _ _ _ _ _ h3
        · exact fun _ _ _ => fresh h
      · exact fun _ _ _ => fresh h

/-- **The effects have run**: in every reachable instance, the last event of every attachment is a run with
    the value of its record. -/
theorem reach_logged {env : Env V} {ns : List (Nd V)} {st0 : St V} {x : In V} {st : St V}
    (h : Reach O env ns st0 x st) : Logged st (atts x) := by
  induction h with
  | mount hm => exact (mount_logged _).2.2.1 _ _ _ _ _ hm
  | flush ws hr hu ih =>
    obtain ⟨h1, h2⟩ := reach_distinct hr
    exact (update_logged _).2.2.1 _ _ _ _ _ hu h1 (by rw [write_length]; exact h2) ih

omit [DecidableEq V] in
theorem attsL_get {xs : List (In V)} {x : In V} (h : x ∈ xs) : ∀ p ∈ atts x, p ∈ attsL xs := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    intro p hp
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (ih h p hp)

omit [DecidableEq V] in
theorem frag_atts {h : Hp V} {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hf : Frag h ns x E N K) : ∀ p ∈ attsL K, p ∈ atts x := by
  induction hf with
  | here => exact fun _ h => h
  | el _ h2 _ ih => exact fun p hp => attsL_get (List.mem_of_getElem? h2) p (List.mem_append_right _ (ih p hp))
  | ifb _ h2 _ ih | render _ h2 _ _ ih =>
    exact fun p hp => attsL_get (List.mem_of_getElem? h2) p (by rw [atts_one]; exact ih p hp)
  | each _ h2 hm _ ih =>
    exact fun p hp => attsL_get (List.mem_of_getElem? h2) p (attsL_get hm p (ih p hp))

/-- **[snippet.params.reactive], [snippet.render.instances]** for effects: in every fragment of every reachable
    instance, for example the body of a rendered snippet, an element with an attachment of the expression
    `e` has an effect `i` of its own, whose last event is a run with the value that `e` has now, with
    the present values of the parameters that `e` reads. -/
theorem effect_current {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (hr : Reach O env ns st0 x st)
    {E : Env V} {N : List (Nd V)} {K : List (In V)} (hf : Frag st.toHp ns x E N K) {j : Nat} {tag : String}
    {e : Rd V V} {acts : List (String × Rd V V)} {kids : List (Nd V)}
    (hj : N[j]? = some (.el tag (some e) acts kids)) :
    ∃ id i t v k a b, K[j]? = some (.el id tag (some (i, t, v)) E acts k) ∧
      (eval O st.cells E e).2 = .ok v ∧ st.log = a ++ .run i v :: b ∧ ∀ ev ∈ b, ev.id ≠ i := by
  obtain ⟨h1, h2, h3⟩ := reach_shows hw0 hb0 hr
  obtain ⟨h4, _⟩ := frag_shows h2 hf h1 h3
  have hlt : j < K.length := by rw [← h4.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hk := List.getElem?_eq_getElem hlt
  have h5 := h4.get hj hk
  generalize K[j] = y at hk h5
  cases h5 with
  | @el _ _ _ _ _ id a k h6 _ =>
    cases a with
    | none => cases h6
    | some a =>
      obtain ⟨i, t, v⟩ := a
      have h6 : eval O st.cells E e = (t, .ok v) := h6
      obtain ⟨l, b, h7, h8⟩ := reach_logged hr (i, v) (frag_atts hf _
        (attsL_get (List.mem_of_getElem? hk) _ (List.mem_append_left _ (.head _))))
      exact ⟨id, i, t, v, k, l, b, hk, by rw [h6], h7, h8⟩

end

end SvelteRender.Pkg10TemplateTags06
