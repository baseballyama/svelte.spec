/-
  Annex D.6 (SvelteRender), package 01-source-text-05: what holds in every state of a run
  (sec-component-structure-runtime, sec-svelte-modules-runtime).

  * `runItems_spec`: the evaluation of the statements of one script;
  * `evalModule_spec`, `evalModule_order`: the evaluation of a module and of the modules that it requests:
    each at most once, all of them, and dependencies first, unless they lead back to the module;
  * `Good R w`: the properties of the states between two operations; `good_run`: every run keeps them;
  * `Later R w w'`: what an operation leaves unchanged.
-/
import SvelteRender.Pkg01SourceText05Steps

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteRender.Pkg15Components03 (RP Blocks Ran Recorded)

/-! ## The trace -/

/-- The positions of the statements of the script of `s` that were evaluated, in order. -/
def itemsOf (s : Scope) (tr : List Tr) : List Nat :=
  tr.filterMap (fun t => match t with | .item s' k => if s' = s then some k else none | _ => none)

theorem itemsOf_append (s : Scope) (a b : List Tr) : itemsOf s (a ++ b) = itemsOf s a ++ itemsOf s b :=
  List.filterMap_append

theorem itemsOf_logs (s : Scope) {L : List Tr} (h : ∀ t ∈ L, ∃ v, t = .log v) : itemsOf s L = [] := by
  unfold itemsOf
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  obtain ⟨v, rfl⟩ := h t ht
  rfl

theorem itemsOf_outs (s : Scope) {L : List Tr} (h : ∀ t ∈ L, ∃ e v, t = .out e v) : itemsOf s L = [] := by
  unfold itemsOf
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  obtain ⟨e, v, rfl⟩ := h t ht
  rfl

theorem itemsOf_prefix {s : Scope} {A B L : List Tr} {t : Tr} (h : L = A ++ t :: B)
    (hL : itemsOf s L = []) : itemsOf s A = [] := by
  rw [h, itemsOf_append] at hL
  exact (List.append_eq_nil_iff.mp hL).1

/-- A place in an appended trace is in the first or in the second part. -/
theorem split_append {T L A B : List Tr} {t : Tr} (h : T ++ L = A ++ t :: B) :
    (∃ B', T = A ++ t :: B') ∨ ∃ A', A = T ++ A' ∧ L = A' ++ t :: B := by
  rcases List.append_eq_append_iff.mp h with ⟨A', h1, h2⟩ | ⟨C, h1, h2⟩
  · exact .inr ⟨A', h1, h2⟩
  · cases C with
    | nil => exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact .inl ⟨C, by rw [h1, h2.1]⟩

section
variable {R : Run}

/-! ## One script -/

/-- The evaluation of `n` statements of the script of `s`, from position `k`: each once, in order. -/
structure Items (R : Run) (s : Scope) (k n : Nat) (w w' : World) : Prop where
  gets : Gets R.graph w.st w'.st
  evald : w'.evald = w.evald
  cnt : w'.cnt = w.cnt
  shown : w'.shown = w.shown
  next : w.next ≤ w'.next
  tr : ∃ L, w'.tr = w.tr ++ L ∧ itemsOf s L = List.range' k n ∧ (∀ s', s' ≠ s → itemsOf s' L = []) ∧
    ∀ e v, Tr.out e v ∉ L
  only : ∀ c, ¬ Asg R c → (∀ j, k ≤ j → j < k + n → c ≠ R.cell s j) →
    w'.st.src.val c = w.st.src.val c

theorem runItem_steps (s : Scope) (k : Nat) (it : Item) (w : World) :
    Steps R (fun c => Asg R c ∨ c = R.cell s k) (w.emit (.item s k)) (runItem R s k it w) := by
  unfold runItem
  dsimp only
  split
  · split
    · exact .refl _
    · exact ((build_steps s [] _ _).1.trans ((store_steps _ _ _).mono
        (fun _ h => .inl h.asg))).trans (put_steps (.inr rfl) _ _)
  · exact (build_steps s [] _ _).1.trans (put_steps (.inr rfl) _ _)
  · exact (runStmt_steps s _ _).mono (fun _ h => .inl h)
  · exact .refl _

theorem runItem_spec (s : Scope) (k : Nat) (it : Item) (w : World) :
    Items R s k 1 w (runItem R s k it w) := by
  have h := runItem_steps (R := R) s k it w
  obtain ⟨L, h1, h2⟩ := h.tr
  refine ⟨h.gets, h.evald, h.cnt, h.shown, h.next, ⟨.item s k :: L, ?_, ?_, ?_, ?_⟩, fun c hc hk => ?_⟩
  · rw [h1]; simp [World.emit]
  · show itemsOf s ([.item s k] ++ L) = _
    rw [itemsOf_append, itemsOf_logs s h2]; simp [itemsOf]
  · intro s' hs'
    show itemsOf s' ([.item s k] ++ L) = _
    rw [itemsOf_append, itemsOf_logs s' h2]; simp [itemsOf, Ne.symm hs']
  · intro e v hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · obtain ⟨v', h⟩ := h2 _ hm; cases h
  · exact h.only c (fun h => h.elim hc (hk k (Nat.le_refl _) (by omega)))

theorem runItems_spec (s : Scope) : ∀ (its : List Item) (k : Nat) (w : World),
    Items R s k its.length w (runItems R s k its w)
  | [], k, w => ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _, ⟨[], by simp [runItems], rfl, fun _ _ => rfl,
      by simp⟩, fun _ _ _ => rfl⟩
  | it :: its, k, w => by
    have h := runItem_spec (R := R) s k it w
    have h' := runItems_spec s its (k + 1) (runItem R s k it w)
    obtain ⟨L, h1, h2, h3, h4⟩ := h.tr
    obtain ⟨L', h1', h2', h3', h4'⟩ := h'.tr
    unfold runItems
    refine ⟨h.gets.trans h'.gets, h'.evald.trans h.evald, h'.cnt.trans h.cnt, h'.shown.trans h.shown,
      Nat.le_trans h.next h'.next, ⟨L ++ L', by rw [h1', h1, List.append_assoc], ?_, ?_, ?_⟩, ?_⟩
    · rw [itemsOf_append, h2, h2']; rfl
    · intro s' hs'; rw [itemsOf_append, h3 s' hs', h3' s' hs']; rfl
    · intro e v hm
      exact (List.mem_append.mp hm).elim (h4 e v) (h4' e v)
    · intro c hc hk
      rw [h'.only c hc (fun j h1 h2 => hk j (by omega) (by rw [List.length_cons]; omega)),
        h.only c hc (fun j h1 h2 => hk j h1 (by rw [List.length_cons]; omega))]

theorem runItems_append (s : Scope) : ∀ (a b : List Item) (k : Nat) (w : World),
    runItems R s k (a ++ b) w = runItems R s (k + a.length) b (runItems R s k a w)
  | [], _, _, _ => rfl
  | it :: a, b, k, w => by
    show runItems R s (k + 1) (a ++ b) _ = _
    rw [runItems_append s a b (k + 1), List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]
    rfl

/-! ## The modules -/

/-- The modules that module `m` requests, in order (ECMA-262, [[RequestedModules]]). -/
def requests (P : Program) (m : Nat) : List Nat := (P.allItems m).filterMap Item.request

/-- The imports of module `m` lead to module `x`. -/
inductive Leads (P : Program) : Nat → Nat → Prop
  | refl (m : Nat) : Leads P m m
  | step {m m' x : Nat} : m' ∈ requests P m → Leads P m' x → Leads P m x

theorem Leads.trans {P : Program} {a b c : Nat} (h : Leads P a b) (h' : Leads P b c) : Leads P a c := by
  induction h with
  | refl => exact h'
  | step h1 _ ih => exact .step h1 (ih h')

/-- What evaluations of modules do: each module that becomes evaluated has its statements evaluated
    once, in order, and no other statement is evaluated. -/
structure Mods (R : Run) (w w' : World) : Prop where
  gets : Gets R.graph w.st w'.st
  cnt : w'.cnt = w.cnt
  shown : w'.shown = w.shown
  next : w.next ≤ w'.next
  grow : ∀ m ∈ w.evald, m ∈ w'.evald
  tr : ∃ L, w'.tr = w.tr ++ L ∧ (∀ i, itemsOf (.inst i) L = []) ∧
    (∀ m, itemsOf (.mod m) L =
      if m ∈ w'.evald ∧ m ∉ w.evald then List.range (R.p.items m).length else []) ∧
    ∀ e v, Tr.out e v ∉ L
  only : ∀ c, ¬ Asg R c → (∀ m k, m ∉ w.evald → k < (R.p.items m).length → c ≠ R.cell (.mod m) k) →
    w'.st.src.val c = w.st.src.val c

theorem Mods.refl (w : World) : Mods R w w :=
  ⟨.refl _, rfl, rfl, Nat.le_refl _, fun _ h => h, ⟨[], by simp, fun _ => rfl, fun m => by
    rw [ite_eq_right (fun h => h.2 h.1)]; rfl, by simp⟩, fun _ _ _ => rfl⟩

theorem Mods.trans {a b c : World} (h : Mods R a b) (h' : Mods R b c) : Mods R a c := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h.tr
  obtain ⟨L', h1', h2', h3', h4'⟩ := h'.tr
  refine ⟨h.gets.trans h'.gets, h'.cnt.trans h.cnt, h'.shown.trans h.shown,
    Nat.le_trans h.next h'.next, fun m hm => h'.grow m (h.grow m hm),
    ⟨L ++ L', by rw [h1', h1, List.append_assoc], fun i => by rw [itemsOf_append, h2, h2']; rfl,
      fun m => ?_, fun e v hm => (List.mem_append.mp hm).elim (h4 e v) (h4' e v)⟩, fun c hc hk => ?_⟩
  · rw [itemsOf_append, h3, h3']
    have g1 := h.grow m
    have g2 := h'.grow m
    by_cases ha : m ∈ a.evald <;> by_cases hb : m ∈ b.evald <;> by_cases hc : m ∈ c.evald <;>
      simp_all
  · rw [h'.only c hc (fun m k hm hk' => hk m k (fun hm' => hm (h.grow m hm')) hk'), h.only c hc hk]

theorem foldl_mods {f : World → Nat → World} (hf : ∀ w m, Mods R w (f w m)) :
    ∀ (l : List Nat) (w : World), Mods R w (l.foldl f w)
  | [], w => .refl w
  | m :: l, w => (hf w m).trans (foldl_mods hf l _)

theorem evalModule_spec : ∀ (n m : Nat) (w : World), Mods R w (evalModule R n m w)
  | 0, _, w => .refl w
  | n + 1, m, w => by
    unfold evalModule
    split
    · exact .refl w
    · rename_i hm
      dsimp only
      have h := foldl_mods (f := fun w m' => evalModule R n m' w) (fun w m' => evalModule_spec n m' w)
        ((R.p.allItems m).filterMap Item.request) { w with evald := m :: w.evald }
      generalize ((R.p.allItems m).filterMap Item.request).foldl _ _ = w1 at h ⊢
      have h' := runItems_spec (R := R) (.mod m) (R.p.items m) 0 w1
      obtain ⟨L, h1, h2, h3, h4⟩ := h.tr
      obtain ⟨L', h1', h2', h3', h4'⟩ := h'.tr
      have hm1 : m ∈ w1.evald := h.grow m List.mem_cons_self
      refine ⟨h.gets.trans h'.gets, h'.cnt.trans h.cnt, h'.shown.trans h.shown,
        Nat.le_trans h.next h'.next, fun x hx => ?_, ⟨L ++ L', by rw [h1', h1, List.append_assoc],
        fun i => ?_, fun x => ?_, fun e v hx => (List.mem_append.mp hx).elim (h4 e v) (h4' e v)⟩,
        fun c hc hk => ?_⟩
      · rw [h'.evald]; exact h.grow x (List.mem_cons_of_mem _ hx)
      · rw [itemsOf_append, h2, h3' _ (by simp)]; rfl
      · rw [itemsOf_append, h3, h'.evald]
        by_cases hx : x = m
        · subst hx; rw [h2']; simp [hm1, hm, List.range_eq_range']
        · rw [h3' _ (by simpa using hx)]; simp [hx]
      · rw [h'.only c hc (fun j _ hj => hk m j hm (by omega)),
          h.only c hc (fun x k hx hk' => hk x k (fun h => hx (List.mem_cons_of_mem _ h)) hk')]

/-- The number of modules of the program that are not evaluated. -/
def left (P : Program) (l : List Nat) : Nat :=
  ((List.range P.mods.length).filter (fun m => decide (m ∉ l))).length

theorem left_le {P : Program} {l l' : List Nat} (h : ∀ m ∈ l, m ∈ l') : left P l' ≤ left P l := by
  unfold left
  refine List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun m hm => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hm ⊢
  exact ⟨hm.1, fun h' => hm.2 (h m h')⟩

theorem left_lt {P : Program} {l : List Nat} {m : Nat} (hm : m < P.mods.length) (h : m ∉ l) :
    left P (m :: l) < left P l := by
  unfold left
  have : (m :: (List.range P.mods.length).filter (fun x => decide (x ∉ m :: l))).length ≤
      ((List.range P.mods.length).filter (fun x => decide (x ∉ l))).length := by
    refine List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨by simp, List.nodup_range.filter _⟩)
      fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hm, h]
    · simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
      exact ⟨hx.1, fun h' => hx.2 (List.mem_cons_of_mem _ h')⟩
  rw [List.length_cons] at this; omega

theorem requests_out {P : Program} {m : Nat} (h : ¬ m < P.mods.length) : requests P m = [] := by
  have : P.mods[m]? = none := by simpa using h
  simp [requests, Program.allItems, Program.items, Program.instItems, Program.comp, this]

/-- All statements of the script of module `m` were evaluated, once and in order. -/
def Done (R : Run) (tr : List Tr) (m : Nat) : Prop :=
  itemsOf (.mod m) tr = List.range (R.p.items m).length

/-- **Dependencies first** (source.module.evaluation; ECMA-262, 16.2.1.6.1.3): when a statement of the
    script of `m` starts, the script of every module that `m` requests has been evaluated, unless that
    module leads back to `m` (a cycle). -/
def DepsFirst (R : Run) (tr : List Tr) : Prop :=
  ∀ A m k B, tr = A ++ .item (.mod m) k :: B →
    ∀ m' ∈ requests R.p m, ¬ Leads R.p m' m → Done R A m'

/-- The state of an evaluation of modules: the modules of `S` have been started and not finished. -/
structure Order (R : Run) (S : List Nat) (w : World) : Prop where
  done : ∀ x ∈ w.evald, Done R w.tr x ∨ x ∈ S
  deps : DepsFirst R w.tr
  closed : ∀ x ∈ w.evald, x ∈ S ∨ ∀ y ∈ requests R.p x, y ∈ w.evald
  fresh : ∀ x, x ∉ w.evald → itemsOf (.mod x) w.tr = []

theorem Mods.done {w w' : World} (h : Mods R w w') {x : Nat} (hx : x ∈ w.evald)
    (hd : Done R w.tr x) : Done R w'.tr x := by
  obtain ⟨L, h1, -, h3, -⟩ := h.tr
  unfold Done
  rw [h1, itemsOf_append, h3, ite_eq_right (fun h => h.2 hx), List.append_nil]
  exact hd

theorem evalModule_order : ∀ (n m : Nat) (w : World) (S : List Nat), left R.p w.evald < n →
    (∀ x ∈ S, Leads R.p x m) → Order R S w →
    Order R S (evalModule R n m w) ∧ m ∈ (evalModule R n m w).evald
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, m, w, S, hn, hS, ho => by
    unfold evalModule
    split
    · rename_i hm; exact ⟨ho, hm⟩
    · rename_i hm
      dsimp only
      have key : ∀ (l : List Nat) (w1 : World), (∀ x ∈ l, x ∈ requests R.p m) →
          (l ≠ [] → left R.p w1.evald < n) → Order R (m :: S) w1 → m ∈ w1.evald →
          Order R (m :: S) (l.foldl (fun w m' => evalModule R n m' w) w1) ∧
            m ∈ (l.foldl (fun w m' => evalModule R n m' w) w1).evald ∧
            ∀ x ∈ l, x ∈ (l.foldl (fun w m' => evalModule R n m' w) w1).evald := by
        intro l
        induction l with
        | nil => intro w1 _ _ h1 h2; exact ⟨h1, h2, by simp⟩
        | cons a l ih =>
          intro w1 hl hlt h1 h2
          have hlt := hlt (by simp)
          obtain ⟨g1, g2⟩ := evalModule_order n a w1 (m :: S) hlt (fun x hx => by
            have := Leads.step (hl a List.mem_cons_self) (.refl a)
            rcases List.mem_cons.mp hx with rfl | hx
            · exact this
            · exact (hS x hx).trans this) h1
          have hs := evalModule_spec (R := R) n a w1
          obtain ⟨k1, k2, k3⟩ := ih (evalModule R n a w1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            (fun _ => Nat.lt_of_le_of_lt (left_le hs.grow) hlt) g1 (hs.grow m h2)
          refine ⟨k1, k2, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact (foldl_mods (fun w m' => evalModule_spec n m' w) l _).grow _ g2
          · exact k3 x hx
      have h0 : Order R (m :: S) { w with evald := m :: w.evald } := by
        refine ⟨fun x hx => ?_, ho.deps, fun x hx => ?_,
          fun x hx => ho.fresh x (fun h => hx (List.mem_cons_of_mem _ h))⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr List.mem_cons_self
          · exact (ho.done x hx).imp id (List.mem_cons_of_mem _)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inl List.mem_cons_self
          · exact (ho.closed x hx).imp (List.mem_cons_of_mem _)
              (fun h y hy => List.mem_cons_of_mem _ (h y hy))
      obtain ⟨k1, k2, k3⟩ := key (requests R.p m) _ (fun _ h => h) (fun hne => by
        by_cases hlt : m < R.p.mods.length
        · have := left_lt hlt hm
          show left R.p (m :: w.evald) < n
          omega
        · exact absurd (requests_out hlt) hne) h0 List.mem_cons_self
      show Order R S (runItems R (.mod m) 0 (R.p.items m)
        ((requests R.p m).foldl (fun w m' => evalModule R n m' w) { w with evald := m :: w.evald })) ∧ _
      have hM := foldl_mods (f := fun w m' => evalModule R n m' w) (fun w m' => evalModule_spec n m' w)
        (requests R.p m) { w with evald := m :: w.evald }
      change _ ∧ m ∈ (runItems R (.mod m) 0 (R.p.items m)
        ((requests R.p m).foldl (fun w m' => evalModule R n m' w) { w with evald := m :: w.evald })).evald
      generalize (requests R.p m).foldl _ _ = w1 at k1 k2 k3 hM ⊢
      have h' := runItems_spec (R := R) (.mod m) (R.p.items m) 0 w1
      obtain ⟨L, h1, h2, h3, h4⟩ := h'.tr
      obtain ⟨L0, g1, -, g3, -⟩ := hM.tr
      have hm0 : itemsOf (.mod m) w1.tr = itemsOf (.mod m) w.tr := by
        show _ = itemsOf (.mod m) w.tr
        rw [g1, itemsOf_append, g3]; simp
      rw [ho.fresh m hm] at hm0
      have hd : ∀ x, x ≠ m → Done R w1.tr x → Done R (runItems R (.mod m) 0 (R.p.items m) w1).tr x := by
        intro x hx hd
        unfold Done
        rw [h1, itemsOf_append, h3 _ (by simpa using hx), List.append_nil]; exact hd
      have hdm : Done R (runItems R (.mod m) 0 (R.p.items m) w1).tr m := by
        unfold Done
        rw [h1, itemsOf_append, hm0, h2, List.range_eq_range']; rfl
      refine ⟨⟨fun x hx => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩, by rw [h'.evald]; exact k2⟩
      · rw [h'.evald] at hx
        by_cases hxm : x = m
        · subst hxm; exact .inl hdm
        · rcases k1.done x hx with h | h
          · exact .inl (hd x hxm h)
          · exact .inr ((List.mem_cons.mp h).resolve_left hxm)
      · intro A m0 k B hA m' hm' hl
        rw [h1] at hA
        rcases split_append hA with ⟨B', hB⟩ | ⟨A', hA1, hA2⟩
        · exact k1.deps A m0 k B' hB m' hm' hl
        · have hmm : m0 = m := Decidable.byContradiction fun hne => by
            have := h3 (.mod m0) (by simpa using hne)
            rw [hA2, itemsOf_append] at this
            simp [itemsOf] at this
          subst hmm
          have hne : m' ≠ m0 := fun h => hl (h ▸ .refl _)
          rcases k1.done m' (k3 m' hm') with h | h
          · unfold Done
            rw [hA1, itemsOf_append, itemsOf_prefix hA2 (h3 _ (by simpa using hne)), List.append_nil]
            exact h
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h hne
            · exact absurd (hS m' h) hl
      · rw [h'.evald] at hx ⊢
        by_cases hxm : x = m
        · subst hxm; exact .inr k3
        · exact (k1.closed x hx).imp (fun h => (List.mem_cons.mp h).resolve_left hxm) id
      · rw [h'.evald] at hx
        rw [h1, itemsOf_append, k1.fresh x hx, h3 _ (by rintro h; cases h; exact hx k2)]; rfl

/-! ## Instances -/

theorem owner_lt {i : Nat} (h : i < R.insts.length) : R.owner i = .inst i := ite_eq_left h

theorem owner_mod (m : Nat) : R.owner (R.insts.length + m) = .mod m := by
  unfold Run.owner; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem owner_inj {i j : Nat} (h : R.owner i = R.owner j) : i = j := by
  unfold Run.owner at h
  split at h <;> split at h <;> simp only [Scope.inst.injEq, Scope.mod.injEq, reduceCtorEq] at h <;> omega

theorem effects_lt (R : Run) (i : Nat) : (R.effects i).length < R.p.span := by
  have H : ∀ {m : Nat} {M : Module}, R.p.mods[m]? = some M → M.effects < R.p.span := by
    intro m M hM
    have h1 := le_sum (List.mem_map_of_mem (f := Module.effects) (List.mem_of_getElem? hM))
    unfold Program.span; omega
  have h0 : 0 < R.p.span := by unfold Program.span; omega
  unfold Run.effects
  cases R.owner i with
  | inst i =>
    unfold Run.scopeEffects Program.comp
    dsimp only
    cases hM : R.p.mods[R.modOf i]? with
    | none => exact h0
    | some M =>
      have := H hM
      unfold Module.effects at this
      dsimp only
      cases hc : M.comp with
      | none => exact h0
      | some c => rw [hc] at this; dsimp only at this ⊢; omega
  | mod m =>
    unfold Run.scopeEffects Program.items
    dsimp only
    cases hM : R.p.mods[m]? with
    | none => exact h0
    | some M =>
      have := H hM
      unfold Module.effects at this
      dsimp only; omega

/-- The number of effect `j` of the block `i`: of instance `i`, or of a module (`Run.owner`). -/
def effNo (R : Run) (i j : Nat) : Nat := i * R.p.span + j

theorem effNo_div {i j : Nat} (h : j < R.p.span) : effNo R i j / R.p.span = i ∧ effNo R i j % R.p.span = j := by
  have h0 : 0 < R.p.span := by omega
  unfold effNo
  rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  exact ⟨by omega, rfl⟩

theorem effNo_self (e : Nat) : effNo R (e / R.p.span) (e % R.p.span) = e := by
  unfold effNo; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _

theorem effNo_lt {i j : Nat} (hi : i < R.insts.length + R.p.mods.length) (h : j < R.p.span) :
    effNo R i j < R.graph.nEff := by
  show _ < (R.insts.length + R.p.mods.length) * R.p.span
  have := Nat.mul_le_mul_right R.p.span (show i + 1 ≤ R.insts.length + R.p.mods.length by omega)
  rw [Nat.succ_mul] at this
  unfold effNo; omega

/-- The script of a scope was evaluated: the instance was created, or the module was evaluated. -/
def Live (w : World) : Scope → Prop
  | .inst i => i < w.cnt
  | .mod m => m ∈ w.evald

/-- Effect `e` exists: on the client, it is an effect of an instance that was created or of the script
    of a module that was evaluated. -/
def Alive (R : Run) (w : World) (e : Nat) : Prop :=
  R.p.server = false ∧ Live w (R.owner (e / R.p.span)) ∧ e % R.p.span < (R.effects (e / R.p.span)).length

theorem Live.of_eq {w w' : World} (hc : w'.cnt = w.cnt) (he : w'.evald = w.evald) (s : Scope) :
    Live w' s ↔ Live w s := by
  cases s <;> unfold Live <;> simp [hc, he]

theorem Alive.of_eq {w w' : World} (hc : w'.cnt = w.cnt) (he : w'.evald = w.evald) (e : Nat) :
    Alive R w' e ↔ Alive R w e := by
  unfold Alive; rw [Live.of_eq hc he]

/-- What each effect that exists has output last: the value of its expression at its last run, whose
    reads it has recorded. -/
def Outputs (R : Run) (w : World) : Prop :=
  ∀ e, e < R.graph.nEff → w.st.dead e = false → w.st.effRan e = true →
    ∃ σ : Src Val, Ran R.graph (R.prog e) (w.st.effDeps e) σ ∧
      w.shown e = some ((R.prog e).run (trueVal R.graph σ) σ.val)

/-- **The template after the script** (source.instance-script.per-instance): when an effect of an
    instance outputs (or the server outputs an expression of its template), all statements of its
    instance script have been evaluated, once and in order; the same holds for an effect of the script of
    a module. -/
def ScriptFirst (R : Run) (tr : List Tr) : Prop :=
  ∀ A e v B, tr = A ++ .out e v :: B →
    itemsOf (R.owner (e / R.p.span)) A = List.range (R.items (R.owner (e / R.p.span))).length

/-- What holds between two operations of a run. -/
structure Good (R : Run) (w : World) : Prop where
  calm : Calm R.graph w.st
  cntLe : w.cnt ≤ R.insts.length
  alive : ∀ e, e < R.graph.nEff → (w.st.dead e = false ↔ Alive R w e)
  outputs : Outputs R w
  order : Order R [] w
  insts : ∀ i, itemsOf (.inst i) w.tr = if i < w.cnt then List.range (R.items (.inst i)).length else []
  script : ScriptFirst R w.tr

/-- The script of a scope that was evaluated is in the trace once, in order. -/
theorem Good.finished {w : World} (h : Good R w) {s : Scope} (hs : Live w s) :
    itemsOf s w.tr = List.range (R.items s).length := by
  cases s with
  | inst i => rw [h.insts]; exact ite_eq_left hs
  | mod m => exact (h.order.done m hs).resolve_right (by simp)

/-- What an operation leaves as it is: modules stay evaluated, instances stay, and a constant of a
    module or an instance that existed before keeps its value. -/
structure Later (R : Run) (w w' : World) : Prop where
  evald : ∀ m ∈ w.evald, m ∈ w'.evald
  cnt : w.cnt ≤ w'.cnt
  only : ∀ c, ¬ Asg R c → (∀ m k, m ∉ w.evald → k < (R.p.items m).length → c ≠ R.cell (.mod m) k) →
    (∀ i k, w.cnt ≤ i → k < (R.items (.inst i)).length → c ≠ R.cell (.inst i) k) →
    w'.st.src.val c = w.st.src.val c

theorem Later.refl (w : World) : Later R w w := ⟨fun _ h => h, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem Later.trans {a b c : World} (h : Later R a b) (h' : Later R b c) : Later R a c :=
  ⟨fun m hm => h'.evald m (h.evald m hm), Nat.le_trans h.cnt h'.cnt, fun x hx h1 h2 => by
    rw [h'.only x hx (fun m k hm => h1 m k (fun h0 => hm (h.evald m h0)))
      (fun i k hi => h2 i k (Nat.le_trans h.cnt hi)), h.only x hx h1 h2]⟩

theorem Steps.later {w w' : World} (h : Steps R (Asg R) w w') : Later R w w' :=
  ⟨fun m hm => by rw [h.evald]; exact hm, by rw [h.cnt]; exact Nat.le_refl _,
    fun c hc _ _ => h.only c hc⟩

/-- An extension of the trace by events that are no `out` and no statement of a finished instance. -/
theorem ScriptFirst.append {T L : List Tr} (h : ScriptFirst R T) (hL : ∀ e v, Tr.out e v ∉ L) :
    ScriptFirst R (T ++ L) := by
  intro A e v B hA
  rcases split_append hA with ⟨B', hB⟩ | ⟨A', -, h2⟩
  · exact h A e v B' hB
  · exact absurd (by rw [h2]; simp) (hL e v)

theorem Order.logs {S : List Nat} {w w' : World} {L : List Tr} (h : Order R S w)
    (he : w'.evald = w.evald) (ht : w'.tr = w.tr ++ L) (hL : ∀ m, itemsOf (.mod m) L = []) :
    Order R S w' := by
  refine ⟨fun x hx => ?_, fun A m k B hA => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he] at hx
    refine (h.done x hx).imp (fun h => ?_) id
    unfold Done; rw [ht, itemsOf_append, hL, List.append_nil]; exact h
  · rw [ht] at hA
    rcases split_append hA with ⟨B', hB⟩ | ⟨A', -, h2⟩
    · exact h.deps A m k B' hB
    · have := hL m
      rw [h2, itemsOf_append] at this
      simp [itemsOf] at this
  · rw [he] at hx ⊢; exact h.closed x hx
  · rw [he] at hx; rw [ht, itemsOf_append, hL, h.fresh x hx]; rfl

/-- Outputs stay when no effect runs, is created or is destroyed. -/
theorem Outputs.gets {w w' : World} (h : Outputs R w) (hc : Calm R.graph w.st)
    (hg : Gets R.graph w.st w'.st) (hs : w'.shown = w.shown) : Outputs R w' := by
  obtain ⟨-, h2, h3, -, h5⟩ := hg.keep hc
  intro e he hd hr
  rw [h2] at hd; rw [h5] at hr
  rw [h3, hs]
  exact h e he hd hr

theorem Good.steps {w w' : World} (h : Good R w) (hs : Steps R (Asg R) w w') : Good R w' := by
  obtain ⟨L, h1, h2⟩ := hs.tr
  obtain ⟨hc, hd, -⟩ := hs.gets.keep h.calm
  refine ⟨hc, by rw [hs.cnt]; exact h.cntLe, fun e he => ?_, h.outputs.gets h.calm hs.gets hs.shown,
    h.order.logs hs.evald h1 (fun m => itemsOf_logs _ h2), fun i => ?_, ?_⟩
  · rw [hd, Alive.of_eq hs.cnt hs.evald]; exact h.alive e he
  · rw [h1, itemsOf_append, itemsOf_logs _ h2, List.append_nil, hs.cnt]; exact h.insts i
  · rw [h1]
    exact h.script.append (fun e v hm => by obtain ⟨_, h⟩ := h2 _ hm; cases h)

/-! ## A flush -/

theorem mem_runsOf {L : List Event} {e : Nat} : e ∈ runsOf L ↔ ∃ t, Event.run e t ∈ L := by
  unfold runsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · cases h; exact ⟨_, hx⟩
    · cases h
  · rintro ⟨t, h⟩; exact ⟨_, h, rfl⟩

/-- **A flush** (sec-flush): it always completes; it writes nothing; each effect that ran outputs, once
    for each run, the value of its expression, and an effect that did not run keeps its output and what
    it depends on. -/
theorem flush_spec {w : World} (h : Good R w) :
    ∃ (st' : St Val) (L : List Event), SvelteReactivity.flush R.graph limit w.st = .ok st' ∧
      st'.ev = w.st.ev ++ L ∧ Calm R.graph st' ∧ st'.src = w.st.src ∧ st'.dead = w.st.dead ∧
      (flush R w).st = st' ∧ (flush R w).evald = w.evald ∧ (flush R w).cnt = w.cnt ∧
      (flush R w).next = w.next ∧
      (flush R w).tr = w.tr ++ ((runsOf L).filter (fun e => !w.st.dead e)).map
        (fun e => .out e (now R w (R.prog e))) ∧
      ∀ e, e < R.graph.nEff → w.st.dead e = false → st'.effRan e = true ∧
        ((∃ t, Event.run e t ∈ L) → Ran R.graph (R.prog e) (st'.effDeps e) st'.src ∧
          (flush R w).shown e = some (now R w (R.prog e))) ∧
        ((¬ ∃ t, Event.run e t ∈ L) → st'.effDeps e = w.st.effDeps e ∧ w.st.effRan e = true ∧
          (flush R w).shown e = w.shown e) := by
  have hB := blocks R
  obtain ⟨st', hf⟩ := flush_done hB h.calm 999
  have hf : SvelteReactivity.flush R.graph limit w.st = .ok st' := hf
  obtain ⟨hc, hk⟩ := flush_runs hB h.calm limit hf
  obtain ⟨L, hL, hp⟩ := hk.ev
  have hfl : flush R w = { w with
      st := st',
      shown := fun e => if e ∈ (runsOf L).filter (fun e => !w.st.dead e) then some (now R w (R.prog e))
        else w.shown e,
      tr := w.tr ++ ((runsOf L).filter (fun e => !w.st.dead e)).map
        (fun e => .out e (now R w (R.prog e))) } := by
    unfold flush now
    rw [hf]
    dsimp only
    rw [hL, List.drop_left, hk.src, hk.dead]
  refine ⟨st', L, hf, hL, hc, hk.src, hk.dead, by rw [hfl], by rw [hfl], by rw [hfl], by rw [hfl],
    by rw [hfl], fun e he hd => ?_⟩
  have hran := (deps_current hB h.calm limit hf he hd).1
  refine ⟨hran, fun hr => ⟨ran_now hB h.calm limit hf he hd ((hp e).2 hr), ?_⟩, fun hr => ?_⟩
  · rw [hfl]
    exact ite_eq_left (List.mem_filter.mpr ⟨mem_runsOf.mpr hr, by simp [hd]⟩)
  · obtain ⟨h1, h2⟩ := (hp e).1 (fun t ht => hr ⟨t, ht⟩)
    refine ⟨h1, by rw [← h2]; exact hran, ?_⟩
    rw [hfl]
    exact ite_eq_right (fun hm => hr (mem_runsOf.mp (List.mem_filter.mp hm).1))

theorem Good.flush {w : World} (h : Good R w) : Good R (flush R w) ∧ Later R w (flush R w) ∧
    ∀ e, e < R.graph.nEff → w.st.dead e = false → (Pkg01SourceText05.flush R w).st.effRan e = true := by
  obtain ⟨st', L, -, -, h1, h2, h3, h4, h5, h6, -, h7, h8⟩ := flush_spec h
  have hout : ∀ t ∈ ((runsOf L).filter (fun e => !w.st.dead e)).map
      (fun e => Tr.out e (now R w (R.prog e))), ∃ e v, t = .out e v := by
    intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, _, rfl⟩
  refine ⟨⟨by rw [h4]; exact h1, by rw [h6]; exact h.cntLe, fun e he => ?_, fun e he hd hr => ?_,
    h.order.logs h5 h7 (fun m => itemsOf_outs _ hout), fun i => ?_, fun A e v B hA => ?_⟩,
    ⟨by rw [h5]; exact fun _ h => h, by rw [h6]; exact Nat.le_refl _, fun c _ _ _ => by rw [h4, h2]⟩,
    fun e he hd => by rw [h4]; exact (h8 e he hd).1⟩
  · rw [h4, h3, Alive.of_eq h6 h5]; exact h.alive e he
  · rw [h4, h3] at hd
    rw [h4]
    obtain ⟨-, a, b⟩ := h8 e he hd
    by_cases hr : ∃ t, Event.run e t ∈ L
    · exact ⟨st'.src, (a hr).1, by rw [(a hr).2]; unfold now; rw [h2]⟩
    · obtain ⟨b1, b2, b3⟩ := b hr
      obtain ⟨σ, s1, s2⟩ := h.outputs e he hd b2
      exact ⟨σ, by rw [b1]; exact s1, by rw [b3]; exact s2⟩
  · rw [h7, itemsOf_append, itemsOf_outs _ hout, List.append_nil, h6]; exact h.insts i
  · rw [h7] at hA
    rcases split_append hA with ⟨B', hB⟩ | ⟨A', hA1, hA2⟩
    · exact h.script A e v B' hB
    · have hm : Tr.out e v ∈ ((runsOf L).filter (fun e => !w.st.dead e)).map
          (fun e => Tr.out e (now R w (R.prog e))) := by rw [hA2]; simp
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      cases heq
      obtain ⟨-, hd⟩ := List.mem_filter.mp he'
      have hd : w.st.dead e = false := by simpa using hd
      have he : e < R.graph.nEff := Nat.lt_of_not_le fun hle => by
        have := (SvelteReactivity.reachable_inv _ (blocks R).acyclic (blocks R).std h.calm.reach).2.2.2.2 e hle
        rw [this] at hd; cases hd
      have := (h.alive e he).mp hd
      rw [hA1, itemsOf_append, h.finished this.2.1,
        itemsOf_prefix hA2 (itemsOf_outs _ hout), List.append_nil]

/-! ## The creation of an instance -/

/-- The creation of effects that do not exist (sec-createeffect). -/
theorem create_all {g : Graph Val} (hf : g.Flat) : ∀ (l : List Nat) {st : St Val}, Calm g st → l.Nodup →
    (∀ e ∈ l, e < g.nEff ∧ st.dead e = true) →
    let st' := l.foldl (fun st e => SvelteReactivity.createTop g e st) st
    Calm g st' ∧ st'.src = st.src ∧ (∀ e, st'.dead e = false ↔ st.dead e = false ∨ e ∈ l) ∧
      (∀ e ∈ l, st'.effRan e = false) ∧
      ∀ e, e ∉ l → st'.effRan e = st.effRan e ∧ st'.effDeps e = st.effDeps e
  | [], _, h, _, _ => ⟨h, rfl, fun e => by simp, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
  | e :: l, st, h, hn, hl => by
    obtain ⟨he, hd⟩ := hl e List.mem_cons_self
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨a, b, c, d, f⟩ := createTop_new hf h he hd
    obtain ⟨a', b', c', d', f'⟩ := create_all hf l a hn2 (fun x hx => by
      obtain ⟨h1, h2⟩ := hl x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, ?_⟩
      rw [c, SvelteReactivity.fset_ne _ _ (show x ≠ e from fun h => hn1 (h ▸ hx))]; exact h2)
    refine ⟨a', b'.trans b, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [List.foldl_cons, c', c, SvelteReactivity.fset_apply]
      by_cases hx : x = e <;> simp [hx]
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [List.foldl_cons, (f' x hn1).1, f, SvelteReactivity.fset_same]
      · exact d' x hx
    · have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
      obtain ⟨h1, h2⟩ := f' x (fun h => hx (List.mem_cons_of_mem _ h))
      rw [List.foldl_cons, h1, h2, f, d, SvelteReactivity.fset_ne _ _ hxe,
        SvelteReactivity.fset_ne _ _ hxe]
      exact ⟨rfl, rfl⟩

/-- The numbers of the effects of the scripts of the modules `l`. -/
theorem mem_modEffNos {l : List Nat} {x : Nat} : x ∈ R.modEffNos l ↔
    ∃ m ∈ l, x / R.p.span = R.insts.length + m ∧ x % R.p.span < (R.effects (x / R.p.span)).length := by
  unfold Run.modEffNos
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    obtain ⟨q1, q2⟩ := effNo_div (R := R) (i := R.insts.length + m) (Nat.lt_trans hj (effects_lt R _))
    unfold effNo at q1 q2
    exact ⟨m, hm, q1, by rw [q1, q2]; exact hj⟩
  · rintro ⟨m, hm, q1, q2⟩
    refine ⟨m, hm, List.mem_map.mpr ⟨x % R.p.span, List.mem_range.mpr (by rw [← q1]; exact q2), ?_⟩⟩
    rw [← q1]; exact effNo_self x

theorem mem_newMods {w w' : World} {m : Nat} :
    m ∈ newMods R.p w w' ↔ m < R.p.mods.length ∧ m ∈ w'.evald ∧ m ∉ w.evald := by
  unfold newMods; simp

/-- **The evaluation of a module with its imports**, and the creation of the effects of the scripts
    (source.module.evaluation, sec-effect-root). -/
theorem Good.load {w : World} (h : Good R w) (m : Nat) :
    Good R (loadModule R m w) ∧ Later R w (loadModule R m w) ∧ m ∈ (loadModule R m w).evald := by
  have hs := evalModule_spec (R := R) R.p.fuel m w
  have hle : left R.p w.evald ≤ R.p.mods.length := by
    unfold left
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨ho, hm⟩ := evalModule_order (R := R) R.p.fuel m w [] (by unfold Program.fuel; omega)
    (by simp) h.order
  unfold loadModule
  dsimp only
  generalize evalModule R R.p.fuel m w = w1 at hs ho hm ⊢
  obtain ⟨L, h1, h2, h3, h4⟩ := hs.tr
  obtain ⟨hc, hd, k3, -, k5⟩ := hs.gets.keep h.calm
  have hinsts : ∀ i, itemsOf (.inst i) w1.tr =
      if i < w1.cnt then List.range (R.items (.inst i)).length else [] := fun i => by
    rw [h1, itemsOf_append, h2, List.append_nil, hs.cnt]; exact h.insts i
  have hscript : ScriptFirst R w1.tr := by rw [h1]; exact h.script.append h4
  have hcle : w1.cnt ≤ R.insts.length := by rw [hs.cnt]; exact h.cntLe
  have hlater : Later R w w1 :=
    ⟨hs.grow, by rw [hs.cnt]; exact Nat.le_refl _, fun c hc h1 _ => hs.only c hc h1⟩
  by_cases hsv : R.p.server = true
  · rw [ite_eq_left hsv]
    refine ⟨⟨hc, hcle, fun e he => ?_, h.outputs.gets h.calm hs.gets hs.shown, ho, hinsts, hscript⟩,
      hlater, hm⟩
    rw [hd, h.alive e he]; simp [Alive, hsv]
  · rw [ite_eq_right hsv]
    have hsv : R.p.server = false := by simpa using hsv
    obtain ⟨a, b, cc, d, e⟩ := create_all (g := R.graph) (blocks R).flat
      (R.modEffNos (newMods R.p w w1)) hc (by
        unfold Run.modEffNos List.Nodup
        rw [List.pairwise_flatMap]
        refine ⟨fun m _ => List.pairwise_map.mpr (List.nodup_range.imp (fun h h' => h (by omega))),
          List.Pairwise.imp (R := fun a b => a ≠ b) (fun {a b} hab x hx y hy hxy => ?_)
            (List.nodup_range.filter _)⟩
        have ha : x ∈ R.modEffNos [a] := by unfold Run.modEffNos; simpa using hx
        have hb : y ∈ R.modEffNos [b] := by unfold Run.modEffNos; simpa using hy
        obtain ⟨a', ha', q1, -⟩ := mem_modEffNos.mp ha
        obtain ⟨b', hb', q2, -⟩ := mem_modEffNos.mp hb
        rw [List.mem_singleton] at ha' hb'
        subst ha' hb'
        rw [hxy] at q1; omega)
      (fun x hx => by
        obtain ⟨m', hm', q1, q2⟩ := mem_modEffNos.mp hx
        obtain ⟨r1, r2, r3⟩ := mem_newMods.mp hm'
        have hlt : x < R.graph.nEff := by
          rw [← effNo_self (R := R) x]
          exact effNo_lt (by omega) (Nat.lt_trans q2 (effects_lt R _))
        refine ⟨hlt, ?_⟩
        rw [hd]
        cases hdd : w.st.dead x with
        | true => rfl
        | false =>
          have := ((h.alive x hlt).mp hdd).2.1
          rw [q1, owner_mod] at this
          exact absurd this r3)
    generalize (R.modEffNos (newMods R.p w w1)).foldl _ w1.st = st2 at a b cc d e ⊢
    refine ⟨⟨a, hcle, fun x hx => ?_, fun x hx hd' hr => ?_,
      ho.logs (w' := { w1 with st := st2 }) (L := []) rfl (by simp) (fun _ => rfl), hinsts, hscript⟩,
      ⟨hlater.evald, hlater.cnt, fun c hc h1 h2 => by
        show st2.src.val c = _; rw [b]; exact hlater.only c hc h1 h2⟩, hm⟩
    · show st2.dead x = false ↔ _
      rw [cc, hd, h.alive x hx, mem_modEffNos]
      show _ ↔ R.p.server = false ∧ Live w1 (R.owner (x / R.p.span)) ∧ _
      unfold Alive
      constructor
      · rintro (⟨q1, q2, q3⟩ | ⟨m', hm', q1, q2⟩)
        · refine ⟨q1, ?_, q3⟩
          revert q2
          cases R.owner (x / R.p.span) with
          | inst i => intro q2; show i < w1.cnt; rw [hs.cnt]; exact q2
          | mod m' => exact hs.grow m'
        · refine ⟨hsv, ?_, q2⟩
          rw [q1, owner_mod]; exact (mem_newMods.mp hm').2.1
      · rintro ⟨q1, q2, q3⟩
        have hx' : x / R.p.span < R.insts.length + R.p.mods.length :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
        by_cases hi : x / R.p.span < R.insts.length
        · refine .inl ⟨q1, ?_, q3⟩
          rw [owner_lt hi] at q2 ⊢
          have q2 : x / R.p.span < w1.cnt := q2
          rw [hs.cnt] at q2; exact q2
        · obtain ⟨m', hm'⟩ : ∃ m', x / R.p.span = R.insts.length + m' :=
            ⟨x / R.p.span - R.insts.length, by omega⟩
          by_cases hw : m' ∈ w.evald
          · exact .inl ⟨q1, by rw [hm', owner_mod]; exact hw, q3⟩
          · rw [hm', owner_mod] at q2
            exact .inr ⟨m', mem_newMods.mpr ⟨by omega, q2, hw⟩, hm', q3⟩
    · by_cases hm : x ∈ R.modEffNos (newMods R.p w w1)
      · have hr : st2.effRan x = true := hr
        rw [d x hm] at hr; cases hr
      · obtain ⟨e1, e2⟩ := e x hm
        have hd' : st2.dead x = false := hd'
        have hr : st2.effRan x = true := hr
        rw [cc, hd] at hd'
        rw [e1, k5] at hr
        obtain ⟨σ, s1, s2⟩ := h.outputs x hx (hd'.resolve_right hm) hr
        exact ⟨σ, by show Ran _ _ (st2.effDeps x) _; rw [e2, k3]; exact s1,
          by show w1.shown x = _; rw [hs.shown]; exact s2⟩

/-- The outputs of the expressions `l` of the template of an instance on the server (sec-ssr). -/
theorem outs_spec (f : Nat → Nat) : ∀ (l : List Nat) (w : World), Calm R.graph w.st →
    let w' := l.foldl (fun w j => ((w.eval R (R.prog (f j))).1.emit
      (.out (f j) (w.eval R (R.prog (f j))).2))) w
    Gets R.graph w.st w'.st ∧ w'.evald = w.evald ∧ w'.cnt = w.cnt ∧ w'.shown = w.shown ∧
      w'.st.src = w.st.src ∧
      w'.tr = w.tr ++ l.map (fun j => .out (f j) (now R w (R.prog (f j))))
  | [], w, _ => ⟨.refl _, rfl, rfl, rfl, rfl, by simp⟩
  | j :: l, w, h => by
    obtain ⟨h1, h2, -⟩ := eval_steps (R := R) (A := Asg R) (R.prog (f j)) w
    obtain ⟨a, b, c, d, e, g⟩ := outs_spec f l ((w.eval R (R.prog (f j))).1.emit
      (.out (f j) (w.eval R (R.prog (f j))).2)) (h1.calm h)
    refine ⟨h1.gets.trans a, b, c, d, e.trans h2, ?_⟩
    rw [List.foldl_cons, g]
    have hn : ∀ p, now R ((w.eval R (R.prog (f j))).1.emit (.out (f j) (w.eval R (R.prog (f j))).2)) p =
        now R w p := by
      intro p; unfold now
      rw [show ((w.eval R (R.prog (f j))).1.emit (.out (f j) (w.eval R (R.prog (f j))).2)).st.src =
        w.st.src from h2]
    rw [List.map_congr_left (g := fun j => Tr.out (f j) (now R w (R.prog (f j))))
      (fun a _ => by rw [hn])]
    show (w.tr ++ [Tr.out (f j) (w.eval R (R.prog (f j))).2]) ++ _ = _
    rw [eval_val h]; simp

/-- The number of expressions of the template of the component of module `c`. -/
def nTexts (P : Program) (c : Nat) : Nat := match P.comp c with | some C => C.texts.length | none => 0

/-- **The creation of an instance** (sec-instantiatecomponent, source.instance-script.per-instance). -/
theorem instantiate_spec {w : World} (h : Good R w) {c : Nat} (hc : R.insts[w.cnt]? = some c) :
    Good R (instantiate R c w) ∧ Later R w (instantiate R c w) ∧ (instantiate R c w).cnt = w.cnt + 1 ∧
      ∃ L, (instantiate R c w).tr = w.tr ++ L ++ (if R.p.server then
          (List.range (nTexts R.p c)).map (fun j =>
            .out (effNo R w.cnt j) (now R (instantiate R c w) (R.prog (effNo R w.cnt j)))) else []) ∧
        itemsOf (.inst w.cnt) L = List.range (R.items (.inst w.cnt)).length := by
  have hlt : w.cnt < R.insts.length := (List.getElem?_eq_some_iff.mp hc).1
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  have hitems : R.p.instItems c = R.items (.inst w.cnt) := by
    show _ = R.p.instItems (R.modOf w.cnt); rw [hmod]
  have hs := runItems_spec (R := R) (.inst w.cnt) (R.items (.inst w.cnt)) 0 { w with cnt := w.cnt + 1 }
  have hdef : instantiate R c w = if R.p.server then
      (List.range (nTexts R.p c)).foldl (fun w' j =>
        ((w'.eval R (R.prog (effNo R w.cnt j))).1.emit
          (.out (effNo R w.cnt j) (w'.eval R (R.prog (effNo R w.cnt j))).2)))
        (runItems R (.inst w.cnt) 0 (R.items (.inst w.cnt)) { w with cnt := w.cnt + 1 })
      else { runItems R (.inst w.cnt) 0 (R.items (.inst w.cnt)) { w with cnt := w.cnt + 1 } with
        st := ((List.range (R.effects w.cnt).length).map (effNo R w.cnt)).foldl
          (fun st e => SvelteReactivity.createTop R.graph e st)
          (runItems R (.inst w.cnt) 0 (R.items (.inst w.cnt)) { w with cnt := w.cnt + 1 }).st } := by
    unfold instantiate
    dsimp only
    rw [hitems, List.foldl_map]
    rfl
  rw [hdef]
  generalize runItems R (.inst w.cnt) 0 (R.items (.inst w.cnt)) { w with cnt := w.cnt + 1 } = w1 at hs ⊢
  obtain ⟨L, h1, h2, h3, h4⟩ := hs.tr
  obtain ⟨k1, k2, k3, -, k5⟩ := hs.gets.keep h.calm
  have hcnt : w1.cnt = w.cnt + 1 := hs.cnt
  have hev : w1.evald = w.evald := hs.evald
  have hsh : w1.shown = w.shown := hs.shown
  have hr0 : List.range' 0 (R.items (.inst w.cnt)).length = List.range (R.items (.inst w.cnt)).length :=
    List.range_eq_range'.symm
  rw [hr0] at h2
  have horder : Order R [] w1 := h.order.logs hev h1 (fun m => h3 _ (by simp))
  have hinsts : ∀ i, itemsOf (.inst i) w1.tr =
      if i < w1.cnt then List.range (R.items (.inst i)).length else [] := by
    intro i
    rw [h1, itemsOf_append, h.insts, hcnt]
    by_cases hi : i = w.cnt
    · subst hi
      rw [h2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]; rfl
    · rw [h3 _ (by simpa using hi), List.append_nil]
      by_cases hl : i < w.cnt
      · rw [ite_eq_left hl, ite_eq_left (by omega)]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]
  have hscript : ScriptFirst R w1.tr := by rw [h1]; exact h.script.append h4
  have honly : ∀ c, ¬ Asg R c → (∀ i k, w.cnt ≤ i → k < (R.items (.inst i)).length → c ≠ R.cell (.inst i) k) →
      w1.st.src.val c = w.st.src.val c := fun c hc hk =>
    hs.only c hc (fun j _ hj => hk _ j (Nat.le_refl _) (by omega))
  by_cases hsv : R.p.server = true
  · simp only [hsv, ite_true]
    obtain ⟨a, b, cc, d, e, g⟩ := outs_spec (R := R) (effNo R w.cnt) (List.range (nTexts R.p c)) w1 k1
    generalize (List.range (nTexts R.p c)).foldl _ w1 = w2 at a b cc d e g ⊢
    have hout : ∀ t ∈ (List.range (nTexts R.p c)).map
        (fun j => Tr.out (effNo R w.cnt j) (now R w1 (R.prog (effNo R w.cnt j)))), ∃ e v, t = .out e v := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, _, rfl⟩
    obtain ⟨l1, l2, l3, -, l5⟩ := a.keep k1
    have hna : ∀ e < R.graph.nEff, w2.st.dead e = true := by
      intro e he
      rw [l2, k2]
      cases hd : w.st.dead e with
      | true => rfl
      | false => have := ((h.alive e he).mp hd).1; rw [hsv] at this; cases this
    refine ⟨⟨l1, by rw [cc, hcnt]; omega, fun e he => ?_, fun e he hd _ => ?_,
      horder.logs b g (fun m => itemsOf_outs _ hout), fun i => ?_, fun A e v B hA => ?_⟩, ⟨?_, ?_, ?_⟩,
      by rw [cc, hcnt], L, ?_, h2⟩
    · rw [hna e he]; simp [Alive, hsv]
    · rw [hna e he] at hd; cases hd
    · rw [g, itemsOf_append, itemsOf_outs _ hout, List.append_nil, cc]; exact hinsts i
    · rw [g] at hA
      rcases split_append hA with ⟨B', hB⟩ | ⟨A', hA1, hA2⟩
      · exact hscript A e v B' hB
      · have hm : Tr.out e v ∈ (List.range (nTexts R.p c)).map
            (fun j => Tr.out (effNo R w.cnt j) (now R w1 (R.prog (effNo R w.cnt j)))) := by rw [hA2]; simp
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
        cases heq
        have hj : j < R.p.span := by
          have h1 := effects_lt R w.cnt
          have h2 : nTexts R.p c ≤ (R.effects w.cnt).length := by
            unfold nTexts Run.effects Run.scopeEffects; rw [owner_lt hlt]; dsimp only; rw [hmod]
            cases R.p.comp c with
            | none => simp
            | some C => simp [Comp.effects]
          have := List.mem_range.mp hj; omega
        rw [(effNo_div hj).1, owner_lt hlt, hA1, itemsOf_append, itemsOf_prefix hA2 (itemsOf_outs _ hout), hinsts, hcnt,
          ite_eq_left (Nat.lt_succ_self _), List.append_nil]
    · rw [b, hev]; exact fun _ h => h
    · rw [cc, hcnt]; omega
    · intro x hx _ hk; rw [e]; exact honly x hx hk
    · rw [g, h1]
      unfold now; rw [e]
  · have hsv : R.p.server = false := by simpa using hsv
    simp only [hsv, Bool.false_eq_true, ite_false]
    have hdead : ∀ j, j < (R.effects w.cnt).length → w1.st.dead (effNo R w.cnt j) = true := by
      intro j hj
      have hj' := Nat.lt_trans hj (effects_lt R _)
      rw [k2]
      cases hd : w.st.dead (effNo R w.cnt j) with
      | true => rfl
      | false =>
        have := ((h.alive _ (effNo_lt (Nat.lt_add_right _ hlt) hj')).mp hd).2.1
        rw [(effNo_div hj').1, owner_lt hlt] at this; exact absurd this (Nat.lt_irrefl _)
    obtain ⟨a, b, cc, d, e⟩ := create_all (g := R.graph) (blocks R).flat
      ((List.range (R.effects w.cnt).length).map (effNo R w.cnt)) k1
      (List.pairwise_map.mpr (List.nodup_range.imp (fun h h' => h (by unfold effNo at h'; omega))))
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj := List.mem_range.mp hj
        exact ⟨effNo_lt (Nat.lt_add_right _ hlt) (Nat.lt_trans hj (effects_lt R _)), hdead j hj⟩)
    have hmem : ∀ x, x ∈ (List.range (R.effects w.cnt).length).map (effNo R w.cnt) ↔
        x / R.p.span = w.cnt ∧ x % R.p.span < (R.effects w.cnt).length := by
      intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj := List.mem_range.mp hj
        obtain ⟨q1, q2⟩ := effNo_div (R := R) (i := w.cnt) (Nat.lt_trans hj (effects_lt R _))
        exact ⟨q1, by rw [q2]; exact hj⟩
      · rintro ⟨q1, q2⟩
        exact ⟨_, List.mem_range.mpr q2, by rw [← q1]; exact effNo_self x⟩
    generalize ((List.range (R.effects w.cnt).length).map (effNo R w.cnt)).foldl _ w1.st = st2
      at a b cc d e ⊢
    refine ⟨⟨a, by show w1.cnt ≤ _; omega, fun x hx => ?_, fun x hx hd hr => ?_,
      horder.logs (w' := { w1 with st := st2 }) (L := []) rfl (by simp) (fun _ => rfl), hinsts, hscript⟩,
      ⟨by show ∀ m ∈ w.evald, m ∈ w1.evald; rw [hev]; exact fun _ h => h,
        by show w.cnt ≤ w1.cnt; omega, fun x hx _ hk => by
          show st2.src.val x = _; rw [b]; exact honly x hx hk⟩, hcnt, L, by simp [h1], h2⟩
    · show st2.dead x = false ↔ _
      rw [cc, k2, h.alive x hx, hmem]
      show _ ↔ R.p.server = false ∧ Live w1 (R.owner (x / R.p.span)) ∧ _
      unfold Alive
      constructor
      · rintro (⟨q1, q2, q3⟩ | ⟨q1, q2⟩)
        · refine ⟨q1, ?_, q3⟩
          revert q2
          cases R.owner (x / R.p.span) with
          | inst i => intro q2; have q2 : i < w.cnt := q2; show i < w1.cnt; omega
          | mod m' => intro q2; show m' ∈ w1.evald; rw [hev]; exact q2
        · refine ⟨hsv, ?_, by rw [q1]; exact q2⟩
          rw [q1, owner_lt hlt]; show w.cnt < w1.cnt; omega
      · rintro ⟨q1, q2, q3⟩
        by_cases hq : x / R.p.span = w.cnt
        · exact .inr ⟨hq, by rw [← hq]; exact q3⟩
        · refine .inl ⟨q1, ?_, q3⟩
          have hne : R.owner (x / R.p.span) ≠ .inst w.cnt := fun h =>
            hq (owner_inj (h.trans (owner_lt hlt).symm))
          revert q2 hne
          cases R.owner (x / R.p.span) with
          | inst i =>
            intro q2 hne
            have q2 : i < w1.cnt := q2
            have : i ≠ w.cnt := fun h => hne (h ▸ rfl)
            show i < w.cnt; omega
          | mod m' => intro q2 _; have q2 : m' ∈ w1.evald := q2; rw [hev] at q2; exact q2
    · by_cases hm : x ∈ (List.range (R.effects w.cnt).length).map (effNo R w.cnt)
      · have hr : st2.effRan x = true := hr
        rw [d x hm] at hr; cases hr
      · obtain ⟨e1, e2⟩ := e x hm
        have hd : st2.dead x = false := hd
        have hr : st2.effRan x = true := hr
        rw [cc, k2] at hd
        rw [e1, k5] at hr
        obtain ⟨σ, s1, s2⟩ := h.outputs x hx (hd.resolve_right hm) hr
        exact ⟨σ, by show Ran _ _ (st2.effDeps x) _; rw [e2, k3]; exact s1,
          by show w1.shown x = _; rw [hsh]; exact s2⟩

/-! ## Runs -/

theorem Good.evalStep {w : World} (h : Good R w) (p : RP Val Val) :
    Good R (w.eval R p).1 ∧ Later R w (w.eval R p).1 :=
  have hs := (eval_steps (R := R) (A := Asg R) p w).1
  ⟨h.steps hs, hs.later⟩

theorem canCreate_iff {c : Nat} {w : World} :
    canCreate R c w = true ↔ R.insts[w.cnt]? = some c ∧ (R.p.comp c).isSome := by
  unfold canCreate; simp

/-- Every operation keeps `Good`. -/
theorem perform_spec {w : World} (h : Good R w) (op : Op) :
    Good R (perform R w op) ∧ Later R w (perform R w op) := by
  unfold perform
  split
  · rename_i s x
    have hs := runStmt_steps (R := R) s x w
    exact ⟨h.steps hs, hs.later⟩
  · rename_i s dst e _
    dsimp only
    obtain ⟨g0, l0⟩ := h.evalStep (R.evalE s [] e)
    split
    · rename_i c _
      split
      · rename_i hc
        have hc := (canCreate_iff.mp (Bool.and_eq_true_iff.mp hc).2).1
        obtain ⟨g1, l1, -⟩ := instantiate_spec g0 hc
        obtain ⟨g2, l2, -⟩ := g1.flush
        have hs := assign_asg (R := R) (R.bnd s dst) (.exp (w.eval R (R.evalE s [] e)).1.cnt)
          (flush R (instantiate R c (w.eval R (R.evalE s [] e)).1))
        obtain ⟨g3, l3, -⟩ := (g2.steps hs).flush
        exact ⟨g3, (((l0.trans l1).trans l2).trans hs.later).trans l3⟩
      · exact ⟨g0, l0⟩
    · exact ⟨g0, l0⟩
  · rename_i s e
    dsimp only
    obtain ⟨g0, l0⟩ := h.evalStep (R.evalE s [] e)
    split
    · rename_i c _
      split
      · rename_i hc
        have hc := (canCreate_iff.mp (Bool.and_eq_true_iff.mp hc).2).1
        obtain ⟨g1, l1, -⟩ := instantiate_spec g0 hc
        exact ⟨g1, l0.trans l1⟩
      · exact ⟨g0, l0⟩
    · exact ⟨g0, l0⟩
  · exact ⟨h.flush.1, h.flush.2.1⟩
  · exact ⟨(h.load _).1, (h.load _).2.1⟩

theorem good_boot (R : Run) : Good R (boot R) := by
  obtain ⟨a, -, c⟩ := destroyAll (g := R.graph) (blocks R).flat (List.range R.graph.nEff)
    (Calm.init R.graph (fun _ => Val.undef))
  have hd : ∀ e < R.graph.nEff, (boot R).st.dead e = true := by
    intro e he
    rw [show (boot R).st.dead e = _ from c e]; simp [he]
  refine ⟨a, Nat.zero_le _, fun e he => ?_, fun e he h _ => ?_, ⟨?_, ?_, ?_, fun _ _ => rfl⟩,
    fun i => ?_, ?_⟩
  · rw [hd e he]
    refine ⟨fun h => by (cases h), fun ⟨_, h, _⟩ => ?_⟩
    revert h
    cases R.owner (e / R.p.span) with
    | inst i => exact fun h => absurd h (Nat.not_lt_zero _)
    | mod m => exact fun h => by cases h
  · rw [hd e he] at h; cases h
  · intro x hx; cases hx
  · intro A m k B h; cases A <;> cases h
  · intro x hx; cases hx
  · show _ = if i < 0 then _ else _
    rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  · intro A e v B h; cases A <;> cases h

theorem good_ops : ∀ (ops : List Op) {w : World}, Good R w →
    Good R (ops.foldl (perform R) w) ∧ Later R w (ops.foldl (perform R) w)
  | [], w, h => ⟨h, .refl w⟩
  | op :: ops, w, h => by
    obtain ⟨a, b⟩ := perform_spec h op
    obtain ⟨a', b'⟩ := good_ops ops a
    exact ⟨a', b.trans b'⟩

/-- **Every state of every run is `Good`.** -/
theorem good_run (R : Run) (h : Nat) (ops : List Op) :
    Good R (runOps R h ops) ∧ Later R (start R h) (runOps R h ops) ∧ h ∈ (runOps R h ops).evald := by
  obtain ⟨a, -, c⟩ := (good_boot R).load h
  obtain ⟨a', b'⟩ := good_ops ops a
  exact ⟨a', b', b'.evald _ c⟩

end

end SvelteRender.Pkg01SourceText05
