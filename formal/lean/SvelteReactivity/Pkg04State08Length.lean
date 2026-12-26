/-
  Annex D.1, package 04-state-08: the assignment of the `length` of an array (step 5 of sec-stateproxyset).

  * `Cut`, `truncate_does`: what the removal of the indices of a list does.
  * `length_run`: the whole assignment, for a length that is a primitive.
  * `length_reruns` (req state.proxy.set-notify, req state.proxy.ownkeys, req state.proxy.has): it runs the readers of `length` again when the length differs, those of each index that it
    removes, and those of the keys when it removes one.
  * `define_length_run`, `define_length_reruns` (req state.proxy.define-value): the same for a definition of `length`. `length_quiet` (req state.proxy.get-tracking): the readers of other properties do not run.

  Clause references: sec-stateproxyset, sec-set, sec-markreactions.
-/
import SvelteReactivity.Pkg04State08Deps

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool} {g : Graph (SV P)}

/-- The Set of `~missing~` (step 5.g of sec-stateproxyset, step 4 of sec-stateproxydelete). -/
theorem setMissing_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) (h : H P) (σ : Nat → SV P) {s : Nat} (hl : s < h.nsrc) :
    ∃ σ1, Does eq (M.setS s .missing) h σ () h σ1 (· = s) ∧ cur h σ1 s = .missing ∧ ∀ x, x ≠ s → σ1 x = σ x := by
  obtain ⟨σ1, d, e⟩ := setS_does (eq := eq) σ h s .missing
  refine ⟨σ1, d, ?_, e⟩
  by_cases hm : cur h σ s = .missing
  · have h2 : σ1 s = σ s := by
      rcases changes_or_same (eq := eq) s (M.setS s .missing h) σ with hc | hc
      · exfalso
        simp only [M.setS, Prg.Changes] at hc
        split at hc
        · rename_i h3
          rcases hc with ⟨_, hc⟩ | hc
          · rw [hEq] at hc
            cases hx : σ s with
            | unset => exact h3.2 ⟨hx, by rw [← hm]; rfl⟩
            | missing => rw [hx] at hc; cases hc
            | _ => simp [cur, M.resolve, hx] at hm
          · exact hc.elim
        · exact hc.elim
      · obtain ⟨A, e1, _⟩ := d; rw [e1] at hc; exact hc
    unfold Pkg04State05.cur at hm ⊢; rw [h2]; exact hm
  · have h3 : s < h.nsrc ∧ ¬ (σ s = .unset ∧ M.resolve h s (σ s) = .missing) := ⟨hl, fun h4 => hm h4.2⟩
    have h4 : eq s .missing (σ s) = false := by
      rw [hEq]
      cases hx : σ s with
      | missing => exact absurd (by simp [cur, M.resolve, hx]) hm
      | _ => rfl
    obtain ⟨A, e1, _⟩ := d
    simp only [M.setS, Prg.exec, h3, not_false_eq_true, and_self, ite_true, h4, Bool.false_eq_true, ite_false] at e1
    have : σ1 = fset σ s .missing := (congrArg (fun x => x.2.2) e1).symm
    rw [this]; simp [cur, M.resolve]

/-- What the removal of the indices `ns` leaves (step 5.g of sec-stateproxyset): the memory `h'` with the record `r'`, the values `σ'`, and whether something was removed (`b`). -/
structure Cut (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (ns : List Nat) (b : Bool) (h' : H P) (σ' : Nat → SV P) (r' : PR P) : Prop where
  ok : Ok E h' σ'
  rec_ : prxAt h' i = some r'
  same : r'.target = r.target ∧ r'.version = r.version ∧ r'.isArray = r.isArray
  srcs : ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s
  others : ∀ k, (∀ n ∈ ns, k ≠ .idx n) → srcOf r'.sources k = srcOf r.sources k
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∀ x, x < h.nsrc → M.initOf h'.inits x = M.initOf h.inits x
  gone : ∀ n ∈ ns, had E h' σ' r' (.idx n) = false
  vals : ∀ x, (∀ n ∈ ns, srcOf r.sources (.idx n) ≠ some x) → σ' x = σ x
  removed : ∀ n ∈ ns, had E h σ r (.idx n) = true → b = true

theorem cur_same {h h' : H P} {σ σ' : Nat → SV P} {x : Nat} (hi : M.initOf h'.inits x = M.initOf h.inits x) (he : σ' x = σ x) : cur h' σ' x = cur h σ x := by
  unfold Pkg04State05.cur M.resolve
  rw [he]
  cases σ x <;> simp only
  exact hi

theorem Cut.curs {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r r' : PR P} {ns : List Nat} {b : Bool} (c : Cut E h σ i r ns b h' σ' r') (x : Nat) (hx : x < h.nsrc) (he : σ' x = σ x) :
    cur h' σ' x = cur h σ x := cur_same (c.inits x hx) he

/-- One iteration of the loop. -/
theorem truncOne_does (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (n : Nat) :
    ∃ b h' σ' r', Does eq (truncOne E i n) h σ b h' σ' (fun x => srcOf r.sources (.idx n) = some x) ∧ Cut E h σ i r [n] b h' σ' r' := by
  have key : ∀ {b h' σ' W}, Does eq (truncOne E i n) h σ b h' σ' W → Ok E h' σ' := fun d => by
    obtain ⟨A, e, _⟩ := d
    have := hk.op (eq := eq) ((prm_good hG).truncOne i n h) ((prm_fresh hF).truncOne i n h)
    rw [e] at this; exact this
  cases hs : srcOf r.sources (.idx n) with
  | some s =>
    have hl := hk.src hr hs
    obtain ⟨σ1, d, e1, e2⟩ := setMissing_does (E := E) (eq := eq) hEq h σ hl
    have hd : Does eq (truncOne E i n) h σ (decide (cur h σ s ≠ .missing)) h σ1 (fun x => srcOf r.sources (.idx n) = some x) := by
      have : Does eq (M.bind (M.peekS s) (fun v => M.bind (M.setS s .missing) (fun _ => M.pure (decide (v ≠ SV.missing))))) h σ (decide (cur h σ s ≠ .missing)) h σ1
          (fun x => srcOf r.sources (.idx n) = some x) := .bind (.peek s h σ _) (.bind (d.mono (fun x hx => by rw [hx]; exact hs)) (.pure _ _ _ _))
      obtain ⟨A, a, b⟩ := this
      exact ⟨A, by simp only [truncOne, hr, hs]; exact a, b⟩
    refine ⟨_, h, σ1, r, by rw [← hs]; exact hd, ⟨key hd, hr, ⟨rfl, rfl, rfl⟩, fun _ _ h => h, fun _ _ => rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, ?_, ?_, ?_⟩⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; simp [had, hs, e1]
    · exact fun x hx => e2 x (fun h1 => hx n List.mem_cons_self (by rw [h1]; exact hs))
    · intro m hm hh; simp only [List.mem_singleton] at hm; subst hm; simpa [had, hs] using hh
  | none =>
    cases ht : tHas E h.objs r.target (.idx n) with
    | true =>
      obtain ⟨h1, e1, hm⟩ := createProp_made (P := P) (.idx n) .missing hr
      have hd : Does eq (truncOne E i n) h σ true h1 σ (fun x => srcOf r.sources (.idx n) = some x) := by
        obtain ⟨A, a, b⟩ := (Does.bind (.ret e1 σ (fun x => srcOf r.sources (.idx n) = some x)) (f := fun _ => M.pure true) (.pure _ _ _ _))
        exact ⟨A, by simp only [truncOne, hr, hs, ht, ite_true]; exact a, b⟩
      have hso : srcOf (r.sources ++ [(PKey.idx n, h.nsrc)]) (.idx n) = some h.nsrc := Pkg04State06.srcOf_append hs
      refine ⟨true, h1, σ, _, by rw [← hs]; exact hd, ⟨key hd, hm.rec_, ⟨rfl, rfl, rfl⟩, fun k s hk' => ?_, fun k hk' => ?_, hm.objs, hm.rx, by rw [hm.nsrc]; exact Nat.le_succ _, fun x hx => by rw [hm.inits]; exact Pkg04State05.initOf_append x h.nsrc hx _ _ (by simp), ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
      · have hne : k ≠ .idx n := by rintro rfl; rw [hs] at hk'; cases hk'
        exact (srcOf_append_ne hne).trans hk'
      · exact srcOf_append_ne (hk' n List.mem_cons_self)
      · intro m hm'
        simp only [List.mem_singleton] at hm'; subst hm'
        have := hm.new hk.fresh
        simp [had, hso, this]
    | false =>
      have hd : Does eq (truncOne E i n) h σ false h σ (fun x => srcOf r.sources (.idx n) = some x) :=
        .ret (by simp only [truncOne, hr, hs, ht, Bool.false_eq_true, ite_false]; rfl) _ _
      have hg : tGop E h.objs r.target (.idx n) = none := by
        cases hg : tGop E h.objs r.target (.idx n) with
        | none => rfl
        | some d => rw [tHas_of_gop E hT h _ _ _ hg] at ht; cases ht
      have hf : had E h σ r (.idx n) = false := by simp [had, hs, hg]
      refine ⟨false, h, σ, r, by rw [← hs]; exact hd, ⟨hk, hr, ⟨rfl, rfl, rfl⟩, fun _ _ h => h, fun _ _ => rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_⟩⟩
      · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hf
      · intro m hm hh; simp only [List.mem_singleton] at hm; subst hm; rw [hf] at hh; cases hh

/-- **The removal of the indices of a list** (step 5.g of sec-stateproxyset). -/
theorem truncate_does (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {i : Nat} : ∀ (ns : List Nat), ns.Nodup → ∀ {h : H P} {σ : Nat → SV P}, Ok E h σ → ∀ {r : PR P},
    prxAt h i = some r → ∃ b h' σ' r', Does eq (truncate E i ns) h σ b h' σ' (fun x => ∃ m ∈ ns, srcOf r.sources (.idx m) = some x) ∧ Cut E h σ i r ns b h' σ' r'
  | [], _, h, σ, hk, r, hr => ⟨false, h, σ, r, .pure _ _ _ _, hk, hr, ⟨rfl, rfl, rfl⟩, fun _ _ h => h, fun _ _ => rfl, rfl, rfl, Nat.le_refl _,
      fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | n :: ns, hnd, h, σ, hk, r, hr => by
    obtain ⟨hn, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨a, h1, σ1, r1, d1, c1⟩ := truncOne_does (eq := eq) hG hF hT hEq hk hr n
    obtain ⟨b, h2, σ2, r2, d2, c2⟩ := truncate_does hG hF hT hEq ns hnd c1.ok c1.rec_
    have hmn : ∀ m ∈ ns, ∀ q ∈ [n], PKey.idx m ≠ .idx q := by
      rintro m hm q hq h3; simp only [List.mem_singleton] at hq; subst hq; cases h3; exact hn hm
    refine ⟨a || b, h2, σ2, r2, .bind (d1.mono (fun _ hx => ⟨n, List.mem_cons_self, hx⟩)) (.bind (d2.mono (fun _ ⟨m, hm, hx⟩ => ⟨m, List.mem_cons_of_mem _ hm, by rw [← c1.others (.idx m) (hmn m hm)]; exact hx⟩)) (.pure _ _ _ _)), ⟨c2.ok, c2.rec_, ⟨c2.same.1.trans c1.same.1, c2.same.2.1.trans c1.same.2.1, c2.same.2.2.trans c1.same.2.2⟩,
      fun k s hs => c2.srcs k s (c1.srcs k s hs), fun k hk' => (c2.others k (fun m hm => hk' m (List.mem_cons_of_mem _ hm))).trans (c1.others k (fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact hk' m List.mem_cons_self)),
      c2.objs.trans c1.objs, c2.rx.trans c1.rx, Nat.le_trans c1.nsrc c2.nsrc, fun x hx => (c2.inits x (Nat.lt_of_lt_of_le hx c1.nsrc)).trans (c1.inits x hx), ?_, fun x hx => ?_, ?_⟩⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · have h3 := c1.gone m List.mem_cons_self
        have h4 := c2.others (.idx m) (fun q hq h5 => by cases h5; exact hn hq)
        unfold had at h3 ⊢
        rw [h4]
        cases hs : srcOf r1.sources (.idx m) with
        | none => rw [hs] at h3; simp only [c2.objs, c2.same.1]; exact h3
        | some x =>
          rw [hs] at h3
          have h5 : σ2 x = σ1 x := c2.vals x (fun q hq h6 => by have := c1.ok.inj c1.rec_ hs h6; cases this; exact hn hq)
          simp only [c2.curs x (c1.ok.src c1.rec_ hs) h5]; exact h3
      · exact c2.gone m hm
    · have h3 : σ1 x = σ x := c1.vals x (fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact hx m List.mem_cons_self)
      rw [← h3]
      refine c2.vals x (fun m hm h4 => hx m (List.mem_cons_of_mem _ hm) ?_)
      rw [← c1.others (.idx m) (hmn m hm)]; exact h4
    · intro m hm hh
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [c1.removed m List.mem_cons_self hh]; rfl
      · have : had E h1 σ1 r1 (.idx m) = true := by
          unfold had at hh ⊢
          rw [c1.others (.idx m) (hmn m hm)]
          cases hs : srcOf r.sources (.idx m) with
          | none => rw [hs] at hh; simp only [c1.objs, c1.same.1]; exact hh
          | some x =>
            rw [hs] at hh
            have h5 : σ1 x = σ x := c1.vals x (fun q hq h6 => by have := hk.inj hr hs h6; exact hmn m hm q hq this)
            simp only [c1.curs x (hk.src hr hs) h5]; exact hh
        rw [c2.removed m hm this]; cases a <;> rfl

/-- After the assignment of the length `n` to an array whose length was `l`: the source `ls` of `length` holds `n`; the indices from `n` to `l` are absent; [[Version]] is incremented when the array had one of
  them; and the other sources are unchanged. -/
structure LenSet (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (ls n l : Nat) (h' : H P) (σ' : Nat → SV P) : Prop where
  rec_ : ∃ r', prxAt h' i = some r' ∧ r'.target = r.target ∧ (∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s) ∧ ∀ m, n ≤ m → m < l → had E h' σ' r' (.idx m) = false
  holds : Holds E.O (cur h' σ' ls) (.prim (E.O.ofNat n))
  curs : ∀ x, x < h.nsrc → σ' x = σ x → cur h' σ' x = cur h σ x
  ver : ∀ m, n ≤ m → m < l → had E h σ r (.idx m) = true → σ' r.version ≠ σ r.version
  vals : ∀ x, x ≠ ls → x ≠ r.version → (∀ m, n ≤ m → m < l → srcOf r.sources (.idx m) ≠ some x) → σ' x = σ x

/-- The sources that the assignment of the length `n` may write: those of `length` and of the indices that it removes, and [[Version]]. -/
def LenTouch (r : PR P) (ls n l : Nat) (x : Nat) : Prop := x = ls ∨ x = r.version ∨ ∃ m, n ≤ m ∧ m < l ∧ srcOf r.sources (.idx m) = some x

/-- **StateProxySet of the `length` of an array** (sec-stateproxyset), to a value whose conversion gives `n` without running code of the program. -/
theorem length_does (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat}
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) (ha : r.isArray = true) {ls : Nat} (hls : srcOf r.sources .length = some ls) (hh : cur h σ ls ≠ .missing)
    (hn : NoSetter E h r .length) {p : P} {n : Nat} (hv : toLen E (.prim p) h = .ret (.ok n h)) :
    ∃ h' σ', Does eq (setY E i .length (.prim p)) h σ () h' σ' (LenTouch r ls n (lenOfSV E (cur h σ ls))) ∧ LenSet E h σ i r ls n (lenOfSV E (cur h σ ls)) h' σ' := by
  have hnd : (List.range' n (lenOfSV E (cur h σ ls) - n)).Nodup := List.nodup_range'
  obtain ⟨b, h1, σ1, r1, d1, c1⟩ := truncate_does (eq := eq) hG hF hT hEq _ hnd hk hr
  have hidx : ∀ {m}, m ∈ List.range' n (lenOfSV E (cur h σ ls) - n) ↔ n ≤ m ∧ m < lenOfSV E (cur h σ ls) := by intro m; simp only [List.mem_range'_1]; omega
  have hli : ∀ m, PKey.length ≠ .idx m := fun m => by unfold PKey.length; exact fun h => (by cases h)
  have hlv : ls ≠ r.version := Ne.symm (hk.ver_ne hr hls)
  have hsl : ∀ m, srcOf r.sources (.idx m) ≠ some ls := fun m h2 => hli m (hk.inj hr hls h2)
  have hsv : ∀ m, srcOf r.sources (.idx m) ≠ some r.version := fun m h2 => hk.ver_ne hr h2 rfl
  -- step 5.h
  have hb : ∃ σ2, Does eq (if b then bumpVersion r else M.pure ()) h1 σ1 () h1 σ2 (LenTouch r ls n (lenOfSV E (cur h σ ls))) ∧ (b = true → σ2 r.version ≠ σ r.version) ∧ ∀ x, x ≠ r.version → σ2 x = σ1 x := by
    have hv1 : σ1 r.version = σ r.version := c1.vals _ (fun m _ => hsv m)
    have hvl := Nat.lt_of_lt_of_le (hk.ver hr) c1.nsrc
    cases b with
    | false => exact ⟨σ1, .pure _ _ _ _, fun h => (by cases h), fun _ _ => rfl⟩
    | true =>
      obtain ⟨σ2, e1, e2, e3⟩ := bumpVersion_does (eq := eq) hEq r h1 σ1 hvl
      refine ⟨σ2, e1.mono (fun _ hx => .inr (.inl hx)), fun _ he => ?_, e3⟩
      have : cur h1 σ2 r.version = cur h1 σ1 r.version := by unfold Pkg04State05.cur; rw [he, hv1]
      rw [this] at e2
      exact Rows46.bumpV_ne _ e2.symm
  obtain ⟨σ2, d2, e2, e3⟩ := hb
  -- steps 7 to 11
  have hlt : ls < h1.nsrc := Nat.lt_of_lt_of_le (hk.src hr hls) c1.nsrc
  have hcl : cur h1 σ2 ls = cur h σ ls := by
    have h3 : σ2 ls = σ1 ls := e3 _ hlv
    have h4 : σ1 ls = σ ls := c1.vals _ (fun m _ => hsl m)
    rw [← c1.curs ls (hk.src hr hls) h4]; unfold Pkg04State05.cur; rw [h3]
  obtain ⟨pv, h3, e4, ht, d3⟩ := put_does (eq := eq) (s := ls) hEq (conv_nested (E := E) r (.prim (E.O.ofNat n))) hlt σ2
  have hpv : pv = .prim (E.O.ofNat n) := ht.kept (fun hp => by rcases hp.2 with h | h <;> cases h)
  subst hpv
  have dset : Does eq (setY E i .length (.prim p)) h σ () h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) (LenTouch r ls n (lenOfSV E (cur h σ ls))) := by
    have : Does eq (M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
        M.bind (toLen E (.prim p)) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r .length (.prim (E.O.ofNat n)) (hasOwn E h r .length)))))) h σ () h3
          (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) (LenTouch r ls n (lenOfSV E (cur h σ ls))) := by
      refine .bind (.ret hw _ _) (.bind (.getH _ _ _) (.bind (.ret hv _ _) (.bind (h1 := h1) (σ1 := σ2) (a := ()) ?_ ?_)))
      · unfold cut
        simp only [hls]
        exact .bind (.peek _ _ _ _) (.bind (d1.mono (fun _ ⟨m, hm, hx⟩ => .inr (.inr ⟨m, (hidx.1 hm).1, (hidx.1 hm).2, hx⟩))) d2)
      · unfold setTail
        simp only [hls]
        refine .bind (a := true) (h1 := h3) (σ1 := setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) (.bind (.peek _ _ _ _) (.bind (d3.mono (fun _ hx => .inl hx)) ?_)) (.bind (.getH _ _ _) ?_)
        · rw [hcl]; have : decide (cur h σ ls ≠ .missing) = true := by simp [hh]
          rw [this]; exact .pure _ _ _ _
        · have : NoSetter E h3 r .length := by intro a b c d; rw [ht.objs, c1.objs]; exact hn a b c d
          rw [callSetter_none this]
          exact .bind (.pure _ _ _ _) (.pure _ _ _ _)
    obtain ⟨A, a, b⟩ := this
    exact ⟨A, by simp only [setY, hr, ha, and_self, ite_true]; exact a, b⟩
  have h31 := ht.prx i r1 c1.rec_
  refine ⟨h3, setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n))), dset, ?_⟩
  · have hvals : ∀ x, x ≠ ls → setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n))) x = σ2 x := fun x hx => setTo_ne _ _ _ _ _ _ hx
    have hcurs : ∀ x, x < h1.nsrc → x ≠ ls → x ≠ r.version → cur h3 (setTo E.O h3 σ2 ls (.js (.prim (E.O.ofNat n)))) x = cur h1 σ1 x := by
      intro x hx h5 h6
      rw [← ht.cur σ1 hx]; unfold Pkg04State05.cur; rw [hvals x h5, e3 x h6]
    have hobj : h3.objs = h1.objs := ht.objs
    refine ⟨⟨r1, h31, c1.same.1, c1.srcs, fun m h5 h6 => ?_⟩, holds_setTo _ _ _ _ _, fun x hx he => ?_, fun m h5 h6 h7 => ?_, fun x h5 h6 h7 => ?_⟩
    · have h7 := c1.gone m (hidx.2 ⟨h5, h6⟩)
      unfold had at h7 ⊢
      cases hs : srcOf r1.sources (.idx m) with
      | none => rw [hs] at h7; simp only [hobj]; exact h7
      | some x =>
        rw [hs] at h7
        have h8 : x ≠ ls := by rintro rfl; exact hli m (c1.ok.inj c1.rec_ (c1.srcs _ _ hls) hs)
        have h9 : x ≠ r.version := by rw [← c1.same.2.1]; exact Ne.symm (c1.ok.ver_ne c1.rec_ hs)
        simp only [hcurs x (c1.ok.src c1.rec_ hs) h8 h9]; exact h7
    · exact cur_same ((ht.inits x (Nat.lt_of_lt_of_le hx c1.nsrc)).trans (c1.inits x hx)) he
    · rw [hvals _ (Ne.symm hlv)]
      exact e2 (c1.removed m (hidx.2 ⟨h5, h6⟩) h7)
    · rw [hvals x h5, e3 x h6]
      exact c1.vals x (fun m hm => by obtain ⟨h8, h9⟩ := hidx.1 hm; exact h7 m h8 h9)

/-- `o.length = v` for a state proxy `o` of an array. -/
theorem length_run (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) (ha : r.isArray = true) {ls : Nat} (hls : srcOf r.sources .length = some ls) (hh : cur h σ ls ≠ .missing)
    (hn : NoSetter E h r .length) {p : P} {n : Nat} (hv : toLen E (.prim p) h = .ret (.ok n h)) :
    ∃ h' σ', Ends eq (setValY E o .length (.prim p)) h σ (E.inv.set (tGop E h'.objs r.target .length) (.prim p)) h' σ' (LenTouch r ls n (lenOfSV E (cur h σ ls))) ∧ LenSet E h σ i r ls n (lenOfSV E (cur h σ ls)) h' σ' := by
  obtain ⟨h', σ', d, w⟩ := length_does (eq := eq) hG hF hT hEq hk hr hw ha hls hh hn hv
  have hb := d.verified (fun h1 => match prxAt h1 i with | some r => E.inv.set (tGop E h1.objs r.target .length) (.prim p) | none => true)
  refine ⟨h', σ', ?_, w⟩
  obtain ⟨r', h1, h2, _⟩ := w.rec_
  simp only [h1, h2] at hb
  have e : setValY E o .length (.prim p) = M.bind (setY E i .length (.prim p)) (fun _ => M.bind M.getH (fun h1 => verify (match prxAt h1 i with | some r => E.inv.set (tGop E h1.objs r.target .length) (.prim p) | none => true))) := by
    unfold setValY proxySetY
    simp only [ho]
    congr 1
    funext _
    congr 1
    funext h1
    cases prxAt h1 i <;> rfl
  rw [e]; exact hb

/-- `Object.defineProperty(o, 'length', { value: v })` on a state proxy of an array (step 2 of sec-stateproxydefineownproperty) does what the assignment of that length does
  (req state.proxy.define-value): the same Sets, memory and values; it throws a `TypeError` after them when a field of the descriptor contradicts the `length` of the target, which is
  neither enumerable nor configurable. -/
theorem define_length_run (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat}
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) (ha : r.isArray = true) {ls : Nat} (hls : srcOf r.sources .length = some ls) (hh : cur h σ ls ≠ .missing)
    (hn : NoSetter E h r .length) {d : DIn P} (hd : fixed d = false) {p : P} (hdv : d.value = some (.prim p)) {n : Nat} (hv : toLen E (.prim p) h = .ret (.ok n h)) :
    ∃ h' σ', Does eq (setY E i .length (.prim p)) h σ () h' σ' (LenTouch r ls n (lenOfSV E (cur h σ ls))) ∧
      Ends eq (defineY E i .length d) h σ (defineOk E.O (tExt E r.target) d (.prim p) (tGop E h'.objs r.target .length)) h' σ' (LenTouch r ls n (lenOfSV E (cur h σ ls))) ∧ LenSet E h σ i r ls n (lenOfSV E (cur h σ ls)) h' σ' := by
  obtain ⟨h', σ', dd, w⟩ := length_does (eq := eq) hG hF hT hEq hk hr hw ha hls hh hn hv
  obtain ⟨A, e, c⟩ := dd.verified (fun h1 => defineOk E.O (tExt E r.target) d (.prim p) (tGop E h1.objs r.target .length))
  refine ⟨h', σ', dd, ⟨A, ?_, c⟩, w⟩
  rw [← e]
  simp only [defineY, hr, hd, hdv, ha, and_self, ite_true, Bool.false_eq_true, ite_false, Option.getD_some]

/-- What the new length changes: `length`, when it differs; the indices that it removes; and the keys, when it removes one. -/
def LenHit (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (ls n : Nat) (q : Option PKey) : Prop :=
  (q = some .length ∧ ¬ Holds E.O (cur h σ ls) (.prim (E.O.ofNat n))) ∨
    (∃ m, n ≤ m ∧ m < lenOfSV E (cur h σ ls) ∧ had E h σ r (.idx m) = true ∧ (q = some (.idx m) ∨ q = none))

theorem LenSet.hit {h h' : H P} {σ σ' : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {ls n : Nat} (hls : srcOf r.sources .length = some ls)
    (w : LenSet E h σ i r ls n (lenOfSV E (cur h σ ls)) h' σ') {q : Option PKey} {s : Nat} (hq' : srcAt r q = some s) (hq : LenHit E h σ r ls n q) : σ' s ≠ σ s := by
  intro he
  rcases hq with ⟨rfl, h1⟩ | ⟨m, h1, h2, h3, rfl | rfl⟩
  · have hs : srcOf r.sources .length = some s := hq'
    rw [hls] at hs; cases hs
    have := w.holds
    rw [w.curs ls (hk.src hr hls) he] at this
    exact h1 this
  · have hs : srcOf r.sources (.idx m) = some s := hq'
    obtain ⟨r', _, _, h4, h5⟩ := w.rec_
    have h5 := h5 m h1 h2
    simp only [had, h4 _ _ hs, w.curs s (hk.src hr hs) he] at h5
    have h3 : decide (cur h σ s ≠ .missing) = true := by simpa only [had, hs] using h3
    rw [h3] at h5; cases h5
  · simp only [srcAt, Option.some.injEq] at hq'
    subst hq'
    exact w.ver m h1 h2 h3 he

section machine
variable {st : St (SV P)} {h : H P} {e i s : Nat} {q : Option PKey} {o : XJ P} {r : PR P} {ls n : Nat} {p : P}

/-- **Assigning the `length` of an array runs its readers again, and those of what it removes** (req state.proxy.set-notify, req state.proxy.has, req state.proxy.ownkeys): the reactions that read `length`, when the length
  differs; those that read an index `m` that it removes or tested it with `in`; and those that enumerated the keys, when an index is removed. -/
theorem length_reruns (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s)
    (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (ha : r.isArray = true) (hls : srcOf r.sources .length = some ls)
    (hh : cur h st.src.val ls ≠ .missing) (hn : NoSetter E h r .length) (hv : ∀ h : H P, toLen E (.prim p) h = .ret (.ok n h)) (hq : LenHit E h st.src.val r ls n q) :
    e ∈ (topRun g (top (setValY E o .length (.prim p))) st).sched := by
  obtain ⟨h', σ', a, w⟩ := length_run (eq := g.srcEquals) hG hF hT W.eqs W.ok.finish ho (r := r) hr (mayWrite_of _ _ (.inl rfl)) ha hls hh hn (hv _)
  exact reader_sched W A hd a (w.hit W.ok.finish (r := r) hr hls (hd.at_ W.mem hr) hq)

/-- The same for a definition of `length` (req state.proxy.define-value). -/
theorem define_length_reruns (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s)
    (hr : prxAt h i = some r) (ha : r.isArray = true) (hls : srcOf r.sources .length = some ls) (hh : cur h st.src.val ls ≠ .missing) (hn : NoSetter E h r .length)
    {d : DIn P} (hf : fixed d = false) (hdv : d.value = some (.prim p)) (hv : ∀ h : H P, toLen E (.prim p) h = .ret (.ok n h)) (hq : LenHit E h st.src.val r ls n q) :
    e ∈ (topRun g (top (defineY E i .length d)) st).sched := by
  obtain ⟨h', σ', _, a, w⟩ := define_length_run (eq := g.srcEquals) hG hF hT W.eqs W.ok.finish (r := r) hr (mayWrite_of _ _ (.inl rfl)) ha hls hh hn hf hdv (hv _)
  exact reader_sched W A hd a (w.hit W.ok.finish (r := r) hr hls (hd.at_ W.mem hr) hq)

/-- **Assigning the `length` of an array does not run a reaction again that reads only other properties** (req state.proxy.get-tracking), that is, neither `length` nor an index that the
  assignment removes. -/
theorem length_quiet (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (W : World E g st h)
    (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (ha : r.isArray = true) (hls : srcOf r.sources .length = some ls)
    (hh : cur h st.src.val ls ≠ .missing) (hn : NoSetter E h r .length) (hv : ∀ h : H P, toLen E (.prim p) h = .ret (.ok n h))
    (hd : ∀ d ∈ st.effDeps e, ∃ k s, d.sig = .src s ∧ srcOf r.sources k = some s ∧ k ≠ .length ∧ ∀ m, k = .idx m → n ≤ m → lenOfSV E (cur h st.src.val ls) ≤ m)
    (hs : e ∈ (topRun g (top (setValY E o .length (.prim p))) st).sched) : e ∈ st.sched := by
  have hk := W.ok.finish
  have hr' : prxAt (endRun h) i = some r := hr
  refine Rows46Fin.top_quiet st h W.mem _ e (fun d hdm => ?_) hs
  obtain ⟨k, s, h1, h2, h3, h4⟩ := hd d hdm
  have hpos := W.ok.wf.srcs _ ((allSrcs_mem hr).2 _ (srcOf_mem _ _ _ h2))
  refine ⟨s, h1, Nat.ne_of_gt hpos.1, ?_⟩
  obtain ⟨h', σ', a, _⟩ := length_run (eq := g.srcEquals) hG hF hT W.eqs hk ho hr' (mayWrite_of _ _ (.inl rfl)) ha hls hh hn (hv _)
  refine a.quiet ?_
  rintro (h5 | h5 | ⟨m, h5, h6, h7⟩)
  · subst h5; exact h3 (hk.inj hr' h2 hls)
  · exact hk.ver_ne hr' h2 h5.symm
  · exact absurd (h4 m (hk.inj hr' h2 h7) h5) (Nat.not_le.2 h6)

end machine

end SvelteReactivity.Pkg04State08
