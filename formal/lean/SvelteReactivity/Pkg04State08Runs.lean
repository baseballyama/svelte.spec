/-
  Annex D.1, package 04-state-08: the runs of the steps of the writes of `Pkg04State08.lean`.

  * `Does`: a run that completes, with its result, the memory and the values after it, and the sources that it may write.
  * `Took`: what CreateStateProxy gives for a value, in any reaction; `Stored`: the memory after the source of a property was
    created or found and Set was performed (steps 6 and 7 of sec-stateproxyset, steps 5 to 7 of
    sec-stateproxydefineownproperty).
  * `storeNew_does`, `storeOld_does`, `grow_does`: the runs. `store_changes`: Set changes the source when the value
    differs.

  Clause references: sec-createstateproxy, sec-createpropertysource, sec-stateproxyset, sec-stateproxydefineownproperty,
  sec-set, sec-internalset.
-/
import SvelteReactivity.Pkg04State08
import SvelteReactivity.Rows46FinDefine

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Mono mono_changes changes_or_same srcOf_append srcOf_append_some addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### Runs that complete -/

theorem written_append : ∀ (a b : List (Prg.Act (SV P))), Prg.Act.written (a ++ b) = Prg.Act.written a ++ Prg.Act.written b
  | [], _ => rfl
  | .get _ :: a, b => written_append a b
  | .peek _ :: a, b => written_append a b
  | .set _ _ :: a, b => by simp only [List.cons_append, Prg.Act.written, written_append a b]

/-- The run of `m` from the memory `h` and the values `σ` completes with `a`, `h'` and `σ'`, and performs Set only on sources
  that satisfy `W`. -/
def Does (eq : Nat → SV P → SV P → Bool) {α : Type} (m : M P α) (h : H P) (σ : Nat → SV P) (a : α) (h' : H P) (σ' : Nat → SV P)
    (W : Nat → Prop) : Prop :=
  ∃ A, (m h).exec eq σ = (.ok a h', A, σ') ∧ ∀ x ∈ Prg.Act.written A, W x

namespace Does
variable {α β : Type} {m : M P α} {f : α → M P β} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {a : α} {b : β} {W : Nat → Prop}

theorem pure (a : α) (h : H P) (σ : Nat → SV P) (W : Nat → Prop) : Does eq (M.pure a) h σ a h σ W := ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem getH (h : H P) (σ : Nat → SV P) (W : Nat → Prop) : Does eq M.getH h σ h h σ W := ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem ret (hm : m h = .ret (.ok a h1)) (σ : Nat → SV P) (W : Nat → Prop) : Does eq m h σ a h1 σ W :=
  ⟨[], by rw [hm]; rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem peek (s : Nat) (h : H P) (σ : Nat → SV P) (W : Nat → Prop) : Does eq (M.peekS s) h σ (cur h σ s) h σ W :=
  ⟨[.peek s], rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem bind (h1' : Does eq m h σ a h1 σ1 W) (h2' : Does eq (f a) h1 σ1 b h2 σ2 W) : Does eq (M.bind m f) h σ b h2 σ2 W := by
  obtain ⟨A, e1, w1⟩ := h1'
  obtain ⟨B, e2, w2⟩ := h2'
  refine ⟨A ++ B, by rw [bind_ok e1, e2], fun x hx => ?_⟩
  rw [written_append] at hx
  exact (List.mem_append.1 hx).elim (w1 x) (w2 x)

theorem mono {W' : Nat → Prop} (hd : Does eq m h σ a h1 σ1 W) (hw : ∀ x, W x → W' x) : Does eq m h σ a h1 σ1 W' := by
  obtain ⟨A, e, w⟩ := hd; exact ⟨A, e, fun x hx => hw x (w x hx)⟩

/-- A source that the run may not write is not changed by it. -/
theorem quiet (hd : Does eq m h σ a h1 σ1 W) {x : Nat} (hx : ¬ W x) : ¬ (m h).Changes eq x σ := by
  obtain ⟨A, e, w⟩ := hd
  intro hc
  have := Rows46Fin.changes_written eq x σ _ hc
  rw [e] at this
  exact hx (w x this)

theorem same (hd : Does eq m h σ a h1 σ1 W) {x : Nat} (hx : ¬ W x) : σ1 x = σ x := by
  have h3 := (changes_or_same (eq := eq) x (m h) σ).resolve_left (hd.quiet hx)
  obtain ⟨A, e, w⟩ := hd
  rw [e] at h3; exact h3

/-- A source with another value after the run is changed by it. -/
theorem changes (hd : Does eq m h σ a h1 σ1 W) {x : Nat} (hx : σ1 x ≠ σ x) : (m h).Changes eq x σ := by
  obtain ⟨A, e, w⟩ := hd
  refine (changes_or_same (eq := eq) x (m h) σ).resolve_right (fun h3 => hx ?_)
  rw [e] at h3; exact h3

end Does

/-! ### CreateStateProxy -/

/-- CreateStateProxy makes a state proxy for the value: a plain object or an array that is no state proxy yet. -/
def Proxyable (E : Env P) (h : H P) (v : XJ P) : Prop :=
  isStateProxy E v = false ∧ (kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array)

/-- What CreateStateProxy(v) does (sec-createstateproxy): it gives `pv`. -/
structure Took (E : Env P) (h : H P) (v pv : XJ P) (h' : H P) : Prop where
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∀ x, x < h.nsrc → M.initOf h'.inits x = M.initOf h.inits x
  owned : ∀ x, x < h.nsrc → (x ∈ h'.owned ↔ x ∈ h.owned)
  prx : ∀ j r, prxAt h j = some r → prxAt h' j = some r
  kept : ¬ Proxyable E h v → pv = v
  made : Proxyable E h v → pv = .prx h.prx.length ∧ prxAt h h.prx.length = none ∧ ∃ r', prxAt h' h.prx.length = some r' ∧ r'.target = v ∧
    (r'.isArray = true ↔ kindOf E h.objs v = some .array)

theorem Took.refl {h : H P} {v : XJ P} (hv : ¬ Proxyable E h v) : Took E h v v h :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ h => h, fun _ => rfl, fun h => absurd h hv⟩

theorem mkProxyO_took (own : Bool) (v : XJ P) (arr : Bool) (h : H P) (hv : Proxyable E h v)
    (hk : kindOf E h.objs v = some (if arr then .array else .plain)) :
    ∃ h', mkProxyO E own v arr h = .ret (.ok (.prx h.prx.length) h') ∧ Took E h v (.prx h.prx.length) h' := by
  have hold : ∀ (r0 : PR P) (j : Nat) (r : PR P), h.prx[j]? = some r → (h.prx ++ [r0])[j]? = some r := fun r0 j r hj => by
    rw [List.getElem?_append_left (lt_of_getElem?_some hj)]; exact hj
  cases arr
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, fun x hx => Pkg04State05.initOf_append x h.nsrc hx _ _ (by simp), fun x hx => ?_,
      fun j r hj => hold _ j r hj, fun hn => absurd hv hn, fun _ => ⟨rfl, by simp [prxAt], _, by simp [prxAt]; rfl, rfl, by simp [hk]⟩⟩
    dsimp only
    split
    · simp; omega
    · exact Iff.rfl
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, fun x hx => ?_, fun x hx => ?_,
      fun j r hj => hold _ j r hj, fun hn => absurd hv hn, fun _ => ⟨rfl, by simp [prxAt], _, by simp [prxAt]; rfl, rfl, by simp [hk]⟩⟩
    · rw [List.append_assoc]; exact Pkg04State05.initOf_append x h.nsrc hx _ _ (by simp)
    · dsimp only
      split
      · simp; omega
      · exact Iff.rfl

/-- CreateStateProxy(v) (sec-createstateproxy) completes at once, without reading or writing a source. -/
theorem proxifyO_took (own : Bool) (v : XJ P) (h : H P) : ∃ pv h', proxifyO E own v h = .ret (.ok pv h') ∧ Took E h v pv h' := by
  by_cases hs : isStateProxy E v = true
  · exact ⟨v, h, by simp [proxifyO, hs, M.pure], .refl (fun hp => by have := hp.1; rw [hs] at this; cases this)⟩
  · have hs' : isStateProxy E v = false := by simpa using hs
    by_cases hk : kindOf E h.objs v = some .plain
    · obtain ⟨h', h1, h2⟩ := mkProxyO_took own v false h ⟨hs', .inl hk⟩ hk
      exact ⟨_, h', by simp only [proxifyO, hs', hk, Bool.false_eq_true, ite_false]; exact h1, h2⟩
    · by_cases hk' : kindOf E h.objs v = some .array
      · obtain ⟨h', h1, h2⟩ := mkProxyO_took own v true h ⟨hs', .inr hk'⟩ hk'
        exact ⟨_, h', by simp only [proxifyO, hs', hk', Bool.false_eq_true, ite_false]; exact h1, h2⟩
      · refine ⟨v, h, ?_, .refl (fun hp => hp.2.elim hk hk')⟩
        simp only [proxifyO, hs', Bool.false_eq_true, ite_false]
        rfl

/-- The two ways to convert a value: by the running reaction, or as if by the one that created the proxy. -/
def Conv1 (E : Env P) (v : XJ P) (c : M P (XJ P)) : Prop := ∀ h, ∃ pv h', c h = .ret (.ok pv h') ∧ Took E h v pv h'

theorem conv_proxify (v : XJ P) : Conv1 E v (proxify E v) := fun h => proxifyO_took _ v h
theorem conv_nested (r : PR P) (v : XJ P) : Conv1 E v (nested E r v) := fun h => proxifyO_took _ v h

theorem Took.cur {h h' : H P} {v pv : XJ P} (ht : Took E h v pv h') (σ : Nat → SV P) {x : Nat} (hx : x < h.nsrc) :
    cur h' σ x = cur h σ x := by
  unfold Pkg04State05.cur M.resolve
  cases σ x <;> simp only
  exact ht.inits x hx

/-! ### The memory of a program -/

/-- A memory of a run: well formed, and fresh for the values of the sources (sec-state-proxy-records, sec-createsource). -/
structure Ok (E : Env P) (h : H P) (σ : Nat → SV P) : Prop where
  wf : WF E h
  fresh : Fresh h σ

theorem Ok.src {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) : s < h.nsrc := (srcOf_lt E h hk.wf i r hr k s hs).2

theorem Ok.ver {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) : r.version < h.nsrc :=
  (hk.wf.srcs _ (allSrcs_mem hr).1).2

theorem Ok.ver_ne {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) : r.version ≠ s := Rows46Fin.version_ne_src E h hk.wf i r hr k s hs

/-- Two keys of a proxy have two sources. -/
theorem Ok.inj {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k k' : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) (hs' : srcOf r.sources k' = some s) : k = k' := by
  have hn := Rows46Fin.nodup_block h.prx i r hr hk.wf.nodup
  have hn := (List.nodup_cons.1 hn).2
  have h1 := srcOf_mem _ _ _ hs
  have h2 := srcOf_mem _ _ _ hs'
  revert hn h1 h2
  generalize r.sources = l
  intro hn h1 h2
  induction l with
  | nil => cases h1
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · rw [← h1] at h2; cases h2; rfl
    · exact absurd ⟨_, h2, by rw [← h1]⟩ hn.1
    · exact absurd ⟨_, h1, by rw [← h2]⟩ hn.1
    · exact ih hn.2 h1 h2

/-! ### CreatePropertySource -/

/-- The entry of a key in [[Sources]] after CreatePropertySource, or nothing new if it has one. -/
def addKey (l : List (PKey × Nat)) (k : PKey) (s : Nat) : List (PKey × Nat) := if (srcOf l k).isSome then l else l ++ [(k, s)]

theorem srcOf_append_ne : ∀ {l : List (PKey × Nat)} {k k' : PKey} {s : Nat}, k' ≠ k → srcOf (l ++ [(k, s)]) k' = srcOf l k'
  | [], k, k', s, hk => by simp [srcOf, Ne.symm hk]
  | (a, b) :: l, k, k', s, hk => by
    simp only [List.cons_append, srcOf]
    split
    · rfl
    · exact srcOf_append_ne hk

theorem addKey_ne {l : List (PKey × Nat)} {k k' : PKey} {s : Nat} (hk : k' ≠ k) : srcOf (addKey l k s) k' = srcOf l k' := by
  unfold addKey; split
  · rfl
  · exact srcOf_append_ne hk

theorem addKey_some {l : List (PKey × Nat)} {k : PKey} {s t : Nat} (h : srcOf l k = some t) : addKey l k s = l := by simp [addKey, h]

theorem addKey_none {l : List (PKey × Nat)} {k : PKey} {s : Nat} (h : srcOf l k = none) : addKey l k s = l ++ [(k, s)] := by simp [addKey, h]

/-- What CreatePropertySource(P, k, x) does (sec-createpropertysource): the new source is `h.nsrc`. -/
structure Made (h : H P) (i : Nat) (r : PR P) (k : PKey) (x : SV P) (h' : H P) : Prop where
  rec_ : prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] }
  others : ∀ j, j ≠ i → prxAt h' j = prxAt h j
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  nsrc : h'.nsrc = h.nsrc + 1
  inits : h'.inits = h.inits ++ [(h.nsrc, x)]
  owned : h'.owned = if ownAs h r.born then h.owned ++ [h.nsrc] else h.owned

theorem createProp_made {h : H P} {i : Nat} {r : PR P} (k : PKey) (x : SV P) (hr : prxAt h i = some r) :
    ∃ h', createProp i k x h = .ret (.ok h.nsrc h') ∧ Made h i r k x h' := by
  let h1 : H P := { h with nsrc := h.nsrc + 1, owned := if ownAs h r.born then h.owned ++ [h.nsrc] else h.owned, inits := h.inits ++ [(h.nsrc, x)] }
  have hp : addSrcH i k h.nsrc h1 = { h1 with prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } } := by
    unfold addSrcH
    have : prxAt h1 i = some r := hr
    rw [this]
  refine ⟨addSrcH i k h.nsrc h1, ?_, addSrc_at k (h := h1) hr, fun j hj => ?_, by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp]⟩
  · unfold createProp
    simp only [hr, M.bind, M.newSrc, Prg.bind, addSource_eq, M.pure]
    rfl
  · rw [hp]; exact lset_getElem?_ne h.prx i j _ hj

theorem Made.cur {h h' : H P} {i : Nat} {r : PR P} {k : PKey} {x : SV P} (hm : Made h i r k x h') (σ : Nat → SV P) {y : Nat} (hy : y < h.nsrc) :
    cur h' σ y = cur h σ y := by
  unfold Pkg04State05.cur M.resolve
  cases σ y <;> simp only
  rw [hm.inits]; exact Pkg04State05.initOf_append y h.nsrc hy _ _ (by simp)

theorem Made.new {h h' : H P} {i : Nat} {r : PR P} {k : PKey} {x : SV P} (hm : Made h i r k x h') {σ : Nat → SV P} (hf : Fresh h σ) :
    Pkg04State05.cur h' σ h.nsrc = x := by
  obtain ⟨h1, h2, _⟩ := hf.next
  unfold Pkg04State05.cur M.resolve
  rw [h1]
  simp only
  rw [hm.inits]; exact initOf_append_fresh _ _ _ h2

/-! ### The Set of the source of a property -/

/-- The source holds the value, or a value that StrictEquals finds equal to it (step 1 of sec-internalset). -/
def Holds (O : POracle P) (w : SV P) (v : XJ P) : Prop := w = .js v ∨ svEq O (.js v) w = true

theorem Holds.not_missing {O : POracle P} {w : SV P} {v : XJ P} (h : Holds O w v) : w ≠ .missing := by
  rcases h with rfl | h
  · exact fun h => (by cases h)
  · rintro rfl; cases h

theorem Holds.obj {O : POracle P} {w : SV P} {v : XJ P} (h : Holds O w v) (hv : ∀ p, v ≠ .prim p) : w = .js v :=
  h.elim id (svEq_obj hv)

/-- The memory after the value `v` was stored for the key `k` of the proxy `i`, in the source `s` with the converted value `pv`. -/
structure Stored (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (s : Nat) (pv : XJ P) (h' : H P) (σ' : Nat → SV P) :
    Prop where
  rec_ : prxAt h' i = some { r with sources := addKey r.sources k s }
  src : srcOf r.sources k = some s ∨ (srcOf r.sources k = none ∧ s = h.nsrc)
  others : ∀ j r', j ≠ i → prxAt h j = some r' → prxAt h' j = some r'
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  nsrc : h.nsrc ≤ h'.nsrc
  lt : s < h'.nsrc
  inits : ∀ x, x < h.nsrc → M.initOf h'.inits x = M.initOf h.inits x
  owned : ∀ x, x < h.nsrc → (x ∈ h'.owned ↔ x ∈ h.owned)
  vals : ∀ x, x ≠ s → σ' x = σ x
  holds : Holds E.O (cur h' σ' s) pv
  kept : ¬ Proxyable E h v → pv = v
  made : Proxyable E h v → ∃ n, pv = .prx n ∧ prxAt h n = none ∧ ∃ r', prxAt h' n = some r' ∧ r'.target = v ∧ (r'.isArray = true ↔ kindOf E h.objs v = some .array)

theorem Stored.cur {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (hs : Stored E h σ i r k v s pv h' σ')
    {x : Nat} (hx : x < h.nsrc) (hn : x ≠ s) : cur h' σ' x = cur h σ x := by
  unfold Pkg04State05.cur M.resolve
  rw [hs.vals x hn]
  cases σ x <;> simp only
  exact hs.inits x hx

theorem Stored.srcOf {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (hs : Stored E h σ i r k v s pv h' σ') :
    srcOf (addKey r.sources k s) k = some s := by
  rcases hs.src with h1 | ⟨h1, _⟩
  · rw [addKey_some h1]; exact h1
  · rw [addKey_none h1]; exact srcOf_append h1

theorem holds_setTo (O : POracle P) (h : H P) (σ : Nat → SV P) (s : Nat) (v : XJ P) : Holds O (cur h (setTo O h σ s (.js v)) s) v := by
  rw [cur_setTo]
  split
  · exact .inl rfl
  · rename_i hc; exact .inr (by simpa using hc)

theorem put_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {v : XJ P} {c : M P (XJ P)} (hc : Conv1 E v c) {h : H P} {s : Nat} (hs : s < h.nsrc)
    (σ : Nat → SV P) : ∃ pv h', c h = .ret (.ok pv h') ∧ Took E h v pv h' ∧ Does eq (put E s c) h σ () h' (setTo E.O h' σ s (.js pv)) (· = s) := by
  obtain ⟨pv, h', e, ht⟩ := hc h
  refine ⟨pv, h', e, ht, .bind (.ret e σ _) ⟨_, setSrc_exec E.O eq σ h' s (.js pv) (Nat.lt_of_lt_of_le hs ht.nsrc) (hEq s), fun x hx => ?_⟩⟩
  simp only [Prg.Act.written] at hx
  split at hx
  · simpa [Prg.Act.written] using hx
  · cases hx

/-- The Set of a source that exists (step 7 of sec-stateproxyset). -/
theorem storeOld_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {v : XJ P} {c : M P (XJ P)} (hc : Conv1 E v c) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s) :
    ∃ pv h' σ', Does eq (storeOld E s c) h σ (decide (cur h σ s ≠ .missing)) h' σ' (· = s) ∧ Stored E h σ i r k v s pv h' σ' := by
  have hl := hk.src hr hs
  obtain ⟨pv, h', e, ht, hd⟩ := put_does hEq hc hl σ
  refine ⟨pv, h', _, .bind (.peek s h σ _) (.bind hd (.pure _ _ _ _)), ?_⟩
  exact ⟨by rw [addKey_some hs]; exact ht.prx i r hr, .inl hs, fun j r' _ hj => ht.prx j r' hj, ht.objs, ht.rx, ht.untrack, ht.run, ht.nsrc,
    Nat.lt_of_lt_of_le hl ht.nsrc, ht.inits, ht.owned, fun x hx => setTo_ne _ _ _ _ _ _ hx, holds_setTo _ _ _ _ _, ht.kept,
    fun hp => by obtain ⟨a, b, c⟩ := ht.made hp; exact ⟨_, a, b, c⟩⟩

/-- A new source for the key, and its Set (step 6.a of sec-stateproxyset). -/
theorem storeNew_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) (v : XJ P) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ)
    {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) :
    ∃ pv h' σ', Does eq (storeNew E i k v) h σ () h' σ' (· = h.nsrc) ∧ Stored E h σ i r k v h.nsrc pv h' σ' := by
  obtain ⟨h1, e1, hm⟩ := createProp_made k (.js .undef) hr
  obtain ⟨pv, h', e, ht, hd⟩ := put_does (eq := eq) (s := h.nsrc) hEq (conv_proxify v) (by rw [hm.nsrc]; exact Nat.lt_succ_self _) σ
  have hp : Proxyable E h1 v ↔ Proxyable E h v := by unfold Proxyable; rw [hm.objs]
  have hle : h.nsrc ≤ h1.nsrc := by rw [hm.nsrc]; exact Nat.le_succ _
  have hlt : ∀ {x}, x < h.nsrc → x < h1.nsrc := fun hx => Nat.lt_of_lt_of_le hx hle
  refine ⟨pv, h', _, .bind (.ret e1 σ _) hd, ⟨by rw [addKey_none hs]; exact ht.prx i _ hm.rec_, .inr ⟨hs, rfl⟩,
    fun j r' hj hr' => ht.prx j r' (by rw [hm.others j hj]; exact hr'), ht.objs.trans hm.objs, ht.rx.trans hm.rx, ht.untrack.trans hm.untrack, ht.run.trans hm.run,
    Nat.le_trans hle ht.nsrc, Nat.lt_of_lt_of_le (by rw [hm.nsrc]; exact Nat.lt_succ_self _) ht.nsrc,
    fun x hx => (ht.inits x (hlt hx)).trans (by rw [hm.inits]; exact Pkg04State05.initOf_append x h.nsrc hx _ _ (by simp)),
    fun x hx => (ht.owned x (hlt hx)).trans ?_, fun x hx => setTo_ne _ _ _ _ _ _ hx, holds_setTo _ _ _ _ _, fun h => ht.kept (fun h2 => h (hp.1 h2)), fun h2 => ?_⟩⟩
  · rw [hm.owned]; split
    · simp; omega
    · exact Iff.rfl
  · obtain ⟨a, b, r', c1, c2, c3⟩ := ht.made (hp.2 h2)
    refine ⟨_, a, ?_, r', c1, c2, by rw [← hm.objs]; exact c3⟩
    by_cases hj : h1.prx.length = i
    · rw [hj, hm.rec_] at b; cases b
    · rw [← hm.others _ hj]; exact b

/-! ### The growth of the proxy -/

/-- What step 10 of sec-stateproxyset does: [[Version]] is incremented; only the `length` of an array may change besides, for an index. -/
structure Grown (E : Env P) (h : H P) (r : PR P) (k : PKey) (σ σ' : Nat → SV P) : Prop where
  ver : cur h σ' r.version = bumpV (cur h σ r.version)
  vals : ∀ x, x ≠ r.version → ¬ (r.isArray = true ∧ (∃ n, k = .idx n) ∧ srcOf r.sources .length = some x) → σ' x = σ x

/-- The sources that step 10 may write. -/
def GrowSrc (r : PR P) (k : PKey) (x : Nat) : Prop := x = r.version ∨ (r.isArray = true ∧ (∃ n, k = .idx n) ∧ srcOf r.sources .length = some x)

theorem setS_does (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) : ∃ σ', Does eq (M.setS s v) h σ () h σ' (· = s) ∧ ∀ x, x ≠ s → σ' x = σ x := by
  have h1 := Rows46Fin.setS_res eq σ h s v
  have h2 := Rows46Fin.setS_written eq σ h s v
  have hd : Does eq (M.setS s v) h σ () h ((M.setS s v h).exec eq σ).2.2 (· = s) := ⟨_, Prod.ext h1 rfl, h2⟩
  exact ⟨_, hd, fun x hx => hd.same hx⟩

theorem bumpVersion_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) (r : PR P) (h : H P) (σ : Nat → SV P) (hv : r.version < h.nsrc) :
    ∃ σ', Does eq (bumpVersion r) h σ () h σ' (· = r.version) ∧ cur h σ' r.version = bumpV (cur h σ r.version) ∧ ∀ x, x ≠ r.version → σ' x = σ x := by
  have h1 : ¬ (σ r.version = .unset ∧ M.resolve h r.version (σ r.version) = bumpV (cur h σ r.version)) := fun ⟨_, h2⟩ => (Rows46.bumpV_ne _ h2.symm)
  have h2 : eq r.version (bumpV (cur h σ r.version)) (σ r.version) = false := by rw [hEq]; exact Rows46.svEq_bumpV E.O h r.version (σ r.version)
  refine ⟨fset σ r.version (bumpV (cur h σ r.version)), ?_, ?_, fun x hx => fset_ne _ _ hx⟩
  · unfold bumpVersion
    refine .bind (.peek _ _ _ _) ⟨[.peek r.version, .set r.version (bumpV (cur h σ r.version))], ?_, fun x hx => by simpa [Prg.Act.written] using hx⟩
    simp only [M.setS, Prg.exec, hv, h1, not_false_eq_true, and_self, ite_true, h2, Bool.false_eq_true, ite_false]
  · show M.resolve h r.version (fset σ r.version (bumpV (cur h σ r.version)) r.version) = _
    rw [fset_same]
    generalize cur h σ r.version = w
    cases w <;> rfl

theorem grow_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (hv : r.version < h.nsrc)
    (hne : srcOf r.sources .length ≠ some r.version) (k : PKey) (σ : Nat → SV P) :
    ∃ σ', Does eq (grow E i k) h σ () h σ' (GrowSrc r k) ∧ Grown E h r k σ σ' := by
  have he : ∃ σ1, Does eq (extendLen E r k) h σ () h σ1 (GrowSrc r k) ∧ (∀ x, ¬ (r.isArray = true ∧ (∃ n, k = .idx n) ∧ srcOf r.sources .length = some x) → σ1 x = σ x) := by
    unfold extendLen
    split
    · rename_i n ls hls
      split
      · rename_i ha
        by_cases hn : n ≥ lenOfSV E (cur h σ ls)
        · obtain ⟨σ1, d1, d2⟩ := setS_does (eq := eq) σ h ls (.js (.prim (E.O.ofNat (n + 1))))
          refine ⟨σ1, .bind (.peek _ _ _ _) ?_, fun x hx => d2 x (fun hh => hx ⟨ha, ⟨n, rfl⟩, by rw [hh]; exact hls⟩)⟩
          simp only [hn, ite_true]
          exact d1.mono (fun x hx => .inr ⟨ha, ⟨n, rfl⟩, by rw [hx]; exact hls⟩)
        · refine ⟨σ, .bind (.peek _ _ _ _) ?_, fun _ _ => rfl⟩
          simp only [hn, ite_false]
          exact .pure _ _ _ _
      · exact ⟨σ, .pure _ _ _ _, fun _ _ => rfl⟩
    · exact ⟨σ, .pure _ _ _ _, fun _ _ => rfl⟩
  obtain ⟨σ1, d1, d2⟩ := he
  obtain ⟨σ2, e1, e2, e3⟩ := bumpVersion_does hEq r h σ1 hv
  have hver : σ1 r.version = σ r.version := d2 _ (fun hh => hne hh.2.2)
  refine ⟨σ2, .bind (.getH _ _ _) ?_, ⟨?_, fun x hx hl => (e3 x hx).trans (d2 x hl)⟩⟩
  · simp only [hr]
    exact .bind d1 (e1.mono (fun x hx => .inl hx))
  · rw [e2]; unfold Pkg04State05.cur; rw [hver]

end SvelteReactivity.Pkg04State08
