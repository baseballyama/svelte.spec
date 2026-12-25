/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: `writable` of `svelte/store`
  (sec-svelte-store) as a store of the machine, and the requirements that speak about the current
  value of the store (store.sub.script-read, store.sub.destroyed) for it, without an assumption about
  the values that the store passes.
-/
import SvelteStdlib.Pkg03Scoping05Flush

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping05

/-- The calls of the subscribers `l` with the value `v`; an exception ends the loop. -/
def callAll (v : Val) : List Nat → SCode
  | [] => .ret .nullish
  | h :: l => .run h v fun r => match r with
    | .ok _ => callAll v l
    | .err _ => .throw .undef

/-- `writable(value)` of `svelte/store` without a start function: `subscribe` adds the subscriber and
    calls it with the value, and returns a function that removes it; `set` stores a value that
    is not equal (SafeEquals) and calls every subscriber with it. -/
def writable : Store where
  subscribe h := .opens fun l => .hold (l ++ [h]) (.cur fun v => .run h v fun _ => .ret (.obj ⟨true, .falsy⟩))
  unsub h := .opens fun l => .hold (l.filter (· ≠ h)) (.ret .nullish)
  set v := .cur fun c => if safeEq c v then .ret .nullish else .keep v (.opens fun l => callAll v l)

variable {cfg : Cfg}

/-- No call of a subscriber has been refused (`state_unsafe_mutation`: a store was set while a derived
    was evaluated). -/
def NoRefused (st : St) : Prop := ∀ h v, .refused h v ∉ st.log

theorem NoRefused.back {a b : St} (g : Grow a b) (h : NoRefused b) : NoRefused a := fun k v hm => h k v (g.mem hm)

/-- Every open subscription to the store `s` is in its list of subscriptions, and the source of its
    record has the value of the store. -/
def Synced (s : Nat) (st : St) : Prop :=
  ∀ i n k, (st.tbl i n).unsub = some k → (st.sub k).s = s → k ∈ (st.mem s).opens ∧ (st.cell (.rcd i n)).val.same (st.mem s).cur

theorem Synced.of {s : Nat} {a b : St} (h : Synced s a) (h1 : ∀ i n k, (b.tbl i n).unsub = some k → (a.tbl i n).unsub = some k)
    (h2 : ∀ k, (b.sub k).s = (a.sub k).s) (h3 : b.mem s = a.mem s)
    (h4 : ∀ i n k, (b.tbl i n).unsub = some k → (a.sub k).s = s → (b.cell (.rcd i n)).val = (a.cell (.rcd i n)).val) : Synced s b := by
  intro i n k hk hs
  rw [h2] at hs
  have := h i n k (h1 i n k hk) hs
  rw [h3, h4 i n k hk hs]; exact this

theorem setSrc_mem (md : Mode) (st : St) (x : Src) (v : Val) : (setSrc md st x v).2.mem = st.mem := by
  unfold setSrc; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem passRun_mem (md : Mode) (s h : Nat) (v : Val) (st : St) : (passRun cfg md s h v st).2.mem = st.mem := by
  unfold passRun; dsimp only
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have := setSrc_mem md st (.rcd (st.sub h).i (st.sub h).n) v
          split <;> rename_i e <;> rw [e] at this <;> exact this
  · rfl

/-- A call of a subscriber changes only the source of the record of which its subscription is the
    current one. -/
theorem passRun_cell (hf : cfg.fixed = true) (md : Mode) (s h : Nat) (v : Val) (st : St) (i n : Nat)
    (hn : (st.tbl i n).cur ≠ some h ∨ (st.sub h).s ≠ s) : ((passRun cfg md s h v st).2.cell (.rcd i n)).val = (st.cell (.rcd i n)).val := by
  unfold passRun; dsimp only
  split
  · rename_i hh
    split
    · rfl
    · split
      · rfl
      · rename_i hc
        have hc : (st.tbl (st.sub h).i (st.sub h).n).cur = some h := by simpa [hf] using hc
        have ne : Src.rcd i n ≠ .rcd (st.sub h).i (st.sub h).n := by
          intro e; injection e with e1 e2
          rcases hn with hn | hn
          · rw [e1, e2] at hn; exact hn hc
          · exact hn hh.2
        split
        · simp [note, silent, upd, ne]
        · have := setSrc_rcd_val md st (.rcd (st.sub h).i (st.sub h).n) v _ ne
          split <;> rename_i e <;> rw [e] at this <;> exact this
  · rfl

/-- The unsubscriber of a record is that of its current subscription (part of `Inv`). -/
def OpenCur (st : St) : Prop := ∀ i n k, (st.tbl i n).unsub = some k → (st.tbl i n).cur = some k

theorem InvX.openCur {x : Option Nat} {st : St} (I : InvX x st) : OpenCur st := fun i n k hk => (I.uns i n k hk).1

theorem sexec_other (hf : cfg.fixed = true) {s s' : Nat} (hne : s' ≠ s) (md : Mode) (b : By) (c : SCode) {st : St}
    (I : OpenCur st) (h : Synced s st) : Synced s (sexec cfg md b s' c st).2.2 := by
  have k := sexec_ind (cfg := cfg) (md := md) (b := b) (s := s') (P := fun y => OpenCur y ∧ Synced s y) ?_ ?_ ?_ c st ⟨I, h⟩
  · exact k.2
  · intro y i v hy
    have f := setSrc_frame md y (.sig i) v
    refine ⟨by unfold OpenCur; rw [f.tbl]; exact hy.1, hy.2.of (by rw [f.tbl]; exact fun _ _ _ h => h) (fun k => by rw [(setSrc_sub md y (.sig i) v).1]) (by rw [setSrc_mem])
      fun i' n _ _ _ => setSrc_rcd_val _ _ _ _ _ (by simp)⟩
  · intro y m hy
    refine ⟨hy.1, hy.2.of (fun _ _ _ h => h) (fun _ => rfl) ?_ fun _ _ _ _ _ => rfl⟩
    simp [upd, Ne.symm hne]
  · intro y g v hy
    have f := passRun_frame cfg md s' g v y
    refine ⟨by unfold OpenCur; rw [f.tbl]; exact hy.1, hy.2.of (by rw [f.tbl]; exact fun _ _ _ h => h) (fun k => by obtain ⟨_, e⟩ := f.sub k; rw [e])
      (by rw [passRun_mem]) fun i n k hk hs => passRun_cell hf _ _ _ _ _ _ _ ?_⟩
    rw [f.tbl] at hk
    by_cases e : g = k
    · subst e; right; rw [hs]; exact Ne.symm hne
    · left; rw [hy.1 i n k hk]; simpa using fun h => e h.symm

/-- A change that keeps the records, the stores of the subscriptions, the memory and the sources. -/
theorem Synced.same {s : Nat} {a b : St} (h : Synced s a) (h1 : b.tbl = a.tbl) (h2 : ∀ k, (b.sub k).s = (a.sub k).s) (h3 : b.mem = a.mem)
    (h4 : ∀ i n, (b.cell (.rcd i n)).val = (a.cell (.rcd i n)).val) : Synced s b :=
  h.of (by rw [h1]; exact fun _ _ _ h => h) h2 (by rw [h3]) fun i n _ _ _ => h4 i n

theorem callUnsub_synced (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (h : Nat) {st : St}
    (I : OpenCur st) (hu : ∀ i n, (st.tbl i n).unsub ≠ some h) (hs : Synced s st) :
    Synced s (callUnsub cfg md h st).2.2 := by
  have s0 : ∀ q, Synced s (setSub st h { st.sub h with closed := q }) := fun q =>
    hs.same rfl (fun k => by simp only [setSub, upd]; split <;> simp_all) rfl fun _ _ => rfl
  unfold callUnsub
  dsimp only
  split
  · exact s0 _
  · rename_i t _
    have s1 : Synced s (note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 })) :=
      (s0 _).same rfl (fun _ => rfl) rfl fun _ _ => rfl
    have I1 : OpenCur (note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 })) := I
    have u1 : ∀ i n, ((note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 })).tbl i n).unsub ≠ some h := hu
    revert s1 I1 u1
    generalize note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }) = y
    intro s1 I1 u1
    by_cases e : (st.sub h).s = s
    · rw [e, hw]
      intro i n k hk hk'
      have hk : (y.tbl i n).unsub = some k := hk
      have := s1 i n k hk hk'
      have ne : k ≠ h := fun e => u1 i n (by rw [← e]; exact hk)
      simp only [writable, sexec, upd, ite_true, List.mem_filter]
      exact ⟨⟨this.1, by simpa using ne⟩, this.2⟩
    · exact sexec_other hf e md _ _ I1 s1

theorem release_synced (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (i n : Nat) {st : St} (I : Inv st)
    (hs : Synced s st) : Synced s (release cfg md i n st).2.2 := by
  unfold release
  dsimp only
  split
  · exact hs
  · rename_i h hh
    have u := I.uns i n h hh
    have tb : ∀ i' n', ((setRec st i n { st.tbl i n with unsub := none }).tbl i' n') =
        if i' = i ∧ n' = n then { st.tbl i n with unsub := none } else st.tbl i' n' := fun _ _ => rfl
    refine callUnsub_synced hf hw md h ?_ ?_ ?_
    · intro i' n' k; rw [tb]; split
      · intro h; simp at h
      · exact I.openCur i' n' k
    · intro i' n'; rw [tb]; split
      · simp
      · rename_i hne; intro h'
        have c := I.cur i n h u.1
        have c' := I.cur i' n' h (I.uns i' n' h h').1
        exact hne ⟨c'.2.1.symm.trans c.2.1, c'.2.2.1.symm.trans c.2.2.1⟩
    · refine hs.of (fun i' n' k => ?_) (fun _ => rfl) rfl fun _ _ _ _ _ => rfl
      rw [tb]; split
      · intro h; simp at h
      · exact id

/-- What `subscribe` of `writable` does. -/
theorem writable_subscribe (md : Mode) (b : By) (s h : Nat) (st : St) :
    sexec cfg md b s (writable.subscribe h) st = (.ok (.obj ⟨true, .falsy⟩), [],
      (passRun cfg md s h (st.mem s).cur { st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } }).2) := by
  simp [writable, sexec, upd]

theorem subscribeTo_synced (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (h : Nat) {st : St}
    (I : OpenCur st) (hu : ∀ i n, (st.tbl i n).unsub ≠ some h) (hs : Synced s st) :
    Synced s (subscribeTo cfg md h st).2.2 ∧
    ((st.sub h).s = s → h < st.nsub → (st.sub h).tmp = false → (st.sub h).first = true → (st.tbl (st.sub h).i (st.sub h).n).cur = some h →
      (subscribeTo cfg md h st).1 = none →
      h ∈ ((subscribeTo cfg md h st).2.2.mem s).opens ∧
      ((subscribeTo cfg md h st).2.2.cell (.rcd (st.sub h).i (st.sub h).n)).val = ((subscribeTo cfg md h st).2.2.mem s).cur) := by
  have ss : ∀ (y : St) q, (q : Sub).s = (y.sub h).s → Synced s y → Synced s (setSub y h q) := fun y q hq hy =>
    hy.same rfl (fun k => by simp only [setSub, upd]; split <;> simp_all) rfl fun _ _ => rfl
  unfold subscribeTo
  dsimp only
  split
  · by_cases e : (st.sub h).s = s
    · rw [e, hw, writable_subscribe]
      dsimp only
      have s1 : Synced s { st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } := by
        intro i n k hk hk'
        have := hs i n k hk hk'
        simp only [upd, ite_true, List.mem_append]
        exact ⟨.inl this.1, this.2⟩
      have m1 : (({ st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } : St).mem s) = { st.mem s with opens := (st.mem s).opens ++ [h] } := by simp [upd]
      have t1 : ({ st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } : St).tbl = st.tbl := rfl
      have b1 : ({ st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } : St).sub = st.sub := rfl
      have n1 : ({ st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } : St).nsub = st.nsub := rfl
      revert s1 m1 t1 b1 n1
      generalize ({ st with mem := upd st.mem s { st.mem s with opens := (st.mem s).opens ++ [h] } } : St) = y
      intro s1 m1 t1 b1 n1
      have f := passRun_frame cfg md.untrack s h (st.mem s).cur y
      have s2 : Synced s (passRun cfg md.untrack s h (st.mem s).cur y).2 := by
        refine s1.of (by rw [f.tbl]; exact fun _ _ _ h => h) (fun k => by obtain ⟨_, e⟩ := f.sub k; rw [e]) (by rw [passRun_mem]) fun i n k hk _ => ?_
        rw [f.tbl, t1] at hk
        refine passRun_cell hf _ _ _ _ _ _ _ (.inl ?_)
        rw [t1, I i n k hk]
        intro h'; injection h' with h'; exact hu i n (by rw [← h']; exact hk)
      refine ⟨ss _ _ rfl s2, fun _ hn ht hfst hc _ => ?_⟩
      have r := run_during_subscribe (cfg := cfg) (md := md.untrack) (s := s) (v := (st.mem s).cur) (st := y) (h := h) (by rw [n1]; exact hn)
        (by rw [b1]; exact e) (by rw [b1]; exact ht) (by rw [b1, t1]; exact hc) (by rw [b1]; exact hfst)
      rw [b1] at r
      show h ∈ ((passRun cfg md.untrack s h (st.mem s).cur y).2.mem s).opens ∧ ((passRun cfg md.untrack s h (st.mem s).cur y).2.cell _).val = ((passRun cfg md.untrack s h (st.mem s).cur y).2.mem s).cur
      rw [passRun_mem, m1, r.2.1]; simp
    · have k := sexec_other hf e md.untrack (.subscribe h) ((cfg.sto (st.sub h).s).subscribe h) I hs
      refine ⟨?_, fun h' => absurd h' e⟩
      split
      · exact k
      · exact k
      · exact ss _ _ rfl k
  · exact ⟨hs, by simp⟩

theorem storeGet_synced (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (i n : Nat) (v : Val) {st : St} (I : Inv st)
    (hs : Synced s st) : Synced s (storeGet cfg md i n v st).2.2 := by
  have t := touch_eq st i n
  have s1 : Synced s (touch i n st) := hs.same t.1 (fun k => by rw [t.2.2.1]) t.2.2.2.2.2.2.1 fun _ _ => by rw [t.2.2.2.2.2.1]
  have I1 := touch_inv I i n
  unfold storeGet
  dsimp only
  split
  · exact hs
  · revert s1 I1
    generalize touch i n st = y
    intro s1 I1
    split
    · split
      · exact s1
      · split
        · rename_i s0 _
          have lt : ∀ i' n' k, (y.tbl i' n').unsub = some k → k < y.nsub := fun i' n' k hk => (I1.cur i' n' k (I1.uns i' n' k hk).1).1
          have s2 : Synced s (note (.peek y.nsub s0) (newSub y i n s0 true)) := by
            intro i' n' k hk hk'
            have hk : (y.tbl i' n').unsub = some k := hk
            refine s1 i' n' k hk ?_
            have : (note (.peek y.nsub s0) (newSub y i n s0 true)).sub k = y.sub k := by
              simp only [note, newSub, upd]; rw [ite_eq_right (Nat.ne_of_lt (lt _ _ _ hk))]
            rw [this] at hk'; exact hk'
          have o2 : OpenCur (note (.peek y.nsub s0) (newSub y i n s0 true)) := I1.openCur
          have nu : ∀ i' n', ((note (.peek y.nsub s0) (newSub y i n s0 true)).tbl i' n').unsub ≠ some y.nsub :=
            fun i' n' hk => Nat.lt_irrefl _ (lt i' n' _ hk)
          have s3 := (subscribeTo_synced hf hw md y.nsub o2 nu s2).1
          unfold peek; dsimp only
          split <;> rename_i e1 <;> rw [e1] at s3
          · exact s3
          · have p := subscribeTo_post e1
            rename_i z
            have o3 : OpenCur z := by unfold OpenCur; rw [p.1]; exact o2
            have s4 := callUnsub_synced hf hw md y.nsub o3 (by rw [p.1]; exact nu) s3
            split <;> rename_i e2 <;> rw [e2] at s4 <;> exact s4
        · exact s1
    · split
      · exact s1.same rfl (fun _ => rfl) rfl fun _ _ => rfl
      · rename_i hv
        have I2 : Inv (note (.change i n v) y) := I1.note rfl
        have s2 : Synced s (note (.change i n v) y) := s1.same rfl (fun _ => rfl) rfl fun _ _ => rfl
        have s3 := release_synced hf hw md i n I2 s2
        have I3 := release_inv hf md i n I2 (.inl ⟨v, _, fun h => hv h.symm, .inl rfl⟩)
        have u := release_unsub cfg md i n (note (.change i n v) y)
        split <;> rename_i e1 <;> rw [e1] at s3 I3 u
        · exact s3
        · rename_i ds z
          simp only at s3 I3 u
          have un : (z.tbl i n).unsub = none := by rw [u]
          unfold reopen
          split
          · have sc : Synced s (clearRec i n v z) := by
              have tb : ∀ i' n', (clearRec i n v z).tbl i' n' = if i' = i ∧ n' = n then ⟨v, none, none⟩ else z.tbl i' n' := fun _ _ => rfl
              refine s3.of (fun i' n' k => ?_) (fun _ => rfl) rfl fun i' n' k hk _ => ?_
              · rw [tb]; split
                · intro h; simp at h
                · exact id
              · rw [tb] at hk
                have : ¬(i' = i ∧ n' = n) := by intro h; rw [ite_eq_left h] at hk; simp at hk
                simp [clearRec, note, setRec, silent, upd, this]
            split <;> exact sc
          · rename_i s0 _
            have lt : ∀ i' n' k, (z.tbl i' n').unsub = some k → k < z.nsub := fun i' n' k hk => (I3.cur i' n' k (I3.uns i' n' k hk).1).1
            have o := openRec_rec (cfg := cfg) i n s0 z
            have tb : ∀ i' n', (openRec cfg i n s0 z).tbl i' n' = if i' = i ∧ n' = n then ⟨.obj s0, none, some z.nsub⟩ else z.tbl i' n' := by
              intro i' n'; simp only [openRec, hf, ite_true]; rfl
            have s4 : Synced s (openRec cfg i n s0 z) := by
              intro i' n' k hk hk'
              rw [tb] at hk
              have ne : ¬(i' = i ∧ n' = n) := by intro h; rw [ite_eq_left h] at hk; simp at hk
              rw [ite_eq_right ne] at hk
              have sk : (openRec cfg i n s0 z).sub k = z.sub k := by
                simp [openRec, hf, note, setRec, newSub, silent, upd, Nat.ne_of_lt (lt _ _ _ hk)]
              rw [sk] at hk'
              have := s3 i' n' k hk hk'
              have cm : ((openRec cfg i n s0 z).cell (.rcd i' n')).val = (z.cell (.rcd i' n')).val ∧ (openRec cfg i n s0 z).mem = z.mem := by
                simp [openRec, hf, note, setRec, newSub, silent, upd, ne]
              rw [cm.1, cm.2]; exact this
            have o4 : OpenCur (openRec cfg i n s0 z) := by
              intro i' n' k; rw [tb]; split
              · intro h; simp at h
              · exact I3.openCur i' n' k
            have nu : ∀ i' n', ((openRec cfg i n s0 z).tbl i' n').unsub ≠ some z.nsub := by
              intro i' n'; rw [tb]; split
              · simp
              · intro hk; exact Nat.lt_irrefl _ (lt i' n' _ hk)
            have k5 := subscribeTo_synced hf hw md z.nsub o4 nu s4
            dsimp only
            split <;> rename_i e2 <;> rw [e2] at k5
            · exact k5.1
            · rename_i ds' z'
              have p := subscribeTo_post e2
              rw [o.2.2.2.2] at p k5
              simp only at p k5
              have tb2 : ∀ i' n', (setRec z' i n { z'.tbl i n with unsub := some z.nsub }).tbl i' n' =
                  if i' = i ∧ n' = n then { z'.tbl i n with unsub := some z.nsub } else z'.tbl i' n' := fun _ _ => rfl
              intro i' n' k hk hk'
              have hk : ((setRec z' i n { z'.tbl i n with unsub := some z.nsub }).tbl i' n').unsub = some k := hk
              rw [tb2] at hk
              by_cases ne : i' = i ∧ n' = n
              · rw [ite_eq_left ne] at hk; injection hk with hk; subst hk
                obtain ⟨rfl, rfl⟩ := ne
                have hk' : (z'.sub z.nsub).s = s := hk'
                have := k5.2 (by rw [← hk', p.2.2.2.2.2.2.2.1]) (by rw [o.2.1]; exact Nat.lt_succ_self _) trivial trivial (by rw [o.1]) trivial
                exact ⟨this.1, .inl this.2⟩
              · rw [ite_eq_right ne] at hk; exact k5.1 i' n' k hk hk'

/-! ## `set` -/

theorem passRun_err {md : Mode} {s h : Nat} {v : Val} {st st' : St} {e : Exn} (hp : passRun cfg md s h v st = (.err e, st')) :
    .refused h v ∈ st'.log := by
  unfold passRun at hp; dsimp only at hp
  split at hp
  · split at hp
    · simp at hp
    · split at hp
      · simp at hp
      · split at hp
        · simp at hp
        · split at hp <;> simp at hp
          rw [← hp.2]; simp [note]
  · simp at hp

theorem callAll_synced (hf : cfg.fixed = true) {s : Nat} (md : Mode) (b : By) (v : Val) (l : List Nat) :
    ∀ st, Inv st → NoRefused (sexec cfg md b s (callAll v l) st).2.2 →
      (sexec cfg md b s (callAll v l) st).2.2.mem = st.mem ∧
      ∀ i n k, (st.tbl i n).unsub = some k → (st.sub k).s = s → ((st.cell (.rcd i n)).val.same v ∨ k ∈ l) →
        ((sexec cfg md b s (callAll v l) st).2.2.cell (.rcd i n)).val.same v := by
  induction l with
  | nil => intro st I _; exact ⟨rfl, fun i n k _ _ h => h.elim id (by simp)⟩
  | cons h l ih =>
    intro st I hr
    have f := passRun_frame cfg md s h v st
    have I1 := I.passRun cfg hf md s h v
    have m1 := passRun_mem (cfg := cfg) md s h v st
    have c1 := passRun_cell hf md s h v st
    unfold callAll at hr ⊢
    simp only [sexec] at hr ⊢
    cases e : passRun cfg md s h v st with
    | mk r y =>
      rw [e] at hr f I1 m1 c1; simp only at hr f I1 m1 c1 ⊢
      cases r with
      | err x => exact absurd (passRun_err e) (hr h v)
      | ok w =>
        simp only at hr ⊢
        have k := ih y I1 hr
        refine ⟨k.1.trans m1, fun i n g hg hs hh => k.2 i n g (by rw [f.tbl]; exact hg) (by obtain ⟨_, e⟩ := f.sub g; rw [e]; exact hs) ?_⟩
        have u := I.uns i n g hg
        have c := I.cur i n g u.1
        by_cases eg : g = h
        · subst eg
          left
          unfold passRun at e; dsimp only at e
          rw [ite_eq_left ⟨c.1, hs⟩, c.2.2.2.1, u.2.2.1, c.2.1, c.2.2.1, u.1] at e
          simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, and_false] at e
          split at e
          · simp at e
          · rename_i w' z e1
            simp only [Prod.mk.injEq, Res.ok.injEq] at e
            have := setSrc_val e1
            rw [← e.2]; exact this
        · rcases hh with hh | hh
          · left; rw [c1 i n (.inl (by rw [u.1]; simpa using eg))]; exact hh
          · right; exact (List.mem_cons.1 hh).resolve_left eg

/-- After `set` of a `writable` the value of the store is the value set. -/
theorem callSet_synced (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (s' : Nat) (v : Val) {st : St} (I : Inv st)
    (hs : Synced s st) (hr : NoRefused (callSet cfg md s' v st).2.2) :
    Synced s (callSet cfg md s' v st).2.2 ∧
    (s' = s → cfg.callable s = true → ((callSet cfg md s' v st).2.2.mem s).cur.same v) := by
  unfold callSet at hr ⊢
  split
  · rename_i hc; rw [ite_eq_left hc] at hr
    have s1 : Synced s (note (.setCall s' v) st) := hs.same rfl (fun _ => rfl) rfl fun _ _ => rfl
    have I1 : Inv (note (.setCall s' v) st) := I.note rfl
    revert s1 I1 hr
    generalize note (.setCall s' v) st = y
    intro hr s1 I1
    by_cases e : s' = s
    · subst e
      rw [hw] at hr ⊢
      simp only [writable, sexec] at hr ⊢
      by_cases es : safeEq (y.mem s').cur v = true
      · rw [ite_eq_left es]
        exact ⟨s1, fun _ _ => same_of_safeEq es⟩
      · rw [ite_eq_right es] at hr ⊢
        simp only [sexec] at hr ⊢
        have mm : ∀ z : St, z.mem = upd y.mem s' { y.mem s' with cur := v } → (z.mem s').cur = v ∧ (z.mem s').opens = (y.mem s').opens := by
          intro z h; rw [h]; simp [upd]
        have I2 : Inv { y with mem := upd y.mem s' { y.mem s' with cur := v } } :=
          I1.same rfl (fun _ _ h => h) rfl rfl rfl rfl fun _ _ => rfl
        have k := callAll_synced hf md (.set s') v _ _ I2 hr
        have f := sexec_frame cfg md (.set s') s' (callAll v ((upd y.mem s' { y.mem s' with cur := v } s').opens))
          { y with mem := upd y.mem s' { y.mem s' with cur := v } }
        have m := mm _ k.1
        refine ⟨fun i n g hg hk => ?_, fun _ _ => .inl m.1⟩
        rw [f.tbl] at hg
        have hk : (y.sub g).s = s' := by obtain ⟨_, e⟩ := f.sub g; rw [e] at hk; exact hk
        have o := s1 i n g hg hk
        rw [m.1, m.2]
        exact ⟨o.1, k.2 i n g hg hk (.inr (by simp only [upd, ite_true]; exact o.1))⟩
    · exact ⟨sexec_other hf e md _ _ I1.openCur s1, fun h => absurd h e⟩
  · rename_i hc; exact ⟨hs, fun e h => absurd (e ▸ h) hc⟩

/-! ## Every point of every run -/

theorem synced_of_steps (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) {C : List Code} {a b : St} (h : Steps cfg C a b)
    (I : Inv a) (hs : Synced s a) (hr : NoRefused b) : Synced s b := by
  induction h with
  | refl => exact hs
  | note st e he hst ih => exact (ih (hr.back (grow_note _ _))).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | sig st md i v hst ih =>
    have f := setSrc_frame md st (.sig i) v
    exact (ih (hr.back f.grow)).same f.tbl (fun k => by rw [(setSrc_sub md st (.sig i) v).1]) (setSrc_mem _ _ _ _)
      fun _ _ => setSrc_rcd_val _ _ _ _ _ (by simp)
  | storeGet st md i n v ho hst ih => exact storeGet_synced hf hw md i n v (hst.inv hf I) (ih (hr.back (grow_storeGet _ _ _ _ _ _)))
  | callSet st md s' v hst ih => exact (callSet_synced hf hw md s' v (hst.inv hf I) (ih (hr.back (grow_callSet _ _ _ _ _))) hr).1
  | assign st md i n k v hst ih =>
    have I1 := (hst.inv hf I).setSig md k v
    have f := setSrc_frame md st (.sig k) v
    have s1 : Synced s (setSrc md st (.sig k) v).2 := (ih (hr.back (grow_assignName _ _ _ _ _ _ _))).same f.tbl
      (fun j => by rw [(setSrc_sub md st (.sig k) v).1]) (setSrc_mem _ _ _ _) fun _ _ => setSrc_rcd_val _ _ _ _ _ (by simp)
    unfold assignName
    split <;> rename_i e0 <;> rw [e0] at s1 I1
    · exact s1
    · rename_i y
      split
      · have s2 := release_synced hf hw md i n (st := note (.assign i n v) y) (I1.note rfl) (s1.same rfl (fun _ => rfl) rfl fun _ _ => rfl)
        split <;> rename_i e1 <;> rw [e1] at s2
        · exact s2
        · rename_i z
          have tb : ∀ i' n', (dropRec i n z).tbl i' n' = if i' = i ∧ n' = n then ⟨.null, none, none⟩ else z.tbl i' n' := fun _ _ => rfl
          refine Synced.of (a := z) s2 (fun i' n' k => ?_) (fun _ => rfl) rfl fun i' n' k hk _ => ?_
          · show ((dropRec i n z).tbl i' n').unsub = _ → _
            rw [tb]; split
            · intro h; simp at h
            · exact id
          · have hk : ((dropRec i n z).tbl i' n').unsub = some k := hk
            rw [tb] at hk
            have : ¬(i' = i ∧ n' = n) := by intro h; rw [ite_eq_left h] at hk; simp at hk
            simp [dropRec, note, setRec, silent, upd, this]
      · exact s1
  | commit st0 st d r ds _ hst _ _ ih =>
    have e : (commit st d r ds).log = st.log ∧ (commit st d r ds).tbl = st.tbl ∧ (commit st d r ds).sub = st.sub ∧
        (commit st d r ds).mem = st.mem ∧ (commit st d r ds).cell = st.cell := by
      unfold commit; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (ih (by unfold NoRefused at hr ⊢; rw [e.1] at hr; exact hr)).same e.2.1 (fun k => by rw [e.2.2.1]) e.2.2.2.1 fun _ _ => by rw [e.2.2.2.2]
  | mount st e he hst ih => exact (ih (hr.back ((grow_setEff _ _ _).trans (grow_note _ _)))).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | stop st e he hst ih => exact (ih (hr.back ((grow_setEff _ _ _).trans (grow_note _ _)))).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | disarm st e hst ih => exact (ih hr).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | ran st st' e ds _ hst hg ih ih' => exact (ih' hr).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | begin st p v f hst ih => exact (ih hr).same rfl (fun _ => rfl) rfl fun _ _ => rfl
  | close st i hst ih =>
    have s0 := ih (hr.back (grow_close _ _ _))
    have ra : ∀ ns y, Inv y → .destroy i ∈ y.log → Synced s y → Synced s (releaseAll cfg i ns y) := by
      intro ns
      induction ns with
      | nil => intro y _ _ h; exact h
      | cons n ns ih2 =>
        intro y I1 hd h
        have I2 := release_inv hf .teardown i n I1 (.inr hd)
        have h2 := release_synced hf hw .teardown i n I1 h
        have hd2 := (grow_release cfg .teardown i n y).mem hd
        unfold releaseAll; dsimp only
        split
        · exact ih2 _ I2 hd2 h2
        · exact ih2 _ (I2.note rfl) (List.mem_cons_of_mem _ hd2) (h2.same rfl (fun _ => rfl) rfl fun _ _ => rfl)
    unfold close
    split
    · exact s0
    · exact (ra (st.keys i).reverse (note (.destroy i) st) ((hst.inv hf I).note rfl) (by simp [Pkg03Scoping05.note])
        (s0.same rfl (fun _ => rfl) rfl fun _ _ => rfl)).same rfl (fun _ => rfl) rfl fun _ _ => rfl

/-- At every point of every run, a `writable` store and the open subscriptions to it agree. -/
theorem Reach.synced {st : St} (h : Reach cfg st) (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (hr : NoRefused st) :
    Synced s st := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact synced_of_steps hf hw h (inv_init sig cur) (fun i n k hk => by simp [init] at hk) hr

/-! ## The records of a `writable` store have an open subscription -/

/-- Every call of `subscribe` of the store `s` that returned something returned a function. -/
def Fns (s : Nat) (st : St) : Prop := ∀ h o, (st.sub h).s = s → (st.sub h).res = some o → o = ⟨true, .falsy⟩

theorem Fns.of {s : Nat} {a b : St} (h : Fns s a) (h1 : ∀ k, (b.sub k).s = (a.sub k).s ∧ (b.sub k).res = (a.sub k).res) : Fns s b := by
  intro k o h2 h3; rw [(h1 k).1] at h2; rw [(h1 k).2] at h3; exact h k o h2 h3

theorem Fns.frame {s : Nat} {a b : St} (h : Fns s a) (f : SFrame a b) : Fns s b :=
  h.of fun k => by obtain ⟨g, e⟩ := f.sub k; rw [e]; exact ⟨rfl, rfl⟩

theorem fns_callUnsub {s : Nat} (md : Mode) (h : Nat) {st : St} (hs : Fns s st) : Fns s (callUnsub cfg md h st).2.2 := by
  have s0 : Fns s (setSub st h { st.sub h with closed := (st.sub h).closed + 1 }) :=
    hs.of fun k => by simp only [setSub, upd]; split <;> simp_all
  unfold callUnsub; dsimp only; split
  · exact s0
  · rename_i t _
    have s1 : Fns s (note (.unsub h t) (setSub st h { st.sub h with closed := (st.sub h).closed + 1 })) := s0.of fun _ => ⟨rfl, rfl⟩
    exact s1.frame (sexec_frame _ _ _ _ _ _)

theorem fns_release {s : Nat} (md : Mode) (i n : Nat) {st : St} (hs : Fns s st) : Fns s (release cfg md i n st).2.2 := by
  unfold release; dsimp only; split
  · exact hs
  · exact fns_callUnsub md _ (hs.of fun _ => ⟨rfl, rfl⟩)

theorem fns_subscribeTo {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (h : Nat) {st : St} (hs : Fns s st) :
    Fns s (subscribeTo cfg md h st).2.2 := by
  unfold subscribeTo; dsimp only
  split
  · have f := sexec_frame cfg md.untrack (.subscribe h) (st.sub h).s ((cfg.sto (st.sub h).s).subscribe h) st
    split
    · exact hs.frame f
    · exact hs.frame f
    · rename_i o e
      intro k o' h1 h2
      simp only [setSub, upd] at h1 h2
      by_cases hk : k = h
      · subst hk
        simp only [ite_true] at h1 h2
        obtain ⟨g, hg⟩ := f.sub k
        rw [hg] at h1
        rw [show (st.sub k).s = s from h1, hw, writable_subscribe] at e
        simp only [Except.ok.injEq, Ret.obj.injEq] at e
        injection h2 with h2; rw [← h2, ← e]
      · rw [ite_eq_right hk] at h1 h2
        exact (hs.frame f) k o' h1 h2
  · exact hs

theorem fns_openRec {s : Nat} (i n s' : Nat) {st : St} (hs : Fns s st) : Fns s (openRec cfg i n s' st) := by
  have key : ∀ y : St, Fns s y → Fns s (newSub y i n s' false) := by
    intro y hy k o h1 h2
    simp only [newSub, upd] at h1 h2
    split at h2
    · simp at h2
    · rename_i hk; rw [ite_eq_right hk] at h1; exact hy k o h1 h2
  unfold openRec; dsimp only
  split
  · exact (key _ (hs.of fun _ => ⟨rfl, rfl⟩)).of fun _ => ⟨rfl, rfl⟩
  · exact (key _ hs).of fun _ => ⟨rfl, rfl⟩

/-- A subscription to a `writable` store ends without an exception. -/
theorem callUnsub_writable {s : Nat} (hw : cfg.sto s = writable) (md : Mode) {h : Nat} {st : St} (hs : Fns s st)
    (e : (st.sub h).s = s) (hr : (st.sub h).res ≠ none) : (callUnsub cfg md h st).1 = none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hr
  have := hs h o e ho; subst this
  unfold callUnsub; dsimp only; rw [ho]
  simp [target, e, hw, writable, sexec]

/-- An instance that has not been destroyed has an open subscription for every record that holds the store `s`. -/
def Opened (s : Nat) (st : St) : Prop := ∀ i n, (st.tbl i n).store = .obj s → st.gone i = false → (st.tbl i n).unsub ≠ none

theorem release_writable {s : Nat} (hw : cfg.sto s = writable) (md : Mode) {i n : Nat} {st : St} (I : Inv st) (hs : Fns s st)
    (hh : (st.tbl i n).store = .obj s) : (release cfg md i n st).1 = none := by
  unfold release; dsimp only; split
  · rfl
  · rename_i h e
    have u := I.uns i n h e
    have c := I.cur i n h u.1
    refine callUnsub_writable (st := setRec st i n _) hw md (hs.of fun _ => ⟨rfl, rfl⟩) ?_ u.2.2.2.1
    have := c.2.2.2.2.1; rw [hh] at this; injection this with this; exact this.symm

theorem subscribeTo_writable {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) (md : Mode) {h : Nat} {st : St}
    (e : (st.sub h).s = s) : (subscribeTo cfg md h st).1 = none := by
  unfold subscribeTo; dsimp only
  rw [e, ite_eq_left hc, hw, writable_subscribe]

theorem reopen_opened {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) (md : Mode) (i n : Nat) (v : Val) (ds : List Dep)
    {st : St} (hs : Fns s st) : Fns s (reopen cfg md i n v ds st).2.2 ∧
      (((reopen cfg md i n v ds st).2.2.tbl i n).store = .obj s → ((reopen cfg md i n v ds st).2.2.tbl i n).unsub ≠ none) := by
  unfold reopen
  split
  · rename_i ho
    have c : Fns s (clearRec i n v st) := hs.of fun _ => ⟨rfl, rfl⟩
    have t : ((clearRec i n v st).tbl i n).store = v := by simp [clearRec, note, setRec]
    split <;> refine ⟨c, fun h => ?_⟩ <;>
      (have h : ((clearRec i n v st).tbl i n).store = .obj s := h; rw [t] at h; subst h; simp [Val.object] at ho)
  · rename_i s' ho
    have hv : v = .obj s' := by cases v <;> simp_all [Val.object]
    have o := openRec_rec (cfg := cfg) i n s' st
    have f := fns_subscribeTo (cfg := cfg) hw md st.nsub (fns_openRec (cfg := cfg) i n s' hs)
    dsimp only
    split <;> rename_i e1 <;> have p := subscribeTo_post e1 <;> rw [e1] at f
    · refine ⟨f, fun h => ?_⟩
      exfalso
      simp only at h
      rw [p.1, o.1] at h; simp only at h; injection h with h; subst h
      have := subscribeTo_writable (cfg := cfg) hw hc md (h := st.nsub) (st := openRec cfg i n s' st) (by rw [o.2.2.2.2])
      rw [e1] at this; simp at this
    · exact ⟨f.of fun _ => ⟨rfl, rfl⟩, fun _ => by simp [readRec, setRec]⟩

theorem peek_gone (md : Mode) (i n s : Nat) (st : St) : (peek cfg md i n s st).2.2.gone = st.gone := by
  have cu : ∀ k (y : St), (callUnsub cfg md k y).2.2.gone = y.gone := by
    intro k y; unfold callUnsub; dsimp only; split
    · rfl
    · exact (sexec_frame _ _ _ _ _ _).gone
  unfold peek; dsimp only
  split <;> rename_i e1 <;> have p := (subscribeTo_post e1).2.2.1
  · exact p
  · rename_i ds y
    have c := cu st.nsub y
    split <;> rename_i e2 <;> rw [e2] at c <;> exact c.trans p

theorem fns_peek {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (i n s' : Nat) {st : St} (hs : Fns s st) : Fns s (peek cfg md i n s' st).2.2 := by
  have k : Fns s (note (.peek st.nsub s') (newSub st i n s' true)) := by
    intro k o h1 h2
    simp only [note, newSub, upd] at h1 h2
    split at h2
    · simp at h2
    · rename_i hk; rw [ite_eq_right hk] at h1; exact hs k o h1 h2
  have k1 := fns_subscribeTo (cfg := cfg) hw md st.nsub k
  unfold peek; dsimp only
  split <;> rename_i e1 <;> rw [e1] at k1
  · exact k1
  · rename_i ds y
    have c := fns_callUnsub (cfg := cfg) md st.nsub k1
    split <;> rename_i e2 <;> rw [e2] at c <;> exact c

theorem reopen_gone (md : Mode) (i n : Nat) (v : Val) (ds : List Dep) (st : St) : (reopen cfg md i n v ds st).2.2.gone = st.gone := by
  unfold reopen
  split
  · split <;> rfl
  · rename_i s _
    have o := (openRec_rec (cfg := cfg) i n s st).2.2.2.1
    dsimp only
    split <;> rename_i e1 <;> exact ((subscribeTo_post e1).2.2.1).trans o

theorem storeGet_gone_eq (md : Mode) (i n : Nat) (v : Val) (st : St) : (storeGet cfg md i n v st).2.2.gone = st.gone := by
  have t := (touch_eq st i n).2.1
  unfold storeGet; dsimp only
  split
  · rfl
  · split
    · split
      · exact t
      · split
        · exact (peek_gone _ _ _ _ _).trans t
        · exact t
    · split
      · exact t
      · have r := (release_tbl cfg md i n (note (.change i n v) (touch i n st))).2.2.1
        split <;> rename_i e1 <;> rw [e1] at r
        · exact r.trans t
        · exact ((reopen_gone _ _ _ _ _ _).trans r).trans t

theorem storeGet_opened (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) (md : Mode) (i n : Nat) (v : Val) {st : St} (I : Inv st)
    (hs : Fns s st) (ho : Opened s st) : Fns s (storeGet cfg md i n v st).2.2 ∧ Opened s (storeGet cfg md i n v st).2.2 := by
  have t := touch_eq st i n
  have g := storeGet_gone_eq (cfg := cfg) md i n v st
  have key : Fns s (storeGet cfg md i n v st).2.2 ∧ (st.gone i = false → ((storeGet cfg md i n v st).2.2.tbl i n).store = .obj s →
      ((storeGet cfg md i n v st).2.2.tbl i n).unsub ≠ none) := by
    have f0 : Fns s (touch i n st) := hs.of fun k => by rw [t.2.2.1]; exact ⟨rfl, rfl⟩
    have I0 := touch_inv I i n
    unfold storeGet; dsimp only
    split
    · exact ⟨hs, fun h1 h2 => ho i n h2 h1⟩
    · split
      · rename_i hg
        rw [t.2.1] at hg
        refine ⟨?_, fun h => by rw [hg] at h; simp at h⟩
        split
        · exact f0
        · split
          · exact fns_peek hw _ _ _ _ f0
          · exact f0
      · split
        · refine ⟨f0.of fun _ => ⟨rfl, rfl⟩, fun h1 h2 => ?_⟩
          have h2 : ((touch i n st).tbl i n).store = .obj s := h2
          show ((touch i n st).tbl i n).unsub ≠ none
          rw [t.1] at h2 ⊢; exact ho i n h2 h1
        · have r := fns_release (cfg := cfg) md i n (st := note (.change i n v) (touch i n st)) (f0.of fun _ => ⟨rfl, rfl⟩)
          have rt := (release_tbl cfg md i n (note (.change i n v) (touch i n st))).1
          have rw' := release_writable (cfg := cfg) hw md (i := i) (n := n) (st := note (.change i n v) (touch i n st)) (I0.note rfl) (f0.of fun _ => ⟨rfl, rfl⟩)
          split <;> rename_i e1 <;> rw [e1] at r rt rw'
          · refine ⟨r, fun _ h2 => ?_⟩
            exfalso
            simp only at h2 rt
            rw [rt] at h2; simp [setRec] at h2
            have := rw' h2; simp at this
          · have k := reopen_opened (cfg := cfg) hw hc md i n v (by assumption) r
            exact ⟨k.1, fun _ => k.2⟩
  refine ⟨key.1, fun i' n' h1 h2 => ?_⟩
  rw [g] at h2
  by_cases e : i' = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e; exact key.2 h2 h1
  · rw [other_records e] at h1 ⊢; exact ho i' n' h1 h2

theorem Opened.same {s : Nat} {a b : St} (h : Opened s a) (h1 : b.tbl = a.tbl) (h2 : b.gone = a.gone) : Opened s b := by
  unfold Opened; rw [h1, h2]; exact h

theorem opened_of_steps (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) {C : List Code} {a b : St}
    (h : Steps cfg C a b) (I : Inv a) (hs : Fns s a) (ho : Opened s a) : Fns s b ∧ Opened s b := by
  induction h with
  | refl => exact ⟨hs, ho⟩
  | note st e he hst ih => exact ih
  | sig st md i v hst ih =>
    have f := setSrc_frame md st (.sig i) v
    exact ⟨ih.1.frame f, ih.2.same f.tbl f.gone⟩
  | storeGet st md i n v _ hst ih => exact storeGet_opened hf hw hc md i n v (hst.inv hf I) ih.1 ih.2
  | callSet st md s' v hst ih =>
    unfold callSet; split
    · have f := sexec_frame cfg md (.set s') s' ((cfg.sto s').set v) (note (.setCall s' v) st)
      exact ⟨(show Fns s (note (.setCall s' v) st) from ih.1).frame f, ih.2.same f.tbl f.gone⟩
    · exact ih
  | assign st md i n k v hst ih =>
    have f := setSrc_frame md st (.sig k) v
    have I1 := (hst.inv hf I).setSig md k v
    have h1 : Fns s (setSrc md st (.sig k) v).2 ∧ Opened s (setSrc md st (.sig k) v).2 := ⟨ih.1.frame f, ih.2.same f.tbl f.gone⟩
    unfold assignName
    split <;> rename_i e0 <;> rw [e0] at h1 I1
    · exact h1
    · rename_i y
      split
      · have r := fns_release (cfg := cfg) md i n (st := note (.assign i n v) y) h1.1
        have rt := release_tbl cfg md i n (note (.assign i n v) y)
        have rw' := release_writable (cfg := cfg) hw md (i := i) (n := n) (st := note (.assign i n v) y) (I1.note rfl) h1.1
        split <;> rename_i e1 <;> rw [e1] at r rt rw' <;> simp only at r rt rw'
        · refine ⟨r, fun i' n' h2 h3 => ?_⟩
          simp only at h2 h3 ⊢
          rw [rt.2.2.1] at h3
          rw [rt.1] at h2 ⊢
          by_cases e : i' = i ∧ n' = n
          · obtain ⟨rfl, rfl⟩ := e
            simp [setRec] at h2
            have := rw' h2; simp at this
          · simp only [setRec, ite_eq_right e] at h2 ⊢; exact h1.2 i' n' h2 h3
        · rename_i z
          refine ⟨r.of fun _ => ⟨rfl, rfl⟩, fun i' n' h2 h3 => ?_⟩
          have h3 : z.gone i' = false := h3
          have tb : (dropRec i n z).tbl i' n' = if i' = i ∧ n' = n then ⟨.null, none, none⟩ else z.tbl i' n' := rfl
          simp only at h2 ⊢
          rw [tb] at h2 ⊢
          by_cases e : i' = i ∧ n' = n
          · rw [ite_eq_left e] at h2; simp at h2
          · rw [rt.2.2.1] at h3
            rw [ite_eq_right e, rt.1] at h2 ⊢
            simp only [setRec, ite_eq_right e] at h2 ⊢; exact h1.2 i' n' h2 h3
      · exact h1
  | commit st0 st d r ds _ hst _ _ ih =>
    have e : (commit st d r ds).tbl = st.tbl ∧ (commit st d r ds).sub = st.sub ∧ (commit st d r ds).gone = st.gone := by
      unfold commit; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨ih.1.of fun _ => by rw [e.2.1]; exact ⟨rfl, rfl⟩, ih.2.same e.1 e.2.2⟩
  | mount st e he hst ih => exact ih
  | stop st e he hst ih => exact ih
  | disarm st e hst ih => exact ih
  | ran st st' e ds _ hst hg ih ih' => exact ih'
  | begin st p v f hst ih => exact ih
  | close st i hst ih =>
    have ra : ∀ ns y, Fns s y → Fns s (releaseAll cfg i ns y) ∧ (releaseAll cfg i ns y).gone = y.gone ∧
        ∀ j m, j ≠ i → (releaseAll cfg i ns y).tbl j m = y.tbl j m := by
      intro ns
      induction ns with
      | nil => intro y h; exact ⟨h, rfl, fun _ _ _ => rfl⟩
      | cons n ns ih2 =>
        intro y h
        have r := fns_release (cfg := cfg) .teardown i n h
        have rt := release_tbl cfg .teardown i n y
        have tb : ∀ j m, j ≠ i → (release cfg .teardown i n y).2.2.tbl j m = y.tbl j m := by
          intro j m hj; rw [rt.1]; simp only [setRec]; rw [ite_eq_right fun e => hj e.1]
        unfold releaseAll; dsimp only
        split
        · have k := ih2 _ r; exact ⟨k.1, k.2.1.trans rt.2.2.1, fun j m hj => (k.2.2 j m hj).trans (tb j m hj)⟩
        · rename_i e _
          have k := ih2 (note (.threw e) (release cfg .teardown i n y).2.2) r
          exact ⟨k.1, k.2.1.trans rt.2.2.1, fun j m hj => (k.2.2 j m hj).trans (tb j m hj)⟩
    unfold close
    split
    · exact ih
    · have k := ra (st.keys i).reverse (note (.destroy i) st) ih.1
      refine ⟨k.1, fun j m h1 h2 => ?_⟩
      have hj : j ≠ i := by intro e; subst e; simp [Pkg03Scoping05.note, upd] at h2
      have h1 : ((releaseAll cfg i (st.keys i).reverse (note (.destroy i) st)).tbl j m).store = .obj s := h1
      show ((releaseAll cfg i (st.keys i).reverse (note (.destroy i) st)).tbl j m).unsub ≠ none
      have h2 : (releaseAll cfg i (st.keys i).reverse (note (.destroy i) st)).gone j = false := by
        simpa [Pkg03Scoping05.note, upd, hj] using h2
      rw [k.2.1] at h2
      rw [k.2.2 j m hj] at h1 ⊢; exact ih.2 j m h1 h2

/-- At every point of every run, a record of an existing instance that holds a `writable` store has an open
    subscription. -/
theorem Reach.opened {st : St} (h : Reach cfg st) (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) :
    Opened s st := by
  obtain ⟨C, sig, cur, h⟩ := h
  exact (opened_of_steps hf hw hc h (inv_init sig cur) (fun h o _ e => by simp [init] at e) fun i n e => by simp [init] at e).2

/-- store.sub.script-read: at every point of every run, an evaluation of a store subscription to a `writable`
    store gives the value that the store has at that time, whether it subscribes now or reads its
    open subscription. -/
theorem evaluation_current {st st' : St} {md : Mode} {i n s : Nat} {w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hw : cfg.sto s = writable) (hc : cfg.callable s = true) (h : storeGet cfg md i n (.obj s) st = (.ok w, ds, st')) (hg : st.gone i = false)
    (hu : Unviewed md st' i n) (hn : NoRefused st') : w.same (st'.mem s).cur := by
  have r1 : Reach cfg st' := by have := hr.storeGet md i n (.obj s); rwa [h] at this
  have sy := r1.synced hf hw hn
  have I1 := r1.inv hf
  have p := storeGet_post h hg
  have key : ∃ k, (st'.tbl i n).unsub = some k := by
    by_cases e : prevStore i n st.log = .obj s
    · have sm := same_store_no_call hr hf (md := md) hg (accepted_of_ok h) e
      rw [h] at sm
      rw [show st'.tbl = st.tbl from sm.2.1]
      exact Option.ne_none_iff_exists'.1 (hr.opened hf hw hc i n (by rw [(hr.inv hf).prv]; exact e) hg)
    · exact ⟨_, (store_change hr hf hg e h).2.2.1⟩
  obtain ⟨k, hk⟩ := key
  have c := I1.cur i n k (I1.uns i n k hk).1
  have ks : (st'.sub k).s = s := by have := c.2.2.2.2.1; rw [p.1] at this; injection this with this; exact this.symm
  rw [p.2.1]; simp only [Val.nullish, Bool.and_false]
  show (readSrc md st' (.rcd i n)).same _
  rw [readSrc_unviewed hu]; exact (sy i n k hk ks).2

theorem sexec_mem_other {s s' : Nat} (hne : s ≠ s') (md : Mode) (b : By) (c : SCode) (st : St) :
    (sexec cfg md b s' c st).2.2.mem s = st.mem s :=
  sexec_ind (P := fun y => y.mem s = st.mem s) (fun y i v h => by rw [setSrc_mem]; exact h)
    (fun y m h => by simp only [upd]; rw [ite_eq_right hne]; exact h) (fun y g v h => by rw [passRun_mem]; exact h) c st rfl

/-- The evaluation of a store subscription does not change the value of a `writable` store. -/
theorem storeGet_cur {s : Nat} (hw : cfg.sto s = writable) (md : Mode) (i n : Nat) (v : Val) (st : St) (hg : st.gone i = false) :
    ((storeGet cfg md i n v st).2.2.mem s).cur = (st.mem s).cur := by
  have cu : ∀ h (y : St), ((callUnsub cfg md h y).2.2.mem s).cur = (y.mem s).cur := by
    intro h y; unfold callUnsub; dsimp only; split
    · rfl
    · by_cases e : s = (y.sub h).s
      · rw [← e, hw]; simp [writable, sexec, upd, note, setSub]
      · rw [sexec_mem_other e]; rfl
  have rl : ∀ y : St, ((release cfg md i n y).2.2.mem s).cur = (y.mem s).cur := by
    intro y; unfold release; dsimp only; split
    · rfl
    · exact cu _ _
  have su : ∀ h (y : St), ((subscribeTo cfg md h y).2.2.mem s).cur = (y.mem s).cur := by
    intro h y; unfold subscribeTo; dsimp only; split
    · have k : ((sexec cfg md.untrack (.subscribe h) (y.sub h).s ((cfg.sto (y.sub h).s).subscribe h) y).2.2.mem s).cur = (y.mem s).cur := by
        by_cases e : s = (y.sub h).s
        · rw [← e, hw, writable_subscribe]; simp only; rw [passRun_mem]; simp [upd]
        · rw [sexec_mem_other e]
      split <;> exact k
    · rfl
  have t := touch_eq st i n
  unfold storeGet; dsimp only
  split
  · rfl
  · rw [t.2.1, hg]; simp only [Bool.false_eq_true, ite_false]
    split
    · show ((touch i n st).mem s).cur = _; rw [t.2.2.2.2.2.2.1]
    · have r := rl (note (.change i n v) (touch i n st))
      rw [show (note (.change i n v) (touch i n st)).mem = st.mem from t.2.2.2.2.2.2.1] at r
      split <;> rename_i e1 <;> rw [e1] at r
      · exact r
      · rename_i ds y
        refine Eq.trans ?_ r
        unfold reopen
        split
        · split <;> rfl
        · rename_i s' _
          have k := su y.nsub (openRec cfg i n s' y)
          have o : (openRec cfg i n s' y).mem = y.mem := by unfold openRec; dsimp only; split <;> rfl
          rw [o] at k
          dsimp only
          split <;> rename_i e2 <;> rw [e2] at k <;> exact k

/-- store.sub.script-read: after `store.set(v)`, or `$store = v`, for a `writable` store, with no flush between,
    an evaluation of a store subscription to it returns `v`, whether it has been evaluated before or
    not, and whatever its store name held before. -/
theorem script_read_writable {st st2 : St} {md md' : Mode} {i n s : Nat} {v w : Val} {ds : List Dep} (hr : Reach cfg st) (hf : cfg.fixed = true)
    (hw : cfg.sto s = writable) (hc : cfg.callable s = true) (hg : st.gone i = false)
    (h : storeGet cfg md' i n (.obj s) (callSet cfg md s v st).2.2 = (.ok w, ds, st2))
    (hu : Unviewed md' st2 i n) (hn : NoRefused st2) : w.same v := by
  have g2 : Grow (callSet cfg md s v st).2.2 st2 := by have := grow_storeGet cfg md' i n (.obj s) (callSet cfg md s v st).2.2; rwa [h] at this
  have g1 : (callSet cfg md s v st).2.2.gone i = false := by
    unfold callSet; rw [ite_eq_left hc, (sexec_frame _ _ _ _ _ _).gone]; exact hg
  have e := evaluation_current (hr.callSet md s v) hf hw hc h g1 hu hn
  have n0 := (hn.back g2).back (grow_callSet cfg md s v st)
  have cs := (callSet_synced hf hw md s v (hr.inv hf) (hr.synced hf hw n0) (hn.back g2)).2 rfl hc
  have hm := storeGet_cur (cfg := cfg) hw md' i n (.obj s) (callSet cfg md s v st).2.2 g1
  rw [h] at hm; simp only at hm; rw [hm] at e
  exact same_trans e cs

/-- store.sub.destroyed: after the instance has been destroyed, an evaluation of a store subscription to a
    `writable` store returns the value that the store has now, in any code. -/
theorem destroyed_writable {st : St} {md : Mode} {i n s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true)
    (hg : st.gone i = true) : (storeGet cfg md i n (.obj s) st).1 = .ok (st.mem s).cur := by
  have t := touch_eq st i n
  rw [storeGet_gone (.obj hc) hg]
  simp only [Val.nullish, Bool.false_eq_true, ite_false, Val.object]
  have hm : (st.mem s).cur = ((touch i n st).mem s).cur := by rw [t.2.2.2.2.2.2.1]
  rw [hm]
  generalize touch i n st = y
  have sb : (note (.peek y.nsub s) (newSub y i n s true)).sub y.nsub = ⟨i, n, s, true, true, .undef, none, 0⟩ := by simp [note, newSub, upd]
  unfold peek subscribeTo
  dsimp only
  rw [sb]; dsimp only
  rw [ite_eq_left hc, hw, writable_subscribe]
  simp only [passRun, note, newSub, setSub, upd, ite_true, and_true, Nat.lt_succ_self, callUnsub, Option.bind, target, Bool.false_eq_true, hw]
  simp [writable, sexec, upd, note, hw]

end Pkg03Scoping05
end SvelteStdlib
