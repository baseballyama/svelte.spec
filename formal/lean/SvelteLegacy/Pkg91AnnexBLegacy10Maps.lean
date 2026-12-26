/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): invariants of every execution. The listener map
  of an instance consists of the functions of the directives of its element, or of the `events` option,
  and of those that `$on` added and that are not removed (`Good`); a listener whose remover was called
  is not called again (`dead_rule`); a directive with `once` calls its function at most once
  (`once_rule`).
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Calls

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

theorem upd_self {α : Type} (f : Nat → α) (k : Nat) (v : α) : upd f k v k = v := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {k j : Nat} (v : α) (h : j ≠ k) : upd f k v j = f j := by simp [upd, h]

/-! ## The listener maps -/

/-- `$on` is a method of root instances. -/
def rooted (P : Prog) : Cmd → Prop
  | .on r _ _ _ | .mountOn r _ _ => (P.insts r).parent = none
  | _ => True

/-- An entry that `$on` added to the listener map of instance `k` before state `st`. -/
def Extra (st : St) (k : Nat) (p : String × Listener) : Prop :=
  ∃ h f, h < st.next ∧ h ∉ st.removed ∧ (p.2 = .wrap f k (.handle h) ∨ p.2 = .raw f (.handle h))

/-- What the listener maps contain in every state of an execution. -/
structure Good (P : Prog) (st : St) : Prop where
  dead : ∀ k, st.live k = false → st.maps k = []
  live : ∀ k, st.live k = true → ∃ extra, st.maps k = P.initMap k ++ extra ∧ (∀ p ∈ extra, Extra st k p) ∧
    (extra.map fun p => p.2.key).Nodup ∧ ((P.insts k).parent ≠ none → extra = [])
  ready : ∀ k, st.ready k = true → st.live k = true
  removed : ∀ h ∈ st.removed, h < st.next
  removers : ∀ s h, st.removers s = some h → h < st.next

theorem initMap_key {P : Prog} {k : Nat} {p : String × Listener} (hp : p ∈ P.initMap k) (h : Nat) :
    p.2.key ≠ .handle h := by
  unfold Prog.initMap at hp
  split at hp <;> simp only [List.mem_map] at hp <;> obtain ⟨⟨_, i⟩, _, rfl⟩ := hp <;>
    simp [Listener.key, Dir.listener]

theorem good_start (P : Prog) : Good P P.start :=
  ⟨fun _ _ => rfl, fun _ h => by simp [Prog.start] at h, fun _ h => by simp [Prog.start] at h,
    fun _ h => by simp [Prog.start] at h,
    fun _ _ h => by simp [Prog.start] at h⟩

/-- The changes of the state that do not concern the listener maps. -/
theorem Good.congr {P : Prog} {st st' : St} (h : Good P st) (hm : st'.maps = st.maps) (hl : st'.live = st.live)
    (hr : ∀ k, st'.ready k = true → st'.live k = true) (hn : st'.next = st.next) (hd : st'.removed = st.removed)
    (hs : st'.removers = st.removers) : Good P st' := by
  refine ⟨fun k => by rw [hl, hm]; exact h.dead k, fun k => ?_, hr, by rw [hd, hn]; exact h.removed,
    by rw [hs, hn]; exact h.removers⟩
  rw [hl, hm]
  simpa only [Extra, hn, hd] using h.live k

theorem good_add {P : Prog} {st st' : St} (h : Good P st) {r : Nat} {ty : String} {l : Listener}
    (hr : (P.insts r).parent = none) (hlr : st.live r = true)
    (hm : st'.maps = upd st.maps r (st.maps r ++ [(ty, l)])) (hl : st'.live = st.live) (hrd : st'.ready = st.ready)
    (hn : st'.next = st.next + 1) (hd : st'.removed = st.removed)
    (hs : ∀ s x, st'.removers s = some x → st.removers s = some x ∨ x = st.next)
    (hk : ∃ f, l = .wrap f r (.handle st.next) ∨ l = .raw f (.handle st.next)) : Good P st' := by
  have ext : ∀ k p, Extra st k p → Extra st' k p := fun k p ⟨h', f, a, b, c⟩ =>
    ⟨h', f, by omega, by rw [hd]; exact b, c⟩
  refine ⟨fun k hk' => ?_, fun k hk' => ?_, by rw [hrd, hl]; exact h.ready, ?_, ?_⟩
  · rw [hl] at hk'
    rw [hm, upd_ne _ _ (by rintro rfl; rw [hlr] at hk'; exact absurd hk' (by simp))]
    exact h.dead k hk'
  · rw [hl] at hk'
    obtain ⟨extra, e1, e2, e3, e4⟩ := h.live k hk'
    by_cases hkr : k = r
    · subst hkr
      refine ⟨extra ++ [(ty, l)], by rw [hm, upd_self, e1, List.append_assoc], ?_, ?_, fun h => absurd hr h⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ext k p (e2 p hp)
        · simp only [List.mem_singleton] at hp
          subst hp
          obtain ⟨f, hf⟩ := hk
          exact ⟨st.next, f, by omega, by rw [hd]; exact fun hh => absurd (h.removed _ hh) (Nat.lt_irrefl _), hf⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨e3, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton, List.mem_map] at ha hb
        obtain ⟨p, hp, rfl⟩ := ha
        subst hb
        obtain ⟨h', f', a1, _, a3⟩ := e2 p hp
        obtain ⟨f, hf⟩ := hk
        have hne : h' ≠ st.next := by omega
        rcases a3 with a3 | a3 <;> rcases hf with hf | hf <;> simp [a3, hf, Listener.key, hne]
    · exact ⟨extra, by rw [hm, upd_ne _ _ hkr, e1], fun p hp => ext k p (e2 p hp), e3, e4⟩
  · rw [hd, hn]; exact fun x hx => Nat.lt_succ_of_lt (h.removed x hx)
  · intro s x hx
    rcases hs s x hx with hx | hx
    · have := h.removers s x hx; omega
    · omega

theorem good_remove {P : Prog} {st : St} (h : Good P st) {x : Nat} (hx : x < st.next) : Good P (st.remove x) := by
  refine ⟨fun k hk => by simp [St.remove, h.dead k hk], fun k hk => ?_, h.ready, ?_, h.removers⟩
  · obtain ⟨extra, e1, e2, e3, e4⟩ := h.live k hk
    refine ⟨extra.filter fun p => p.2.key ≠ .handle x, ?_, ?_, ?_, fun hp => by simp [e4 hp]⟩
    · simp only [St.remove, e1, List.filter_append]
      congr 1
      exact List.filter_eq_self.mpr fun p hp => by simpa using initMap_key hp x
    · intro p hp
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨h', f, a, b, c⟩ := e2 p hp.1
      refine ⟨h', f, a, ?_, c⟩
      simp only [St.remove, List.mem_cons, not_or]
      refine ⟨?_, b⟩
      rintro rfl
      rcases c with c | c <;> exact hp.2 (by simp [c, Listener.key])
    · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) e3
  · intro y hy
    simp only [St.remove, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact h.removed y hy

/-- What the parts of an execution keep: the invariant, and the instances that live. -/
def GoodS (P : Prog) (_ : Nat) (st st' : St) : Prop :=
  Good P st → Good P st' ∧ ∀ k, st.live k = true → st'.live k = true

/-- **The listener maps in every execution** (sec-component-events). -/
theorem good_rule (P : Prog) : Rule P (rooted P) (fun _ => True) (GoodS P) (fun _ => GoodS P) := by
  have same : ∀ {L} {st st' : St}, st'.maps = st.maps → st'.live = st.live → st'.ready = st.ready →
      st'.next = st.next → st'.removed = st.removed → st'.removers = st.removers → GoodS P L st st' :=
    fun a b c d e f h => ⟨h.congr a b (by rw [b, c]; exact h.ready) d e f, fun k => by rw [b]; exact id⟩
  have trans : ∀ {L a b c}, GoodS P L a b → GoodS P L b c → GoodS P L a c := fun h h' ha =>
    ⟨(h' (h ha).1).1, fun k hk => (h' (h ha).1).2 k ((h ha).2 k hk)⟩
  have enter : ∀ L st k, st.live k = false → GoodS P L st (st.enter P k) := by
    intro L st k hk h
    have hl : ∀ j, j ≠ k → (st.enter P k).live j = st.live j := fun j hj => upd_ne _ _ hj
    have hm : ∀ j, j ≠ k → (st.enter P k).maps j = st.maps j := fun j hj => upd_ne _ _ hj
    have hkk : (st.enter P k).live k = true := upd_self _ _ _
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, h.removed, h.removers⟩, fun j hj => ?_⟩
    · by_cases hjk : j = k
      · subst hjk; rw [hkk] at hj; exact absurd hj (by simp)
      · rw [hm j hjk]; exact h.dead j (hl j hjk ▸ hj)
    · by_cases hjk : j = k
      · subst hjk
        exact ⟨[], by simp [St.enter, upd], by simp, by simp, fun _ => rfl⟩
      · rw [hm j hjk]; exact h.live j (hl j hjk ▸ hj)
    · by_cases hjk : j = k
      · subst hjk; exact hkk
      · rw [hl j hjk]; exact h.ready j hj
    · by_cases hjk : j = k
      · subst hjk; exact hkk
      · rw [hl j hjk]; exact hj
  exact {
    refl := fun _ _ h => ⟨h, fun _ => id⟩
    trans := trans
    mono := fun h => h
    guard := fun h => h fun _ _ _ => trivial
    els := fun _ _ _ _ => trivial
    meth := fun _ _ _ _ => same rfl rfl rfl rfl rfl rfl
    create := fun _ _ _ => same rfl rfl rfl rfl rfl rfl
    push := fun _ _ _ _ => same rfl rfl rfl rfl rfl rfl
    queue := fun _ _ _ => same rfl rfl rfl rfl rfl rfl
    disp := fun _ _ _ _ => same rfl rfl rfl rfl rfl rfl
    bub := fun _ _ _ _ => same rfl rfl rfl rfl rfl rfl
    on := fun L st r ty f s hA hr h =>
      ⟨good_add h hA (h.ready r hr) rfl rfl rfl rfl rfl (fun s' x hx => by
        simp only [St.addOn, upd] at hx
        split at hx
        · exact .inr (Option.some.inj hx).symm
        · exact .inl hx) ⟨f, .inl rfl⟩, fun _ => id⟩
    off := fun L st s x _ hx h => ⟨good_remove h (h.removers s x hx), fun _ => id⟩
    mountOn := fun L st r ty f hA hr h =>
      ⟨good_add h hA (h.ready r hr) rfl rfl rfl rfl rfl (fun _ _ hx => .inl hx) ⟨f, .inr rfl⟩, fun _ => id⟩
    setVar := fun _ _ _ _ _ => same rfl rfl rfl rfl rfl rfl
    enter := fun L st k _ hk => enter L st k hk
    ready := fun L st st' k _ hk h hg => by
      have ⟨g1, l1⟩ := enter L st k hk hg
      have ⟨g2, l2⟩ := h g1
      refine ⟨g2.congr rfl rfl (fun j hj => ?_) rfl rfl rfl, fun j hj => l2 j (l1 j hj)⟩
      simp only [upd] at hj
      split at hj
      · rename_i e; subst e; exact l2 _ (upd_self _ _ _)
      · exact g2.ready j hj
    call0 := fun _ _ _ h => ⟨h, fun _ => id⟩
    call := fun c L st _ h => trans (L := L) (b := st.push (.call L c (st.evs c.ev))) (same rfl rfl rfl rfl rfl rfl) h
    fn := fun _ _ _ _ _ _ _ h => h
    use := fun _ _ _ _ _ _ _ _ h => h
    fire := fun key L st _ _ h => trans (L := L) (b := st.fire key) (same rfl rfl rfl rfl rfl rfl) h
    once := fun key _ _ _ L st _ _ _ _ _ _ h1 h2 =>
      trans (L := L) (trans (L := L) (b := st.fire key) (same rfl rfl rfl rfl rfl rfl) h1) h2 }

theorem cmd_good {P : Prog} (hP : P.Only (rooted P)) {st : St} (h : Good P st) (n : Nat) (ctx : Ctx) (L : Nat)
    (cur : Option (This × Nat)) (c : Cmd) (hc : rooted P c) : Good P (cmd (run P n) P ctx L cur c st).2 :=
  (run_cmd_rule (good_rule P) hP n ctx L cur c st hc h).1

/-! ## A removed listener -/

/-- Listener `h` is in no map, and no later one has its number. -/
def Dead (h : Nat) (st : St) : Prop := h < st.next ∧ ∀ k, ∀ p ∈ st.maps k, p.2.key ≠ .handle h

/-- The number of calls made for `key`. -/
def callsVia (key : Key) (log : List Entry) : Nat :=
  log.countP fun | .call _ c _ => c.via = key | _ => false

theorem callsVia_append (key : Key) (a b : List Entry) : callsVia key (a ++ b) = callsVia key a + callsVia key b :=
  List.countP_append

theorem callsVia_push (key : Key) (st : St) {L : Nat} {e : Entry} (h : e.plain L) :
    callsVia key (st.push e).log = callsVia key st.log := by
  simp only [St.push, callsVia_append]
  cases e <;> simp_all [Entry.plain, callsVia]

theorem callsVia_call (key : Key) (st : St) (L : Nat) (c : Call) (e : Ev) :
    callsVia key (st.push (.call L c e)).log = callsVia key st.log + if c.via = key then 1 else 0 := by
  have : callsVia key [Entry.call L c e] = if c.via = key then 1 else 0 := by
    by_cases h : c.via = key <;> simp [callsVia, h]
  rw [← this]
  exact callsVia_append ..

def DeadS (h : Nat) (_ : Nat) (st st' : St) : Prop :=
  Dead h st → Dead h st' ∧ callsVia (.handle h) st'.log = callsVia (.handle h) st.log

/-- **No call after the remover** (legacy.api.v4.on), in any execution of any program. -/
theorem dead_rule (P : Prog) (h : Nat) : Rule P (fun _ => True) (fun l => l.key ≠ .handle h) (DeadS h)
    (fun c L st st' => c.via ≠ .handle h → DeadS h L st st') := by
  have trans : ∀ {L a b c}, DeadS h L a b → DeadS h L b c → DeadS h L a c := fun x y ha =>
    ⟨(y (x ha).1).1, (y (x ha).1).2.trans (x ha).2⟩
  have same : ∀ {L} {st st' : St}, st'.maps = st.maps → st'.next = st.next →
      callsVia (.handle h) st'.log = callsVia (.handle h) st.log → DeadS h L st st' :=
    fun a b c hd => ⟨by simpa only [Dead, a, b] using hd, c⟩
  have add : ∀ {L} {st st' : St} r e, st'.maps = upd st.maps r (st.maps r ++ [e]) → st'.next = st.next + 1 →
      e.2.key = .handle st.next → st'.log = st.log → DeadS h L st st' := by
    intro L st st' r e hm hn he hl hd
    refine ⟨⟨by have := hd.1; omega, fun k p hp => ?_⟩, by rw [hl]⟩
    rw [hm] at hp
    simp only [upd] at hp
    split at hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact hd.2 _ p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        rw [he]
        intro x
        have := Key.handle.inj x
        have := hd.1
        omega
    · exact hd.2 _ p hp
  have enter : ∀ L st k, DeadS h L st (st.enter P k) := by
    refine fun L st k hd => ⟨⟨hd.1, fun j p hp => ?_⟩, rfl⟩
    simp only [St.enter, upd] at hp
    split at hp
    · exact initMap_key hp h
    · exact hd.2 j p hp
  exact {
    refl := fun _ _ h => ⟨h, rfl⟩
    trans := trans
    mono := fun h => h
    guard := fun g hd => g hd.2 hd
    els := fun e ty l hl => by
      simp only [Prog.elListeners, List.mem_map] at hl
      obtain ⟨⟨d, i⟩, _, rfl⟩ := hl
      simp [Dir.listener, Listener.key]
    meth := fun _ _ _ _ => same rfl rfl rfl
    create := fun _ _ _ => same rfl rfl rfl
    push := fun _ st _ he => same rfl rfl (callsVia_push _ st he)
    queue := fun _ _ _ => same rfl rfl rfl
    disp := fun _ _ _ _ => same rfl rfl rfl
    bub := fun _ _ _ _ => same rfl rfl rfl
    on := fun L st r ty f s _ _ => add r (ty, .wrap f r (.handle st.next)) rfl rfl rfl rfl
    off := fun L st s x _ _ hd => ⟨⟨hd.1, fun k p hp => hd.2 k p (List.mem_filter.mp hp).1⟩, rfl⟩
    mountOn := fun L st r ty f _ _ => add r (ty, .raw f (.handle st.next)) rfl rfl rfl rfl
    setVar := fun _ _ _ _ _ => same rfl rfl rfl
    enter := fun L st k _ _ => enter L st k
    ready := fun L st st' k _ _ x => trans (L := L) (trans (L := L) (enter L st k) x) (same rfl rfl rfl)
    call0 := fun _ _ _ _ h => ⟨h, rfl⟩
    call := fun c L st st' x hc => trans (L := L) (b := st.push (.call L c (st.evs c.ev))) (same rfl rfl (by rw [callsVia_call]; simp [hc])) x
    fn := fun i f t v L st st' x => x (by simp)
    use := fun l c L st st' hl _ hc x => x (hc ▸ hl)
    fire := fun key L st _ _ x => trans (L := L) (b := st.fire key) (same rfl rfl rfl) x
    once := fun key _ _ _ L st _ _ hl _ _ hc h1 h2 =>
      trans (L := L) (trans (L := L) (b := st.fire key) (same rfl rfl rfl) h1) (h2 (hc ▸ hl)) }

/-! ## once -/

/-- The directive with key `key` has the modifier `once`. -/
def OnceKey (key : Key) (l : Listener) : Prop := l.key = key → l.isOnce

/-- The function of `key` has been called only if the directive has fired, and then once. -/
def OnceS (key : Key) (_ : Nat) (st st' : St) : Prop :=
  (key ∈ st.fired → key ∈ st'.fired ∧ callsVia key st'.log = callsVia key st.log) ∧
  (key ∉ st.fired → (key ∉ st'.fired ∧ callsVia key st'.log = callsVia key st.log) ∨
    (key ∈ st'.fired ∧ callsVia key st'.log ≤ callsVia key st.log + 1))

def OnceQ (key : Key) (c : Call) (L : Nat) (st st' : St) : Prop :=
  if c.via = key then
    key ∈ st.fired → key ∈ st'.fired ∧ callsVia key st'.log ≤ callsVia key st.log + 1
  else OnceS key L st st'

theorem OnceS.trans {key : Key} {L : Nat} {a b c : St} (h : OnceS key L a b) (h' : OnceS key L b c) : OnceS key L a c := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨x, y⟩ := h.1 hk
    obtain ⟨z, w⟩ := h'.1 x
    exact ⟨z, w.trans y⟩
  · rcases h.2 hk with ⟨x, y⟩ | ⟨x, y⟩
    · rcases h'.2 x with ⟨z, w⟩ | ⟨z, w⟩
      · exact .inl ⟨z, w.trans y⟩
      · exact .inr ⟨z, by omega⟩
    · obtain ⟨z, w⟩ := h'.1 x
      exact .inr ⟨z, by omega⟩

/-- **`once` in every execution** (legacy.on.component-once). `key` is the key of a directive (not of a listener
    of `$on` or of an argument of `handlers`) that has the modifier wherever a listener has this key. -/
theorem once_rule (P : Prog) (key : Key) (hf : ∀ i, key ≠ .fn i) (hh : ∀ h, key ≠ .handle h)
    (hels : ∀ e ty, ∀ l ∈ P.elListeners e ty, OnceKey key l) (hmap : ∀ k, ∀ p ∈ P.initMap k, OnceKey key p.2) :
    Rule P (fun _ => True) (OnceKey key)
      (fun L st st' => (∀ k, ∀ p ∈ st.maps k, OnceKey key p.2) →
        (∀ k, ∀ p ∈ st'.maps k, OnceKey key p.2) ∧ OnceS key L st st')
      (fun c L st st' => (∀ k, ∀ p ∈ st.maps k, OnceKey key p.2) →
        (∀ k, ∀ p ∈ st'.maps k, OnceKey key p.2) ∧ OnceQ key c L st st') := by
  have refl : ∀ L st, OnceS key L st st := fun L st => ⟨fun h => ⟨h, rfl⟩, fun h => .inl ⟨h, rfl⟩⟩
  have eq : ∀ {L} {st st' : St}, st'.fired = st.fired → callsVia key st'.log = callsVia key st.log → OnceS key L st st' :=
    fun a b => ⟨fun h => ⟨a ▸ h, b⟩, fun h => .inl ⟨a ▸ h, b⟩⟩
  have same : ∀ {L} {st st' : St}, st'.maps = st.maps → st'.fired = st.fired →
      callsVia key st'.log = callsVia key st.log → ((∀ k, ∀ p ∈ st.maps k, OnceKey key p.2) →
        (∀ k, ∀ p ∈ st'.maps k, OnceKey key p.2) ∧ OnceS key L st st') :=
    fun a b c h => ⟨by rw [a]; exact h, eq b c⟩
  have add : ∀ {L} {st st' : St} r e, st'.maps = upd st.maps r (st.maps r ++ [e]) →
      e.2.key = .handle st.next → st'.log = st.log → st'.fired = st.fired → ((∀ k, ∀ p ∈ st.maps k, OnceKey key p.2) →
        (∀ k, ∀ p ∈ st'.maps k, OnceKey key p.2) ∧ OnceS key L st st') := by
    intro L st st' r e hm he hl hfi h
    refine ⟨fun k p hp => ?_, eq hfi (by rw [hl])⟩
    rw [hm] at hp
    simp only [upd] at hp
    split at hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact h _ p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        intro x
        exact absurd (x.symm.trans he) (hh _)
    · exact h _ p hp
  have enter : ∀ {L} (st : St) k, (∀ k, ∀ p ∈ st.maps k, OnceKey key p.2) →
        (∀ j, ∀ p ∈ (st.enter P k).maps j, OnceKey key p.2) ∧ OnceS key L st (st.enter P k) := by
    refine fun st k h => ⟨fun j p hp => ?_, eq rfl rfl⟩
    simp only [St.enter, upd] at hp
    split at hp
    · exact hmap k p hp
    · exact h j p hp
  have fire : ∀ {L} (st : St) k, k ∉ st.fired → OnceS key L st (st.fire k) := by
    refine fun st k hk => ⟨fun h => ⟨List.mem_cons_of_mem _ h, rfl⟩, fun h => ?_⟩
    by_cases e : k = key
    · exact .inr ⟨by simp [St.fire, e], Nat.le_succ _⟩
    · exact .inl ⟨by simp [St.fire, h, Ne.symm e], rfl⟩
  exact {
    refl := fun L st h => ⟨h, refl L st⟩
    trans := fun x y h => ⟨(y (x h).1).1, (x h).2.trans (y (x h).1).2⟩
    mono := fun h => h
    guard := fun g h => g h h
    els := hels
    meth := fun _ _ _ _ => same rfl rfl rfl
    create := fun _ _ _ => same rfl rfl rfl
    push := fun _ st _ he => same rfl rfl (callsVia_push _ st he)
    queue := fun _ _ _ => same rfl rfl rfl
    disp := fun _ _ _ _ => same rfl rfl rfl
    bub := fun _ _ _ _ => same rfl rfl rfl
    on := fun L st r ty f s _ _ => add r (ty, .wrap f r (.handle st.next)) rfl rfl rfl rfl
    off := fun L st s x _ _ h => ⟨fun k p hp => h k p (List.mem_filter.mp hp).1, eq rfl rfl⟩
    mountOn := fun L st r ty f _ _ => add r (ty, .raw f (.handle st.next)) rfl rfl rfl rfl
    setVar := fun _ _ _ _ _ => same rfl rfl rfl
    enter := fun L st k _ _ => enter st k
    ready := fun L st st' k _ _ x h => ⟨(x (enter (L := L) st k h).1).1,
      ((enter (L := L) st k h).2.trans (x (enter (L := L) st k h).1).2).trans (eq rfl rfl)⟩
    call0 := fun c L st h => ⟨h, by
      unfold OnceQ
      split
      · exact fun h => ⟨h, Nat.le_succ _⟩
      · exact refl L st⟩
    call := fun c L st st' x h => by
      obtain ⟨m, y⟩ := x h
      refine ⟨m, ?_⟩
      unfold OnceQ
      split
      · rename_i e
        intro hk
        obtain ⟨a, b⟩ := y.1 hk
        rw [callsVia_call] at b
        exact ⟨a, by simp only [e, ite_true] at b; omega⟩
      · rename_i e
        exact OnceS.trans (L := L) (b := st.push (.call L c (st.evs c.ev))) (eq rfl (by rw [callsVia_call]; simp [e])) y
    fn := fun i f t v L st st' x h => by
      obtain ⟨m, y⟩ := x h
      exact ⟨m, by simpa only [OnceQ, (hf i).symm, ite_false] using y⟩
    use := fun l c L st st' hl ho hc x h => by
      obtain ⟨m, y⟩ := x h
      have : c.via ≠ key := fun e => ho (hl (hc.symm.trans e))
      exact ⟨m, by simpa only [OnceQ, this, ite_false] using y⟩
    fire := fun k L st st' hk x h => ⟨(x h).1, (fire st k hk).trans (x h).2⟩
    once := fun k mods tgt c L st s1 st' _ _ hk hc h1 h2 h => by
      obtain ⟨m1, y1⟩ := h1 h
      obtain ⟨m2, y2⟩ := h2 m1
      refine ⟨m2, ?_⟩
      by_cases e : c.via = key
      · have ek : k = key := hc.symm.trans e
        subst ek
        have hmem : k ∈ (st.fire k).fired := List.mem_cons_self
        obtain ⟨a1, b1⟩ := y1.1 hmem
        simp only [OnceQ, e, ite_true] at y2
        obtain ⟨a2, b2⟩ := y2 a1
        have : callsVia k (st.fire k).log = callsVia k st.log := rfl
        exact ⟨fun h => absurd h hk, fun _ => .inr ⟨a2, by omega⟩⟩
      · simp only [OnceQ, e, ite_false] at y2
        exact ((fire st k hk).trans y1).trans y2 }

end SvelteLegacy.Pkg91AnnexBLegacy10
