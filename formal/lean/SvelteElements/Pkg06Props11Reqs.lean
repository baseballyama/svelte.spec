/-
  Annex D.12 (SvelteElements), package "06-props-11": the requirements of sec-host-rune-runtime, for
  every state that a program reaches (`Runs`: any units, components, props, attributes, contexts and
  operations, any interleaving with the microtasks):

  * `host_value`, `script_host` (host.value): in the instance that the wrapper created, `$host()` is the
    element, in its script, effects and teardowns and at any later moment;
  * `child_host`, `regular_host`, `script_regular` (host.not-custom-element): it is undefined in child instances and in
    every instance of an application or of a server render;
  * `log_spec`, `log_complete`: the log of the evaluations, on which these theorems speak, has an entry
    for every statement that ran, and each entry belongs to an instance that exists.

  The reason is in the props records: only the wrapper adds a host entry (`Rec.NoHost`), and the
  objects through which a component passes its props on hide it (`hides_host`).
-/
import SvelteElements.Pkg06Props11Paths

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg06Props11

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements06
open SvelteRender.Comp (Path CMap Tmpl Stmt Ev)
open SvelteRender.Upd (MS MNode mountM setM flushM unmountM MReach Op)

variable {K W F V : Type}

/-! ## Records -/

/-- The record has no host entry. -/
def Rec.NoHost (r : Rec V) : Prop := ∀ p ∈ r, ∀ h, p.2 ≠ .host h

/-- A host entry of the record has the reserved name. -/
def Rec.Proper (r : Rec V) : Prop := ∀ p ∈ r, ∀ h, p.2 = .host h → p.1 = "$$host"

theorem Rec.NoHost.proper {r : Rec V} (h : Rec.NoHost r) : Rec.Proper r :=
  fun p hp e he => absurd he (h p hp e)

theorem mem_setAttr {A : Type} (k : String) (v : A) (p : String × A) :
    ∀ l : List (String × A), p ∈ setAttr k v l → p = (k, v) ∨ p ∈ l
  | [], h => by simp [setAttr] at h; exact .inl h
  | (k', v') :: l, h => by
    unfold setAttr at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · rename_i e; exact .inl (by rw [h])
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (by rw [h]; exact List.mem_cons_self ..)
      · exact (mem_setAttr k v p l h).imp id (List.mem_cons_of_mem _)

theorem getAttr_mem {A : Type} (k : String) (v : A) :
    ∀ l : List (String × A), getAttr k l = some v → (k, v) ∈ l
  | [], h => by simp [getAttr] at h
  | (k', v') :: l, h => by
    unfold getAttr at h
    split at h
    · rename_i e
      obtain rfl : v' = v := by simpa using h
      rw [← e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (getAttr_mem k v l h)

theorem Rec.NoHost.set {r : Rec V} (h : Rec.NoHost r) (n : String) {e : Entry V} (he : ∀ x, e ≠ .host x) :
    Rec.NoHost (setAttr n e r) := by
  intro p hp x
  rcases mem_setAttr n e p r hp with rfl | hp
  · exact he x
  · exact h p hp x

theorem Rec.NoHost.hostOf {r : Rec V} (h : Rec.NoHost r) : hostOf r = none := by
  unfold Pkg06Props11.hostOf
  split
  · rename_i e he
    exact absurd rfl (h _ (getAttr_mem _ _ _ he) e)
  · rfl

/-- Every object through which a component passes its props on hides the host entry
    (ce.lifecycle.reserved). -/
theorem hides_host (o : Obj) : o.hides.contains "$$host" = true := by
  cases o <;> simp [Obj.hides, restHides, dollarHides, dollarRestHides, reserved]

theorem foldl_noHost : ∀ (l r : Rec V), (∀ p ∈ l, ∀ h, p.2 ≠ .host h) → Rec.NoHost r →
    Rec.NoHost (l.foldl (fun r p => setAttr p.1 p.2 r) r)
  | [], _, _, h => h
  | p :: l, _, hl, h =>
    foldl_noHost l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (h.set p.1 (hl p (List.mem_cons_self ..)))

/-- An attribute never gives a child a host entry. -/
theorem addArg_noHost (u : V) {up r : Rec V} (hup : Rec.Proper up) (h : Rec.NoHost r) (a : Arg V) :
    Rec.NoHost (addArg (.js u) up r a) := by
  cases a with
  | lit n v => exact h.set n (fun _ e => by cases e)
  | pass n m =>
    refine h.set n fun x e => ?_
    unfold seeGet at e
    split at e
    · cases e
    · rename_i hm
      cases hg : getAttr m up with
      | none => rw [hg] at e; cases e
      | some e' =>
        rw [hg] at e
        have : m = "$$host" := hup _ (getAttr_mem _ _ _ hg) x e
        rw [this] at hm
        exact hm (by decide)
  | spread o =>
    refine foldl_noHost _ _ (fun p hp x e => ?_) h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    rw [hup p h1 x e, hides_host o] at h2
    cases h2

theorem build_noHost (u : V) {up : Rec V} (hup : Rec.Proper up) (args : List (Arg V)) :
    Rec.NoHost (build (.js u) up args) := by
  have : ∀ (l : List (Arg V)) (r : Rec V), Rec.NoHost r → Rec.NoHost (l.foldl (addArg (.js u) up) r) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun r h => ih _ (addArg_noHost u hup h a)
  exact this args [] (fun _ h => by cases h)

/-- What holds of the current record at a node that is below the root: only that of a slot can be the
    one of a hosted instance. -/
def Below (t : HT K W V) (cur : Rec V) : Prop := Rec.Proper cur ∧ (isComp t = true → Rec.NoHost cur)

theorem enter_below (u : V) {cur : Rec V} (h : Rec.Proper cur) (t : HT K W V) :
    Below t (enter (.js u) cur t) := by
  cases t with
  | comp args S b => exact ⟨(build_noHost u h args).proper, fun _ => build_noHost u h args⟩
  | slot s alts => exact ⟨h, fun e => by cases e⟩

theorem recAt_below (u : V) : ∀ (c : Path) (t : HT K W V) (cur r : Rec V), Below t cur →
    recAt (.js u) t cur c = some r → hostOf r = none
  | [], t, cur, r, h, e => by
    simp only [recAt] at e
    split at e
    · rename_i hc; cases e; exact (h.2 hc).hostOf
    · cases e
  | i :: c, t, cur, r, h, e => by
    simp only [recAt] at e
    split at e
    · exact recAt_below u c _ _ r (enter_below u h.1 _) e
    · cases e

/-- `$host()` in a child instance is undefined, whatever the record of the root. -/
theorem recAt_child (u : V) {t : HT K W V} {cur r : Rec V} (h : Rec.Proper cur) {c : Path} (hc : c ≠ [])
    (e : recAt (.js u) t cur c = some r) : hostOf r = none := by
  cases c with
  | nil => exact absurd rfl hc
  | cons i c =>
    simp only [recAt] at e
    split at e
    · exact recAt_below u c _ _ r (enter_below u h _) e
    · cases e

mutual
theorem walk_below (u : V) (bk : Path → Nat → Option Nat) : ∀ (t : HT K W V) (cur : Rec V) (p : Path),
    Below t cur → ∀ q ∈ walk (.js u) bk cur p t, q.2 = none
  | .comp a S b, cur, p, h, q, hq => by
    simp only [walk] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (h.2 rfl).hostOf
    · exact walkL_below u bk b cur p 0 h.1 q hq
  | .slot s alts, cur, p, h, q, hq => by
    simp only [walk] at hq
    exact walkSel_below u bk alts cur p (bk p s) 0 h.1 q hq

theorem walkL_below (u : V) (bk : Path → Nat → Option Nat) : ∀ (ts : List (HT K W V)) (cur : Rec V) (p : Path)
    (i : Nat), Rec.Proper cur → ∀ q ∈ walkL (.js u) bk cur p i ts, q.2 = none
  | [], _, _, _, _, _, hq => by simp [walkL] at hq
  | t :: ts, cur, p, i, h, q, hq => by
    simp only [walkL] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact walk_below u bk t _ _ (enter_below u h t) q hq
    · exact walkL_below u bk ts cur p (i + 1) h q hq

theorem walkSel_below (u : V) (bk : Path → Nat → Option Nat) : ∀ (ts : List (HT K W V)) (cur : Rec V) (p : Path)
    (key : Option Nat) (i : Nat), Rec.Proper cur → ∀ q ∈ walkSel (.js u) bk cur p key i ts, q.2 = none
  | [], _, _, _, _, _, _, hq => by simp [walkSel] at hq
  | t :: ts, cur, p, key, i, h, q, hq => by
    simp only [walkSel] at hq
    split at hq
    · exact walk_below u bk t _ _ (enter_below u h t) q hq
    · exact walkSel_below u bk ts cur p key (i + 1) h q hq
end

/-- The live instances below a root: the root has the host of its record, the others none. -/
theorem walk_root (u : V) (bk : Path → Nat → Option Nat) (c : Cls K W F V) {cur : Rec V} (h : Rec.Proper cur) :
    ∃ rest, walk (.js u) bk cur [] c.tree = ([], hostOf cur) :: rest ∧ ∀ q ∈ rest, q.2 = none :=
  ⟨_, by simp only [Cls.tree, walk], walkL_below u bk c.body cur [] 0 h⟩

theorem given_noHost (props : List (String × V)) : Rec.NoHost (given props) := by
  intro p hp h e
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  cases e

/-- The record that the wrapper gives (sec-host-connected step 11): its host entry is the element. -/
theorem hosted_record (data : List (String × HV V)) (sl : List (String × SlotVal)) (el : Nat) :
    let r := Pkg19CustomElements06.recordOf data [("$$slots", .slots sl), ("$$host", .host el), ("$$events", .events)]
    Rec.Proper r ∧ hostOf r = some el := by
  constructor
  · intro p hp h e
    simp only [Pkg19CustomElements06.recordOf, List.foldl_cons, List.foldl_nil] at hp
    rcases mem_setAttr _ _ _ _ hp with rfl | hp
    · cases e
    rcases mem_setAttr _ _ _ _ hp with rfl | hp
    · rfl
    rcases mem_setAttr _ _ _ _ hp with rfl | hp
    · cases e
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    cases e
  · unfold hostOf Pkg19CustomElements06.recordOf
    rw [record_host]

/-! ## Entries of the log -/

/-- The statement of an entry: what remains without the value of `$host()`. -/
def Entry'.what (e : Entry') : Path × Nat × Phase := (e.path, e.stmt, e.phase)

/-- The statement of an event of a script, effect or teardown. -/
def whatOf (e : Ev K W) : Option (Path × Nat × Phase) := (phaseOf e).map fun ph => (e.pos.1, e.pos.2, ph)

theorem srvScript_log (c : Path) : ∀ (S : List (Stmt K W)) (r j : Nat), S[j]? = some .log →
    .init c (r + j) ∈ (srvScript c r S).1
  | [], _, _, h => by simp at h
  | s :: ss, r, 0, h => by
    obtain rfl : s = .log := by simpa using h
    simp [srvScript]
  | s :: ss, r, j + 1, h => by
    have := srvScript_log c ss (r + 1) j (by simpa using h)
    rw [show r + 1 + j = r + (j + 1) by omega] at this
    cases s <;> simp [srvScript, this]

theorem annot_unit {u : HV V} {k : Nat} {t : HT K W V} {r : Rec V} {evs : List (Ev K W)} {e : Entry'}
    (h : e ∈ annot u k t r evs) : e.unit = k := by
  obtain ⟨ev, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨ph, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem annot_what (u : HV V) (k : Nat) (t : HT K W V) (r : Rec V) (evs : List (Ev K W)) :
    (annot u k t r evs).map Entry'.what = evs.filterMap whatOf := by
  unfold annot
  rw [List.map_filterMap]
  congr 1
  funext e
  cases h : phaseOf e <;> simp [whatOf, h, Entry'.what]

theorem annot_host {u : V} {k : Nat} {c : Cls K W F V} {r : Rec V} (hr : Rec.Proper r) {evs : List (Ev K W)}
    (hev : EvsOk (erase c.tree) evs) {e : Entry'} (h : e ∈ annot (.js u) k c.tree r evs) :
    e.host = some (if e.path = [] then hostOf r else none) := by
  obtain ⟨ev, hm, h⟩ := List.mem_filterMap.mp h
  obtain ⟨ph, hph, rfl⟩ := Option.map_eq_some_iff.mp h
  dsimp only
  rcases hev ev hm with h0 | ⟨S, b, hok⟩
  · rw [h0] at hph; cases hph
  · obtain ⟨r', hr'⟩ := recAt_some (.js u) ev.pos.1 c.tree r hok
    rw [hr', Option.map_some]
    congr 1
    split
    · rename_i hp
      rw [hp] at hr'
      have : recAt (.js u) c.tree r [] = some r := rfl
      rw [this] at hr'; cases hr'; rfl
    · rename_i hp; exact recAt_child u hr hp hr'

/-! ## The invariant of programs -/

section main
variable [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {O : Oracle V}

theorem flushLive_log (C : Hosted K W F V) (x : EHost K W F V) :
    ∃ evs, (flushLive C x).events = x.events ++ evs := by
  unfold flushLive
  split
  · exact ⟨[], by simp⟩
  · rename_i l hl
    obtain ⟨evs, h⟩ := op_log .flush l.ms
    refine ⟨evs, ?_⟩
    simp only [EHost.events, hl, Option.map_some, Option.getD_some]
    rw [show flushM l.ms = Op.flush.run l.ms from rfl, h, List.append_assoc]

/-- An operation on a host only adds to its events. -/
theorem events_suffix {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))} {x y : EHost K W F V}
    (hr : Reached C O el outer x) (op : EOp V) (h : stepE C O x op = .ok y) :
    ∃ evs, y.events = x.events ++ evs := by
  cases hf : flushes C x op with
  | false => obtain ⟨evs, h, _⟩ := runs_need_flush hr op hf h; exact ⟨evs, h⟩
  | true =>
    cases op with
    | flushSync => rw [flush_ops.1 h]; exact flushLive_log C x
    | micro =>
      simp only [flushes, beq_iff_eq] at hf
      cases hq : x.p.h.queue with
      | nil => rw [hq] at hf; cases hf
      | cons t ts =>
        rw [hq] at hf
        obtain rfl : t = .flush := by simpa using hf
        rw [flush_ops.2 ts hq h]; exact flushLive_log C x
    | setProp n v =>
      obtain ⟨p, _, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [show andFlush C (flushes C x (.setProp n v)) { x with p } = flushLive C { x with p } by
        rw [hf]; rfl]
      exact flushLive_log C { x with p }
    | _ => cases hf

/-- The record of the instance of a host. -/
theorem reached_record {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))} {x : EHost K W F V}
    (hr : Reached C O el outer x) (hi : x.p.h.inst.isSome = true) :
    x.live.isSome = true ∧ (∀ l, x.live = some l → ∃ r, l.ms.root = some r) ∧
      Rec.Proper x.record ∧ hostOf x.record = some el := by
  have hx := inv_reached hr
  cases hl : x.live with
  | none => rw [(hx.hnone hl).1] at hi; cases hi
  | some l =>
    obtain ⟨i, sl, a, _, c, _, _, last, hs⟩ := hx.hsome l hl
    refine ⟨rfl, fun l' e => ?_, ?_⟩
    · cases e
      clear hl c hx
      generalize l.ms = st at hs
      induction hs with
      | fresh => exact ⟨_, rfl⟩
      | set i v _ ih =>
        obtain ⟨r, ih⟩ := ih
        unfold setM; split
        · exact ⟨r, ih⟩
        · exact ⟨_, by rw [ih]; rfl⟩
      | flush _ ih =>
        obtain ⟨⟨cx, ns⟩, ih⟩ := ih
        unfold flushM; rw [ih]; exact ⟨_, rfl⟩
    · have : x.record = Pkg19CustomElements06.recordOf i.props l.res := by unfold EHost.record; rw [hl, a]
      rw [this, c]
      exact hosted_record _ _ _

/-- The record of the instance whose code a step runs is one that the wrapper made. -/
theorem during_host {C : Hosted K W F V} {el : Nat} {outer : List (Option (CMap K W))} {x y : EHost K W F V}
    (hx : Reached C O el outer x) (hy : Reached C O el outer y) :
    Rec.Proper (during C x y) ∧ hostOf (during C x y) = some el := by
  unfold during
  split
  · rename_i h; exact (reached_record hy h).2.2
  · split
    · rename_i h; exact (reached_record hx h).2.2
    · have := hosted_record y.p.h.data (slotsStep C x).1 x.el
      rw [(inv_reached hx).hel] at this
      simp only [hostedOpts, (inv_reached hx).hel]
      exact this

/-- The host of the root instance of a unit: the element of a hosted one. -/
def U.who : U K W F V → Option Nat
  | .hosted _ el _ _ => some el
  | _ => none

/-- What holds of a unit: its state is one that its machine reaches. -/
def UOk (O : Oracle V) : U K W F V → Prop
  | .hosted c el outer x => Reached c.hosted O el outer x
  | .app _ c _ hist ms => EvsOk (erase c.tree) hist ∧
      ∀ m, ms = some m → MReach c.C.keys0 [] none (erase c.tree) m
  | .server .. => True

/-- What holds of a program state: the units are reached, every entry of the log has the host of its
    instance, and the log has the statements of every unit, in order. -/
structure WInv (O : Oracle V) (w : World K W F V) : Prop where
  units : ∀ (k : Nat) u, w.units[k]? = some u → UOk O u
  log : ∀ e ∈ w.log, ∃ u, w.units[e.unit]? = some u ∧ e.host = some (if e.path = [] then u.who else none)
  all : ∀ (k : Nat) u, w.units[k]? = some u →
    (w.log.filter (·.unit == k)).map Entry'.what = u.events.filterMap whatOf

theorem filter_annot_same (u : HV V) (k : Nat) (t : HT K W V) (r : Rec V) (evs : List (Ev K W)) :
    (annot u k t r evs).filter (·.unit == k) = annot u k t r evs := by
  rw [List.filter_eq_self]
  intro e he
  simp [annot_unit he]

theorem filter_annot_ne (u : HV V) {j k : Nat} (hjk : j ≠ k) (t : HT K W V) (r : Rec V) (evs : List (Ev K W)) :
    (annot u k t r evs).filter (·.unit == j) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  simp [annot_unit he, Ne.symm hjk]

/-- A new unit with the events that its creation logs. -/
theorem winv_new {w : World K W F V} (h : WInv O w) (nu : U K W F V) (u : V) (c : Cls K W F V) (r : Rec V)
    (hr : Rec.Proper r) (hok : UOk O nu) (hw : hostOf r = nu.who) (hev : EvsOk (erase c.tree) nu.events) :
    WInv O { units := w.units ++ [nu],
             log := w.log ++ annot (.js u) w.units.length c.tree r nu.events } := by
  have last : (w.units ++ [nu])[w.units.length]? = some nu := by simp
  have old : ∀ {k : Nat} {u' : U K W F V}, (w.units ++ [nu])[k]? = some u' →
      (k = w.units.length ∧ u' = nu) ∨ (k ≠ w.units.length ∧ w.units[k]? = some u') := by
    intro k u' hk
    rcases Nat.lt_or_ge k w.units.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk; exact .inr ⟨by omega, hk⟩
    · have : k < (w.units ++ [nu]).length := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_append, List.length_singleton] at this
      obtain rfl : k = w.units.length := by omega
      rw [last] at hk; cases hk; exact .inl ⟨rfl, rfl⟩
  refine ⟨fun k u' hk => ?_, fun e he => ?_, fun k u' hk => ?_⟩
  · rcases old hk with ⟨_, rfl⟩ | ⟨_, hk⟩
    · exact hok
    · exact h.units k u' hk
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨u', h1, h2⟩ := h.log e he
      exact ⟨u', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩
    · refine ⟨nu, by rw [annot_unit he]; exact last, ?_⟩
      rw [annot_host hr hev he, hw]
  · dsimp only
    rw [List.filter_append, List.map_append]
    rcases old hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
    · have : w.log.filter (·.unit == w.units.length) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he hb
        obtain ⟨u', h1, _⟩ := h.log e he
        have := (List.getElem?_eq_some_iff.mp h1).1
        have : e.unit = w.units.length := by simpa using hb
        omega
      rw [this, filter_annot_same, annot_what]; rfl
    · rw [filter_annot_ne _ hne, List.map_nil, List.append_nil]
      exact h.all k u' hk

/-- A unit whose events grew. -/
theorem winv_set {w : World K W F V} (h : WInv O w) {k : Nat} {ou nu : U K W F V} (hk : w.units[k]? = some ou)
    (u : V) (c : Cls K W F V) (r : Rec V) (hr : Rec.Proper r) (hok : UOk O nu) (hw : hostOf r = nu.who)
    (hwo : ou.who = nu.who) (hev : EvsOk (erase c.tree) nu.events) (hs : ∃ evs, nu.events = ou.events ++ evs) :
    WInv O { units := w.units.set k nu,
             log := w.log ++ annot (.js u) k c.tree r (nu.events.drop ou.events.length) } := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have at_k : (w.units.set k nu)[k]? = some nu := by simp [hlt]
  have at_ne : ∀ {j : Nat}, j ≠ k → (w.units.set k nu)[j]? = w.units[j]? := fun hj => by
    rw [List.getElem?_set_ne (Ne.symm hj)]
  obtain ⟨evs, hs⟩ := hs
  have hd : nu.events.drop ou.events.length = evs := by rw [hs, List.drop_left]
  rw [hd]
  have hev' : EvsOk (erase c.tree) evs := fun e he => hev e (by rw [hs]; exact List.mem_append_right _ he)
  refine ⟨fun j u' hj => ?_, fun e he => ?_, fun j u' hj => ?_⟩
  · by_cases hjk : j = k
    · subst hjk; dsimp only at hj; rw [at_k] at hj; cases hj; exact hok
    · dsimp only at hj; rw [at_ne hjk] at hj; exact h.units j u' hj
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨u', h1, h2⟩ := h.log e he
      by_cases hjk : e.unit = k
      · rw [hjk, hk] at h1; cases h1
        exact ⟨nu, by rw [hjk]; exact at_k, by rw [h2, hwo]⟩
      · exact ⟨u', by dsimp only; rw [at_ne hjk]; exact h1, h2⟩
    · refine ⟨nu, by rw [annot_unit he]; exact at_k, ?_⟩
      rw [annot_host hr hev' he, hw]
  · dsimp only at hj ⊢
    rw [List.filter_append, List.map_append]
    by_cases hjk : j = k
    · subst hjk; rw [at_k] at hj; cases hj
      rw [filter_annot_same, annot_what, h.all _ _ hk, hs, List.filterMap_append]
    · rw [at_ne hjk] at hj
      rw [filter_annot_ne _ hjk, List.map_nil, List.append_nil]
      exact h.all j u' hj

theorem hosted_events_ok {c : Cls K W F V} {el : Nat} {outer : List (Option (CMap K W))} {x : EHost K W F V}
    (hr : Reached c.hosted O el outer x) : EvsOk (erase c.tree) x.events := by
  intro e he
  obtain ⟨st, h, he⟩ := events_from hr e he
  exact (machine_ok h).1 e he

/-- The events of an application belong to instances of its template. -/
theorem app_events_ok {how : How} {c : Cls K W F V} {props : List (String × V)} {hist : List (Ev K W)}
    {ms : Option (MS K W)} (h : UOk O (.app how c props hist ms)) :
    EvsOk (erase c.tree) (U.app how c props hist ms : U K W F V).events := by
  refine h.1.append ?_
  cases ms with
  | none => exact .nil
  | some m => exact (machine_ok (h.2 m rfl)).1

theorem attempt_ok (c : Cls K W F V) (props : List (String × V)) (n : Nat) :
    EvsOk (erase c.tree) (attempt c.hosted O props n).1 ∧
      ∀ m, (attempt c.hosted O props n).2 = some m → MReach c.C.keys0 [] none (erase c.tree) m := by
  have hlog := (machine_ok (R := erase c.tree) (src := c.C.keys0) (caller := []) (opt := none) .mount).1
  unfold attempt
  split
  · rename_i evs e he
    refine ⟨?_, fun m h => by cases h⟩
    unfold evalBody at he
    dsimp only at he
    split at he
    · cases he; exact .nil
    · split at he
      · cases he; exact .nil
      · cases he; exact hlog
      · cases he
  · rename_i ms mo he
    refine ⟨.nil, fun m h => ?_⟩
    cases h
    rw [(evalBody_ok he).1]
    exact .mount

theorem makeApp_ok (how : How) (c : Cls K W F V) (props : List (String × V)) :
    UOk O (.app how c props (makeApp c.hosted O props how).1 (makeApp c.hosted O props how).2) := by
  have h0 := attempt_ok (O := O) c props 0
  have h1 := attempt_ok (O := O) c props 1
  cases how with
  | mount => exact h0
  | hydrate dom r s =>
    have none' : ∀ m : MS K W, (none : Option (MS K W)) = some m → MReach c.C.keys0 [] none (erase c.tree) m :=
      fun m h => by cases h
    cases dom with
    | none =>
      cases r with
      | true => exact ⟨h0.1, h0.2⟩
      | false => exact ⟨.nil, none'⟩
    | fits =>
      simp only [makeApp, UOk]
      generalize attempt c.hosted O props 0 = a at h0 ⊢
      obtain ⟨evs, ms⟩ := a
      cases ms with
      | none =>
        cases s with
        | true => exact ⟨h0.1, none'⟩
        | false =>
          cases r with
          | true => exact ⟨h0.1.append h1.1, h1.2⟩
          | false => exact ⟨h0.1, none'⟩
      | some m => exact ⟨.nil, h0.2⟩
    | mismatch n =>
      have ht : EvsOk (erase c.tree) (((attempt c.hosted O props 0).1 ++
          ((attempt c.hosted O props 0).2.map (·.log)).getD []).take n) := by
        intro e he
        exact app_events_ok (O := O) (how := .mount) (props := props) h0 e (List.mem_of_mem_take he)
      cases r with
      | true => exact ⟨ht.append h1.1, h1.2⟩
      | false => exact ⟨ht, none'⟩

theorem winv_step {w w' : World K W F V} (h : WInv O w) (op : WOp K W F V) (e : w.step O op = .ok w') :
    WInv O w' := by
  cases op with
  | element c el outer =>
    simp only [World.step, pure, Except.pure, Except.ok.injEq] at e
    subst e
    have := winv_new h (.hosted c el outer (EHost.new el c.hosted.shadow outer)) O.undefined c
      (Pkg19CustomElements06.recordOf [] [("$$slots", .slots []), ("$$host", .host el), ("$$events", .events)])
      (hosted_record _ _ _).1 ⟨[], rfl⟩ (hosted_record _ _ _).2 (fun _ he => by cases he)
    simpa [U.events, EHost.events, EHost.new, annot] using this
  | app how c props =>
    simp only [World.step, pure, Except.pure, Except.ok.injEq] at e
    subst e
    have hm := makeApp_ok (O := O) how c props
    exact winv_new h _ O.undefined c (given props) (given_noHost props).proper hm
      (given_noHost props).hostOf (app_events_ok hm)
  | server c props =>
    simp only [World.step, pure, Except.pure, Except.ok.injEq] at e
    subst e
    exact winv_new h (.server c props) O.undefined c (given props) (given_noHost props).proper trivial
      (given_noHost props).hostOf (srvLog_ok c)
  | host k op =>
    simp only [World.step] at e
    split at e
    · rename_i c el outer x hk
      obtain ⟨y, hy, e⟩ := except_bind_ok e
      simp only [pure, Except.pure, Except.ok.injEq] at e
      subst e
      have hx : Reached c.hosted O el outer x := h.units k _ hk
      have hy' := hx.step op hy
      obtain ⟨d1, d2⟩ := during_host hx hy'
      exact winv_set h hk O.undefined c _ d1 (nu := .hosted c el outer y) hy' d2 rfl (hosted_events_ok hy')
        (events_suffix hx op hy)
    · simp only [pure, Except.pure, Except.ok.injEq] at e
      subst e; exact h
  | appOp k op =>
    simp only [World.step] at e
    split at e
    · rename_i how c props hist ms hk
      simp only [pure, Except.pure, Except.ok.injEq] at e
      subst e
      have hu : UOk O (.app how c props hist (some ms)) := h.units k _ hk
      have hm : UOk O (.app how c props hist (some (op.run ms))) :=
        ⟨hu.1, fun m e => by cases e; exact .op op (hu.2 ms rfl)⟩
      have := winv_set h hk O.undefined c _ (given_noHost props).proper
        (nu := .app how c props hist (some (op.run ms))) hm (given_noHost props).hostOf rfl (app_events_ok hm)
        (by obtain ⟨evs, h⟩ := op_log op ms
            exact ⟨evs, by simp only [U.events, Option.map_some, Option.getD_some, h, List.append_assoc]⟩)
      rw [show (liftO O).undefined = .js O.undefined from rfl]
      simpa only [U.events, Option.map_some, Option.getD_some, List.length_append, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append] using this
    · simp only [pure, Except.pure, Except.ok.injEq] at e
      subst e; exact h

theorem winv_runs {w : World K W F V} (h : Runs O w) : WInv O w := by
  obtain ⟨ops, h⟩ := h
  have : ∀ (ops : List (WOp K W F V)) (w w' : World K W F V), WInv O w → World.run O w ops = .ok w' → WInv O w' := by
    intro ops
    induction ops with
    | nil =>
      intro w w' h e
      simp only [World.run, pure, Except.pure, Except.ok.injEq] at e
      subst e; exact h
    | cons op ops ih =>
      intro w w' h e
      obtain ⟨z, e1, e2⟩ := except_bind_ok e
      exact ih z w' (winv_step h op e1) e2
  exact this ops _ w ⟨fun _ _ h => (by simp [World.empty] at h), fun _ h => (by cases h),
    fun _ _ h => (by simp [World.empty] at h)⟩ h

/-! ## The requirements -/

/-- Every entry of the log belongs to a unit and to an instance that exists, and its value is the
    element exactly in the root instance of an element. -/
theorem log_spec {w : World K W F V} (h : Runs O w) {e : Entry'} (he : e ∈ w.log) :
    ∃ u, w.units[e.unit]? = some u ∧ e.host = some (if e.path = [] then u.who else none) :=
  (winv_runs h).log e he

/-- The log has every statement of a script, effect or teardown that ran, and no other. -/
theorem log_complete {w : World K W F V} (h : Runs O w) {k : Nat} {u : U K W F V} (hk : w.units[k]? = some u)
    (c : Path) (j : Nat) (ph : Phase) :
    (∃ ev ∈ u.events, phaseOf ev = some ph ∧ ev.pos = (c, j)) ↔ ∃ v, (⟨k, c, j, ph, v⟩ : Entry') ∈ w.log := by
  have ha := (winv_runs h).all k u hk
  constructor
  · rintro ⟨ev, hev, h1, h2⟩
    have : (c, j, ph) ∈ (w.log.filter (·.unit == k)).map Entry'.what := by
      rw [ha]
      exact List.mem_filterMap.mpr ⟨ev, hev, by simp [whatOf, h1, h2]⟩
    obtain ⟨⟨k', c', j', ph', v⟩, he, hw⟩ := List.mem_map.mp this
    obtain ⟨hm, hu⟩ := List.mem_filter.mp he
    simp only [Entry'.what, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    obtain rfl : k' = k := by simpa using hu
    exact ⟨v, hm⟩
  · rintro ⟨v, he⟩
    have : (c, j, ph) ∈ u.events.filterMap whatOf := by
      rw [← ha]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩
    obtain ⟨ev, hev, hw⟩ := List.mem_filterMap.mp this
    obtain ⟨ph', h1, h2⟩ := Option.map_eq_some_iff.mp hw
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h2, h3, rfl⟩ := h2
    exact ⟨ev, hev, h1, Prod.ext h2 h3⟩

/-- host.value: in every state that a program reaches, for every element of a class with or without a
    shadow root, whatever the program stored as its props and whatever other elements and applications
    exist: while the element has an instance, any code of the instance gets the element from
    `$host()`; and every statement of the scripts, effects and teardowns of its instances so far
    (`log_complete`), of the current and of destroyed ones and of creations that threw, got the
    element. -/
theorem host_value {w : World K W F V} (h : Runs O w) {k : Nat} {c : Cls K W F V} {el : Nat}
    {outer : List (Option (CMap K W))} {x : EHost K W F V} (hk : w.units[k]? = some (.hosted c el outer x)) :
    (x.p.h.inst.isSome = true →
      ∃ rest, (U.hosted c el outer x).now (liftO O).undefined = ([], some el) :: rest) ∧
    (∀ ev ∈ x.events, ∀ ph, phaseOf ev = some ph → ev.pos.1 = [] →
      (⟨k, [], ev.pos.2, ph, some (some el)⟩ : Entry') ∈ w.log) ∧
    ∀ e ∈ w.log, e.unit = k → e.path = [] → e.host = some (some el) := by
  have key : ∀ e ∈ w.log, e.unit = k → e.path = [] → e.host = some (some el) := by
    intro e he h1 h2
    obtain ⟨u, h3, h4⟩ := log_spec h he
    rw [h1, hk] at h3; cases h3
    rw [h4, ite_eq_left h2]; rfl
  refine ⟨fun hi => ?_, fun ev hev ph h1 h2 => ?_, key⟩
  · obtain ⟨hl, hroot, r1, r2⟩ := reached_record ((winv_runs h).units k _ hk) hi
    cases hx : x.live with
    | none => rw [hx] at hl; cases hl
    | some l =>
      obtain ⟨⟨cx, ns⟩, hr⟩ := hroot l hx
      obtain ⟨rest, hw, _⟩ := walk_root O.undefined (fun p _ => bkeyL p ns) c r1
      refine ⟨rest, ?_⟩
      simp only [U.now, hx, hr]
      rw [show (liftO O).undefined = .js O.undefined from rfl, hw, r2]
  · obtain ⟨v, hv⟩ := (log_complete h hk [] ev.pos.2 ph).mp ⟨ev, hev, h1, Prod.ext h2 rfl⟩
    have := key _ hv rfl rfl
    dsimp only at this
    rw [this] at hv; exact hv

/-- host.value: the instance script gets the element while it runs. The microtask of
    connectedCallback that creates an instance logs the statements of the root script with the
    element, in the same step. -/
theorem script_host {w w' : World K W F V} (h : Runs O w) {k : Nat} {c : Cls K W F V} {el : Nat}
    {outer : List (Option (CMap K W))} {x y : EHost K W F V} {ts : List Task}
    (hk : w.units[k]? = some (.hosted c el outer x)) (hq : x.p.h.queue = .create :: ts)
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (e : w.step O (.host k .micro) = .ok w')
    (hk' : w'.units[k]? = some (.hosted c el outer y)) (hy : y.p.h.inst.isSome = true) {j : Nat}
    (hj : c.script[j]? = some .log) : (⟨k, [], j, .script, some (some el)⟩ : Entry') ∈ w'.log := by
  have hr' : Runs O w' := by
    obtain ⟨ops, h⟩ := h
    refine ⟨ops ++ [.host k .micro], ?_⟩
    have app : ∀ (a : List (WOp K W F V)) (z : World K W F V), World.run O z a = .ok w →
        World.run O z (a ++ [.host k .micro]) = .ok w' := by
      intro a
      induction a with
      | nil =>
        intro z hz
        simp only [World.run, pure, Except.pure, Except.ok.injEq] at hz
        subst hz
        simp only [List.nil_append, World.run, e]; rfl
      | cons o a ih =>
        intro z hz
        obtain ⟨z', h1, h2⟩ := except_bind_ok hz
        simp only [List.cons_append, World.run, h1]
        exact ih z' h2
    exact app ops _ h
  refine (host_value hr' hk').2.1 (.init [] j) ?_ .script rfl rfl
  simp only [World.step, hk] at e
  obtain ⟨y', h1, e⟩ := except_bind_ok e
  simp only [pure, Except.pure, Except.ok.injEq] at e
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rw [← e] at hk'
  have : y' = y := by simpa [hlt] using hk'
  subst this
  simp only [stepE, hq] at h1
  obtain ⟨hd, ms, mo, p, _, he, _, rfl⟩ :=
    create_made (x := { x with p := { x.p with h := { x.p.h with queue := ts } } }) hc hi h1 hy
  obtain ⟨e1, _⟩ := evalBody_ok he
  have ev : ∀ (t : Pkg19CustomElements06.Target) (g : Nat) (u : EHost K W F V), (insertAt t g u).events = u.events := by
    intro t g u; cases t <;> rfl
  rw [ev]
  simp only [EHost.events, Option.map_some, Option.getD_some]
  refine List.mem_append_right _ ?_
  rw [e1]
  exact mount_script _ _ _ c.script _ j hj

/-- host.not-custom-element, child components: in every instance below the root one of an element, of an
    application or of a server render, `$host()` is undefined, at any time, also when the parent is
    hosted and passes all its props on. -/
theorem child_host {w : World K W F V} (h : Runs O w) {k : Nat} {u : U K W F V} (hk : w.units[k]? = some u) :
    (∀ q ∈ (u.now (liftO O).undefined).tail, q.2 = none) ∧
    ∀ e ∈ w.log, e.unit = k → e.path ≠ [] → e.host = some none := by
  constructor
  · have hu := (winv_runs h).units k u hk
    cases u with
    | hosted c el outer x =>
      cases hx : x.live with
      | none => simp [U.now, hx]
      | some l =>
        cases hr : l.ms.root with
        | none => simp [U.now, hx, hr]
        | some r =>
          obtain ⟨cx, ns⟩ := r
          have hi : x.p.h.inst.isSome = true := by rw [← (inv_reached hu).live_inst, hx]; rfl
          obtain ⟨rest, hw, h2⟩ := walk_root O.undefined (fun p _ => bkeyL p ns) c (reached_record hu hi).2.2.1
          simp only [U.now, hx, hr]
          rw [show (liftO O).undefined = .js O.undefined from rfl, hw]; exact h2
    | app how c props hist ms =>
      cases hr : ms.bind (·.root) with
      | none => simp [U.now, hr]
      | some r =>
        obtain ⟨cx, ns⟩ := r
        obtain ⟨rest, hw, h2⟩ := walk_root O.undefined (fun p _ => bkeyL p ns) c (given_noHost props).proper
        simp only [U.now, hr]
        rw [show (liftO O).undefined = .js O.undefined from rfl, hw]; exact h2
    | server c props =>
      obtain ⟨rest, hw, h2⟩ := walk_root O.undefined (fun _ s => c.C.keys0 s) c (given_noHost props).proper
      simp only [U.now]
      rw [show (liftO O).undefined = .js O.undefined from rfl, hw]; exact h2
  · intro e he h1 h2
    obtain ⟨u', _, h4⟩ := log_spec h he
    rw [h4, ite_eq_right h2]

/-- host.not-custom-element: in an application that `mount` or `hydrate` created from a component compiled
    as a custom element, and in a server render of it, `$host()` is undefined in the root instance and
    in every other one, in every script, effect and teardown (the log) and at any later moment. The
    log includes creations that threw, and a hydration that failed and the `mount` that followed it
    (`makeApp`). The root instance is there while the application is not unmounted, and in a render. -/
theorem regular_host {w : World K W F V} (h : Runs O w) {k : Nat} {u : U K W F V} (hk : w.units[k]? = some u)
    (hu : u.who = none) :
    (∀ q ∈ u.now (liftO O).undefined, q.2 = none) ∧
    (∀ e ∈ w.log, e.unit = k → e.host = some none) ∧
    ((∀ how c props hist ms, u = .app how c props hist ms → (ms.bind (·.root)).isSome = true) →
      ([], none) ∈ u.now (liftO O).undefined) := by
  have hroot : (u.now (liftO O).undefined = [] ∧ ∃ how c props hist ms,
      u = .app how c props hist ms ∧ ms.bind (·.root) = none) ∨
      ∃ rest, u.now (liftO O).undefined = ([], none) :: rest := by
    cases u with
    | hosted => cases hu
    | app how c props hist ms =>
      cases hr : ms.bind (·.root) with
      | none => exact .inl ⟨by simp [U.now, hr], how, c, props, hist, ms, rfl, hr⟩
      | some r =>
        obtain ⟨cx, ns⟩ := r
        obtain ⟨rest, hw, _⟩ := walk_root O.undefined (fun p _ => bkeyL p ns) c (given_noHost props).proper
        rw [(given_noHost props).hostOf] at hw
        exact .inr ⟨rest, by simp only [U.now, hr]; exact hw⟩
    | server c props =>
      obtain ⟨rest, hw, _⟩ := walk_root O.undefined (fun _ s => c.C.keys0 s) c (given_noHost props).proper
      rw [(given_noHost props).hostOf] at hw
      exact .inr ⟨rest, by simp only [U.now]; exact hw⟩
  have ht := (child_host h hk).1
  refine ⟨fun q hq => ?_, fun e he h1 => ?_, fun ha => ?_⟩
  · rcases hroot with ⟨h0, _⟩ | ⟨rest, h0⟩
    · rw [h0] at hq; cases hq
    · rw [h0] at hq ht
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact ht q hq
  · obtain ⟨u', h3, h4⟩ := log_spec h he
    rw [h1, hk] at h3; cases h3
    rw [h4, hu, ite_self]
  · rcases hroot with ⟨_, how, c, props, hist, ms, e1, e2⟩ | ⟨rest, h0⟩
    · have := ha how c props hist ms e1; rw [e2] at this; cases this
    · rw [h0]; exact List.mem_cons_self ..

/-- The props record of the root instance of an application is the record that `mount` makes of its
    options (sec-mount): the one by which the wrapper of a custom element creates its instance
    (`hosted_record`), without reserved entries. -/
theorem app_record (props : List (String × V)) :
    Pkg19CustomElements06.recordOf (appOpts props : MountOpts K W V).data (appOpts props : MountOpts K W V).res =
      given props := by
  simp [Pkg19CustomElements06.recordOf, appOpts, given]

/-- The value of an entry of the log of a unit that is not an element. -/
theorem regular_entry {w : World K W F V} (h : Runs O w) {k : Nat} {u : U K W F V} (hk : w.units[k]? = some u)
    (hu : u.who = none) {ev : Ev K W} (hev : ev ∈ u.events) {ph : Phase} (hp : phaseOf ev = some ph) :
    (⟨k, ev.pos.1, ev.pos.2, ph, some none⟩ : Entry') ∈ w.log := by
  obtain ⟨v, hv⟩ := (log_complete h hk ev.pos.1 ev.pos.2 ph).mp ⟨ev, hev, hp, rfl⟩
  have := (regular_host h hk hu).2.1 _ hv rfl
  dsimp only at this
  rw [this] at hv; exact hv

/-- host.not-custom-element: the instance script gets undefined while it runs, when `mount` or `hydrate`
    creates an application (also in the `mount` after a failed hydration) and in a server render: the
    log has the statements of the root script. -/
theorem script_regular {w : World K W F V} (h : Runs O w) {k : Nat} {c : Cls K W F V} {props : List (String × V)}
    {j : Nat} (hj : c.script[j]? = some .log) :
    (∀ how hist ms, w.units[k]? = some (.app how c props hist (some ms)) →
      (⟨k, [], j, .script, some none⟩ : Entry') ∈ w.log) ∧
    (w.units[k]? = some (.server c props) → (⟨k, [], j, .script, some none⟩ : Entry') ∈ w.log) := by
  refine ⟨fun how hist ms hk => ?_, fun hk => ?_⟩
  · refine regular_entry h hk rfl (ev := .init [] j) ?_ rfl
    refine List.mem_append_right _ ?_
    have hm : MReach c.C.keys0 [] none (erase c.tree) ms := ((winv_runs h).units k _ hk).2 ms rfl
    simp only [Option.map_some, Option.getD_some]
    clear hk
    induction hm with
    | mount => exact mount_script _ _ _ c.script _ j hj
    | @op st o _ ih => obtain ⟨evs, e⟩ := op_log o st; rw [e]; exact List.mem_append_left _ ih
  · refine regular_entry h hk rfl (ev := .init [] j) ?_ rfl
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [← Nat.zero_add j]
    exact srvScript_log [] c.script 0 j hj

end main

end SvelteElements.Pkg06Props11
