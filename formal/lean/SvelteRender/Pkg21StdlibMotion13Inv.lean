/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: the invariant of the worlds that programs
  produce (`Inv`, `reach_inv`): the listeners and the calls of `on` that they come from (`LInv`), the calls
  in the trace (`TInv`), and the finished dispatches (`Good`).
-/
import SvelteRender.Pkg21StdlibMotion13Run

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (defaultPassive)

/-! ## The listeners that are not delegation listeners -/

/-- The listeners of a target without the delegation listeners. -/
def own (d : Doc Hd) (y : Nat) : List (Lis Hd) := (d.nd y).listeners.filter fun l => !isRootAny l

theorem mem_own {d : Doc Hd} {y : Nat} {l : Lis Hd} :
    l ∈ own d y ↔ l ∈ (d.nd y).listeners ∧ isRootAny l = false := by simp [own, List.mem_filter]

theorem uid_notRoot {l : Lis Hd} : isRootAny l = false ↔ ∃ i, uidOf l = some i := by
  cases l <;> simp [isRootAny, uidOf]

theorem own_drop (d : Doc Hd) (p : Nat → Lis Hd → Bool) (y : Nat) :
    own (dropLis d p) y = (own d y).filter fun l => !p y l := by
  simp only [own, dropLis, List.filter_filter]
  congr 1; funext l
  cases isRootAny l <;> simp

theorem own_add (d : Doc Hd) (m : Bool) (x : Nat) (t : String) (c : Bool) (h : Hd) (y : Nat) :
    own (step d (if m then .managed x t c h else .native x t c h)) y =
      if x < d.size ∧ y = x then own d y ++ [if m then .managed t c h else .native t c h] else own d y := by
  unfold own
  rw [step_listeners]
  split
  · rw [List.filter_append]; congr 1
    cases m <;> rfl
  · rfl

theorem filter_addRoots (ts : List String) (ls : List (Lis Hd)) :
    (ts.foldl addRoot ls).filter (fun l => !isRootAny l) = ls.filter fun l => !isRootAny l := by
  obtain ⟨more, e, h⟩ := addRoots_append ts ls
  have h0 : more.filter (fun l => !isRootAny l) = [] := List.filter_eq_nil_iff.mpr fun l hl => by
    obtain ⟨t, _, rfl⟩ := h l hl; simp [isRootAny]
  rw [e, List.filter_append, h0, List.append_nil]

theorem own_listen (d : Doc Hd) (ts : List String) (y : Nat) : own (d.listen ts) y = own d y := by
  unfold own
  rw [(listen_nd d ts y).2.2.2.2.2]
  split
  · exact filter_addRoots _ _
  · rfl

theorem own_register (d : Doc Hd) (t : String) (y : Nat) : own (d.register t) y = own d y := by
  unfold Doc.register
  split
  · rfl
  · exact own_listen _ _ _

/-- The operations of a program on the document (`wstep`): all but those that add a listener. -/
def isTree : Op Hd → Bool
  | .native .. | .managed .. => false
  | _ => true

/-- They keep the listeners of every target. -/
theorem own_tree {d : Doc Hd} (hd : DInv d) (o : Op Hd) (ho : isTree o = true) (y : Nat) :
    own (step d o) y = own d y := by
  have hf : own d d.size = [] := by unfold own; rw [hd.fresh (Nat.le_refl _)]; rfl
  have hupd : ∀ (x : Nat) (f : Nd Hd → Nd Hd), (∀ n, (f n).listeners = n.listeners) →
      own (d.upd x f) y = own d y := by
    intro x f h
    unfold own
    by_cases e : y = x
    · subst e; rw [upd_self, h]
    · rw [upd_other _ _ e]
  unfold step
  split
  · cases o with
    | native => simp [isTree] at ho
    | managed => simp [isTree] at ho
    | create =>
      by_cases e : y = d.size
      · subst e; rw [hf]; simp [own, Op.run]
      · simp [own, Op.run, e]
    | attachShadow h c =>
      by_cases e : y = d.size
      · subst e; rw [hf]; simp [own, Op.run]
      · simp [own, Op.run, e]
    | insert x p => exact hupd x (fun n => { n with parent := some p }) (fun _ => rfl)
    | remove x => exact hupd x (fun n => { n with parent := none }) (fun _ => rfl)
    | disable x b => exact hupd x (fun n => { n with disabled := b }) (fun _ => rfl)
    | register t => exact own_register d t y
    | delegate x t h =>
      exact (own_register _ t y).trans (hupd x (fun n => { n with dels := setDel n.dels t h }) (fun _ => rfl))
    | mount r => exact own_listen { d with roots := r :: d.roots } _ y
    | unmount r =>
      simp only [own, Op.run]
      split
      · rfl
      · simp only [List.filter_filter, Bool.and_self]
  · rfl

/-- Removing listeners keeps the invariant of the document. -/
theorem dinv_drop {d : Doc Hd} (hd : DInv d) (p : Nat → Lis Hd → Bool) : DInv (dropLis d p) where
  size := hd.size
  parent := hd.parent
  host := hd.host
  fresh := by intro x hx; simp only [dropLis, hd.fresh hx]; rfl
  acc := acc_of_eq (above_eq d _ (fun _ => rfl) (fun _ => rfl)) hd.acc
  listens := fun h1 h2 => mem_dropLis.mpr ⟨hd.listens h1 h2, .inl rfl⟩
  only := fun h => hd.only (mem_dropLis.mp h).1
  dels := hd.dels
  roots := hd.roots

/-! ## Listeners and calls of `on` -/

/-- The call of `on` that a managed listener of `y` comes from. -/
def regOf (y : Nat) (t : String) (h : Hd) : Reg := ⟨y, t, h.uid, h.fn, h.opts⟩

/-- The phase of a listener. -/
def capOf : Lis Hd → Bool
  | .native _ c _ | .managed _ c _ => c
  | .root _ => false

/-- The invariant of the listeners: identities are given once; every managed listener is that of a call of
    `on` with its target, type, function and options; no listener has an aborted signal. -/
structure LInv (w : W) : Prop where
  doc : DInv w.doc
  next : ∀ y, ∀ l ∈ own w.doc y, ∀ i, uidOf l = some i → i < w.next
  uniq : ∀ y y' l l', l ∈ own w.doc y → l' ∈ own w.doc y' → uidOf l = uidOf l' → y = y' ∧ l = l'
  nodup : ∀ y, ((own w.doc y).map uidOf).Nodup
  cap : ∀ y, ∀ l ∈ own w.doc y, (optsOf l).capture = capOf l
  reg : ∀ y t c h, .managed t c h ∈ own w.doc y → regOf y t h ∈ w.regs
  regNext : ∀ r ∈ w.regs, r.uid < w.next
  regUniq : ∀ r ∈ w.regs, ∀ r' ∈ w.regs, r.uid = r'.uid → r = r'
  natReg : ∀ y t c h, .native t c h ∈ own w.doc y → ∀ r ∈ w.regs, r.uid ≠ h.uid
  sig : ∀ y, ∀ l ∈ own w.doc y, ∀ a, (optsOf l).signal = some a → a ∉ w.aborted

theorem LInv.sub {w w' : W} (h : LInv w) (hd : DInv w'.doc)
    (hs : ∀ y, (own w'.doc y).Sublist (own w.doc y)) (hr : w'.regs = w.regs) (hn : w'.next = w.next)
    (ha : ∀ y, ∀ l ∈ own w'.doc y, ∀ a, (optsOf l).signal = some a → a ∉ w'.aborted) : LInv w' where
  doc := hd
  next y l hl i hi := by rw [hn]; exact h.next y l ((hs y).subset hl) i hi
  uniq y y' l l' hl hl' := h.uniq y y' l l' ((hs y).subset hl) ((hs y').subset hl')
  nodup y := (h.nodup y).sublist ((hs y).map uidOf)
  cap y l hl := h.cap y l ((hs y).subset hl)
  reg y t c g hl := by rw [hr]; exact h.reg y t c g ((hs y).subset hl)
  regNext := by rw [hr, hn]; exact h.regNext
  regUniq := by rw [hr]; exact h.regUniq
  natReg y t c g hl := by rw [hr]; exact h.natReg y t c g ((hs y).subset hl)
  sig := ha

/-- Only other parts of the world change. -/
theorem LInv.congr {w w' : W} (h : LInv w) (hd : w'.doc = w.doc) (hr : w'.regs = w.regs)
    (hn : w'.next = w.next) (ha : w'.aborted = w.aborted) : LInv w' :=
  h.sub (by rw [hd]; exact h.doc) (fun y => by rw [hd]; exact List.Sublist.refl _) hr hn
    (by rw [hd, ha]; exact h.sig)

theorem LInv.drop {w : W} (h : LInv w) (p : Nat → Lis Hd → Bool) :
    LInv { w with doc := dropLis w.doc p } :=
  h.sub (dinv_drop h.doc p) (fun y => by rw [own_drop]; exact List.filter_sublist) rfl rfl
    (fun y l hl => h.sig y l (by rw [own_drop] at hl; exact (List.mem_filter.mp hl).1))

/-- A new listener with the next identity, or none, and for `on` its call. -/
theorem LInv.add {w w' : W} (h : LInv w) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts)
    (hd : DInv w'.doc) (hn : w'.next = w.next + 1) (ha : w'.aborted = w.aborted)
    (hr : w'.regs = if m then w.regs ++ [⟨x, t, w.next, f, o⟩] else w.regs)
    (hs : ∀ y, own w'.doc y = own w.doc y ∨ (y = x ∧ o.signal.any w.aborted.contains = false ∧
      own w'.doc y = own w.doc y ++ [if m then .managed t o.capture ⟨w.next, f, o⟩
        else .native t o.capture ⟨w.next, f, o⟩])) : LInv w' := by
  generalize hk : (if m then Lis.managed t o.capture ⟨w.next, f, o⟩ else .native t o.capture ⟨w.next, f, o⟩ :
    Lis Hd) = k at hs
  have hu : uidOf k = some w.next := by subst hk; cases m <;> rfl
  have ho : optsOf k = o := by subst hk; cases m <;> rfl
  have hc : capOf k = o.capture := by subst hk; cases m <;> rfl
  have hmem : ∀ y l, l ∈ own w'.doc y → l ∈ own w.doc y ∨
      (l = k ∧ y = x ∧ o.signal.any w.aborted.contains = false) := by
    intro y l hl
    rcases hs y with e | ⟨rfl, hsig, e⟩ <;> rw [e] at hl
    · exact .inl hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · exact .inr ⟨by simpa using hl, rfl, hsig⟩
  have hsub : ∀ r ∈ w.regs, r ∈ w'.regs := by
    intro r hr'; rw [hr]; split
    · exact List.mem_append_left _ hr'
    · exact hr'
  have hregs : ∀ r ∈ w'.regs, r ∈ w.regs ∨ (m = true ∧ r = ⟨x, t, w.next, f, o⟩) := by
    intro r hr'; rw [hr] at hr'; split at hr'
    · rename_i hm
      rcases List.mem_append.mp hr' with e | e
      · exact .inl e
      · exact .inr ⟨hm, by simpa using e⟩
    · exact .inl hr'
  refine ⟨hd, fun y l hl i hi => ?_, fun y y' l l' hl hl' e => ?_, fun y => ?_, fun y l hl => ?_,
    fun y t' c g hl => ?_, fun r hr' => ?_, fun r hr1 r' hr2 e => ?_, fun y t' c g hl r hr' => ?_,
    fun y l hl a hsa => ?_⟩
  · rw [hn]
    rcases hmem y l hl with hl | ⟨rfl, _⟩
    · exact Nat.lt_succ_of_lt (h.next y l hl i hi)
    · rw [hu] at hi; cases hi; exact Nat.lt_succ_self _
  · rcases hmem y l hl with hl | ⟨rfl, rfl, _⟩ <;> rcases hmem y' l' hl' with hl' | ⟨rfl, rfl, _⟩
    · exact h.uniq y y' l l' hl hl' e
    · rw [hu] at e; exact absurd (h.next y l hl _ e) (Nat.lt_irrefl _)
    · rw [hu] at e; exact absurd (h.next y' l' hl' _ e.symm) (Nat.lt_irrefl _)
    · exact ⟨rfl, rfl⟩
  · rcases hs y with e | ⟨rfl, _, e⟩ <;> rw [e]
    · exact h.nodup y
    · rw [List.map_append, List.nodup_append]
      refine ⟨h.nodup y, by simp, fun a ha' b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha'
      rw [hb, hu] at hab
      exact absurd (h.next y l hl _ hab) (Nat.lt_irrefl _)
  · rcases hmem y l hl with hl | ⟨rfl, _⟩
    · exact h.cap y l hl
    · rw [ho, hc]
  · rcases hmem y _ hl with hl | ⟨e, rfl, _⟩
    · exact hsub _ (h.reg y t' c g hl)
    · subst hk
      cases m with
      | false => cases e
      | true => cases e; rw [hr]; simp [regOf]
  · rw [hn]
    rcases hregs r hr' with hr' | ⟨_, rfl⟩
    · exact Nat.lt_succ_of_lt (h.regNext r hr')
    · exact Nat.lt_succ_self _
  · rcases hregs r hr1 with hr1 | ⟨_, rfl⟩ <;> rcases hregs r' hr2 with hr2 | ⟨_, rfl⟩
    · exact h.regUniq r hr1 r' hr2 e
    · have := h.regNext r hr1; simp only at e; omega
    · have := h.regNext r' hr2; simp only at e; omega
    · rfl
  · rcases hmem y _ hl with hl | ⟨e, rfl, _⟩
    · rcases hregs r hr' with hr' | ⟨_, rfl⟩
      · exact h.natReg y t' c g hl r hr'
      · have := h.next y _ hl g.uid rfl; simp only; omega
    · subst hk
      cases m with
      | true => cases e
      | false =>
        cases e
        rcases hregs r hr' with hr' | ⟨hm, _⟩
        · have := h.regNext r hr'; simp only; omega
        · cases hm
  · rw [ha]
    rcases hmem y l hl with hl | ⟨rfl, _, hsig⟩
    · exact h.sig y l hl a hsa
    · rw [ho] at hsa; rw [hsa] at hsig; simpa using hsig

theorem dinv_add {d : Doc Hd} (hd : DInv d) (m : Bool) (x : Nat) (t : String) (c : Bool) (h : Hd) :
    DInv (step d (if m then .managed x t c h else .native x t c h)) := dinv_step hd _

theorem LInv.addEventListener {w : W} (h : LInv w) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    LInv (addEventListener w false x t f o) := by
  rcases addEventListener_cases w false x t f o with ⟨e, _⟩ | ⟨hs, e⟩ <;> rw [e]
  · exact h
  · refine h.add false x t f o (dinv_add h.doc false x t _ _) rfl rfl rfl (fun y => ?_)
    have := own_add w.doc false x t o.capture ⟨w.next, f, o⟩ y
    by_cases hy : x < w.doc.size ∧ y = x
    · rw [ite_eq_left hy] at this; exact .inr ⟨hy.2, hs, this⟩
    · rw [ite_eq_right hy] at this; exact .inl this

theorem LInv.on {w : W} (h : LInv w) (x : Nat) (t : String) (f : Nat) (o : Opts) : LInv (on w x t f o) := by
  unfold Pkg21StdlibMotion13.on
  rcases addEventListener_cases w true x t f o with ⟨e, _⟩ | ⟨hs, e⟩ <;> rw [e]
  · exact h.add true x t f o h.doc rfl rfl rfl (fun y => .inl rfl)
  · refine h.add true x t f o (dinv_add h.doc true x t _ _) rfl rfl rfl (fun y => ?_)
    have := own_add w.doc true x t o.capture ⟨w.next, f, o⟩ y
    by_cases hy : x < w.doc.size ∧ y = x
    · rw [ite_eq_left hy] at this; exact .inr ⟨hy.2, hs, this⟩
    · rw [ite_eq_right hy] at this; exact .inl this

theorem LInv.off {w : W} (h : LInv w) (i : Nat) : LInv (off w i) := by
  unfold Pkg21StdlibMotion13.off
  split
  · exact h.drop _
  · exact h

theorem LInv.abort {w : W} (h : LInv w) (a : Nat) : LInv (abort w a) := by
  refine h.sub (dinv_drop h.doc _) (fun y => ?_) rfl rfl (fun y l hl b hb => ?_)
  · unfold Pkg21StdlibMotion13.abort; rw [own_drop]; exact List.filter_sublist
  · unfold Pkg21StdlibMotion13.abort at hl
    rw [own_drop] at hl
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hl
    simp only [Pkg21StdlibMotion13.abort, List.mem_cons, not_or]
    refine ⟨fun e => ?_, h.sig y l h1 b hb⟩
    subst e; simp [hasSignal, hb] at h2

theorem LInv.dropOnce {w : W} (h : LInv w) (b : Nat) (l : Lis Hd) : LInv (dropOnce w b l) := by
  unfold Pkg21StdlibMotion13.dropOnce
  split
  · exact h.drop _
  · exact h

/-- A listener in terms of `own`. -/
theorem gone_iff {i : Nat} {w : W} : Gone i w ↔ i < w.next ∧ ∀ y, ∀ l ∈ own w.doc y, uidOf l ≠ some i := by
  unfold Gone
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun l => ⟨fun h hl => ?_, fun h hl hu => ?_⟩
  · exact h (mem_own.mp hl).1
  · exact h (mem_own.mpr ⟨hl, uid_notRoot.mpr ⟨i, hu⟩⟩) hu

/-- A `once` listener that is invoked is gone (sec-events-on, lib.events.on.options). -/
theorem gone_dropOnce {w : W} (h : LInv w) {b : Nat} {l : Lis Hd} {i : Nat}
    (hl : l ∈ (w.doc.nd b).listeners) (hu : uidOf l = some i) (ho : (optsOf l).once = true) :
    Gone i (dropOnce w b l) := by
  have hlo : l ∈ own w.doc b := mem_own.mpr ⟨hl, uid_notRoot.mpr ⟨i, hu⟩⟩
  rw [gone_iff]
  unfold dropOnce
  rw [ite_eq_left ho]
  refine ⟨h.next b l hlo i hu, fun y k hk hku => ?_⟩
  simp only [own_drop, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hk
  obtain ⟨rfl, rfl⟩ := h.uniq y b k l hk.1 hlo (hku.trans hu.symm)
  rcases hk.2 with hk | hk <;> exact hk rfl

/-! ## The calls in the trace -/

/-- What a call says about its listener (lib.events.on.listener, lib.events.on.untracked). The event is the
    only argument, and the this value is the target. The call of a managed listener comes from a call of
    `on` for the target, the type of the event, the function and the options, in the phase of the option
    `capture`; it has no active reaction and no active effect; and the listener is passive as the option
    says. -/
structure ObsOK (P : Prog) (regs : List Reg) (o : Obs) : Prop where
  args : o.args = [o.ev]
  this : o.this = o.call.node
  own : o.call.kind ≠ .delegated → o.call.node = o.call.at_
  quiet : o.call.kind ≠ .native → o.reaction = false ∧ o.effect = false
  reg : o.call.kind = .managed → regOf o.call.at_ o.type o.call.h ∈ regs ∧
    o.call.capture = o.call.h.opts.capture
  passive : o.call.kind ≠ .delegated →
    o.passive = o.call.h.opts.passive.getD (defaultPassive P.top o.call.at_ o.type)

/-- The invariant of the trace. A `once` listener that is there was not called; one that was called is gone
    and was called once. -/
structure TInv (P : Prog) (w : W) : Prop where
  obs : ∀ o ∈ w.trace, ObsOK P w.regs o
  next : ∀ o ∈ w.trace, o.call.kind ≠ .delegated → o.call.h.uid < w.next
  once : ∀ y, ∀ l ∈ own w.doc y, ∀ i, uidOf l = some i → (optsOf l).once = true → callsOf i w.trace = []
  count : ∀ o ∈ w.trace, o.call.kind ≠ .delegated → o.call.h.opts.once = true →
    (callsOf o.call.h.uid w.trace).length ≤ 1 ∧ Gone o.call.h.uid w

theorem mem_callsOf {i : Nat} {tr : List Obs} {o : Obs} :
    o ∈ callsOf i tr ↔ o ∈ tr ∧ o.call.kind ≠ .delegated ∧ o.call.h.uid = i := by
  simp [callsOf, List.mem_filter]

/-- A listener with an identity that was not given yet was not called. -/
theorem TInv.fresh {P : Prog} {w : W} (h : TInv P w) {i : Nat} (hi : w.next ≤ i) : callsOf i w.trace = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro o ho
  obtain ⟨h1, h2, h3⟩ := mem_callsOf.mp ho
  have := h.next o h1 h2; omega

theorem ObsOK.mono {P : Prog} {rs rs' : List Reg} {o : Obs} (h : ObsOK P rs o) (hr : ∀ r ∈ rs, r ∈ rs') :
    ObsOK P rs' o := ⟨h.args, h.this, h.own, h.quiet, fun k => ⟨hr _ (h.reg k).1, (h.reg k).2⟩, h.passive⟩

theorem Grow.regs_mem {w w' : W} (h : Grow w w') : ∀ r ∈ w.regs, r ∈ w'.regs := by
  intro r hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  exact List.mem_iff_getElem?.mpr ⟨i, h.regs i r hi⟩

theorem TInv.grow {P : Prog} {w w' : W} (h : TInv P w) (hg : Grow w w') (ht : w'.trace = w.trace) :
    TInv P w' where
  obs := by rw [ht]; exact fun o ho => (h.obs o ho).mono hg.regs_mem
  next := by rw [ht]; exact fun o ho hk => Nat.lt_of_lt_of_le (h.next o ho hk) hg.next
  once := by
    intro y l hl i hu ho
    rw [ht]
    rcases Nat.lt_or_ge i w.next with hi | hi
    · obtain ⟨h1, h2⟩ := mem_own.mp hl
      exact h.once y l (mem_own.mpr ⟨hg.old y l h1 i hu hi, h2⟩) i hu ho
    · exact h.fresh hi
  count := by
    rw [ht]
    exact fun o ho hk h1 => ⟨(h.count o ho hk h1).1, (hg.gone _ (h.count o ho hk h1).2).1⟩

/-- Tracing a call keeps the invariant: a delegated one, or one of a listener whose identity `i` was given;
    if the listener has the option `once`, it is gone and was not called before; if not, none of the
    listeners with this identity has it. -/
theorem TInv.push {P : Prog} {w : W} (h : TInv P w) (o : Obs) (ho : ObsOK P w.regs o)
    (hn : o.call.kind ≠ .delegated → o.call.h.uid < w.next)
    (h1 : o.call.kind ≠ .delegated → o.call.h.opts.once = true →
      Gone o.call.h.uid w ∧ callsOf o.call.h.uid w.trace = [])
    (h2 : o.call.kind ≠ .delegated → ∀ y, ∀ l ∈ own w.doc y, uidOf l = some o.call.h.uid →
      (optsOf l).once = false)
    (h3 : o.call.kind ≠ .delegated → o.call.h.opts.once = false → ∀ q ∈ w.trace, q.call.kind ≠ .delegated →
      q.call.h.uid = o.call.h.uid → q.call.h.opts.once = false) :
    TInv P { w with trace := w.trace ++ [o] } := by
  have happ : ∀ i, callsOf i (w.trace ++ [o]) = callsOf i w.trace ++ callsOf i [o] := by
    intro i; simp [callsOf]
  have hne : ∀ i, (o.call.kind ≠ .delegated → o.call.h.uid ≠ i) → callsOf i [o] = [] := by
    intro i hi
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    obtain ⟨a, b, c⟩ := mem_callsOf.mp hq
    simp only [List.mem_singleton] at a; subst a; exact hi b c
  have hlen : ∀ i, (callsOf i [o]).length ≤ 1 := fun i => List.length_filter_le _ _
  refine ⟨fun q hq => ?_, fun q hq hk => ?_, fun y l hl i hu hon => ?_, fun q hq hk hon => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h.obs q hq
    · simp only [List.mem_singleton] at hq; subst hq; exact ho
  · rcases List.mem_append.mp hq with hq | hq
    · exact h.next q hq hk
    · simp only [List.mem_singleton] at hq; subst hq; exact hn hk
  · simp only [happ]
    rw [h.once y l hl i hu hon, hne, List.nil_append]
    intro hk e
    subst e
    have := h2 hk y l hl hu
    rw [hon] at this; cases this
  · simp only [happ, List.length_append]
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨a, b⟩ := h.count q hq hk hon
      refine ⟨?_, b⟩
      rw [hne]
      · simpa using a
      · intro hko e
        cases ho1 : o.call.h.opts.once with
        | true =>
          have := (h1 hko ho1).2
          have hm : q ∈ callsOf o.call.h.uid w.trace := mem_callsOf.mpr ⟨hq, hk, e.symm⟩
          rw [this] at hm; cases hm
        | false =>
          have := h3 hko ho1 q hq hk e.symm
          rw [hon] at this; cases this
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨a, b⟩ := h1 hk hon
      refine ⟨?_, a⟩
      rw [b]
      simpa using hlen q.call.h.uid

/-! ## The whole invariant -/

/-- The invariant of the worlds that programs produce. -/
structure Inv (P : Prog) (w : W) : Prop where
  lis : LInv w
  trace : TInv P w
  done : ∀ r ∈ w.done, Good P w r

theorem Good.mono {P : Prog} {w w' : W} {r : Disp} (h : Good P w r) (ht : ∀ o ∈ w.trace, o ∈ w'.trace) :
    Good P w' r := ⟨h.1, fun o ho => ⟨ht o (h.2.1 o ho).1, (h.2.1 o ho).2⟩, h.2.2⟩

/-- A change that does not touch the trace. -/
theorem Inv.change {P : Prog} {w w' : W} (h : Inv P w) (hl : LInv w') (hg : Grow w w')
    (ht : w'.trace = w.trace) (hd : w'.done = w.done) : Inv P w' :=
  ⟨hl, h.trace.grow hg ht, by rw [hd]; exact fun r hr => (h.done r hr).mono hg.trace⟩

/-- Only other parts of the world change. -/
theorem Inv.congr {P : Prog} {w w' : W} (h : Inv P w) (hd : w'.doc = w.doc) (hr : w'.regs = w.regs)
    (hn : w'.next = w.next) (ha : w'.aborted = w.aborted) (ht : w'.trace = w.trace) (hf : w'.done = w.done) :
    Inv P w' :=
  h.change (h.lis.congr hd hr hn ha) (.of_sub (by rw [hd]; exact fun _ _ h => h) hr ht hn) ht hf

theorem addEventListener_trace (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    (addEventListener w m x t f o).trace = w.trace ∧ (addEventListener w m x t f o).done = w.done := by
  rcases addEventListener_cases w m x t f o with ⟨e, _⟩ | ⟨_, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩

theorem off_trace (w : W) (i : Nat) : (off w i).trace = w.trace ∧ (off w i).done = w.done := by
  unfold off; split <;> exact ⟨rfl, rfl⟩

theorem dropOnce_done (w : W) (b : Nat) (l : Lis Hd) : (dropOnce w b l).done = w.done := by
  unfold dropOnce; split <;> rfl

theorem ownKind_mem {w : W} {l : Lis Hd} {c : Call Hd} (h : OwnKind w l c) :
    capOf l = c.capture ∧ (c.kind = .managed → ∃ t, l = .managed t c.capture c.h) := by
  rcases h with ⟨h, t, rfl⟩ | ⟨_, ⟨t, rfl⟩, _⟩
  · exact ⟨rfl, fun k => by rw [h] at k; cases k⟩
  · exact ⟨rfl, fun _ => ⟨t, rfl⟩⟩

/-- **The invariant is kept by every run of user code.** -/
theorem inv_closed (P : Prog) : Closed P Grow (Inv P) where
  get _ _ h := h.congr rfl rfl rfl rfl rfl rfl
  on w x t f o h := h.change (h.lis.on x t f o) (on_grow w x t f o) (addEventListener_trace w true x t f o).1
    (addEventListener_trace w true x t f o).2
  listen w x t f o h := h.change (h.lis.addEventListener x t f o) (addEventListener_grow w false x t f o)
    (addEventListener_trace w false x t f o).1 (addEventListener_trace w false x t f o).2
  off w i h := h.change (h.lis.off i) (off_grow w i) (off_trace w i).1 (off_trace w i).2
  abort w a h := h.change (h.lis.abort a) (abort_grow w a) rfl rfl
  ctx _ _ _ h := h.congr rfl rfl rfl rfl rfl rfl
  once w b l _ h := h.change (h.lis.dropOnce b l) (dropOnce_grow w b l) (dropOnce_trace w b l) (dropOnce_done w b l)
  pushDel w ev t p g x b hn h := by
    refine ⟨h.lis.congr rfl rfl rfl rfl, h.trace.push _ ⟨rfl, rfl, by simp, fun _ => by simp [hn.1, hn.2],
      by simp, by simp⟩ (by simp) (by simp) (by simp) (by simp), fun r hr => (h.done r hr).mono fun o ho =>
      List.mem_append_left _ ho⟩
  pushOwn w0 w ev t c b l hp h0 hg h hk hn hat hph := by
    have hl := present_iff.mp hp
    obtain ⟨hu, hkd, hopt⟩ := ownKind_uid hk
    obtain ⟨hcap, hman⟩ := ownKind_mem hk
    have hlo : l ∈ own w0.doc b := mem_own.mpr ⟨hl, uid_notRoot.mpr ⟨_, hu⟩⟩
    have hlt : c.h.uid < w0.next := h0.lis.next b l hlo _ hu
    have hnx : (dropOnce w0 b l).next = w0.next := by unfold dropOnce; split <;> rfl
    have hgone : c.h.opts.once = true → Gone c.h.uid w ∧ callsOf c.h.uid w.trace = [] := by
      intro ho
      obtain ⟨g1, g2⟩ := hg.gone _ (gone_dropOnce h0.lis hl hu (by rw [hopt]; exact ho))
      exact ⟨g1, by rw [g2, dropOnce_trace]; exact h0.trace.once b l hlo _ hu (by rw [hopt]; exact ho)⟩
    have hsame : c.h.opts.once = false → ∀ y, ∀ k ∈ own w.doc y, uidOf k = some c.h.uid →
        (optsOf k).once = false := by
      intro ho y k hk' hku
      have hd : dropOnce w0 b l = w0 := by
        unfold dropOnce; rw [hopt]; exact ite_eq_right (by simp [ho])
      rw [hd] at hg
      obtain ⟨m1, m2⟩ := mem_own.mp hk'
      have := h0.lis.uniq y b k l (mem_own.mpr ⟨hg.old y k m1 _ hku hlt, m2⟩) hlo (hku.trans hu.symm)
      rw [this.2, hopt]; exact ho
    refine ⟨h.lis.congr rfl rfl rfl rfl, h.trace.push _ ⟨rfl, hn.symm, fun _ => hn.trans hat.symm, fun hk' => ?_,
        fun hk' => ?_, fun _ => ?_⟩ (fun _ => Nat.lt_of_lt_of_le (by rw [hnx]; exact hlt) hg.next)
        (fun _ => hgone) (fun _ y k hk' hku => ?_) (fun _ ho q hq hqk hqu => ?_),
      fun r hr => (h.done r hr).mono fun o ho => List.mem_append_left _ ho⟩
    · rcases hk with ⟨hk, _⟩ | ⟨_, _, hq⟩
      · exact absurd hk hk'
      · simp [hq.1, hq.2]
    · obtain ⟨u, rfl⟩ := hman hk'
      simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at hph
      obtain ⟨rfl, _⟩ := hph
      have h1 := h0.lis.reg b u _ _ hlo
      have h2 := h0.lis.cap b _ hlo
      refine ⟨hg.regs_mem _ ?_, by rw [← hopt, h2]; rfl⟩
      rw [hat]
      have : (dropOnce w0 b (.managed u c.capture c.h)).regs = w0.regs := by unfold dropOnce; split <;> rfl
      rw [this]; exact h1
    · simp only [hat]
      cases l with
      | root t => simp [uidOf] at hu
      | native => simp only [passiveOf, hopt]
      | managed => simp only [passiveOf, hopt]
    · cases ho : c.h.opts.once with
      | false => exact hsame ho y k hk' hku
      | true => exact absurd hku ((gone_iff.mp (hgone ho).1).2 y k hk')
    · -- an earlier call of the same listener with `once` would have removed it
      cases hqo : q.call.h.opts.once with
      | false => rfl
      | true =>
        exfalso
        have hdl : ∀ y k, k ∈ ((dropOnce w0 b l).doc.nd y).listeners → k ∈ (w0.doc.nd y).listeners := by
          intro y k hk'; unfold dropOnce at hk'; split at hk'
          · exact (mem_dropLis.mp hk').1
          · exact hk'
        rcases hg.calls q hq with h1 | h1 | h1 | ⟨y, k, h1, h2, h3⟩
        · rw [dropOnce_trace] at h1
          have := (h0.trace.count q h1 hqk hqo).2
          exact this.2 b l hl (by rw [hu, hqu])
        · exact hqk h1
        · rw [hnx, hqu] at h1; exact absurd h1 (Nat.not_le_of_lt hlt)
        · have := h0.lis.uniq y b k l (mem_own.mpr ⟨hdl y k h1, uid_notRoot.mpr ⟨_, h2⟩⟩) hlo
            (by rw [h2, hu, hqu])
          rw [this.2, hopt] at h3
          rw [← h3, ho] at hqo; cases hqo
  start _ h := h.congr rfl rfl rfl rfl rfl rfl
  done w0 w r h0 h hg := by
    refine ⟨h.lis.congr rfl rfl rfl rfl, h.trace.grow (.of_sub (fun _ _ h => h) rfl rfl rfl) rfl, fun r' hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact (h.done r' hr').mono fun _ h => h
    · simp only [List.mem_singleton] at hr'; subst hr'
      exact (hg h0.lis.doc).mono fun _ h => h
  oof _ h := h.congr rfl rfl rfl rfl rfl rfl

/-! ## Steps of a program -/

theorem Grow.of_own {w w' : W} (h1 : ∀ y, own w'.doc y = own w.doc y) (h2 : w'.regs = w.regs)
    (h3 : w'.trace = w.trace) (h4 : w'.next = w.next) : Grow w w' where
  gone i h := ⟨gone_iff.mpr ⟨by rw [h4]; exact h.1, fun y l hl => (gone_iff.mp h).2 y l (h1 y ▸ hl)⟩, by rw [h3]⟩
  regs i r h := by rw [h2]; exact h
  trace o h := by rw [h3]; exact h
  next := by omega
  old y l hl i hu _ := (mem_own.mp (h1 y ▸ mem_own.mpr ⟨hl, uid_notRoot.mpr ⟨i, hu⟩⟩)).1
  calls o h := .inl (h3 ▸ h)

/-- An operation on the document that adds no listener. -/
theorem Inv.tree {P : Prog} {w : W} (h : Inv P w) (o : Op Hd) (ho : isTree o = true) : Inv P (w.tree o) :=
  h.change (h.lis.sub (dinv_step h.lis.doc o) (fun y => by rw [W.tree, own_tree h.lis.doc o ho]; exact List.Sublist.refl _)
      rfl rfl (fun y l hl => h.lis.sig y l (own_tree h.lis.doc o ho y ▸ hl)))
    (.of_own (fun y => own_tree h.lis.doc o ho y) rfl rfl rfl) rfl rfl

theorem Inv.runEffect {P : Prog} {w : W} (h : Inv P w) (n : Nat) (i : Nat) : Inv P (runEffect (disp P n) w i) := by
  unfold Pkg21StdlibMotion13.runEffect
  split
  · rename_i f _
    have := actsN_ind (inv_closed P) n f.body
      { ({ w with runs := w.runs ++ [i] } : W) with act := some [], aeff := true }
      (h.congr rfl rfl rfl rfl rfl rfl)
    exact this.congr rfl rfl rfl rfl rfl rfl
  · exact h

theorem Inv.step {P : Prog} {w : W} (h : Inv P w) (n : Nat) (o : Step) : Inv P (wstep P n w o) := by
  cases o with
  | create => exact h.tree _ rfl
  | target => exact (h.tree .create rfl).congr rfl rfl rfl rfl rfl rfl
  | attachShadow a c => simp only [wstep]; split <;> first | exact h | exact h.tree _ rfl
  | insert x p => simp only [wstep]; split <;> first | exact h | exact h.tree _ rfl
  | remove x => exact h.tree _ rfl
  | disable x b => simp only [wstep]; split <;> first | exact h | exact h.tree _ rfl
  | register t => exact h.tree _ rfl
  | mount r => simp only [wstep]; split <;> first | exact h | exact h.tree _ rfl
  | unmount r => exact h.tree _ rfl
  | delegate x t f => simp only [wstep]; split <;> first | exact h | exact h.tree _ rfl
  | run as => exact actsN_ind (inv_closed P) n as w h
  | effect as =>
    exact Inv.runEffect (w := { w with effs := w.effs ++ [⟨as, []⟩] }) (h.congr rfl rfl rfl rfl rfl rfl) n _
  | set s =>
    simp only [wstep]
    generalize (List.range w.effs.length).filter _ = is
    clear s
    induction is generalizing w with
    | nil => exact h
    | cons i is ih => exact ih (h.runEffect n i)

theorem inv_init (P : Prog) : Inv P {} where
  lis := ⟨dinv_init, by simp [own, Doc.init], by simp [own, Doc.init], by simp [own, Doc.init],
    by simp [own, Doc.init], by simp [own, Doc.init], by simp, by simp, by simp [own, Doc.init], by simp [own, Doc.init]⟩
  trace := ⟨by simp, by simp, by simp [own, Doc.init], by simp⟩
  done := by simp

theorem Inv.steps {P : Prog} : ∀ (os : List (Nat × Step)) {w : W}, Inv P w → Inv P (wsteps P w os)
  | [], _, h => h
  | o :: os, _, h => Inv.steps os (h.step o.1 o.2)

/-- **The worlds that programs produce satisfy the invariant.** -/
theorem reach_inv {P : Prog} {w : W} (h : WReach P w) : Inv P w := by
  obtain ⟨os, rfl⟩ := h; exact Inv.steps os (inv_init P)

/-! ## A step and `Grow` -/

theorem runEffect_grow (P : Prog) (n : Nat) (w : W) (i : Nat) : Grow w (runEffect (disp P n) w i) := by
  unfold runEffect
  split
  · rename_i f _
    have h1 : Grow w { ({ w with runs := w.runs ++ [i] } : W) with act := some [], aeff := true } :=
      .of_own (fun _ => rfl) rfl rfl rfl
    exact (h1.trans (acts_grow P n f.body _)).trans (.of_own (fun _ => rfl) rfl rfl rfl)
  · exact Grow.refl w

/-- Every step of a program keeps what `Grow` says. -/
theorem step_grow {P : Prog} {w : W} (h : DInv w.doc) (n : Nat) (o : Step) : Grow w (wstep P n w o) := by
  have ht : ∀ o : Op Hd, isTree o = true → Grow w (w.tree o) := fun o ho =>
    .of_own (fun y => own_tree h o ho y) rfl rfl rfl
  cases o with
  | create => exact ht _ rfl
  | target => exact (ht .create rfl).trans (.of_own (fun _ => rfl) rfl rfl rfl)
  | attachShadow a c => simp only [wstep]; split <;> first | exact Grow.refl w | exact ht _ rfl
  | insert x p => simp only [wstep]; split <;> first | exact Grow.refl w | exact ht _ rfl
  | remove x => exact ht _ rfl
  | disable x b => simp only [wstep]; split <;> first | exact Grow.refl w | exact ht _ rfl
  | register t => exact ht _ rfl
  | mount r => simp only [wstep]; split <;> first | exact Grow.refl w | exact ht _ rfl
  | unmount r => exact ht _ rfl
  | delegate x t f => simp only [wstep]; split <;> first | exact Grow.refl w | exact ht _ rfl
  | run as => exact acts_grow P n as w
  | effect as =>
    exact Grow.trans (b := { w with effs := w.effs ++ [⟨as, []⟩] }) (.of_own (fun _ => rfl) rfl rfl rfl)
      (runEffect_grow P n _ _)
  | set s =>
    simp only [wstep]
    generalize (List.range w.effs.length).filter _ = is
    clear s h ht
    induction is generalizing w with
    | nil => exact Grow.refl w
    | cons i is ih => exact (runEffect_grow P n w i).trans ih

theorem steps_grow {P : Prog} : ∀ (os : List (Nat × Step)) {w : W}, Inv P w → Grow w (wsteps P w os)
  | [], w, _ => Grow.refl w
  | o :: os, _, h => (step_grow h.lis.doc o.1 o.2).trans (steps_grow os (h.step o.1 o.2))

end SvelteRender.Pkg21StdlibMotion13
