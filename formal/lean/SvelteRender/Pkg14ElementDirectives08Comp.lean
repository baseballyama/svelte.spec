/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the requirements of attachments on
  components (sec-attach-component) that are about elements: attach.component.spread, attach.component.update,
  attach.component.stable, attach.component.unused.

  An element `receives` an attach tag if it has a spread of the props object, of a rest object, of `$$props` or
  of `$$restProps` of the component with the tag, or of a component that got the property in the same way. The
  theorems hold for both forms of the property value that Annex E allows (`World.lazy`).
-/
import SvelteRender.Pkg14ElementDirectives08Reqs

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign notifies Laws)

section
variable {V H : Type} {W : World V H}

/-! ## Steady pages -/

/-- Two property values are both JavaScript values, or the same function `PV.wrap`. -/
def SameForm : PV V → PV V → Prop
  | .js _, .js _ => True
  | .wrap a e, .wrap b e' => a = b ∧ e = e'
  | _, _ => False

theorem sameForm_of_eq {a b : PV V} (h : strictEq W a b = true) : SameForm a b := by
  cases a <;> cases b
  · trivial
  · cases h
  · cases h
  · have h : decide (_ ∧ _) = true := h
    have h2 := of_decide_eq_true h
    exact h2

theorem sameForm_trans {a b c : PV V} (h : SameForm a b) (h' : SameForm c b) : SameForm a c := by
  cases a <;> cases b <;> cases c <;>
    first | trivial | exact h.elim | exact h'.elim | exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-- The evaluation of the expression `e` with the variables `sc` gives `v`, in some state of the heap. -/
def Value (W : World V H) (sc : Scope V) (e : Js) (v : V) : Prop :=
  ∃ h h', (W.O.evaluate (hostH sc) e : HM V H V) h = (.ok v, h')

/-- A page that is in the document, after operations without an exception: the attach tags have their values,
    the elements their merged objects, and the attachments with a truthy value their effects. -/
structure Steady (W : World V H) (b0 : Nat) (p : Page V H) : Prop where
  inv : Inv p
  shown : p.phase = .shown
  keys : Keys b0 p
  tag : ∀ s ∈ p.tmpl.sites, s.att = true →
    if W.lazy s.e then p.vals s.n = .wrap (p.base + s.n) s.e else ∃ v, p.vals s.n = .js v
  objs : ∀ j g, p.tmpl.hosts[j]? = some g → ∃ next, InObj W p j next
  kids : ∀ j next k, InObj W p j next → (gone W next k = true → p.kidAt (p.att j k) = none) ∧
    ∀ n, getP next (.att k) = some n → truthy W n = true → ∃ c, p.kidAt (p.att j k) = some c ∧ SameForm c.fn n

theorem refresh_vals {b : Bool} {sel : Site → Bool} {p : Page V H} (h1 : (refresh W b sel p).2 = none)
    (h2 : (refresh W b sel p).1.phase ≠ .gone) : (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).2.2 = none := by
  unfold refresh at h1 h2
  dsimp only at h1 h2
  split at h1
  · rename_i e hr
    rw [hr] at h2
    rcases fail_ends (W := W) b (evaled W sel p) e with h | h
    · exact absurd h1 h
    · exact absurd h h2
  · rename_i hr; exact hr

/-- The value that an attach tag gets when its expression is evaluated. -/
theorem evalSite_tag {sc : Scope V} {b : Nat} {s : Site} {h h' : H} {n : PV V} (ha : s.att = true)
    (he : evalSite W sc b s h = (.ok n, h')) :
    if W.lazy s.e then n = .wrap (b + s.n) s.e else ∃ v, n = .js v ∧ Value W sc s.e v := by
  unfold evalSite at he
  cases hl : W.lazy s.e with
  | true => simp [ha, hl] at he; simp [he.1]
  | false =>
    simp only [ha, hl, Bool.and_false, Bool.false_eq_true, ite_false] at he ⊢
    cases hr : (W.O.evaluate (hostH sc) s.e : HM V H V) h with
    | mk r h2 =>
      rw [hr] at he
      cases r with
      | error e => cases he
      | ok v =>
        cases he
        exact ⟨v, rfl, h, _, hr⟩

theorem mount_vals {b : Bool} {p : Page V H} {T : Tmpl Js} (h2 : (mountOn W b p T).1.phase = .shown) :
    ∀ s ∈ (mountOn W b p T).1.tmpl.sites, s.att = true →
      if W.lazy s.e then (mountOn W b p T).1.vals s.n = .wrap ((mountOn W b p T).1.base + s.n) s.e
      else ∃ v, (mountOn W b p T).1.vals s.n = .js v ∧ Value W (mountOn W b p T).1.sc s.e v := by
  obtain ⟨h3, h4, h5⟩ := mount_quiet h2
  have hok := refresh_vals h3 (by rw [h4]; simp)
  obtain ⟨p1, p2, p3, p4, p5⟩ := mountOn_parts (W := W) b p T
  have hv : (mountOn W b p T).1.vals = (evalSites W (p.enter W T).sc (p.enter W T).base (fun _ => true)
      (p.enter W T).tmpl.sites (p.enter W T).vals (p.enter W T).heap).1 := by
    rw [h5]
    exact (frame_parts (exec_frame b _ _)).2.2.1.trans (frame_parts (refresh_frame b _ _)).2.2.1
  intro s hs ha
  rw [p1] at hs
  obtain ⟨h1', h2', he⟩ := (evalSites_ok _ _ _ (number_nodup T) hok).2 s hs
  have := evalSite_tag ha he
  rw [hv, p2, p5]
  exact this

theorem steady_mount {b : Bool} {b0 : Nat} {p : Page V H} {T : Tmpl Js} (hp : Core p) (hb : b0 ≤ p.next)
    (h1 : (mountOn W b p T).2 = none) (h2 : (mountOn W b p T).1.phase = .shown) : Steady W b0 (mountOn W b p T).1 := by
  have ht := (mountOn_parts (W := W) b p T).1
  refine ⟨inv_mountOn b T hp, h2, (keys_mount b p T hb).1, fun s hs ha => ?_, fun j g hg => ?_, fun j next k hn => ?_⟩
  · have := mount_vals h2 s hs ha
    split
    · rename_i hl; rwa [ite_eq_left hl] at this
    · rename_i hl
      rw [ite_eq_right hl] at this
      obtain ⟨v, h3, _⟩ := this
      exact ⟨v, h3⟩
  · rw [ht] at hg
    obtain ⟨next, hn, _⟩ := mount_view hp h1 h2 hg
    exact ⟨next, hn⟩
  · obtain ⟨g, hg, _⟩ := hostObjs_get hn.1
    rw [ht] at hg
    obtain ⟨next', hn', hv⟩ := mount_view hp h1 h2 hg
    cases Option.some.inj (hn'.1.symm.trans hn.1)
    refine ⟨fun hg => congrArg Prod.fst ((hv k).1 hg), fun n h3 h4 => ?_⟩
    obtain ⟨evs, g', own, _, h6⟩ := (hv k).2 n h3 h4
    refine ⟨_, congrArg Prod.fst h6, ?_⟩
    cases n
    · trivial
    · exact ⟨rfl, rfl⟩

theorem Steady.withScope {b0 : Nat} {p : Page V H} (h : Steady W b0 p) (sc : Scope V) : Steady W b0 { p with sc := sc } :=
  ⟨⟨h.inv.listed, h.inv.linked, h.inv.bound, h.inv.hosts, h.inv.len, h.inv.due⟩, h.shown,
    ⟨h.keys.nodup, h.keys.lt, h.keys.new⟩, h.tag, h.objs, h.kids⟩

theorem flush_vals {b : Bool} {cs : List String} {p : Page V H} (hk : (p.tmpl.sites.map (·.n)).Nodup)
    (h1 : (flush W b cs p).2 = none) (h2 : (flush W b cs p).1.phase = .shown) : ∀ s ∈ p.tmpl.sites,
      if stale W cs s then ∃ h h', evalSite W p.sc p.base s h = (.ok ((flush W b cs p).1.vals s.n), h')
      else (flush W b cs p).1.vals s.n = p.vals s.n := by
  obtain ⟨h3, h4, h5⟩ := flush_quiet h1 h2
  have hok := refresh_vals h3 (by rw [h4]; simp)
  have hv : (flush W b cs p).1.vals = (evalSites W p.sc p.base (stale W cs) p.tmpl.sites p.vals p.heap).1 := by
    rw [h5]
    exact (frame_parts (exec_frame b _ _)).2.2.1.trans (frame_parts (refresh_frame b _ _)).2.2.1
  rw [hv]
  exact (evalSites_ok _ _ _ hk hok).2

/-- The previous merged object of an element, and its value under a key that is not a new one. -/
theorem isNew_false {prev : Option (Obj V)} {k : Nat} {n : PV V} (h : isNew W prev k n = false) :
    ∃ pr o, prev = some pr ∧ getP pr (.att k) = some o ∧ strictEq W n o = true := by
  unfold isNew at h
  cases prev with
  | none => cases h
  | some pr =>
    dsimp only at h
    cases ho : getP pr (.att k) with
    | none => rw [ho] at h; cases h
    | some o => rw [ho] at h; exact ⟨pr, o, rfl, ho, by simpa using h⟩

theorem truthy_of_eq (hL : Laws W.O) {a b : PV V} (h : strictEq W a b = true) (ha : truthy W a = true) :
    truthy W b = true := by
  cases a <;> cases b
  · exact (hL.strict_truthy _ _ h).symm.trans ha
  · cases h
  · cases h
  · rfl

theorem steady_flush (hL : Laws W.O) {b : Bool} {b0 : Nat} {cs : List String} {p : Page V H} (h : Steady W b0 p)
    (h1 : (flush W b cs p).2 = none) (h2 : (flush W b cs p).1.phase = .shown) : Steady W b0 (flush W b cs p).1 := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := flush_parts (W := W) b cs p
  have hhost : ∀ (j : Nat) (g : Host Site), p.tmpl.hosts[j]? = some g → ∃ s, p.hosts[j]? = some s := by
    intro j g hg
    have := (List.getElem?_eq_some_iff.mp hg).1
    rw [← h.inv.len] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  refine ⟨inv_flush b cs h.inv, h2, keys_frame q1 q2 q3 h.keys, fun s hs ha => ?_, fun j g hg => ?_, fun j next k hn => ?_⟩
  · rw [q1] at hs
    rw [q2]
    have h3 := flush_vals h.keys.nodup h1 h2 s hs
    split at h3
    · obtain ⟨h', h'', he⟩ := h3
      have := evalSite_tag ha he
      split
      · rename_i hl; rwa [ite_eq_left hl] at this
      · rename_i hl
        rw [ite_eq_right hl] at this
        obtain ⟨v, h4, _⟩ := this
        exact ⟨v, h4⟩
    · rw [h3]; exact h.tag s hs ha
  · rw [q1] at hg
    obtain ⟨s, hs⟩ := hhost j g hg
    obtain ⟨next, hn, _⟩ := flush_view h.inv h1 h2 hs
    exact ⟨next, hn⟩
  · obtain ⟨g, hg, _⟩ := hostObjs_get hn.1
    rw [q1] at hg
    obtain ⟨s, hs⟩ := hhost j g hg
    obtain ⟨next', hn', _, _, hv⟩ := flush_view h.inv h1 h2 hs
    cases Option.some.inj (hn'.1.symm.trans hn.1)
    have ha : (flush W b cs p).1.att j k = p.att j k := by unfold Page.att; rw [q4]
    rw [ha]
    refine ⟨fun hg => congrArg Prod.fst ((hv k).1 hg), fun n h3 h4 => ?_⟩
    cases hi : isNew W s.obj k n with
    | true =>
      obtain ⟨evs, g', own, _, h6⟩ := (hv k).2.1 n h3 h4 hi
      refine ⟨_, congrArg Prod.fst h6, ?_⟩
      cases n
      · trivial
      · exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨pr, o, hpr, ho, he⟩ := isNew_false hi
      obtain ⟨prev, hprev⟩ := h.objs j g hg
      have : pr = prev := by
        have := hprev.2
        rw [hs] at this
        exact Option.some.inj (hpr.symm.trans this)
      subst this
      obtain ⟨c, hc, hf⟩ := (h.kids j pr k hprev).2 o ho (truthy_of_eq hL he h4)
      have hf' := sameForm_trans hf (sameForm_of_eq he)
      cases hw : wants W cs c with
      | false =>
        have := ((hv k).2.2 n h3 h4 hi).1 (fun d hd => by rw [hc] at hd; cases hd; exact hw)
        refine ⟨c, ?_, hf'⟩
        exact (congrArg Prod.fst this).trans hc
      | true =>
        obtain ⟨evs, g', own, _, h6⟩ := ((hv k).2.2 n h3 h4 hi).2 c hc hw
        exact ⟨_, congrArg Prod.fst h6, hf'⟩

/-! ## Operations of a steady page -/

theorem step_write {b : Bool} {m : Mode} {p : Page V H} {sets : List (String × V)} (h : p.phase = .shown) :
    step W b m p (.write sets) = flush W b (changed W.O m p.sc sets) { p with sc := assign p.sc sets } := by
  unfold step; dsimp only; rw [ite_eq_left h]

/-- After the elements have been removed no operation brings them back. -/
theorem steps_gone (b : Bool) (m : Mode) : ∀ (as : List (Act V)) (p : Page V H), p.phase ≠ .shown →
    (steps W b m p as).1.phase ≠ .shown
  | [], _, h => h
  | a :: as, p, h => by
    refine steps_gone b m as _ ?_
    show (step W b m p a).1.phase ≠ .shown
    have hr : ∀ l, (remove W l p).1.phase ≠ .shown := fun l => by rw [remove_phase]; simp
    cases a with
    | write sets => unfold step; dsimp only; rw [ite_eq_right h]; exact h
    | remove => exact hr b
    | unmount => exact hr false
    | swap T => unfold step; dsimp only; rw [ite_eq_right h]; exact h

/-- **Another component under a dynamic component tag** (attach.component.spread): without an exception, the
    old instance is destroyed (`component_destroy`), and the new one is mounted as the first one was: the
    theorems about `mountOn` apply to it. -/
theorem component_swap {b : Bool} {m : Mode} {p : Page V H} {T : Tmpl Js} (h : p.phase = .shown) (hp : Core p)
    (h2 : (step W b m p (.swap T)).1.phase = .shown) :
    (remove W b p).2 = none ∧ Core (remove W b p).1 ∧ (remove W b p).1.next = p.next ∧
      (remove W b p).1.nextHost = p.nextHost ∧ (remove W b p).1.sc = p.sc ∧
      step W b m p (.swap T) = mountOn W b (remove W b p).1 T := by
  have hf := frame_parts (remove_frame (W := W) b p)
  unfold step at h2 ⊢
  dsimp only at h2 ⊢
  rw [ite_eq_left h] at h2 ⊢
  split at h2
  · rename_i hc
    rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    exact ⟨hc.1, remove_closed core_closed b p hp, hf.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.1, rfl⟩
  · rw [remove_phase] at h2; cases h2

theorem steady_steps (hL : Laws W.O) (b : Bool) (m : Mode) {b0 : Nat} : ∀ (as : List (Act V)) (p : Page V H), Steady W b0 p →
    b0 ≤ p.next → (∀ e ∈ (steps W b m p as).2, e = none) → (steps W b m p as).1.phase = .shown → Steady W b0 (steps W b m p as).1
  | [], _, h, _, _, _ => h
  | a :: as, p, h, hb, h1, h2 => by
    have hn : (step W b m p a).2 = none := h1 _ List.mem_cons_self
    have hs : (step W b m p a).1.phase = .shown := by
      cases hd : decide ((step W b m p a).1.phase = .shown) with
      | true => exact of_decide_eq_true hd
      | false => exact absurd h2 (steps_gone b m as _ (of_decide_eq_false hd))
    refine steady_steps hL b m as _ ?_ (keys_step b m a ⟨h.keys, hb⟩).2 (fun e he => h1 e (List.mem_cons_of_mem _ he)) h2
    cases a with
    | write sets =>
      rw [step_write h.shown] at hn hs ⊢
      exact steady_flush hL (h.withScope _) hn hs
    | remove => rw [show (step W b m p .remove) = remove W b p from rfl, remove_phase] at hs; cases hs
    | unmount => rw [show (step W b m p .unmount) = remove W false p from rfl, remove_phase] at hs; cases hs
    | swap T =>
      obtain ⟨_, h4, h5, _, _, h8⟩ := component_swap h.shown h.inv.core hs
      rw [h8] at hn hs ⊢
      exact steady_mount h4 (by rw [h5]; exact hb) hn hs

/-- **The pages of `run` are steady**, as long as no operation throws and the elements are in the document. -/
theorem steady_run (hL : Laws W.O) (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    (h1 : ∀ e ∈ (run W b m T sc h k0 as).2, e = none) (h2 : (run W b m T sc h k0 as).1.phase = .shown) :
    Steady W k0 (run W b m T sc h k0 as).1 := by
  have hs : (mountOn W b (blank W sc h k0) T).1.phase = .shown := by
    cases hd : decide ((mountOn W b (blank W sc h k0) T).1.phase = .shown) with
    | true => exact of_decide_eq_true hd
    | false => exact absurd h2 (steps_gone b m as _ (of_decide_eq_false hd))
  exact steady_steps hL b m as _ (steady_mount (core_blank sc h k0) (Nat.le_refl _) (h1 _ List.mem_cons_self) hs)
    (keys_mount b (blank W sc h k0) T (Nat.le_refl _)).2 (fun e he => h1 e (List.mem_cons_of_mem _ he)) h2

/-! ## attach.component.spread -/

/-- The value of an attach tag in the merged object of an element that receives it. -/
theorem tag_value {b0 : Nat} {p : Page V H} (hW : OldKeys W b0) (hb : b0 ≤ p.base) {j : Nat} {g : Host Site} {next : Obj V}
    (hg : p.tmpl.hosts[j]? = some g) (hn : InObj W p j next) (n : Nat) :
    getP next (.att (p.base + n)) = if receives p.tmpl n g then some (p.vals n) else none := by
  obtain ⟨g', hg', rfl⟩ := hostObjs_get hn.1
  cases Option.some.inj (hg.symm.trans hg')
  exact getP_host n hW hb p.tmpl g

/-- **attach.component.spread, the mount**: on an element that receives the property of an attach tag, the value
    of the attachment expression is called once with the element, if it is truthy, as if the tag had been
    written on the element; `mountOn` is the mount of the page and of each new instance of a dynamic component
    (`component_swap`). -/
theorem component_spread {b : Bool} {b0 : Nat} {p : Page V H} {T : Tmpl Js} (hW : OldKeys W b0) (hp : Core p)
    (hb : b0 ≤ p.next) (h1 : (mountOn W b p T).2 = none) (h2 : (mountOn W b p T).1.phase = .shown) {j : Nat} {g : Host Site}
    {s : Site} (hg : (number T).1.hosts[j]? = some g) (hs : s ∈ (number T).1.sites) (ha : s.att = true)
    (hr : receives (number T).1 s.n g = true) :
    let q := (mountOn W b p T).1
    let x := q.att j (q.base + s.n)
    ∃ v, Value W q.sc s.e v ∧ Does W q.sc (W.el (q.hb + j)) v (q.logAt x) (pend none (q.logAt x)) := by
  intro q x
  have hq : Steady W b0 q := steady_mount hp hb h1 h2
  have ht : q.tmpl = (number T).1 := (mountOn_parts (W := W) b p T).1
  have hg' : q.tmpl.hosts[j]? = some g := by rw [ht]; exact hg
  obtain ⟨next, hn⟩ := hq.objs j g hg'
  have hv := tag_value hW hq.keys.new hg' hn s.n
  rw [ht, hr, ite_eq_left rfl] at hv
  have hk := key_mount hp h1 h2 hn (q.base + s.n)
  have hm := mount_vals h2 s (by rw [← ht] at hs; exact hs) ha
  have hk : match getP next (.att (q.base + s.n)) with
    | some (.js v) => Does W q.sc (W.el (q.hb + j)) v (q.logAt x) (pend none (q.logAt x))
    | some (.wrap _ e) => ∃ v h h', (W.O.evaluate (hostH q.sc) e : HM V H V) h = (.ok v, h') ∧
        Does W q.sc (W.el (q.hb + j)) v (q.logAt x) (pend none (q.logAt x))
    | none => q.logAt x = [] := hk
  have hm : if W.lazy s.e then q.vals s.n = .wrap (q.base + s.n) s.e
      else ∃ v, q.vals s.n = .js v ∧ Value W q.sc s.e v := hm
  rw [hv] at hk
  split at hm
  · rw [hm] at hk
    obtain ⟨v, h, h', h3, h4⟩ := hk
    exact ⟨v, ⟨h, h', h3⟩, h4⟩
  · obtain ⟨v, h3, h4⟩ := hm
    rw [h3] at hk
    exact ⟨v, h4, hk⟩

/-- The destruction adds only calls of returned functions, when the elements are not in the document. -/
theorem tearAll_log (live : Bool) : ∀ (xs : List (Nat × Nat)) (p : Page V H), p.phase = .gone →
    ∃ l, (tearAll W live xs p).1.log = p.log ++ l ∧ ∀ e ∈ l, e.live = false ∧ ∃ g, e.ev = .clean g W.O.null []
  | [], p, _ => ⟨[], by simp [tearAll], fun _ h => by cases h⟩
  | y :: xs, p, hp => by
    have h1 : ∃ l, (doCmd W p (.destroy y)).1.log = p.log ++ l ∧
        ∀ e ∈ l, e.live = false ∧ ∃ g, e.ev = .clean g W.O.null [] := by
      cases hk : p.kidAt y with
      | none => rw [destroy_none hk]; exact ⟨[], by simp, fun _ h => by cases h⟩
      | some c =>
        rw [destroy_some hk]
        refine ⟨_, rfl, fun e he => ?_⟩
        rw [callClean_evs] at he
        obtain ⟨ev, h3, rfl⟩ := List.mem_map.mp he
        refine ⟨by simp [hp], ?_⟩
        cases hc : c.clean with
        | none => rw [hc] at h3; cases h3
        | some g => rw [hc] at h3; exact ⟨g, List.mem_singleton.mp h3⟩
    obtain ⟨l, h2, h3⟩ := h1
    have hph : (doCmd W p (.destroy y)).1.phase = .gone := (doCmd_phase p _).trans hp
    have go : ∀ q : Page V H, q.log = (doCmd W p (.destroy y)).1.log → q.phase = .gone →
        ∃ l, (tearAll W live xs q).1.log = p.log ++ l ∧ ∀ e ∈ l, e.live = false ∧ ∃ g, e.ev = .clean g W.O.null [] := by
      intro q hq hqp
      obtain ⟨l', h4, h5⟩ := tearAll_log live xs q hqp
      refine ⟨l ++ l', by rw [h4, hq, h2, List.append_assoc], fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact h3 e he
      · exact h5 e he
    unfold tearAll
    dsimp only
    split
    · exact go _ rfl hph
    · split
      · exact go { (doCmd W p (.destroy y)).1 with handled := _ } rfl hph
      · exact ⟨l, h2, h3⟩
    · exact ⟨l, h2, h3⟩

/-- **attach.component.spread and attach.key, the destruction** of the elements (their removal by a block, the
    unmount, or a new value of the dynamic component): for each attachment, the function that its last call
    returned and that has not been called since is called once, without arguments, when the element is not in
    the document any more; nothing else happens. (`l`: there is an error boundary, which handles exceptions.) -/
theorem component_destroy {l : Bool} {p : Page V H} (hp : Inv p) (hs : p.phase ≠ .gone) (h1 : (remove W l p).2 = none) :
    (∀ x, (remove W l p).1.logAt x = p.logAt x ++ evClean W (pend none (p.logAt x)) ∧
      pend none ((remove W l p).1.logAt x) = none ∧ (remove W l p).1.kidAt x = none) ∧
    ∃ es, (remove W l p).1.log = p.log ++ es ∧ ∀ e ∈ es, e.live = false ∧ ∃ g, e.ev = .clean g W.O.null [] := by
  unfold remove at h1 ⊢
  rw [ite_eq_right hs] at h1 ⊢
  refine ⟨fun x => ?_, tearAll_log l _ _ rfl⟩
  have hv := tearAll_view (x := x) l _ { p with phase := .gone } h1
  have hl : pend none (p.logAt x) = (p.kidAt x).bind (·.clean) := hp.linked x
  have : (tearAll W l (p.kids.map (·.id)) { p with phase := .gone }).1.view x = tear W (p.view x) := by
    rw [hv]
    split
    · rfl
    · rename_i hm
      have : p.kidAt x = none := by
        cases hk : p.kidAt x with
        | none => rfl
        | some c =>
          obtain ⟨h3, h4⟩ := kidAt_some hk
          exact absurd (List.mem_map.mpr ⟨c, h3, h4⟩) hm
      show p.view x = tear W (p.view x)
      unfold tear Page.view
      rw [this]
      simp [evClean]
  have h3 : (tearAll W l (p.kids.map (·.id)) { p with phase := .gone }).1.logAt x =
      p.logAt x ++ evClean W (pend none (p.logAt x)) := by rw [hl]; exact congrArg Prod.snd this
  exact ⟨h3, by rw [h3, pend_append, pend_evClean], congrArg Prod.fst this⟩

/-! ## attach.component.update -/

/-- **attach.component.update**: when an assignment changes a signal that the attachment expression reads, the
    expression has a value `v`, and on an element that receives the property, the previous attachment is cleaned
    up, and then `v` is applied to the same element: it is called once if it is truthy, and nothing is applied
    if it is falsy. If the property holds the value itself, this is said for a value that is not strictly equal
    to the previous one; the other case is implementation-defined (Annex E). -/
theorem component_update (hL : Laws W.O) {b : Bool} {m : Mode} {b0 : Nat} {p : Page V H} {sets : List (String × V)}
    (hW : OldKeys W b0) (hp : Steady W b0 p) (h1 : (step W b m p (.write sets)).2 = none)
    (h2 : (step W b m p (.write sets)).1.phase = .shown) {j : Nat} {g : Host Site} {s : Site}
    (hg : p.tmpl.hosts[j]? = some g) (hs : s ∈ p.tmpl.sites) (ha : s.att = true) (hr : receives p.tmpl s.n g = true)
    (hst : stale W (changed W.O m p.sc sets) s = true) :
    let q := (step W b m p (.write sets)).1
    let x := p.att j (p.base + s.n)
    ∃ v, Value W q.sc s.e v ∧ ((W.lazy s.e = true ∨ ∃ o, p.vals s.n = .js o ∧ W.O.isStrictlyEqual v o = false) →
      ∃ evs, Does W q.sc (W.el (p.hb + j)) v evs (pend none (q.logAt x)) ∧
        q.logAt x = p.logAt x ++ evClean W (pend none (p.logAt x)) ++ evs) := by
  intro q x
  have hqe : q = (flush W b (changed W.O m p.sc sets) { p with sc := assign p.sc sets }).1 := by
    show (step W b m p (.write sets)).1 = _
    rw [step_write hp.shown]
  rw [step_write hp.shown] at h1 h2
  generalize hcs : changed W.O m p.sc sets = cs at *
  have hp' := hp.withScope (assign p.sc sets)
  generalize hpe : ({ p with sc := assign p.sc sets } : Page V H) = p' at *
  have e1 : p.tmpl = p'.tmpl := by rw [← hpe]
  have e2 : p.base = p'.base := by rw [← hpe]
  have e3 : p.vals = p'.vals := by rw [← hpe]
  have e4 : p.hb = p'.hb := by rw [← hpe]
  have e5 : ∀ y, p.logAt y = p'.logAt y := by rw [← hpe]; exact fun _ => rfl
  have ex : x = p'.att j (p'.base + s.n) := by show p.att j (p.base + s.n) = _; unfold Page.att; rw [e4, e2]
  rw [e1] at hg hs hr
  rw [e3, e4, e5, ex]
  have hq' := steady_flush hL hp' h1 h2
  obtain ⟨q1, q2, _, q4, q5⟩ := flush_parts (W := W) b cs p'
  rw [← hqe] at hq' q1 q2 q4 q5 h2
  have hhost : ∃ t, p'.hosts[j]? = some t := by
    have := (List.getElem?_eq_some_iff.mp hg).1
    rw [← hp'.inv.len] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨t, ht⟩ := hhost
  obtain ⟨prev, hprev⟩ := hp'.objs j g hg
  have hto : t.obj = some prev := by have := hprev.2; rw [ht] at this; exact this
  obtain ⟨next, hn, _, _, hv⟩ := flush_view hp'.inv h1 (by rw [← hqe]; exact h2) ht
  rw [← hqe] at hn hv
  have hnv := tag_value hW hq'.keys.new (by rw [q1]; exact hg) hn s.n
  rw [q1, hr, ite_eq_left rfl, q2] at hnv
  have hpv := tag_value hW hp'.keys.new hg hprev s.n
  rw [hr, ite_eq_left rfl] at hpv
  have hval := flush_vals hp'.keys.nodup h1 (by rw [← hqe]; exact h2) s hs
  rw [ite_eq_left hst, ← hqe] at hval
  obtain ⟨h3, h4, he⟩ := hval
  have hval := evalSite_tag ha he
  have hlk : pend none (q.logAt (p'.att j (p'.base + s.n))) = (q.kidAt (p'.att j (p'.base + s.n))).bind (·.clean) :=
    hq'.inv.linked _
  cases hl : W.lazy s.e with
  | true =>
    have hold := hp'.tag s hs ha
    rw [hl, ite_eq_left rfl] at hval hold
    rw [hval] at hnv
    rw [hold] at hpv
    have hi : isNew W t.obj (p'.base + s.n) (.wrap (p'.base + s.n) s.e) = false := by
      unfold isNew; rw [hto]; dsimp only; rw [hpv]; simp [strictEq]
    obtain ⟨c, hc, hf⟩ := (hp'.kids j prev _ hprev).2 _ hpv rfl
    have hfn : c.fn = .wrap (p'.base + s.n) s.e := by
      cases hcf : c.fn with
      | js v => rw [hcf] at hf; cases hf
      | wrap a e => rw [hcf] at hf; rw [hf.1, hf.2]
    have hw : wants W cs c = true := by
      unfold wants
      rw [hfn, List.any_append]
      have : (fnDeps W (.wrap (p'.base + s.n) s.e)).any cs.contains = true := hst
      rw [this]; simp
    obtain ⟨evs, g', own, h6, h7⟩ := ((hv _).2.2 _ hnv rfl hi).2 c hc hw
    rw [hfn] at h6
    obtain ⟨v, h', h'', h8, h9⟩ := h6
    refine ⟨v, ⟨h', h'', by rw [q5]; exact h8⟩, fun _ => ⟨evs, ?_, congrArg Prod.snd h7⟩⟩
    have hk : q.kidAt (p'.att j (p'.base + s.n)) = some _ := congrArg Prod.fst h7
    rw [hlk, hk, q5]
    exact h9
  | false =>
    rw [hl, ite_eq_right (by simp)] at hval
    obtain ⟨v, hv1, hv2⟩ := hval
    rw [hv1] at hnv
    refine ⟨v, by rw [q5]; exact hv2, fun ho => ?_⟩
    have ho := ho.resolve_left (by simp)
    obtain ⟨o, ho1, ho2⟩ := ho
    unfold Does
    by_cases htr : W.O.toBoolean v = true
    · have hi : isNew W t.obj (p'.base + s.n) (.js v) = true := by
        unfold isNew; rw [hto]; dsimp only; rw [hpv, ho1]
        show (!W.O.isStrictlyEqual v o) = true
        rw [ho2]; rfl
      obtain ⟨evs, g', own, h6, h7⟩ := (hv _).2.1 _ hnv htr hi
      have hk : q.kidAt (p'.att j (p'.base + s.n)) = some _ := congrArg Prod.fst h7
      refine ⟨evs, ?_, congrArg Prod.snd h7⟩
      rw [ite_eq_left htr, hlk, hk, q5]
      exact h6
    · have hgn : gone W next (p'.base + s.n) = true := by
        unfold gone; rw [hnv]
        show (!(W.O.toBoolean v)) = true
        simpa using htr
      have h7 := (hv _).1 hgn
      have hk : q.kidAt (p'.att j (p'.base + s.n)) = none := congrArg Prod.fst h7
      refine ⟨[], ?_, ?_⟩
      · rw [ite_eq_right htr, hlk, hk]; exact ⟨rfl, rfl⟩
      · have hl' : pend none (p'.logAt (p'.att j (p'.base + s.n))) = _ := hp'.inv.linked _
        rw [List.append_nil, hl']
        exact congrArg Prod.snd h7

/-! ## attach.component.stable -/

/-- The value of an attach tag whose expression reads none of the changed signals is not a new one. -/
theorem stable_view (hL : Laws W.O) (hrefl : ∀ v, W.O.toBoolean v = true → W.O.isStrictlyEqual v v = true) {b : Bool} {b0 : Nat}
    {cs : List String} {p : Page V H} (hW : OldKeys W b0) (hp : Steady W b0 p) (h1 : (flush W b cs p).2 = none)
    (h2 : (flush W b cs p).1.phase = .shown) {j : Nat} {g : Host Site} {s : Site} (hg : p.tmpl.hosts[j]? = some g)
    (hs : s ∈ p.tmpl.sites) (ha : s.att = true) (hr : receives p.tmpl s.n g = true) (hst : stale W cs s = false)
    (hown : ∀ c, p.kidAt (p.att j (p.base + s.n)) = some c → ∀ n ∈ c.own, n ∉ cs) :
    (flush W b cs p).1.view (p.att j (p.base + s.n)) = p.view (p.att j (p.base + s.n)) := by
  have hq' := steady_flush hL hp h1 h2
  obtain ⟨q1, q2, _, q4, q5⟩ := flush_parts (W := W) b cs p
  have hhost : ∃ t, p.hosts[j]? = some t := by
    have := (List.getElem?_eq_some_iff.mp hg).1
    rw [← hp.inv.len] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨t, ht⟩ := hhost
  obtain ⟨prev, hprev⟩ := hp.objs j g hg
  have hto : t.obj = some prev := by have := hprev.2; rw [ht] at this; exact this
  obtain ⟨next, hn, _, _, hv⟩ := flush_view hp.inv h1 h2 ht
  have hnv := tag_value hW hq'.keys.new (by rw [q1]; exact hg) hn s.n
  rw [q1, hr, ite_eq_left rfl, q2] at hnv
  have hpv := tag_value hW hp.keys.new hg hprev s.n
  rw [hr, ite_eq_left rfl] at hpv
  have hval := flush_vals hp.keys.nodup h1 h2 s hs
  rw [hst, ite_eq_right (by simp)] at hval
  rw [hval] at hnv
  cases htr : truthy W (p.vals s.n) with
  | true =>
    have hi : isNew W t.obj (p.base + s.n) (p.vals s.n) = false := by
      unfold isNew; rw [hto]; dsimp only; rw [hpv]
      show (!strictEq W _ _) = false
      cases hvs : p.vals s.n with
      | js v => rw [hvs] at htr; simp [strictEq, hrefl v htr]
      | wrap a e => simp [strictEq]
    refine ((hv _).2.2 _ hnv htr hi).1 fun c hc => ?_
    obtain ⟨c', hc', hf⟩ := (hp.kids j prev _ hprev).2 _ hpv htr
    rw [hc] at hc'
    cases hc'
    have hd : (fnDeps W c.fn).any cs.contains = false := by
      have ht := hp.tag s hs ha
      cases hcf : c.fn with
      | js v => rfl
      | wrap a e =>
        rw [hcf] at hf
        split at ht
        · rw [ht] at hf; rw [hf.2]; exact hst
        · obtain ⟨v, ht⟩ := ht; rw [ht] at hf; cases hf
    have ho : c.own.any cs.contains = false := by
      rw [List.any_eq_false]
      intro n hn; simpa using hown c hc n hn
    unfold wants
    rw [List.any_append, hd, ho, hp.inv.due hp.shown c (kidAt_some hc).1]; rfl
  | false =>
    have hgn : gone W next (p.base + s.n) = true := by unfold gone; rw [hnv]; simp [htr]
    have hgp : gone W prev (p.base + s.n) = true := by unfold gone; rw [hpv]; simp [htr]
    have hk := (hp.kids j prev _ hprev).1 hgp
    rw [(hv _).1 hgn]
    unfold tear Page.view
    rw [hk]; simp [evClean]

/-- **attach.component.stable**: when an assignment changes signals of the page (props of the component, and
    any others) and none that the attachment expression of the tag reads, nor one that the attachment itself
    read (attach.tracking), the attachment on an element that receives the property is neither cleaned up nor
    called: its events and its effect are the same. -/
theorem component_stable (hL : Laws W.O) (hrefl : ∀ v, W.O.toBoolean v = true → W.O.isStrictlyEqual v v = true) {b : Bool}
    {m : Mode} {b0 : Nat} {p : Page V H} {sets : List (String × V)} (hW : OldKeys W b0) (hp : Steady W b0 p)
    (h1 : (step W b m p (.write sets)).2 = none) (h2 : (step W b m p (.write sets)).1.phase = .shown) {j : Nat}
    {g : Host Site} {s : Site} (hg : p.tmpl.hosts[j]? = some g) (hs : s ∈ p.tmpl.sites) (ha : s.att = true)
    (hr : receives p.tmpl s.n g = true) (hst : stale W (changed W.O m p.sc sets) s = false)
    (hown : ∀ c, p.kidAt (p.att j (p.base + s.n)) = some c → ∀ n ∈ c.own, n ∉ changed W.O m p.sc sets) :
    (step W b m p (.write sets)).1.view (p.att j (p.base + s.n)) = p.view (p.att j (p.base + s.n)) := by
  rw [step_write hp.shown] at h1 h2 ⊢
  exact stable_view hL hrefl hW (hp.withScope _) h1 h2 hg hs ha hr hst hown

theorem changed_sub (O : JsOracle V H) (m : Mode) (sc : Scope V) (sets : List (String × V)) :
    ∀ n ∈ changed O m sc sets, n ∈ sets.map (·.1) := by
  intro n hn
  unfold changed at hn
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hn
  refine List.mem_map.mpr ⟨q, hq, ?_⟩
  split at he
  · split at he
    · exact Option.some.inj he
    · cases he
  · cases he

/-- **attach.component.stable, any number of changes**: after any sequence of assignments to other variables
    than those that the expression of the tag refers to and that the attachment read, the attachment has not
    been cleaned up nor called again. -/
theorem component_stable_many (hL : Laws W.O) (hrefl : ∀ v, W.O.toBoolean v = true → W.O.isStrictlyEqual v v = true)
    {b : Bool} {m : Mode} {b0 : Nat} (hW : OldKeys W b0) {j : Nat} {g : Host Site} {s : Site} (ha : s.att = true) :
    ∀ (ss : List (List (String × V))) (p : Page V H), Steady W b0 p → b0 ≤ p.next → p.tmpl.hosts[j]? = some g →
      s ∈ p.tmpl.sites → receives p.tmpl s.n g = true →
      (∀ sets ∈ ss, ∀ q ∈ sets, q.1 ∉ W.D.expr s.e) →
      (∀ c, p.kidAt (p.att j (p.base + s.n)) = some c → ∀ sets ∈ ss, ∀ q ∈ sets, q.1 ∉ c.own) →
      (∀ e ∈ (steps W b m p (ss.map .write)).2, e = none) → (steps W b m p (ss.map .write)).1.phase = .shown →
      (steps W b m p (ss.map .write)).1.view (p.att j (p.base + s.n)) = p.view (p.att j (p.base + s.n))
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | sets :: ss, p, hp, hb, hg, hs, hr, h1, h2, h3, h4 => by
    have hn : (step W b m p (.write sets)).2 = none := h3 _ List.mem_cons_self
    have hsh : (step W b m p (.write sets)).1.phase = .shown := by
      cases hd : decide ((step W b m p (.write sets)).1.phase = .shown) with
      | true => exact of_decide_eq_true hd
      | false => exact absurd h4 (steps_gone b m (ss.map .write) (step W b m p (.write sets)).1 (of_decide_eq_false hd))
    have hst : stale W (changed W.O m p.sc sets) s = false := by
      unfold stale
      rw [List.any_eq_false]
      intro n hn' hc
      have := changed_sub W.O m p.sc sets n (by simpa using hc)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp this
      exact h1 sets List.mem_cons_self q hq hn'
    have hv := component_stable hL hrefl hW hp hn hsh hg hs ha hr hst (fun c hc n hn' hc' => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (changed_sub W.O m p.sc sets n hc')
      exact h2 c hc sets List.mem_cons_self q hq hn')
    have hf := flush_parts (W := W) b (changed W.O m p.sc sets) { p with sc := assign p.sc sets }
    have hq : Steady W b0 (step W b m p (.write sets)).1 := by
      rw [step_write hp.shown] at hn hsh ⊢
      exact steady_flush hL (hp.withScope _) hn hsh
    rw [← step_write (W := W) (b := b) (m := m) (sets := sets) hp.shown] at hf
    have e1 : (step W b m p (.write sets)).1.tmpl = p.tmpl := hf.1
    have e2 : (step W b m p (.write sets)).1.base = p.base := hf.2.1
    have e3 : (step W b m p (.write sets)).1.next = p.next := hf.2.2.1
    have ex : (step W b m p (.write sets)).1.att j ((step W b m p (.write sets)).1.base + s.n) = p.att j (p.base + s.n) := by
      unfold Page.att
      rw [e2, show (step W b m p (.write sets)).1.hb = p.hb from hf.2.2.2.1]
    have ih := component_stable_many hL hrefl hW ha ss _ hq (by rw [e3]; exact hb) (by rw [e1]; exact hg) (by rw [e1]; exact hs)
      (by rw [e1]; exact hr) (fun l hl => h1 l (List.mem_cons_of_mem _ hl)) (by
        rw [ex]
        intro c hc l hl
        have : p.kidAt (p.att j (p.base + s.n)) = some c := (congrArg Prod.fst hv).symm.trans hc
        exact h2 c this l (List.mem_cons_of_mem _ hl)) (fun e he => h3 e (List.mem_cons_of_mem _ he)) h4
    rw [ex] at ih
    exact ih.trans hv

/-- What an `apply` of the `block` effects applies: a value of the merged object under an attachment key that is
    a new one. -/
theorem blockPass_apply {p : Page V H} {x : Nat × Nat} {n : PV V} (h : .apply x n ∈ blockPass W p) :
    ∃ j t next, p.hosts[j]? = some t ∧ (hostObjs W p.vals p.base p.tmpl)[j]? = some next ∧ x = p.att j x.2 ∧
      getP next (.att x.2) = some n ∧ isNew W t.obj x.2 n = true := by
  unfold blockPass at h
  obtain ⟨⟨⟨t, next⟩, j⟩, hq, hc⟩ := List.mem_flatMap.mp h
  have hz := List.mem_zipIdx_iff_getElem?.mp hq
  rw [List.getElem?_zip_eq_some] at hz
  unfold planHost planAtt at hc
  rcases List.mem_cons.mp hc with hc | hc
  · cases hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, hc⟩ := List.mem_map.mp hc; cases hc
    · obtain ⟨⟨q, n'⟩, hm, hc⟩ := List.mem_flatMap.mp hc
      unfold planProp at hc
      split at hc
      · rename_i k hk
        dsimp only at hk
        subst hk
        split at hc
        · rename_i hi
          cases List.mem_singleton.mp hc
          refine ⟨j, t, next, hz.1, hz.2, rfl, ?_, hi⟩
          have hkd : Keyed next := by
            obtain ⟨g, _, rfl⟩ := hostObjs_get hz.2
            exact keyed_host _ _ _
          exact Integ.getP_of_mem _ hkd hm
        · cases hc
      · cases hc

/-- Two expressions with the same number are the same one. -/
theorem site_inj : ∀ {l : List Site}, (l.map (·.n)).Nodup → ∀ {s t : Site}, s ∈ l → t ∈ l → s.n = t.n → s = t
  | [], _, _, _, h, _, _ => by cases h
  | a :: l, hnd, s, t, hs, ht, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hs with h1 | h1 <;> rcases List.mem_cons.mp ht with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd (List.mem_map.mpr ⟨t, h2, by rw [← he, h1]⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨s, h1, by rw [he, h2]⟩) hnd.1
    · exact site_inj hnd.2 h1 h2 he

/-- **attach.component.stable, with exceptions**: also when something in the flush throws, the attachment is not
    called again, and it is cleaned up only with its element, when the error boundary destroys it. -/
theorem component_stable_throws (hL : Laws W.O) (hrefl : ∀ v, W.O.toBoolean v = true → W.O.isStrictlyEqual v v = true)
    {b : Bool} {m : Mode} {b0 : Nat} {p : Page V H} {sets : List (String × V)} (hW : OldKeys W b0) (hp : Steady W b0 p)
    {j : Nat} {g : Host Site} {s : Site} (hg : p.tmpl.hosts[j]? = some g) (hs : s ∈ p.tmpl.sites) (ha : s.att = true)
    (hr : receives p.tmpl s.n g = true) (hst : stale W (changed W.O m p.sc sets) s = false)
    (hown : ∀ c, p.kidAt (p.att j (p.base + s.n)) = some c → ∀ n ∈ c.own, n ∉ changed W.O m p.sc sets) :
    let q := (step W b m p (.write sets)).1
    let x := p.att j (p.base + s.n)
    q.view x = p.view x ∨
      (q.phase = .gone ∧ q.kidAt x = none ∧ q.logAt x = p.logAt x ++ evClean W (pend none (p.logAt x))) ∨
      ((step W b m p (.write sets)).2 ≠ none ∧ q.kidAt x = none ∧
        q.logAt x = p.logAt x ++ evClean W (pend none (p.logAt x))) := by
  intro q x
  have hl : pend none (p.logAt x) = (p.kidAt x).bind (·.clean) := hp.inv.linked x
  suffices hP : q.view x = p.view x ∨ q.view x = tear W (p.view x) by
    rcases hP with h | h
    · exact .inl h
    · have h3 : q.kidAt x = none := congrArg Prod.fst h
      have h4 : q.logAt x = p.logAt x ++ evClean W (pend none (p.logAt x)) := by rw [hl]; exact congrArg Prod.snd h
      cases he : (step W b m p (.write sets)).2 with
      | some e => exact .inr (.inr ⟨by simp, h3, h4⟩)
      | none =>
        cases hph : q.phase with
        | gone => exact .inr (.inl ⟨rfl, h3, h4⟩)
        | shown => exact .inl (component_stable hL hrefl hW hp he hph hg hs ha hr hst hown)
        | built =>
          exfalso
          have h5 : q.phase = .shown ∨ q.phase = .gone := by
            show (step W b m p (.write sets)).1.phase = .shown ∨ (step W b m p (.write sets)).1.phase = .gone
            rw [step_write hp.shown]
            have hfl : ∀ (r : Page V H) (e : Err V), r.phase = .shown ∨ r.phase = .gone →
                (fail W b r e).1.phase = .shown ∨ (fail W b r e).1.phase = .gone := by
              intro r e hr
              unfold fail
              split
              · split
                · exact .inr (remove_phase _ _)
                · exact hr
              · exact hr
            have hex : ∀ (cs : List (Cmd V)) (r : Page V H), r.phase = .shown ∨ r.phase = .gone →
                (exec W b cs r).1.phase = .shown ∨ (exec W b cs r).1.phase = .gone := by
              intro cs
              induction cs with
              | nil => exact fun _ h => h
              | cons c cs ih =>
                intro r hr
                have hr' : (doCmd W r c).1.phase = .shown ∨ (doCmd W r c).1.phase = .gone := by rw [doCmd_phase]; exact hr
                unfold exec
                dsimp only
                split
                · exact ih _ hr'
                · exact hfl _ _ hr'
            have hrf : ∀ (sel : Site → Bool) (r : Page V H), r.phase = .shown ∨ r.phase = .gone →
                (refresh W b sel r).1.phase = .shown ∨ (refresh W b sel r).1.phase = .gone := by
              intro sel r hr
              unfold refresh
              dsimp only
              split
              · exact hfl _ _ hr
              · exact hex _ _ hr
            have := hrf (stale W (changed W.O m p.sc sets)) { p with sc := assign p.sc sets } (.inl hp.shown)
            unfold flush
            dsimp only
            split
            · exact hex _ _ this
            · exact this
          rcases h5 with h5 | h5 <;> rw [hph] at h5 <;> cases h5
  have hk : Kept W x (fun t => t = p.view x ∨ t = tear W (p.view x)) := by
    refine ⟨fun t ht => .inr ?_, fun t ht => ?_⟩
    · rcases ht with rfl | rfl
      · rfl
      · simp [tear, evClean]
    · rcases ht with rfl | rfl
      · left
        refine Prod.ext ?_ rfl
        show (p.kidAt x).map _ = p.kidAt x
        cases hc : p.kidAt x with
        | none => rfl
        | some c =>
          have := hp.inv.due hp.shown c (kidAt_some hc).1
          show some ({ c with due := false } : Kid V) = some c
          rw [← this]
      · exact .inr rfl
  show (step W b m p (.write sets)).1.view x = _ ∨ (step W b m p (.write sets)).1.view x = _
  rw [step_write hp.shown]
  generalize hcs : changed W.O m p.sc sets = cs at *
  -- the values
  obtain ⟨prev, hprev⟩ := hp.objs j g hg
  have hpv := tag_value hW hp.keys.new hg hprev s.n
  rw [hr, ite_eq_left rfl] at hpv
  have hvals : ∀ (ss : List Site) (vals : Nat → PV V) (h : H), (∀ t ∈ ss, t ∈ p.tmpl.sites) →
      (evalSites W (assign p.sc sets) p.base (stale W cs) ss vals h).1 s.n = vals s.n := by
    intro ss
    induction ss with
    | nil => exact fun _ _ _ => rfl
    | cons t ss ih =>
      intro vals h hin
      have hin' := fun t ht => hin t (List.mem_cons_of_mem _ ht)
      unfold evalSites
      split
      · rename_i hts
        split
        · rw [ih _ _ hin', ite_eq_right]
          intro hne
          have : s = t := site_inj hp.keys.nodup hs (hin t List.mem_cons_self) hne
          rw [this, hts] at hst; cases hst
        · rfl
      · exact ih _ _ hin'
  have h1 : (refresh W b (stale W cs) { p with sc := assign p.sc sets }).1.view x = p.view x ∨
      (refresh W b (stale W cs) { p with sc := assign p.sc sets }).1.view x = tear W (p.view x) := by
    unfold refresh
    dsimp only
    split
    · exact fail_kept hk b (evaled W (stale W cs) { p with sc := assign p.sc sets }) _ (.inl rfl)
    · refine exec_kept hk b _ (evaled W (stale W cs) { p with sc := assign p.sc sets }) (fun c hc r hr' => ?_) (.inl rfl)
      cases hab : c.about x with
      | false => rw [doCmd_other r c hab]; exact hr'
      | true =>
        cases c with
        | merge i o => cases hab
        | run y => have := (blockPass_mem hc).1; cases this
        | destroy y => exact destroy_kept hk r y hr'
        | apply y n =>
          have hy : x = y := by simpa [Cmd.about] using hab
          subst hy
          obtain ⟨j', t, next, ht, hn, hx, hgn, hnew⟩ := blockPass_apply hc
          have hj' : j = j' := by
            have := congrArg Prod.fst hx
            have : p.hb + j = p.hb + j' := this
            omega
          subst hj'
          have hto : t.obj = some prev := by
            have := hprev.2
            have ht' : p.hosts[j]? = some t := ht
            rw [ht'] at this; exact this
          obtain ⟨g', hg', hne⟩ := hostObjs_get hn
          cases Option.some.inj (hg.symm.trans hg')
          have hnv := getP_host (W := W) (vals := (evalSites W (assign p.sc sets) p.base (stale W cs) p.tmpl.sites p.vals p.heap).1)
            s.n hW hp.keys.new p.tmpl g
          have hnv : getP next (.att (p.base + s.n)) = if receives p.tmpl s.n g then
              some ((evalSites W (assign p.sc sets) p.base (stale W cs) p.tmpl.sites p.vals p.heap).1 s.n) else none := by
            rw [hne]; exact hnv
          rw [hr, ite_eq_left rfl, hvals _ _ _ (fun _ h => h)] at hnv
          have hn' : n = p.vals s.n := Option.some.inj (hgn.symm.trans hnv)
          have hf : truthy W n = false := by
            cases htr : truthy W n with
            | false => rfl
            | true =>
              exfalso
              unfold isNew at hnew
              rw [hto] at hnew
              dsimp only at hnew
              have hpv' : getP prev (.att x.2) = some (p.vals s.n) := hpv
              rw [hpv', ← hn'] at hnew
              cases n with
              | js v =>
                have : W.O.isStrictlyEqual v v = true := hrefl v htr
                simp [strictEq, this] at hnew
              | wrap a e => simp [strictEq] at hnew
          rw [apply_view, ite_eq_left rfl, hf, Bool.and_false]
          exact hk.tear _ hr'
  unfold flush
  dsimp only
  split
  · refine exec_kept hk b _ _ (fun c hc r hr' => ?_) h1
    cases hab : c.about x with
    | false => rw [doCmd_other r c hab]; exact hr'
    | true =>
      exfalso
      unfold userPass at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have hdx : x = d.id := by simpa [Cmd.about] using hab
      obtain ⟨hdm, hdw⟩ := List.mem_filter.mp hd
      have hcore := refresh_core (W := W) (b := b) (sel := stale W cs) (p := { p with sc := assign p.sc sets })
        (hp.withScope (assign p.sc sets)).inv.core hp.inv.hosts
      have hkd := kidAt_of_mem hcore.listed.1 hdm
      rw [← hdx] at hkd
      rcases h1 with h1 | h1
      · have hc : p.kidAt x = some d := (congrArg Prod.fst h1).symm.trans hkd
        have htr : truthy W (p.vals s.n) = true := by
          cases htr : truthy W (p.vals s.n) with
          | true => rfl
          | false =>
            have := (hp.kids j prev _ hprev).1 (by unfold gone; rw [hpv]; simp [htr])
            rw [show p.kidAt x = none from this] at hc; cases hc
        obtain ⟨c', hc', hf⟩ := (hp.kids j prev _ hprev).2 _ hpv htr
        cases Option.some.inj (hc'.symm.trans hc)
        have hd1 : (fnDeps W d.fn).any cs.contains = false := by
          have ht := hp.tag s hs ha
          cases hcf : d.fn with
          | js v => rfl
          | wrap a e =>
            rw [hcf] at hf
            split at ht
            · rw [ht] at hf; rw [hf.2]; exact hst
            · obtain ⟨v, ht⟩ := ht; rw [ht] at hf; cases hf
        have ho : d.own.any cs.contains = false := by
          rw [List.any_eq_false]
          intro n hn; simpa using hown d hc n hn
        unfold wants at hdw
        rw [List.any_append, hd1, ho, hp.inv.due hp.shown d (kidAt_some hc).1] at hdw
        cases hdw
      · have := congrArg Prod.fst h1
        rw [show (refresh W b (stale W cs) { p with sc := assign p.sc sets }).1.kidAt x = none from this] at hkd
        cases hkd
  · exact h1

/-! ## attach.component.unused -/

/-- No element of the page that does not receive an attach tag has an effect or an event of it. -/
def Unused (p : Page V H) : Prop := ∀ j g n, p.tmpl.hosts[j]? = some g → receives p.tmpl n g = false →
  p.view (p.att j (p.base + n)) = (none, [])

theorem userPass_empty {b : Bool} {cs : List String} {p : Page V H} {x : Nat × Nat} (h : p.view x = (none, [])) :
    (exec W b (userPass W cs p) p).1.view x = (none, []) := by
  refine exec_kept (empty_kept x) b _ _ (fun c hc r hr => ?_) h
  unfold userPass at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  rw [run_view]
  split
  · rename_i hx
    rw [← hx, show r.kidAt x = none from congrArg Prod.fst hr]
    exact hr
  · exact hr

theorem refresh_empty {b0 : Nat} (hW : OldKeys W b0) {b : Bool} {sel : Site → Bool} {p : Page V H} (hb : b0 ≤ p.base)
    {j n : Nat} {g : Host Site} (hg : p.tmpl.hosts[j]? = some g) (hr : receives p.tmpl n g = false)
    (h : p.view (p.att j (p.base + n)) = (none, [])) : (refresh W b sel p).1.view (p.att j (p.base + n)) = (none, []) := by
  unfold refresh
  dsimp only
  split
  · exact fail_kept (empty_kept _) b (evaled W sel p) _ h
  · refine exec_kept (empty_kept _) b _ (evaled W sel p) (fun c hc r hr' => ?_) h
    cases c with
    | merge i o => exact hr'
    | destroy y => exact destroy_kept (empty_kept _) r y hr'
    | run y => have := (blockPass_mem hc).1; cases this
    | apply y u =>
      rw [apply_view]
      split
      · rename_i hx
        exfalso
        obtain ⟨j', t, next, _, hn, hy, hgn, _⟩ := blockPass_apply hc
        rw [← hx] at hy hgn
        have hj' : j = j' := by
          have : p.hb + j = p.hb + j' := congrArg Prod.fst hy
          omega
        subst hj'
        obtain ⟨g', hg', hne⟩ := hostObjs_get hn
        cases Option.some.inj (hg.symm.trans hg')
        have hnv := getP_host (W := W) (vals := (evaled W sel p).vals) n hW hb p.tmpl g
        rw [hr] at hnv
        rw [hne] at hgn
        cases hgn.symm.trans hnv
      · exact hr'

theorem unused_flush {b0 : Nat} (hW : OldKeys W b0) (b : Bool) (cs : List String) {p : Page V H} (hb : b0 ≤ p.base)
    (h : Unused p) : Unused (flush W b cs p).1 := by
  obtain ⟨q1, q2, _, q4, _⟩ := flush_parts (W := W) b cs p
  intro j g n hg hr
  rw [q1] at hg hr
  have ha : (flush W b cs p).1.att j ((flush W b cs p).1.base + n) = p.att j (p.base + n) := by
    unfold Page.att; rw [q4, q2]
  rw [ha]
  have h1 := refresh_empty (b := b) (sel := stale W cs) hW hb hg hr (h j g n hg hr)
  unfold flush
  dsimp only
  split
  · exact userPass_empty h1
  · exact h1

theorem unused_mount {b0 : Nat} (hW : OldKeys W b0) (b : Bool) {p : Page V H} (T : Tmpl Js) (hp : Core p) (hb : b0 ≤ p.next) :
    Unused (mountOn W b p T).1 := by
  obtain ⟨q1, q2, _, q4, _⟩ := mountOn_parts (W := W) b p T
  intro j g n hg hr
  rw [q1] at hg hr
  have ha : (mountOn W b p T).1.att j ((mountOn W b p T).1.base + n) = (p.enter W T).att j ((p.enter W T).base + n) := by
    show ((mountOn W b p T).1.hb + j, (mountOn W b p T).1.base + n) = _
    rw [q4, q2]; rfl
  rw [ha]
  have h1 := refresh_empty (b := b) (sel := fun _ => true) (p := p.enter W T) hW hb (j := j) (n := n) (g := g) hg hr
    (hp.bound _ (Nat.le_add_right _ _))
  unfold mountOn
  dsimp only
  split
  · exact userPass_empty (p := { (refresh W b (fun _ => true) (p.enter W T)).1 with phase := .shown }) h1
  · exact h1

theorem unused_remove (b : Bool) {p : Page V H} (h : Unused p) : Unused (remove W b p).1 := by
  have hf := frame_parts (remove_frame (W := W) b p)
  intro j g n hg hr
  rw [hf.2.1] at hg hr
  have ha : (remove W b p).1.att j ((remove W b p).1.base + n) = p.att j (p.base + n) := by
    unfold Page.att; rw [hf.2.2.2.1, hf.2.2.2.2.2.1]
  rw [ha]
  exact remove_kept (empty_kept _) b p (h j g n hg hr)

/-- **attach.component.unused**: on every page of `run`, also after exceptions, an element without a spread of a
    view of the props that has the property of an attach tag has no event of its attachment: it is never called.
    An element of a component that does not spread the property is such an element. -/
theorem component_unused (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V))
    (hW : OldKeys W k0) {j n : Nat} {g : Host Site} (hg : (run W b m T sc h k0 as).1.tmpl.hosts[j]? = some g)
    (hr : receives (run W b m T sc h k0 as).1.tmpl n g = false) :
    let p := (run W b m T sc h k0 as).1
    p.logAt (p.att j (p.base + n)) = [] := by
  intro p
  suffices ∀ (as : List (Act V)) (p : Page V H), Inv p → Keys k0 p ∧ k0 ≤ p.next → Unused p → Unused (steps W b m p as).1 from
    congrArg Prod.snd (this as _ (inv_mountOn b T (core_blank sc h k0)) (keys_mount b (blank W sc h k0) T (Nat.le_refl _))
      (unused_mount hW b T (core_blank sc h k0) (Nat.le_refl _)) j g n hg hr)
  intro as
  induction as with
  | nil => exact fun _ _ _ h => h
  | cons a as ih =>
    intro p hp hk hu
    refine ih _ (inv_step b m a hp) (keys_step b m a hk) ?_
    cases a with
    | write sets =>
      unfold step; dsimp only
      split
      · exact unused_flush (p := { p with sc := assign p.sc sets }) hW b _ hk.1.new hu
      · exact hu
    | remove => exact unused_remove b hu
    | unmount => exact unused_remove false hu
    | swap T' =>
      unfold step; dsimp only
      split
      · split
        · refine unused_mount hW b T' (remove_closed core_closed b p hp.core) ?_
          rw [show (remove W b p).1.next = p.next from (frame_parts (remove_frame b p)).2.2.2.2.1]
          exact hk.2
        · exact unused_remove b hu
      · exact hu

/-- An element of a component that has no spread of a view of its props object receives nothing. -/
theorem no_spread (T : Tmpl Site) (n : Nat) (g : Host Site) (h : ∀ p ∈ g.parts, ∀ w, p ≠ .view w) :
    receives T n g = false := by
  unfold receives
  rw [List.any_eq_false]
  intro p hp
  cases p with
  | view w => exact absurd rfl (h _ hp w)
  | _ => simp [Part.gives]

end

end SvelteRender.Pkg14ElementDirectives08
