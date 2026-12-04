/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the runs of `R1920BOpts.lean` extend the runs
  with `once` of sec-annex-d-elements-r19 (`orun` of `R19Once.lean`). For every program without
  `passive`, without signals and aborts, and whose DOM events have listeners that neither stop the
  event nor add or remove listeners, the run is `orun` of the same program: the same composed host,
  the same `once` records and the same calls of every DOM and component event
  (sec-annex-d-elements-r1920b-opts). So the dispatch with two phases and clones of
  `R1920BOpts.lean` gives the calls `domCalls` and the removals of `once` listeners of
  sec-annex-d-elements-r19 where both apply.
-/
import SvelteElements.R1920BOptsDom

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R1920BOpts

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19
open SvelteElements.CE.R1920B (OEv)

variable {V : Type}

/-- A listener that, when it runs, neither stops the event (DOM inner invoke step 2.11) nor calls
    `addEventListener` or `removeEventListener` (sec-host-addeventlistener,
    sec-host-removeeventlistener); it may call `preventDefault()`. -/
def Quiet (act : Nat → Act) : Prop :=
  ∀ m, (act m).stop = false ∧ (act m).stopImm = false ∧ (act m).ops = []

/-- The operations that sec-annex-d-elements-r19 has: no `passive`, no signal, no abort, and DOM
    events whose listeners are quiet. -/
def Plain : POp V → Prop
  | .addOpts _ _ _ _ p sig => p = false ∧ sig = none
  | .abort _ => False
  | .domFire _ _ act => Quiet act
  | _ => True

/-- The operation of sec-annex-d-elements-r19 that a plain operation is. -/
def toO : POp V → OOp V
  | .op o => .op o
  | .addOpts t l c once _ _ => if once then .addOnce t l c else .op (.add t l c)
  | .abort _ => .op .microtask
  | .domFire t _ _ => .domFire t
  | .compFire t => .compFire t

/-- The `once` records of sec-annex-d-elements-r19 that a state stands for. -/
def onceKeys (s : PHost V) : List (String × Nat × Bool) := (s.ls.filter (·.once)).map DL.key

/-- The state of `orun` (sec-annex-d-elements-r19, sec-host-addeventlistener with `once`) that a
    state stands for. -/
def toOHost (s : PHost V) : OHost V := ⟨s.x, onceKeys s⟩

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 a ha rfl, nodup_of_map f l h.2⟩

theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter, ih]

section
variable {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool}

theorem hostOps_ls : (hostOps C O tpl css).ls = (·.ls) := rfl
theorem hostOps_drop : (hostOps C O tpl css).drop = dropE := rfl
theorem hostOps_nested : (hostOps C O tpl css).nested = nrun C O tpl css := rfl

/-- With quiet listeners, `invoke` invokes the whole clone and removes the `once` listeners of
    it. -/
theorem invoke_quiet (act : Nat → Act) (cn : Bool) (hq : Quiet act) :
    ∀ (cl : List DL) (s : PHost V) (f : Flags) (inv : List DL) (tr : List OEv),
      (∀ e ∈ cl, e ∈ s.ls) → cl.Nodup → s.x.dom = s.ls.map DL.key →
      ∃ f', f'.stop = f.stop ∧
        invoke (hostOps C O tpl css) act cn cl (s, f, inv, tr) =
          .ok ({ s with ls := s.ls.filter (fun e => !(decide (e ∈ cl) && e.once)),
                        x := { s.x with dom := (s.ls.filter (fun e => !(decide (e ∈ cl) && e.once))).map DL.key } },
               f', inv ++ cl, tr)
  | [], s, f, inv, tr, _, _, hd => by
    refine ⟨f, rfl, ?_⟩
    simp only [invoke, pure, Except.pure, List.append_nil, List.not_mem_nil, decide_false,
      Bool.false_and, Bool.not_false, filter_const_true]
    rw [← hd]
  | e :: es, s, f, inv, tr, hin, hnd, hd => by
    have he : e ∈ s.ls := hin e List.mem_cons_self
    obtain ⟨hs1, hs2, hs3⟩ := hq e.l
    have hnd' := List.nodup_cons.mp hnd
    let s1 : PHost V := if e.once then dropE s e else s
    have hs1d : s1.x.dom = s1.ls.map DL.key := by
      simp only [s1]; split
      · rfl
      · exact hd
    have hin1 : ∀ e' ∈ es, e' ∈ s1.ls := by
      intro e' he'
      simp only [s1]; split
      · simp only [dropE, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hin e' (List.mem_cons_of_mem _ he'), fun h => hnd'.1 (h ▸ he')⟩
      · exact hin e' (List.mem_cons_of_mem _ he')
    obtain ⟨f', hf', hrun⟩ := invoke_quiet act cn hq es s1
      { canceled := f.canceled || (cn && (act e.l).prevent && !e.passive),
        stop := f.stop || (act e.l).stop || (act e.l).stopImm, imm := f.imm || (act e.l).stopImm }
      (inv ++ [e]) tr hin1 hnd'.2 hs1d
    refine ⟨f', by rw [hf']; simp [hs1, hs2], ?_⟩
    have hc : s.ls.contains e = true := List.contains_iff_mem.mpr he
    simp only [hs1, hs2, Bool.or_false] at hrun
    simp only [invoke, hostOps_ls, hostOps_drop, hostOps_nested, hc, ite_true, hs3, nrun, pure,
      Except.pure, bind, Except.bind, hs1, hs2, Bool.or_false, Bool.false_eq_true, ite_false,
      List.append_nil]
    have : (if e.once then dropE s e else s) = s1 := rfl
    rw [this, hrun]
    have hls : s1.ls.filter (fun e' => !(decide (e' ∈ es) && e'.once)) =
        s.ls.filter (fun e' => !(decide (e' ∈ e :: es) && e'.once)) := by
      simp only [s1]
      split
      · next ho =>
        simp only [dropE, List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases hx : x = e
        · subst hx; simp [ho]
        · simp [hx]
      · next ho =>
        apply List.filter_congr
        intro x _
        by_cases hx : x = e
        · subst hx; simp at ho; simp [ho]
        · simp [hx]
    simp only [List.append_assoc, List.singleton_append, hls]
    simp only [s1]
    split <;> rfl

/-- The calls and the state after a DOM event with quiet listeners. -/
theorem domEvent_quiet (act : Nat → Act) (cn : Bool) (hq : Quiet act) (t : String) (s : PHost V)
    (hi : Inv s) :
    ∃ f inv, domEvent (hostOps C O tpl css) act cn t s =
        .ok ({ s with ls := s.ls.filter (fun e => !(e.t == t && e.once)),
                      x := { s.x with dom := (s.ls.filter (fun e => !(e.t == t && e.once))).map DL.key } },
             f, inv, []) ∧
      inv = s.ls.filter (fun e => e.t == t && e.c) ++ s.ls.filter (fun e => e.t == t && !e.c) := by
  obtain ⟨hd, _, hu, _, _⟩ := hi
  have hnd : s.ls.Nodup := nodup_of_map _ _ hu
  obtain ⟨f1, hf1, h1⟩ := invoke_quiet (C := C) (O := O) (tpl := tpl) (css := css) act cn hq
    (s.ls.filter fun e => e.t == t && e.c) s {} [] []
    (fun e he => (List.mem_filter.mp he).1) (List.Nodup.sublist List.filter_sublist hnd) hd.symm
  let ls1 := s.ls.filter (fun e => !(decide (e ∈ s.ls.filter fun e => e.t == t && e.c) && e.once))
  have hls1 : ls1 = s.ls.filter (fun e => !(e.t == t && e.c && e.once)) := by
    apply List.filter_congr; intro x hx
    by_cases ht : x.t = t <;> cases hc : x.c <;> cases ho : x.once <;> simp [hx, ht, hc, ho]
  let s1 : PHost V := { s with ls := ls1, x := { s.x with dom := ls1.map DL.key } }
  have hcl2 : s1.ls.filter (fun e => e.t == t && !e.c) = s.ls.filter (fun e => e.t == t && !e.c) := by
    simp only [s1, hls1, List.filter_filter]
    apply List.filter_congr; intro x _
    by_cases ht : x.t = t <;> cases hc : x.c <;> cases ho : x.once <;> simp [ht, hc, ho]
  obtain ⟨f2, hf2, h2⟩ := invoke_quiet (C := C) (O := O) (tpl := tpl) (css := css) act cn hq
    (s1.ls.filter fun e => e.t == t && !e.c) s1 f1 (s.ls.filter fun e => e.t == t && e.c) []
    (fun e he => (List.mem_filter.mp he).1)
    (List.Nodup.sublist List.filter_sublist (List.Nodup.sublist List.filter_sublist hnd)) rfl
  refine ⟨f2, s.ls.filter (fun e => e.t == t && e.c) ++ s1.ls.filter (fun e => e.t == t && !e.c),
    ?_, by rw [hcl2]⟩
  · unfold domEvent
    simp only [bind, Except.bind, hostOps_ls]
    rw [h1]
    simp only [hf1, List.nil_append, Bool.false_eq_true, ite_false]
    show invoke (hostOps C O tpl css) act cn (s1.ls.filter fun e => e.t == t && !e.c) (s1, f1, _, []) = _
    rw [h2]
    have hfin : s1.ls.filter (fun e => !(decide (e ∈ s1.ls.filter fun e => e.t == t && !e.c) && e.once)) =
        s.ls.filter (fun e => !(e.t == t && e.once)) := by
      simp only [s1, hls1, List.filter_filter]
      apply List.filter_congr; intro x hx
      by_cases ht : x.t = t
      · cases hc : x.c <;> cases ho : x.once <;> simp [ht, hc, ho, hx]
      · have : (x.t == t) = false := by simpa using ht
        simp [this]
    simp only [hfin]
    rfl

theorem key_inj : ∀ (L : List DL), (L.map DL.key).Nodup → ∀ e ∈ L, ∀ e' ∈ L, e.key = e'.key → e = e'
  | [], _, e, he, _, _, _ => by cases he
  | a :: L, h, e, he, e', he', hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp he with h1 | h1 <;> rcases List.mem_cons.mp he' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd hk.symm (h.1 e' h2)
    · subst h2; exact absurd hk (h.1 e h1)
    · exact key_inj L h.2 e h1 e' h2 hk

theorem onceKeys_mem (s : PHost V) (hi : Inv s) (e : DL) (he : e ∈ s.ls) :
    e.key ∈ onceKeys s ↔ e.once = true := by
  unfold onceKeys
  constructor
  · intro hm
    obtain ⟨e', he', hk⟩ := List.mem_map.mp hm
    have := key_inj s.ls hi.2.1 e' (List.mem_filter.mp he').1 e he hk
    subst this; exact (List.mem_filter.mp he').2
  · intro ho; exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ho⟩, rfl⟩

/-- One plain step is one step of `orun` (sec-annex-d-elements-r19) on the state it stands for. -/
theorem pstep_ostep (o : POp V) (ho : Plain o) (s : PHost V) (hi : Inv s)
    (r : PHost V × List OEv × PRes) (h : pstep C O tpl css s o = .ok r) :
    ostep C O tpl css (toOHost s) (toO o) = .ok (toOHost r.1, r.2.2.1) := by
  have haddcase : ∀ (t : String) (l : Nat) (c once : Bool) (s' : PHost V),
      hadd C O tpl css s t l c once false none = .ok s' →
      ∃ x', xstep C O tpl css s.x (.add t l c) = .ok x' ∧ s'.x = x' ∧
        onceKeys s' = (if once && !(s.x.dom.contains (t, l, c)) then onceKeys s ++ [(t, l, c)] else onceKeys s) := by
    intro t l c once s' hs
    obtain ⟨x', hx, hc⟩ := hadd_ok hs
    have hdc : s.x.dom.contains (t, l, c) = s.ls.any (·.key == (t, l, c)) := by
      rw [← hi.1]
      cases h1 : (s.ls.map DL.key).contains (t, l, c) <;> cases h2 : s.ls.any (·.key == (t, l, c))
      · rfl
      · obtain ⟨e, he, hek⟩ := List.any_eq_true.mp h2
        have : (s.ls.map DL.key).contains (t, l, c) = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨e, he, by simpa using hek⟩)
        rw [h1] at this; cases this
      · obtain ⟨e, he, hek⟩ := List.mem_map.mp (List.contains_iff_mem.mp h1)
        have : s.ls.any (·.key == (t, l, c)) = true := List.any_eq_true.mpr ⟨e, he, by simp [hek]⟩
        rw [h2] at this; cases this
      · rfl
    refine ⟨x', hx, ?_⟩
    rcases hc with ⟨ha, _⟩ | ⟨_, hk, rfl⟩ | ⟨_, hk, rfl⟩
    · simp [sigAborted] at ha
    · refine ⟨rfl, ?_⟩
      have hc' : s.x.dom.contains (t, l, c) = true := by rw [hdc]; exact hk
      simp only [hc', Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, onceKeys]
    · refine ⟨rfl, ?_⟩
      simp only [hdc, hk, onceKeys, List.filter_append, List.map_append]
      cases once <;> simp [DL.key]
  cases o with
  | op x =>
    cases x with
    | add t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      obtain ⟨x', hx, hxe, hk⟩ := haddcase t l c false s' hs
      simp only [toO, ostep, toOHost, bind, Except.bind, hx, pure, Except.pure, onceAfter, hxe, hk]
      simp
    | remove t l c =>
      simp only [pstep] at h
      obtain ⟨s', hs, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      obtain ⟨x', hx, rfl⟩ := hrem_ok hs
      simp only [toO, ostep, toOHost, bind, Except.bind, hx, pure, Except.pure, onceAfter]
      congr 3
      simp only [onceKeys, List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr; intro e _
      by_cases h1 : e.t = t <;> by_cases h2 : e.l = l <;> by_cases h3 : e.c = c <;>
        simp [DL.key, h1, h2, h3]
    | _ =>
      simp only [pstep] at h
      obtain ⟨x', hx, h2⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      simp [toO, ostep, toOHost, bind, Except.bind, hx, pure, Except.pure, onceAfter, onceKeys]
  | addOpts t l c once p sig =>
    simp only [Plain] at ho
    obtain ⟨rfl, rfl⟩ := ho
    simp only [pstep] at h
    obtain ⟨s', hs, h2⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
    obtain ⟨x', hx, hxe, hk⟩ := haddcase t l c once s' hs
    cases once with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk
      simp only [toO, Bool.false_eq_true, ↓reduceIte, ostep, toOHost, bind, Except.bind, hx, pure,
        Except.pure, onceAfter, hxe, hk]
    | true =>
      simp only [toO, ↓reduceIte, ostep, toOHost, bind, Except.bind, hx, pure, Except.pure, hxe]
      by_cases hcont : s.x.dom.contains (t, l, c) = true
      · simp [hcont] at hk ⊢; exact hk.symm
      · simp [hcont] at hk ⊢; exact hk.symm
  | abort k => exact absurd ho (by simp [Plain])
  | domFire t cn act =>
    simp only [Plain] at ho
    obtain ⟨f, inv, hd, hinv⟩ := domEvent_quiet (C := C) (O := O) (tpl := tpl) (css := css) act cn ho t s hi
    simp only [pstep, hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have h1 := hi.1
    have hcs : domCalls s.x.dom t = inv.map DL.key := by
      rw [hinv, ← h1]; simp only [domCalls, List.filter_map, List.map_append]; rfl
    have hrm : ∀ e ∈ s.ls, (decide (e.key ∈ (domCalls s.x.dom t).filter (· ∈ (onceKeys s)))) =
        (e.t == t && e.once) := by
      intro e he
      rw [hcs]
      have ho' := onceKeys_mem s hi e he
      by_cases ht : e.t = t
      · have hin : e ∈ inv := by
          rw [hinv]; cases hc : e.c
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨he, by simp [ht, hc]⟩)
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨he, by simp [ht, hc]⟩)
        have hk : e.key ∈ inv.map DL.key := List.mem_map.mpr ⟨e, hin, rfl⟩
        cases hon : e.once
        · simp [ht, hon, List.mem_filter, hk] ; intro h; rw [ho'] at h; rw [hon] at h; cases h
        · simp [ht, hon, List.mem_filter, hk]; rw [ho']; exact hon
      · have hk : e.key ∉ inv.map DL.key := by
          intro hm
          obtain ⟨e', he', hk⟩ := List.mem_map.mp hm
          rw [hinv] at he'
          have : e'.t = t := by
            rcases List.mem_append.mp he' with h | h <;>
            · have := (List.mem_filter.mp h).2
              simp at this; exact this.1
          exact ht (by rw [← this]; exact (congrArg (·.1) hk).symm)
        have : (e.t == t) = false := by simpa using ht
        simp [this, List.mem_filter, hk]
    simp only [toO, ostep, toOHost, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · congr 1
      · congr 1
        refine (congrArg (fun d => List.filter _ d) h1.symm).trans ?_
        rw [List.filter_map]
        congr 1
        apply List.filter_congr; intro e he
        have hA := hrm e he
        simp only [Function.comp]
        cases hb : (e.t == t && e.once) <;> rw [hb] at hA <;> simp only [Bool.not_false, Bool.not_true]
        · exact decide_eq_true (of_decide_eq_false hA)
        · exact decide_eq_false (fun h => h (of_decide_eq_true hA))
      · simp only [onceKeys, List.filter_map, List.filter_filter]
        congr 1
        apply List.filter_congr; intro e he
        have hA := hrm e he
        simp only [Function.comp]
        rw [Bool.and_comm]
        congr 1
        cases hb : (e.t == t && e.once) <;> rw [hb] at hA <;> simp only [Bool.not_false, Bool.not_true]
        · exact decide_eq_true (of_decide_eq_false hA)
        · exact decide_eq_false (fun h => h (of_decide_eq_true hA))
    · rw [hcs, List.map_map]; rfl
  | compFire t =>
    simp only [pstep, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [toO, ostep, toOHost, pure, Except.pure]

/-- **The runs extend those of sec-annex-d-elements-r19** (sec-host-addeventlistener,
    sec-host-removeeventlistener, ce.event.dom-listener, ce.event.dispatcher, DOM inner invoke
    step 2.5). For every program from a new element whose operations are plain (no `passive`, no
    signal, no abort, DOM events with listeners that neither stop the event nor add or remove
    listeners), `orun` of the same program succeeds, ends in the same composed host with the
    `once` listeners of the final state, and every DOM and component event calls the same
    listeners. -/
theorem prun_orun : ∀ (os : List (POp V)) (s : PHost V) (acc : List OEv)
    (r : PHost V × List OEv × List PRes), Inv s → (∀ o ∈ os, Plain o) →
    prun C O tpl css s acc os = .ok r →
    orun C O tpl css (toOHost s) (os.map toO) = .ok (toOHost r.1, r.2.2.map (·.1))
  | [], s, acc, r, _, _, h => by
    simp only [prun, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [orun, pure, Except.pure]
  | o :: os, s, acc, r, hi, hp, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := prun_cons_ok h
    have e1 := pstep_ostep o (hp o List.mem_cons_self) s hi p h1
    have e2 := prun_orun os p.1 _ q (pstep_mono hi h1).1 (fun o' h' => hp o' (List.mem_cons_of_mem _ h')) h2
    simp only [List.map_cons]
    exact orun_cons_eq e1 e2

theorem prun_orun_new (cfg : ShadowCfg) (st : Bool) (os : List (POp V))
    (r : PHost V × List OEv × List PRes) (hp : ∀ o ∈ os, Plain o)
    (h : prun C O tpl css (PHost.new cfg st) [] os = .ok r) :
    orun C O tpl css (OHost.new cfg st) (os.map toO) = .ok (toOHost r.1, r.2.2.map (·.1)) :=
  prun_orun os _ [] r (Inv.new cfg st) hp h

end

end SvelteElements.CE.R1920BOpts
