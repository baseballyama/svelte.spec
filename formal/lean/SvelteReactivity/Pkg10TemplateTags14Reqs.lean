/-
  Annex D.1, package 10-template-tags-14: the theorems of req debug.rerun, req debug.legacy-rerun and req debug.server.

  * `mount_last`, `flush_last`: after an instantiation, and after a flush that logged a debug tag, the state is as the theorems on the next flush need it (`Last`).
  * `var_rerun`, `derived_rerun`, `deep_rerun`: the value of an argument changes, or a value inside it: one entry more in the next flush (runes mode).
  * `other_silent`: only other state changes: no entry.
  * `legacy_rerun`: the value of an argument changes in legacy mode: one entry more.
  * `server_logs`, `server_object`, `server_markup`: the server.

  Clause references: sec-renderdebugtag, sec-debug-tag-server, sec-flush, sec-internalset, sec-safeequals, sec-stateproxyset, sec-annex-f-debug-legacy.
-/
import SvelteReactivity.Pkg10TemplateTags14Rerun

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State05 (setVarX conv conv_ret MayWrite mayWrite_of)
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt EnvStays Sourced)
open SvelteReactivity.Pkg04State08 (Ok NoSetter Differs setValY set_run)
open SvelteReactivity.Pkg06Props06 (safeEq setSafe)
open SvelteReactivity.Pkg06Props08 (changes derive Der)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {md : Mode}

/-! ### The runs of an instantiation and of a flush -/

/-- One run that throws no exception leaves the tag as `Last` describes, with what it logged, and leaves the other tags. -/
theorem runTag_last {s : S P} {i : Nat} {t : Tag P} (hd : DerOk s) (ht : s.tags[i]? = some t) (hl : t.live = true) (hR : Reads C.E t.args) (h : (runTag C md i t s).1 = none) :
    (∃ en t' l B, (runTag C md i t s).2.log = s.log ++ [en] ∧ en.tag = i ∧ en.obj = build [] t.args l ∧ t'.args = t.args ∧ Last C md (runTag C md i t s).2 i t' s.h s.σ l B en.mem ∧
      ∀ x, x < s.h.nsrc → t'.rcd.seen x = s.cur x) ∧ ∀ j, j ≠ i → (runTag C md i t s).2.tags[j]? = s.tags[j]? := by
  have hlt : i < s.tags.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨a, _, _⟩ := runTag_reads (C := C) (md := md) hd ht hR
  obtain ⟨en, B, σ', h1, h2, h3, h4, _, se, h6⟩ := runTag_ok (md := md) (t := t) h hlt
  obtain ⟨l, h7, h8⟩ := collect_run h2
  have hS := still_collect (C := C) md (args := t.args) [] hR (startRun .effect s.h)
  obtain ⟨e1, _⟩ := hS.exec (eqOf C.E.O md) _ s.σ
  refine ⟨⟨en, _, l, B, h3, h1, h8, ?_, ⟨h6, ?_, ?_, ?_, ⟨σ', ?_⟩, ?_⟩, fun x hx => ?_⟩, fun j hj => ?_⟩
  · rfl
  · exact hl
  · rfl
  · rfl
  · exact h7
  · rw [h4]; exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩
  · rw [← cur_kept a.σ a.kept hx]
    have hs : se = (runTag C md i t s).2.cur := by
      have h9 : (runTag C md i t s).2.tags[i]? = some { t with rcd := ⟨Prg.Act.tracked B, (runTag C md i t s).2.cur, false⟩ } := by
        have hr : (collect C md t.args [] (startRun .effect s.h)).exec (eqOf C.E.O md) s.σ = (.ok en.obj en.mem, B, σ') := h2
        unfold runTag
        dsimp only
        simp only [hr]
        show (lset _ i _)[i]? = _
        rw [lset_at, ite_eq_left ⟨rfl, by simp [S.after, hlt]⟩]
        rfl
      rw [h6] at h9
      have h10 := congrArg (fun q => q.map (fun t : Tag P => t.rcd.seen)) h9
      simpa using h10
    show se x = _
    rw [hs]
  · unfold runTag S.after
    simp only [e1, map_mark_nil]
    have : ∀ (l : List (Tag P)) a, (lset l i a)[j]? = l[j]? := fun l a => lset_getElem?_ne _ _ _ _ hj
    split <;> exact this _ _

theorem Last.keep {s s' : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P} (L : Last C md s i t h0 σ0 l B h1) (ht : s'.tags[i]? = s.tags[i]?) (hk : Kept s.h s'.h) :
    Last C md s' i t h0 σ0 l B h1 := ⟨ht.trans L.tag, L.live, L.fresh, L.deps, L.run, L.kept.trans hk⟩

/-- **After the instantiation of a fragment with a debug tag**, the tag number `s.tags.length` has run in the state `s`, and what it logged is the new entry of the console. -/
theorem mount_last {args : List (Arg P)} {s : S P} (hd : DerOk s) (hR : Reads C.E args) (h : (mount C md args s).1 = none) :
    ∃ en t l B, (mount C md args s).2.log = s.log ++ [en] ∧ en.obj = build [] args l ∧ t.args = args ∧ Last C md (mount C md args s).2 s.tags.length t s.h s.σ l B en.mem ∧
      ∀ x, x < s.h.nsrc → t.rcd.seen x = s.cur x := by
  let t : Tag P := ⟨args, true, ⟨[], s.cur, true⟩⟩
  let s0 : S P := { s with tags := s.tags ++ [t] }
  have hm : (runTag C md s.tags.length t s0).1 = none ∧ (mount C md args s).2 = (runTag C md s.tags.length t s0).2 := by
    unfold mount at h ⊢
    dsimp only at h ⊢
    show (runTag C md s.tags.length t s0).1 = none ∧ (match runTag C md s.tags.length t s0 with
      | (none, s') => (none, s')
      | (some e, s') => (some e, { s' with tags := lset s'.tags s.tags.length { t with live := false } }) : Option Err × S P).2 = _
    have h : (match runTag C md s.tags.length t s0 with
      | (none, s') => (none, s')
      | (some e, s') => (some e, { s' with tags := lset s'.tags s.tags.length { t with live := false } }) : Option Err × S P).1 = none := h
    generalize runTag C md s.tags.length t s0 = q at h ⊢
    obtain ⟨x, s'⟩ := q
    cases x with
    | some e => cases h
    | none => exact ⟨rfl, rfl⟩
  obtain ⟨⟨en, t', l, B, h1, _, h2, h3, h4, h5⟩, _⟩ := runTag_last (C := C) (md := md) (s := s0) (t := t) hd (by simp [s0]) rfl hR hm.1
  rw [hm.2]
  exact ⟨en, t', l, B, h1, h2, h3, h4, h5⟩

/-- The state after an instantiation satisfies the hypotheses of the theorems about flushes again (after a flush, `flush_reads` gives it: `Same.derOk`, `Same.readsAll`). -/
theorem mount_ready {args : List (Arg P)} {s : S P} (hd : DerOk s) (hR : Reads C.E args) (hA : ReadsAll C s) (h : (mount C md args s).1 = none) : DerOk (mount C md args s).2 ∧ ReadsAll C (mount C md args s).2 ∧ (mount C md args s).2.σ = s.σ := by
  let t : Tag P := ⟨args, true, ⟨[], s.cur, true⟩⟩
  let s0 : S P := { s with tags := s.tags ++ [t] }
  have hA0 : ReadsAll C s0 := fun i t' hi hl => by
    rcases Nat.lt_or_ge i s.tags.length with hlt | hge
    · exact hA i t' (by rw [← hi]; exact (List.getElem?_append_left hlt).symm) hl
    · have h1 : (s.tags ++ [t])[i]? = some t' := hi
      rw [List.getElem?_append_right hge] at h1
      rw [List.mem_singleton.1 (List.mem_of_getElem? h1)]; exact hR
  obtain ⟨a, _, _⟩ := runTag_reads (C := C) (md := md) (s := s0) (i := s.tags.length) (t := t) hd (by simp [s0]) hR
  have hm : (mount C md args s).2 = (runTag C md s.tags.length t s0).2 := by
    have h : (match runTag C md s.tags.length t s0 with
      | (none, s') => (none, s')
      | (some e, s') => (some e, { s' with tags := lset s'.tags s.tags.length { t with live := false } }) : Option Err × S P).1 = none := h
    show (match runTag C md s.tags.length t s0 with
      | (none, s') => (none, s')
      | (some e, s') => (some e, { s' with tags := lset s'.tags s.tags.length { t with live := false } }) : Option Err × S P).2 = _
    generalize runTag C md s.tags.length t s0 = q at h ⊢
    obtain ⟨x, s'⟩ := q
    cases x with
    | some e => cases h
    | none => rfl
  rw [hm]
  exact ⟨a.derOk hd, a.readsAll hA0, a.σ⟩

theorem pass_others : ∀ (is : List Nat) {s : S P} {j : Nat}, j ∉ is → DerOk s → ReadsAll C s → (pass C md is s).1 = none → (pass C md is s).2.tags[j]? = s.tags[j]?
  | [], s, j, _, _, _, _ => rfl
  | i :: is, s, j, hj, hd, hR, h => by
    simp only [List.mem_cons, not_or] at hj
    cases ht : s.tags[i]? with
    | none => simp only [pass, ht] at h ⊢; exact pass_others is hj.2 hd hR h
    | some t =>
      by_cases hl : (t.live && s.dirty C.E t.rcd) = true
      · have hlive : t.live = true := by simp only [Bool.and_eq_true] at hl; exact hl.1
        obtain ⟨a, _, _⟩ := runTag_reads (C := C) (md := md) hd ht (hR i t ht hlive)
        have b := runTag_last (C := C) (md := md) hd ht hlive (hR i t ht hlive)
        simp only [pass, ht, hl, ite_true] at h ⊢
        generalize runTag C md i t s = q at h a b ⊢
        obtain ⟨x, s1⟩ := q
        cases x with
        | some e => simp at h
        | none => exact (pass_others is hj.2 (a.derOk hd) (a.readsAll hR) h).trans ((b rfl).2 j hj.1)
      · simp only [pass, ht, hl, Bool.false_eq_true, ite_false] at h ⊢; exact pass_others is hj.2 hd hR h

theorem pass_last : ∀ (is : List Nat) {s : S P} {i : Nat}, is.Nodup → i ∈ is → s.due C.E i = true → DerOk s → ReadsAll C s → (pass C md is s).1 = none →
    ∃ h0 en t t' l B, Kept s.h h0 ∧ s.tags[i]? = some t ∧ en ∈ (pass C md is s).2.log ∧ en.tag = i ∧ en.obj = build [] t.args l ∧ t'.args = t.args ∧ Last C md (pass C md is s).2 i t' h0 s.σ l B en.mem ∧
      ∀ x, x < s.h.nsrc → t'.rcd.seen x = s.cur x
  | [], s, i, _, h, _, _, _, _ => by cases h
  | j :: is, s, i, hn, hi, hdue, hd, hR, h => by
    obtain ⟨hj, hn'⟩ := List.nodup_cons.1 hn
    cases ht : s.tags[j]? with
    | none =>
      have hi' : i ∈ is := (List.mem_cons.1 hi).resolve_left (fun e => by subst e; simp [S.due, ht] at hdue)
      simp only [pass, ht] at h ⊢; exact pass_last is hn' hi' hdue hd hR h
    | some t =>
      by_cases hl : (t.live && s.dirty C.E t.rcd) = true
      · have hlive : t.live = true := by simp only [Bool.and_eq_true] at hl; exact hl.1
        have hRt := hR j t ht hlive
        obtain ⟨a, d, _⟩ := runTag_reads (C := C) (md := md) hd ht hRt
        have b := runTag_last (C := C) (md := md) hd ht hlive hRt
        simp only [pass, ht, hl, ite_true] at h ⊢
        generalize runTag C md j t s = q at h a b d ⊢
        obtain ⟨x, s1⟩ := q
        cases x with
        | some e => simp at h
        | none =>
          simp only at h a b d ⊢
          obtain ⟨b1, b2⟩ := b trivial
          obtain ⟨p1, _, L, p3, _⟩ := pass_reads (C := C) (md := md) is hn' (a.derOk hd) (a.readsAll hR) h
          by_cases e : i = j
          · subst e
            obtain ⟨en, t', l, B, c1, c2, c3, c4, c5, c6⟩ := b1
            exact ⟨s.h, en, t, t', l, B, .refl _, ht, by rw [p3, c1]; simp, c2, c3, c4, c5.keep (pass_others is hj (a.derOk hd) (a.readsAll hR) h) p1.kept, c6⟩
          · have hi' : i ∈ is := (List.mem_cons.1 hi).resolve_left e
            obtain ⟨h0, en, t0, t', l, B, c0, c1, c2, c3, c4, c5, c6, c7⟩ := pass_last is hn' hi' (by rw [d, ite_eq_right e]; exact hdue) (a.derOk hd) (a.readsAll hR) h
            refine ⟨h0, en, t0, t', l, B, a.kept.trans c0, (b2 i e) ▸ c1, c2, c3, c4, c5, by rw [← a.σ]; exact c6, fun x hx => ?_⟩
            rw [c7 x (Nat.lt_of_lt_of_le hx a.kept.nsrc), cur_kept a.σ a.kept hx]
      · have hi' : i ∈ is := (List.mem_cons.1 hi).resolve_left (fun e => by subst e; simp only [S.due, ht] at hdue; exact hl hdue)
        simp only [pass, ht, hl, Bool.false_eq_true, ite_false] at h ⊢; exact pass_last is hn' hi' hdue hd hR h

/-- **After a flush in which a debug tag logged**, the tag has run with the values that the signals had when the flush started, and what it logged is in the console; so what `var_rerun` and the other theorems say
  holds again for the next flush. -/
theorem flush_last (n : Nat) {s : S P} (hd : DerOk s) (hR : ReadsAll C s) (h : (flush C md (n + 1) s).1 = none) {i : Nat} (hi : s.due C.E i = true) :
    ∃ h0 en t t' l B, Kept s.h h0 ∧ s.tags[i]? = some t ∧ en ∈ (flush C md (n + 1) s).2.log ∧ en.tag = i ∧ en.obj = build [] t.args l ∧ t'.args = t.args ∧
      Last C md (flush C md (n + 1) s).2 i t' h0 s.σ l B en.mem ∧ ∀ x, x < s.h.nsrc → t'.rcd.seen x = s.cur x := by
  have ha : (List.range s.tags.length).any (s.due C.E) = true := List.any_eq_true.2 ⟨i, List.mem_range.2 (due_lt hi), hi⟩
  have hp := pass_reads (C := C) (md := md) (List.range s.tags.length) (s := s) List.nodup_range hd hR
  have hq := pass_last (C := C) (md := md) (List.range s.tags.length) (s := s) List.nodup_range (List.mem_range.2 (due_lt hi)) hi hd hR
  simp only [flush, ha, ite_true] at h ⊢
  generalize pass C md (List.range s.tags.length) s = q at h hp hq ⊢
  obtain ⟨x, s1⟩ := q
  cases x with
  | some e => simp at h
  | none =>
    obtain ⟨a, b, _⟩ := hp rfl
    have hn : (List.range s1.tags.length).any (s1.due C.E) = false := by
      rw [List.any_eq_false]
      intro j hj hx
      rw [show s1.due C.E j = _ from b j, ite_eq_left (by rw [List.mem_range] at hj ⊢; exact a.len ▸ hj)] at hx
      cases hx
    have : flush C md n s1 = (none, s1) := by cases n <;> simp [flush, hn]
    simp only [this]
    exact hq rfl

/-! ### Changes -/

theorem mem_changes {S' α : Type} {eq : Nat → S' → S' → Bool} {x : Nat} : ∀ (p : Prg S' α) (σ : Nat → S'), p.Changes eq x σ ↔ x ∈ changes eq σ p
  | .ret _, _ => by simp [Prg.Changes, changes]
  | .get t k, σ => mem_changes (k (σ t)) σ
  | .peek t k, σ => mem_changes (k (σ t)) σ
  | .set t v k, σ => by
    simp only [Prg.Changes, changes]
    by_cases h : eq t v (σ t) = true
    · simp only [h, ite_true, Bool.true_eq_false, and_false, false_or]; exact mem_changes k σ
    · simp only [h, Bool.false_eq_true, ite_false, List.mem_cons, and_true]
      exact or_congr ⟨Eq.symm, Eq.symm⟩ (mem_changes k _)

/-- The tag depends on `x`, and a piece of code changes `x`: one entry more, once per flush, whatever else the code does. -/
theorem dep_rerun (n : Nat) {pre post : List (M P Unit)} {m : M P Unit} (hm : Handlers (pre ++ m :: post)) {s : S P} (hd : DerOk s) (hR : ReadsAll C s) {i : Nat} {t : Tag P} (ht : s.tags[i]? = some t) (hl : t.live = true)
    (hs : t.rcd.stale = false) (h : (flush C md (n + 1) (acts C md (pre ++ m :: post) s)).1 = none) {x : Nat} (hx : x ∈ t.rcd.deps)
    (hc : (m (endRun (acts C md pre s).h)).Changes (eqOf C.E.O md) x (acts C md pre s).σ) : Again C md n (pre ++ m :: post) s i 1 := by
  have := rerun_iff n hm hd hR ht hl hs h
  rwa [ite_eq_left (.inl ⟨x, hx, touched_mid pre post s ((mem_changes _ _).1 hc)⟩)] at this

section rerun
variable {s : S P} {i : Nat} {t : Tag P} {h0 h1 : H P} {σ0 : Nat → SV P} {l : List (XJ P × XJ P)} {B : Acts P}

/-- **In runes mode, when the value of an argument changes, the client logs again, once per flush** (req debug.rerun). An argument of the tag is the state variable `x` (`hx`). `x = u` runs in one of the pieces of code before
  the next flush, before or after any others (`pre`, `post`), and the value `pv` that it stores (`u`, or the state proxy for it) is not equal to the current one. Then this flush writes exactly one entry for the tag, whose object
  `collect` makes of the values at that time (`Logs`). `L`: the tag has run (`mount_last`, `flush_last`). -/
theorem var_rerun (L : Last C .runes s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {a : Arg P} (ha : a ∈ t.args) {x : Nat} (hx : a.read = getVar x) (hlt : x < h0.nsrc)
    (n : Nat) {pre post : List (M P Unit)} {raw : Bool} {u : XJ P} (hm : Handlers (pre ++ M.bind (setVarX C.E x raw u) (fun _ => M.pure ()) :: post))
    (hne : ∀ pv h', conv C.E raw u (endRun (acts C .runes pre s).h) = .ret (.ok pv h') → svEq C.E.O (.js pv) ((acts C .runes pre s).cur x) = false)
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ M.bind (setVarX C.E x raw u) (fun _ => M.pure ()) :: post) s)).1 = none) :
    Again C .runes n (pre ++ M.bind (setVarX C.E x raw u) (fun _ => M.pure ()) :: post) s i 1 := by
  refine dep_rerun n hm hd hR L.tag L.live L.fresh h (var_dep L hf hs ha hx hlt) ?_
  obtain ⟨pv, h', hc, _⟩ := conv_ret C.E raw u (endRun (acts C .runes pre s).h)
  have hk : Kept h0 h1 := by
    obtain ⟨σ1, r⟩ := L.run
    have := Kept.of (logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)).1
    exact ⟨this.nsrc, this.inits, this.prx⟩
  have hk2 := (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1
  have hlt' : x < (endRun (acts C .runes pre s).h).nsrc := Nat.lt_of_lt_of_le hlt (Nat.le_trans hk.nsrc (Nat.le_trans L.kept.nsrc hk2.nsrc))
  have := Pkg04State06.setVarX_changes (E := C.E) (eq := eqOf C.E.O .runes) (h := endRun (acts C .runes pre s).h) (σ := (acts C .runes pre s).σ) raw u hlt' (mayWrite_of _ _ (.inl rfl)) (fun _ _ => rfl) hc (hne pv h' hc)
  exact Prg.Changes.bind _ _ _ _ _ this

/-- **The same for an argument that is a derived** `d`, or a prop whose value is one: some code of the program (`ms`) ran, and the derived has another value than when the tag ran, by StrictEquals (req debug.rerun). -/
theorem derived_rerun (L : Last C md s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {a : Arg P} (ha : a ∈ t.args) {d : Nat} (hx : a.read = getVar d) (hlt : d < h0.nsrc)
    (hD : s.isDer d = true) (n : Nat) {ms : List (M P Unit)} (hm : Handlers ms) (hne : svEq C.E.O ((acts C md ms s).cur d) (t.rcd.seen d) = false) (hne' : (acts C md ms s).cur d ≠ t.rcd.seen d)
    (h : (flush C md (n + 1) (acts C md ms s)).1 = none) : Again C md n ms s i 1 := by
  have := rerun_iff n hm hd hR L.tag L.live L.fresh h
  rwa [ite_eq_left (.inr ⟨d, var_dep L hf hs ha hx hlt, by
    have e : (acts C md ms s).isDer d = true := by unfold S.isDer; rw [(acts_kept hm s).2.1]; exact hD
    simp only [S.moved, e, hne, hne', Bool.true_and, Bool.not_false, Bool.and_true, ne_eq, not_false_eq_true, decide_true]⟩)] at this

/-- **In runes mode a deep change inside a state proxy also makes the client log again, once per flush** (req debug.rerun). `v` is the value of the argument number `j` in the last run, and `W` its snapshot. `x` is a state proxy that the snapshot
  met, `v` itself or a value inside it at any depth (`Under`), of a plain object or an array; its number is `i'`, `r` is its record then, and `y` is its copy, which has the properties `ps`. For each property `k` of the
  copy that is read through a source (all but accessors, non-writable and inherited ones, `Sourced`): if one of the pieces of code before the next flush performs `o[k] = u` for the same state proxy (`o` is any reference to it), and `u` differs
  from the current value, then the flush writes exactly one entry for the tag. `Ok`: the memory is well formed at that time (`Pkg04State08.Ok`). -/
theorem deep_rerun (L : Last C .runes s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {j : Nat} {v w : XJ P} (hj : l[j]? = some (v, w)) :
    ∃ W c s2 s3 B2, Taken C (eqOf C.E.O .runes) C.E.dev v s2 w B2 s3 W c ∧ Kept h0 W.s1.h ∧ ∀ {x y : XJ P} {i' : Nat} {r : PR P}, proxyOf C.E x = some i' → C.K.base x = .prx i' →
      prxAt W.s1.h i' = some r → r.born ≠ h0.run + 1 → Under C (eqOf C.E.O .runes) W v x → Cp C (eqOf C.E.O .runes) W x y → Is C (eqOf C.E.O .runes) W x .plain ∨ Is C (eqOf C.E.O .runes) W x .array →
        ∃ p arr ps len, y = .ho p ∧ s3.h.objs[p]? = some (.ord arr ps len) ∧ ∀ k ∈ ps.map (·.1), k ≠ .length →
          During C (eqOf C.E.O .runes) W (fun h => ∃ r0, prxAt h i' = some r0 ∧ r0.target = r.target ∧ ¬ Sourced C.E h r0 k) ∨
          ∀ (n : Nat) {pre post : List (M P Unit)} {o u : XJ P}, proxyOf C.E o = some i' → Handlers (pre ++ setValY C.E o k u :: post) →
            Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ →
            (∀ r1, prxAt (acts C .runes pre s).h i' = some r1 → NoSetter C.E (endRun (acts C .runes pre s).h) r1 k ∧
              ∀ q, srcOf r1.sources k = some q → Differs C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ q u) →
            (flush C .runes (n + 1) (acts C .runes (pre ++ setValY C.E o k u :: post) s)).1 = none → Again C .runes n (pre ++ setValY C.E o k u :: post) s i 1 := by
  obtain ⟨W, c, s2, s3, B2, T, k1, k2, hD⟩ := deep_dep L hf hs hj
  refine ⟨W, c, s2, s3, B2, T, k1, fun {x y i' r} hx hbase hr hb hu hcp hcl => ?_⟩
  obtain ⟨g1, g2⟩ := hD hx hbase hr hb hu hcp
  have go : ∀ k, k ≠ PKey.length → ∀ q ∈ t.rcd.deps, srcOf r.sources k = some q → ∀ (n : Nat) {pre post : List (M P Unit)} {o u : XJ P}, proxyOf C.E o = some i' → Handlers (pre ++ setValY C.E o k u :: post) →
      Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ →
      (∀ r1, prxAt (acts C .runes pre s).h i' = some r1 → NoSetter C.E (endRun (acts C .runes pre s).h) r1 k ∧
        ∀ q, srcOf r1.sources k = some q → Differs C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ q u) →
      (flush C .runes (n + 1) (acts C .runes (pre ++ setValY C.E o k u :: post) s)).1 = none → Again C .runes n (pre ++ setValY C.E o k u :: post) s i 1 := by
    intro k hk q hq hsk n pre post o u ho hm hok hw h
    have k3 := k2.trans (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1
    obtain ⟨r1, a1, a2, _, a4⟩ := k3.prx i' r hr
    obtain ⟨b1, b2⟩ := hw r1 a1
    have hs1 := a4 k q hsk
    refine dep_rerun n hm hd hR L.tag L.live L.fresh h hq ?_
    obtain ⟨q', pv, h', σ', e1, e2⟩ := set_run (E := C.E) (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) hok ho (r := r1) a1 (mayWrite_of _ _ (.inl rfl)) (fun h => hk h.2) (.inl (by rw [hs1]; rfl)) b1 u
    have e3 : σ' q ≠ (acts C .runes pre s).σ q := e2.hit (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) hok a1 (q := some k) hs1 (.inl ⟨rfl, b2 q hs1⟩)
    rcases Pkg04State06.changes_or_same (eq := eqOf C.E.O .runes) q (setValY C.E o k u (endRun (acts C .runes pre s).h)) (acts C .runes pre s).σ with e | e
    · exact e
    · rw [e1.vals] at e; exact absurd e e3
  rcases hcl with hcl | hcl
  · obtain ⟨p, ps, a, b, _, d⟩ := g1 hcl
    exact ⟨p, _, ps, _, a, b, fun k hk hkl => (d k hk).elim (fun ⟨q, e1, e2⟩ => .inr (go k hkl q e1 e2)) .inl⟩
  · obtain ⟨p, ps, len, a, b, d⟩ := g2 hcl
    exact ⟨p, _, ps, _, a, b, fun k hk hkl => (d k (.inr hk)).elim (fun ⟨q, e1, e2⟩ => .inr (go k hkl q e1 e2)) .inl⟩

/-- **The same for a new property**: the tag depends on the [[Version]] of the state proxy `i'` of a plain object that it copied (`deep_dep`), and one of the pieces of code gives this proxy a property that it did not have. -/
theorem key_rerun (L : Last C .runes s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) {i' : Nat} {r : PR P} (hr : prxAt s.h i' = some r) (hv : r.version ∈ t.rcd.deps) {k : PKey} (hk : k ≠ .length)
    (n : Nat) {pre post : List (M P Unit)} {o u : XJ P} (ho : proxyOf C.E o = some i') (hm : Handlers (pre ++ setValY C.E o k u :: post)) (hok : Ok C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ)
    (hw : ∀ r1, prxAt (acts C .runes pre s).h i' = some r1 → NoSetter C.E (endRun (acts C .runes pre s).h) r1 k ∧ Pkg04State08.Settable C.E (endRun (acts C .runes pre s).h) r1 k ∧
      Pkg04State08.had C.E (endRun (acts C .runes pre s).h) (acts C .runes pre s).σ r1 k = false)
    (h : (flush C .runes (n + 1) (acts C .runes (pre ++ setValY C.E o k u :: post) s)).1 = none) : Again C .runes n (pre ++ setValY C.E o k u :: post) s i 1 := by
  obtain ⟨r1, a1, a2, _, _⟩ := (acts_kept (C := C) (md := .runes) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1.prx i' r hr
  obtain ⟨b1, b2, b3⟩ := hw r1 a1
  refine dep_rerun n hm hd hR L.tag L.live L.fresh h hv ?_
  obtain ⟨q', pv, h', σ', e1, e2⟩ := set_run (E := C.E) (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) hok ho (r := r1) a1 (mayWrite_of _ _ (.inl rfl)) (fun h => hk h.2) b2 b1 u
  have e3 : σ' r.version ≠ (acts C .runes pre s).σ r.version := e2.hit (eq := eqOf C.E.O .runes) (fun _ _ _ => rfl) hok a1 (q := none) (by rw [← a2]; rfl) (.inr ⟨rfl, b3⟩)
  rcases Pkg04State06.changes_or_same (eq := eqOf C.E.O .runes) r.version (setValY C.E o k u (endRun (acts C .runes pre s).h)) (acts C .runes pre s).σ with e | e
  · exact e
  · rw [e1.vals] at e; exact absurd e e3

/-- **Changes of state that is not an argument cause no new log** (req debug.rerun, both modes). Every source `y` that the pieces of code `ms` change is state on which the tag does not depend: a state variable or a signal that no argument
  names (`Off`, `AvoidAt`; its hypotheses are those of `other_dep`), or a signal, also of a state proxy, that the values of the arguments do not reach (`Zone`, `Inv`, `NearAt`; `far_dep`). No derived on which the tag depends has another value. -/
theorem other_silent (L : Last C md s i t h0 σ0 l B h1) (hd : DerOk s) (hR : ReadsAll C s) (n : Nat) {ms : List (M P Unit)} (hm : Handlers ms)
    (hU : ∀ y, Touched C md ms s y → (AvoidEnv C.E y ∧ (∀ a n, C.S.slot a = .sdate n → n ≠ y) ∧ (∀ a ∈ t.args, Ev (AvoidAt y) a.read) ∧ Off y h0) ∨
      ∃ (N : XJ P → Prop) (V : Nat → Prop), Zone C N V h0.prx.length σ0 y ∧ Inv C N V h0.prx.length σ0 y h0 ∧ ∀ a ∈ t.args, NearAt C N V h0.prx.length σ0 y (fun _ r => N r) a.read)
    (hD : ∀ d ∈ t.rcd.deps, (acts C md ms s).moved C.E t.rcd d = false) (h : (flush C md (n + 1) (acts C md ms s)).1 = none) : Again C md n ms s i 0 := by
  have := rerun_iff n hm hd hR L.tag L.live L.fresh h
  rwa [ite_eq_right (by
    rintro (⟨y, h1, h2⟩ | ⟨d, h1, h2⟩)
    · rcases hU y h2 with ⟨a, b, c, d⟩ | ⟨N, V, a, b, c⟩
      · exact other_dep L a b c d h1
      · exact far_dep L a b c h1
    · rw [hD d h1] at h2; cases h2)] at this

/-- **In legacy mode, when the value of an argument changes, the client logs again, once per flush** (req debug.legacy-rerun): only the deep reads of the copy are untracked. An argument is the variable `x` of the component. `setSafe` is what
  an assignment `x = u` does, and also a mutation `x.k = e` (`u` is then the same object, which SafeEquals never finds equal, sec-safeequals). The reference implementation never logs again (sec-annex-f-debug-legacy). -/
theorem legacy_rerun (L : Last C .legacy s i t h0 σ0 l B h1) (hf : Follows C t.args) (hs : SrcsOk h0) (hd : DerOk s) (hR : ReadsAll C s) {a : Arg P} (ha : a ∈ t.args) {x : Nat} (hx : a.read = getVar x) (hlt : x < h0.nsrc)
    (n : Nat) {pre post : List (M P Unit)} {u : XJ P} (hm : Handlers (pre ++ setSafe C.E.O x u :: post)) (hne : safeEq C.E.O (.js u) ((acts C .legacy pre s).cur x) = false)
    (h : (flush C .legacy (n + 1) (acts C .legacy (pre ++ setSafe C.E.O x u :: post) s)).1 = none) : Again C .legacy n (pre ++ setSafe C.E.O x u :: post) s i 1 := by
  refine dep_rerun n hm hd hR L.tag L.live L.fresh h (var_dep L hf hs ha hx hlt) ?_
  have hk : Kept h0 h1 := by
    obtain ⟨σ1, r⟩ := L.run
    have := Kept.of (logged_within (s0 := ⟨startRun .effect h0, σ0⟩) r hf (.start hs)).1
    exact ⟨this.nsrc, this.inits, this.prx⟩
  have hk2 := (acts_kept (C := C) (md := .legacy) (fun m hm' => hm m (List.mem_append_left _ hm')) s).1
  have hlt' : x < (acts C .legacy pre s).h.nsrc := Nat.lt_of_lt_of_le hlt (Nat.le_trans hk.nsrc (Nat.le_trans L.kept.nsrc hk2.nsrc))
  have e : x < (endRun (acts C .legacy pre s).h).nsrc ∧ safeEq C.E.O (.js u) (M.resolve (endRun (acts C .legacy pre s).h) x ((acts C .legacy pre s).σ x)) = false := ⟨hlt', hne⟩
  show Prg.Changes _ _ _ (.peek x _)
  simp only [Prg.Changes, e, and_self, ite_true, or_false, true_and]
  show safeEq C.E.O (.js u) ((acts C .legacy pre s).σ x) = false
  cases hv : (acts C .legacy pre s).σ x with
  | unset => cases u <;> rfl
  | _ => have := hne; simp only [S.cur, M.resolve, hv] at this; exact this

end rerun

/-! ### The server (req debug.server) -/

mutual
/-- The debug tags that are rendered, in document order: those outside the branches that are not taken, and those in an `{#each}` block once for each item. -/
def shown (h : H P) : Node P → List (List (String × (H P → XJ P)))
  | .text _ => []
  | .el _ kids => shownL h kids
  | .cond c a b => if c h then shownL h a else shownL h b
  | .each items body els => if (items h).isEmpty then shownL h els else (items h).flatMap (fun v => shownL h (body v))
  | .debug args => [args]
def shownL (h : H P) : List (Node P) → List (List (String × (H P → XJ P)))
  | [] => []
  | n :: ns => shown h n ++ shownL h ns
end

mutual
/-- The template without its debug tags. -/
def strip : Node P → List (Node P)
  | .text s => [.text s]
  | .el t kids => [.el t (stripL kids)]
  | .cond c a b => [.cond c (stripL a) (stripL b)]
  | .each items body els => [.each items (fun v => stripL (body v)) (stripL els)]
  | .debug _ => []
def stripL : List (Node P) → List (Node P)
  | [] => []
  | n :: ns => strip n ++ stripL ns
end

theorem logged_append : ∀ a b : List (Out P), logged (a ++ b) = logged a ++ logged b
  | [], _ => rfl
  | .html _ :: a, b => logged_append a b
  | .debugger :: a, b => logged_append a b
  | .log o :: a, b => congrArg (o :: ·) (logged_append a b)

theorem markup_append : ∀ a b : List (Out P), markup (a ++ b) = markup a ++ markup b
  | [], b => by simp [markup]
  | .html s :: a, b => by simp [markup, markup_append a b, String.append_assoc]
  | .log o :: a, b => markup_append a b
  | .debugger :: a, b => markup_append a b

theorem calls_append : ∀ a b : List (Out P), calls (a ++ b) = calls a ++ calls b
  | [], _ => rfl
  | .html _ :: a, b => calls_append a b
  | .log o :: a, b => by simp [calls, calls_append a b]
  | .debugger :: a, b => by simp [calls, calls_append a b]

theorem logged_flatMap {α : Type} (f : α → List (Out P)) (g : α → List (List (PKey × XJ P))) (h : ∀ a, logged (f a) = g a) : ∀ l : List α, logged (l.flatMap f) = l.flatMap g
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.flatMap_cons, logged_append, h, logged_flatMap f g h l]

theorem calls_flatMap {α : Type} (f g : α → List (Out P)) (h : ∀ a, calls (f a) = g a) : ∀ l : List α, calls (l.flatMap f) = l.flatMap g
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.flatMap_cons, calls_append, h, calls_flatMap f g h l]

theorem markup_flatMap {α : Type} (f g : α → List (Out P)) (h : ∀ a, markup (f a) = markup (g a)) : ∀ l : List α, markup (l.flatMap f) = markup (l.flatMap g)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.flatMap_cons, markup_append, markup_append, h, markup_flatMap f g h l]

theorem renderL_append (h : H P) : ∀ a b : List (Node P), renderL h (a ++ b) = renderL h a ++ renderL h b
  | [], _ => by simp [renderL]
  | n :: a, b => by simp [renderL, renderL_append h a b]

mutual
theorem server_logs1 (h : H P) : ∀ n : Node P, logged (renderS h n) = (shown h n).map (fun args => objS h args [])
  | .text _ => rfl
  | .el _ kids => by simp only [renderS, logged, logged_append, List.append_nil, shown]; exact server_logs h kids
  | .cond c a b => by
    simp only [renderS, shown]
    split
    · exact server_logs h a
    · exact server_logs h b
  | .each items body els => by
    simp only [renderS, shown]
    split
    · exact server_logs h els
    · rw [logged_flatMap _ _ (fun v => server_logs h (body v)), List.map_flatMap]
  | .debug args => rfl
/-- **On the server a debug tag calls `console.log` once when it is rendered** (req debug.server), for any template: the calls are one for each debug tag that is rendered, in document order, with the object of the tag. -/
theorem server_logs (h : H P) : ∀ ns : List (Node P), logged (renderL h ns) = (shownL h ns).map (fun args => objS h args [])
  | [] => rfl
  | n :: ns => by simp only [renderL, logged_append, shownL, List.map_append, server_logs1 h n, server_logs h ns]
end

mutual
theorem server_markup1 (h : H P) : ∀ n : Node P, markup (renderS h n) = markup (renderL h (strip n))
  | .text s => by simp [strip, renderS, renderL, markup]
  | .el _ kids => by simp only [strip, renderS, renderL, markup, markup_append, List.append_nil, server_markup h kids]
  | .cond c a b => by
    simp only [strip, renderS, renderL, List.append_nil]
    split
    · exact server_markup h a
    · exact server_markup h b
  | .each items body els => by
    simp only [strip, renderS, renderL, List.append_nil]
    split
    · exact server_markup h els
    · exact markup_flatMap _ _ (fun v => server_markup h (body v)) _
  | .debug args => rfl
/-- **A debug tag adds nothing to the markup of the server** (req debug.server): the markup is that of the template without its debug tags. -/
theorem server_markup (h : H P) : ∀ ns : List (Node P), markup (renderL h ns) = markup (renderL h (stripL ns))
  | [] => rfl
  | n :: ns => by simp only [renderL, stripL, markup_append, renderL_append, server_markup1 h n, server_markup h ns]
end

mutual
theorem server_calls1 (h : H P) : ∀ n : Node P, calls (renderS h n) = (shown h n).flatMap (fun args => [.log (objS h args []), .debugger])
  | .text _ => rfl
  | .el _ kids => by simp only [renderS, calls, calls_append, List.append_nil, shown]; exact server_callsL h kids
  | .cond c a b => by
    simp only [renderS, shown]
    split
    · exact server_callsL h a
    · exact server_callsL h b
  | .each items body els => by
    simp only [renderS, shown]
    split
    · exact server_callsL h els
    · rw [calls_flatMap _ _ (fun v => server_callsL h (body v)), List.flatMap_assoc]
  | .debug args => rfl
theorem server_callsL (h : H P) : ∀ ns : List (Node P), calls (renderL h ns) = (shownL h ns).flatMap (fun args => [.log (objS h args []), .debugger])
  | [] => rfl
  | n :: ns => by simp only [renderL, calls_append, shownL, List.flatMap_append, server_calls1 h n, server_callsL h ns]
end

theorem objS_build (h : H P) : ∀ (args : List (String × (H P → XJ P))) (ps : List (PKey × XJ P)), objS h args ps = build ps (args.map (fun a => ⟨a.1, M.pure (a.2 h)⟩)) (args.map (fun a => (a.2 h, a.2 h)))
  | [], ps => rfl
  | a :: as, ps => objS_build h as _

/-- **The properties of the object that the server logs are the values of the arguments themselves** (req debug.server): one property for each argument, in order, named after it, whose value is the value of the argument, no snapshot of it. -/
theorem server_object (h : H P) (args : List (String × (H P → XJ P))) :
    ((args.map (·.1)).Nodup → objS h args [] = args.map (fun a => (PKey.str a.1, a.2 h))) ∧ ((objS h args []).map (·.1)).Nodup ∧ ∀ k, k ∈ (objS h args []).map (·.1) ↔ ∃ a ∈ args, k = .str a.1 := by
  rw [objS_build]
  refine ⟨fun hn => ?_, ?_⟩
  · rw [build_names _ _ _ (by simp) (by simpa [List.map_map, Function.comp_def] using hn) (by simp), List.zip_map']
    simp
  · obtain ⟨a, b⟩ := build_keys (args.map (fun a => (⟨a.1, M.pure (a.2 h)⟩ : Arg P))) (args.map (fun a => (a.2 h, a.2 h))) [] (by simp) (by simp)
    refine ⟨a, fun k => (b k).trans ⟨?_, ?_⟩⟩
    · rintro (h | ⟨x, h1, h2⟩)
      · cases h
      · obtain ⟨y, h3, rfl⟩ := List.mem_map.1 h1
        exact ⟨y, h3, h2⟩
    · rintro ⟨y, h1, h2⟩
      exact .inr ⟨_, List.mem_map_of_mem h1, h2⟩

end SvelteReactivity.Pkg10TemplateTags14
