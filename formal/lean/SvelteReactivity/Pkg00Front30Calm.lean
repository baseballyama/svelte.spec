/-
  Annex D.1, package 00-front-30: every evaluation of a derived or an expression of a template only evaluates (`Calm`), and every event
  handler and effect writes nothing but sources (`Acts`), whatever the program is and whatever values the signals have.

  * `Fi`: what a program over the signals does with the memory; `Fine` for an operation. It is kept by sequences, exceptions and `untrack`.
  * `evalN_fine`: every expression is `Fine`, if the functions of the host are (`HostOk`).
  * `inCell_calm`, `inCell_acts`: the programs that the store runs.

  Clause references: sec-get, sec-untrack, sec-updatederived, sec-checkmutation, sec-state-proxy-records.
-/
import SvelteReactivity.Pkg00Front30
import SvelteReactivity.Pkg00Front30Grow

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey setVarX proxySetX objSet objDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo)

/-! ## The worlds of these programs -/

/-- The worlds: a world is the memory in the memory cell. A number tells what a signal is, so a derived keeps its function. -/
def worlds (C : Cx) : Worlds (SV Prim) where
  good := fun c => ∃ h, c = .mem h ∧ Neat h
  grow := fun a b => ∀ h, a = .mem h → ∃ h', b = .mem h' ∧ Low h h'
  later := fun a b => ∀ h, a = .mem h → ∃ h', b = .mem h' ∧ Gro h h' ∧ Same h.objs.length h h'
  known := fun _ s => s ≠ 0
  der := fun _ s => derOf C s
  grow_refl := fun _ h e => ⟨h, e, .refl h⟩
  grow_trans := fun h k a e => by obtain ⟨b, e1, h1⟩ := h a e; obtain ⟨c, e2, h2⟩ := k b e1; exact ⟨c, e2, h1.trans h2⟩
  later_refl := fun _ h e => ⟨h, e, .refl h, .refl _ h⟩
  later_trans := fun h k a e => by
    obtain ⟨b, e1, h1, s1⟩ := h a e
    obtain ⟨c, e2, h2, s2⟩ := k b e1
    exact ⟨c, e2, h1.trans h2, s1.trans (s2.mono h1.objs)⟩
  later_grow := fun h a e => by obtain ⟨b, e1, h1, _⟩ := h a e; exact ⟨b, e1, h1.toLow⟩
  known_ne := id
  known_grow := fun _ h => h
  der_grow := fun _ _ => rfl

/-- The memory `h` of a program and the memory in the memory cell. -/
def Link (n : Nat) (c : SV Prim) (h : HH) : Prop := ∃ w, c = .mem w ∧ Neat w ∧ n ≤ w.objs.length ∧ Low w h

theorem Link.len {n : Nat} {c : SV Prim} {h : HH} (k : Link n c h) : n ≤ h.objs.length := by
  obtain ⟨w, -, -, h1, h2⟩ := k; exact Nat.le_trans h1 h2.objs

theorem Link.up {ro : Bool} {n : Nat} {c : SV Prim} {h h' : HH} (k : Link n c h) (hu : Up ro n h h') : Link n c h' := by
  obtain ⟨w, e, h0, h1, h2⟩ := k; exact ⟨w, e, h0, h1, h2.trans hu.1.toLow⟩

/-- What a program does that started with the memory `h`, while the memory cell holds `c`: at its end the memory has only grown, and so it
    has when it is written to the memory cell. With `ro` it writes no source, and the objects below `n` stay. -/
def Fi (C : Cx) (ro : Bool) (n : Nat) {α : Type} (h : HH) : SV Prim → Prg (SV Prim) (Res Prim α) → Prop
  | c, .ret r => Up ro n h r.mem ∧ Link n c r.mem
  | c, .get s k => s ≠ 0 ∧ ∀ v c', (worlds C).At s c c' → Fi C ro n h c' (k v)
  | c, .peek s k => (s = 0 → Fi C ro n h c (k c)) ∧ (s ≠ 0 → ∀ v c', (worlds C).At s c c' → Fi C ro n h c' (k v))
  | c, .set s v k => (s = 0 → (∃ h1, v = .mem h1 ∧ Up ro n h h1 ∧ Link n c h1) ∧ Fi C ro n h v k) ∧
      (s ≠ 0 → ro = false ∧ ∀ c', (worlds C).At s c c' → Fi C ro n h c' k)

theorem Fi.low {C : Cx} {ro : Bool} {n : Nat} {α : Type} {h h' : HH} (hu : Up ro n h h') : ∀ {p : Prg (SV Prim) (Res Prim α)} {c : SV Prim}, Fi C ro n h' c p → Fi C ro n h c p
  | .ret _, _, k => ⟨hu.trans k.1, k.2⟩
  | .get _ _, _, k => ⟨k.1, fun v c' hc => Fi.low hu (k.2 v c' hc)⟩
  | .peek _ _, _, k => ⟨fun e => Fi.low hu (k.1 e), fun e v c' hc => Fi.low hu (k.2 e v c' hc)⟩
  | .set _ _ _, _, k => ⟨fun e => by obtain ⟨⟨h1, a, b, d⟩, k⟩ := k.1 e; exact ⟨⟨h1, a, hu.trans b, d⟩, Fi.low hu k⟩, fun e => ⟨(k.2 e).1, fun c' hc => Fi.low hu ((k.2 e).2 c' hc)⟩⟩

/-- A sequence, if the second part does so from the memories that the first one leaves. -/
theorem Fi.seq {C : Cx} {ro : Bool} {n : Nat} {α β : Type} {f : α → MM β} {h : HH} : ∀ {p : Prg (SV Prim) (Res Prim α)} {c : SV Prim}, Fi C ro n h c p →
    (∀ a h' c, Up ro n h h' → Link n c h' → Fi C ro n h' c (f a h')) → Fi C ro n h c (p.bind (rest f))
  | .ret (.ok a h'), c, k, hf => Fi.low k.1 (hf a h' c k.1 k.2)
  | .ret (.err _ _), _, k, _ => k
  | .get _ _, _, k, hf => ⟨k.1, fun v c' hc => Fi.seq (k.2 v c' hc) hf⟩
  | .peek _ _, _, k, hf => ⟨fun e => Fi.seq (k.1 e) hf, fun e v c' hc => Fi.seq (k.2 e v c' hc) hf⟩
  | .set _ _ _, _, k, hf => ⟨fun e => ⟨(k.1 e).1, Fi.seq (k.1 e).2 hf⟩, fun e => ⟨(k.2 e).1, fun c' hc => Fi.seq ((k.2 e).2 c' hc) hf⟩⟩

/-- The operation does so from every memory. -/
def Fine (C : Cx) (ro : Bool) (n : Nat) {α : Type} (m : MM α) : Prop := ∀ h c, Neat h → Link n c h → Fi C ro n h c (m h)

theorem src_ne (s : Nat) : src s ≠ 0 := by unfold src; omega
theorem derOf_src (C : Cx) (s : Nat) : derOf C (src s) = none := by unfold derOf src; rw [ite_eq_right (by omega)]

namespace Fine
variable {C : Cx} {ro : Bool} {n : Nat} {α β : Type}

theorem pure (a : α) : Fine C ro n (M.pure a) := fun _ _ hh hl => ⟨.refl hh, hl⟩

theorem bindP {f : α → MM β} (hf : ∀ a, Fine C ro n (f a)) {h : HH} : ∀ {p : Prg (SV Prim) (Res Prim α)} {c : SV Prim}, Fi C ro n h c p → Fi C ro n h c (p.bind (rest f))
  | .ret (.ok a h'), c, k => Fi.low k.1 (hf a h' c k.1.2.1 k.2)
  | .ret (.err _ _), _, k => k
  | .get _ _, _, k => ⟨k.1, fun v c' hc => bindP hf (k.2 v c' hc)⟩
  | .peek _ _, _, k => ⟨fun e => bindP hf (k.1 e), fun e v c' hc => bindP hf (k.2 e v c' hc)⟩
  | .set _ _ _, _, k => ⟨fun e => ⟨(k.1 e).1, bindP hf (k.1 e).2⟩, fun e => ⟨(k.2 e).1, fun c' hc => bindP hf ((k.2 e).2 c' hc)⟩⟩

theorem bind {m : MM α} {f : α → MM β} (hf : ∀ a, Fine C ro n (f a)) (hm : Fine C ro n m) : Fine C ro n (M.bind m f) := fun h c hh hl => by
  rw [bind_rest]; exact bindP hf (hm h c hh hl)

theorem rawAt {m : MM α} {h : HH} {c : SV Prim} (hm : UA ro n h m) (hl : Link n c h) : Fi C ro n h c (raw m h) := by
  obtain ⟨h1, h2⟩ := hm
  unfold Pkg00Front30.raw
  generalize m h = p at h1 h2
  induction p generalizing c with
  | ret r => cases r <;> exact ⟨h1, hl.up h1⟩
  | get s k ih =>
    refine ⟨src_ne s, fun v c' hc => ?_⟩
    rw [hc.2.2 (derOf_src C s)]
    exact ih v hl (h1 v) fun e => h2 e v
  | peek s k ih =>
    refine ⟨fun e => absurd e (src_ne s), fun _ v c' hc => ?_⟩
    rw [hc.2.2 (derOf_src C s)]
    exact ih v hl (h1 v) fun e => h2 e v
  | set s v k ih =>
    refine ⟨fun e => absurd e (src_ne s), fun _ => ?_⟩
    cases ro with
    | true => exact (h2 rfl).elim
    | false =>
      refine ⟨rfl, fun c' hc => ?_⟩
      rw [hc.2.2 (derOf_src C s)]
      exact ih hl h1 fun e => by cases e

theorem raw {m : MM α} (hm : U ro n m) : Fine C ro n (raw m) := fun h _ hh hl => rawAt (hm h hh hl.len) hl

theorem ok (a : α) : Fine C ro n (okJ a) := pure _
theorem fin (x : Ab) : Fine C ro n (endJ x : J α) := pure _
theorem ban : Fine C ro n (banJ : J α) := pure _

theorem bindJ {m : J α} {f : α → J β} (hf : ∀ a, Fine C ro n (f a)) (hm : Fine C ro n m) : Fine C ro n (bindJ m f) :=
  bind (fun r => by cases r with | ok a => exact hf a | error x => exact fin x) hm

theorem alloc (r : Rec) : Fine C ro n (allocRec r) := fun h c hh hl => by
  obtain ⟨h1, -⟩ := (U.allocRec (ro := ro) (n := n) r) h hh hl.len
  exact ⟨h1, hl.up h1⟩

theorem throwN (name msg : String) : Fine C ro n (throwN name msg : J α) := bind (fun _ => fin _) (alloc _)
theorem typeErr : Fine C ro n (typeErr : J α) := throwN _ _

theorem lift {m : MM α} (hm : U ro n m) : Fine C ro n (lift m) :=
  bind (fun r => by rcases r with (_ | _ | _) | a <;> first | exact typeErr | exact throwN _ _ | exact ok _) (raw hm)

theorem withH {f : HH → J α} (hf : ∀ h, Fine C ro n (f h)) : Fine C ro n (withH f) := fun h c hh hl => hf h h c hh hl

theorem tryJ {m : J XV} {f : XV → J XV} (hf : ∀ a, Fine C ro n (f a)) (hm : Fine C ro n m) : Fine C ro n (tryJ m f) :=
  bind (fun r => by rcases r with (_ | _ | _) | a <;> first | exact hf _ | exact pure _) hm

theorem fnEnd {m : J XV} (hm : Fine C ro n m) : Fine C ro n (fnEnd m) := bind (fun r => by rcases r with (_ | _ | _) | a <;> exact pure _) hm

/-- The end of `untrack` (step 4 of sec-untrack). -/
def restore (h : HH) : Res Prim α → Prg (SV Prim) (Res Prim α)
  | .ok a h' => .ret (.ok a { h' with untrack := h.untrack })
  | .err e h' => .ret (.err e { h' with untrack := h.untrack })

theorem untrack_eq (m : MM α) (h : HH) : StateExt.untrack m h = (m { h with untrack := true }).bind (restore h) := by
  unfold StateExt.untrack; congr 1; funext r; cases r <;> rfl

/-- `untrack` changes flags only. -/
theorem untrack {m : MM α} (hm : Fine C ro n m) : Fine C ro n (StateExt.untrack m) := by
  intro h c hh hl
  have h0 := up_flags (ro := ro) (n := n) (h := h) (h' := { h with untrack := true }) hh rfl rfl rfl rfl
  have key : ∀ (p : Prg (SV Prim) (Res Prim α)) (c : SV Prim), Fi C ro n { h with untrack := true } c p → Fi C ro n h c (p.bind (restore h)) := by
    intro p
    induction p with
    | ret r =>
      intro c k
      cases r <;> exact ⟨(h0.trans k.1).trans (up_flags k.1.2.1 rfl rfl rfl rfl), k.2.up (up_flags (ro := ro) k.1.2.1 rfl rfl rfl rfl)⟩
    | get s k ih => exact fun c hk => ⟨hk.1, fun v c' hc => ih v c' (hk.2 v c' hc)⟩
    | peek s k ih => exact fun c hk => ⟨fun e => ih c c (hk.1 e), fun e v c' hc => ih v c' (hk.2 e v c' hc)⟩
    | set s v k ih =>
      exact fun c hk => ⟨fun e => by obtain ⟨⟨h1, a, b, d⟩, k⟩ := hk.1 e; exact ⟨⟨h1, a, h0.trans b, d⟩, ih v k⟩, fun e => ⟨(hk.2 e).1, fun c' hc => ih c' ((hk.2 e).2 c' hc)⟩⟩
  rw [untrack_eq]
  exact key _ c (hm _ c h0.2.1 (hl.up h0))

end Fine

/-- The memory after the read of a derived. -/
theorem up_resume {ro : Bool} {n : Nat} {h h' : HH} (hu : Gro h h' ∧ Neat h' ∧ Same h.objs.length h h') : Up ro n h (resume h h') := by
  have h1 : Up ro n h h' := ⟨hu.1, hu.2.1, fun _ => hu.2.2.keep⟩
  unfold resume backTo
  split
  · -- the fence is after all that the derived made, and starts after what was there
    refine ⟨⟨⟨hu.1.prx, Nat.le_trans hu.1.objs (by simp), hu.1.nsrc, hu.1.inits⟩, fun i hi => ?_⟩, ⟨hu.2.1.keys, hu.2.1.srcs⟩, fun _ i hi _ => ?_⟩
    · refine (bool_ext ?_).trans (hu.1.own i hi)
      rw [fenced_iff, fenced_iff]
      constructor
      · rintro ⟨j, lo, hj, h⟩
        by_cases hlt : j < h'.objs.length
        · exact ⟨j, lo, by rw [List.getElem?_append_left hlt] at hj; exact hj, h⟩
        · rw [List.getElem?_append_right (by omega)] at hj
          cases List.mem_singleton.mp (List.mem_of_getElem? hj); omega
      · rintro ⟨j, lo, hj, h⟩
        exact ⟨j, lo, by rw [List.getElem?_append_left (lt_of_getElem?_some hj)]; exact hj, h⟩
    · exact (List.getElem?_append_left (Nat.lt_of_lt_of_le hi hu.1.objs)).trans (hu.2.2 i hi)
  · exact h1.trans (up_flags hu.2.1 rfl rfl rfl rfl)

theorem low_resume (h h' : HH) : Low h' (resume h h') := by
  unfold resume backTo
  split
  · exact ⟨fun _ r hr => ⟨[], by simpa using hr⟩, by simp, Nat.le_refl _, fun _ _ => rfl⟩
  · exact ⟨fun _ r hr => ⟨[], by simpa using hr⟩, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem Fine.readD {C : Cx} {ro : Bool} {n : Nat} (a : Nat) : Fine C ro n (readD a) := by
  intro h c hh hl
  have hd : derS a ≠ 0 := by unfold derS; omega
  have key : ∀ v c', (worlds C).At (derS a) (.mem h) c' → Fi C ro n h c' (Prg.peek cell fun w => match w with
      | .mem h' => .ret (.ok (fromSV v) (resume h h'))
      | _ => .ret (.ok (.error .ban) h)) := by
    intro v c' ⟨h1, ⟨h', e, hg⟩, _⟩
    obtain ⟨h2, e2, hlw, hs⟩ := h1 h rfl
    rw [e] at e2; cases e2
    subst e
    have hr := up_resume (ro := ro) (n := n) ⟨hlw, hg, hs⟩
    exact ⟨fun _ => ⟨hr, h', rfl, hg, Nat.le_trans hl.len hlw.objs, low_resume h h'⟩, fun e => absurd rfl e⟩
  refine ⟨fun _ => ⟨⟨h, rfl, .refl hh, hl⟩, ?_⟩, fun e => absurd rfl e⟩
  split
  · exact ⟨fun e => absurd e hd, fun _ v c' hc => key v c' hc⟩
  · exact ⟨hd, fun v c' hc => key v c' hc⟩

/-- An assignment to a derived, whose function can run before (sec-assignderived), in a mode that may write. -/
theorem Fine.writeD {C : Cx} {n : Nat} (a : Nat) (v : XV) : Fine C false n (writeD a v) := by
  intro h c hh hl
  have hd : derS a ≠ 0 := by unfold derS; omega
  refine ⟨fun _ => ⟨⟨h, rfl, .refl hh, hl⟩, fun e => absurd e hd, fun _ => ⟨rfl, fun c' ⟨h1, ⟨h', e, hg⟩, _⟩ => ?_⟩⟩, fun e => absurd rfl e⟩
  obtain ⟨h2, e2, hlw, hs⟩ := h1 h rfl
  rw [e] at e2; cases e2
  subst e
  have hr := up_resume (ro := false) (n := n) ⟨hlw, hg, hs⟩
  exact ⟨fun _ => ⟨hr, h', rfl, hg, Nat.le_trans hl.len hlw.objs, low_resume h h'⟩, fun e => absurd rfl e⟩

/-! ## Every expression -/

/-- A last step that only returns its argument is none. -/
theorem prg_ret {α : Type} {f : α → Prg (SV Prim) α} (hf : f = .ret) : ∀ p : Prg (SV Prim) α, p.bind f = p := by
  subst hf
  intro p
  induction p with
  | ret _ => rfl
  | get _ k ih => simp only [Prg.bind, ih]
  | peek _ k ih => simp only [Prg.bind, ih]
  | set _ _ k ih => simp only [Prg.bind, ih]

/-- The mode of the context. -/
def Mode (C : Cx) (ro : Bool) (n : Nat) : Prop := C.base = if ro then some n else none

/-- **What a program must know about the host**: a function of the host reads and changes the memory only through the operations of the
    language, and in a derived or an expression of the template it writes no state and changes no object that existed before
    (sec-checkmutation). Without this no evaluation can be repeated. -/
def HostOk (C : Cx) : Prop := ∀ ro n f vs, U ro n (C.host f vs)

section eval
variable {C : Cx} {ro : Bool} {n : Nat} (hC : Mode C ro n) {α : Type}
include hC

theorem Fine.rw {m : J α} (hm : ro = false → Fine C ro n m) : Fine C ro n (C.rw m) := by
  unfold Cx.rw
  cases ro with
  | true => rw [show C.base = some n from hC]; exact .ban
  | false => rw [show C.base = none from hC]; exact hm rfl

theorem Fine.onto {β : Type} {a : Nat} {m : MM β} {f : β → J α} (hm : ∀ h, Neat h → (ro = true → Own n h a = true) → UA ro n h m) (hf : ∀ b, Fine C ro n (f b)) :
    Fine C ro n (C.onto a (Pkg00Front30.bindJ (Pkg00Front30.lift m) f)) := by
  intro h c hh hl
  unfold Cx.onto Pkg00Front30.withH
  dsimp only
  split
  · rename_i hmay
    unfold Pkg00Front30.bindJ
    rw [bind_rest, Pkg00Front30.lift, bind_rest]
    refine Fine.bindP (fun r => ?_) (Fine.bindP (fun r => ?_) (Fine.rawAt (hm h hh fun e => ?_) hl))
    · cases r with | ok a => exact hf a | error x => exact .fin x
    · rcases r with (_ | _ | _) | a <;> first | exact Fine.typeErr | exact Fine.throwN _ _ | exact Fine.ok _
    · subst e
      unfold Cx.may at hmay
      rw [show C.base = some n from hC] at hmay
      exact hmay
  · exact Fine.ban h c hh hl

theorem Fine.onto' {a : Nat} {m : MM α} (hm : ∀ h, Neat h → (ro = true → Own n h a = true) → UA ro n h m) : Fine C ro n (C.onto a (Pkg00Front30.lift m)) := by
  have : Pkg00Front30.lift m = Pkg00Front30.bindJ (Pkg00Front30.lift m) okJ := by
    funext h
    unfold Pkg00Front30.bindJ
    rw [bind_rest, prg_ret]
    funext r
    rcases r with ⟨_ | _, _⟩ | _ <;> rfl
  rw [this]
  exact Fine.onto hC hm fun _ => .ok _

omit hC in
theorem Fine.withSig {v : Option XV} {f : Nat → J α} (hf : ∀ s, Fine C ro n (f s)) : Fine C ro n (withSig v f) := by
  refine .withH fun h => ?_
  split
  · split
    · exact hf _
    · exact .ban
  · exact .ban

omit hC in
theorem Fine.withDer (v : Option XV) : Fine C ro n (withDer v) := by
  unfold Pkg00Front30.withDer
  split
  · exact .readD _
  · exact .ban

end eval

theorem u_setSafe {n : Nat} (s : Nat) (v : SV Prim) : U false n (setSafe s v) := by
  refine fun h hh _ => ⟨fun cur => ?_, fun e => by cases e⟩
  dsimp only
  split
  · exact .refl hh
  · exact .refl hh

theorem u_asgVar {C : Cx} {n : Nat} (s : Nat) (raw : Bool) (v : XV) : U false n (asgVar C s raw v) := by
  unfold asgVar
  split
  · exact .bind (fun _ => .pure _) (u_setSafe _ _)
  · exact u_setVarX _ _ _

theorem Fine.setDer {C : Cx} {n : Nat} (v : Option XV) (w : XV) : Fine C false n (setDer v w) := by
  unfold Pkg00Front30.setDer
  split
  · exact .writeD _ _
  · exact .ban

theorem Fine.withCell {C : Cx} {ro : Bool} {n : Nat} {α : Type} {v : Option XV} {f : Nat → Option XV → J α} (hf : ∀ a w, Fine C ro n (f a w)) : Fine C ro n (withCell v f) := by
  unfold Pkg00Front30.withCell
  split
  · exact .withH fun _ => hf _ _
  · exact .ban

theorem Fine.loopJ {C : Cx} {ro : Bool} {n : Nat} {c b : J XV} (hc : Fine C ro n c) (hb : Fine C ro n b) : ∀ m, Fine C ro n (loopJ c b m)
  | 0 => .ban
  | m + 1 => by
    have := Fine.loopJ hc hb m
    unfold Pkg00Front30.loopJ
    refine .bindJ (fun v => ?_) hc
    split
    · exact .bindJ (fun _ => this) hb
    · exact .ok _

theorem Fine.labJ {C : Cx} {ro : Bool} {n l : Nat} {m : J XV} (hm : Fine C ro n m) : Fine C ro n (labJ l m) := by
  refine .bind (fun r => ?_) hm
  rcases r with (_ | _ | _ | _) | a <;> dsimp only <;> first | exact .fin _ | exact .ok _ | (split <;> first | exact .ok _ | exact .fin _)

theorem Fine.finJ {C : Cx} {ro : Bool} {n : Nat} {m b : J XV} (hm : Fine C ro n m) (hb : Fine C ro n b) : Fine C ro n (finJ m b) := by
  refine .bind (fun r => ?_) hm
  rcases r with (_ | _ | _ | _) | a <;> dsimp only <;> first | exact .ban | exact .bindJ (fun _ => .fin _) hb | exact .bindJ (fun _ => .ok _) hb

/-- Closes `Fine` of a composite operation: sequences, branches, the steps, and the hypotheses. -/
syntax "fine_auto" : tactic
macro_rules
  | `(tactic| fine_auto) => `(tactic| repeat' (first
      | with_reducible exact Fine.ok _
      | with_reducible exact Fine.fin _
      | with_reducible exact Fine.ban
      | with_reducible exact Fine.typeErr
      | with_reducible exact Fine.throwN _ _
      | with_reducible exact Fine.withDer _
      | with_reducible exact Fine.lift (u_asgVar _ _ _)
      | with_reducible exact Fine.setDer _ _
      | with_reducible exact Fine.lift (u_vGet _ _)
      | with_reducible exact Fine.lift (u_vHas _ _)
      | with_reducible exact Fine.lift (u_vKeys _)
      | with_reducible exact Fine.lift (u_getVar _)
      | with_reducible exact Fine.lift (u_snapshot _ _ _)
      | ((with_reducible refine Fine.lift (U.allocObj _ ?_)); intro _ e; cases e; done)
      | with_reducible exact Fine.lift (U.allocRec _)
      | with_reducible exact Fine.lift (u_setVarX _ _ _)
      | with_reducible exact Fine.lift (u_stateVar _ _)
      | with_reducible exact Fine.lift (u_pdelete _ _)
      | with_reducible exact Fine.lift (u_proxySetX _ _ _)
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 3) only [*]
      | (with_reducible apply Fine.bindJ; intro _)
      | (with_reducible apply Fine.withH; intro _)
      | (with_reducible apply Fine.withSig; intro _)
      | (with_reducible apply Fine.withCell; intro _ _)
      | with_reducible apply Fine.loopJ
      | with_reducible apply Fine.labJ
      | with_reducible apply Fine.finJ
      | (with_reducible refine Fine.rw ‹_› fun e => ?_; subst e)
      | with_reducible exact Fine.onto' ‹_› fun _ hh hi => u_setEls hh hi _
      | with_reducible exact Fine.onto' ‹_› fun _ hh hi => u_objSet hh hi _ _
      | with_reducible exact Fine.onto' ‹_› fun _ hh hi => u_objDel hh hi _
      | ((with_reducible refine Fine.onto ‹_› (fun _ hh hi => u_objSet hh hi _ _) fun _ => ?_))
      | with_reducible apply Fine.fnEnd
      | (with_reducible apply Fine.tryJ; intro _)
      | with_reducible apply Fine.untrack
      | split))

section eval2
variable {C : Cx} {ro : Bool} {n : Nat} (hC : Mode C ro n)

theorem fine_keysV (o : XV) : Fine C ro n (keysV o) := by
  unfold keysV; fine_auto

theorem fine_isArr (o : XV) : Fine C ro n (isArr o) := by
  unfold isArr; fine_auto

theorem fine_arrJ (vs : List XV) : Fine C ro n (arrJ vs) := by
  unfold arrJ; fine_auto

theorem fine_newDer (c : Nat) (ρ : Scope) : Fine C ro n (newDer c ρ) := by
  unfold newDer; fine_auto

theorem fine_hasV (o : XV) (k : PKey) : Fine C ro n (hasV C o k) := by
  unfold hasV; fine_auto

theorem fine_declC (x : Nat) (v : XV) (ρ : Scope) : Fine C ro n (declC x v ρ) := by
  unfold declC; fine_auto

theorem fine_instV (v c : XV) : Fine C ro n (instV C v c) := by
  unfold instV; fine_auto

theorem fine_onlyP (r : XV) : Fine C ro n (onlyP r) := by
  unfold onlyP; fine_auto

theorem fine_primS (p : Option Prim) : Fine C ro n (primS p) := by
  unfold primS; fine_auto

include hC in
theorem fine_delV (o : XV) (k : PKey) : Fine C ro n (delV C o k) := by
  unfold delV; fine_auto

include hC in
theorem fine_declS (raw : Bool) (x : Nat) (v : XV) (ρ : Scope) : Fine C ro n (declS C raw x v ρ) := by
  unfold declS; fine_auto

theorem fine_halfJ (ρ : Scope) (k : PKey) (f : Option Nat) : Fine C ro n (halfJ ρ k f) := by
  cases f <;> (unfold halfJ; fine_auto)

theorem fine_memJ (ρ : Scope) (m : MemK) : Fine C ro n (memJ ρ m) := by
  have := @fine_halfJ C ro n
  cases m <;> (unfold memJ; fine_auto)

theorem fine_memsJ (ρ : Scope) : ∀ ms, Fine C ro n (memsJ ρ ms)
  | [] => .ok _
  | (k, f) :: ms => by
    have := fine_memsJ ρ ms; have := @fine_memJ C ro n
    unfold memsJ; fine_auto

theorem fine_sigsJ : ∀ fs, Fine C ro n (sigsJ fs)
  | [] => .ok _
  | (_, .plain, _) :: fs => fine_sigsJ fs
  | (k, .state _ _, _) :: fs => by
    have := fine_sigsJ fs
    unfold sigsJ; fine_auto
  | (k, .der _ _, _) :: fs => by
    have := fine_sigsJ fs
    unfold sigsJ; fine_auto

variable {ev : Run} (hev : ∀ e ρ, Fine C ro n (ev e ρ))
include hev

theorem fine_appE (f this : XV) (vs : List XV) : Fine C ro n (appE ev f this vs) := hev _ _

theorem fine_useG (this v : XV) : Fine C ro n (useG ev this v) := by
  have := fine_appE hev
  unfold useG; fine_auto

theorem fine_getV (o : XV) (k : PKey) : Fine C ro n (getV C ev o k) := by
  have := fine_useG hev
  unfold getV; fine_auto

include hC in
theorem fine_useS (this w v : XV) {own : J Unit} (ho : Fine C ro n own) : Fine C ro n (useS C ev this w v own) := by
  have := fine_appE hev
  unfold useS; fine_auto

include hC in
theorem fine_setV (o : XV) (k : PKey) (v : XV) : Fine C ro n (setV C ev o k v) := by
  have := fun this w v => @fine_useS C ro n hC ev hev this w v
  unfold setV; fine_auto
  all_goals exact this _ _ _ (by fine_auto)

theorem fine_supV (home this : XV) (k : PKey) : Fine C ro n (supV C ev home this k) := by
  have := fine_useG hev
  unfold supV; fine_auto

theorem fine_readAll (o : XV) : ∀ ks, Fine C ro n (readAll C ev o ks)
  | [] => .ok _
  | k :: ks => by
    have := fine_readAll o ks; have := fine_getV hev o
    unfold readAll; fine_auto

theorem fine_lenV (o : XV) : Fine C ro n (lenV C ev o) := by
  have := fine_getV hev o
  unfold lenV; fine_auto

theorem fine_itemsA (o : XV) : ∀ f i, Fine C ro n (itemsA C ev o f i)
  | 0, _ => .ban
  | f + 1, i => by
    have := fine_itemsA o f (i + 1); have := fine_getV hev o; have := fine_lenV hev o
    unfold itemsA; fine_auto

theorem fine_drain (it nx : XV) : ∀ f m, Fine C ro n (drain C ev it nx f m)
  | 0, _ => .ban
  | f + 1, m => by
    have := fine_drain it nx f; have := fine_getV hev; have := fine_appE hev
    rcases m with _ | _ | m <;> (simp only [drain]; fine_auto)

theorem fine_itemsV (m : Option Nat) (v : XV) : Fine C ro n (itemsV C ev m v) := by
  have := fine_itemsA hev; have := @fine_isArr C ro n; have := fine_drain hev; have := fine_getV hev; have := fine_appE hev
  unfold itemsV; fine_auto

theorem fine_dflt (d : Option Ex) (ρ : Scope) (v : XV) : Fine C ro n (dflt ev d ρ v) := by
  unfold dflt; fine_auto

include hC in
theorem fine_matchP (f : Nat) : ∀ (p : Pt) (v : XV) (ρ : Scope), Fine C ro n (matchP C f ev p v ρ)
  | .done, _, _ => .ok _
  | .var _, _, _ => .ok _
  | .cell x, v, ρ => fine_declC x v ρ
  | .sig raw x, v, ρ => fine_declS hC raw x v ρ
  | .prop k d p q, v, ρ => by
    have := fine_matchP f p; have := fine_matchP f q; have := fine_getV hev v; have := fine_dflt hev
    simp only [matchP]; fine_auto
  | .elem i d p q, v, ρ => by
    have := fine_matchP f p; have := fine_matchP f q; have := fine_getV hev v; have := fine_dflt hev; have := fine_lenV hev v
    simp only [matchP]; fine_auto
  | .restO used p, v, ρ => by
    have := fine_matchP f p; have := @fine_keysV C ro n v; have := fine_readAll hev v
    simp only [matchP]; fine_auto
  | .restA i p, v, ρ => by
    have := fine_matchP f p; have := fine_itemsA hev v; have := @fine_arrJ C ro n
    simp only [matchP]; fine_auto
  | .iter m p, v, ρ => by
    have := fine_matchP f p; have := fine_itemsV hev m v; have := @fine_arrJ C ro n; have := @fine_isArr C ro n
    simp only [matchP]; fine_auto

include hC in
theorem fine_bindArgs (f : Nat) : ∀ (ps : List (Pt × Option Ex)) (r : Option Nat) (vs : List XV) (ρ : Scope), Fine C ro n (bindArgs C f ev ps r vs ρ)
  | [], none, _, _ => .ok _
  | [], some x, vs, ρ => by have := @fine_arrJ C ro n; unfold bindArgs; fine_auto
  | (p, d) :: ps, r, vs, ρ => by
    have := fine_bindArgs f ps r; have := fine_matchP hC hev f; have := fine_dflt hev
    unfold bindArgs; fine_auto

include hC in
theorem fine_callF (f c : Nat) (ρ : Scope) (this : XV) (vs : List XV) : Fine C ro n (callF C f ev c ρ this vs) := by
  have := fine_bindArgs hC hev f
  unfold callF; dsimp only; refine .fnEnd (.bindJ (fun _ => hev _ _) (this _ _ _ _))

include hC in
theorem fine_callV (f : Nat) (g this : XV) (vs : List XV) : Fine C ro n (callV C f ev g this vs) := by
  have := fine_callF hC hev f
  unfold callV; fine_auto

include hC in
theorem fine_stdStr (f : Nat) (v : XV) : Fine C ro n (stdStr C f ev v) := by
  have := fine_callF hC hev f; have := @fine_onlyP C ro n
  unfold stdStr; fine_auto

theorem fine_tryP (v : XV) (k : PKey) {a b : J (Option Prim)} (ha : Fine C ro n a) (hb : Fine C ro n b) : Fine C ro n (tryP C ev v k a b) := by
  have := fine_getV hev; have := fine_appE hev; have := @fine_onlyP C ro n
  unfold tryP; fine_auto

include hC in
theorem fine_primV (f : Nat) (hint : String) (v : XV) : Fine C ro n (primV C f ev hint v) := by
  have h1 := fine_getV hev v; have h2 := fine_appE hev; have h3 := @fine_onlyP C ro n; have h4 := fine_stdStr hC hev f v
  have h5 := fun k a b => @fine_tryP C ro n ev hev v k a b
  have h6 : Fine C ro n (typeErr : J (Option Prim)) := .typeErr
  unfold primV; dsimp only; fine_auto
  all_goals first
    | exact h5 _ _ _ h4 (h5 _ _ _ h6 h6)
    | exact h5 _ _ _ (h5 _ _ _ h4 h6) (h5 _ _ _ h4 h6)

include hC in
theorem fine_strV (f : Nat) (v : XV) : Fine C ro n (strV C f ev v) := by
  have := fine_primV hC hev f; have := @fine_primS C ro n
  unfold strV; fine_auto

include hC in
theorem fine_keyV (f : Nat) (v : XV) : Fine C ro n (keyV C f ev v) := by
  have := fine_primV hC hev f; have := @fine_primS C ro n
  unfold keyV; fine_auto

include hC in
theorem fine_looseV (f : Nat) (a b : XV) : Fine C ro n (looseV C f ev a b) := by
  have := fine_primV hC hev f
  unfold looseV; fine_auto

include hC in
theorem fine_binV (f : Nat) (op : String) (a b : XV) : Fine C ro n (binV C f ev op a b) := by
  have := fine_primV hC hev f; have := fine_looseV hC hev f; have := @fine_instV C ro n
  unfold binV; dsimp only; fine_auto

include hC in
theorem fine_unV (f : Nat) (op : String) (v : XV) : Fine C ro n (unV C f ev op v) := by
  have := fine_primV hC hev f
  unfold unV; fine_auto

theorem fine_listV (f : Nat) (ρ : Scope) : ∀ es, Fine C ro n (listV C f ev ρ es)
  | [] => .ok _
  | (sp, e) :: es => by
    have := fine_listV f ρ es; have := fine_itemsV hev
    unfold listV; fine_auto

include hC in
theorem fine_propsV (f : Nat) (ρ : Scope) : ∀ kvs acc, Fine C ro n (propsV C f ev ρ kvs acc)
  | [], _ => .ok _
  | (some k, e) :: r, acc => by
    have := fine_propsV f ρ r; have := fine_keyV hC hev f
    unfold propsV; fine_auto
  | (none, e) :: r, acc => by
    have := fine_propsV f ρ r; have := @fine_keysV C ro n; have := fine_readAll hev
    unfold propsV; fine_auto

include hC in
theorem fine_fieldsJ (a : Nat) (ρ : Scope) : ∀ fs, Fine C ro n (fieldsJ C ev a ρ fs)
  | [] => .ok _
  | (k, .plain, e) :: fs => by
    have := fine_fieldsJ a ρ fs
    unfold fieldsJ; fine_auto
  | (k, .state raw slot, e) :: fs => by
    have := fine_fieldsJ a ρ fs
    have h3 : ∀ f, ro = false → Fine C ro n (lift (setEls a f)) := fun f e => .lift fun _ hh _ => u_setEls hh (fun h => by rw [e] at h; cases h) f
    unfold fieldsJ
    refine .bindJ (fun _ => .bindJ (fun _ => this) (.rw hC fun e => ?_)) (hev _ _)
    refine .bindJ (fun _ => h3 _ e) (.lift ?_)
    subst e; exact u_stateVar _ _
  | (k, .der slot code, e) :: fs => by
    have := fine_fieldsJ a ρ fs
    have h3 : ∀ f, ro = false → Fine C ro n (lift (setEls a f)) := fun f e => .lift fun _ hh _ => u_setEls hh (fun h => by rw [e] at h; cases h) f
    unfold fieldsJ
    exact .bindJ (fun _ => this) (.rw hC fun e => .bindJ (fun _ => h3 _ e) (fine_newDer _ _))

theorem fine_parentJ (ρ : Scope) (e : Option Ex) : Fine C ro n (parentJ ev ρ e) := by
  cases e <;> (unfold parentJ; fine_auto)

include hC in
theorem fine_clsJ (c : Nat) (ρ : Scope) : Fine C ro n (clsJ C ev c ρ) := by
  have := fine_parentJ hev; have := @fine_memsJ C ro n; have := @fine_sigsJ C ro n; have := fine_fieldsJ hC hev
  unfold clsJ; dsimp only; fine_auto

include hC in
theorem fine_ownF (c t : XV) : Fine C ro n (ownF C ev c t) := by
  have := fine_fieldsJ hC hev
  unfold ownF; fine_auto

include hC in
theorem fine_constrJ (f : Nat) (t : XV) (vs : List XV) : ∀ m c, Fine C ro n (constrJ C f ev m c t vs)
  | 0, _ => .ban
  | m + 1, c => by
    have := fine_constrJ f t vs m; have := fine_ownF hC hev; have := fine_callF hC hev f
    unfold constrJ; fine_auto

include hC in
theorem fine_newV (f : Nat) (c : XV) (vs : List XV) : Fine C ro n (newV C f ev c vs) := by
  have := fine_constrJ hC hev f
  unfold newV; fine_auto

include hC in
theorem fine_supC (f : Nat) (home this : XV) (vs : List XV) : Fine C ro n (supC C f ev home this vs) := by
  have := fine_constrJ hC hev f; have := fine_ownF hC hev
  unfold supC; dsimp only; fine_auto

include hC in
theorem fine_callM (f : Nat) (o : XV) (k : PKey) (vs : List XV) : Fine C ro n (callM C f ev o k vs) := by
  have := fine_callF hC hev f; have := fine_callV hC hev f; have := fine_getV hev
  unfold callM; fine_auto

end eval2

theorem fine_log {C : Cx} {ro : Bool} {n : Nat} (f : HH → List String) : Fine C ro n (fun h => .ret (.ok (.ok .undef) { h with log := f h }) : J XV) := fun _ _ hh hl =>
  ⟨up_flags hh rfl rfl rfl rfl, hl.up (up_flags (ro := ro) hh rfl rfl rfl rfl)⟩

set_option maxHeartbeats 1000000 in
/-- **Every evaluation leaves what existed as it was** (sec-checkmutation, sec-state-proxy-records): for every expression, every scope, every
    bound and every value of the signals. In the mode of a derived or of the template it writes no state. -/
theorem evalN_fine {C : Cx} {ro : Bool} {n : Nat} (hC : Mode C ro n) (hH : HostOk C) : ∀ (f : Nat) (e : Ex) (ρ : Scope), Fine C ro n (evalN C f e ρ)
  | 0, _, _ => .throwN _ _
  | f + 1, e, ρ => by
    have ih := evalN_fine hC hH f
    have := fine_getV ih; have := fine_setV hC ih; have := fine_delV hC; have := @fine_hasV C ro n; have := @fine_keysV C ro n
    have := @fine_declC C ro n; have := fine_declS hC; have := fine_matchP hC ih f; have := @fine_arrJ C ro n; have := @fine_newDer C ro n
    have := fine_listV ih f ρ; have := fine_propsV hC ih f ρ; have := fine_keyV hC ih f; have := fine_clsJ hC ih; have := @fine_memJ C ro n ρ
    have := fine_supV ih; have := fine_supC hC ih f
    have := fine_callV hC ih f; have := fine_callM hC ih f; have := fine_newV hC ih f; have := fine_unV hC ih f; have := fine_binV hC ih f; have := fine_strV hC ih f
    have hhost : ∀ f vs, Fine C ro n (lift (C.host f vs)) := fun f vs => .lift (hH ro n f vs)
    have := @fine_log C ro n
    cases e <;> (simp only [evalN]; fine_auto)

end SvelteReactivity.Pkg00Front30
