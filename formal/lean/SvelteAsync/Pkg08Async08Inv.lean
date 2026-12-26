/-
  Annex D.9 (SvelteAsync), work package 08-async-08: the invariants of the machine.

  * `Path`: the runs of the code of an instance script, given as the list of its actions. It says what the statements
    of a script do when every `await` is followed by its value (sec-runscriptsteps).
  * `Good`: when an entry of the log is justified by the entries before it. `J`: every entry is, and the state of
    the runtime is the one that the log describes.
  * `K`: what each script has done is a path of its code, and what remains is held by one thread.
-/
import SvelteAsync.Pkg08Async08Lemmas

namespace SvelteAsync.Pkg08Async08

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The runs of a script -/

/-- How a run of a script ends: at the end of the script, at an `await`, given what follows it and the values that the
  `await` can have, or with an exception. -/
inductive End (V : Type) where
  | fin (r : Ref V)
  | susp (g : Frame V) (R : Ref V → Prop)
  | err (e : Er V)

/-- `Path late s as e`: the statements `s` of the top level of a script do the actions `as` and end with `e`, whatever is
  read. `late` says that the synchronous initialisation of the component has ended (async.script.set-context): then
  `setContext` throws, before it does not. A script never has an async derived refused, and `getContext` never throws.
  The value of `await load(p)` is a value, that of a declaration `$derived(await ...)` is the async derived that it created, and
  that of `await f()` is one that the code `f` can return (`Returns`). -/
inductive Path : Bool → Code V → List (Act V) → End V → Prop where
  | ret {b r} : Path b (.ret r) [.done r] (.fin r)
  | say {b v k as e} : Path b k as e → Path b (.say v k) (.say v :: as) e
  | fail {b v} : Path b (.fail v) [.throw (.user v)] (.err (.user v))
  | read {b r k v as e} : Path b (k v) as e → Path b (.read r k) (.read r v :: as) e
  | expose {b x r k as e} : Path b k as e → Path b (.expose x r k) (.expose x r :: as) e
  | getCtx {b key k r as e} : Path b (k r) as e → Path b (.getCtx key k) (.getCtx key r :: as) e
  | setCtx {key v k as e} : Path false k as e → Path false (.setCtx key v k) (.setCtx key v :: as) e
  | setLate {key v k} : Path true (.setCtx key v k) [.throw .setCtx] (.err .setCtx)
  | await {b p k} : Path b (.await p k) [.start (p, none)] (.susp (fun r => k r.plain) (fun r => ∃ v, r = .val v))
  | awaited {b p k v as e} : Path true (k v) as e → Path b (.await p k) (.start (p, none) :: .got (.val v) :: as) e
  | der {b p dep k d q} : q.1 = p → Path b (.der p dep k) [.derNew d q] (.susp k (fun r => r = .der d))
  | derived {b p dep k d q as e} : q.1 = p → Path true (k (.der d)) as e → Path b (.der p dep k) (.derNew d q :: .got (.der d) :: as) e
  | call {b f k as e} : Path b k as e → Path b (.call f k) (.call :: as) e
  | awaitCall {b f k} : Path b (.awaitCall f k) [.callA] (.susp k (Returns f))
  | called {b f k r as e} : Returns f r → Path true (k r) as e → Path b (.awaitCall f k) (.callA :: .got r :: as) e

/-- A run goes on with the value of the `await` at which it is suspended. -/
theorem Path.resume {b : Bool} {s : Code V} {as : List (Act V)} {g : Frame V} {R : Ref V → Prop} (h : Path b s as (.susp g R)) {r : Ref V} (hr : R r) {bs : List (Act V)} {e : End V}
    (h2 : Path true (g r) bs e) : Path b s (as ++ .got r :: bs) e := by
  generalize he : End.susp g R = e' at h
  induction h with
  | ret => cases he
  | fail => cases he
  | setLate => cases he
  | say _ ih => exact .say (ih he)
  | read _ ih => exact .read (ih he)
  | expose _ ih => exact .expose (ih he)
  | getCtx _ ih => exact .getCtx (ih he)
  | setCtx _ ih => exact .setCtx (ih he)
  | call _ ih => exact .call (ih he)
  | await => cases he; obtain ⟨v, rfl⟩ := hr; exact .awaited h2
  | der hq => cases he; cases hr; exact .derived hq h2
  | awaitCall => cases he; exact .called hr h2
  | awaited _ ih => exact .awaited (ih he)
  | derived hq _ ih => exact .derived hq (ih he)
  | called hf _ ih => exact .called hf (ih he)

/-- A run has at least one action. -/
theorem Path.ne {b : Bool} {s : Code V} {as : List (Act V)} {e : End V} (h : Path b s as e) : as ≠ [] := by
  cases h <;> simp

/-! ## The justification of the log -/

/-- The component contexts of a component and of its ancestors, from the inside (sec-context): the component `a` is a
  child of the component `c` when the node of the template of `c` that is a component element for `a` was created. -/
inductive Anc (P : Prog V) (l : List (Ent V)) : Nat → List Nat → Prop where
  | root : Anc P l 0 [0]
  | child {c a i : Nat} {ch needs : List Nat} : Anc P l c ch → (P.items c)[i]? = some (.child a needs) → .place c i ∈ l →
      Anc P l a (a :: ch)

theorem Anc.mono {P : Prog V} {l l' : List (Ent V)} (h : ∀ e ∈ l, e ∈ l') {c : Nat} {ch : List Nat} (a : Anc P l c ch) : Anc P l' c ch := by
  induction a with
  | root => exact .root
  | child _ h1 h2 ih => exact .child ih h1 (h _ h2)

theorem Anc.append {P : Prog V} {l l' : List (Ent V)} {c : Nat} {ch : List Nat} (a : Anc P l c ch) : Anc P (l ++ l') c ch :=
  a.mono (fun _ he => List.mem_append_left _ he)

/-- The value with which a script goes on after its last action: the fulfillment value of the promise that it awaits,
  the async derived that it created, whose expression has been fulfilled, or the value that a function has returned after the
  script called it. -/
def Prov (l : List (Ent V)) (c : Nat) (r : Ref V) : Prop :=
  match lastOf (sactOf c) l with
  | some (.start q) => ∃ v, r = .val v ∧ .settle q (.ok v) ∈ l
  | some (.derNew d q) => r = .der d ∧ ∃ v q', q'.1 = q.1 ∧ .settle q' (.ok v) ∈ l
  | some .callA => DoneAfter l c r
  | _ => False

/-- Whether an action follows from the log before it. -/
def GoodAct (P : Prog V) (l : List (Ent V)) (t : Tag) : Act V → Prop
  | .getCtx key r => t.pos ≠ .lost ∧ ∃ ch, Anc P l t.own ch ∧ r = ctxAt l ch key
  | .setCtx _ _ => t.pos ≠ .lost ∧ (∀ r, .got r ∉ sacts t.own l) ∧ ∀ i, .place t.own i ∉ l
  | .derNew _ _ => P.srv = true ∨ t.pos = .step t.own
  | .got r => t.kind = .script → Prov l t.own r
  | .throw .orphan => P.srv = false ∧ t.pos ≠ .step t.own
  | .throw .outside => t.pos = .lost
  | _ => True

/-- The position fits the component, and a script never runs without its context. -/
def TagOk (t : Tag) : Prop :=
  match t.pos with
  | .pre c => c = t.own
  | .step c => c = t.own
  | .lost => t.kind ≠ .script

/-- Whether an entry follows from the log before it. -/
def Good (P : Prog V) (l : List (Ent V)) : Ent V → Prop
  | .act t a => TagOk t ∧ GoodAct P l t a
  | .place c i => ∃ it, (P.items c)[i]? = some it ∧ ∀ x ∈ it.needs, ∃ r, lastOf (expOf c x) l = some r
  | .settle q _ => ∀ r, .settle q r ∉ l
  | .create c => ∃ ch, Anc P l c ch
  | _ => True

def AllGood (P : Prog V) (l : List (Ent V)) : Prop := ∀ l1 e l2, l = l1 ++ e :: l2 → Good P l1 e

theorem AllGood.snoc {P : Prog V} {l : List (Ent V)} {e : Ent V} (h : AllGood P l) (g : Good P l e) : AllGood P (l ++ [e]) := by
  intro l1 e' l2 he
  rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, x, rfl⟩
  · obtain ⟨rfl, rfl⟩ : l = l1 ∧ e = e' := by simpa using he
    exact g
  · have : l ++ [e] = (l1 ++ e' :: l3) ++ [x] := by simpa using he
    obtain ⟨h1, -⟩ := List.append_inj' this rfl
    exact h l1 e' l3 h1

/-- The state is the one that the log describes. -/
structure J (P : Prog V) (w : W V) : Prop where
  good : AllGood P w.log
  map : ∀ c key, (w.comps c).map key = lastOf (setOf c key) w.log
  bind : ∀ c x, (w.comps c).bind x = lastOf (expOf c x) w.log
  got : ∀ c r, .got r ∈ sacts c w.log → (w.comps c).inited = true
  plc : ∀ c i, .place c i ∈ w.log → (w.comps c).inited = true
  chain : ∀ c, (w.comps c).made = true → Anc P w.log c (w.comps c).chain
  tbl : ∀ q r, w.tbl q = some r ↔ .settle q r ∈ w.log
  der : ∀ (d : Nat) (s : Der V), w.ders[d]? = some s →
    (∀ v, s.val = some v → ∃ q, q.1 = s.p ∧ .settle q (.ok v) ∈ w.log) ∧ (∀ v, s.err = some v → ∃ q, q.1 = s.p ∧ .settle q (.error v) ∈ w.log)
  req : ∀ (d : Nat) (s : Der V), w.ders[d]? = some s → s.req.1 = s.p
  new : ∀ t (d : Nat) q, .act t (.derNew d q) ∈ w.log → ∃ s : Der V, w.ders[d]? = some s ∧ s.own = t.own ∧ s.p = q.1

/-- The global variables are those that the position of the running code says. -/
def AmbOk (own : Nat) (w : W V) : Pos → Prop
  | .pre c => c = own ∧ w.amb = ⟨some c, false⟩ ∧ (w.comps c).inited = false ∧ (w.comps c).made = true
  | .step c => c = own ∧ w.amb = ⟨some c, true⟩ ∧ (w.comps c).made = true
  | .lost => w.amb = {}

theorem AmbOk.congr {own : Nat} {w w' : W V} {pos : Pos} (h : AmbOk own w pos) (h1 : w'.amb = w.amb)
    (h2 : ∀ c, (w'.comps c).inited = (w.comps c).inited) (h3 : ∀ c, (w'.comps c).made = (w.comps c).made) : AmbOk own w' pos := by
  cases pos <;> simp only [AmbOk, h1, h2, h3] at h ⊢ <;> exact h

theorem AmbOk.enter {own : Nat} {w : W V} {pos : Pos} {kd : Kind} (h : AmbOk own w pos) (ht : TagOk ⟨own, kd, pos⟩) :
    AmbOk own (w.enter kd) (pos.enter kd) := by
  by_cases hk : kd = .script
  · subst hk
    cases pos with
    | pre c => obtain ⟨rfl, a1, a2, a3⟩ := h; simp [AmbOk, W.enter, Pos.enter, a1, a3]
    | step c => obtain ⟨rfl, a1, a3⟩ := h; simp [AmbOk, W.enter, Pos.enter, a1, a3]
    | lost => exact absurd rfl ht
  · have : w.enter kd = w := by simp [W.enter, hk]
    rw [this]; cases pos <;> simp [Pos.enter, hk] <;> exact h

theorem TagOk.enter {own : Nat} {kd : Kind} {pos : Pos} (h : TagOk ⟨own, kd, pos⟩) : TagOk ⟨own, kd, pos.enter kd⟩ := by
  cases pos <;> simp only [Pos.enter] <;> (try split) <;> exact h

theorem TagOk.func {own : Nat} {kd : Kind} {pos : Pos} (h : TagOk ⟨own, kd, pos⟩) : TagOk ⟨own, .func, pos⟩ := by
  cases pos
  · exact h
  · exact h
  · simp [TagOk]

theorem J.threads {P : Prog V} {w : W V} (h : J P w) (ts : List (Thread V)) : J P { w with threads := ts } :=
  ⟨h.good, h.map, h.bind, h.got, h.plc, h.chain, h.tbl, h.der, h.req, h.new⟩

theorem J.amb {P : Prog V} {w : W V} (h : J P w) (a : Amb) : J P { w with amb := a } :=
  ⟨h.good, h.map, h.bind, h.got, h.plc, h.chain, h.tbl, h.der, h.req, h.new⟩

theorem J.enter {P : Prog V} {w : W V} (h : J P w) (kd : Kind) : J P (w.enter kd) := by
  unfold W.enter; split
  · exact h.amb _
  · exact h

/-- An entry that changes nothing that the state records. -/
theorem J.emit {P : Prog V} {w : W V} (h : J P w) {e : Ent V} (g : Good P w.log e)
    (h1 : ∀ c k, setOf c k e = none) (h2 : ∀ c x, expOf c x e = none) (h3 : ∀ q r, e ≠ .settle q r)
    (h4 : ∀ t d q, e ≠ .act t (.derNew d q)) (h5 : ∀ c r, sactOf c e = some (.got r) → (w.comps c).inited = true)
    (h6 : ∀ c i, e = .place c i → (w.comps c).inited = true := by simp) : J P (w.emit e) := by
  refine ⟨h.good.snoc g, ?_, ?_, ?_, fun c i hc => (List.mem_append.1 hc).elim (h.plc c i) (fun hc => h6 c i (List.mem_singleton.1 hc).symm), fun c hc => (h.chain c hc).append, ?_, ?_, h.req, ?_⟩
  · intro c k; simp only [W.emit, lastOf_snoc, h1]; exact h.map c k
  · intro c x; simp only [W.emit, lastOf_snoc, h2]; exact h.bind c x
  · intro c r hr
    simp only [W.emit, sacts, List.filterMap_append, List.mem_append] at hr
    rcases hr with hr | hr
    · exact h.got c r hr
    · refine h5 c r ?_
      obtain ⟨x, hx, hx2⟩ := List.mem_filterMap.1 hr
      cases List.mem_singleton.1 hx; exact hx2
  · intro q r; simp only [W.emit, List.mem_append, List.mem_singleton, (Ne.symm (h3 q r)), or_false]; exact h.tbl q r
  · intro d s hs
    obtain ⟨a, b⟩ := h.der d s hs
    exact ⟨fun v hv => by obtain ⟨q, q1, q2⟩ := a v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩,
      fun v hv => by obtain ⟨q, q1, q2⟩ := b v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩⟩
  · intro t d q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h.new t d q hq
    · exact absurd (List.mem_singleton.1 hq).symm (h4 t d q)

/-- An action that changes nothing that the state records. -/
theorem J.act {P : Prog V} {w : W V} (h : J P w) {t : Tag} {a : Act V} (ht : TagOk t) (g : GoodAct P w.log t a)
    (h1 : ∀ k v, a ≠ .setCtx k v) (h2 : ∀ x r, a ≠ .expose x r) (h3 : ∀ d q, a ≠ .derNew d q)
    (h4 : ∀ r, a = .got r → t.kind = .script → (w.comps t.own).inited = true) : J P (w.act t a) := by
  refine h.emit ⟨ht, g⟩ ?_ ?_ (by simp) ?_ ?_
  · intro c k; cases a <;> first | rfl | exact absurd rfl (h1 _ _)
  · intro c k; cases a <;> first | rfl | exact absurd rfl (h2 _ _)
  · intro t' d q he; cases he; exact h3 _ _ rfl
  · intro c r hr
    simp only [sactOf] at hr
    split at hr
    · rename_i hc; cases hr; rw [← hc.1]; exact h4 r rfl hc.2
    · cases hr

theorem J.expose {P : Prog V} {w : W V} (h : J P w) {t : Tag} (ht : TagOk t) (x : Nat) (r : Ref V) :
    J P ((w.act t (.expose x r)).upd t.own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })) := by
  have e : ∀ c, (((w.act t (.expose x r)).upd t.own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })).comps c).inited = (w.comps c).inited := by
    intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl
  refine ⟨h.good.snoc ⟨ht, trivial⟩, ?_, ?_, ?_, fun c i hc => (e c).trans ((List.mem_append.1 hc).elim (h.plc c i) (by simp)), ?_, ?_, ?_, h.req, ?_⟩
  · intro c k
    simp only [W.act, W.emit, W.upd, lastOf_snoc, setOf, Option.none_or]
    rw [← h.map c k]; split <;> rfl
  · intro c y
    simp only [W.act, W.emit, W.upd, lastOf_snoc, expOf]
    by_cases hc : c = t.own
    · subst hc
      by_cases hy : y = x
      · simp [hy]
      · simp [hy, Ne.symm hy, h.bind]
    · simp [hc, Ne.symm hc, h.bind]
  · intro c r' hr
    rw [e]
    simp only [W.upd] at hr
    rw [sacts_act] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.got c r' hr
    · split at hr <;> simp at hr
  · intro c hc
    have e2 : (((w.act t (.expose x r)).upd t.own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })).comps c).chain = (w.comps c).chain ∧
        (((w.act t (.expose x r)).upd t.own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })).comps c).made = (w.comps c).made := by
      simp only [W.act, W.emit, W.upd]; split <;> exact ⟨rfl, rfl⟩
    rw [e2.1]; rw [e2.2] at hc; exact (h.chain c hc).append
  · intro q r'; simp only [W.act, W.emit, W.upd, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]; exact h.tbl q r'
  · intro d s hs
    obtain ⟨a, b⟩ := h.der d s hs
    exact ⟨fun v hv => by obtain ⟨q, q1, q2⟩ := a v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩,
      fun v hv => by obtain ⟨q, q1, q2⟩ := b v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩⟩
  · intro t' d q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h.new t' d q hq
    · simp at hq

theorem J.setCtx {P : Prog V} {w : W V} (h : J P w) {t : Tag} (ht : TagOk t) (key : Nat) (v : V) (hp : t.pos ≠ .lost)
    (hi : (w.comps t.own).inited = false) :
    J P ((w.act t (.setCtx key v)).upd t.own (fun s => { s with map := fun y => if y = key then some v else s.map y })) := by
  have e : ∀ c, (((w.act t (.setCtx key v)).upd t.own (fun s => { s with map := fun y => if y = key then some v else s.map y })).comps c).inited = (w.comps c).inited := by
    intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl
  refine ⟨h.good.snoc ⟨ht, hp, fun r hr => ?_, fun i hc => ?_⟩, ?_, ?_, ?_, fun c i hc => (e c).trans ((List.mem_append.1 hc).elim (h.plc c i) (by simp)), ?_, ?_, ?_, h.req, ?_⟩
  · rw [h.got _ r hr] at hi; cases hi
  · rw [h.plc _ i hc] at hi; cases hi
  · intro c y
    simp only [W.act, W.emit, W.upd, lastOf_snoc, setOf]
    by_cases hc : c = t.own
    · subst hc
      by_cases hy : y = key
      · simp [hy]
      · simp [hy, Ne.symm hy, h.map]
    · simp [hc, Ne.symm hc, h.map]
  · intro c k
    simp only [W.act, W.emit, W.upd, lastOf_snoc, expOf, Option.none_or]
    rw [← h.bind c k]; split <;> rfl
  · intro c r' hr
    rw [e]
    simp only [W.upd] at hr
    rw [sacts_act] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.got c r' hr
    · split at hr <;> simp at hr
  · intro c hc
    have e2 : (((w.act t (.setCtx key v)).upd t.own (fun s => { s with map := fun y => if y = key then some v else s.map y })).comps c).chain = (w.comps c).chain ∧
        (((w.act t (.setCtx key v)).upd t.own (fun s => { s with map := fun y => if y = key then some v else s.map y })).comps c).made = (w.comps c).made := by
      simp only [W.act, W.emit, W.upd]; split <;> exact ⟨rfl, rfl⟩
    rw [e2.1]; rw [e2.2] at hc; exact (h.chain c hc).append
  · intro q r'; simp only [W.act, W.emit, W.upd, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]; exact h.tbl q r'
  · intro d s hs
    obtain ⟨a, b⟩ := h.der d s hs
    exact ⟨fun v hv => by obtain ⟨q, q1, q2⟩ := a v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩,
      fun v hv => by obtain ⟨q, q1, q2⟩ := b v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩⟩
  · intro t' d q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h.new t' d q hq
    · simp at hq

theorem J.derNew {P : Prog V} {w : W V} (h : J P w) {t : Tag} (ht : TagOk t) (hg : P.srv = true ∨ t.pos = .step t.own) (p : Nat) (dep : Option Nat) :
    J P ({ w with ders := w.ders ++ [mkDer w t.own p dep] }.act t (.derNew w.ders.length (mkDer w t.own p dep).req)) := by
  have hl : ∀ (d : Nat) (s : Der V), (w.ders ++ [mkDer w t.own p dep])[d]? = some s → w.ders[d]? = some s ∨ (d = w.ders.length ∧ s = mkDer w t.own p dep) := by
    intro d s hs
    rw [List.getElem?_append] at hs
    split at hs
    · exact .inl hs
    · rename_i hd
      have : d - w.ders.length = 0 := by
        cases hx : d - w.ders.length with
        | zero => rfl
        | succ n => rw [hx] at hs; simp at hs
      rw [this] at hs
      exact .inr ⟨by omega, by simpa using hs.symm⟩
  refine ⟨h.good.snoc ⟨ht, hg⟩, ?_, ?_, ?_, fun c i hc => (List.mem_append.1 hc).elim (h.plc c i) (by simp), fun c hc => (h.chain c hc).append, ?_, ?_, ?_, ?_⟩
  · intro c k; simp only [W.act, W.emit, lastOf_snoc, setOf, Option.none_or]; exact h.map c k
  · intro c k; simp only [W.act, W.emit, lastOf_snoc, expOf, Option.none_or]; exact h.bind c k
  · intro c r' hr
    rw [sacts_act] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.got c r' hr
    · split at hr <;> simp at hr
  · intro q r'; simp only [W.act, W.emit, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]; exact h.tbl q r'
  · intro d s hs
    rcases hl d s hs with hs | ⟨-, rfl⟩
    · obtain ⟨a, b⟩ := h.der d s hs
      exact ⟨fun v hv => by obtain ⟨q, q1, q2⟩ := a v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩,
        fun v hv => by obtain ⟨q, q1, q2⟩ := b v hv; exact ⟨q, q1, List.mem_append_left _ q2⟩⟩
    · constructor
      · intro v hv
        refine ⟨(p, dep.map w.src), rfl, List.mem_append_left _ ((h.tbl _ _).1 ?_)⟩
        simp only [mkDer] at hv
        split at hv
        · rename_i heq; cases hv; exact heq
        · cases hv
      · intro v hv
        refine ⟨(p, dep.map w.src), rfl, List.mem_append_left _ ((h.tbl _ _).1 ?_)⟩
        simp only [mkDer] at hv
        split at hv
        · rename_i heq; cases hv; exact heq
        · cases hv
  · intro d s hs
    rcases hl d s hs with hs | ⟨-, rfl⟩
    · exact h.req d s hs
    · rfl
  · intro t' d q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨s, s1, s2⟩ := h.new t' d q hq
      refine ⟨s, ?_, s2⟩
      simp only [W.act, W.emit]
      rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 s1).1; exact this)]; exact s1
    · cases List.mem_singleton.1 hq
      exact ⟨mkDer w t.own p dep, by simp [W.act, W.emit], rfl, rfl⟩

/-- Every action of a synchronous execution follows from the log before it, and the state remains the one that the log
  describes. -/
theorem exec_J (P : Prog V) (own : Nat) (code : Code V) : ∀ (kd : Kind) (pos : Pos) (w : W V), J P w → AmbOk own w pos →
    TagOk ⟨own, kd, pos⟩ → J P (exec P.srv own kd pos code w).1 := by
  induction code with
  | ret r => intro kd pos w h _ ht; exact h.act ht trivial (by simp) (by simp) (by simp) (by simp)
  | say v k ih => intro kd pos w h ha ht; exact ih _ _ _ (h.act ht trivial (by simp) (by simp) (by simp) (by simp)) ha ht
  | fail v => intro kd pos w h _ ht; exact h.act ht trivial (by simp) (by simp) (by simp) (by simp)
  | read r k ih => intro kd pos w h ha ht; exact ih _ _ _ _ (h.act ht trivial (by simp) (by simp) (by simp) (by simp)) ha ht
  | expose x r k ih =>
    intro kd pos w h ha ht
    refine ih _ _ _ (h.expose ht x r) (ha.congr rfl ?_ ?_) ht <;> (intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl)
  | getCtx key k ih =>
    intro kd pos w h ha ht; simp only [exec]
    cases pos with
    | lost => rw [show w.amb = {} from ha]; exact h.act ht rfl (by simp) (by simp) (by simp) (by simp)
    | pre c =>
      obtain ⟨rfl, a1, a2, a3⟩ := ha
      rw [a1]
      refine ih _ _ _ _ (h.act ht ⟨by simp, _, h.chain _ a3, ?_⟩ (by simp) (by simp) (by simp) (by simp)) ⟨rfl, a1, a2, a3⟩ ht
      simp only [W.ctx, ctxAt, h.map]
    | step c =>
      obtain ⟨rfl, a1, a3⟩ := ha
      rw [a1]
      refine ih _ _ _ _ (h.act ht ⟨by simp, _, h.chain _ a3, ?_⟩ (by simp) (by simp) (by simp) (by simp)) ⟨rfl, a1, a3⟩ ht
      simp only [W.ctx, ctxAt, h.map]
  | setCtx key v k ih =>
    intro kd pos w h ha ht; simp only [exec]
    cases pos with
    | lost => rw [show w.amb = {} from ha]; exact h.act ht rfl (by simp) (by simp) (by simp) (by simp)
    | pre c =>
      obtain ⟨rfl, a1, a2, a3⟩ := ha
      rw [a1]; simp only [a2]
      refine ih _ _ _ (h.setCtx (t := ⟨c, kd, .pre c⟩) ht key v (by simp) a2) (AmbOk.congr (w := w) ⟨rfl, a1, a2, a3⟩ rfl ?_ ?_) ht <;>
        (intro a; simp only [W.act, W.emit, W.upd]; split <;> rfl)
    | step c =>
      obtain ⟨rfl, a1, a3⟩ := ha
      rw [a1]; simp only
      split
      · exact h.act ht trivial (by simp) (by simp) (by simp) (by simp)
      · rename_i a2
        refine ih _ _ _ (h.setCtx (t := ⟨c, kd, .step c⟩) ht key v (by simp) (by simpa using a2)) (AmbOk.congr (w := w) ⟨rfl, a1, a3⟩ rfl ?_ ?_) ht <;>
          (intro a; simp only [W.act, W.emit, W.upd]; split <;> rfl)
  | await p k ih => intro kd pos w h ha ht; exact (h.enter kd).act ht.enter trivial (by simp) (by simp) (by simp) (by simp)
  | der p dep k ih =>
    intro kd pos w h ha ht; simp only [exec]
    have ha' := ha.enter ht
    have ht' := ht.enter
    have ho : (w.enter kd).amb.comp.getD own = own := by
      cases hp : pos.enter kd with
      | lost => rw [hp] at ha'; rw [show (w.enter kd).amb = {} from ha']; rfl
      | pre c => rw [hp] at ha'; rw [ha'.2.1]; exact ha'.1
      | step c => rw [hp] at ha'; rw [ha'.2.1]; exact ha'.1
    split
    · rename_i hc
      rw [ho]
      refine (h.enter kd).derNew (t := ⟨own, kd, pos.enter kd⟩) ht' ?_ p dep
      cases hs : P.srv with
      | true => exact .inl rfl
      | false =>
        rw [hs, Bool.false_or] at hc
        right
        cases hp : pos.enter kd with
        | lost => rw [hp] at ha'; rw [show (w.enter kd).amb = {} from ha'] at hc; cases hc
        | pre c => rw [hp] at ha'; rw [ha'.2.1] at hc; cases hc
        | step c => rw [hp] at ha'; rw [ha'.1]
    · rename_i hc
      have hc : P.srv = false ∧ (w.enter kd).amb.run = false := by simpa using hc
      refine (h.enter kd).act ht' ⟨hc.1, ?_⟩ (by simp) (by simp) (by simp) (by simp)
      intro hp
      simp only at hp
      rw [hp] at ha'; rw [ha'.2.1] at hc; cases hc.2
  | call f k ihf ihk =>
    intro kd pos w h ha ht; simp only [exec]
    have h1 : J P (w.act ⟨own, kd, pos⟩ .call) := h.act ht trivial (by simp) (by simp) (by simp) (by simp)
    have h2 := ihf .func pos _ h1 ha ht.func
    have hs := exec_same P.srv own f .func pos (w.act ⟨own, kd, pos⟩ .call)
    have ha2 : AmbOk own (exec P.srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)).1 pos :=
      AmbOk.congr (w := w.act ⟨own, kd, pos⟩ .call) ha (exec_amb _ _ _ _ _ _ (by simp)) hs.inited hs.made
    refine ihk _ _ _ ?_ ?_ ht
    · split
      · exact h2.threads _
      · exact h2.threads _
      · exact h2
    · split <;> exact ha2
  | awaitCall f k ihf ihk =>
    intro kd pos w h ha ht; simp only [exec]
    exact ihf .func _ _ ((h.enter kd).act ht.enter trivial (by simp) (by simp) (by simp) (by simp)) (ha.enter ht) ht.enter.func

/-! ## The paths of scripts -/

/-- The thread waits for what the last action of its script says. -/
def WaitsFor (wt : Wait V) (fs : List (Frame V)) (a : Option (Act V)) : Prop :=
  match fs with
  | [_] =>
    match wt, a with
    | .prom q, some (.start q') => q = q'
    | .der d, some (.derNew d' _) => d = d'
    | .ready _, some .callA => True
    | _, _ => False
  | _ => a = some .callA

/-- The thread waits for what the last action of its script says, and the functions that it runs return a value that the `await` of
  the script can have (`R`). -/
def WaitOk (R : Ref V → Prop) (wt : Wait V) (fs : List (Frame V)) (a : Option (Act V)) : Prop :=
  WaitsFor wt fs a ∧ ∀ r0 r, Gives wt r0 → Chain fs.dropLast r0 r → R r

/-- The end of a path that an outcome of an execution stands for. -/
def EndOk (late : Bool) (code : Code V) (as : List (Act V)) : Out V → Prop
  | .fin r => Path late code as (.fin r)
  | .err e => Path late code as (.err e)
  | .susp wt fs => ∃ g R, fs.getLast? = some g ∧ Path late code as (.susp g R) ∧ WaitOk R wt fs as.getLast?
  | .stop => False

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp

theorem EndOk.cons {late : Bool} {c1 c2 : Code V} {as : List (Act V)} {a : Act V} {o : Out V} (h : EndOk late c1 as o)
    (f : ∀ {e : End V}, Path late c1 as e → Path late c2 (a :: as) e) : EndOk late c2 (a :: as) o := by
  cases o with
  | fin r => exact f h
  | err r => exact f h
  | stop => exact h
  | susp wt fs =>
    obtain ⟨g, R, g1, g2, g3⟩ := h
    exact ⟨g, R, g1, f g2, by rw [getLast?_cons_ne _ g2.ne]; exact g3⟩

/-- The synchronous execution of a script follows its code. -/
theorem exec_path (srv : Bool) (own : Nat) (code : Code V) : ∀ (pos : Pos) (w : W V), AmbOk own w pos → pos ≠ .lost →
    ∃ as, sacts own (exec srv own .script pos code w).1.log = sacts own w.log ++ as ∧
      EndOk (w.comps own).inited code as (exec srv own .script pos code w).2 := by
  have e : ∀ (w : W V) (pos : Pos) (a : Act V), sacts own (w.act ⟨own, .script, pos⟩ a).log = sacts own w.log ++ [a] := by
    intro w pos a; rw [sacts_act]; simp
  induction code with
  | ret r => intro pos w _ _; exact ⟨[_], e _ _ _, .ret⟩
  | say v k ih =>
    intro pos w ha hp
    obtain ⟨as, h1, h2⟩ := ih pos (w.act ⟨own, .script, pos⟩ (.say v)) ha hp
    exact ⟨_ :: as, by simp only [exec]; rw [h1, e, List.append_assoc]; rfl, h2.cons .say⟩
  | fail v => intro pos w _ _; exact ⟨[_], e _ _ _, .fail⟩
  | read r k ih =>
    intro pos w ha hp
    obtain ⟨as, h1, h2⟩ := ih (w.value r) pos (w.act ⟨own, .script, pos⟩ (.read r (w.value r))) ha hp
    exact ⟨_ :: as, by simp only [exec]; rw [h1, e, List.append_assoc]; rfl, h2.cons .read⟩
  | expose x r k ih =>
    intro pos w ha hp
    have ei : (((w.act ⟨own, .script, pos⟩ (.expose x r)).upd own (fun s => { s with bind := fun y => if y = x then some r else s.bind y })).comps own).inited = (w.comps own).inited := by
      simp [W.act, W.emit, W.upd]
    obtain ⟨as, h1, h2⟩ := ih pos ((w.act ⟨own, .script, pos⟩ (.expose x r)).upd own (fun s => { s with bind := fun y => if y = x then some r else s.bind y }))
      (ha.congr rfl (by intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl) (by intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl)) hp
    rw [ei] at h2
    refine ⟨_ :: as, ?_, h2.cons .expose⟩
    simp only [exec]; rw [h1]; show sacts own (w.act _ _).log ++ as = _; rw [e, List.append_assoc]; rfl
  | getCtx key k ih =>
    intro pos w ha hp
    have : w.amb.comp = some own := by
      cases pos with
      | lost => exact absurd rfl hp
      | pre c => rw [ha.2.1, ha.1]
      | step c => rw [ha.2.1, ha.1]
    simp only [exec, this]
    obtain ⟨as, h1, h2⟩ := ih (w.ctx own key) pos (w.act ⟨own, .script, pos⟩ (.getCtx key (w.ctx own key))) ha hp
    exact ⟨_ :: as, by rw [h1, e, List.append_assoc]; rfl, h2.cons .getCtx⟩
  | setCtx key v k ih =>
    intro pos w ha hp
    have : w.amb.comp = some own := by
      cases pos with
      | lost => exact absurd rfl hp
      | pre c => rw [ha.2.1, ha.1]
      | step c => rw [ha.2.1, ha.1]
    simp only [exec, this]
    cases hi : (w.comps own).inited with
    | true => exact ⟨[_], e _ _ _, .setLate⟩
    | false =>
      have ei : (((w.act ⟨own, .script, pos⟩ (.setCtx key v)).upd own (fun s => { s with map := fun y => if y = key then some v else s.map y })).comps own).inited = false := by
        simp [W.act, W.emit, W.upd, hi]
      obtain ⟨as, h1, h2⟩ := ih pos ((w.act ⟨own, .script, pos⟩ (.setCtx key v)).upd own (fun s => { s with map := fun y => if y = key then some v else s.map y }))
        (ha.congr rfl (by intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl) (by intro c; simp only [W.act, W.emit, W.upd]; split <;> rfl)) hp
      rw [ei] at h2
      refine ⟨_ :: as, ?_, h2.cons .setCtx⟩
      simp only [Bool.false_eq_true, ite_false]; rw [h1]; show sacts own (w.act _ _).log ++ as = _; rw [e, List.append_assoc]; rfl
  | await p k ih =>
    intro pos w ha hp
    exact ⟨[_], by simp only [exec]; rw [e, enter_log], _, _, rfl, .await, rfl, fun r0 r h1 h2 => by cases h2; exact h1⟩
  | der p dep k ih =>
    intro pos w ha hp
    have ha' : (w.enter .script).amb.run = true := by simp [W.enter]
    simp only [exec, ha', Bool.or_true, ite_true]
    refine ⟨[.derNew (w.enter .script).ders.length (mkDer (w.enter .script) ((w.enter .script).amb.comp.getD own) p dep).req], ?_, _, _, rfl, .der (by rfl), rfl, fun r0 r h1 h2 => by cases h2; exact h1⟩
    rw [e]; show sacts own (w.enter .script).log ++ _ = _; rw [enter_log]
  | call f k ihf ihk =>
    intro pos w ha hp
    have hs := exec_same srv own f .func pos (w.act ⟨own, .script, pos⟩ .call)
    have hsa := exec_sacts_other srv own own f .func pos (w.act ⟨own, .script, pos⟩ .call) (by simp)
    have ha2 : AmbOk own (exec srv own .func pos f (w.act ⟨own, .script, pos⟩ .call)).1 pos :=
      AmbOk.congr (w := w.act ⟨own, .script, pos⟩ .call) ha (exec_amb _ _ _ _ _ _ (by simp)) hs.inited hs.made
    simp only [exec]
    have fin : ∀ w1 : W V, w1.log = (exec srv own .func pos f (w.act ⟨own, .script, pos⟩ .call)).1.log →
        w1.comps = (exec srv own .func pos f (w.act ⟨own, .script, pos⟩ .call)).1.comps → w1.amb = (exec srv own .func pos f (w.act ⟨own, .script, pos⟩ .call)).1.amb →
        ∃ as, sacts own (exec srv own .script pos k w1).1.log = sacts own w.log ++ as ∧ EndOk (w.comps own).inited (.call f k) as (exec srv own .script pos k w1).2 := by
      intro w1 l1 l2 l3
      obtain ⟨as, h1, h2⟩ := ihk pos w1 (ha2.congr l3 (by rw [l2]; simp) (by rw [l2]; simp)) hp
      rw [l2, hs.inited] at h2
      exact ⟨_ :: as, by rw [h1, l1, hsa, e, List.append_assoc]; rfl, h2.cons .call⟩
    split <;> exact fin _ rfl rfl rfl
  | awaitCall f k ihf ihk =>
    intro pos w ha hp
    have hsa := exec_sacts_other srv own own f .func (pos.enter .script) ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA) (by simp)
    simp only [exec]
    refine ⟨[.callA], by rw [hsa, e, enter_log], ?_⟩
    have hns := exec_not_stop srv own f .func (pos.enter .script) ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA)
    have hrt := exec_returns srv own f .func (pos.enter .script) ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA)
    cases ho : (exec srv own .func (pos.enter .script) f ((w.enter .script).act ⟨own, .script, pos.enter .script⟩ .callA)).2 with
    | fin v => exact ⟨k, _, rfl, .awaitCall, trivial, fun r0 r h1 h2 => by cases h2; rw [show r0 = v from h1]; exact hrt.1 v ho⟩
    | err v => exact ⟨k, _, rfl, .awaitCall, trivial, fun _ _ h1 _ => h1.elim⟩
    | stop => exact absurd ho hns
    | susp wt fs =>
      have hne := exec_susp_ne _ _ _ _ _ _ ho
      refine ⟨k, _, by simp, .awaitCall, ?_, fun r0 r h1 h2 => hrt.2 wt fs ho r0 r h1 (by simpa using h2)⟩
      cases fs with
      | nil => exact absurd rfl hne
      | cons a fs => cases fs <;> rfl

end

end SvelteAsync.Pkg08Async08
