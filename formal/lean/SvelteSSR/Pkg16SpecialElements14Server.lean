/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: the requirements on boundaries in server rendering
  (sec-svelte-boundary-server).

  `In H m tf p q t ρ t' ρ'` says that the template `t'` is rendered in the environment `ρ'` as a part of `t`, and that nothing takes
  an exception of `t'` on its way out of `t`: no boundary on the way handles it, and nothing else has ended the render before. The way goes through
  every construct, through boundaries that handle nothing, and through `failed` and `pending` snippets. `p` and `q` are the phases
  (sec-svelte-boundary-server step 4) in which the exception is thrown and leaves `t`. `In.throws` is the propagation of
  exceptions, by induction on that way.

  `Ctx` is a template with a hole. `ctx_same` replaces what is in the hole by something with the same end.
-/
import SvelteSSR.Pkg16SpecialElements14Sem

namespace SvelteSSR.Pkg16SpecialElements14

open SvelteSSR (DNode Str normNode normList)
open SvelteSSR.Api (Mode)

set_option linter.unusedSectionVars false

variable {X V : Type}

/-! ## Exceptions -/

/-- When an exception is thrown: while the template runs from top to bottom, or by asynchronous content
    (sec-svelte-boundary-server step 4). -/
inductive Phase where
  | now
  | later
deriving DecidableEq

/-- The end with the exception `e` in the phase `p`. -/
def raise : Phase → V → Res V
  | .now, e => .now e
  | .later, e => .later (.threw e)

theorem raise_map (p : Phase) (e : V) (f : Html → Html) : (raise p e).map f = raise p e := by cases p <;> rfl

theorem raise_flat (p : Phase) (e : V) : (raise p e).flat = .threw e := by cases p <;> rfl

/-- An end after a wait, or not. -/
def aft : Bool → Res V → Res V
  | false, r => r
  | true, r => .later r.flat

/-- What a `failed` snippet gets when `transformError` returned `v` for an exception of the phase `p`
    (sec-svelte-boundary-server step 4): the value `v'`, after a wait or not. A Promise is awaited, and any thenable for an exception of
    asynchronous content; another thenable is the value itself. -/
inductive Gives (H : Host X V) (m : Mode) : Phase → V → V → Bool → Prop where
  | value {v} : H.thn v = .none → Gives H m .now v v false
  | thenable {v s} : H.thn v = .other s → Gives H m .now v v false
  | promise {v v'} : m = .async → H.thn v = .promise (.done (.ok v')) → Gives H m .now v v' true
  | valueLater {v} : H.thn v = .none → Gives H m .later v v true
  | promiseLater {v v'} : H.thn v = .promise (.done (.ok v')) → Gives H m .later v v' true
  | thenableLater {v v'} : H.thn v = .other (.done (.ok v')) → Gives H m .later v v' true

/-- The exception with which a boundary fails when `transformError` returned `v` (sec-svelte-boundary-server step 4): the reason
    of a rejection, or `await_invalid`. -/
inductive Refuses (H : Host X V) (m : Mode) : Phase → V → V → Phase → Prop where
  | invalid {v s} : m = .sync → H.thn v = .promise s → Refuses H m .now v (H.err "await_invalid") .now
  | promise {v r} : m = .async → H.thn v = .promise (.done (.error r)) → Refuses H m .now v r .later
  | promiseLater {v r} : H.thn v = .promise (.done (.error r)) → Refuses H m .later v r .later
  | thenableLater {v r} : H.thn v = .other (.done (.error r)) → Refuses H m .later v r .later

section
variable (H : Host X V) (m : Mode) (tf : Transform V)

/-- Whether a boundary lets the exceptions of its content pass: its `failed` property is falsy, or `render` has no
    `transformError` (sec-svelte-boundary-server). -/
def Passes (b : Props X) (ρ : Nat → V) : Prop :=
  ∃ fv, (H.source ρ b.failed).2 = .ok fv ∧ (fv = .absent ∨ tf = none)

/-- Whether a boundary has no `pending` property. -/
def NoPending (b : Props X) (ρ : Nat → V) : Prop := (H.source ρ b.pending).2 = .ok .absent

/-- See the header. -/
inductive In : Phase → Phase → T X → (Nat → V) → T X → (Nat → V) → Prop where
  | here {p t ρ} : In p p t ρ t ρ
  | seqL {p a b ρ t ρ'} : In p .now a ρ t ρ' → In p .now (.seq a b) ρ t ρ'
  | seqLLater {p a b ρ t ρ' o} : In p .later a ρ t ρ' → sem H m tf b ρ = .later o → In p .later (.seq a b) ρ t ρ'
  | seqR {p a b ρ t ρ' o} : In p .now b ρ t ρ' → sem H m tf a ρ = .later o → In p .now (.seq a b) ρ t ρ'
  | seqRLater {p a b ρ t ρ' h} : In p .later b ρ t ρ' → sem H m tf a ρ = .later (.ok h) → In p .later (.seq a b) ρ t ρ'
  | box {p q w cs ρ t ρ'} : In p q cs ρ t ρ' → In p q (.box w cs) ρ t ρ'
  | ifb {p q x c a ρ v t ρ'} : (H.eval x ρ).2 = .ok v → In p q (if H.truthy v then c else a) ρ t ρ' →
      In p q (.ifb false x c a) ρ t ρ'
  | ifbAwait {p q x c a ρ v v' t ρ'} : m = .async → (H.eval x ρ).2 = .ok v →
      (H.thn v = .none ∧ v' = v ∨ H.thn v = .promise (.done (.ok v')) ∨ H.thn v = .other (.done (.ok v'))) →
      In p q (if H.truthy v' then c else a) ρ t ρ' → In p .later (.ifb true x c a) ρ t ρ'
  | comp {p q ss u ρ ρ1 t ρ'} : (script H ss ρ).2 = .ok ρ1 → In p q u ρ1 t ρ' → In p q (.comp ss u) ρ t ρ'
  | content {p q b snips cs ρ t ρ'} : Passes H tf b ρ → NoPending H b ρ → In p q cs ρ t ρ' →
      In p q (.bnd b snips cs) ρ t ρ'
  | pending {p q b snips cs ρ i t ρ'} : Passes H tf b ρ → (H.source ρ b.pending).2 = .ok (.snip i) →
      In p q (snips i) ρ t ρ' → In p q (.bnd b snips cs) ρ t ρ'
  | failed {p q b snips cs ρ i f q' e v v' late o t ρ'} : (H.source ρ b.failed).2 = .ok (.snip i) → tf = some f →
      bodyR H m tf b snips cs ρ = raise q' e → f e = .ok v → Gives H m q' v v' late → H.marker v' = .ok o →
      In p q (snips i) (params b ρ v' H.noop) t ρ' →
      In p (if late then .later else q) (.bnd b snips cs) ρ t ρ'

/-! ## What a boundary does with an exception -/

theorem bodyR_content {b : Props X} {ρ : Nat → V} (h : NoPending H b ρ) (snips : Nat → T X) (cs : T X) :
    bodyR H m tf b snips cs ρ = (sem H m tf cs ρ).map (·.mark mC) := by
  unfold NoPending at h
  simp only [bodyR, h, insideR]

theorem bodyR_pending {b : Props X} {ρ : Nat → V} {i : Nat} (h : (H.source ρ b.pending).2 = .ok (.snip i))
    (snips : Nat → T X) (cs : T X) : bodyR H m tf b snips cs ρ = (sem H m tf (snips i) ρ).map (·.mark mP) := by
  simp only [bodyR, h, insideR]

theorem sem_passes {b : Props X} {ρ : Nat → V} (h : Passes H tf b ρ) (snips : Nat → T X) (cs : T X) :
    sem H m tf (.bnd b snips cs) ρ = bodyR H m tf b snips cs ρ := by
  obtain ⟨fv, h1, h2⟩ := h
  simp only [sem_bnd, h1]
  rcases h2 with rfl | rfl
  · cases tf <;> rfl
  · cases fv <;> rfl

theorem handled_raise (show' : V → Res V) {fv : PVal V} (hf : fv ≠ .absent) (f : V → Except V V) (p : Phase) (e : V) :
    handledR H m (some f) show' fv (raise p e) =
      match p with
      | .now => nowR H m f show' e
      | .later => .later (laterR H f show' e) := by
  cases fv with
  | absent => exact absurd rfl hf
  | _ => cases p <;> rfl

theorem handled_gives (show' : V → Res V) {fv : PVal V} (hf : fv ≠ .absent) {f : V → Except V V} {p : Phase} {e v v' : V} {late : Bool}
    (he : f e = .ok v) (hg : Gives H m p v v' late) :
    handledR H m (some f) show' fv (raise p e) = aft late (show' v') := by
  rw [handled_raise H m show' hf]
  cases hg with
  | value h => simp only [nowR, he, h, aft]
  | thenable h => simp only [nowR, he, h, aft]
  | promise hm h => subst hm; simp only [nowR, he, h, aft, Settle.out]
  | valueLater h => simp only [laterR, he, Host.awaitR, h, aft]
  | promiseLater h => simp only [laterR, he, Host.awaitR, h, aft, Settle.out]
  | thenableLater h => simp only [laterR, he, Host.awaitR, h, aft, Settle.out]

theorem showR_snip {snip : Nat → V → Res V} {i : Nat} {v : V} {o : Str} (h : H.marker v = .ok o) :
    showR H snip (.snip i) v = (snip i v).map (·.mark o) := by
  simp only [showR, h]

/-- **Which exceptions a boundary handles, and how** (svelte-boundary.server.failed, svelte-boundary.server.transform-promise): with a truthy `failed`
    property and `transformError`, the end of a boundary whose content throws `e` is the end of its `failed` snippet, rendered with the value
    that `transformError` gives for `e`. Nothing of the content is in it. -/
theorem boundary_caught {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {fv : PVal V} {f : V → Except V V} {p : Phase} {e v v' : V}
    {late : Bool} (h1 : (H.source ρ b.failed).2 = .ok fv) (hf : fv ≠ .absent) (hb : bodyR H m (some f) b snips cs ρ = raise p e)
    (he : f e = .ok v) (hg : Gives H m p v v' late) :
    sem H m (some f) (.bnd b snips cs) ρ = aft late (failR H m (some f) b snips ρ fv v') := by
  simp only [sem_bnd, h1, hb]
  exact handled_gives H m _ hf he hg

theorem aft_raise (late : Bool) (q : Phase) (e : V) :
    aft late (raise q e) = raise (if late then .later else q) e := by
  cases late <;> cases q <;> rfl

theorem nodeR_now {x : X} {ρ : Nat → V} {v : V} (h : (H.eval x ρ).2 = .ok v) (k : V → Res V) :
    H.nodeR m false x ρ k = k v := by
  simp only [Host.nodeR, h]

theorem branchR_raise {c a : Res V} {v : V} {q : Phase} {e : V} (h : (if H.truthy v then c else a) = raise q e) :
    branchR H c a v = raise q e := by
  unfold branchR
  split at h <;> rename_i ht
  · rw [ite_eq_left ht, h, raise_map]
  · rw [ite_eq_right ht, h, raise_map]

/-- **Exceptions propagate** (sec-svelte-boundary-server, svelte-boundary.server.no-failed): an exception thrown at `t'`, from which no
    boundary up to `t` takes it, is thrown by `t`. -/
theorem In.throws {p q : Phase} {t : T X} {ρ : Nat → V} {t' : T X} {ρ' : Nat → V} (h : In H m tf p q t ρ t' ρ') {e : V}
    (he : sem H m tf t' ρ' = raise p e) : sem H m tf t ρ = raise q e := by
  induction h with
  | here => exact he
  | seqL _ ih => rw [sem_seq, ih he]; rfl
  | seqLLater _ hb ih => rw [sem_seq, ih he, hb]; rfl
  | seqR _ ha ih => rw [sem_seq, ih he, ha]; rfl
  | seqRLater _ ha ih => rw [sem_seq, ih he, ha]; rfl
  | box _ ih => rw [sem_box, ih he, raise_map]
  | ifb hv _ ih =>
    rw [sem_ifb, nodeR_now H m hv]
    refine branchR_raise H ?_
    rw [← ih he]
    split <;> rfl
  | @ifbAwait q x c a ρ v v' t ρ' hm hv hs _ ih =>
    subst hm
    have hr : branchR H (sem H .async tf c ρ) (sem H .async tf a ρ) v' = raise q e := by
      refine branchR_raise H ?_
      rw [← ih he]
      split <;> rfl
    rw [sem_ifb]
    simp only [Host.nodeR, hv, Host.awaitR]
    rcases hs with ⟨hs, rfl⟩ | hs | hs <;> simp only [hs, Settle.out, hr, raise_flat] <;> rfl
  | comp hs _ ih => simp only [sem_comp, hs, ih he]
  | content hp hn _ ih => rw [sem_passes H m tf hp, bodyR_content H m tf hn, ih he, raise_map]
  | pending hp hn _ ih => rw [sem_passes H m tf hp, bodyR_pending H m tf hn, ih he, raise_map]
  | failed h1 htf hb hf hg ho _ ih =>
    subst htf
    rw [boundary_caught H m h1 (by simp) hb hf hg, failR, showR_snip H ho, ih he, raise_map, aft_raise]

/-- An exception that reaches the template of a render ends the render. -/
theorem In.render {p q : Phase} {t t' : T X} {ρ' : Nat → V} (h : In H m tf p q t (fun _ => H.undef) t' ρ') {e : V}
    (he : sem H m tf t' ρ' = raise p e) : (render H m tf t).2 = .threw e := by
  rw [render_sem, h.throws H m tf he, raise_flat]
  rfl

/-- The same for the content of a boundary: what it throws is `e`. -/
theorem In.body {p q : Phase} {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {t' : T X} {ρ' : Nat → V}
    (hn : NoPending H b ρ) (h : In H m tf p q cs ρ t' ρ') {e : V} (he : sem H m tf t' ρ' = raise p e) :
    bodyR H m tf b snips cs ρ = raise q e := by
  rw [bodyR_content H m tf hn, h.throws H m tf he, raise_map]

/-! ## svelte-boundary.server.no-failed, nested, default-rethrow -/

/-- **svelte-boundary.server.no-failed**: an exception thrown anywhere in the content of a boundary whose `failed` property is falsy is thrown by the
    boundary, whatever its `onerror` and its snippets are. -/
theorem no_failed {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {p q : Phase} {t' : T X} {ρ' : Nat → V} {e : V}
    (hf : (H.source ρ b.failed).2 = .ok .absent) (hn : NoPending H b ρ) (h : In H m tf p q cs ρ t' ρ')
    (he : sem H m tf t' ρ' = raise p e) (oe : Option X) :
    sem H m tf (.bnd { b with onerror := oe } snips cs) ρ = raise q e :=
  In.throws H m tf (t := .bnd { b with onerror := oe } snips cs) (.content ⟨.absent, hf, .inl rfl⟩ hn h) he

/-- **svelte-boundary.server.no-failed, svelte-boundary.server.nested**: the exception goes to the nearest boundary `b0` around it with a truthy `failed` property
    (`In` passes only boundaries that handle nothing). With `transformError`, `b0` ends as its `failed` snippet, in place of its whole content. -/
theorem nested {b0 b1 : Props X} {snips0 snips1 : Nat → T X} {cs0 cs1 : T X} {ρ ρ1 ρ' : Nat → V} {p q r : Phase} {t' : T X} {e v v' : V} {i : Nat}
    {f : V → Except V V} {late : Bool} {o : Str}
    (h0 : (H.source ρ b0.failed).2 = .ok (.snip i)) (hn0 : NoPending H b0 ρ) (h01 : In H m (some f) q r cs0 ρ (.bnd b1 snips1 cs1) ρ1)
    (h1 : (H.source ρ1 b1.failed).2 = .ok .absent) (hn1 : NoPending H b1 ρ1) (h : In H m (some f) p q cs1 ρ1 t' ρ')
    (he : sem H m (some f) t' ρ' = raise p e) (hv : f e = .ok v) (hg : Gives H m r v v' late) (ho : H.marker v' = .ok o) :
    sem H m (some f) (.bnd b0 snips0 cs0) ρ =
      aft late ((sem H m (some f) (snips0 i) (params b0 ρ v' H.noop)).map (·.mark o)) := by
  have hb := In.body (snips := snips0) H m (some f) hn0 h01 (no_failed H m (some f) h1 hn1 h he b1.onerror)
  rw [boundary_caught H m h0 (by simp) hb hv hg, failR, showR_snip H ho]

/-- **svelte-boundary.server.no-failed**: with no boundary around it that can handle it, the exception leaves `render`. -/
theorem no_failed_render {b : Props X} {snips : Nat → T X} {cs t : T X} {ρ : Nat → V} {p q r : Phase} {t' : T X} {ρ' : Nat → V} {e : V}
    (ht : In H m tf q r t (fun _ => H.undef) (.bnd b snips cs) ρ) (hf : (H.source ρ b.failed).2 = .ok .absent) (hn : NoPending H b ρ)
    (h : In H m tf p q cs ρ t' ρ') (he : sem H m tf t' ρ' = raise p e) : (render H m tf t).2 = .threw e :=
  ht.render H m tf (no_failed H m tf hf hn h he b.onerror)

/-- Without `transformError`, a boundary lets every exception pass, unless the evaluation of its own `failed` attribute throws. -/
theorem passes_default {b : Props X} {ρ : Nat → V} {fv : PVal V} (h : (H.source ρ b.failed).2 = .ok fv) : Passes H none b ρ :=
  ⟨fv, h, .inr rfl⟩

/-- **svelte-boundary.server.default-rethrow**: without `transformError`, an exception thrown in the content of a boundary with a `failed` snippet leaves
    `render`, whatever boundaries are around it: `In` goes through each of them (`passes_default`). -/
theorem default_rethrow {b : Props X} {snips : Nat → T X} {cs t : T X} {ρ : Nat → V} {p q r : Phase} {t' : T X} {ρ' : Nat → V} {e : V} {i : Nat}
    (ht : In H m none q r t (fun _ => H.undef) (.bnd b snips cs) ρ) (hf : (H.source ρ b.failed).2 = .ok (.snip i)) (hn : NoPending H b ρ)
    (h : In H m none p q cs ρ t' ρ') (he : sem H m none t' ρ' = raise p e) : (render H m none t).2 = .threw e :=
  ht.render H m none (In.throws H m none (.content (passes_default H hf) hn h) he)

/-! ## svelte-boundary.server.failed, failed-head, failed-throws -/

/-- **svelte-boundary.server.failed**: with `transformError` and a truthy `failed` property that is a snippet (its own, or the value of the attribute: `hf`), a boundary whose
    content throws `e` ends as that snippet between markers. Its first parameter is the value that `transformError` gives for `e` and its second one the
    function that does nothing. -/
theorem failed_shown {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {p q : Phase} {t' : T X} {ρ' : Nat → V} {e v v' : V} {i : Nat}
    {f : V → Except V V} {late : Bool} {o : Str} (hf : (H.source ρ b.failed).2 = .ok (.snip i)) (hn : NoPending H b ρ)
    (h : In H m (some f) p q cs ρ t' ρ') (he : sem H m (some f) t' ρ' = raise p e) (hv : f e = .ok v) (hg : Gives H m q v v' late)
    (ho : H.marker v' = .ok o) :
    sem H m (some f) (.bnd b snips cs) ρ =
      aft late ((sem H m (some f) (snips i) (upd (upd ρ b.x v') b.r H.noop)).map (·.mark o)) := by
  rw [boundary_caught H m hf (by simp) (h.body H m (some f) hn he) hv hg, failR, showR_snip H ho]
  rfl

/-- An attribute with a truthy value that is a snippet gives the property (svelte-boundary.server.failed: "or a truthy `failed` attribute"). -/
theorem source_attr {x : X} {ρ : Nat → V} {v : V} {i : Nat} (h : (H.eval x ρ).2 = .ok v) (h1 : H.nullish v = false) (h2 : H.truthy v = true)
    (h3 : H.snip? v = some i) : (H.source ρ (.attr x)).2 = .ok (.snip i) := by
  simp only [Host.source, h, Except.map, Host.prop, h1, h2, h3]
  rfl

theorem aft_ok {late : Bool} {r : Res V} {h : Html} (hr : aft late r = .later (.ok h)) : r = .later (.ok h) := by
  cases late with
  | false => exact hr
  | true => cases r <;> simp_all [aft, Res.flat]

theorem map_ok {r : Res V} {f : Html → Html} {h : Html} (hr : r.map f = .later (.ok h)) : ∃ h', r = .later (.ok h') ∧ h = f h' := by
  cases r with
  | now e => cases hr
  | later o => cases o with
    | ok h' => cases hr; exact ⟨h', rfl, rfl⟩
    | threw e => cases hr
    | never => cases hr

/-- **svelte-boundary.server.failed-head**: the head content and the title elements of a boundary that shows its `failed` snippet are exactly those of the snippet. -/
theorem failed_head {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {p q : Phase} {t' : T X} {ρ' : Nat → V} {e v v' : V} {i : Nat}
    {f : V → Except V V} {late : Bool} {o : Str} {h : Html} (hf : (H.source ρ b.failed).2 = .ok (.snip i)) (hn : NoPending H b ρ)
    (hi : In H m (some f) p q cs ρ t' ρ') (he : sem H m (some f) t' ρ' = raise p e) (hv : f e = .ok v) (hg : Gives H m q v v' late)
    (ho : H.marker v' = .ok o) (hh : sem H m (some f) (.bnd b snips cs) ρ = .later (.ok h)) :
    ∃ hs, sem H m (some f) (snips i) (params b ρ v' H.noop) = .later (.ok hs) ∧ h.head = hs.head ∧ h.titles = hs.titles ∧
      h.body = .comment o :: hs.body ++ [.comment mE] := by
  rw [failed_shown H m hf hn hi he hv hg ho] at hh
  obtain ⟨hs, h1, h2⟩ := map_ok (aft_ok hh)
  exact ⟨hs, h1, by rw [h2]; exact ⟨rfl, rfl, rfl⟩⟩

/-- **svelte-boundary.server.failed-throws**: an exception thrown while the `failed` snippet of a boundary is rendered is thrown by the boundary: it does not handle it
    itself. -/
theorem failed_throws {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {q q' r : Phase} {e v v' e2 : V} {i : Nat}
    {f : V → Except V V} {late : Bool} {o : Str} {t' : T X} {ρ' : Nat → V} (hf : (H.source ρ b.failed).2 = .ok (.snip i))
    (hb : bodyR H m (some f) b snips cs ρ = raise q e) (hv : f e = .ok v) (hg : Gives H m q v v' late) (ho : H.marker v' = .ok o)
    (hs : In H m (some f) q' r (snips i) (params b ρ v' H.noop) t' ρ') (h2 : sem H m (some f) t' ρ' = raise q' e2) :
    sem H m (some f) (.bnd b snips cs) ρ = raise (if late then .later else r) e2 :=
  In.throws H m (some f) (.failed hf rfl hb hv hg ho hs) h2

/-- **svelte-boundary.server.failed-throws**: the next boundary `b0` around it with a truthy `failed` property handles that exception, with what
    `transformError` gives for it. -/
theorem failed_throws_outer {b0 b : Props X} {snips0 snips : Nat → T X} {cs0 cs : T X} {ρ0 ρ : Nat → V} {q r r' : Phase} {e v v' e2 w w' : V} {i j : Nat}
    {f : V → Except V V} {late late0 : Bool} {o o0 : Str} (hf : (H.source ρ b.failed).2 = .ok (.snip i))
    (hb : bodyR H m (some f) b snips cs ρ = raise q e) (hv : f e = .ok v) (hg : Gives H m q v v' late) (ho : H.marker v' = .ok o)
    (h2 : sem H m (some f) (snips i) (params b ρ v' H.noop) = raise r e2)
    (h0 : (H.source ρ0 b0.failed).2 = .ok (.snip j)) (hn0 : NoPending H b0 ρ0)
    (h01 : In H m (some f) (if late then .later else r) r' cs0 ρ0 (.bnd b snips cs) ρ)
    (hw : f e2 = .ok w) (hg0 : Gives H m r' w w' late0) (ho0 : H.marker w' = .ok o0) :
    sem H m (some f) (.bnd b0 snips0 cs0) ρ0 =
      aft late0 ((sem H m (some f) (snips0 j) (params b0 ρ0 w' H.noop)).map (·.mark o0)) :=
  failed_shown H m h0 hn0 h01 (failed_throws H m hf hb hv hg ho .here h2) hw hg0 ho0

/-- **svelte-boundary.server.failed-throws**: with no such boundary, the exception of the `failed` snippet leaves `render`. -/
theorem failed_throws_render {b : Props X} {snips : Nat → T X} {cs t : T X} {ρ : Nat → V} {q r r' : Phase} {e v v' e2 : V} {i : Nat}
    {f : V → Except V V} {late : Bool} {o : Str} (hf : (H.source ρ b.failed).2 = .ok (.snip i))
    (hb : bodyR H m (some f) b snips cs ρ = raise q e) (hv : f e = .ok v) (hg : Gives H m q v v' late) (ho : H.marker v' = .ok o)
    (h2 : sem H m (some f) (snips i) (params b ρ v' H.noop) = raise r e2)
    (ht : In H m (some f) (if late then .later else r) r' t (fun _ => H.undef) (.bnd b snips cs) ρ) :
    (render H m (some f) t).2 = .threw e2 :=
  ht.render H m (some f) (failed_throws H m hf hb hv hg ho .here h2)

/-! ## svelte-boundary.server.transform-throws, transform-promise -/

/-- The exception with which `transformError` makes a boundary fail: the one that it throws, or a refusal of what it returns
    (`Refuses`). -/
def Fails (f : V → Except V V) (q : Phase) (e e' : V) (q' : Phase) : Prop :=
  (f e = .error e' ∧ q' = q) ∨ ∃ v, f e = .ok v ∧ Refuses H m q v e' q'

/-- **svelte-boundary.server.transform-throws, svelte-boundary.server.transform-promise**: when `transformError` throws `e'` for the exception of the content, or returns a promise that is
    awaited and rejected with `e'`, or a Promise during synchronous rendering (`e'` is then `await_invalid`), the boundary throws `e'`. -/
theorem transform_throws {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {fv : PVal V} {f : V → Except V V} {q q' : Phase} {e e' : V}
    (h1 : (H.source ρ b.failed).2 = .ok fv) (hf : fv ≠ .absent) (hb : bodyR H m (some f) b snips cs ρ = raise q e)
    (ht : Fails H m f q e e' q') : sem H m (some f) (.bnd b snips cs) ρ = raise q' e' := by
  simp only [sem_bnd, h1, hb]
  rw [handled_raise H m _ hf]
  rcases ht with ⟨he, rfl⟩ | ⟨v, he, hr⟩
  · cases q' <;> simp only [nowR, laterR, he] <;> rfl
  · cases hr with
    | invalid hm h => subst hm; simp only [nowR, he, h]; rfl
    | promise hm h => subst hm; simp only [nowR, he, h, Settle.out]; rfl
    | promiseLater h => simp only [laterR, he, Host.awaitR, h, Settle.out]; rfl
    | thenableLater h => simp only [laterR, he, Host.awaitR, h, Settle.out]; rfl

/-- **svelte-boundary.server.transform-throws**: the next boundary `b0` around it with a truthy `failed` property handles that exception, and applies `transformError` to it in
    turn. -/
theorem transform_throws_outer {b0 b : Props X} {snips0 snips : Nat → T X} {cs0 cs : T X} {ρ0 ρ : Nat → V} {fv : PVal V} {q q' r : Phase} {e e' w w' : V}
    {j : Nat} {f : V → Except V V} {late0 : Bool} {o0 : Str} (h1 : (H.source ρ b.failed).2 = .ok fv) (hf : fv ≠ .absent)
    (hb : bodyR H m (some f) b snips cs ρ = raise q e) (ht : Fails H m f q e e' q')
    (h0 : (H.source ρ0 b0.failed).2 = .ok (.snip j)) (hn0 : NoPending H b0 ρ0) (h01 : In H m (some f) q' r cs0 ρ0 (.bnd b snips cs) ρ)
    (hw : f e' = .ok w) (hg0 : Gives H m r w w' late0) (ho0 : H.marker w' = .ok o0) :
    sem H m (some f) (.bnd b0 snips0 cs0) ρ0 =
      aft late0 ((sem H m (some f) (snips0 j) (params b0 ρ0 w' H.noop)).map (·.mark o0)) :=
  failed_shown H m h0 hn0 h01 (transform_throws H m h1 hf hb ht) hw hg0 ho0

/-- **svelte-boundary.server.transform-throws**: with no such boundary, the exception leaves `render`. -/
theorem transform_throws_render {b : Props X} {snips : Nat → T X} {cs t : T X} {ρ : Nat → V} {fv : PVal V} {f : V → Except V V} {q q' r : Phase} {e e' : V}
    (h1 : (H.source ρ b.failed).2 = .ok fv) (hf : fv ≠ .absent) (hb : bodyR H m (some f) b snips cs ρ = raise q e)
    (ht : Fails H m f q e e' q') (hr : In H m (some f) q' r t (fun _ => H.undef) (.bnd b snips cs) ρ) :
    (render H m (some f) t).2 = .threw e' :=
  hr.render H m (some f) (transform_throws H m h1 hf hb ht)

/-- The log and the end of what `create` has made, both parts together. -/
def Made.all (c : Made V) : List (Ev V) × Res V :=
  match c with
  | (l, .error e) => (l, .now e)
  | (l, .ok p) => (l ++ (collect p).1, .later (collect p).2)

theorem all_after (l : List (Ev V)) (c : Made V) : (Made.after l c).all = (l ++ c.all.1, c.all.2) := by
  obtain ⟨l', _ | p⟩ := c <;> simp [Made.after, Made.all]

theorem handled_silent {snip snip' : Nat → V → Made V} {fv : PVal V} {f : V → Except V V} {q q' : Phase} {e e' : V} {c : Made V}
    (hc : c.res = raise q e) (ht : Fails H m f q e e' q') :
    (handled H m (some f) snip fv c).all = (handled H m (some f) snip' fv c).all := by
  obtain ⟨l, r⟩ := c
  cases fv with
  | absent => rfl
  | _ =>
    cases r with
    | error e1 =>
      cases q with
      | later => cases hc
      | now =>
        cases hc
        rcases ht with ⟨he, -⟩ | ⟨v, he, hr⟩
        · simp only [handled, he]
        · cases hr with
          | invalid hm h => subst hm; simp only [handled, he, h]
          | promise hm h => subst hm; simp only [handled, he, h, Made.after, Made.all, collect]
    | ok p =>
      cases q with
      | now => cases hc
      | later =>
        have hc' : (collect p).2 = .threw e := by injection hc
        rcases hp : collect p with ⟨l', o⟩
        rw [hp] at hc'
        cases hc'
        rcases ht with ⟨he, -⟩ | ⟨v, he, hr⟩
        · simp only [handled, Made.all, collect, hp, he]
        · cases hr with
          | promiseLater h => simp only [handled, Made.all, collect, hp, he, Host.await, h]
          | thenableLater h => simp only [handled, Made.all, collect, hp, he, Host.await, h]

/-- **svelte-boundary.server.transform-throws**: "the `failed` snippet of the boundary MUST NOT be rendered". Everything that the render of the boundary does, with its
    log, is the same whatever its snippets are. (The `pending` property uses the same table, so it is a condition that there is none.) -/
theorem transform_throws_silent {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {f : V → Except V V} {q q' : Phase} {e e' : V}
    (hn : NoPending H b ρ) (hb : bodyR H m (some f) b snips cs ρ = raise q e) (ht : Fails H m f q e e' q') (snips' : Nat → T X) :
    (create H m (some f) (.bnd b snips cs) ρ).all = (create H m (some f) (.bnd b snips' cs) ρ).all := by
  rw [bodyR_content H m (some f) hn] at hb
  simp only [create]
  obtain ⟨l, r⟩ := H.source ρ b.failed
  cases r with
  | error e => rfl
  | ok fv =>
    unfold NoPending at hn
    rcases hs : H.source ρ b.pending with ⟨l', r'⟩
    rw [hs] at hn
    change r' = _ at hn
    subst hn
    simp only [inside, all_after]
    rw [handled_silent H m (snip' := fun i v => create H m (some f) (snips' i) (params b ρ v H.noop)) (q := q) (e := e) _ ht]
    rw [res_after, res_map_mark]
    exact hb

/-- **svelte-boundary.server.transform-promise**: the four cases of the text, for an exception `e` of the content for which `transformError` returns `v`. (1) During
    asynchronous rendering, a Promise is awaited, and the snippet gets its fulfillment value; while it has not settled, the render does not end.
    (2) During synchronous rendering, a Promise gives the exception `await_invalid`. (3) A thenable that is no Promise is given to the snippet as it is. (4) For an exception
    of asynchronous content, any thenable is awaited. -/
theorem transform_promise {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {fv : PVal V} {f : V → Except V V} {e v : V}
    (h1 : (H.source ρ b.failed).2 = .ok fv) (hf : fv ≠ .absent) (hv : f e = .ok v) :
    (∀ s, H.thn v = .promise s → bodyR H .async (some f) b snips cs ρ = .now e →
      sem H .async (some f) (.bnd b snips cs) ρ = .later (s.out fun u => (failR H .async (some f) b snips ρ fv u).flat)) ∧
    (∀ s, H.thn v = .promise s → bodyR H .sync (some f) b snips cs ρ = .now e →
      sem H .sync (some f) (.bnd b snips cs) ρ = .now (H.err "await_invalid")) ∧
    (∀ m s, H.thn v = .other s → bodyR H m (some f) b snips cs ρ = .now e →
      sem H m (some f) (.bnd b snips cs) ρ = failR H m (some f) b snips ρ fv v) ∧
    (∀ m s, H.thn v = .promise s ∨ H.thn v = .other s → bodyR H m (some f) b snips cs ρ = .later (.threw e) →
      sem H m (some f) (.bnd b snips cs) ρ = .later (s.out fun u => (failR H m (some f) b snips ρ fv u).flat)) := by
  refine ⟨fun s hs hb => ?_, fun s hs hb => ?_, fun m s hs hb => ?_, fun m s hs hb => ?_⟩
  · simp only [sem_bnd, h1, hb]
    exact (handled_raise H _ _ hf f .now e).trans (by simp only [nowR, hv, hs])
  · simp only [sem_bnd, h1, hb]
    exact (handled_raise H _ _ hf f .now e).trans (by simp only [nowR, hv, hs])
  · simp only [sem_bnd, h1, hb]
    exact (handled_raise H _ _ hf f .now e).trans (by simp only [nowR, hv, hs])
  · simp only [sem_bnd, h1, hb]
    refine (handled_raise H _ _ hf f .later e).trans ?_
    rcases hs with hs | hs <;> simp only [laterR, hv, Host.awaitR, hs]

/-! ## svelte-boundary.server.pending, pending-nullish -/

/-- **svelte-boundary.server.pending**: the output of a boundary with a `pending` snippet is that snippet, between markers, in both modes and with any other properties. -/
theorem pending_output {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {i : Nat} {fv : PVal V} {h : Html}
    (hp : (H.source ρ b.pending).2 = .ok (.snip i)) (hf : (H.source ρ b.failed).2 = .ok fv)
    (hs : sem H m tf (snips i) ρ = .later (.ok h)) : sem H m tf (.bnd b snips cs) ρ = .later (.ok (h.mark mP)) := by
  simp only [sem_bnd, hf, bodyR_pending H m tf hp, hs]
  cases fv <;> cases tf <;> rfl

/-- **svelte-boundary.server.pending**: the content of such a boundary is not evaluated: everything that the render does, with its log, is the same for any other content. -/
theorem pending_content {b : Props X} {snips : Nat → T X} {ρ : Nat → V} {i : Nat} (hp : (H.source ρ b.pending).2 = .ok (.snip i)) (cs cs' : T X) :
    create H m tf (.bnd b snips cs) ρ = create H m tf (.bnd b snips cs') ρ := by
  simp only [create]
  rcases hs : H.source ρ b.pending with ⟨l', r'⟩
  rw [hs] at hp
  change r' = _ at hp
  subst hp
  rfl

/-- **svelte-boundary.server.pending-nullish**: a `pending` attribute whose value is undefined or null is as no attribute: the render ends in the same way, and does the
    same when the evaluation of the attribute logs nothing. -/
theorem pending_nullish {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {x : X} {v : V} (hx : (H.eval x ρ).2 = .ok v) (hv : H.nullish v = true) :
    sem H m tf (.bnd { b with pending := .attr x } snips cs) ρ = sem H m tf (.bnd { b with pending := .none } snips cs) ρ ∧
      ((H.eval x ρ).1 = [] → create H m tf (.bnd { b with pending := .attr x } snips cs) ρ = create H m tf (.bnd { b with pending := .none } snips cs) ρ) := by
  have hs : (H.source ρ (.attr x)).2 = .ok .absent := by simp only [Host.source, hx, Except.map, Host.prop, hv, Bool.true_or, ite_true]
  constructor
  · simp only [sem_bnd, bodyR, hs]
    rfl
  · intro hl
    have hs' : H.source ρ (.attr x) = H.source ρ .none := by
      refine Prod.ext ?_ hs
      simp only [Host.source, hl]
      rfl
    simp only [create, hs']
    rfl

/-! ## svelte-boundary.server.content -/

/-- **svelte-boundary.server.content**: the output of a boundary without a `pending` property whose content ends well is the output of the content, between markers. -/
theorem content_output {b : Props X} {snips : Nat → T X} {cs : T X} {ρ : Nat → V} {fv : PVal V} {h : Html} (hn : NoPending H b ρ)
    (hf : (H.source ρ b.failed).2 = .ok fv) (hs : sem H m tf cs ρ = .later (.ok h)) : sem H m tf (.bnd b snips cs) ρ = .later (.ok (h.mark mC)) := by
  simp only [sem_bnd, hf, bodyR_content H m tf hn, hs]
  cases fv <;> cases tf <;> rfl

/-! ## `onerror` -/

/-- The template with other `onerror` properties: every boundary, wherever it is, gets the one that `g` gives. -/
def T.mapOnerror (g : Option X → Option X) : T X → T X
  | .nil => .nil
  | .seq a b => .seq (a.mapOnerror g) (b.mapOnerror g)
  | .text s => .text s
  | .expr aw x => .expr aw x
  | .ifb aw x c a => .ifb aw x (c.mapOnerror g) (a.mapOnerror g)
  | .box w cs => .box w (cs.mapOnerror g)
  | .comp ss t => .comp ss (t.mapOnerror g)
  | .bnd b snips cs => .bnd { b with onerror := g b.onerror } (fun i => (snips i).mapOnerror g) (cs.mapOnerror g)

theorem create_onerror (g : Option X → Option X) (t : T X) : ∀ ρ, create H m tf (t.mapOnerror g) ρ = create H m tf t ρ := by
  induction t with
  | nil | text | expr => intro ρ; rfl
  | seq a b iha ihb => intro ρ; simp only [T.mapOnerror, create, iha, ihb]
  | ifb aw x c a ihc iha => intro ρ; simp only [T.mapOnerror, create, ihc, iha]
  | box w cs ih => intro ρ; simp only [T.mapOnerror, create, ih]
  | comp ss t ih => intro ρ; simp only [T.mapOnerror, create, ih]
  | bnd b snips cs ihs ih => intro ρ; simp only [T.mapOnerror, create, ihs, ih]; rfl

/-- **svelte-boundary.server.failed**: "`onerror` MUST NOT be called on the server". The whole render, with everything that it logs, does not depend on the `onerror` property of any boundary. -/
theorem onerror_unused (g : Option X → Option X) (t : T X) : render H m tf (t.mapOnerror g) = render H m tf t := by
  simp only [render, create_onerror]

end

/-! ## Contexts -/

/-- A template with a hole (sec-svelte-boundary-server: a boundary anywhere in a component). In `snip b snips i C cs` it is in the snippet `i` of a boundary. -/
inductive Ctx (X : Type) where
  | hole
  | seqL (C : Ctx X) (b : T X)
  | seqR (a : T X) (C : Ctx X)
  | ifT (aw : Bool) (x : X) (C : Ctx X) (a : T X)
  | ifF (aw : Bool) (x : X) (c : T X) (C : Ctx X)
  | box (w : Box) (C : Ctx X)
  | comp (ss : List (Nat × X)) (C : Ctx X)
  | content (b : Props X) (snips : Nat → T X) (C : Ctx X)
  | snip (b : Props X) (snips : Nat → T X) (i : Nat) (C : Ctx X) (cs : T X)

/-- The template with `t` in the hole. -/
def Ctx.fill (C : Ctx X) (t : T X) : T X :=
  match C with
  | .hole => t
  | .seqL C b => .seq (C.fill t) b
  | .seqR a C => .seq a (C.fill t)
  | .ifT aw x C a => .ifb aw x (C.fill t) a
  | .ifF aw x c C => .ifb aw x c (C.fill t)
  | .box w C => .box w (C.fill t)
  | .comp ss C => .comp ss (C.fill t)
  | .content b snips C => .bnd b snips (C.fill t)
  | .snip b snips i C cs => .bnd b (fun j => if j = i then C.fill t else snips j) cs

/-- A view of HTML that can be computed from the views of its parts. -/
structure Hom (f : Html → Html) (mk : Str → Html → Html) : Prop where
  app : ∀ a b, f (a.app b) = (f a).app (f b)
  box : ∀ w h, f (Box.apply w h) = w.apply (f h)
  mark : ∀ o h, f (h.mark o) = mk o (f h)

theorem hom_id : Hom id fun o h => h.mark o := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The output without comments (ssr.output.markers). -/
def Html.strip (h : Html) : Html := ⟨normList h.body, normList h.head, h.titles.map normList⟩

theorem strip_append {L L' : Type} (a b : List (DNode L)) : (normList (a ++ b) : List (DNode L')) = normList a ++ normList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, normList, ih, List.append_assoc]

theorem strip_mark (h : Html) (o : Str) : (h.mark o).strip = h.strip := by
  simp only [Html.strip, Html.mark, List.cons_append, normList, normNode, strip_append, List.nil_append, List.append_nil]

theorem hom_strip : Hom Html.strip fun _ h => h where
  app a b := by simp only [Html.strip, Html.app, strip_append, List.map_append]
  box w h := by
    cases w <;> simp only [Html.strip, Box.apply, normList, normNode, strip_append, List.map_append, List.map, List.append_nil]
  mark o h := strip_mark h o

section
variable {f : Html → Html} {mk : Str → Html → Html}

theorem now_map (e : V) : (Res.now e).map f = .now e := rfl

theorem later_map (o : Out V) : (Res.later o).map f = .later (o.map f) := rfl

theorem flat_map (r : Res V) : (r.map f).flat = r.flat.map f := by cases r <;> rfl

theorem out_map_comp (o : Out V) (g g' k : Html → Html) (h : ∀ x, g (k x) = g' (g x)) : (o.map k).map g = (o.map g).map g' := by
  cases o <;> simp [Out.map, Out.andThen, h]

theorem res_map_comp (r : Res V) (g g' k : Html → Html) (h : ∀ x, g (k x) = g' (g x)) : (r.map k).map g = (r.map g).map g' := by
  cases r with
  | now e => rfl
  | later o => simp only [Res.map, out_map_comp o g g' k h]

theorem join_map (hf : Hom f mk) (a b : Res V) : (a.join b).map f = (a.map f).join (b.map f) := by
  cases a with
  | now e => rfl
  | later o => cases b with
    | now e => rfl
    | later o' => cases o <;> cases o' <;> simp [Res.join, Res.map, Out.map, Out.andThen, hf.app]

theorem settle_map (s : Settle V) (k : V → Out V) : (s.out k).map f = s.out fun v => (k v).map f := by
  cases s with
  | never => rfl
  | done r => cases r <;> rfl

theorem awaitR_map (H : Host X V) (v : V) (k : V → Out V) : (H.awaitR v k).map f = H.awaitR v fun u => (k u).map f := by
  unfold Host.awaitR
  cases H.thn v <;> simp only [settle_map]

theorem nodeR_map (H : Host X V) (m : Mode) (aw : Bool) (x : X) (ρ : Nat → V) (k : V → Res V) :
    (H.nodeR m aw x ρ k).map f = H.nodeR m aw x ρ fun v => (k v).map f := by
  unfold Host.nodeR
  cases aw <;> cases m <;> cases (H.eval x ρ).2 <;> simp only [now_map, later_map, awaitR_map, flat_map] <;> rfl

theorem handledR_map (H : Host X V) (m : Mode) (tf : Transform V) (show' : V → Res V) (fv : PVal V) (c : Res V) :
    (handledR H m tf show' fv c).map f = handledR H m tf (fun v => (show' v).map f) fv (c.map f) := by
  have hn : ∀ g e, (nowR H m g show' e).map f = nowR H m g (fun v => (show' v).map f) e := by
    intro g e
    unfold nowR
    cases g e with
    | error e' => rfl
    | ok v =>
      simp only
      rcases H.thn v with _ | s | s <;> cases m <;> simp only [now_map, later_map, settle_map, flat_map]
  have hl : ∀ g e, (laterR H g show' e).map f = laterR H g (fun v => (show' v).map f) e := by
    intro g e
    unfold laterR
    cases g e with
    | error e' => rfl
    | ok v => simp only [awaitR_map, flat_map]
  cases fv with
  | absent => cases tf <;> rfl
  | _ =>
    cases tf with
    | none => rfl
    | some g =>
      cases c with
      | now e => exact hn g e
      | later o =>
        cases o with
        | ok h => rfl
        | never => rfl
        | threw e => exact congrArg Res.later (hl g e)

theorem showR_map (hf : Hom f mk) (H : Host X V) (snip : Nat → V → Res V) (fv : PVal V) (v : V) :
    (showR H snip fv v).map f = match H.marker v, fv with
      | .error e, _ => .now e
      | .ok o, .snip i => ((snip i v).map f).map (mk o)
      | .ok _, .junk f => .now (H.notFn f)
      | .ok _, .absent => .now (H.notFn H.undef) := by
  unfold showR
  cases H.marker v with
  | error e => rfl
  | ok o => cases fv <;> first | rfl | exact res_map_comp _ _ _ _ (hf.mark o)

theorem insideR_map (hf : Hom f mk) (H : Host X V) (snip : Nat → Res V) (cs : Res V) (p : Except V (PVal V)) :
    (insideR H snip cs p).map f = match p with
      | .error e => .now e
      | .ok .absent => (cs.map f).map (mk mC)
      | .ok (.snip i) => ((snip i).map f).map (mk mP)
      | .ok (.junk v) => .now (H.notFn v) := by
  unfold insideR
  cases p with
  | error e => rfl
  | ok pv => cases pv <;> first | rfl | exact res_map_comp _ _ _ _ (hf.mark _)

/-- Two templates that end in the same way in every environment, in the view `f`, end so in every context: the output of a boundary is where the boundary is, and
    nothing else in the render depends on what it did (sec-svelte-boundary-server). -/
theorem ctx_same (hf : Hom f mk) (H : Host X V) (m : Mode) (tf : Transform V) {t t' : T X}
    (h : ∀ ρ, (sem H m tf t ρ).map f = (sem H m tf t' ρ).map f) (C : Ctx X) :
    ∀ ρ, (sem H m tf (C.fill t) ρ).map f = (sem H m tf (C.fill t') ρ).map f := by
  have hb : ∀ (c a c' a' : Res V), c.map f = c'.map f → a.map f = a'.map f →
      (fun v => (branchR H c a v).map f) = fun v => (branchR H c' a' v).map f := by
    intro c a c' a' h1 h2
    funext v
    unfold branchR
    split
    · rw [res_map_comp _ _ _ _ (hf.mark mC), res_map_comp _ _ _ _ (hf.mark mC), h1]
    · rw [res_map_comp _ _ _ _ (hf.mark mP), res_map_comp _ _ _ _ (hf.mark mP), h2]
  have hbnd : ∀ (b : Props X) (snips snips' : Nat → T X) (cs cs' : T X),
      (∀ i ρ, (sem H m tf (snips i) ρ).map f = (sem H m tf (snips' i) ρ).map f) →
      (∀ ρ, (sem H m tf cs ρ).map f = (sem H m tf cs' ρ).map f) →
      ∀ ρ, (sem H m tf (.bnd b snips cs) ρ).map f = (sem H m tf (.bnd b snips' cs') ρ).map f := by
    intro b snips snips' cs cs' h1 h2 ρ
    simp only [sem_bnd]
    cases (H.source ρ b.failed).2 with
    | error e => rfl
    | ok fv => simp only [handledR_map, bodyR, insideR_map hf, failR, showR_map hf, h1, h2]
  induction C with
  | hole => exact h
  | seqL C b ih => intro ρ; simp only [Ctx.fill, sem_seq, join_map hf, ih]
  | seqR a C ih => intro ρ; simp only [Ctx.fill, sem_seq, join_map hf, ih]
  | ifT aw x C a ih => intro ρ; simp only [Ctx.fill, sem_ifb, nodeR_map]; rw [hb _ _ _ _ (ih ρ) rfl]
  | ifF aw x c C ih => intro ρ; simp only [Ctx.fill, sem_ifb, nodeR_map]; rw [hb _ _ _ _ rfl (ih ρ)]
  | box w C ih => intro ρ; simp only [Ctx.fill, sem_box]; rw [res_map_comp _ _ _ _ (hf.box w), res_map_comp _ _ _ _ (hf.box w), ih]
  | comp ss C ih =>
    intro ρ
    simp only [Ctx.fill, sem_comp]
    cases (script H ss ρ).2 with
    | error e => rfl
    | ok ρ' => exact ih ρ'
  | content b snips C ih => exact hbnd b snips snips _ _ (fun _ _ => rfl) ih
  | snip b snips i C cs ih =>
    refine hbnd b _ _ cs cs (fun j ρ => ?_) fun _ => rfl
    by_cases hj : j = i
    · simp only [hj, ite_true]; exact ih ρ
    · simp only [hj, ite_false]

end

/-- A result without comments. -/
def Result.strip : Result V → Result V
  | .done h b => .done (normList h) (normList b)
  | r => r

theorem result_strip (o : Out V) : (o.map Html.strip).result = o.result.strip := by
  cases o with
  | ok h =>
    simp only [Out.map, Out.andThen, Out.result, Result.strip, Html.headNodes, Html.strip, strip_append, List.getLast?_map]
    congr 2
    cases h.titles.getLast? <;> simp [normList, normNode]
  | _ => rfl

section
variable (H : Host X V) (m : Mode) (tf : Transform V)

/-- **svelte-boundary.server.failed, svelte-boundary.server.failed-head**: nothing that the content of the boundary put out is in the result of `render`, neither in its body nor in its head, wherever the
    boundary is (`C`). With any other content that throws the same exceptions, such as one that throws at once and has no `svelte:head`, no `title` and no other output, `render` gives the same head and body. -/
theorem content_discarded {b : Props X} {snips : Nat → T X} {cs cs' : T X}
    (h : ∀ ρ, ∃ p e, bodyR H m tf b snips cs ρ = raise p e ∧ bodyR H m tf b snips cs' ρ = raise p e) (C : Ctx X) :
    (render H m tf (C.fill (.bnd b snips cs))).2 = (render H m tf (C.fill (.bnd b snips cs'))).2 := by
  have key := ctx_same hom_id H m tf (t := .bnd b snips cs) (t' := .bnd b snips cs') (fun ρ => by
    obtain ⟨p, e, h1, h2⟩ := h ρ
    simp only [sem_bnd, h1, h2]) C fun _ => H.undef
  have hid : ∀ r : Res V, r.map id = r := by
    intro r
    cases r with
    | now e => rfl
    | later o => cases o <;> rfl
  rw [hid, hid] at key
  rw [render_sem, render_sem, key]

/-- **svelte-boundary.server.content**: wherever a boundary without a `pending` property is (`C`), `render` gives the head and body that it gives with the content in place of the boundary, except for
    comments, if the boundary handles no exception of its content. -/
theorem content_in_place {b : Props X} {snips : Nat → T X} {cs : T X}
    (h : ∀ ρ, NoPending H b ρ ∧ ∃ fv, (H.source ρ b.failed).2 = .ok fv ∧ ∀ p e, sem H m tf cs ρ = raise p e → fv = .absent ∨ tf = none) (C : Ctx X) :
    (render H m tf (C.fill (.bnd b snips cs))).2.strip = (render H m tf (C.fill cs)).2.strip := by
  have key := ctx_same hom_strip H m tf (t := .bnd b snips cs) (t' := cs) (fun ρ => by
    obtain ⟨hn, fv, hf, he⟩ := h ρ
    have hs : ∀ r : Res V, (r.map (·.mark mC)).map Html.strip = r.map Html.strip := by
      intro r
      rw [res_map_comp r Html.strip id _ (hom_strip.mark mC)]
      cases r with
      | now e => rfl
      | later o => cases o <;> rfl
    have pass : ∀ p e, sem H m tf cs ρ = raise p e →
        (sem H m tf (.bnd b snips cs) ρ).map Html.strip = (sem H m tf cs ρ).map Html.strip := fun p e hr => by
      rw [sem_passes H m tf ⟨fv, hf, he p e hr⟩, bodyR_content H m tf hn, hs]
    rcases hr : sem H m tf cs ρ with e | o
    · rw [← hr]; exact pass .now e hr
    · cases o with
      | threw e => rw [← hr]; exact pass .later e hr
      | ok x =>
        rw [content_output H m tf hn hf hr]
        exact hs (.later (.ok x))
      | never =>
        simp only [sem_bnd, hf, bodyR_content H m tf hn, hr]
        cases fv <;> cases tf <;> rfl) C fun _ => H.undef
  rw [render_sem, render_sem, ← result_strip, ← result_strip, ← flat_map, ← flat_map, key]

end

end SvelteSSR.Pkg16SpecialElements14
