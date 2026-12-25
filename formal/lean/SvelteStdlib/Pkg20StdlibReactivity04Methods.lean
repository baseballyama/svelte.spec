/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: the methods of the five classes, by their
  steps (Pkg20StdlibReactivity04Frame.lean). `call_tri`: every call keeps the invariant, and if the current
  reaction may write the instance, it does not throw `state_unsafe_mutation` and does what it does outside
  every reaction. `call_blocked`: otherwise every mutating call throws and changes nothing. `call_par`: a
  reading method does not depend on the runs in progress. `call_rd`: a call records dependencies only on
  sources of its instance and of its argument; a writing method records none.
-/
import SvelteStdlib.Pkg20StdlibReactivity04Frame

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04

open FullURL (Comp Setter POp PList affected searchStr)
open Pkg20StdlibReactivity03 (SetOp)

variable {U α β : Type} {E : Env U} {o : Nat}

/-! ### Assertions -/

/-- The instance `x` exists with one of these tags. -/
def Has (x : Nat) (T : Tag → Prop) (c : Core U) : Prop := ∃ i, c.insts[x]? = some i ∧ T i.body.tag

theorem has_stable (x : Nat) (T : Tag → Prop) : Stable (Has (U := U) x T) := by
  rintro c c' h ⟨i, h1, h2⟩
  obtain ⟨i', a1, a2, a3⟩ := h.insts x i h1
  exact ⟨i', a1, a3 ▸ h2⟩

theorem Has.live {x : Nat} {T : Tag → Prop} {c : Core U} (h : Has x T c) {r : Role} (hr : ∀ t, T t → r ∈ t.base) : Live c ⟨x, r⟩ := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1, Tag.base_roles _ _ (hr _ h2)⟩

def IsColl (t : Tag) : Prop := t = .map ∨ t = .set

theorem isColl_ver (t : Tag) (h : IsColl t) : .ver ∈ t.base := by rcases h with h | h <;> subst h <;> simp [Tag.base]
theorem isColl_size (t : Tag) (h : IsColl t) : .size ∈ t.base := by rcases h with h | h <;> subst h <;> simp [Tag.base]

theorem Stable.and {P Q : Core U → Prop} (h1 : Stable P) (h2 : Stable Q) : Stable (fun c => P c ∧ Q c) :=
  fun c c' h hp => ⟨h1 c c' h hp.1, h2 c c' h hp.2⟩

theorem Stable.true : Stable (U := U) (fun _ => True) := fun _ _ _ _ => trivial

/-! ### Rules for stable assertions -/

theorem Tri.ex {γ : Type} {P : γ → Core U → Prop} {Q : α → Core U → Prop} {m : M U α} (h : ∀ x, Tri E o (P x) m Q) :
    Tri E o (fun c => ∃ x, P x c) m Q := fun c hi ⟨x, hx⟩ => h x c hi hx

theorem Tri.getS {P : Core U → Prop} {s : Sig} (hs : Stable P) (hl : ∀ c, P c → Live c s) : Tri E o P (Pkg20StdlibReactivity04.get s) (fun _ => P) :=
  (Tri.get' hs).mono (fun c h => ⟨hl c h, h⟩) fun _ _ h => h

theorem Tri.checkS {P : Core U → Prop} {s : Sig} (t : Tag) (hr : s.role ∈ t.base) (hp : ∀ c, P c → Peer o s.obj t c) (hs : Stable P) :
    Tri E o P (Pkg20StdlibReactivity04.check s) (fun _ => P) :=
  ((Tri.check hr).frame hs).mono (fun c h => ⟨hp c h, h⟩) fun _ _ h => h.2

/-- The slots of the instance `x`. -/
theorem Tri.slots {P : Core U → Prop} (x : Nat) :
    Tri E o P (slots x) (fun b c => P c ∧ ∃ i, c.insts[x]? = some i ∧ i.body = b) := by
  refine Tri.ro (slots_state x) (fun c => ?_) (fun c c' h => slots_view h x) (fun c a hp h => ?_)
  · unfold Pkg20StdlibReactivity04.slots; split <;> simp
  · unfold Pkg20StdlibReactivity04.slots at h
    split at h
    · rename_i i hi; cases h; exact ⟨hp, i, hi, rfl⟩
    · cases h

def Body.coll? : Body U → Option Coll
  | .map m => some m
  | .set m => some m
  | _ => none

theorem coll_tag {b : Body U} {m : Coll} (h : b.coll? = some m) : IsColl b.tag ∧
    ∀ p ∈ m.ks, Role.key p.1 p.2 ∈ b.roles := by
  cases b <;> simp [Body.coll?] at h <;> subst h
  · exact ⟨.inl rfl, fun p hp => by simp only [Body.roles, List.mem_cons, List.mem_map]; exact .inr (.inr ⟨p, hp, rfl⟩)⟩
  · exact ⟨.inr rfl, fun p hp => by simp only [Body.roles, List.mem_cons, List.mem_map]; exact .inr (.inr ⟨p, hp, rfl⟩)⟩

theorem Tri.coll {P : Core U → Prop} (x : Nat) :
    Tri E o P (coll x) (fun m c => P c ∧ ∃ i, c.insts[x]? = some i ∧ i.body.coll? = some m) := by
  refine (Tri.slots x).bind fun b => ?_
  cases b <;> first
    | exact Tri.fail _ (by simp)
    | (refine (Tri.pure (Q := fun m c => P c ∧ ∃ i, c.insts[x]? = some i ∧ i.body.coll? = some m) _).mono (fun c h => ?_) fun _ _ h => h
       obtain ⟨hp, i, h1, h2⟩ := h
       exact ⟨hp, i, h1, by rw [h2]; rfl⟩)

/-- The collection `x`, without its data. -/
theorem Tri.collS {P : Core U → Prop} (x : Nat) : Tri E o P (Pkg20StdlibReactivity04.coll x) (fun _ c => P c ∧ Has x IsColl c) :=
  (Tri.coll x).mono (fun _ h => h) fun m c h => ⟨h.1, by obtain ⟨i, h1, h2⟩ := h.2; exact ⟨i, h1, (coll_tag h2).1⟩⟩

theorem ext_gen (c : Core U) (n : Nat) : Ext c { c with gen := n } :=
  ⟨rfl, rfl, fun _ i h => ⟨i, h, rfl, rfl⟩, Nat.le_refl _, fun f h => ⟨f, h, rfl, rfl, fun _ h => h⟩⟩
theorem inv_gen {c : Core U} (h : Inv E c) (n : Nat) : Inv E { c with gen := n } := ⟨⟨h.nodup, h.frames, h.cre, h.writes⟩, h.links⟩

theorem onColl_tag (g : Coll → Coll) (b : Body U) : (b.onColl g).tag = b.tag := by cases b <;> rfl

theorem update_nil (x : Nat) (g : Body U → Body U) (c : Core U) : (update x g c).2.frames = c.frames := rfl

theorem Tri.newKey {P : Core U → Prop} (hs : Stable P) (x : Nat) (k v : Val) :
    Tri E o (fun c => Has x IsColl c ∧ P c) (newKey E x k v) (fun n c => Live c ⟨x, .key k n⟩ ∧ Has x IsColl c ∧ P c) := by
  rintro c hi ⟨hh, hp⟩
  obtain ⟨a, b⟩ := add_inv (inv_gen hi (c.gen + 1)) x (.key k c.gen) rfl v
    (Body.onColl fun m => { m with ks := m.ks ++ [(k, c.gen)] }) (onColl_tag _) (fun b r hr => by
      cases b <;> simp only [Body.onColl, Body.roles, List.mem_cons, List.mem_map, List.mem_append, List.not_mem_nil, or_false] at hr ⊢ <;>
        first
        | (rcases hr with h | h | ⟨p, h | h, h'⟩
           · exact .inl (.inl h)
           · exact .inl (.inr (.inl h))
           · exact .inl (.inr (.inr ⟨p, h, h'⟩))
           · subst h; exact .inr h'.symm)
        | exact .inl hr)
  have he := (ext_gen c (c.gen + 1)).trans b
  rw [newKey_eq]
  refine ⟨a, he, fun _ => ⟨by simp, fun c' e1 e2 => ?_⟩, fun n hn => ?_⟩
  · have := Par.newKey (E := E) x k v c c' e1
    rw [newKey_eq, newKey_eq] at this
    refine ⟨this.1, this.2, ?_⟩
    rw [newKey_eq]
    exact createInstance_nil _ _ _ e2
  · cases hn
    refine ⟨?_, has_stable _ _ c _ he hh, hs c _ he hp⟩
    obtain ⟨i, h1, h2⟩ := hh
    refine ⟨{ i with body := i.body.onColl fun m => { m with ks := m.ks ++ [(k, c.gen)] } }, ?_, ?_⟩
    · simp [update_get, (createInstance_fields (E := E) _ _ _).1, h1]
    · cases hb : i.body <;> simp [hb, Body.tag, IsColl] at h2 <;> simp [Body.onColl, Body.roles]

theorem Tri.keySource {P : Core U → Prop} (hs : Stable P) (x : Nat) (k v : Val) :
    Tri E o P (keySource E x k v) (fun r c => (∀ n, r = some n → Live c ⟨x, .key k n⟩) ∧ Has x IsColl c ∧ P c) := by
  refine (Tri.coll x).bind fun m => ?_
  split
  · rename_i n hn
    refine (Tri.pure (Q := fun (r : Option Nat) c => (∀ n, r = some n → Live c ⟨x, .key k n⟩) ∧ Has x IsColl c ∧ P c) _).mono (fun c h => ?_) fun _ _ h => h
    obtain ⟨hp, i, h1, h2⟩ := h
    refine ⟨fun n' h' => ?_, ⟨i, h1, (coll_tag h2).1⟩, hp⟩
    cases h'
    refine ⟨i, h1, (coll_tag h2).2 (k, n) ?_⟩
    revert hn
    induction m.ks with
    | nil => simp
    | cons p l ih =>
      rw [show p = (p.1, p.2) from rfl, alookup_cons]
      split
      · rename_i h; intro h'; cases h'; subst h; simp
      · intro h'; exact List.mem_cons_of_mem _ (ih h')
  · split
    · refine ((Tri.newKey hs x k v).bind fun n => ?_).mono (fun c h => ?_) fun _ _ h => h
      · refine (Tri.pure (Q := fun (r : Option Nat) c => (∀ n, r = some n → Live c ⟨x, .key k n⟩) ∧ Has x IsColl c ∧ P c) _).mono (fun c h => ?_) fun _ _ h => h
        exact ⟨fun n' h' => by cases h'; exact h.1, h.2⟩
      · obtain ⟨hp, i, h1, h2⟩ := h
        exact ⟨⟨i, h1, (coll_tag h2).1⟩, hp⟩
    · refine (Tri.pure (Q := fun (r : Option Nat) c => (∀ n, r = some n → Live c ⟨x, .key k n⟩) ∧ Has x IsColl c ∧ P c) _).mono (fun c h => ?_) fun _ _ h => h
      obtain ⟨hp, i, h1, h2⟩ := h
      exact ⟨by simp, ⟨i, h1, (coll_tag h2).1⟩, hp⟩

theorem live_stable_get {P : Core U → Prop} (hs : Stable P) (s : Sig) :
    Tri E o (fun c => Live c s ∧ P c) (get s >>= fun _ => Pure.pure ()) (fun _ => P) :=
  (Tri.get' hs).bind fun _ => Tri.pure (Q := fun _ => P) ()

theorem Tri.readKey {P : Core U → Prop} (hs : Stable P) (x : Nat) (k v : Val) :
    Tri E o P (readKey E x k v) (fun _ c => P c) := by
  refine (Tri.keySource hs x k v).bind fun r => ?_
  cases r with
  | some n => exact (live_stable_get hs _).mono (fun c h => ⟨h.1 n rfl, h.2.2⟩) fun _ _ h => h
  | none => exact (live_stable_get hs _).mono (fun c h => ⟨h.2.1.live isColl_ver, h.2.2⟩) fun _ _ h => h

theorem Tri.readAll {P : Core U → Prop} (hs : Stable P) (x : Nat) :
    Tri E o (fun c => Has x IsColl c ∧ P c) (readAll E x) (fun _ c => P c) := by
  have hs' := (has_stable (U := U) x IsColl).and hs
  refine (Tri.getS hs' fun c h => h.1.live isColl_ver).bind fun _ => ?_
  refine (Tri.coll x).bind fun m => ?_
  refine ((Tri.each (P := P) fun k _ => ?_).mono (fun c h => h.1.2) fun _ _ h => h).bind fun _ => ?_
  · exact (Tri.keySource hs x k _).bind fun r => (Tri.pure (Q := fun _ => P) ()).mono (fun _ h => h.2.2) fun _ _ h => h
  · refine (Tri.coll x).bind fun m' => ?_
    have h1 : ∀ I : List (Inst U), Tri E o (fun c => c.insts = I ∧ ∃ i, I[x]? = some i ∧ i.body.coll? = some m')
        (Pkg20StdlibReactivity04.each (fun p => Pkg20StdlibReactivity04.get ⟨x, .key p.1 p.2⟩ >>= fun _ => Pure.pure ()) m'.ks) (fun _ _ => True) := by
      intro I
      refine (Tri.each fun p hp => ?_).mono (fun _ h => h) fun _ _ _ => trivial
      intro c hi hc
      obtain ⟨hI, i, h1, h2⟩ := hc
      have := (Tri.get (E := E) (o := o) (s := ⟨x, .key p.1 p.2⟩) I).bind fun _ => Tri.pure (Q := fun _ c => c.insts = I) ()
      obtain ⟨a, b, d, e⟩ := this c hi ⟨hI, i, by rw [hI]; exact h1, (coll_tag h2).2 p hp⟩
      exact ⟨a, b, d, fun u hu => ⟨e u hu, i, h1, h2⟩⟩
    refine ((Tri.ex h1).frame hs).mono (fun c h => ?_) fun _ _ h => h.2
    exact ⟨⟨c.insts, rfl, h.2⟩, h.1⟩

/-! ### Reading methods -/

/-- The last steps of a reading method of a collection: the built-in method on its data. -/
theorem Tri.result {P : Core U → Prop} (x : Nat) (g : Coll → Out) :
    Tri E o P (Pkg20StdlibReactivity04.coll x >>= fun m => Pure.pure (g m)) (fun _ => P) :=
  (Tri.coll x).bind fun m => (Tri.pure (Q := fun _ => P) _).mono (fun _ h => h.1) fun _ _ h => h

theorem Tri.mapRead {P : Core U → Prop} (hs : Stable P) (x : Nat) (r : SMap.Read Val) :
    Tri E o (fun c => Has x IsColl c ∧ P c) (mapRead E x r) (fun _ => P) := by
  have hs' := (has_stable (U := U) x IsColl).and hs
  have post : ∀ g : Coll → Out, Tri E o (fun c => Has x IsColl c ∧ P c) (Pkg20StdlibReactivity04.coll x >>= fun m => Pure.pure (g m)) (fun _ => P) :=
    fun g => (Tri.result x g).mono (fun _ h => h) fun _ _ h => h.2
  cases r with
  | get k => exact (Tri.readKey hs' x k _).bind fun _ => post _
  | has k => exact (Tri.readKey hs' x k _).bind fun _ => post _
  | keys => exact (Tri.getS hs' fun c h => h.1.live isColl_ver).bind fun _ => post _
  | values => exact ((Tri.readAll hs' x).mono (fun c h => ⟨h.1, h⟩) fun _ _ h => h).bind fun _ => post _
  | size => exact (Tri.getS hs' fun c h => h.1.live isColl_size).bind fun _ => post _

theorem Tri.setRead {P : Core U → Prop} (hs : Stable P) (x : Nat) (r : SMap.Read Val) :
    Tri E o (fun c => Has x IsColl c ∧ P c) (setRead E x r) (fun _ => P) := by
  have hs' := (has_stable (U := U) x IsColl).and hs
  have post : ∀ g : Coll → Out, Tri E o (fun c => Has x IsColl c ∧ P c) (Pkg20StdlibReactivity04.coll x >>= fun m => Pure.pure (g m)) (fun _ => P) :=
    fun g => (Tri.result x g).mono (fun _ h => h) fun _ _ h => h.2
  cases r with
  | get k => exact Tri.fail _ (by simp)
  | has k => exact (Tri.readKey hs' x k _).bind fun _ => post _
  | keys => exact (Tri.getS hs' fun c h => h.1.live isColl_ver).bind fun _ => post _
  | values => exact (Tri.getS hs' fun c h => h.1.live isColl_ver).bind fun _ => post _
  | size => exact (Tri.getS hs' fun c h => h.1.live isColl_size).bind fun v => (Tri.pure (Q := fun _ => P) _).mono (fun _ h => h.2) fun _ _ h => h

theorem Tri.readColl {P : Core U → Prop} (hs : Stable P) (x : Nat) (r : SMap.Read Val) : Tri E o P (readColl E x r) (fun _ => P) := by
  refine (Tri.slots x).bind fun b => ?_
  cases b with
  | map m => exact (Tri.mapRead hs x r).mono (fun c h => ⟨by obtain ⟨i, h1, h2⟩ := h.2; exact ⟨i, h1, by rw [h2]; exact .inl rfl⟩, h.1⟩) fun _ _ h => h
  | set m => exact (Tri.setRead hs x r).mono (fun c h => ⟨by obtain ⟨i, h1, h2⟩ := h.2; exact ⟨i, h1, by rw [h2]; exact .inr rfl⟩, h.1⟩) fun _ _ h => h
  | _ => exact Tri.fail _ (by simp)

/-! ### Construction -/

theorem create_loop (x : Nat) (l : List (Role × Val)) (c : Core U) :
    let c' := (each (fun p => createSource E ⟨x, p.1⟩ p.2) l c).2
    c'.insts = c.insts ∧ c'.nextRun = c.nextRun ∧ c'.untracking = c.untracking ∧
    (c.frames = [] → c'.frames = []) ∧
    ∀ f fs, c.frames = f :: fs → ∃ X, c'.frames = { f with own := X } :: fs ∧
      ∀ s, s ∈ X ↔ s ∈ f.own ∨ (f.owns E = true ∧ s.obj = x ∧ s.role ∈ l.map (·.1)) := by
  induction l generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, id, fun f fs h => ⟨f.own, h, by simp⟩⟩
  | cons p l ih =>
    have hstep : each (fun p => createSource E ⟨x, p.1⟩ p.2) (p :: l) c =
        each (fun p => createSource E ⟨x, p.1⟩ p.2) l (createSource E ⟨x, p.1⟩ p.2 c).2 := rfl
    simp only [hstep]
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (createSource E ⟨x, p.1⟩ p.2 c).2
    refine ⟨a1, a2, a3, fun h => a4 (top_nil _ h), fun f fs h => ?_⟩
    have hf : (createSource E ⟨x, p.1⟩ p.2 c).2.frames =
        { f with own := if f.owns E then ⟨x, p.1⟩ :: f.own else f.own } :: fs := by
      simp only [createSource, Core.top, h]; split <;> rfl
    obtain ⟨X, h1, h2⟩ := a5 _ _ hf
    refine ⟨X, h1, fun s => ?_⟩
    rw [h2]
    have ho : Frame.owns E { f with own := if f.owns E then ⟨x, p.1⟩ :: f.own else f.own } = f.owns E := rfl
    rw [ho]
    cases hw : f.owns E with
    | true =>
      obtain ⟨sx, sr⟩ := s
      simp only [↓reduceIte, List.mem_cons, Sig.mk.injEq, true_and, List.map_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr ⟨h.1, .inl h.2⟩
        · exact .inl h
        · exact .inr ⟨h.1, .inr h.2⟩
      · rintro (h | ⟨h, h' | h'⟩)
        · exact .inl (.inr h)
        · exact .inl (.inl ⟨h, h'⟩)
        · exact .inr ⟨h, h'⟩
    | false => simp

theorem creL_append {I : List (Inst U)} (j : Inst U) {x : Nat} (h : x < I.length) : creL (I ++ [j]) x = creL I x := by
  simp [creL, List.getElem?_append_left h]

theorem append_cases {I : List (Inst U)} {j i : Inst U} {x : Nat} (h : (I ++ [j])[x]? = some i) :
    (x < I.length ∧ I[x]? = some i) ∨ (x = I.length ∧ i = j) := by
  by_cases hx : x < I.length
  · rw [List.getElem?_append_left hx] at h; exact .inl ⟨hx, h⟩
  · have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at this
    have hx' : x = I.length := by omega
    subst hx'
    simp at h; exact .inr ⟨rfl, h.symm⟩

theorem construct_inv {c : Core U} (hi : InvB E c) (b : Body U) (hr : ∀ r, r ∈ b.roles ↔ r ∈ (b.initial E).map (·.1)) :
    InvB E (construct E b c).2 ∧ Ext c (construct E b c).2 ∧ (construct E b c).2.insts = c.insts ++ [⟨c.cur, b⟩] ∧
    (construct E b c).2.cur = c.cur ∧ (c.frames = [] → (construct E b c).2.frames = []) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := create_loop (E := E) c.insts.length (b.initial E) (alloc b c).2
  have hins : (construct E b c).2.insts = c.insts ++ [⟨c.cur, b⟩] := a1
  have hnext : (construct E b c).2.nextRun = c.nextRun := a2
  have hunt : (construct E b c).2.untracking = c.untracking := a3
  have hnil : c.frames = [] → (construct E b c).2.frames = [] := a4
  have hcons : ∀ f fs, c.frames = f :: fs → ∃ X, (construct E b c).2.frames = { f with own := X } :: fs ∧
      ∀ s, s ∈ X ↔ s ∈ f.own ∨ (f.owns E = true ∧ s.obj = c.insts.length ∧ s.role ∈ (b.initial E).map (·.1)) := a5
  have hshape : (construct E b c).2.frames.map Frame.shape = c.frames.map Frame.shape := by
    cases hf : c.frames with
    | nil => rw [hnil hf]
    | cons f fs => obtain ⟨X, h1, _⟩ := hcons f fs hf; rw [h1]; rfl
  have hcurlt : ∀ n, c.cur = some n → n < c.nextRun := by
    intro n hn
    unfold Core.cur at hn
    cases hf : c.frames with
    | nil => simp [hf] at hn
    | cons f fs => simp only [hf, List.head?_cons, Option.map_some, Option.some.injEq] at hn; subst hn; exact (hi.frames f (by simp [hf])).lt
  have old : ∀ f ∈ c.frames, ∀ X : List Sig, (∀ s, s ∈ f.own → s ∈ X) →
      (∀ s ∈ X, s ∈ f.own ∨ (f.owns E = true ∧ s.obj = c.insts.length ∧ c.cur = some f.id)) →
      (c.cur = some f.id → f.owns E = true → ∀ r ∈ b.roles, ⟨c.insts.length, r⟩ ∈ X) →
      FrameOK E (c.insts ++ [⟨c.cur, b⟩]) c.nextRun { f with own := X } := by
    intro f hf X h1 h2 h3
    have hk := hi.frames f hf
    refine ⟨hk.lt, fun s hs => ?_, fun ho x i hx hc r hrr hb => ?_, fun x hx => ?_⟩
    · rcases h2 s hs with h | ⟨h, h', h''⟩
      · obtain ⟨k1, k2⟩ := hk.own1 s h
        obtain ⟨i, k3, _⟩ := creL_lt k2
        exact ⟨k1, by rw [creL_append _ (List.getElem?_eq_some_iff.mp k3).1]; exact k2⟩
      · exact ⟨h, by rw [h']; simp [creL, h'']⟩
    · rcases append_cases hx with ⟨_, h⟩ | ⟨h, h'⟩
      · exact h1 _ (hk.own2 ho x i h hc r hrr hb)
      · subst h h'; exact h3 hc ho r hrr
    · obtain ⟨k1, k2⟩ := hk.reads x hx
      refine ⟨by simp; omega, fun ho hb => ?_⟩
      rw [creL_append _ k1]; exact k2 ho hb
  have hins' : ∀ (x : Nat) (i : Inst U), c.insts[x]? = some i → (construct E b c).2.insts[x]? = some i := by
    intro x i hx; rw [hins, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
  have hE : Ext c (construct E b c).2 := ⟨hshape, hunt, fun x i hx => ⟨i, hins' x i hx, rfl, rfl⟩, by omega, fun f' hf' => by
    cases hf : c.frames with
    | nil => rw [hnil hf] at hf'; simp at hf'
    | cons f fs =>
      obtain ⟨X, h1, h2⟩ := hcons f fs hf
      rw [h1] at hf'
      rcases List.mem_cons.mp hf' with h | h
      · subst h; exact ⟨f, by simp, rfl, rfl, fun s hs => (h2 s).mpr (.inl hs)⟩
      · exact ⟨f', by simp [h], rfl, rfl, fun _ h => h⟩⟩
  refine ⟨⟨by rw [ids_of_shape hshape]; exact hi.nodup, fun f' hf' => ?_, fun i hii n hn => ?_, fun g' hg' w hw => ?_⟩, hE, hins, ?_, hnil⟩
  rotate_left 2
  · refine Held.ext hE ?_
    cases hf : c.frames with
    | nil => rw [hnil hf] at hg'; simp at hg'
    | cons f fs =>
      obtain ⟨X, h1, h2⟩ := hcons f fs hf
      rw [h1] at hg'
      rw [← hf]
      rcases List.mem_cons.mp hg' with h | h
      · subst h; exact hi.writes f (by simp [hf]) w hw
      · exact hi.writes g' (by simp [hf, h]) w hw
  rotate_left 1
  · rw [hins, hnext]
    cases hf : c.frames with
    | nil => rw [hnil hf] at hf'; simp at hf'
    | cons f fs =>
      obtain ⟨X, h1, h2⟩ := hcons f fs hf
      have hcur : c.cur = some f.id := by simp [Core.cur, hf]
      rw [h1] at hf'
      rcases List.mem_cons.mp hf' with h | h
      · subst h
        refine old f (by simp [hf]) X (fun s hs => (h2 s).mpr (.inl hs)) (fun s hs => ?_) fun _ ho r hrr => (h2 _).mpr (.inr ⟨ho, rfl, (hr r).mp hrr⟩)
        rcases (h2 s).mp hs with h | h
        · exact .inl h
        · exact .inr ⟨h.1, h.2.1, hcur⟩
      · refine old f' (by simp [hf, h]) f'.own (fun _ h => h) (fun _ h => .inl h) fun hc => ?_
        rw [hcur] at hc
        have hn := hi.nodup
        rw [hf] at hn
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
        simp only [Option.some.injEq] at hc
        exact absurd hc.symm (hn.1 f' h)
  · rw [hnext]
    rw [hins] at hii
    rcases List.mem_append.mp hii with h | h
    · exact hi.cre i h n hn
    · simp only [List.mem_singleton] at h; subst h; exact hcurlt n hn
  · unfold Core.cur
    cases hf : c.frames with
    | nil => rw [hnil hf]
    | cons f fs => obtain ⟨X, h1, _⟩ := hcons f fs hf; rw [h1]; rfl

theorem links_append {I : List (Inst U)} (h : Links I) (j : Inst U) (h1 : ∀ p, j.body.tag ≠ .url p) (h2 : ∀ u, j.body.tag ≠ .params (some u)) :
    Links (I ++ [j]) := by
  have hl : ∀ {x : Nat} {k : Inst U}, I[x]? = some k → (I ++ [j])[x]? = some k := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  intro x i hx
  rcases append_cases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · obtain ⟨a, b⟩ := h x i hx
    exact ⟨fun p hp => by obtain ⟨k, k1, k2⟩ := a p hp; exact ⟨k, hl k1, k2⟩, fun u hu => by obtain ⟨k, k1, k2⟩ := b u hu; exact ⟨k, hl k1, k2⟩⟩
  · subst hx; exact ⟨fun p hp => absurd hp (h1 p), fun u hu => absurd hu (h2 u)⟩

theorem links_url {I : List (Inst U)} (h : Links I) (n : Option Nat) (u : U) (L : PList) :
    Links ((I ++ [⟨n, .url u (I.length + 1)⟩]) ++ [⟨n, .params L (some I.length) false⟩]) := by
  have hl : ∀ {x : Nat} {k : Inst U}, I[x]? = some k →
      ((I ++ [⟨n, .url u (I.length + 1)⟩]) ++ [⟨n, .params L (some I.length) false⟩])[x]? = some k := fun h => by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left this]; exact h
  have hu : ((I ++ [⟨n, .url u (I.length + 1)⟩]) ++ [⟨n, .params L (some I.length) false⟩])[I.length]? = some ⟨n, .url u (I.length + 1)⟩ := by
    rw [List.getElem?_append_left (by simp)]; simp
  have hp : ((I ++ [⟨n, .url u (I.length + 1)⟩]) ++ [⟨n, .params L (some I.length) false⟩])[I.length + 1]? = some ⟨n, .params L (some I.length) false⟩ := by
    simp
  intro x i hx
  rcases append_cases hx with ⟨_, hx⟩ | ⟨h1, hx⟩
  · rcases append_cases hx with ⟨_, hx⟩ | ⟨h1, hx⟩
    · obtain ⟨a, b⟩ := h x i hx
      exact ⟨fun p hp => by obtain ⟨k, k1, k2⟩ := a p hp; exact ⟨k, hl k1, k2⟩, fun u hu => by obtain ⟨k, k1, k2⟩ := b u hu; exact ⟨k, hl k1, k2⟩⟩
    · subst hx h1
      refine ⟨fun p hp' => ?_, fun u hu => by simp [Body.tag] at hu⟩
      simp only [Body.tag, Tag.url.injEq] at hp'
      subst hp'; exact ⟨_, hp, rfl, rfl⟩
  · subst hx
    simp only [List.length_append, List.length_singleton] at h1
    subst h1
    refine ⟨fun p hp' => by simp [Body.tag] at hp', fun w hw => ?_⟩
    simp only [Body.tag, Tag.params.injEq, Option.some.injEq] at hw
    subst hw; exact ⟨_, hu, rfl, rfl⟩

theorem construct_eq (b : Body U) (c : Core U) : construct E b c = (.ok c.insts.length, (construct E b c).2) := rfl

theorem new_url (u : U) (c : Core U) : new E (.url u) c = (.ok (.val (.ref c.insts.length)),
    (construct E (.params (E.url.params u) (some c.insts.length) false) (construct E (.url u (c.insts.length + 1)) c).2).2) := by
  show (construct E (.url u (c.insts.length + 1)) >>= fun o =>
      construct E (.params (E.url.params u) (some o) false) >>= fun _ => (Pure.pure (Out.val (.ref o)) : M U Out)) c = _
  rw [bind_ok (construct_eq _ _), bind_ok (construct_eq _ _)]; rfl

/-- A constructor keeps the invariant. -/
theorem new_inv {c : Core U} (hi : Inv E c) (i : Init U) : Inv E (new E i c).2 ∧ Ext c (new E i c).2 ∧
    (c.frames = [] → (new E i c).2.frames = []) := by
  have one : ∀ b : Body U, (∀ r, r ∈ b.roles ↔ r ∈ (b.initial E).map (·.1)) → (∀ p, b.tag ≠ .url p) → (∀ u, b.tag ≠ .params (some u)) →
      Inv E (construct E b c).2 ∧ Ext c (construct E b c).2 ∧ (c.frames = [] → (construct E b c).2.frames = []) := by
    intro b h1 h2 h3
    obtain ⟨a1, a2, a3, a4, a5⟩ := construct_inv hi.toInvB b h1
    exact ⟨⟨a1, by rw [a3]; exact links_append hi.links _ h2 h3⟩, a2, a5⟩
  cases i with
  | map l => exact one (.map ⟨_, []⟩) (by simp [Body.roles, Body.initial]) (by simp [Body.tag]) (by simp [Body.tag])
  | set l => exact one (.set ⟨_, []⟩) (by simp [Body.roles, Body.initial]) (by simp [Body.tag]) (by simp [Body.tag])
  | date t => exact one (.date t []) (by simp [Body.roles, Body.initial]) (by simp [Body.tag]) (by simp [Body.tag])
  | params L => exact one (.params L none false) (by simp [Body.roles, Body.initial]) (by simp [Body.tag]) (by simp [Body.tag])
  | url u =>
    rw [new_url]
    have a := construct_inv hi.toInvB (.url u (c.insts.length + 1)) (by
      intro r; simp [Body.roles, Body.initial, List.map_append, List.map_map, Function.comp_def])
    generalize (construct E (.url u (c.insts.length + 1)) c).2 = d at a ⊢
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    have b := construct_inv a1 (.params (E.url.params u) (some c.insts.length) false) (by simp [Body.roles, Body.initial])
    generalize (construct E (.params (E.url.params u) (some c.insts.length) false) d).2 = d' at b ⊢
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    refine ⟨⟨b1, ?_⟩, a2.trans b2, fun h => b5 (a5 h)⟩
    rw [b3, a3, a4]
    exact links_url hi.links _ _ _

theorem Par.new (i : Init U) : Par (new E i) := by
  cases i with
  | map l => exact (Par.construct _).bind fun _ => Par.pure _
  | set l => exact (Par.construct _).bind fun _ => Par.pure _
  | date t => exact (Par.construct _).bind fun _ => Par.pure _
  | params L => exact (Par.construct _).bind fun _ => Par.pure _
  | url u =>
    intro c c' h
    have hl : c'.insts.length = c.insts.length := by
      simp only [Core.view, View.mk.injEq] at h
      simpa using congrArg List.length h.1
    simp only [Pkg20StdlibReactivity04.new, hl]
    exact ((Par.construct (E := E) (.url u (c.insts.length + 1))).bind fun o => (Par.construct _).bind fun _ => Par.pure (Out.val (.ref o))) c c' h

theorem new_ok (i : Init U) (c : Core U) : ∃ n, (new E i c).1 = .ok (.val (.ref n)) := by
  cases i with
  | url u => rw [new_url]; exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem construct_nil (b : Body U) (c : Core U) (h : c.frames = []) : (construct E b c).2.frames = [] :=
  (create_loop c.insts.length (b.initial E) (alloc b c).2).2.2.2.1 h

theorem new_nil (i : Init U) (c : Core U) (h : c.frames = []) : (new E i c).2.frames = [] := by
  cases i with
  | url u => rw [new_url]; exact construct_nil _ _ (construct_nil _ _ h)
  | _ => exact construct_nil _ _ h

theorem Tri.new {P : Core U → Prop} (hs : Stable P) (i : Init U) : Tri E o P (new E i) (fun _ => P) := by
  intro c hi hp
  obtain ⟨a, b, d⟩ := new_inv (E := E) hi i
  refine ⟨a, b, fun _ => ⟨by obtain ⟨n, h⟩ := new_ok (E := E) i c; rw [h]; simp, fun c' e1 e2 => ?_⟩, fun _ _ => hs c _ b hp⟩
  have := Par.new (E := E) i c c' e1
  exact ⟨this.1, this.2, new_nil i c' e2⟩

/-! ### The set methods with an argument -/

section
variable {P : Core U → Prop} (hs : Stable P)
include hs

theorem Tri.argSize (a : Arg) : Tri E o P (argSize E a) (fun _ => P) := by
  cases a with
  | native l => exact Tri.pure (Q := fun _ => P) _
  | obj i =>
    refine (Tri.readColl hs i _).bind fun x => ?_
    split
    · exact Tri.pure (Q := fun _ => P) _
    · exact Tri.fail _ (by simp)

theorem Tri.argHas (a : Arg) (k : Val) : Tri E o P (argHas E a k) (fun _ => P) := by
  cases a with
  | native l => exact Tri.pure (Q := fun _ => P) _
  | obj i => exact (Tri.readColl hs i _).bind fun x => Tri.pure (Q := fun _ => P) _

theorem Tri.argKeys (a : Arg) : Tri E o P (argKeys E a) (fun _ => P) := by
  cases a with
  | native l => exact Tri.pure (Q := fun _ => P) _
  | obj i =>
    refine (Tri.readColl hs i _).bind fun x => ?_
    split
    · exact Tri.pure (Q := fun _ => P) _
    · exact Tri.pure (Q := fun _ => P) _

theorem Tri.hasLoop (a : Arg) (stop : Option Bool) (l : List Val) : Tri E o P (hasLoop E a stop l) (fun _ => P) := by
  induction l with
  | nil => exact Tri.pure (Q := fun _ => P) _
  | cons e l ih =>
    refine (Tri.argHas hs a e).bind fun b => ?_
    split
    · exact Tri.pure (Q := fun _ => P) _
    · exact ih.bind fun r => Tri.pure (Q := fun _ => P) _

theorem Tri.setMethod (x : Nat) (op : SetOp) (a : Arg) : Tri E o P (setMethod E x op a) (fun _ => P) := by
  refine (Tri.slots x).bind fun b => ?_
  split
  · rename_i m
    refine (((Tri.getS (P := fun c => Has x IsColl c ∧ P c) ((has_stable _ _).and hs) fun c h => h.1.live isColl_ver).bind fun _ => ?_).mono
      (P := fun c => Has x IsColl c ∧ P c) (Q := fun _ => P) (fun c h => ?_) fun _ _ h => h)
    · refine ((Tri.collS (P := P) x).mono (fun _ h => h.2) fun _ _ h => h.1).bind fun m => (Tri.argSize hs a).bind fun size => ?_
      cases op <;> simp only [] <;> (try split) <;> first
        | exact (Tri.argKeys hs a).bind fun ks => Tri.new hs _
        | exact (Tri.hasLoop hs a _ _).bind fun ks => Tri.new hs _
        | exact (Tri.argKeys hs a).bind fun ks => Tri.pure (Q := fun _ => P) _
        | exact (Tri.hasLoop hs a _ _).bind fun ks => Tri.pure (Q := fun _ => P) _
        | exact Tri.pure (Q := fun _ => P) _
    · obtain ⟨hp, i, h1, h2⟩ := h
      exact ⟨⟨i, h1, by rw [h2]; exact .inr rfl⟩, hp⟩
  · exact Tri.fail _ (by simp)

end

/-! ### Writing methods of collections -/

/-- `o` is a map or a set. -/
def CP (o : Nat) (c : Core U) : Prop := Has o IsColl c

theorem cp_stable : Stable (CP (U := U) o) := has_stable _ _

theorem has_peer {t : Tag} {c : Core U} (h : Has o (· = t) c) : Peer o o t c := by
  obtain ⟨i, h1, h2⟩ := h; exact ⟨i, i, h1, h1, h2, rfl⟩

/-- CheckMutation of a source of the constructor of the class of `x`, for any class with that source. -/
theorem Tri.checkH {T : Tag → Prop} {x : Nat} {r : Role} (hr : ∀ t, T t → r ∈ t.base) {P : Core U → Prop} (hs : Stable P)
    (hp : ∀ c, P c → ∃ t, T t ∧ Peer o x t c) : Tri E o P (Pkg20StdlibReactivity04.check ⟨x, r⟩) (fun _ => P) := by
  intro c hi h
  obtain ⟨t, h1, h2⟩ := hp c h
  obtain ⟨a, b, d, e⟩ := Tri.check (E := E) (o := o) (s := ⟨x, r⟩) (hr t h1) c hi h2
  exact ⟨a, b, d, fun _ _ => hs c _ b h⟩

theorem cp_check : Tri E o (CP o) (Pkg20StdlibReactivity04.check ⟨o, .ver⟩) (fun _ => CP o) :=
  Tri.checkH isColl_ver cp_stable fun c h => by
    obtain ⟨i, h1, h2⟩ := h; exact ⟨_, h2, i, i, h1, h1, rfl, rfl⟩

theorem cp_coll : Tri E o (fun _ => True) (Pkg20StdlibReactivity04.coll o) (fun _ => CP (U := U) o) :=
  (Tri.collS o).mono (fun _ h => h) fun _ _ h => h.2

theorem cp_update (g : Coll → Coll) (hg : ∀ m, ∀ p ∈ (g m).ks, p ∈ m.ks) :
    Tri E o (CP (U := U) o) (update o (Body.onColl g)) (fun _ => CP o) :=
  Tri.update cp_stable o _ (onColl_tag g) fun b r hr => by
    cases b <;> simp only [Body.onColl, Body.roles, List.mem_cons, List.mem_map] at hr ⊢ <;> first
      | (rcases hr with h | h | ⟨p, h, h'⟩
         · exact .inl h
         · exact .inr (.inl h)
         · exact .inr (.inr ⟨p, hg _ p h, h'⟩))
      | exact hr

/-- A source of the constructor of a collection can be written. -/
theorem cp_held {r : Role} (hr : ∀ t, IsColl t → r ∈ t.base) {P : Core U → Prop} (hp : ∀ c, P c → CP o c) (c : Core U) (hi : Inv E c)
    (h : P c) : Held E c.insts c.frames ⟨o, r⟩ := ((hp c h).live hr).held hi.toInvB

/-- `o` is a map or a set, and the run that created it owns the key sources `l`, also when they have been removed. -/
def WK (E : Env U) (o : Nat) (l : List (Val × Nat)) (c : Core U) : Prop :=
  CP o c ∧ ∀ p ∈ l, Held E c.insts c.frames ⟨o, .key p.1 p.2⟩

theorem wk_stable (l : List (Val × Nat)) : Stable (WK (U := U) E o l) := fun c c' h ⟨h1, h2⟩ =>
  ⟨cp_stable c c' h h1, fun p hp => (h2 p hp).ext h⟩

theorem wk_coll : Tri E o (fun _ => True) (Pkg20StdlibReactivity04.coll o) (fun m => WK (U := U) E o m.ks) := by
  intro c hi hp
  obtain ⟨a, b, d, e⟩ := Tri.coll (E := E) (o := o) (P := fun _ => True) o c hi hp
  refine ⟨a, b, d, fun m hm => ?_⟩
  obtain ⟨_, i, h1, h2⟩ := e m hm
  exact ⟨⟨i, h1, (coll_tag h2).1⟩, fun p hp => Live.held a.toInvB ⟨i, h1, (coll_tag h2).2 p hp⟩⟩

theorem wk_check (l : List (Val × Nat)) : Tri E o (WK (U := U) E o l) (Pkg20StdlibReactivity04.check ⟨o, .ver⟩) (fun _ => WK E o l) :=
  Tri.checkH isColl_ver (wk_stable l) fun c h => by
    obtain ⟨⟨i, h1, h2⟩, _⟩ := h; exact ⟨_, h2, i, i, h1, h1, rfl, rfl⟩

theorem wk_update (l : List (Val × Nat)) (g : Coll → Coll) (hg : ∀ m, ∀ p ∈ (g m).ks, p ∈ m.ks) :
    Tri E o (WK (U := U) E o l) (update o (Body.onColl g)) (fun _ => WK E o l) :=
  Tri.update (wk_stable l) o _ (onColl_tag g) fun b r hr => by
    cases b <;> simp only [Body.onColl, Body.roles, List.mem_cons, List.mem_map] at hr ⊢ <;> first
      | (rcases hr with h | h | ⟨p, h, h'⟩
         · exact .inl h
         · exact .inr (.inl h)
         · exact .inr (.inr ⟨p, hg _ p h, h'⟩))
      | exact hr

theorem mem_alookup {β : Type} {l : List (Val × β)} {k : Val} {n : β} (h : alookup l k = some n) : (k, n) ∈ l := by
  induction l with
  | nil => simp [alookup] at h
  | cons p l ih =>
    rw [show p = (p.1, p.2) from rfl, alookup_cons] at h
    split at h
    · rename_i h'; cases h; subst h'; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem Tri.mapSet (k v : Val) : Tri E o (fun _ => True) (mapSet E o k v) (fun _ => CP o) := by
  refine wk_coll.bind fun m => (wk_check _).bind fun _ => Tri.bind (Q := fun _ => WK E o m.ks) (wk_update _ _ (fun _ _ h => h)) fun _ => ?_
  refine Tri.bind (Q := fun _ => CP o) ?_ fun _ => Tri.pure (Q := fun _ => CP o) _
  split
  · refine (((Tri.newKey cp_stable o k _).mono (P' := WK E o m.ks) (fun c h => ⟨h.1, h.1⟩) fun _ _ h => h.2.2).bind fun n => ?_)
    exact (Tri.iset cp_stable _ (cp_held isColl_size fun _ h => h)).bind fun _ => Tri.increment cp_stable (cp_held isColl_ver fun _ h => h)
  · rename_i n hn
    exact (Tri.when ((Tri.increment (wk_stable _) fun c _ h => h.2 (k, n) (mem_alookup hn)).bind fun _ =>
      Tri.when (Tri.increment (wk_stable _) (cp_held isColl_ver fun _ h => h.1)))).mono (fun _ h => h) fun _ _ h => h.1

theorem mem_aerase {β : Type} {l : List (Val × β)} {k : Val} {p : Val × β} (h : p ∈ aerase l k) : p ∈ l := by
  induction l with
  | nil => simp [aerase] at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    unfold aerase at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih h)

theorem Tri.collDelete (k g : Val) : Tri E o (fun _ => True) (collDelete (U := U) o k g) (fun _ => CP o) := by
  refine wk_coll.bind fun m => (wk_check _).bind fun _ => Tri.bind (Q := fun _ => WK E o m.ks) (wk_update _ _ (fun _ _ h => mem_aerase h)) fun _ => ?_
  refine Tri.bind (Q := fun _ => CP o) (Tri.mono (P := WK E o m.ks) (Q := fun _ => WK E o m.ks) ?_ (fun _ h => h) fun _ _ h => h.1) fun _ =>
    (Tri.when ((Tri.iset cp_stable _ (cp_held isColl_size fun _ h => h)).bind fun _ => Tri.increment cp_stable (cp_held isColl_ver fun _ h => h))).bind fun _ =>
    Tri.pure (Q := fun _ => CP o) _
  split
  · rename_i n hn
    exact Tri.iset (wk_stable _) _ fun c _ h => h.2 (k, n) (mem_alookup hn)
  · exact Tri.pure (Q := fun _ => WK E o m.ks) _

theorem Tri.collClear (g : Val) : Tri E o (fun _ => True) (collClear (U := U) o g) (fun _ => CP o) := by
  refine wk_coll.bind fun m => (wk_check _).bind fun _ => (Tri.when ?_).bind fun _ => (Tri.pure (Q := fun _ => CP o) _).mono (fun _ h => h.1) fun _ _ h => h
  exact Tri.bind (Q := fun _ => WK E o m.ks) (wk_update _ _ (fun _ _ h => by simp at h)) fun _ =>
    (Tri.iset (wk_stable _) _ (cp_held isColl_size fun _ h => h.1)).bind fun _ =>
    (Tri.each fun p hp => Tri.iset (wk_stable _) _ fun c _ h => h.2 p hp).bind fun _ => Tri.increment (wk_stable _) (cp_held isColl_ver fun _ h => h.1)

theorem Tri.setAdd (k : Val) : Tri E o (fun _ => True) (setAdd (U := U) o k) (fun _ => CP o) := by
  refine cp_coll.bind fun m => cp_check.bind fun _ => (Tri.when ?_).bind fun _ => Tri.pure (Q := fun _ => CP o) _
  exact Tri.bind (Q := fun _ => CP o) (cp_update _ (fun _ _ h => h)) fun _ =>
    (Tri.iset cp_stable _ (cp_held isColl_size fun _ h => h)).bind fun _ => Tri.increment cp_stable (cp_held isColl_ver fun _ h => h)

theorem cp_mapRead (k : Val) : Tri E o (CP o) (mapRead E o (.get k)) (fun _ => CP o) :=
  (Tri.mapRead cp_stable o _).mono (fun c h => ⟨h, h⟩) fun _ _ h => h

theorem Tri.mapGetOrInsert (k v : Val) : Tri E o (fun _ => True) (mapGetOrInsert E o k v) (fun _ => CP o) := by
  refine cp_coll.bind fun m => Tri.bind (Q := fun _ => CP o) ?_ fun _ => cp_mapRead k
  split
  · exact Tri.pure (Q := fun _ => CP o) _
  · exact ((Tri.mapSet k v).mono (fun _ _ => trivial) fun _ _ h => h).bind fun _ => Tri.pure (Q := fun _ => CP o) _

theorem Tri.computedStart (k : Val) : Tri E o (fun _ => True) (computedStart (U := U) o k) (fun _ => CP o) := by
  refine (Tri.slots o).bind fun b => ?_
  split
  · refine Tri.mono (P := CP o) (Q := fun _ => CP o) ?_ (fun c h => ?_) fun _ _ h => h
    · split
      · exact Tri.pure (Q := fun _ => CP o) _
      · exact cp_check.bind fun _ => Tri.pure (Q := fun _ => CP o) _
    · obtain ⟨_, i, h1, h2⟩ := h; exact ⟨i, h1, by rw [h2]; exact .inl rfl⟩
  · exact Tri.fail _ (by simp)

theorem Tri.computedEnd (k : Val) (v : Option Val) : Tri E o (CP o) (computedEnd E o k v) (fun _ => CP o) := by
  refine Tri.bind (Q := fun _ => CP o) ?_ fun _ => cp_mapRead k
  split
  · exact ((Tri.mapSet k _).mono (fun _ _ => trivial) fun _ _ h => h).bind fun _ => Tri.pure (Q := fun _ => CP o) _
  · exact Tri.pure (Q := fun _ => CP o) _

/-! ### SvelteDate -/

def IsDate (t : Tag) : Prop := t = .date
def DP (o : Nat) (c : Core U) : Prop := Has o IsDate c
theorem dp_stable : Stable (DP (U := U) o) := has_stable _ _
theorem isDate_time (t : Tag) (h : IsDate t) : .time ∈ t.base := by cases h; simp [Tag.base]

theorem Tri.date : Tri E o (fun _ => True) (date (U := U) o)
    (fun d c => DP o c ∧ ∃ i, c.insts[o]? = some i ∧ i.body = .date d.1 d.2) := by
  refine (Tri.slots o).bind fun b => ?_
  split
  · rename_i t ms
    refine (Tri.pure (Q := fun (d : T × List (String × Nat)) c => DP o c ∧ ∃ i, c.insts[o]? = some i ∧ i.body = .date d.1 d.2) _).mono (fun c h => ?_) fun _ _ h => h
    obtain ⟨_, i, h1, h2⟩ := h; exact ⟨⟨i, h1, by rw [h2]; rfl⟩, i, h1, h2⟩
  · exact Tri.fail _ (by simp)

theorem dp_date : Tri E o (DP (U := U) o) (Pkg20StdlibReactivity04.date o) (fun _ => DP o) :=
  Tri.date.mono (fun _ _ => trivial) fun _ _ h => h.1

theorem Tri.version {P : Core U → Prop} (s : Sig) : Tri E o P (version s) (fun _ => P) :=
  Tri.ro (fun _ => rfl) (fun c => by simp [Pkg20StdlibReactivity04.version]) (fun c c' h => (Par.version s c c' h).1) fun _ _ h _ => h
theorem Tri.peek {P : Core U → Prop} (s : Sig) : Tri E o P (peek s) (fun _ => P) :=
  Tri.ro (fun _ => rfl) (fun c => by simp [Pkg20StdlibReactivity04.peek]) (fun c c' h => (Par.peek s c c' h).1) fun _ _ h _ => h

theorem onDate_tag (g : T → List (String × Nat) → T × List (String × Nat)) (b : Body U) : (b.onDate g).tag = b.tag := by cases b <;> rfl

/-- The derived of the method `m` exists. -/
def HasMeth (o : Nat) (m : String) (c : Core U) : Prop := DP o c ∧ Live c ⟨o, .meth m⟩

theorem Tri.newMethod (m : String) : Tri E o (fun _ => True) (newMethod E o m) (fun _ => HasMeth o m) := by
  refine Tri.date.bind fun d => ((Tri.version _).mono (fun _ h => h.1) fun _ _ h => h).bind fun n => ?_
  intro c hi hd
  obtain ⟨a, b⟩ := add_inv hi o (.meth m) rfl (E.dres m [] d.1) (Body.onDate fun t ms => (t, ms ++ [(m, n)])) (onDate_tag _) (fun b r hr => by
    cases b <;> simp only [Body.onDate, Body.roles, List.map_append, List.map_cons, List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢ <;>
      first
      | exact .inl hr
      | (rcases hr with h | h | h
         · exact .inl (.inl h)
         · exact .inl (.inr h)
         · exact .inr h))
  refine ⟨a, b, fun _ => ⟨by simp, fun c' e1 e2 => ⟨rfl, update_view _ _ _ _ (createInstance_view _ _ _ _ e1), createInstance_nil _ _ _ e2⟩⟩, fun _ _ => ?_⟩
  refine ⟨dp_stable c _ b hd, ?_⟩
  obtain ⟨i, h1, h2⟩ := hd
  refine ⟨{ i with body := i.body.onDate fun t ms => (t, ms ++ [(m, n)]) }, ?_, ?_⟩
  · show (Pkg20StdlibReactivity04.update o _ (createInstance E ⟨o, .meth m⟩ (E.dres m [] d.1) c).2).2.insts[o]? = _
    simp [update_get, (createInstance_fields (E := E) _ _ _).1, h1]
  · cases hb : i.body <;> simp [hb, Body.tag, IsDate] at h2; simp [Body.onDate, Body.roles]

theorem akeys_map_meth (ms : List (String × Nat)) : (ms.map fun p => Role.meth p.1) = (akeys ms).map .meth := by
  simp [akeys, List.map_map, Function.comp_def]

theorem Tri.refresh (m : String) : Tri E o (fun c => Has o IsDate c ∧ ∃ i t ms, c.insts[o]? = some i ∧ i.body = .date t ms ∧ m ∈ akeys ms)
    (refresh E o m) (fun _ => HasMeth o m) := by
  have aset_keys : ∀ (ms : List (String × Nat)) (n : Nat), akeys (if m ∈ akeys ms then aset ms m n else ms) = akeys ms := by
    intro ms n; split
    · rename_i h; exact akeys_aset_mem ms n h
    · rfl
  -- the derived exists before
  have hR : Stable (U := U) (fun _ => True) := Stable.true
  intro c hi hp
  obtain ⟨hh, i, t, ms, h1, h2, h3⟩ := hp
  have hlive : HasMeth o m c := ⟨hh, i, h1, by rw [h2]; simp only [Body.roles, akeys_map_meth, List.mem_cons, List.mem_map]; exact .inr ⟨m, h3, rfl⟩⟩
  have hd : ∀ c : Core U, ∀ t ms, (Pkg20StdlibReactivity04.slots o c).1 = .ok (.date t ms) →
      Pkg20StdlibReactivity04.refresh E o m c =
        if alookup ms m = some (c.cells ⟨o, .time⟩).ver then (.ok (), c)
        else Pkg20StdlibReactivity04.update o (Body.onDate fun t ms => (t, if m ∈ akeys ms then aset ms m (c.cells ⟨o, .time⟩).ver else ms))
          { c with cells := if Val.seq (c.cells ⟨o, .meth m⟩).val (E.dres m [] t) then c.cells else setCell c.cells ⟨o, .meth m⟩ ⟨E.dres m [] t, (c.cells ⟨o, .meth m⟩).ver + 1⟩ } := by
    intro c t ms h
    have h' : Pkg20StdlibReactivity04.slots o c = (.ok (.date t ms), c) := Prod.ext h (slots_state o c)
    have h'' : Pkg20StdlibReactivity04.date o c = (.ok (t, ms), c) := bind_ok h'
    exact bind_ok h''
  have hs1 : (Pkg20StdlibReactivity04.slots o c).1 = .ok (.date t ms) := by simp [Pkg20StdlibReactivity04.slots, h1, h2]
  rw [hd c t ms hs1]
  split
  · rename_i hv
    refine ⟨hi, Ext.refl c, fun _ => ⟨by simp, fun c' e1 e2 => ?_⟩, fun _ _ => hlive⟩
    rw [hd c' t ms ((slots_view e1 o).trans hs1), (view_outside e1).1, ite_eq_left hv]
    exact ⟨rfl, e1, e2⟩
  · rename_i hv
    let cc : Core U := { c with cells := if Val.seq (c.cells ⟨o, .meth m⟩).val (E.dres m [] t) then c.cells else setCell c.cells ⟨o, .meth m⟩ ⟨E.dres m [] t, (c.cells ⟨o, .meth m⟩).ver + 1⟩ }
    have hicc : Inv E cc := ⟨⟨hi.nodup, hi.frames, hi.cre, hi.writes⟩, hi.links⟩
    have hecc : Ext c cc := ⟨rfl, rfl, fun _ i h => ⟨i, h, rfl, rfl⟩, Nat.le_refl _, fun f h => ⟨f, h, rfl, rfl, fun _ h => h⟩⟩
    obtain ⟨a, b, _, _⟩ := Tri.update (E := E) (o := o) hR o (Body.onDate fun t ms => (t, if m ∈ akeys ms then aset ms m (c.cells ⟨o, .time⟩).ver else ms)) (onDate_tag _)
      (fun b r hr => by cases b <;> simp only [Body.onDate, Body.roles, akeys_map_meth, aset_keys] at hr ⊢ <;> exact hr) cc hicc trivial
    refine ⟨a, hecc.trans b, fun _ => ⟨by simp [Pkg20StdlibReactivity04.update], fun c' e1 e2 => ?_⟩, fun _ _ => ?_⟩
    · rw [hd c' t ms ((slots_view e1 o).trans hs1), (view_outside e1).1, ite_eq_right hv]
      refine ⟨rfl, update_view _ _ _ _ ?_, e2⟩
      simp only [Core.view, View.mk.injEq] at e1 ⊢
      exact ⟨e1.1, trivial, e1.2.2⟩
    · refine ⟨has_stable _ _ c _ (hecc.trans b) hh, ?_⟩
      refine ⟨{ i with body := i.body.onDate fun t ms => (t, if m ∈ akeys ms then aset ms m (c.cells ⟨o, .time⟩).ver else ms) }, ?_, ?_⟩
      · simp [update_get, h1]
      · simp only [h2, Body.onDate, Body.roles, akeys_map_meth, aset_keys, List.mem_cons, List.mem_map]
        exact .inr ⟨m, h3, rfl⟩

theorem Tri.dateGet (m : String) (args : List Val) : Tri E o (fun _ => True) (dateGet E o m args) (fun _ => DP o) := by
  refine Tri.date.bind fun d => ?_
  split
  · refine Tri.bind (Q := fun _ => HasMeth o m) ?_ fun _ => ?_
    · split
      · rename_i h
        exact (Tri.refresh m).mono (fun c h' => by obtain ⟨a, i, h1, h2⟩ := h'; exact ⟨a, i, d.1, d.2, h1, h2, h⟩) fun _ _ h => h
      · exact (Tri.newMethod m).mono (fun _ _ => trivial) fun _ _ h => h
    · exact ((Tri.get' dp_stable).mono (fun c h => ⟨h.2, h.1⟩) fun _ _ h => h).bind fun v => Tri.pure (Q := fun _ => DP o) _
  · exact ((Tri.getS dp_stable fun c h => h.live isDate_time).mono (fun _ h => h.1) fun _ _ h => h).bind fun _ => Tri.pure (Q := fun _ => DP o) _

theorem Tri.dateSet (m : String) (args : List Val) : Tri E o (fun _ => True) (dateSet E o m args) (fun _ => DP o) := by
  refine Tri.date.bind fun d => ?_
  refine ((Tri.checkH isDate_time dp_stable fun c h => ?_).mono (fun _ h => h.1) fun _ _ h => h).bind fun _ => ?_
  · obtain ⟨i, h1, h2⟩ := h; exact ⟨_, h2, i, i, h1, h1, rfl, rfl⟩
  · refine (Tri.update dp_stable o _ (onDate_tag _) fun b r hr => ?_).bind fun _ => (Tri.iset dp_stable _ fun c hi h => (h.live isDate_time).held hi.toInvB).bind fun _ => Tri.pure (Q := fun _ => DP o) _
    cases b <;> exact hr

/-! ### SvelteURL and SvelteURLSearchParams -/

def IsUrl (t : Tag) : Prop := ∃ p, t = .url p
def IsParams (t : Tag) : Prop := ∃ u, t = .params u

theorem isUrl_comp (r : Role) (h : r ∈ Comp.all.map Role.comp ++ [.href, .origin]) (t : Tag) (ht : IsUrl t) : r ∈ t.base := by
  obtain ⟨p, rfl⟩ := ht; exact h
theorem isParams_ver (t : Tag) (ht : IsParams t) : .ver ∈ t.base := by obtain ⟨p, rfl⟩ := ht; simp [Tag.base]

theorem onUrl_tag (u : U) (b : Body U) : (b.onUrl u).tag = b.tag := by cases b <;> rfl
theorem onParams_tag (g : PList → Bool → PList × Bool) (b : Body U) : (b.onParams g).tag = b.tag := by cases b <;> rfl
theorem onUrl_roles (u : U) (b : Body U) : (b.onUrl u).roles = b.roles := by cases b <;> rfl
theorem onParams_roles (g : PList → Bool → PList × Bool) (b : Body U) : (b.onParams g).roles = b.roles := by cases b <;> rfl

/-- The instance `x` is the `SvelteURL` or the search params of the `SvelteURL` `o`, or the other way round:
    created by the run that created `o`. -/
def Kin (o x : Nat) (T : Tag → Prop) (c : Core U) : Prop := ∃ t, T t ∧ Peer o x t c

theorem kin_stable (x : Nat) (T : Tag → Prop) : Stable (Kin (U := U) o x T) := by
  rintro c c' h ⟨t, h1, h2⟩; exact ⟨t, h1, peer_stable _ _ _ c c' h h2⟩

theorem Kin.live {x : Nat} {T : Tag → Prop} {c : Core U} (h : Kin o x T c) {r : Role} (hr : ∀ t, T t → r ∈ t.base) : Live c ⟨x, r⟩ := by
  obtain ⟨t, h1, h2⟩ := h; exact h2.live (hr t h1)

theorem kin_self {T : Tag → Prop} {c : Core U} (h : Has o T c) : Kin o o T c := by
  obtain ⟨i, h1, h2⟩ := h; exact ⟨_, h2, i, i, h1, h1, rfl, rfl⟩

theorem Tri.url {x : Nat} : Tri E o (Kin o x IsUrl) (url (U := U) x) (fun d => Peer o x (.url d.2)) := by
  refine (Tri.slots x).bind fun b => ?_
  split
  · rename_i u p
    refine (Tri.pure (Q := fun (d : U × Nat) c => Peer o x (.url d.2) c) _).mono (fun c h => ?_) fun _ _ h => h
    obtain ⟨⟨t, _, h2⟩, i, h3, h4⟩ := h
    obtain ⟨i', j, k1, k2, k3, k4⟩ := h2
    rw [h3] at k2; cases k2
    exact ⟨i', i, k1, h3, by rw [h4]; rfl, k4⟩
  · exact Tri.fail _ (by simp)

theorem Tri.params {x : Nat} : Tri E o (Kin o x IsParams) (params (U := U) x) (fun d => Peer o x (.params d.2.1)) := by
  refine (Tri.slots x).bind fun b => ?_
  split
  · rename_i L u upd
    refine (Tri.pure (Q := fun (d : PList × Option Nat × Bool) c => Peer o x (.params d.2.1) c) _).mono (fun c h => ?_) fun _ _ h => h
    obtain ⟨⟨t, _, h2⟩, i, h3, h4⟩ := h
    obtain ⟨i', j, k1, k2, k3, k4⟩ := h2
    rw [h3] at k2; cases k2
    exact ⟨i', i, k1, h3, by rw [h4]; rfl, k4⟩
  · exact Tri.fail _ (by simp)

theorem kp_update {x : Nat} (g : PList → Bool → PList × Bool) {P : Core U → Prop} (hs : Stable P) :
    Tri E o P (update x (Body.onParams g)) (fun _ => P) :=
  Tri.update hs x _ (onParams_tag g) fun b r hr => by rw [onParams_roles] at hr; exact hr

theorem kp_check {x : Nat} : Tri E o (Kin (U := U) o x IsParams) (Pkg20StdlibReactivity04.check ⟨x, .ver⟩) (fun _ => Kin o x IsParams) :=
  Tri.checkH isParams_ver (kin_stable _ _) fun _ h => h

theorem peer_params {x : Nat} {u : Option Nat} {c : Core U} (h : Peer o x (.params u) c) : Kin o x IsParams c := ⟨_, ⟨u, rfl⟩, h⟩

theorem kin_ver {x : Nat} (c : Core U) (hi : Inv E c) (h : Kin o x IsParams c) : Held E c.insts c.frames ⟨x, .ver⟩ :=
  (h.live isParams_ver).held hi.toInvB

theorem Tri.replaceParams (x : Nat) (src : PList) : Tri E o (Kin o x IsParams) (replaceParams E x src) (fun _ => Kin o x IsParams) := by
  refine (Tri.params.mono (fun _ h => h) fun _ _ h => peer_params h).bind fun d => ?_
  split
  · exact Tri.pure (Q := fun _ => Kin o x IsParams) _
  split
  · exact Tri.pure (Q := fun _ => Kin o x IsParams) _
  · exact kp_check.bind fun _ => (kp_update _ (kin_stable _ _)).bind fun _ => (Tri.increment (kin_stable _ _) kin_ver).bind fun _ => kp_update _ (kin_stable _ _)

theorem firstOf_mem (s : Setter) : Role.comp (firstOf s) ∈ Comp.all.map Role.comp ++ [.href, .origin] :=
  List.mem_append_left _ (List.mem_map_of_mem (FullURL.Comp.mem_all _))

theorem Tri.urlSet (x : Nat) (s : Setter) (v : String) : Tri E o (Kin o x IsUrl) (urlSet E x s v) (fun _ => Kin o x IsUrl) := by
  refine Tri.url.bind fun d => ?_
  let P : Core U → Prop := Peer o x (.url d.2)
  have hs : Stable P := peer_stable _ _ _
  refine Tri.mono (P := P) (Q := fun _ => Kin o x IsUrl) ?_ (fun _ h => h) fun _ _ h => h
  refine (Tri.checkS (P := P) (.url d.2) (firstOf_mem s) (fun _ h => h) hs).bind fun _ => ?_
  refine (Tri.update hs x _ (onUrl_tag _) fun b r hr => by rw [onUrl_roles] at hr; exact hr).bind fun _ => ?_
  have hl : ∀ r ∈ Comp.all.map Role.comp ++ [.href, .origin], ∀ c, Inv E c → P c → Held E c.insts c.frames ⟨x, r⟩ :=
    fun r hr c hi h => (Peer.live h hr).held hi.toInvB
  refine (Tri.each fun c _ => Tri.iset hs _ (hl _ (List.mem_append_left _ (List.mem_map_of_mem (FullURL.Comp.mem_all c))))).bind fun _ =>
    (Tri.iset hs _ (hl .href (by simp))).bind fun _ => (Tri.iset hs _ (hl .origin (by simp))).bind fun _ => ?_
  split
  · intro c hi h
    have hk : Kin o d.2 IsParams c := peer_params (h.url_params hi.links)
    obtain ⟨a, b, e, f⟩ := (Tri.replaceParams (E := E) (o := o) d.2 (E.url.params (E.url.set d.1 s v))) c hi hk
    exact ⟨a, b, e, fun _ _ => ⟨_, ⟨d.2, rfl⟩, hs c _ b h⟩⟩
  · exact (Tri.pure (Q := fun _ => Kin o x IsUrl) _).mono (fun c h => ⟨_, ⟨d.2, rfl⟩, h⟩) fun _ _ h => h

theorem Tri.updateURL (x : Nat) : Tri E o (Kin o x IsParams) (updateURL E x) (fun _ => Kin o x IsParams) := by
  refine Tri.params.bind fun d => ?_
  split
  · exact (Tri.pure (Q := fun _ => Kin o x IsParams) _).mono (fun _ h => peer_params h) fun _ _ h => h
  · rename_i u hu
    split
    · exact (Tri.pure (Q := fun _ => Kin o x IsParams) _).mono (fun _ h => peer_params h) fun _ _ h => h
    · rw [hu]
      let P : Core U → Prop := Peer o x (.params (some u))
      have hs : Stable P := peer_stable _ _ _
      refine Tri.mono (P := P) (Q := fun _ => Kin o x IsParams) ?_ (fun _ h => h) fun _ _ h => h
      refine (kp_update _ hs).bind fun _ => Tri.bind (Q := fun _ => P) ?_ fun _ => (kp_update _ hs).mono (fun _ h => h) fun _ _ h => peer_params h
      intro c hi h
      have hk : Kin o u IsUrl c := ⟨_, ⟨x, rfl⟩, h.params_url hi.links⟩
      obtain ⟨a, b, e, f⟩ := (Tri.urlSet (E := E) (o := o) u (.comp .search) (searchStr (E.url.ser d.1))) c hi hk
      exact ⟨a, b, e, fun _ _ => hs c _ b h⟩

theorem Tri.parWrite (w : POp) : Tri E o (Kin o o IsParams) (parWrite E o w) (fun _ => Kin o o IsParams) := by
  refine (Tri.params.mono (fun _ h => h) fun _ _ h => peer_params h).bind fun d => ?_
  exact kp_check.bind fun _ => (kp_update _ (kin_stable _ _)).bind fun _ =>
    (Tri.when ((Tri.updateURL o).bind fun _ => Tri.increment (kin_stable _ _) kin_ver)).bind fun _ => Tri.pure (Q := fun _ => Kin o o IsParams) _

theorem Tri.parRead (r : PRead) : Tri E o (Kin o o IsParams) (parRead E o r) (fun _ => Kin o o IsParams) := by
  refine (Tri.params.mono (fun _ h => h) fun _ _ h => peer_params h).bind fun d => ?_
  refine (Tri.getS (kin_stable _ _) fun c h => h.live isParams_ver).bind fun _ => ?_
  exact (Tri.params.mono (fun _ h => h) fun _ _ h => peer_params h).bind fun _ => Tri.pure (Q := fun _ => Kin o o IsParams) _

theorem Tri.urlGet (r : URead) : Tri E o (Kin o o IsUrl) (urlGet E o r) (fun _ => Kin o o IsUrl) := by
  have hs : Stable (Kin (U := U) o o IsUrl) := kin_stable _ _
  refine (Tri.url.mono (fun _ h => h) fun d _ h => (⟨_, ⟨d.2, rfl⟩, h⟩ : Kin o o IsUrl _)).bind fun d => ?_
  refine (Tri.each (P := Kin o o IsUrl) fun s hm => ?_).bind fun _ => ?_
  · refine (Tri.getS hs fun c h => h.live (isUrl_comp s ?_)).bind fun _ => Tri.pure (Q := fun _ => Kin o o IsUrl) _
    cases r <;> simp only [URead.roles, List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hm ⊢
    · subst hm; exact .inl (List.mem_map_of_mem (FullURL.Comp.mem_all _))
    · rcases hm with h | h <;> subst h <;> exact .inl (List.mem_map_of_mem (FullURL.Comp.mem_all _))
    · rcases hm with h | h | h | h <;> subst h <;> first
        | exact .inl (List.mem_map_of_mem (FullURL.Comp.mem_all _))
        | exact .inr (.inr rfl)
    · rcases hm with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · cases r <;> first
      | exact (Tri.peek _).bind fun v => Tri.pure (Q := fun _ => Kin o o IsUrl) _
      | exact Tri.pure (Q := fun _ => Kin o o IsUrl) _

/-- A method that starts with the slots of a class, on an instance that may be of another class. -/
theorem Tri.guard {Q : α → Core U → Prop} {T : Tag → Prop} [DecidablePred T] {m : M U α}
    (h : Tri E o (Kin o o T) m Q) (hf : ∀ c : Core U, ¬ Has o T c → m c = (.error .typeError, c)) :
    Tri E o (fun _ => True) m (fun a c => Q a c) := by
  intro c hi _
  by_cases hc : Has o T c
  · exact h c hi (kin_self hc)
  · rw [hf c hc]
    refine ⟨hi, Ext.refl c, fun _ => ⟨by simp, fun c' e1 e2 => ?_⟩, fun a ha => by cases ha⟩
    have hc' : ¬ Has o T c' := by
      rintro ⟨i, h1, h2⟩
      have := (view_outside e1).2.2 o
      rw [h1] at this
      cases hi' : c.insts[o]? with
      | none => simp [hi'] at this
      | some j => simp only [hi', Option.map_some, Option.some.injEq] at this; exact hc ⟨j, hi', this ▸ h2⟩
    rw [hf c' hc']; exact ⟨rfl, e1, e2⟩

theorem url_fail (x : Nat) (c : Core U) (h : ¬ Has x IsUrl c) : url x c = (.error .typeError, c) := by
  have h2 := slots_state x c
  show M.bind (slots x) _ c = _
  rcases hs : slots x c with ⟨r, c'⟩
  rw [hs] at h2; cases h2
  simp only [M.bind, hs]
  unfold slots at hs
  split at hs
  · rename_i i hi
    cases hs
    cases hb : i.body <;> first
      | rfl
      | exact absurd ⟨i, hi, by rw [hb]; exact ⟨_, rfl⟩⟩ h
  · cases hs; rfl

theorem params_fail (x : Nat) (c : Core U) (h : ¬ Has x IsParams c) : params x c = (.error .typeError, c) := by
  have h2 := slots_state x c
  show M.bind (slots x) _ c = _
  rcases hs : slots x c with ⟨r, c'⟩
  rw [hs] at h2; cases h2
  simp only [M.bind, hs]
  unfold slots at hs
  split at hs
  · rename_i i hi
    cases hs
    cases hb : i.body <;> first
      | rfl
      | exact absurd ⟨i, hi, by rw [hb]; exact ⟨_, rfl⟩⟩ h
  · cases hs; rfl

/-! ### All calls -/

theorem call_tri (a : Call) : Tri E o (fun _ => True) (call E o a) (fun _ _ => True) := by
  classical
  have weak : ∀ {α : Type} {P : Core U → Prop} {Q : α → Core U → Prop} {m : M U α}, Tri E o P m Q → (∀ c, P c) → Tri E o (fun _ => True) m (fun _ _ => True) :=
    fun h hp => h.mono (fun c _ => hp c) fun _ _ _ => trivial
  have sl : ∀ {f : Body U → M U Out}, (∀ b, Tri E o (fun _ => True) (f b) (fun _ _ => True)) → Tri E o (fun _ => True) (slots o >>= f) (fun _ _ => True) :=
    fun h => (Tri.slots o).bind fun b => (h b).mono (fun _ _ => trivial) fun _ _ h => h
  cases a with
  | read r => exact Tri.readColl Stable.true o r
  | setMethod op a => exact Tri.setMethod Stable.true o op a
  | set k v => exact sl fun b => by split <;> first | exact weak (Tri.mapSet k v) fun _ => trivial | exact Tri.fail _ (by simp)
  | add k => exact sl fun b => by split <;> first | exact weak (Tri.setAdd k) fun _ => trivial | exact Tri.fail _ (by simp)
  | delete k => exact sl fun b => by split <;> first | exact weak (Tri.collDelete k _) fun _ => trivial | exact Tri.fail _ (by simp)
  | clear => exact sl fun b => by split <;> first | exact weak (Tri.collClear _) fun _ => trivial | exact Tri.fail _ (by simp)
  | getOrInsert k v => exact sl fun b => by split <;> first | exact weak (Tri.mapGetOrInsert k v) fun _ => trivial | exact Tri.fail _ (by simp)
  | dateGet m args => exact weak (Tri.dateGet m args) fun _ => trivial
  | dateSet m args => exact weak (Tri.dateSet m args) fun _ => trivial
  | urlGet r => exact weak (Tri.guard (Tri.urlGet r) fun c h => bind_error (url_fail o c h)) fun _ => trivial
  | urlSet s v =>
    exact weak (Tri.guard ((Tri.urlSet o s v).bind fun _ => Tri.pure (Q := fun _ _ => True) (Out.val .undef) |>.mono (fun _ _ => trivial) fun _ _ h => h)
      fun c h => bind_error (bind_error (url_fail o c h))) fun _ => trivial
  | parRead r => exact weak (Tri.guard (Tri.parRead r) fun c h => bind_error (params_fail o c h)) fun _ => trivial
  | parWrite w => exact weak (Tri.guard (Tri.parWrite w) fun c h => bind_error (params_fail o c h)) fun _ => trivial

/-- CheckMutation at the start of a method. -/
theorem check_error {s : Sig} {f : Unit → M U α} {c : Core U} (h : c.blocked s = true) :
    (check s >>= f) c = (.error .unsafeMutation, c) := bind_error (by simp [check, h])

theorem slots_ok {c : Core U} {x : Nat} {i : Inst U} (h : c.insts[x]? = some i) : slots x c = (.ok i.body, c) := by simp [slots, h]

/-- A mutating call that is not allowed throws `state_unsafe_mutation`, and nothing changes: no instance,
    no source, no dependency. -/
theorem call_blocked {c : Core U} (hi : Inv E c) {i : Inst U} (h : c.insts[o]? = some i) (a : Call)
    (hm : mutates i.body a = true) (hb : blk E c o = true) : call E o a c = (.error .unsafeMutation, c) := by
  have hs := slots_ok h
  have bl : ∀ r ∈ i.body.tag.base, c.blocked ⟨o, r⟩ = true := fun r hr => by
    rw [blocked_eq hi.toInvB ⟨i, h, Tag.base_roles _ _ hr⟩ (Tag.base_base _ _ hr)]; exact hb
  cases hbd : i.body with
  | map m =>
    rw [hbd] at hs hm bl
    have hc : coll o c = (.ok m, c) := bind_ok hs
    have hv := bl .ver (by simp [Body.tag, Tag.base])
    have hset : ∀ k v, mapSet E o k v c = (.error .unsafeMutation, c) := fun k v => (bind_ok hc).trans (check_error hv)
    cases a <;> simp [mutates] at hm
    · exact (bind_ok hs).trans (hset _ _)
    · exact (bind_ok hs).trans ((bind_ok hc).trans (check_error hv))
    · exact (bind_ok hs).trans ((bind_ok hc).trans (check_error hv))
    · refine (bind_ok hs).trans ((bind_ok hc).trans (bind_error ?_))
      rw [ite_eq_right hm]
      exact bind_error (hset _ _)
  | set m =>
    rw [hbd] at hs hm bl
    have hc : coll o c = (.ok m, c) := bind_ok hs
    have hv := bl .ver (by simp [Body.tag, Tag.base])
    cases a <;> simp [mutates] at hm <;> exact (bind_ok hs).trans ((bind_ok hc).trans (check_error hv))
  | date t ms =>
    rw [hbd] at hs hm bl
    have hc : date o c = (.ok (t, ms), c) := bind_ok hs
    cases a <;> simp [mutates] at hm
    exact (bind_ok hc).trans (check_error (bl .time (by simp [Body.tag, Tag.base])))
  | url u p =>
    rw [hbd] at hs hm bl
    have hc : url o c = (.ok (u, p), c) := bind_ok hs
    cases a <;> simp [mutates] at hm
    exact bind_error ((bind_ok hc).trans (check_error (bl _ (firstOf_mem _))))
  | params L u upd =>
    rw [hbd] at hs hm bl
    have hc : params o c = (.ok (L, u, upd), c) := bind_ok hs
    cases a <;> simp [mutates] at hm
    exact (bind_ok hc).trans (check_error (bl .ver (by simp [Body.tag, Tag.base])))

/-! ### Reading methods and the runs in progress -/

theorem Par.keySource (x : Nat) (k v : Val) : Par (keySource E x k v) := (Par.coll x).bind fun m => by
  split
  · exact Par.pure _
  · split
    · exact (Par.newKey x k v).bind fun _ => Par.pure _
    · exact Par.pure _

theorem Par.readKey (x : Nat) (k v : Val) : Par (readKey E x k v) := (Par.keySource x k v).bind fun r => by
  split <;> exact (Par.get _).bind fun _ => Par.pure _

theorem Par.readColl (x : Nat) (r : SMap.Read Val) : Par (readColl E x r) := (Par.slots x).bind fun b => by
  have post : ∀ g : Coll → Out, Par (U := U) (Pkg20StdlibReactivity04.coll x >>= fun m => Pure.pure (g m)) := fun g => (Par.coll x).bind fun _ => Par.pure _
  split
  · cases r with
    | get k => exact (Par.readKey x k _).bind fun _ => post _
    | has k => exact (Par.readKey x k _).bind fun _ => post _
    | keys => exact (Par.get _).bind fun _ => post _
    | values =>
      refine Par.bind ?_ fun _ => post _
      exact (Par.get _).bind fun _ => (Par.coll x).bind fun m => (Par.each (fun k => (Par.keySource x k _).bind fun _ => Par.pure _) _).bind fun _ =>
        (Par.coll x).bind fun m => Par.each (fun p => (Par.get _).bind fun _ => Par.pure _) _
    | size => exact (Par.get _).bind fun _ => post _
  · cases r with
    | get k => exact Par.fail _
    | has k => exact (Par.readKey x k _).bind fun _ => post _
    | keys => exact (Par.get _).bind fun _ => post _
    | values => exact (Par.get _).bind fun _ => post _
    | size => exact (Par.get _).bind fun _ => Par.pure _
  · exact Par.fail _

theorem Par.setMethod (x : Nat) (op : SetOp) (a : Arg) : Par (setMethod E x op a) := (Par.slots x).bind fun b => by
  have hk : Par (argKeys E a) := by
    cases a with
    | native l => exact Par.pure _
    | obj i => exact (Par.readColl i _).bind fun x => by split <;> exact Par.pure _
  have hh : ∀ k, Par (argHas E a k) := by
    intro k
    cases a with
    | native l => exact Par.pure _
    | obj i => exact (Par.readColl i _).bind fun x => Par.pure _
  have hl : ∀ stop l, Par (hasLoop E a stop l) := by
    intro stop l
    induction l with
    | nil => exact Par.pure _
    | cons e l ih => exact (hh e).bind fun b => by split <;> first | exact Par.pure _ | exact ih.bind fun _ => Par.pure _
  split
  · refine (Par.get _).bind fun _ => (Par.coll x).bind fun m => Par.bind ?_ fun size => ?_
    · cases a with
      | native l => exact Par.pure _
      | obj i => exact (Par.readColl i _).bind fun x => by split <;> first | exact Par.pure _ | exact Par.fail _
    · cases op <;> simp only [] <;> (try split) <;> first
        | exact hk.bind fun ks => Par.new _
        | exact (hl _ _).bind fun ks => Par.new _
        | exact hk.bind fun ks => Par.pure _
        | exact (hl _ _).bind fun ks => Par.pure _
        | exact Par.pure _
  · exact Par.fail _

theorem Par.date (x : Nat) : Par (date (U := U) x) := (Par.slots x).bind fun b => by split <;> first | exact Par.pure _ | exact Par.fail _
theorem Par.url (x : Nat) : Par (url (U := U) x) := (Par.slots x).bind fun b => by split <;> first | exact Par.pure _ | exact Par.fail _
theorem Par.params (x : Nat) : Par (params (U := U) x) := (Par.slots x).bind fun b => by split <;> first | exact Par.pure _ | exact Par.fail _

theorem Par.dateGet (x : Nat) (m : String) (args : List Val) : Par (dateGet E x m args) := (Par.date x).bind fun d => by
  split
  · refine Par.bind ?_ fun _ => (Par.get _).bind fun _ => Par.pure _
    split
    · refine (Par.date x).bind fun d => (Par.version _).bind fun n => ?_
      intro c c' h
      have hc := (view_outside h).1
      simp only [hc]
      split
      · exact ⟨rfl, h⟩
      · refine ⟨rfl, update_view _ _ _ _ ?_⟩
        simp only [Core.view, View.mk.injEq] at h ⊢
        exact ⟨h.1, trivial, h.2.2⟩
    · refine (Par.date x).bind fun d => (Par.version _).bind fun n => ?_
      exact fun c c' h => ⟨rfl, update_view _ _ _ _ (createInstance_view _ _ _ _ h)⟩
  · exact (Par.get _).bind fun _ => Par.pure _

/-- lib.reactivity.builtins.untracked: a reading method gives the same result and changes the instances in the same
    way whichever runs are in progress and whether or not the call is in `untrack`. -/
theorem call_par (a : Call) (h : a.reads = true) (x : Nat) : Par (call E x a) := by
  cases a <;> simp [Call.reads] at h
  · exact Par.readColl x _
  · exact Par.setMethod x _ _
  · exact Par.dateGet x _ _
  · refine (Par.url x).bind fun d => (Par.each (fun s => (Par.get _).bind fun _ => Par.pure _) _).bind fun _ => ?_
    split <;> first
      | exact (Par.peek _).bind fun _ => Par.pure _
      | exact Par.pure _
  · exact (Par.params x).bind fun d => (Par.get _).bind fun _ => (Par.params x).bind fun _ => Par.pure _

/-! ### The dependencies of a call -/

section
variable {S : List Nat}

theorem Rd.new (i : Init U) : Rd S (new E i) := by
  cases i with
  | map l => exact (Rd.construct _).bind fun _ => Rd.pure _
  | set l => exact (Rd.construct _).bind fun _ => Rd.pure _
  | date t => exact (Rd.construct _).bind fun _ => Rd.pure _
  | params L => exact (Rd.construct _).bind fun _ => Rd.pure _
  | url u => exact fun c => ((Rd.construct (S := S) (E := E) (.url u (c.insts.length + 1))).bind fun o => (Rd.construct _).bind fun _ => Rd.pure (Out.val (.ref o))) c

theorem Rd.keySource (x : Nat) (k v : Val) : Rd S (keySource E x k v) := (Rd.coll x).bind fun m => by
  split
  · exact Rd.pure _
  · split
    · exact (Rd.newKey x k v).bind fun _ => Rd.pure _
    · exact Rd.pure _

theorem Rd.readKey {x : Nat} (hx : x ∈ S) (k v : Val) : Rd S (readKey E x k v) := (Rd.keySource x k v).bind fun r => by
  split <;> exact (Rd.get hx).bind fun _ => Rd.pure _

theorem Rd.readColl {x : Nat} (hx : x ∈ S) (r : SMap.Read Val) : Rd S (readColl E x r) := (Rd.slots x).bind fun b => by
  have post : ∀ g : Coll → Out, Rd (U := U) S (Pkg20StdlibReactivity04.coll x >>= fun m => Pure.pure (g m)) := fun g => (Rd.coll x).bind fun _ => Rd.pure _
  split
  · cases r with
    | get k => exact (Rd.readKey hx k _).bind fun _ => post _
    | has k => exact (Rd.readKey hx k _).bind fun _ => post _
    | keys => exact (Rd.get hx).bind fun _ => post _
    | values =>
      refine Rd.bind ?_ fun _ => post _
      exact (Rd.get hx).bind fun _ => (Rd.coll x).bind fun m => (Rd.each (fun k => (Rd.keySource x k _).bind fun _ => Rd.pure _) _).bind fun _ =>
        (Rd.coll x).bind fun m => Rd.each (fun p => (Rd.get hx).bind fun _ => Rd.pure _) _
    | size => exact (Rd.get hx).bind fun _ => post _
  · cases r with
    | get k => exact Rd.fail _
    | has k => exact (Rd.readKey hx k _).bind fun _ => post _
    | keys => exact (Rd.get hx).bind fun _ => post _
    | values => exact (Rd.get hx).bind fun _ => post _
    | size => exact (Rd.get hx).bind fun _ => Rd.pure _
  · exact Rd.fail _

theorem Rd.setMethod {x : Nat} (hx : x ∈ S) (op : SetOp) (a : Arg) (ha : ∀ i ∈ a.objs, i ∈ S) : Rd S (setMethod E x op a) :=
  (Rd.slots x).bind fun b => by
  have hk : Rd S (argKeys E a) := by
    cases a with
    | native l => exact Rd.pure _
    | obj i => exact (Rd.readColl (ha i (by simp [Arg.objs])) _).bind fun x => by split <;> exact Rd.pure _
  have hh : ∀ k, Rd S (argHas E a k) := by
    intro k
    cases a with
    | native l => exact Rd.pure _
    | obj i => exact (Rd.readColl (ha i (by simp [Arg.objs])) _).bind fun x => Rd.pure _
  have hl : ∀ stop l, Rd S (hasLoop E a stop l) := by
    intro stop l
    induction l with
    | nil => exact Rd.pure _
    | cons e l ih => exact (hh e).bind fun b => by split <;> first | exact Rd.pure _ | exact ih.bind fun _ => Rd.pure _
  split
  · refine (Rd.get hx).bind fun _ => (Rd.coll x).bind fun m => Rd.bind ?_ fun size => ?_
    · cases a with
      | native l => exact Rd.pure _
      | obj i => exact (Rd.readColl (ha i (by simp [Arg.objs])) _).bind fun x => by split <;> first | exact Rd.pure _ | exact Rd.fail _
    · cases op <;> simp only [] <;> (try split) <;> first
        | exact hk.bind fun ks => Rd.new _
        | exact (hl _ _).bind fun ks => Rd.new _
        | exact hk.bind fun ks => Rd.pure _
        | exact (hl _ _).bind fun ks => Rd.pure _
        | exact Rd.pure _
  · exact Rd.fail _

theorem Rd.date (x : Nat) : Rd S (date (U := U) x) := (Rd.slots x).bind fun b => by split <;> first | exact Rd.pure _ | exact Rd.fail _
theorem Rd.url (x : Nat) : Rd S (url (U := U) x) := (Rd.slots x).bind fun b => by split <;> first | exact Rd.pure _ | exact Rd.fail _
theorem Rd.params (x : Nat) : Rd S (params (U := U) x) := (Rd.slots x).bind fun b => by split <;> first | exact Rd.pure _ | exact Rd.fail _

theorem Rd.dateGet {x : Nat} (hx : x ∈ S) (m : String) (args : List Val) : Rd S (dateGet E x m args) := (Rd.date x).bind fun d => by
  split
  · refine Rd.bind ?_ fun _ => (Rd.get hx).bind fun _ => Rd.pure _
    split
    · refine (Rd.date x).bind fun d => (Rd.version _).bind fun n => Rd.quiet fun c => ?_
      simp only; split <;> exact ⟨rfl, rfl⟩
    · exact (Rd.date x).bind fun d => (Rd.version _).bind fun n => Rd.quiet fun c => createInstance_rds (E := E) _ _ c
  · exact (Rd.get hx).bind fun _ => Rd.pure _

theorem Rd.mapSet (x : Nat) (k v : Val) : Rd S (mapSet E x k v) := by
  refine (Rd.coll x).bind fun m => (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ => Rd.bind ?_ fun _ => Rd.pure _
  split
  · exact (Rd.newKey _ _ _).bind fun _ => (Rd.iset _ _).bind fun _ => Rd.increment _
  · exact Rd.when ((Rd.increment _).bind fun _ => Rd.when (Rd.increment _))

theorem Rd.collDelete (x : Nat) (k g : Val) : Rd S (collDelete (U := U) x k g) := by
  refine (Rd.coll x).bind fun m => (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ => Rd.bind ?_ fun _ =>
    (Rd.when ((Rd.iset _ _).bind fun _ => Rd.increment _)).bind fun _ => Rd.pure _
  split
  · exact Rd.iset _ _
  · exact Rd.pure _

theorem Rd.collClear (x : Nat) (g : Val) : Rd S (collClear (U := U) x g) :=
  (Rd.coll x).bind fun m => (Rd.check _).bind fun _ => (Rd.when ((Rd.update _ _).bind fun _ => (Rd.iset _ _).bind fun _ =>
    (Rd.each (fun _ => Rd.iset _ _) _).bind fun _ => Rd.increment _)).bind fun _ => Rd.pure _

theorem Rd.setAdd (x : Nat) (k : Val) : Rd S (setAdd (U := U) x k) :=
  (Rd.coll x).bind fun m => (Rd.check _).bind fun _ => (Rd.when ((Rd.update _ _).bind fun _ => (Rd.iset _ _).bind fun _ =>
    Rd.increment _)).bind fun _ => Rd.pure _

theorem Rd.dateSet (x : Nat) (m : String) (args : List Val) : Rd S (dateSet E x m args) :=
  (Rd.date x).bind fun d => (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ => (Rd.iset _ _).bind fun _ => Rd.pure _

theorem Rd.replaceParams (x : Nat) (src : PList) : Rd S (replaceParams E x src) := (Rd.params x).bind fun d => by
  split
  · exact Rd.pure _
  split
  · exact Rd.pure _
  · exact (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ => (Rd.increment _).bind fun _ => Rd.update _ _

theorem Rd.urlSet (x : Nat) (s : Setter) (v : String) : Rd S (urlSet E x s v) := by
  refine (Rd.url x).bind fun d => (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ => (Rd.each (fun _ => Rd.iset _ _) _).bind fun _ =>
    (Rd.iset _ _).bind fun _ => (Rd.iset _ _).bind fun _ => ?_
  split
  · exact Rd.replaceParams _ _
  · exact Rd.pure _

theorem Rd.updateURL (x : Nat) : Rd S (updateURL E x) := (Rd.params x).bind fun d => by
  split
  · exact Rd.pure _
  split
  · exact Rd.pure _
  · exact (Rd.update _ _).bind fun _ => (Rd.urlSet _ _ _).bind fun _ => Rd.update _ _

theorem Rd.parWrite (x : Nat) (w : POp) : Rd S (parWrite E x w) :=
  (Rd.params x).bind fun d => (Rd.check _).bind fun _ => (Rd.update _ _).bind fun _ =>
    (Rd.when ((Rd.updateURL x).bind fun _ => Rd.increment _)).bind fun _ => Rd.pure _

theorem Rd.mapGet {x : Nat} (hx : x ∈ S) (k : Val) : Rd S (mapRead E x (.get k)) :=
  (Rd.readKey hx k _).bind fun _ => (Rd.coll x).bind fun _ => Rd.pure _

theorem Rd.computedStart (x : Nat) (k : Val) : Rd S (computedStart (U := U) x k) := (Rd.slots x).bind fun b => by
  split
  · split
    · exact Rd.pure _
    · exact (Rd.check _).bind fun _ => Rd.pure _
  · exact Rd.fail _

theorem Rd.computedEnd {x : Nat} (hx : x ∈ S) (k : Val) (v : Option Val) : Rd S (computedEnd E x k v) := by
  refine Rd.bind ?_ fun _ => Rd.mapGet hx k
  split
  · exact (Rd.mapSet x k _).bind fun _ => Rd.pure _
  · exact Rd.pure _

end

/-- The instances whose sources a call can read: that of a reading method and of `getOrInsert`, with the
    argument; none for a writing method. -/
def Call.targets (o : Nat) : Call → List Nat
  | .read _ | .dateGet _ _ | .urlGet _ | .parRead _ | .getOrInsert _ _ => [o]
  | .setMethod _ a => o :: a.objs
  | _ => []

theorem call_rd (a : Call) (x : Nat) : Rd (a.targets x) (call E x a) := by
  have sl : ∀ {S : List Nat} {f : Body U → M U Out}, (∀ b, Rd S (f b)) → Rd S (slots x >>= f) := fun h => (Rd.slots x).bind h
  cases a with
  | read r => exact Rd.readColl (by simp [Call.targets]) r
  | setMethod op a => exact Rd.setMethod (by simp [Call.targets]) op a (fun i hi => by simp [Call.targets, hi])
  | set k v => exact sl fun b => by split <;> first | exact Rd.mapSet x k v | exact Rd.fail _
  | add k => exact sl fun b => by split <;> first | exact Rd.setAdd x k | exact Rd.fail _
  | delete k => exact sl fun b => by split <;> first | exact Rd.collDelete x k _ | exact Rd.fail _
  | clear => exact sl fun b => by split <;> first | exact Rd.collClear x _ | exact Rd.fail _
  | getOrInsert k v =>
    refine sl fun b => ?_
    split
    · refine (Rd.coll x).bind fun m => Rd.bind ?_ fun _ => Rd.mapGet (by simp [Call.targets]) k
      split
      · exact Rd.pure _
      · exact (Rd.mapSet x k v).bind fun _ => Rd.pure _
    · exact Rd.fail _
  | dateGet m args => exact Rd.dateGet (by simp [Call.targets]) m args
  | dateSet m args => exact Rd.dateSet x m args
  | urlGet r =>
    refine (Rd.url x).bind fun d => (Rd.each (fun s => (Rd.get (by simp [Call.targets])).bind fun _ => Rd.pure _) _).bind fun _ => ?_
    split <;> first
      | exact (Rd.peek _).bind fun _ => Rd.pure _
      | exact Rd.pure _
  | urlSet s v => exact (Rd.urlSet x s v).bind fun _ => Rd.pure _
  | parRead r => exact (Rd.params x).bind fun d => (Rd.get (by simp [Call.targets])).bind fun _ => (Rd.params x).bind fun _ => Rd.pure _
  | parWrite w => exact Rd.parWrite x w

end Pkg20StdlibReactivity04
end SvelteStdlib
