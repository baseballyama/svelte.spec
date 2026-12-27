/-
  Annex D.1, package 04-state-11: snapshots complete, and values that can be cloned are cloned.

  The theorems of `Pkg04State11Taken.lean` and `Pkg04State11Reqs.lean` are about snapshots that complete, and some of them leave open whether structured cloning threw. This module closes both.

  * `clone_completes`, `snapshot_completes`, `graph_completes` (req state.snapshot.cycles): the snapshot of a value from which finitely many arrays and plain objects are reached completes, whatever cycles they have.
  * `clonable_kept`, `clonable_cloned`, `instance_cloned`, `clonable_silent` (req state.snapshot.structured-clone, state.snapshot.warning): structured cloning of objects without a Symbol, a function, a Proxy or a platform object that
    is not serializable does not throw, also with cycles; so such an object is replaced, and gives no warning.
  * `not_cached`, `clone_anew`, `copied_twice` (sec-snapshot-clone, steps 1.b, 1.c, 1.f and 3): a Map, a Set, a Date and a structured-cloned object are copied each time they are reached.

  Clause references: sec-snapshot, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg04State11Flat

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {eq : Nat → SV P → SV P → Bool}
variable {warn : Bool} {v r : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P}

/-! ### Structured cloning of values that can be cloned -/

/-- A primitive that is no Symbol, or an object of `G`. -/
def ValIn (C : Ctx P) (G : Nat → Prop) : XJ P → Prop
  | .undef => True
  | .prim p => C.E.O.isSymbol p = false
  | .ext a => G a
  | _ => False

/-- `G` is a set of objects outside the runtime that structured cloning can clone (HTML 2.7.3): none is a Proxy, a function or a platform object that is not serializable, and what they contain (own enumerable properties with a String key, which are data
  properties, entries of a Map, elements of a Set) are primitives without Symbols and objects of `G`. The objects can have cycles, and their prototypes can be any objects. -/
structure Clonable (C : Ctx P) (G : Nat → Prop) : Prop where
  obj : ∀ a, G a → proxyOf C.E (.ext a) = none ∧ (C.K a).pxy = none ∧ C.K.call a = false ∧ C.S.slot a ≠ .closed
  props : ∀ a, G a → C.S.slot a = .none → ∀ k d, C.K.gop a k = some d → k.isStr = true → (match d with | .data _ _ e _ => e | .acc _ _ e _ => e) = true → ∃ y w e c, d = .data y w e c ∧ ValIn C G y
  entries : ∀ a l, G a → C.S.slot a = .map l → ∀ y ∈ flat l, ValIn C G y
  elems : ∀ a l, G a → C.S.slot a = .set l → ∀ y ∈ l, ValIn C G y

section good
variable {G : Nat → Prop} {rc : XJ P → SSt P → M P (Option (CV P × SSt P))}

theorem list_some (hrc : ∀ x, ValIn C G x → ∀ st s r B s', Run eq (rc x st) s r B s' → r ≠ none) : ∀ (l : List (XJ P)), (∀ y ∈ l, ValIn C G y) → ∀ st s r B s', Run eq (serList rc l st) s r B s' → r ≠ none
  | [], _, st, s, r, B, s', h => by rw [(Run.ret h).1]; simp
  | x :: xs, hl, st, s, r, B, s', h => by
    unfold serList at h
    obtain ⟨a, _, _, _, r1, r2, _⟩ := h.bind
    cases a with
    | none => exact absurd rfl (hrc x (hl x List.mem_cons_self) _ _ _ _ _ r1)
    | some q =>
      obtain ⟨b, _, _, _, r3, r4, _⟩ := r2.bind
      cases b with
      | none => exact absurd rfl (list_some hrc xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ _ _ _ _ r3)
      | some q' => rw [(Run.ret r4).1]; simp

theorem keys_some (hrc : ∀ x, ValIn C G x → ∀ st s r B s', Run eq (rc x st) s r B s' → r ≠ none) {v : XJ P} : ∀ (ks : List PKey), (∀ k ∈ ks, ∃ y, ValIn C G y ∧ ∀ h, vGet C.E v k h = .ret (.ok y h)) →
    ∀ st s r B s', Run eq (serKeys C rc v ks st) s r B s' → r ≠ none
  | [], _, st, s, r, B, s', h => by rw [(Run.ret h).1]; simp
  | k :: ks, hl, st, s, r, B, s', h => by
    obtain ⟨y, hy, hg⟩ := hl k List.mem_cons_self
    unfold serKeys at h
    obtain ⟨x, _, _, _, r1, r2, _⟩ := h.bind
    obtain ⟨rfl, _, _⟩ := Run.of_ret (a := some y) (by simp only [attempt, hg, Prg.bind]) r1
    obtain ⟨a, _, _, _, r3, r4, _⟩ := r2.bind
    cases a with
    | none => exact absurd rfl (hrc y hy _ _ _ _ _ r3)
    | some q =>
      obtain ⟨b, _, _, _, r5, r6, _⟩ := r4.bind
      cases b with
      | none => exact absurd rfl (keys_some hrc ks (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) _ _ _ _ _ r5)
      | some q' => rw [(Run.ret r6).1]; simp

/-- StructuredSerializeInternal of such a value does not throw at any depth, when it completes. -/
theorem serial_some (hT : C.E.T = C.K.toT) (hG : Clonable C G) (b : Nat) : ∀ (n : Nat) (x : XJ P), ValIn C G x → ∀ st s r B s', Run eq (serial C b n x st) s r B s' → r ≠ none
  | 0, x, _, st, s, r, B, s', h => by simp [Run, serial, M.throw, Prg.exec] at h
  | n + 1, x, hx, st, s, r, B, s', h => by
    have ih := serial_some hT hG b n
    unfold serial at h
    cases x with
    | undef => rw [(Run.ret (Run.congr (m' := M.pure (some ((CV.val .undef : CV P), st))) rfl h)).1]; simp
    | prim p =>
      have hp : C.E.O.isSymbol p = false := hx
      rw [(Run.ret (Run.congr (m' := M.pure (some (.val (.prim p), st))) (by simp [hp]) h)).1]; simp
    | ext a =>
      have ha : G a := hx
      obtain ⟨h1, h2, h3, h4⟩ := hG.obj a ha
      cases hs : seen st.1 (.ext a) with
      | some c => rw [(Run.ret (Run.congr (m' := M.pure (some (c, st))) (by simp only [hs]) h)).1]; simp
      | none =>
        cases hl : C.S.slot a with
        | closed => exact absurd hl h4
        | none =>
          have hc : shape C s.h (.ext a) = .ord (C.K a).arr := by simp [shape, h2, h3, hl]
          have h := Run.congr (m' := M.bind (lenOf C (C.K a).arr (.ext a)) (fun nn => M.bind (vKeys C.E (.ext a)) (fun ks =>
              M.bind (serKeys C (serial C b n) (.ext a) ks ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
                | none => M.pure none
                | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.ord (C.K a).arr q.1 nn)))))))) (by simp only [hs, hc]; rfl) h
          obtain ⟨_, _, _, _, _, r2, _⟩ := h.bind
          obtain ⟨ks, _, _, _, r3, r4, _⟩ := r2.bind
          obtain ⟨q, _, _, _, r5, r6, _⟩ := r4.bind
          have := keys_some (C := C) (G := G) ih ks (fun k hk => by
            obtain ⟨e1, d, e2, e3⟩ := (ext_keys hT h1 r3 k).1 hk
            obtain ⟨y, w, e, c, rfl, e5⟩ := hG.props a ha hl k d e2 e1 e3
            exact ⟨y, e5, ext_data hT h1 e2⟩) _ _ _ _ _ r5
          cases q with
          | none => exact absurd rfl this
          | some q => rw [(Run.ret r6).1]; simp
        | date t =>
          have hc : shape C s.h (.ext a) = .date := by simp [shape, h2, h3, hl]
          have h := Run.congr (m' := M.bind (dateValue C (.ext a)) (fun t => M.pure (some (CV.node (b + st.2.length), ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [Nd.date t]))))) (by simp only [hs, hc]) h
          obtain ⟨_, _, _, _, _, r2, _⟩ := h.bind
          rw [(Run.ret r2).1]; simp
        | sdate t =>
          have hc : shape C s.h (.ext a) = .date := by simp [shape, h2, h3, hl]
          have h := Run.congr (m' := M.bind (dateValue C (.ext a)) (fun t => M.pure (some (CV.node (b + st.2.length), ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [Nd.date t]))))) (by simp only [hs, hc]) h
          obtain ⟨_, _, _, _, _, r2, _⟩ := h.bind
          rw [(Run.ret r2).1]; simp
        | blob =>
          have hc : shape C s.h (.ext a) = .blob a := by simp [shape, h2, h3, hl]
          rw [(Run.ret (Run.congr (m' := M.pure (some (CV.node (b + st.2.length), ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [Nd.host a])))) (by simp only [hs, hc]) h)).1]; simp
        | map l =>
          have hc : shape C s.h (.ext a) = .map l := by simp [shape, h2, h3, hl]
          have h := Run.congr (m' := M.bind (serList (serial C b n) (flat l) ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.map (pairs q.1))))))) (by simp only [hs, hc]; rfl) h
          obtain ⟨q, _, _, _, r1, r2, _⟩ := h.bind
          have := list_some (C := C) (G := G) ih _ (hG.entries a l ha hl) _ _ _ _ _ r1
          cases q with
          | none => exact absurd rfl this
          | some q => rw [(Run.ret r2).1]; simp
        | set l =>
          have hc : shape C s.h (.ext a) = .set l := by simp [shape, h2, h3, hl]
          have h := Run.congr (m' := M.bind (serList (serial C b n) l ((.ext a, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.set q.1)))))) (by simp only [hs, hc]; rfl) h
          obtain ⟨q, _, _, _, r1, r2, _⟩ := h.bind
          have := list_some (C := C) (G := G) ih _ (hG.elems a l ha hl) _ _ _ _ _ r1
          cases q with
          | none => exact absurd rfl this
          | some q => rw [(Run.ret r2).1]; simp
    | _ => exact absurd hx (by simp [ValIn])

/-- **Structured cloning of a value that can be cloned gives a clone** (req state.snapshot.structured-clone): the converse of `un_fails`. -/
theorem clonable_structured (hT : C.E.T = C.K.toT) (hG : Clonable C G) {b n : Nat} {x : XJ P} (hx : ValIn C G x) {r : Option (CV P × List (Nd P))} {B : Acts P} (h : Run eq (structured C b n x) s r B s') : r ≠ none := by
  unfold structured at h
  obtain ⟨a, _, _, _, r1, r2, _⟩ := h.bind
  have := serial_some hT hG b n x hx _ _ _ _ _ r1
  rw [(Run.ret r2).1]
  cases a with
  | none => exact absurd rfl this
  | some q => simp

/-- A value that can be cloned is not in `uncloned`. -/
theorem clonable_kept (hT : C.E.T = C.K.toT) (hG : Clonable C G) (T : Taken C eq warn v s r A s' W c) {x : XJ P} (hx : ValIn C G x) : x ∉ W.st.unc := by
  intro hu
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := (T.unc x hu).2.2.2
  exact clonable_structured hT hG hx hr rfl

/-- **An object that can be cloned is replaced by its structured clone** (req state.snapshot.structured-clone), and not kept: its copy is what `SObj` describes, at every depth. The object has no callable `toJSON` and is no EventTarget. -/
theorem clonable_cloned (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) (hG : Clonable C G) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .rest) (hj : NoJSON C x) (he : instOf C W.s1.h C.S.evtP x = false)
    (hv : ValIn C G x) (h : Cp C eq W x y) : ∃ W', Goes C eq W'.s0 W'.A W'.s1 ∧ SCp C W W' x y ∧ ∀ z z', isObj z = true → SCp C W W' z z' → SObj C eq W W' s'.h.objs z z' :=
  (other_copied hE T hx hj he h).resolve_right (fun h => clonable_kept hT hG T hv h.2.1)

/-- **A class instance whose contents can be cloned becomes a new plain object with exactly its own enumerable String keys and the clones of the values** (req state.snapshot.structured-clone): `instance_copied` without the case that it is kept. -/
theorem instance_cloned (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) (hG : Clonable C G) (T : Taken C eq warn v s r A s' W c) {a : Nat} {y : XJ P} (hx : Is C eq W (.ext a) .rest) (hj : NoJSON C (.ext a))
    (he : instOf C W.s1.h C.S.evtP (.ext a) = false) (ha : G a) (hs : C.S.slot a = .none) (h : Cp C eq W (.ext a) y) :
    ∃ W' t ps len, Newly W y t ∧ s'.h.objs[t]? = some (.ord (C.K a).arr ps len) ∧
      (∀ k, k ∈ ps.map (·.1) ↔ k.isStr = true ∧ ∃ d, C.K.gop a k = some d ∧ (match d with | .data _ _ e _ => e | .acc _ _ e _ => e) = true) ∧
      ∀ k z w e cf z', C.K.gop a k = some (.data z w e cf) → (k, z') ∈ ps → SCp C W W' z z' :=
  (instance_copied hE hT T hx hj he (hG.obj a ha).1 hs h).resolve_right (fun h => clonable_kept hT hG T (x := .ext a) ha h.2)

/-- **A snapshot whose values can all be cloned emits no warning** (req state.snapshot.warning): every value that it meets and that is no array, plain object, Map, Set or Date has a callable `toJSON`, is an EventTarget, or can be cloned. -/
theorem clonable_silent (hE : EnvKind C.E) (hM : Mute C.E) (hT : C.E.T = C.K.toT) (hG : Clonable C G) (T : Taken C eq warn v s r A s' W c)
    (hv : ∀ x, Under C eq W v x → Is C eq W x .rest → (∃ f, HasJSON C x f) ∨ instOf C W.s1.h C.S.evtP x = true ∨ ValIn C G x) : s'.h.warns = s.h.warns := by
  have hu : W.st.unc = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 (fun x hx => ?_)
    obtain ⟨h1, h2, ⟨_, _, _, _, _, _, hr, _⟩, h4, _⟩ := T.unc x hx
    rcases hv x h1 h2 with ⟨f, hj⟩ | he | hc
    · obtain ⟨_, _, _, _, _, r2, _⟩ := (Run.congr (json_has hj _) hr).bind
      exact absurd (Run.ret r2).1 (by simp)
    · rw [evt_end hE h4] at he; cases he
    · exact clonable_kept hT hG T hc hx
  rw [warned hM T, hu]; simp

end good

/-! ### Snapshots complete -/

/-- The operation completes from every state of `I`, in a state of `I`, with a value of `Q`. -/
def Ends (eq : Nat → SV P → SV P → Bool) (I : Cf P → Prop) {α : Type} (m : M P α) (Q : α → Prop) : Prop := ∀ s, I s → ∃ a B s', Run eq m s a B s' ∧ I s' ∧ Q a

/-- Clone of `y` completes, in `k` calls. -/
def Done (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (I : Cf P → Prop) (k : Nat) (y : XJ P) : Prop := ∀ m, k ≤ m → ∀ st, Ends eq I (clone C m y none st) (fun _ => True)

/-- `S` is a list of arrays and plain objects, state proxies or not, that are closed under what a snapshot reads of them: during a run that stays in the states `I`, every read of them completes, and gives an object of `S` or a value that Clone copies in
  `k` calls. Nothing is said of cycles: the objects of `S` can refer to each other in any way. -/
def Closed (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (I : Cf P → Prop) (k : Nat) (S : List (XJ P)) : Prop := ∀ x ∈ S,
  ((∀ s, I s → cls C s.h x = .array) ∧ Ends eq I (vGet C.E x PKey.length) (fun l => ∀ n, n < lenJ C.E l →
    Ends eq I (vHas C.E x (.idx n)) (fun b => b = true → Ends eq I (vGet C.E x (.idx n)) (fun y => y ∈ S ∨ Done C eq I k y)))) ∨
  ((∀ s, I s → cls C s.h x = .plain) ∧ Ends eq I (vKeys C.E x) (fun ks => ∀ key ∈ ks, Ends eq I (vGet C.E x key) (fun y => y ∈ S ∨ Done C eq I k y)))

/-- How many of the objects of `S` have no copy yet. -/
def todo (S : List (XJ P)) (cl : List (XJ P × CV P)) : Nat := S.countP (fun x => (seen cl x).isNone)

theorem todo_keep {S : List (XJ P)} {st st' : CSt P} (h : Keep st st') : todo S st'.cl ≤ todo S st.cl := by
  refine List.countP_mono_left (fun x _ hx => ?_)
  cases hs : seen st.cl x with
  | none => rfl
  | some c => rw [h.cl x c hs] at hx; cases hx

theorem todo_add {x : XJ P} {d : CV P} {cl : List (XJ P × CV P)} (hs : seen cl x = none) : ∀ {S : List (XJ P)}, x ∈ S → todo S ((x, d) :: cl) < todo S cl
  | y :: S, h => by
    have mono : todo S ((x, d) :: cl) ≤ todo S cl := List.countP_mono_left (fun z _ hz => by
      simp only [seen_cons] at hz
      split at hz
      · cases hz
      · exact hz)
    unfold todo at mono ⊢
    simp only [seen_cons] at mono
    simp only [List.countP_cons]
    by_cases e : x = y
    · subst e
      simp only [seen_cons, hs, ite_true, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false]
      omega
    · have ih := todo_add (d := d) hs ((List.mem_cons.1 h).resolve_left e)
      unfold todo at ih
      simp only [seen_cons, e, ite_false]
      simp only [seen_cons] at ih
      omega

section complete
variable {I : Cf P → Prop} {S : List (XJ P)} {k n m : Nat}

theorem clone_keep {st : CSt P} {x : XJ P} {q : CV P × CSt P} {B : Acts P} (r : Run eq (clone C m x none st) s q B s') : Keep st q.2 := (clone_post m x none st s q B s' r (fun _ h => by cases h)).2.1

theorem idx_completes {x : XJ P} (ih : ∀ y, y ∈ S ∨ Done C eq I k y → ∀ st, todo S st.cl ≤ n → Ends eq I (clone C m y none st) (fun _ => True)) : ∀ (ns : List Nat),
    (∀ i ∈ ns, Ends eq I (vHas C.E x (.idx i)) (fun b => b = true → Ends eq I (vGet C.E x (.idx i)) (fun y => y ∈ S ∨ Done C eq I k y))) → ∀ st, todo S st.cl ≤ n →
    Ends eq I (cloneIdx C (fun x st => clone C m x none st) x ns st) (fun _ => True)
  | [], _, st, _ => fun s hs => ⟨_, _, _, rfl, hs, trivial⟩
  | i :: ns, hi, st, ht => fun s hs => by
    obtain ⟨b, B1, s1, r1, i1, hb⟩ := hi i List.mem_cons_self s hs
    have rest := idx_completes ih ns (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    cases b with
    | false =>
      obtain ⟨q, B2, s2, r2, i2, _⟩ := rest st ht s1 i1
      exact ⟨q, _, s2, by unfold cloneIdx; exact r1.then (by simpa using r2), i2, trivial⟩
    | true =>
      obtain ⟨y, B2, s2, r2, i2, hy⟩ := hb rfl s1 i1
      obtain ⟨c, B3, s3, r3, i3, _⟩ := ih y hy st ht s2 i2
      obtain ⟨q, B4, s4, r4, i4, _⟩ := rest c.2 (Nat.le_trans (todo_keep (clone_keep r3)) ht) s3 i3
      exact ⟨((.idx i, c.1) :: q.1, q.2), _, s4, by unfold cloneIdx; exact r1.then (by simp only [ite_true]; exact r2.then (r3.then (r4.then rfl))), i4, trivial⟩

theorem keys_completes {x : XJ P} (ih : ∀ y, y ∈ S ∨ Done C eq I k y → ∀ st, todo S st.cl ≤ n → Ends eq I (clone C m y none st) (fun _ => True)) : ∀ (ks : List PKey),
    (∀ key ∈ ks, Ends eq I (vGet C.E x key) (fun y => y ∈ S ∨ Done C eq I k y)) → ∀ st, todo S st.cl ≤ n → Ends eq I (cloneKeys C (fun x st => clone C m x none st) x ks st) (fun _ => True)
  | [], _, st, _ => fun s hs => ⟨_, _, _, rfl, hs, trivial⟩
  | key :: ks, hi, st, ht => fun s hs => by
    obtain ⟨y, B2, s2, r2, i2, hy⟩ := hi key List.mem_cons_self s hs
    obtain ⟨c, B3, s3, r3, i3, _⟩ := ih y hy st ht s2 i2
    obtain ⟨q, B4, s4, r4, i4, _⟩ := keys_completes ih ks (fun j hj => hi j (List.mem_cons_of_mem _ hj)) c.2 (Nat.le_trans (todo_keep (clone_keep r3)) ht) s3 i3
    exact ⟨((key, c.1) :: q.1, q.2), _, s4, by unfold cloneKeys; exact r2.then (r3.then (r4.then rfl)), i4, trivial⟩

/-- **Clone completes on objects with cycles**: every call that copies an array or plain object adds it to `cloned`, so the calls nest at most as deep as there are objects without a copy. -/
theorem clone_completes (hS : Closed C eq I k S) : ∀ (n : Nat) (x : XJ P), x ∈ S → ∀ m, n + k + 1 ≤ m → ∀ st, todo S st.cl ≤ n → Ends eq I (clone C m x none st) (fun _ => True) := by
  intro n
  induction n with
  | zero =>
    intro x hx m hm st ht s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hm)
    cases hc : seen st.cl x with
    | none => have := todo_add (d := .node 0) hc hx; omega
    | some c =>
      have ho : isObj x = true := by rcases hS x hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact isObj_of_cls (h s hs) (by simp)
      exact ⟨(c, st), [], s, by unfold Run clone; simp only [ho, ite_true, hc]; rfl, hs, trivial⟩
  | succ n ih =>
    intro x hx m hm st ht s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hm)
    have ho : isObj x = true := by rcases hS x hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact isObj_of_cls (h s hs) (by simp)
    cases hc : seen st.cl x with
    | some c => exact ⟨(c, st), [], s, by unfold Run clone; simp only [ho, ite_true, hc]; rfl, hs, trivial⟩
    | none =>
      have ht1 : todo S ((x, CV.node st.ns.length) :: st.cl) ≤ n := by have := todo_add (d := .node st.ns.length) hc hx; omega
      have ih' : ∀ y, y ∈ S ∨ Done C eq I k y → ∀ st, todo S st.cl ≤ n → Ends eq I (clone C m y none st) (fun _ => True) := fun y hy st ht =>
        hy.elim (fun h => ih y h m (by omega) st ht) (fun h => h m (by omega) st)
      rcases hS x hx with ⟨hk, hl⟩ | ⟨hk, hl⟩
      · obtain ⟨l, B1, s1, r1, i1, h1⟩ := hl s hs
        obtain ⟨q, B2, s2, r2, i2, _⟩ := idx_completes ih' (List.range (lenJ C.E l)) (fun i hi => h1 i (List.mem_range.1 hi)) ⟨(x, .node st.ns.length) :: st.cl, st.ns ++ [.open], st.unc⟩ ht1 s1 i1
        exact ⟨(.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord true q.1 (lenJ C.E l)) }), _, s2, Run.congr (by unfold clone; simp only [ho, ite_true, hc, hk s hs, addCl]; rfl)
          (r1.then (r2.then (f := fun q => M.pure (CV.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord true q.1 (lenJ C.E l)) })) rfl)), i2, trivial⟩
      · obtain ⟨l, B1, s1, r1, i1, h1⟩ := hl s hs
        obtain ⟨q, B2, s2, r2, i2, _⟩ := keys_completes ih' l h1 ⟨(x, .node st.ns.length) :: st.cl, st.ns ++ [.open], st.unc⟩ ht1 s1 i1
        exact ⟨(.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord false q.1 0) }), _, s2, Run.congr (by unfold clone; simp only [ho, ite_true, hc, hk s hs, addCl]; rfl)
          (r1.then (r2.then (f := fun q => M.pure (CV.node st.ns.length, { q.2 with ns := lset q.2.ns st.ns.length (.ord false q.1 0) })) rfl)), i2, trivial⟩

/-- **The snapshot of a value that reaches finitely many arrays and plain objects completes, also with cycles** (req state.snapshot.cycles), when the call stack has room for one call for each of them. So the hypothesis `Taken` of the theorems about copies
  holds for it (`snapshot_taken`), and `same_copy` and `cycle` say what the cycles of the copy are. -/
theorem snapshot_completes (hS : Closed C eq I k S) (hx : v ∈ S) (hf : S.length + k + 1 ≤ C.fuel) (hs : I s) : ∃ r A s' W c, Taken C eq warn v s r A s' W c := by
  obtain ⟨q, B, s1, r1, _, _⟩ := clone_completes hS S.length v hx C.fuel hf ⟨[], [], []⟩ (List.countP_le_length) s hs
  have : Run eq (snapshot C warn v) s (out C s1.h.objs.length q.2.ns q.1) (B ++ []) ⟨{ s1.h with objs := commit C q.2.ns s1.h.objs, warns := s1.h.warns ++ (if warn = true ∧ q.2.unc ≠ [] then [uncloneable] else []) }, s1.σ⟩ := by
    unfold snapshot; exact r1.then rfl
  obtain ⟨W, c, T⟩ := snapshot_taken C eq this
  exact ⟨_, _, _, W, c, T⟩

theorem done_leaf {x : XJ P} {u : Bool} (ho : isObj x = true) (hx : Leaf C x u) : Done C eq I 2 x := by
  intro m hm st s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases hc : seen st.cl x with
  | some c => exact ⟨(c, st), [], s, by unfold Run clone; simp only [ho, ite_true, hc]; rfl, hs, trivial⟩
  | none => exact ⟨_, [], s, by unfold Run; rw [hx m s.h st hc]; rfl, hs, trivial⟩

theorem done_prim {x : XJ P} (ho : isObj x = false) : Done C eq I 2 x := by
  intro m hm st s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨h1, h2⟩ := rest_of_prim (C := C) ho s.h
  have key : ∃ q, clone C (m + 2) x none st s.h = .ret (.ok q s.h) := by
    unfold clone
    cases x with
    | undef => exact ⟨_, by simp only [isObj, Bool.false_eq_true, ite_false, h1, jsonOf, M.bind, M.pure, Prg.bind, h2, structured, serial]; rfl⟩
    | prim p =>
      cases hp : C.E.O.isSymbol p
      all_goals exact ⟨_, by simp only [isObj, Bool.false_eq_true, ite_false, h1, jsonOf, M.bind, M.pure, Prg.bind, h2, structured, serial, hp, ite_true, Option.map_some, Option.map_none]; rfl⟩
    | _ => cases ho
  obtain ⟨q, hq⟩ := key
  exact ⟨q, [], s, by unfold Run; rw [hq]; rfl, hs, trivial⟩

end complete

/-! ### Every graph of arrays and plain objects of the program -/

theorem propOf_mem {k : PKey} {z : XJ P} : ∀ {ps : List (PKey × XJ P)}, propOf ps k = some z → (k, z) ∈ ps
  | [], h => by cases h
  | (k', z') :: ps, h => by
    unfold propOf at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (propOf_mem h)

/-- **The snapshot of any array or plain object of the program completes, whatever cycles there are** (req state.snapshot.cycles): `h` is any memory whose objects are arrays and plain objects with primitives and each other as their values. `hi`: neither
  %Array.prototype% nor %Object.prototype% has a property whose key is an index. -/
theorem graph_completes (hR : Realm C) {h : H P} (hg : ∀ o ∈ h.objs, ∃ arr ps len, o = .ord arr ps len ∧ ∀ q ∈ ps, isObj q.2 = false ∨ ∃ j, q.2 = .ho j ∧ j < h.objs.length) (hi : ∀ n, C.K.chain 1 (.idx n) = none)
    (hf : h.objs.length + 3 ≤ C.fuel) {i : Nat} (hl : i < h.objs.length) (σ : Nat → SV P) : ∃ r A s' W c, Taken C eq warn (.ho i) ⟨h, σ⟩ r A s' W c := by
  let S : List (XJ P) := (List.range h.objs.length).map .ho
  have mem : ∀ {j}, j < h.objs.length → (.ho j : XJ P) ∈ S := fun hj => List.mem_map_of_mem (List.mem_range.2 hj)
  refine snapshot_completes (I := fun s => s = ⟨h, σ⟩) (k := 2) (S := S) ?_ (mem hl) (by simpa [S] using hf) rfl
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj := List.mem_range.1 hj
  obtain ⟨arr, ps, len, ho, hp⟩ := hg _ (List.getElem_mem hj)
  have hoj : h.objs[j]? = some (.ord arr ps len) := by rw [List.getElem?_eq_getElem hj, ho]
  have hc : cls C h (.ho j) = if arr then .array else .plain := by
    refine step_of hR rfl rfl ?_ ?_ ?_
    · simp only [real, Heap.base]; simpa using hj
    · simp only [protoOf, Heap.getProto, Heap.base, hoj, Heap.protoO]; cases arr <;> simp
    · simp only [Heap.isArray, Heap.base, Heap.arrO, hoj]
  have val : ∀ {z : XJ P} {key : PKey}, propOf ps key = some z → z ∈ S ∨ Done C eq (fun s => s = ⟨h, σ⟩) 2 z := fun hz => by
    rcases hp _ (propOf_mem hz) with h1 | ⟨j', h1, h2⟩
    · exact .inr (done_prim h1)
    · exact .inl (by simp only at h1; rw [h1]; exact mem h2)
  have pure_ : ∀ {α : Type} {m : M P α} {a : α} {Q : α → Prop}, m h = .ret (.ok a h) → Q a → Ends eq (fun s => s = ⟨h, σ⟩) m Q := by
    rintro α m a Q e q s rfl
    exact ⟨a, [], _, by unfold Run; rw [e]; rfl, rfl, q⟩
  cases arr with
  | true =>
    refine .inl ⟨fun s hs => by rw [hs]; simpa using hc, ?_⟩
    refine pure_ (a := .prim (C.E.O.ofNat len)) (by simp only [vGet, proxyOf, tGet, tGop, hoj, and_self, ite_true, M.pure]) (fun n _ => ?_)
    refine pure_ (a := tHas C.E h.objs (.ho j) (.idx n)) rfl (fun hb => ?_)
    have hk : (PKey.idx n) ≠ PKey.length := by simp [PKey.length]
    have hin : C.E.T.has 1 (.idx n) = false := by rw [hR.types]; show (C.K.chain 1 (.idx n)).isSome = false; rw [hi]; rfl
    have hpr : hoProto C.E h.objs j = 1 := by simp only [hoProto, hoj]; rw [hR.types]; rfl
    simp only [tHas, tGop, hoj, hk, and_false, ite_false, hpr, hin, Bool.or_false, Option.isSome_map] at hb
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hb
    exact pure_ (a := z) (by simp only [vGet, proxyOf, tGet, tGop, hoj, hk, and_false, ite_false, hz, Option.map_some, M.pure]) (val hz)
  | false =>
    refine .inr ⟨fun s hs => by rw [hs]; simpa using hc, ?_⟩
    refine pure_ (keys_of rfl h) (fun key hk => ?_)
    have h2 := (List.mem_filter.1 hk).2
    simp only [enumK, tGop, hoj, Bool.false_eq_true, false_and, ite_false, Bool.and_eq_true] at h2
    cases hz : propOf ps key with
    | none => simp [hz] at h2
    | some z => exact pure_ (a := z) (by simp only [vGet, proxyOf, tGet, tGop, hoj, Bool.false_eq_true, false_and, ite_false, hz, Option.map_some, M.pure]) (val hz)

/-! ### Values that are copied each time -/

/-- **`cloned` has no entry for a Map, a Set or a Date, nor for an object without a callable `toJSON` that is structured-cloned** (sec-snapshot-clone): during a snapshot, step 1.a never applies to them. -/
theorem not_cached (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x : XJ P} {k : Cls} (hx : Is C eq W x k) (hk : k = .map ∨ k = .set ∨ k = .date ∨ (k = .rest ∧ NoJSON C x)) : seen W.st.cl x = none := by
  cases hs : seen W.st.cl x with
  | none => rfl
  | some d =>
    have hv : k ≠ .void := by rcases hk with h | h | h | ⟨h, _⟩ <;> rw [h] <;> simp
    cases T.cl _ _ hs with
    | array _ h' => have := is_unique hE hx h' hv (by simp); subst this; simp at hk
    | plain _ h' => have := is_unique hE hx h' hv (by simp); subst this; simp at hk
    | orig _ h' hd =>
      have := is_unique hE hx h' hv (by simp); subst this
      obtain ⟨_, _, _, _, _, _, hr, _⟩ := hd
      have hj : NoJSON C x := by simpa using hk
      exact absurd (Run.of_ret (json_no hj _) hr).1 (by simp)

/-- **A Map, a Set, a Date or a structured-cloned object gets a new copy**: a completed Clone of it returns a copy that did not exist before, or, for an EventTarget and when structured cloning throws, the value itself. -/
theorem clone_anew {n : Nat} {x : XJ P} {st : CSt P} {q : CV P × CSt P} {B : Acts P} (h : Run eq (clone C n x none st) s q B s') (ho : isObj x = true) (hs : seen st.cl x = none)
    (hk : cls C s.h x = .map ∨ cls C s.h x = .set ∨ cls C s.h x = .date ∨ (cls C s.h x = .rest ∧ NoJSON C x)) : q.1 = .val x ∨ ∃ j, q.1 = .node j ∧ st.ns.length ≤ j ∧ j < q.2.ns.length := by
  cases n with
  | zero => simp [Run, clone, M.throw, Prg.exec] at h
  | succ n =>
    have one : ∀ {α : Type} {m : M P α} {nd : α → Nd P}, Run eq (M.bind m (fun a => M.pure (CV.node st.ns.length, { st with ns := st.ns ++ [nd a] }))) s q B s' → q.1 = .val x ∨ ∃ j, q.1 = .node j ∧ st.ns.length ≤ j ∧ j < q.2.ns.length := by
      intro α m nd r
      obtain ⟨a, _, _, _, _, r2, _⟩ := r.bind
      rw [(Run.ret r2).1]
      exact .inr ⟨_, rfl, Nat.le_refl _, by simp⟩
    rcases hk with hc | hc | hc | ⟨hc, hj⟩
    · exact one (nd := fun l => .map (l.map (fun e => (.val e.1, .val e.2)))) (m := newMap C x) (Run.congr (by unfold clone; simp only [hs, ite_self, hc]) h)
    · exact one (nd := fun l => .set (l.map .val)) (m := newSet C x) (Run.congr (by unfold clone; simp only [hs, ite_self, hc]) h)
    · exact one (nd := fun t => .date t) (m := newDate C x) (Run.congr (by unfold clone; simp only [hs, ite_self, hc]) h)
    · cases he : instOf C s.h C.S.evtP x with
      | true => rw [(Run.of_ret (a := (CV.val x, st)) (by rw [rest_clone hc hj hs]; simp only [he, ite_true]) h).1]; exact .inl rfl
      | false =>
        have h := Run.congr (m' := M.bind (structured C st.ns.length n x) (fun r => match r with
          | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
          | none => M.pure (.val x, { st with unc := st.unc ++ [x] }))) (by rw [rest_clone hc hj hs]; simp only [he, Bool.false_eq_true, ite_false]; rfl) h
        obtain ⟨a, _, _, _, r1, r2, _⟩ := h.bind
        cases a with
        | none => rw [(Run.ret r2).1]; exact .inl rfl
        | some p =>
          rw [(Run.ret r2).1]
          obtain ⟨W, _, _, _, e, h5, h6⟩ := structured_post r1
          generalize p.1 = d at h5 ⊢
          cases h5 with
          | undef => cases ho
          | prim => cases ho
          | obj _ hsn =>
            -- the number of a new object of structured cloning
            have num : ∀ {j : Nat} {nd : Nd P}, W.st.ns[j]? = some nd → j < p.2.length := fun hn => by rw [← e]; exact some_lt hn
            refine .inr ?_
            cases h6 _ _ hsn with
            | date _ _ hn => exact ⟨_, rfl, Nat.le_add_right _ _, by have := num hn; simp only [List.length_append]; omega⟩
            | blob _ hn => exact ⟨_, rfl, Nat.le_add_right _ _, by have := num hn; simp only [List.length_append]; omega⟩
            | map _ _ hn => exact ⟨_, rfl, Nat.le_add_right _ _, by have := num hn; simp only [List.length_append]; omega⟩
            | set _ _ hn => exact ⟨_, rfl, Nat.le_add_right _ _, by have := num hn; simp only [List.length_append]; omega⟩
            | ord _ _ _ _ hn => exact ⟨_, rfl, Nat.le_add_right _ _, by have := num hn; simp only [List.length_append]; omega⟩

/-- **A Map, a Set, a Date or a structured-cloned object that is reached twice in a snapshot gets two copies** (sec-snapshot-clone; the exception to req state.snapshot.cycles): `q1` and `q2` are what two calls of Clone for `x` return, the second one at
  any later time of the same snapshot (`k`). `not_cached` gives `h1` and `h2`. -/
theorem copied_twice {n1 n2 : Nat} {x : XJ P} {st1 st2 : CSt P} {q1 q2 : CV P × CSt P} {B1 B2 : Acts P} {t1 t1' t2 t2' : Cf P} (r1 : Run eq (clone C n1 x none st1) t1 q1 B1 t1') (k : Keep q1.2 st2) (r2 : Run eq (clone C n2 x none st2) t2 q2 B2 t2')
    (ho : isObj x = true) (h1 : seen st1.cl x = none) (h2 : seen st2.cl x = none) (hk : ∀ t, t = t1 ∨ t = t2 → cls C t.h x = .map ∨ cls C t.h x = .set ∨ cls C t.h x = .date ∨ (cls C t.h x = .rest ∧ NoJSON C x)) :
    (q1.1 = .val x ∨ q2.1 = .val x) ∨ q1.1 ≠ q2.1 := by
  rcases clone_anew r1 ho h1 (hk _ (.inl rfl)) with a | ⟨i, a, _, a2⟩
  · exact .inl (.inl a)
  · rcases clone_anew r2 ho h2 (hk _ (.inr rfl)) with b | ⟨j, b, b1, _⟩
    · exact .inl (.inr b)
    · refine .inr (fun e => ?_)
      rw [a, b] at e
      cases e
      have := k.len
      omega

end SvelteReactivity.Pkg04State11
