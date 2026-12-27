/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: what the operations of the store preserve.

  * `Evo`: how cells evolve: a variable stays a variable of the same kind, a derived stays the derived of the same
    declarator, and a version that did not change has the same value;
  * `Clean`: a cell that a read does not change: a variable, or a derived whose signals have the versions that its last
    run read;
  * `Ex`: what reads and the creation of instances do: they change no clean cell, and log no run of one;
  * `Good`: the invariant of the store: what a derived keeps is the result of a run for the values that it read;
  * `get_spec`: a read gives the current value and leaves the cell clean.
-/
import SvelteRender.Pkg10TemplateTags12
import SvelteRender.Pkg09ControlFlow06Client

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat askQ evalE bindP out asks nullish truthy toText typeError
  referenceError strictEq)

set_option autoImplicit false

/-! ## Evolution -/

/-- A derived of the declarator `d`, whose initializer is evaluated in `env`. -/
def Cell.IsComp (a : Cell) (d : Dcl) (env : Scope) : Prop := ∃ sl ds, a = .comp d env sl ds

/-- The same variable or derived, with the same values where the versions are equal. -/
structure Cell.Le (a a' : Cell) : Prop where
  init : a' ≠ .uninit
  sig : a'.sig = a.sig
  var : (∃ g sl, a = .var g sl) → ∃ g sl, a' = .var g sl
  comp : ∀ d env, a.IsComp d env → a'.IsComp d env
  ver : ∀ x, a.slots.ver x ≤ a'.slots.ver x
  val : ∀ x, a.slots.ver x = a'.slots.ver x → a'.slots.vals.lookup x = a.slots.vals.lookup x

theorem Cell.Le.refl {a : Cell} (h : a ≠ .uninit) : a.Le a :=
  ⟨h, rfl, id, fun _ _ => id, fun _ => Nat.le_refl _, fun _ _ => rfl⟩

theorem Cell.Le.trans {a b c : Cell} (h : a.Le b) (k : b.Le c) : a.Le c :=
  ⟨k.init, k.sig.trans h.sig, fun x => k.var (h.var x), fun d e x => k.comp d e (h.comp d e x),
    fun x => Nat.le_trans (h.ver x) (k.ver x), fun x e => by
      have h1 := h.ver x
      have h2 := k.ver x
      rw [k.val x (by omega), h.val x (by omega)]⟩

/-- The evolution of a store: no cell is lost, and the initialized ones evolve by `Cell.Le`. -/
def Evo (s s' : Store) : Prop :=
  ∀ (c : Nat) (a : Cell), s.cells[c]? = some a → ∃ a', s'.cells[c]? = some a' ∧ (a ≠ .uninit → a.Le a')

theorem Evo.refl (s : Store) : Evo s s := fun _ a h => ⟨a, h, fun h => .refl h⟩

theorem Evo.trans {s t u : Store} (h : Evo s t) (k : Evo t u) : Evo s u := fun c a ha => by
  obtain ⟨b, hb, h1⟩ := h c a ha
  obtain ⟨d, hd, h2⟩ := k c b hb
  exact ⟨d, hd, fun hn => (h1 hn).trans (h2 (h1 hn).init)⟩

theorem Evo.len {s t : Store} (h : Evo s t) : s.cells.length ≤ t.cells.length := by
  rcases Nat.lt_or_ge t.cells.length s.cells.length with hl | hl
  · obtain ⟨a, ha, _⟩ := h _ _ (List.getElem?_eq_getElem hl)
    rw [List.getElem?_eq_none (Nat.le_refl _)] at ha; cases ha
  · exact hl

/-! ## Clean cells -/

/-- A cell that a read does not change (sec-get): a variable, or a derived that has run and whose signals are clean and
    have the versions that its last run read. `n` bounds the nesting. -/
def Clean (s : Store) : Nat → Nat → Prop
  | 0, _ => False
  | n + 1, c => match s.cells[c]? with
    | some (.var _ _) => True
    | some (.comp _ _ _ (some ds)) =>
      ∀ d ∈ ds, d.rd.sig = true → Clean s n d.cell ∧ s.ver d.cell d.name = d.rd.ver
    | _ => False

theorem Clean.mono {s : Store} : ∀ {n m c : Nat}, n ≤ m → Clean s n c → Clean s m c
  | 0, _, _, _, h => h.elim
  | n + 1, 0, _, h, _ => absurd h (by omega)
  | n + 1, m + 1, c, hm, h => by
    unfold Clean at h ⊢
    split at h
    · trivial
    · exact fun d hd hs => ⟨(h d hd hs).1.mono (by omega), (h d hd hs).2⟩
    · exact h.elim

theorem Clean.init {s : Store} {n c : Nat} (h : Clean s n c) : ∃ a, s.cells[c]? = some a ∧ a ≠ .uninit := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    unfold Clean at h
    split at h
    · next e => exact ⟨_, e, by simp⟩
    · next e => exact ⟨_, e, by simp⟩
    · exact h.elim

theorem clean_var {s : Store} {n c : Nat} {g : Bool} {sl : Slots} (h : s.cells[c]? = some (.var g sl)) :
    Clean s (n + 1) c := by unfold Clean; rw [h]; trivial

/-- If the clean cells do not change, they stay clean. -/
theorem clean_keep {s t : Store} (h : ∀ n c, Clean s n c → t.cells[c]? = s.cells[c]?) :
    ∀ n c, Clean s n c → Clean t n c
  | 0, _, hc => hc.elim
  | n + 1, c, hc => by
    have e := h _ _ hc
    unfold Clean at hc ⊢
    rw [e]
    split at hc
    · trivial
    · intro d hd hs
      have := hc d hd hs
      refine ⟨clean_keep h n _ this.1, ?_⟩
      rw [← this.2]; unfold Store.ver; rw [h _ _ this.1]
    · exact hc.elim

/-! ## Recorded reads -/

/-- A recorded read of a cell that may have changed since: the cell has the same or a later version, and if it is the
    same version, the same value. -/
def Past (s : Store) (d : Dep) : Prop := ∃ a, s.cells[d.cell]? = some a ∧ a ≠ .uninit ∧ a.sig = d.rd.sig ∧
  d.rd.ver ≤ a.slots.ver d.name ∧ (d.rd.ver = a.slots.ver d.name → a.slots.vals.lookup d.name = some d.rd.val)

theorem Past.evo {s t : Store} {d : Dep} (h : Evo s t) (p : Past s d) : Past t d := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := p
  obtain ⟨b, k1, k2⟩ := h _ _ h1
  have k := k2 h2
  refine ⟨b, k1, k.init, k.sig.trans h3, Nat.le_trans h4 (k.ver _), fun e => ?_⟩
  have := k.ver d.name
  rw [k.val _ (by omega)]
  exact h5 (by omega)

/-- `a` is the result of `p` in the scope `env` for the values that the recorded reads `ds` gave, and `ds` are all
    names that `p` asks for, in order. -/
def Rec (s : Store) (env : Scope) {α : Type} (p : P α) (ds : List Dep) (a : α) : Prop :=
  ∃ A : Answers, out A p = .ok a ∧ asks A p = ds.map (fun d => .glob d.name) ∧
    ∀ d ∈ ds, env.lookup d.name = some d.cell ∧ A (.glob d.name) = .ok d.rd.val ∧ Past s d

theorem Rec.evo {s t : Store} {env : Scope} {α : Type} {p : P α} {ds : List Dep} {a : α} (h : Evo s t)
    (r : Rec s env p ds a) : Rec t env p ds a := by
  obtain ⟨A, h1, h2, h3⟩ := r
  exact ⟨A, h1, h2, fun d hd => ⟨(h3 d hd).1, (h3 d hd).2.1, (h3 d hd).2.2.evo h⟩⟩

/-- The runs of the initializer of the cell `c`. -/
def runs (c : Nat) (l : List Entry) : Nat := (l.filter fun e => e.1 = c).length

/-- The invariant of the store: a derived that has run has the result of a run for its recorded reads; every logged run
    is one of an initialized cell; and the initializer of every variable has run once (decl.evaluate-once). -/
structure Good (s : Store) : Prop where
  memo : ∀ (c : Nat) (d : Dcl) (env : Scope) (sl : Slots) (ds : List Dep), s.cells[c]? = some (.comp d env sl (some ds)) → Rec s env d.prog ds sl.vals
  log : ∀ e ∈ s.log, ∃ a, s.cells[e.1]? = some a ∧ a ≠ .uninit
  once : ∀ (c : Nat) (g : Bool) (sl : Slots), s.cells[c]? = some (.var g sl) → runs c s.log = 1

/-! ## What reads and creations do -/

/-- The store after reads and creations. -/
structure Ex (s s' : Store) : Prop where
  evo : Evo s s'
  clean : ∀ (n c : Nat), Clean s n c → s'.cells[c]? = s.cells[c]?
  log : ∃ l, s'.log = s.log ++ l ∧ ∀ e ∈ l, ∀ n, ¬ Clean s n e.1
  good : Good s → Good s'

theorem Ex.refl (s : Store) : Ex s s := ⟨.refl s, fun _ _ _ => rfl, ⟨[], by simp, by simp⟩, id⟩

theorem Ex.trans {s t u : Store} (h : Ex s t) (k : Ex t u) : Ex s u where
  evo := h.evo.trans k.evo
  clean n c hc := (k.clean n c (clean_keep h.clean n c hc)).trans (h.clean n c hc)
  log := by
    obtain ⟨l, h1, h2⟩ := h.log
    obtain ⟨m, k1, k2⟩ := k.log
    refine ⟨l ++ m, by rw [k1, h1, List.append_assoc], fun e he n hn => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact h2 e he n hn
    · exact k2 e he n (clean_keep h.clean n _ hn)
  good g := k.good (h.good g)

theorem Ex.keep {s t : Store} (h : Ex s t) {n c : Nat} (hc : Clean s n c) : Clean t n c := clean_keep h.clean n c hc

theorem Ex.var {s t : Store} (h : Ex s t) {c : Nat} {g : Bool} {sl : Slots} (hc : s.cells[c]? = some (.var g sl)) :
    t.cells[c]? = some (.var g sl) := (h.clean 1 c (clean_var hc)).trans hc

/-- What reads do in addition: they create and initialize no cell, and do not touch the deriveds `b` that are
    running. -/
structure Reads (b : List Nat) (s s' : Store) : Prop where
  ex : Ex s s'
  len : s'.cells.length = s.cells.length
  uninit : ∀ (c : Nat), s.cells[c]? = some .uninit → s'.cells[c]? = some .uninit
  busy : ∀ c ∈ b, s'.cells[c]? = s.cells[c]?
  log : ∀ l, s'.log = s.log ++ l → ∀ e ∈ l, s.cells[e.1]? ≠ some .uninit

theorem Reads.refl (b : List Nat) (s : Store) : Reads b s s :=
  ⟨.refl s, rfl, fun _ => id, fun _ _ => rfl, fun l h e he => by simp at h; subst h; cases he⟩

theorem Reads.trans {b : List Nat} {s t u : Store} (h : Reads b s t) (k : Reads b t u) : Reads b s u where
  ex := h.ex.trans k.ex
  len := k.len.trans h.len
  uninit c hc := k.uninit c (h.uninit c hc)
  busy c hc := (k.busy c hc).trans (h.busy c hc)
  log := by
    intro l hl e he hu
    obtain ⟨l1, h1, _⟩ := h.ex.log
    obtain ⟨l2, h2, _⟩ := k.ex.log
    rw [h2, h1, List.append_assoc] at hl
    have := List.append_cancel_left hl
    subst this
    rcases List.mem_append.1 he with he | he
    · exact h.log l1 h1 e he hu
    · exact k.log l2 h2 e he (h.uninit _ hu)

theorem Reads.weaken {b b' : List Nat} {s t : Store} (h : Reads b s t) (hb : ∀ c ∈ b', c ∈ b) : Reads b' s t :=
  ⟨h.ex, h.len, h.uninit, fun c hc => h.busy c (hb c hc), h.log⟩

/-- An operation that only reads, with the property `T` of its value. -/
def Spec {α : Type} (b : List Nat) (s : Store) (r : Res α) (T : α → Store → Prop) : Prop :=
  Reads b s r.2 ∧ ∀ a, r.1 = .ok a → T a r.2

theorem Spec.ok {α : Type} {b : List Nat} {s : Store} {a : α} {T : α → Store → Prop} (h : T a s) :
    Spec b s (.ok a, s) T := ⟨.refl b s, fun _ e => by cases e; exact h⟩

theorem Spec.error {α : Type} {b : List Nat} {s : Store} {e : Val} {T : α → Store → Prop} :
    Spec b s ((.error e, s) : Res α) T := ⟨.refl b s, fun _ e => by cases e⟩

theorem Spec.andThen {α β : Type} {b : List Nat} {s : Store} {r : Res α} {f : α → Store → Res β}
    {T : α → Store → Prop} {T' : β → Store → Prop} (h : Spec b s r T)
    (k : ∀ a s1, Reads b s s1 → T a s1 → Spec b s1 (f a s1) T') : Spec b s (r.andThen f) T' := by
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => exact ⟨h.1, fun _ e => by cases e⟩
  | ok a =>
    have := k a s1 h.1 (h.2 a rfl)
    exact ⟨h.1.trans this.1, this.2⟩

theorem Spec.imp {α : Type} {b : List Nat} {s : Store} {r : Res α} {T T' : α → Store → Prop} (h : Spec b s r T)
    (k : ∀ a, T a r.2 → T' a r.2) : Spec b s r T' := ⟨h.1, fun a e => k a (h.2 a e)⟩

/-- The answers of the store: a name has the value of its cell, as it is (sec-resolvebinding). -/
def ans (s : Store) (env : Scope) : Answers
  | .glob x => match env.lookup x with
    | some c => (s.rd c x).map Rd.val
    | none => .error referenceError
  | _ => .error referenceError

/-- The recorded read is what the cell has now, and the cell is clean. -/
structure Live (s : Store) (n : Nat) (env : Scope) (d : Dep) : Prop where
  bound : env.lookup d.name = some d.cell
  is : s.rd d.cell d.name = .ok d.rd
  clean : Clean s n d.cell

theorem Live.ex {s t : Store} {n : Nat} {env : Scope} {d : Dep} (h : Ex s t) (l : Live s n env d) : Live t n env d :=
  ⟨l.bound, by unfold Store.rd; rw [h.clean _ _ l.clean]; exact l.is, h.keep l.clean⟩

theorem rd_ok {s : Store} {c : Nat} {x : String} {r : Rd} (h : s.rd c x = .ok r) :
    ∃ a, s.cells[c]? = some a ∧ a.slots.vals.lookup x = some r.val ∧ r.sig = a.sig ∧ r.ver = a.slots.ver x := by
  unfold Store.rd at h
  cases h1 : s.cells[c]? with
  | none => simp only [h1] at h; cases h
  | some a =>
    cases h2 : a.slots.vals.lookup x with
    | none => simp only [h1, h2] at h; cases h
    | some v => simp only [h1, h2] at h; cases h; exact ⟨a, rfl, h2, rfl, rfl⟩

theorem Live.past {s : Store} {n : Nat} {env : Scope} {d : Dep} (l : Live s n env d) : Past s d := by
  obtain ⟨a, h1, h2, h3, h4⟩ := rd_ok l.is
  obtain ⟨a', k1, k2⟩ := l.clean.init
  rw [h1] at k1; cases k1
  exact ⟨a, h1, k2, h3.symm, by omega, fun _ => h2⟩

theorem Live.ver {s : Store} {n : Nat} {env : Scope} {d : Dep} (l : Live s n env d) :
    s.ver d.cell d.name = d.rd.ver := by
  obtain ⟨a, h1, h2, h3, h4⟩ := rd_ok l.is
  unfold Store.ver; rw [h1, h4]

theorem Live.ans {s : Store} {n : Nat} {env : Scope} {d : Dep} (l : Live s n env d) :
    ans s env (.glob d.name) = .ok d.rd.val := by
  simp only [Pkg10TemplateTags12.ans, l.bound, l.is]; rfl

/-- What the function that reads cells does (`get_spec`). -/
def GSpec (n : Nat) (b : List Nat) (g : Nat → String → Store → Res Rd) : Prop :=
  ∀ c x s, Spec b s (g c x s) (fun r s' => Clean s' n c ∧ s'.rd c x = .ok r)

theorem look_spec {n : Nat} {b : List Nat} {g : Nat → String → Store → Res Rd} (hg : GSpec n b g) (env : Scope)
    (x : String) (s : Store) : Spec b s (look g env x s) (fun d s' => d.name = x ∧ Live s' n env d) := by
  unfold look
  split
  · next c hc =>
    exact (hg c x s).andThen fun r s1 _ h => .ok ⟨rfl, hc, h.2, h.1⟩
  · exact .error

/-- What a run of a computation records. -/
structure Ran {α : Type} (n : Nat) (env : Scope) (p : P α) (r : α × List Dep) (s : Store) : Prop where
  live : ∀ d ∈ r.2, Live s n env d
  out : out (ans s env) p = .ok r.1
  asks : asks (ans s env) p = r.2.map (fun d => .glob d.name)

theorem runP_spec {α : Type} {n : Nat} {b : List Nat} {g : Nat → String → Store → Res Rd} (hg : GSpec n b g)
    (env : Scope) : ∀ (p : P α) (s : Store), Spec b s (runP (look g env) p s) (fun r s' => Ran n env p r s')
  | .ret a, s => .ok ⟨by simp, rfl, rfl⟩
  | .throw e, s => .error
  | .note i k, s => (runP_spec hg env k s).imp fun r h => ⟨h.live, h.out, h.asks⟩
  | .ask (.glob x) k, s => by
    unfold runP
    refine (look_spec hg env x s).andThen fun d s1 _ hd => ?_
    refine (runP_spec hg env (k d.rd.val) s1).andThen fun r s2 h2 hr => .ok ?_
    have l := hd.2.ex h2.ex
    have e : ans s2 env (.glob x) = .ok d.rd.val := by rw [← hd.1]; exact l.ans
    refine ⟨?_, ?_, ?_⟩
    · intro d' h'
      rcases List.mem_cons.1 h' with rfl | h'
      · exact l
      · exact hr.live d' h'
    · simp only [Pkg09ControlFlow06.out, e]; exact hr.out
    · simp only [Pkg09ControlFlow06.asks, e, hr.asks, List.map_cons, hd.1]
  | .ask .elem _, s | .ask (.slot _) _, s | .ask (.late _) _, s | .ask (.get _ _) _, s | .ask (.own _) _, s =>
    .error

theorem Ran.recorded {α : Type} {n : Nat} {env : Scope} {p : P α} {r : α × List Dep} {s : Store} (h : Ran n env p r s) :
    Rec s env p r.2 r.1 :=
  ⟨ans s env, h.out, h.asks, fun d hd => ⟨(h.live d hd).bound, (h.live d hd).ans, (h.live d hd).past⟩⟩

/-- All signals among the reads are clean and have the recorded versions: the last run is up to date. -/
def Fresh (s : Store) (n : Nat) (ds : List Dep) : Prop :=
  ∀ d ∈ ds, d.rd.sig = true → Clean s n d.cell ∧ s.ver d.cell d.name = d.rd.ver

theorem Fresh.ex {s t : Store} {n : Nat} {ds : List Dep} (h : Ex s t) (f : Fresh s n ds) : Fresh t n ds :=
  fun d hd hs => ⟨h.keep (f d hd hs).1, by unfold Store.ver; rw [h.clean _ _ (f d hd hs).1]; exact (f d hd hs).2⟩

theorem Ran.fresh {α : Type} {n : Nat} {env : Scope} {p : P α} {r : α × List Dep} {s : Store} (h : Ran n env p r s) :
    Fresh s n r.2 := fun d hd _ => ⟨(h.live d hd).clean, (h.live d hd).ver⟩

/-- One of the signals among the reads has another version than recorded. -/
def Changed (s : Store) (ds : List Dep) : Prop :=
  ∃ d ∈ ds, d.rd.sig = true ∧ ∃ m, Clean s m d.cell ∧ s.ver d.cell d.name ≠ d.rd.ver

theorem Changed.ex {s t : Store} {ds : List Dep} (h : Ex s t) (f : Changed s ds) : Changed t ds := by
  obtain ⟨d, h1, h2, m, h3, h4⟩ := f
  exact ⟨d, h1, h2, m, h.keep h3, by unfold Store.ver; rw [h.clean _ _ h3]; exact h4⟩

theorem check_spec {n : Nat} {b : List Nat} {g : Nat → String → Store → Res Rd} (hg : GSpec n b g) :
    ∀ (ds : List Dep) (s : Store), Spec b s (check g ds s)
      (fun ok s' => (ok = true → Fresh s' n ds) ∧ (ok = false → Changed s' ds))
  | [], s => .ok ⟨fun _ _ h => (List.not_mem_nil h).elim, fun h => (Bool.false_ne_true h.symm).elim⟩
  | d :: ds, s => by
    unfold check
    split
    · next hs =>
      refine (hg d.cell d.name s).andThen fun r s1 _ hr => ?_
      obtain ⟨a, h1, h2, h3, h4⟩ := rd_ok hr.2
      have hv : s1.ver d.cell d.name = r.ver := by unfold Store.ver; rw [h1, h4]
      split
      · next he =>
        refine ⟨(check_spec hg ds s1).1, fun ok h => ?_⟩
        have k := (check_spec hg ds s1).2 ok h
        have e := (check_spec hg ds s1).1.ex
        refine ⟨fun h => ?_, fun h => ?_⟩
        · intro d' hd' hs'
          rcases List.mem_cons.1 hd' with rfl | hd'
          · have f1 : Fresh s1 n [d'] := by
              intro x hx _; cases List.mem_singleton.1 hx; exact ⟨hr.1, hv.trans he⟩
            exact f1.ex e d' (by simp) hs'
          · exact k.1 h d' hd' hs'
        · obtain ⟨d', h1, h2⟩ := k.2 h
          exact ⟨d', List.mem_cons_of_mem _ h1, h2⟩
      · next he =>
        exact .ok ⟨fun h => (Bool.false_ne_true h).elim, fun _ => ⟨d, by simp, hs, n, hr.1, by rw [hv]; exact he⟩⟩
    · next hs =>
      refine (check_spec hg ds s).imp fun ok k => ⟨fun h => ?_, fun h => ?_⟩
      · intro d' hd' hs'
        rcases List.mem_cons.1 hd' with rfl | hd'
        · exact absurd hs' hs
        · exact k.1 h d' hd' hs'
      · obtain ⟨d', h1, h2⟩ := k.2 h
        exact ⟨d', List.mem_cons_of_mem _ h1, h2⟩

/-! ## Runs of deriveds -/

theorem strictEq_eq {a b : Val} (h : strictEq a b = true) : a = b := by
  refine Pkg09ControlFlow06.Val.beq_eq a b ?_
  cases a <;> simp_all [strictEq]

theorem same_eq {d : Dcl} {old new : Vals} {x : String} (h : same d old new x = true) :
    new.lookup x = old.lookup x := by
  unfold same at h
  split at h
  · cases h
  · cases h
  · split at h
    · next a b h1 h2 => rw [h1, h2, strictEq_eq h]
    · cases h

theorem put_get {s : Store} {c c' : Nat} {a : Cell} {l : List Entry} (hl : c < s.cells.length) :
    (s.put c a l).cells[c']? = if c = c' then some a else s.cells[c']? := by
  simp only [Store.put, List.getElem?_set, hl, ite_true]

theorem runs_append (c : Nat) (l m : List Entry) : runs c (l ++ m) = runs c l + runs c m := by
  simp [runs]

theorem runs_zero {c : Nat} {l : List Entry} (h : ∀ e ∈ l, e.1 ≠ c) : runs c l = 0 := by
  unfold runs
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact fun e he => by simpa using h e he

/-- The result of a run is put into a cell that is not clean. `a` is the new cell; a variable replaces only a cell that
    was not initialized. -/
theorem put_ex {s : Store} {c : Nat} {a0 a : Cell} {l : List Entry} (h0 : s.cells[c]? = some a0)
    (hc : ∀ n, ¬ Clean s n c) (ha : a ≠ .uninit) (hle : a0 ≠ .uninit → a0.Le a) (hl : ∀ e ∈ l, e.1 = c)
    (hv : ∀ g sl, a = .var g sl → a0 = .uninit ∧ l.length = 1)
    (hg : ∀ d env sl ds, a = .comp d env sl (some ds) → Rec s env d.prog ds sl.vals) : Ex s (s.put c a l) := by
  have hlen : c < s.cells.length := by
    rcases Nat.lt_or_ge c s.cells.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h0; cases h0
  have evo : Evo s (s.put c a l) := by
    intro c' b hb
    rw [put_get hlen]
    split
    · next e => subst e; rw [h0] at hb; cases hb; exact ⟨a, rfl, hle⟩
    · exact ⟨b, hb, fun h => .refl h⟩
  refine ⟨evo, ?_, ⟨l, rfl, fun e he n => by rw [hl e he]; exact hc n⟩, ?_⟩
  · intro n c' hc'
    rw [put_get hlen]
    split
    · next e => subst e; exact absurd hc' (hc n)
    · rfl
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · intro c' d env sl ds h
      rw [put_get hlen] at h
      split at h
      · cases h; exact (hg d env sl ds rfl).evo evo
      · exact (g.memo c' d env sl ds h).evo evo
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨b, h1, h2⟩ := g.log e he
        obtain ⟨b', k1, k2⟩ := evo _ _ h1
        exact ⟨b', k1, (k2 h2).init⟩
      · rw [hl e he, put_get hlen, ite_eq_left rfl]; exact ⟨a, rfl, ha⟩
    · intro c' g' sl h
      show runs c' (s.log ++ l) = 1
      rw [runs_append]
      rw [put_get hlen] at h
      split at h
      · next e =>
        subst e
        cases h
        obtain ⟨h1, h2⟩ := hv g' sl rfl
        subst h1
        rw [runs_zero (fun e he h => ?_)]
        · unfold runs
          rw [List.filter_eq_self.2 (fun e he => by simpa using hl e he), h2]
        · obtain ⟨b, k1, k2⟩ := g.log e he
          rw [h, h0] at k1; cases k1; exact k2 rfl
      · next e =>
        rw [g.once c' g' sl h, runs_zero (fun e' he' h' => e ((hl e' he').symm.trans h'))]

/-- A derived that has to run: it has not run, or a signal that it read has changed. -/
def Stale (s : Store) (c : Nat) (d : Dcl) (env : Scope) : Prop :=
  ∃ sl o, s.cells[c]? = some (.comp d env sl o) ∧ ∀ ds, o = some ds → Changed s ds

theorem Stale.not_clean {s : Store} {c : Nat} {d : Dcl} {env : Scope} (h : Stale s c d env) (n : Nat) :
    ¬ Clean s n c := by
  obtain ⟨sl, o, h1, h2⟩ := h
  intro hc
  cases n with
  | zero => exact hc
  | succ n =>
    unfold Clean at hc
    rw [h1] at hc
    cases o with
    | none => exact hc
    | some ds =>
      obtain ⟨d, k1, k2, m, k3, k4⟩ := h2 ds rfl
      exact k4 (hc d k1 k2).2

theorem Stale.reads {s t : Store} {b : List Nat} {c : Nat} {d : Dcl} {env : Scope} (h : Reads b s t) (hc : c ∈ b)
    (k : Stale s c d env) : Stale t c d env := by
  obtain ⟨sl, o, h1, h2⟩ := k
  exact ⟨sl, o, (h.busy c hc).trans h1, fun ds e => (h2 ds e).ex h.ex⟩

theorem next_le {d : Dcl} {env : Scope} {sl : Slots} {o o' : Option (List Dep)} {V : Vals} :
    (Cell.comp d env sl o).Le (.comp d env (next d sl V) o') where
  init := by simp
  sig := rfl
  var := by rintro ⟨g, sl, h⟩; cases h
  comp := by rintro d' env' ⟨sl', ds', h⟩; cases h; exact ⟨_, _, rfl⟩
  ver x := by simp only [Cell.slots, next]; split <;> omega
  val x h := by
    simp only [Cell.slots, next] at h ⊢
    split at h
    · next e => exact same_eq e
    · omega

/-- After the run of a derived, its cell is clean, and it has the values of the run. -/
theorem rerun_spec {n : Nat} {b : List Nat} {c : Nat} {g : Nat → String → Store → Res Rd} (hg : GSpec n (c :: b) g)
    {d : Dcl} {env : Scope} {s : Store} (hb : c ∉ b) (hs : Stale s c d env) :
    Spec b s (rerun g c d env s) (fun _ s' => Clean s' (n + 1) c) := by
  have h := runP_spec hg env d.prog s
  unfold rerun
  generalize runP (look g env) d.prog s = r at h
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => exact ⟨h.1.weaken (fun c hc => List.mem_cons_of_mem _ hc), fun _ e => by cases e⟩
  | ok r =>
    have k := h.2 r rfl
    have st := hs.reads h.1 (by simp)
    have nc := st.not_clean
    obtain ⟨sl, o, h1, h2⟩ := st
    have hlen : c < s1.cells.length := by
      rcases Nat.lt_or_ge c s1.cells.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h1; cases h1
    have hsl : s1.slots c = sl := by unfold Store.slots; rw [h1]; rfl
    have e2 : Ex s1 (s1.put c (.comp d env (next d (s1.slots c) r.1) (some r.2)) [(c, d.label)]) := by
      refine put_ex h1 nc (by simp) (fun _ => ?_) (by simp) (by simp) (fun d' env' sl' ds' h => ?_)
      · rw [hsl]; exact next_le
      · cases h; exact k.recorded
    refine ⟨?_, fun _ _ => ?_⟩
    · refine Reads.trans (h.1.weaken (fun c hc => List.mem_cons_of_mem _ hc)) ⟨e2, by simp [Res.andThen, Store.put], ?_, ?_, ?_⟩
      · intro c' hc'
        simp only [Res.andThen]
        rw [put_get hlen]
        split
        · next e => subst e; rw [h1] at hc'; cases hc'
        · exact hc'
      · intro c' hc'
        simp only [Res.andThen]
        rw [put_get hlen, ite_eq_right (fun e : c = c' => hb (by rw [e]; exact hc'))]
      · intro l hl e he hu
        simp only [Res.andThen, Store.put] at hl
        rw [← List.append_cancel_left hl] at he
        rw [List.mem_singleton.1 he, h1] at hu; cases hu
    · have f := k.fresh.ex e2
      unfold Clean
      simp only [Res.andThen]
      rw [put_get hlen, ite_eq_left rfl]
      exact f

/-- **A read gives the current value** (sec-get, decl.derived): a read changes no clean cell and no cell that is not
    initialized; afterwards the cell is clean, and the result is what it has. -/
theorem get_spec : ∀ (n : Nat) (b : List Nat), GSpec n b (get n b)
  | 0, _, _, _, _ => .error
  | n + 1, b, c, x, s => by
    have ih := get_spec n (c :: b)
    have key : ∀ s', Clean s' (n + 1) c → Spec b s' (s'.rd c x, s')
        (fun r s'' => Clean s'' (n + 1) c ∧ s''.rd c x = .ok r) := fun s' hc => by
      cases h : s'.rd c x with
      | error e => exact .error
      | ok r => exact .ok ⟨hc, h⟩
    unfold get
    split
    · exact .error
    next hb =>
    split
    · next d env sl h1 =>
      exact (rerun_spec ih hb ⟨sl, none, h1, fun _ h => by cases h⟩).andThen fun _ s1 _ h => key s1 h
    · next d env sl ds h1 =>
      have hk := check_spec ih ds s
      have hw : ∀ c' ∈ b, c' ∈ c :: b := fun c' h => List.mem_cons_of_mem _ h
      generalize check (get n (c :: b)) ds s = r at hk
      obtain ⟨r, s1⟩ := r
      have r1 : Reads b s s1 := hk.1.weaken hw
      have e1 : s1.cells[c]? = some (.comp d env sl (some ds)) := (hk.1.busy c (by simp)).trans h1
      cases r with
      | error e => exact ⟨r1, fun _ e => by cases e⟩
      | ok ok =>
        obtain ⟨k1, k2⟩ := hk.2 ok rfl
        cases ok with
        | true =>
          have := key s1 (by unfold Clean; rw [e1]; exact k1 rfl)
          exact ⟨r1.trans this.1, this.2⟩
        | false =>
          have := (rerun_spec ih hb ⟨sl, some ds, e1, fun _ h => by cases h; exact k2 rfl⟩).andThen fun _ s1 _ h => key s1 h
          exact ⟨r1.trans this.1, this.2⟩
    · next h1 h2 =>
      cases h : s.rd c x with
      | error e => exact .error
      | ok r =>
        obtain ⟨a, k1, k2, -⟩ := rd_ok h
        refine .ok ⟨?_, h⟩
        unfold Clean
        rw [k1]
        cases a with
        | uninit => cases k2
        | var g sl => trivial
        | comp d env sl o =>
          cases o with
          | none => exact absurd k1 (h1 d env sl)
          | some ds => exact absurd k1 (h2 d env sl ds)

/-! ## Clean cells are only read -/

theorem clean_rd {s : Store} (g : Good s) : ∀ (n c : Nat), Clean s n c → ∀ (m : Nat), n ≤ m → ∀ (b : List Nat),
    (∀ c' ∈ b, ¬ Clean s n c') → ∀ x, get m b c x s = (s.rd c x, s)
  | 0, _, h, _, _, _, _, _ => h.elim
  | n + 1, c, h, 0, hm, _, _, _ => absurd hm (by omega)
  | n + 1, c, h, m + 1, hm, b, hb, x => by
    by_cases hc : Clean s n c
    · exact clean_rd g n c hc (m + 1) (by omega) b (fun c' h' k => hb c' h' (k.mono (by omega))) x
    · have hcb : c ∉ b := fun k => hb c k h
      have go : ∀ ds, (∀ d ∈ ds, d.rd.sig = true → Clean s n d.cell ∧ s.ver d.cell d.name = d.rd.ver) →
          (∀ d ∈ ds, d.rd.sig = true → ∃ r, s.rd d.cell d.name = .ok r) →
          check (get m (c :: b)) ds s = (.ok true, s) := by
        intro ds
        induction ds with
        | nil => intro _ _; rfl
        | cons d ds ih =>
          intro h1 h2
          unfold check
          split
          · next hs =>
            obtain ⟨k1, k2⟩ := h1 d (by simp) hs
            obtain ⟨r, hr⟩ := h2 d (by simp) hs
            rw [clean_rd g n d.cell k1 m (by omega) (c :: b) (by
              intro c' h' k
              rcases List.mem_cons.1 h' with rfl | h'
              · exact hc k
              · exact hb c' h' (k.mono (by omega))) d.name, hr]
            obtain ⟨a, e1, _, _, e4⟩ := rd_ok hr
            have : r.ver = d.rd.ver := by rw [← k2, e4]; unfold Store.ver; rw [e1]
            simp only [Res.andThen, this, ite_true]
            exact ih (fun d' h' => h1 d' (List.mem_cons_of_mem _ h')) (fun d' h' => h2 d' (List.mem_cons_of_mem _ h'))
          · exact ih (fun d' h' => h1 d' (List.mem_cons_of_mem _ h')) (fun d' h' => h2 d' (List.mem_cons_of_mem _ h'))
      unfold get
      rw [ite_eq_right hcb]
      unfold Clean at h
      split at h
      · next e => rw [e]
      · next d env sl ds e =>
        rw [e]
        simp only
        obtain ⟨A, -, -, k3⟩ := g.memo c d env sl ds e
        rw [go ds h fun d' h' hs => by
          obtain ⟨-, -, a, q1, q2, q3, q4, q5⟩ := k3 d' h'
          have := (h d' h' hs).2
          unfold Store.ver at this
          rw [q1] at this
          refine ⟨d'.rd, ?_⟩
          unfold Store.rd
          simp only [q1, q5 this.symm, q3]
          rw [show a.slots.ver d'.name = d'.rd.ver from this]]
        rfl
      · exact h.elim

end SvelteRender.Pkg10TemplateTags12
