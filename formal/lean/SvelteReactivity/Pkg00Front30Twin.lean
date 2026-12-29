/-
  Annex D.1, package 00-front-30: two evaluations of one program (conformance.runtime.client; sec-get, sec-updatereaction,
  reactivity.derived.memo). The first one starts with the memory `H` and leaves `F`; deriveds may run in between. The second one starts later, with
  the memory `G`, when every derived is up to date. If the signals that the first one read hold the same values, it does the same again.

  * The second evaluation makes new objects of its own (an object literal has a new identity each time), so the results are the same up to these:
    `VR` relates two values; `St.P` pairs the objects that the evaluations made themselves.
  * `Two`: what must be known about the two memories. `K` is what the program can reach from the signals that it reads.
  * `Twin`: the operation `m1` of the first evaluation and `m2` of the second one do the same. It is kept by sequences, exceptions, `untrack`,
    and looks at the memory.

  Clause references: sec-get, sec-untrack, sec-updatederived, sec-updatereaction, sec-state-proxy-records, sec-checkmutation.
-/
import SvelteReactivity.Pkg00Front30Calm

namespace SvelteReactivity.Pkg00Front30

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State05 (putKey objSet objDel ordSet ordDel)
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)

set_option linter.unusedSimpArgs false

/-! ## Two evaluations -/

/-- The value exists in the memory. -/
def Ex' (h : HH) : XV → Prop
  | .ho a | .ext a => a < h.objs.length
  | .prx i => i < h.prx.length
  | _ => True

/-- No reference of the memory leads nowhere, for the values `v1` of the signals. -/
structure Firm (v1 : Nat → SV Prim) (h : HH) : Prop where
  prx : ∀ (i : Nat) (r : PR Prim), h.prx[i]? = some r → Ex' h r.target
  objs : ∀ (a : Nat) (arr : Bool) (ps : List (PKey × XV)) (n : Nat), h.objs[a]? = some (.ord arr ps n) → ∀ q ∈ ps, Ex' h q.2
  srcs : ∀ (s : Nat) (v : XV), s < h.nsrc → M.resolve h s (v1 (src s)) = .js v → Ex' h v

/-- What a read of a derived gives: a value or an exception. -/
def Gives (v : SV Prim) (x : XV) : Prop := fromSV v = .ok x ∨ fromSV v = .error (.thr x)

/-- The first evaluation, from `H` to `F` with the values `v1` of the signals, and the start `G` of the second one with the values `v2`.
    `R` holds for the signals that the first one read, `K` for the values that the program could reach through them. -/
structure Two (C : Cx) where
  H : HH
  F : HH
  G : HH
  v1 : Nat → SV Prim
  v2 : Nat → SV Prim
  K : XV → Prop
  R : Nat → Prop
  /-- The memory only grew since. -/
  low : Low F G
  /-- **The signals that were read hold the same values** (the versions of the dependencies are the same, sec-isdirty). A source that
      the store has never written holds its initial value. -/
  same : ∀ s, R (src s) → s < F.nsrc → M.resolve G s (v2 (src s)) = M.resolve F s (v1 (src s))
  sameD : ∀ a, R (derS a) → v2 (derS a) = v1 (derS a)
  /-- **The properties that a proxy got since are those of its target**, if its [[Version]] was read: a source that was made since is `~missing~` exactly
      for a key that the target does not have. A write that adds or removes a key changes the [[Version]] (sec-stateproxyset, sec-stateproxydelete). -/
  keys : ∀ (i : Nat) (r : PR Prim) (k : PKey) (s : Nat), G.prx[i]? = some r → R (src r.version) → (k, s) ∈ r.sources.drop (match H.prx[i]? with | some r0 => r0.sources.length | none => 0) →
    (M.resolve G s (v2 (src s)) = .missing ↔ tGop E0 G.objs r.target k = none)
  /-- **The plain objects that the program could reach are the same**: they are not reactive, so a change of one is no change of a signal
      (state.raw.mutation-not-reactive). The first evaluation did not make them itself. -/
  objs : ∀ a, (K (.ho a) ∨ K (.ext a)) → a < F.objs.length → Own H.objs.length F a = false ∧ G.objs[a]? = F.objs[a]?
  /-- `K` holds for all that is reached: from the signals, through the proxies and the objects. -/
  srcK : ∀ (s : Nat) (v : XV), R (src s) → s < F.nsrc → M.resolve F s (v1 (src s)) = .js v → K v
  derK : ∀ a x, R (derS a) → Gives (v1 (derS a)) x → K x
  prxK : ∀ (i : Nat) (r : PR Prim), K (.prx i) → F.prx[i]? = some r → K r.target
  objK : ∀ (a : Nat) (arr : Bool) (ps : List (PKey × XV)) (n : Nat), (K (.ho a) ∨ K (.ext a)) → F.objs[a]? = some (.ord arr ps n) → ∀ q ∈ ps, K q.2
  /-- A source that did not exist at the start was not written before. -/
  fresh : ∀ s, H.nsrc ≤ s → v1 (src s) = .unset
  /-- The evaluation itself made no state (`$state` in an effect; sec-reactivity-owned-sources). -/
  born : ∀ (i : Nat) (r : PR Prim), F.prx[i]? = some r → r.born = 0 ∨ r.born ≠ newRun H

namespace Two
variable {C : Cx} (T : Two C)

/-- The program in the first and in the second evaluation. -/
def C1 : Cx := C.reads T.H
def C2 : Cx := C.reads T.G

/-- What happens at a read in the first evaluation: a derived can run in between, and it leaves no reference that leads nowhere. -/
def gr (s : Nat) (c c' : SV Prim) : Prop := (worlds T.C1).At s c c' ∧ ∀ a h, s = derS a → c' = .mem h → Firm T.v1 h ∧ ∀ x, Gives (T.v1 s) x → Ex' h x

end Two

/-- How far the evaluations are: the pairs of the objects that they made themselves, and the memory of the first one. -/
structure St where
  P : List (Nat × Nat)
  m : HH

instance : LE St := ⟨fun S S' => (∀ q ∈ S.P, q ∈ S'.P) ∧ Low S.m S'.m⟩

theorem St.refl (S : St) : S ≤ S := ⟨fun _ h => h, .refl _⟩
theorem St.trans {a b c : St} (h : a ≤ b) (k : b ≤ c) : a ≤ c := ⟨fun q hq => k.1 q (h.1 q hq), h.2.trans k.2⟩

theorem Low.prxs {a b : HH} (h : Low a b) : a.prx.length ≤ b.prx.length := by
  refine Nat.le_of_not_lt fun hn => ?_
  obtain ⟨l, hl⟩ := h.prx b.prx.length _ (List.getElem?_eq_getElem hn)
  have := lt_of_getElem?_some hl
  omega

theorem Ex'.low {a b : HH} (h : Low a b) {v : XV} (hv : Ex' a v) : Ex' b v := by
  cases v with
  | ho i | ext i => exact Nat.lt_of_lt_of_le hv h.objs
  | prx i => exact Nat.lt_of_lt_of_le hv h.prxs
  | _ => trivial

section
variable {C : Cx} (T : Two C)

/-- The object `a` of the first evaluation and `b` of the second one: the same one, or a pair. -/
def AR (S : St) (v : XV) (a b : Nat) : Prop := (a = b ∧ T.K v ∧ a < S.m.objs.length) ∨ (a, b) ∈ S.P

/-- The value of the first evaluation and that of the second one. -/
def VR (S : St) : XV → XV → Prop
  | .undef, .undef => True
  | .prim p, .prim q => p = q
  | .prx i, .prx j => i = j ∧ T.K (.prx i) ∧ i < S.m.prx.length
  | .ho a, .ho b => AR T S (.ho a) a b
  | .ext a, .ext b => AR T S (.ext a) a b
  | _, _ => False

/-- Two lists, element by element. -/
def Al {α β : Type} (A : St → α → β → Prop) (S : St) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: m => A S a b ∧ Al A S l m
  | _, _ => False

/-- The same value on both sides. -/
def EqR {α : Type} (_ : St) (a b : α) : Prop := a = b

/-- Two properties. -/
def KV (S : St) (p q : PKey × XV) : Prop := p.1 = q.1 ∧ VR T S p.2 q.2

/-- Two scopes, or two lists of properties. -/
abbrev PsR (S : St) : List (PKey × XV) → List (PKey × XV) → Prop := Al (KV T) S

/-- Two objects. -/
def OR (S : St) : HObj Prim → HObj Prim → Prop
  | .ord a ps n, .ord b qs m => a = b ∧ PsR T S ps qs ∧ n = m
  | .mapOf _, .mapOf _ => True
  | .setOf _, .setOf _ => True
  | .dateOf a, .dateOf b => a = b
  | _, _ => False

/-- Two values, or none on both sides. -/
def OptR {α β : Type} (A : St → α → β → Prop) (S : St) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => A S a b
  | _, _ => False

/-- The memories `S.m` and `h2` in the middle of the two evaluations. -/
structure See (S : St) (h2 : HH) : Prop where
  low1 : Low T.H S.m
  neat : Neat S.m
  firm : Firm T.v1 S.m
  prx2 : h2.prx = T.G.prx
  ini2 : h2.inits = T.G.inits
  nsrc2 : h2.nsrc = T.G.nsrc
  old2 : ∀ a, a < T.G.objs.length → h2.objs[a]? = T.G.objs[a]?
  len2 : T.G.objs.length ≤ h2.objs.length
  un2 : ∀ b, T.G.objs.length ≤ b → b < h2.objs.length → fenced h2.objs b = false
  pair : ∀ q ∈ S.P, Own T.H.objs.length S.m q.1 = true ∧ T.G.objs.length ≤ q.2 ∧
    ∃ o1 o2, S.m.objs[q.1]? = some o1 ∧ h2.objs[q.2]? = some o2 ∧ OR T S o1 o2
  inj : ∀ q ∈ S.P, ∀ q' ∈ S.P, q.1 = q'.1 ↔ q.2 = q'.2
  rx1 : S.m.rx.isSome = true
  rx2 : h2.rx.isSome = true
  unt : h2.untrack = S.m.untrack
  own1 : S.m.owned = []
  own2 : h2.owned = []
  run1 : S.m.run = newRun T.H

/-- What the rest of the first evaluation does to the memory. -/
def Rest (h : HH) : Prop := Up true T.H.objs.length h T.F

end

/-- A relation that lasts while the evaluations go on. -/
class Mono {α β : Type} (A : St → α → β → Prop) : Prop where
  up : ∀ {S S' : St} {a : α} {b : β}, S ≤ S' → A S a b → A S' a b

section mono
variable {C : Cx} {T : Two C}

instance : Mono (VR T) where
  up := fun {S S' a b} h hv => by
    cases a <;> cases b <;> simp only [VR, AR] at hv ⊢ <;> first
      | exact hv
      | exact ⟨hv.1, hv.2.1, Nat.lt_of_lt_of_le hv.2.2 h.2.prxs⟩
      | exact hv.imp (fun k => ⟨k.1, k.2.1, Nat.lt_of_lt_of_le k.2.2 h.2.objs⟩) (h.1 _)

instance {α β : Type} {A : St → α → β → Prop} [Mono A] : Mono (Al A) where
  up := fun {S S'} a b h => by
    induction a generalizing b with
    | nil => intro hv; cases b <;> exact hv
    | cons x l ih => intro hv; cases b with
      | nil => exact hv
      | cons y m => exact ⟨Mono.up h hv.1, ih m hv.2⟩

instance {α : Type} : Mono (@EqR α) := ⟨fun _ h => h⟩
instance : Mono (KV T) := ⟨fun h k => ⟨k.1, Mono.up h k.2⟩⟩
instance : Mono (OR T) where
  up := fun {S S' a b} h hv => by
    cases a <;> cases b <;> simp only [OR] at hv ⊢ <;> first
      | exact hv
      | exact ⟨hv.1, Mono.up h hv.2.1, hv.2.2⟩
instance {α β : Type} {A : St → α → β → Prop} [Mono A] : Mono (OptR A) where
  up := fun {S S' a b} h hv => by
    cases a <;> cases b <;> simp only [OptR] at hv ⊢
    exact Mono.up h hv

end mono

/-! ## Programs in the two evaluations -/

section twin
variable {C : Cx} (T : Two C)

/-- Two results. -/
def RR {α β : Type} (A : St → α → β → Prop) (S : St) : Res Prim α → Res Prim β → Prop
  | .ok a _, .ok b _ => A S a b
  | .err e _, .err e' _ => e = e'
  | _, _ => False

/-- The first evaluation runs `p1` from the memory `S.m`; then the second one, which runs `p2`, reads the same signals with a dependency, and has
    a related result. `bad` results are left out. -/
def Runs {α β : Type} (bad : α → Prop) (A : St → α → β → Prop) (S : St) (p1 : Prg (SV Prim) (Res Prim α)) (p2 : Prg (SV Prim) (Res Prim β)) : Prop :=
  ∀ c rs r c', Link T.H.objs.length c S.m → Says T.gr T.v1 p1 c rs r c' → (∀ q ∈ rs, T.R q.2) → Rest T r.mem → (∀ a h, r = .ok a h → ¬bad a) →
    ∃ S' r2, S ≤ S' ∧ S'.m = r.mem ∧ RR A S' r r2 ∧ See T S' r2.mem ∧
      ∀ d, ∃ rs2 d', Says Still T.v2 p2 d rs2 r2 d' ∧ rs2.tracked = rs.tracked

/-- The operations do the same, from every state after `S`. -/
structure Twin {α β : Type} (bad : α → Prop) (A : St → α → β → Prop) (S : St) (m1 : MM α) (m2 : MM β) : Prop where
  fine : Fine T.C1 true T.H.objs.length m1
  run : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → Runs T bad A S' (m1 S'.m) (m2 h2)

end twin

/-- What a `Fine` program does to the memory in a run. -/
theorem fi_says {C : Cx} {T : Two C} {ro : Bool} {n : Nat} {α : Type} {h : HH} {val : Nat → SV Prim} {p : Prg (SV Prim) (Res Prim α)} {c c' : SV Prim} {rs : Reads}
    {r : Res Prim α} (hs : Says T.gr val p c rs r c') : Fi T.C1 ro n h c p → Up ro n h r.mem ∧ Link n c' r.mem := by
  induction hs with
  | ret a c => exact fun k => k
  | get h0 hg _ ih => exact fun k => ih (k.2 _ _ hg.1)
  | look h0 hg _ ih => exact fun k => ih (k.2 h0 _ _ hg.1)
  | world _ ih => exact fun k => ih (k.1 rfl)
  | put _ ih => exact fun k => ih (k.1 rfl).2

namespace Twin
variable {C : Cx} {T : Two C} {α β γ δ : Type} {bad : α → Prop} {A : St → α → β → Prop} {S : St}

theorem low {m1 : MM α} {m2 : MM β} (h : Twin T bad A S m1 m2) {S' : St} (hs : S ≤ S') : Twin T bad A S' m1 m2 :=
  ⟨h.fine, fun S'' h1 => h.run S'' (St.trans hs h1)⟩

/-- A look at the memory at the start: it is that of the evaluations now, and the first one goes on from there to `F`. -/
theorem look {m1 : MM α} {m2 : MM β} (hf : Fine T.C1 true T.H.objs.length m1)
    (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → Runs T bad A S' (m1 S'.m) (m2 h2)) : Twin T bad A S m1 m2 := ⟨hf, h⟩

/-- The operations after a look at the memories. -/
theorem here {f1 : HH → MM α} {f2 : HH → MM β} (hf : Fine T.C1 true T.H.objs.length fun h => f1 h h)
    (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → Twin T bad A S' (f1 S'.m) (f2 h2)) : Twin T bad A S (fun h => f1 h h) (fun h => f2 h h) :=
  ⟨hf, fun S' h1 h2 k u => (h S' h1 h2 k u).run S' (St.refl _) h2 k u⟩

theorem pure [Mono A] {a : α} {b : β} (h : A S a b) : Twin T bad A S (M.pure a) (M.pure b) :=
  ⟨.pure a, fun S' h1 h2 k u c rs r c' _ hs _ _ _ => by cases hs; exact ⟨S', .ok b h2, St.refl _, rfl, Mono.up (A := A) h1 h, k, fun d => ⟨[], d, .ret _ _, rfl⟩⟩⟩

/-- A result that holds because of what is known about the memories. -/
theorem pureI {a : α} {b : β} (h : ∀ S', S ≤ S' → ∀ h2, See T S' h2 → Rest T S'.m → A S' a b) : Twin T bad A S (M.pure a) (M.pure b) :=
  ⟨.pure a, fun S' h1 h2 k u c rs r c' _ hs _ _ _ => by cases hs; exact ⟨S', .ok b h2, St.refl _, rfl, h S' h1 h2 k u, k, fun d => ⟨[], d, .ret _ _, rfl⟩⟩⟩

/-- A sequence. The second part must be `Fine` only from the memories that the first one can leave. -/
theorem runBind {bad' : γ → Prop} {B : St → γ → δ → Prop} {p1 : Prg (SV Prim) (Res Prim α)} {p2 : Prg (SV Prim) (Res Prim β)} {f1 : α → MM γ} {f2 : β → MM δ}
    (hfi : ∀ c, Link T.H.objs.length c S.m → Fi T.C1 true T.H.objs.length S.m c p1)
    (hm : Runs T bad A S p1 p2)
    (hF : ∀ a h c, Up true T.H.objs.length S.m h → Link T.H.objs.length c h → Fi T.C1 true T.H.objs.length h c (f1 a h)) (hb : ∀ a, bad a → ∀ h, ∃ b, f1 a h = .ret (.ok b h) ∧ bad' b)
    (hf : ∀ S', S ≤ S' → ∀ a b h2, A S' a b → See T S' h2 → Rest T S'.m → Runs T bad' B S' (f1 a S'.m) (f2 b h2)) : Runs T bad' B S (p1.bind (rest f1)) (p2.bind (rest f2)) := by
  intro c rs r c' hl hs hr hu hnb
  obtain ⟨rs1, rs2, x, c1, hs1, hs2, rfl⟩ := Says.bind hs
  obtain ⟨g1, g2⟩ := fi_says hs1 (hfi c hl)
  have hr1 := fun q hq => hr q (List.mem_append_left _ hq)
  have hr2 := fun q hq => hr q (List.mem_append_right _ hq)
  cases x with
  | err e h =>
    cases hs2
    obtain ⟨S', r2, h1, h2, h3, h4, h5⟩ := hm c rs1 _ _ hl hs1 hr1 hu (fun _ _ e => by cases e)
    cases r2 with
    | ok => exact h3.elim
    | err e' h' =>
      refine ⟨S', .err e' h', h1, h2, h3, h4, fun d => ?_⟩
      obtain ⟨t1, d1, k1, k2⟩ := h5 d
      exact ⟨_, _, k1.seq (.ret _ _), by simp only [tracked_append, k2]⟩
  | ok a h =>
    have hs2 : Says T.gr T.v1 (f1 a h) c1 rs2 r c' := hs2
    obtain ⟨u1, -⟩ := fi_says hs2 (hF a h c1 g1 g2)
    have hna : ∀ b h', (Res.ok a h : Res Prim α) = .ok b h' → ¬bad b := by
      intro b h' e hbb
      cases e
      obtain ⟨b', e1, e2⟩ := hb a hbb h
      rw [e1] at hs2; cases hs2
      exact hnb _ _ rfl e2
    obtain ⟨S', r2, h1, h2, h3, h4, h5⟩ := hm c rs1 _ _ hl hs1 hr1 (u1.trans hu) hna
    cases r2 with
    | err => exact h3.elim
    | ok b h' =>
      have h2 : S'.m = h := h2
      subst h2
      obtain ⟨S'', r3, k1, k2, k3, k4, k5⟩ := hf S' h1 a b h' h3 h4 (u1.trans hu) c1 rs2 r c' g2 hs2 hr2 hu hnb
      refine ⟨S'', r3, St.trans h1 k1, k2, k3, k4, fun d => ?_⟩
      obtain ⟨t1, d1, l1, l2⟩ := h5 d
      obtain ⟨t2, d2, l3, l4⟩ := k5 d1
      exact ⟨_, d2, l1.seq l3, by simp only [tracked_append, l2, l4]⟩

theorem bind {bad' : γ → Prop} {B : St → γ → δ → Prop} {m1 : MM α} {m2 : MM β} {f1 : α → MM γ} {f2 : β → MM δ}
    (hF : ∀ a, Fine T.C1 true T.H.objs.length (f1 a)) (hb : ∀ a, bad a → ∀ h, ∃ b, f1 a h = .ret (.ok b h) ∧ bad' b)
    (hf : ∀ S', S ≤ S' → ∀ a b, A S' a b → Twin T bad' B S' (f1 a) (f2 b)) (hm : Twin T bad A S m1 m2) : Twin T bad' B S (M.bind m1 f1) (M.bind m2 f2) :=
  ⟨.bind hF hm.fine, fun S' h1 h2 k u => by
    rw [bind_rest, bind_rest]
    exact runBind (fun c hl => hm.fine _ c k.neat hl) (hm.run S' h1 h2 k u) (fun a h c hh hl => hF a h c hh.2.1 hl) hb
      fun S'' h3 a b h2 hab k u => (hf S'' (St.trans h1 h3) a b hab).run S'' (St.refl _) h2 k u⟩

end Twin

end SvelteReactivity.Pkg00Front30
