/-
  Annex D.1, package 00-front-33: the value of an expression in a state of the store, for any values, and the second evaluation of what a record holds
  (conformance.runtime.client, conformance.profile.hydration).

  * `Right`, `Means`: the value of a signal and of a program for the values of the sources, without versions, caches or marks. This is `Means` of
    `SvelteSSR/Pkg00Front22See.lean` for any `Vals`. An evaluation can make objects, so `Means` is a relation: a value that some evaluation gives.
  * `right_ok`, `means_ok`, `means_new`: a signal that is up to date is right, and what an effect holds that nothing marked is what its program means.
  * `Can`, `Kept`, `twoOf`: `Two` of `Pkg00Front30Twin.lean` from a run and the store after it. `K` of `Two` is what the program can reach (`Can`), so the
    fields about it are proved here; `Kept` has the conditions that a program can break, and those about the sources that the memory made since.
  * `Ran`, `ran_mark`, `ran_expr`, `ran_tag`, `ran_attr`: the record of an effect with these conditions, kept by MarkReactions, and the theorem that a new evaluation gives the same.
  * `firm_end`, `ran_firm`: an evaluation leaves no reference that leads nowhere.

  Clause references: sec-get, sec-updatereaction, sec-isdirty, sec-executederived, sec-assignderived, reactivity.inv.no-lost-updates.
-/
import SvelteReactivity.Pkg00Front30Again
import SvelteReactivity.Pkg00Front30Rec

namespace SvelteReactivity.Pkg00Front33Mean

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg04State06 (beginRun backTo newRun)
open SvelteReactivity.Pkg00Front30

/-! ## What a program means -/

section
variable {C α : Type} (K : Vals C)

/-- **The signal has the value that it should have** for the values of the sources (sec-updatederived): a source has its own; a derived has, up to [[Equals]], the
    result of its function for right values of all signals that the function reads with a dependency. An assigned value counts until such a signal changes
    (sec-assignderived), so for one only the signals are right. -/
inductive Right (S : Sto C) : Nat → Prop
  | src {s : Nat} : K.der S.world s = none → Right S s
  | der {s : Nat} {p : Prg C C} {σ : Nat → C} {c0 c1 x : C} {rs : Reads} : K.der S.world s = some p → Says K.At σ p c0 rs x c1 →
      (S.over s = false → K.Near s (S.val s) x) → K.good c0 → K.grow c1 S.world → (∀ r ∈ rs.tracked, σ r = S.val r) → (∀ r ∈ rs.tracked, Right S r) → Right S s

/-- **`a` is a value of the program** in the state `S`: some evaluation gives it, for right values of all signals that it reads with a dependency. What it
    reads in `untrack` can be old. -/
def Means (S : Sto C) (p : Prg C α) (a : α) : Prop :=
  ∃ (σ : Nat → C) (c0 c1 : C) (rs : Reads), Says K.At σ p c0 rs a c1 ∧ K.good c0 ∧ K.grow c1 S.world ∧ ∀ s ∈ rs.tracked, σ s = S.val s ∧ Right K S s

variable {K}

/-- **A signal that is up to date is right** (reactivity.derived.pull). -/
theorem right_ok {S : Sto C} (hw : Wf K S) {s : Nat} (h : Fresh K S s) : Right K S s := by
  induction h with
  | src _ h _ => exact .src h
  | @der s p ds hk hp hd hl h1 h2 ih =>
    obtain ⟨-, -, p', hp', -, hh⟩ := hw.der _ _ hd
    obtain ⟨σ, c0, c1, x, rs, e1, e2, e3, e4, e5, e6⟩ := hh hl
    rw [hp] at hp'; cases hp'
    have hm : ∀ r ∈ rs.tracked, ∃ d ∈ ds, d.1 = r := fun r hr => List.mem_map.mp ((e2 r).mp hr)
    refine .der hp e1 e3 e4 e5 (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨d, hd, rfl⟩ := hm r hr; exact (e6 d hd).2.2.2 (h1 d hd)
    · obtain ⟨d, hd, rfl⟩ := hm r hr; exact ih d hd

/-- **An effect that nothing marked holds a value of its program** (`means_ok` of package 00-front-22; reactivity.inv.no-lost-updates). -/
theorem means_ok {S : Sto C} (hw : Wf K S) {p : Prg C α} {r : Rc α} (h : RcOk K S p r) (hq : r.quiet = true) : Means K S p r.val := by
  obtain ⟨σ, c0, c1, rs, h1, h2, h3, h4, -⟩ := rec_now h hq
  exact ⟨σ, c0, c1, rs, h1, h2, h3, fun s hs => ⟨(h4 s hs).1, right_ok hw (h4 s hs).2⟩⟩

/-- **A run of the store gives a value of the program** (sec-updatereaction), when it finishes. -/
theorem means_new {n : Nat} {p : Prg C α} {S : Sto C} (hw : Wf K S) (hc : Calm K.toWorlds S.world S.world p) (hs : (run K n p S).1.Done) :
    Means K (run K n p S).1 p (run K n p S).2.1 :=
  means_ok (r := (newRc K n p S).2) ((rec_new hw hc hs).1.wf hw) (rec_new hw hc hs).2 rfl

/-- A program that reads nothing with a dependency and makes nothing has one value, in every state. -/
theorem means_ret {S : Sto C} {a b : α} (h : Means K S (.ret a) b) : b = a := by obtain ⟨_, _, _, _, h, -⟩ := h; cases h; rfl

/-- **What a part of the component does not depend on does not mark it** (`hitT_away`, `mark_away` of package 00-front-22; sec-markreactions): `P` are signals that depend only on
    signals of `P`, and `rk` bounds the chains of deriveds. -/
theorem hit_away {S : Sto C} {P : Nat → Prop} {rk : Nat → Nat} {ws : List Nat} (hc : ∀ s ds, P s → S.dd s = some ds → ∀ d ∈ ds, P d.1 ∧ rk d.1 < rk s) (hw : ∀ w ∈ ws, ¬P w) :
    ∀ {n s : Nat}, P s → rk s < n → hit S ws n s = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, hp, hn => by
    simp only [hit, Bool.or_eq_false_iff]
    refine ⟨by simpa using fun h => hw s h hp, ?_⟩
    cases hd : S.dd s with
    | none => rfl
    | some ds =>
      refine List.any_eq_false.mpr fun d hm => ?_
      obtain ⟨h1, h2⟩ := hc s ds hp hd d hm
      simp [hit_away hc hw (n := n) h1 (by omega)]

/-- A record with such dependencies stays as it is. -/
theorem mark_away {S : Sto C} {P : Nat → Prop} {rk : Nat → Nat} {ws : List Nat} {n : Nat} {r : Rc α} (hc : ∀ s ds, P s → S.dd s = some ds → ∀ d ∈ ds, P d.1 ∧ rk d.1 < rk s)
    (hw : ∀ w ∈ ws, ¬P w) (hr : ∀ d ∈ r.deps, P d.1 ∧ rk d.1 < n) : r.mark n S ws = r := by
  have : (r.deps.any fun d => hit S ws n d.1) = false := List.any_eq_false.mpr fun d hd => by simp [hit_away hc hw (hr d hd).1 (hr d hd).2]
  simp [Rc.mark, this]

end

/-! ## Evaluations that know the objects of the component -/

theorem Says.imp {C α : Type} {g g' : Nat → C → C → Prop} {val : Nat → C} {p : Prg C α} {c c' : C} {rs : Reads} {a : α} (h : Says g val p c rs a c') :
    (∀ q ∈ rs, ∀ x y, g q.2 x y → g' q.2 x y) → Says g' val p c rs a c' := by
  induction h with
  | ret a c => exact fun _ => .ret a c
  | get h0 hg _ ih => exact fun k => .get h0 (k _ List.mem_cons_self _ _ hg) (ih fun q hq => k q (List.mem_cons_of_mem _ hq))
  | look h0 hg _ ih => exact fun k => .look h0 (k _ List.mem_cons_self _ _ hg) (ih fun q hq => k q (List.mem_cons_of_mem _ hq))
  | world _ ih => exact fun k => .world (ih k)
  | put _ ih => exact fun k => .put (ih k)

theorem calm_from {C α : Type} {K : Vals C} {B : C} {c0 : C} (h0 : K.later B c0) : ∀ {p : Prg C α} {c : C}, Calm K.toWorlds c0 c p →
    Calm { K.toWorlds with good := fun c => K.good c ∧ K.later B c } c0 c p
  | .ret _, _, h => ⟨h.1, h.2, K.later_trans h0 h.1⟩
  | .get _ _, _, h => ⟨h.1, h.2.1, fun v c' k => calm_from h0 (h.2.2 v c' ⟨k.1, k.2.1.1, k.2.2⟩)⟩
  | .peek _ _, _, h => ⟨fun e => calm_from h0 (h.1 e), fun e => ⟨(h.2 e).1, fun v c' k => calm_from h0 ((h.2 e).2 v c' ⟨k.1, k.2.1.1, k.2.2⟩)⟩⟩
  | .set _ _ _, _, h => ⟨h.1, h.2.1, ⟨h.2.2.1, K.later_trans h0 h.2.2.2.1⟩, h.2.2.2.1, calm_from h0 h.2.2.2.2⟩

/-- **The values, for a component whose objects are those of the memory `B`** (`B` after its script, for example): a memory is good only if all objects of `B` are there
    and are as they were. So every theorem about any `Vals` holds for it. It is needed because `Means K` alone also allows an evaluation from a memory without the objects that
    the expression names: for `{o[a]}` it also has the value `undefined` (`weak` and `strong` in `Pkg00Front33Examples.lean`). -/
def _root_.SvelteReactivity.Pkg00Front30.Vals.from {C : Type} (K : Vals C) (B : C) : Vals C :=
  { K with
    good := fun c => K.good c ∧ K.later B c
    der_calm := fun h hp => calm_from h.2 (K.der_calm h.1 hp)
    eval_calm := fun e h => calm_from h.2 (K.eval_calm e h.1)
    text_calm := fun v h => calm_from h.2 (K.text_calm v h.1)
    attr_calm := fun v h => calm_from h.2 (K.attr_calm v h.1)
    items_calm := fun v h => calm_from h.2 (K.items_calm v h.1) }

/-- A meaning with the objects of the component is a meaning. -/
theorem Right.weaken {C : Type} {K : Vals C} {B : C} {S : Sto C} {s : Nat} (h : Right (K.from B) S s) : Right K S s := by
  induction h with
  | src h => exact .src h
  | der hp h1 h2 h3 h4 h5 _ ih => exact .der hp (Says.imp h1 fun _ _ _ _ k => ⟨k.1, k.2.1.1, k.2.2⟩) h2 h3.1 h4 h5 ih

theorem Means.weaken {C α : Type} {K : Vals C} {B : C} {S : Sto C} {p : Prg C α} {a : α} (h : Means (K.from B) S p a) : Means K S p a := by
  obtain ⟨σ, c0, c1, rs, h1, h2, h3, h4⟩ := h
  exact ⟨σ, c0, c1, rs, Says.imp h1 fun _ _ _ _ k => ⟨k.1, k.2.1.1, k.2.2⟩, h2.1, h3, fun s hs => ⟨(h4 s hs).1, (h4 s hs).2.weaken⟩⟩

/-! ## `Two` from a run and the store after it -/

/-- A value that the program can reach: it starts with `vs`, and reads the signals `R` that hold the values `σ`, the target of a proxy, and the properties of an
    object. `F` is the memory at the end of the evaluation. -/
inductive Can (F : HH) (σ : Nat → SV Prim) (R : Nat → Prop) (vs : List XV) : XV → Prop
  | start {v : XV} : v ∈ vs → Can F σ R vs v
  | src {s : Nat} {v : XV} : R (src s) → s < F.nsrc → M.resolve F s (σ (src s)) = .js v → Can F σ R vs v
  | der {a : Nat} {x : XV} : R (derS a) → Gives (σ (derS a)) x → Can F σ R vs x
  | prx {i : Nat} {r : PR Prim} : Can F σ R vs (.prx i) → F.prx[i]? = some r → Can F σ R vs r.target
  | ho {a : Nat} {arr : Bool} {ps : List (PKey × XV)} {n : Nat} {q : PKey × XV} : Can F σ R vs (.ho a) → F.objs[a]? = some (.ord arr ps n) → q ∈ ps → Can F σ R vs q.2
  | ext {a : Nat} {arr : Bool} {ps : List (PKey × XV)} {n : Nat} {q : PKey × XV} : Can F σ R vs (.ext a) → F.objs[a]? = some (.ord arr ps n) → q ∈ ps → Can F σ R vs q.2

/-- The conditions for an evaluation from `H` to `F` with the values `σ`, and the memory `G` and the values `τ` of now. `keys` and `objs` are what a program can
    break by a change of an object that is no state proxy (state.raw.mutation-not-reactive); `fresh` and `born` are about the evaluation. -/
structure Kept (H F G : HH) (σ τ : Nat → SV Prim) (R : Nat → Prop) (vs : List XV) : Prop where
  keys : ∀ (i : Nat) (r : PR Prim) (k : PKey) (s : Nat), G.prx[i]? = some r → R (src r.version) → (k, s) ∈ r.sources.drop (match H.prx[i]? with | some r0 => r0.sources.length | none => 0) →
    (M.resolve G s (τ (src s)) = .missing ↔ tGop E0 G.objs r.target k = none)
  objs : ∀ a, (Can F σ R vs (.ho a) ∨ Can F σ R vs (.ext a)) → a < F.objs.length → Own H.objs.length F a = false ∧ G.objs[a]? = F.objs[a]?
  fresh : ∀ s, H.nsrc ≤ s → σ (src s) = .unset
  born : ∀ (i : Nat) (r : PR Prim), F.prx[i]? = some r → r.born = 0 ∨ r.born ≠ newRun H

/-- **`Two` for a run and the present state** (sec-isdirty): the memory only grew, and the signals that the evaluation read hold what they held. The other fields that
    speak about what the program can reach hold because `Can` is closed. -/
def twoOf (C : Cx) {H F G : HH} {σ τ : Nat → SV Prim} {R : Nat → Prop} {vs : List XV} (hl : Low F G) (hv : ∀ s, R s → τ s = σ s) (hk : Kept H F G σ τ R vs) : Two C where
  H := H
  F := F
  G := G
  v1 := σ
  v2 := τ
  K := Can F σ R vs
  R := R
  low := hl
  same := fun s hs hn => by
    rw [hv _ hs]
    unfold M.resolve
    split
    · exact hl.inits s hn
    · rfl
  sameD := fun a h => hv _ h
  keys := hk.keys
  objs := hk.objs
  srcK := fun _ _ h1 h2 h3 => .src h1 h2 h3
  derK := fun _ _ h1 h2 => .der h1 h2
  prxK := fun _ _ h1 h2 => .prx h1 h2
  objK := fun _ _ _ _ h1 h2 q hq => h1.elim (fun k => .ho k h2 hq) fun k => .ext k h2 hq
  fresh := hk.fresh
  born := hk.born

/-- What happens at a read: the deriveds that run in between leave no reference that leads nowhere (`Two.gr`, for the values `σ`). -/
def grF (C : Cx) (σ : Nat → SV Prim) (s : Nat) (c c' : SV Prim) : Prop :=
  (worlds C).At s c c' ∧ ∀ a h, s = derS a → c' = .mem h → Firm σ h ∧ ∀ x, Gives (σ s) x → Ex' h x

/-- An evaluation that reads no derived has no derived that runs in between. -/
theorem gr_src {C : Cx} {σ : Nat → SV Prim} {α : Type} {p : Prg (SV Prim) α} {c c' : SV Prim} {rs : Reads} {a : α} (h : Says (worlds C).At σ p c rs a c')
    (hs : ∀ q ∈ rs, ∃ s, q.2 = src s) : Says (grF C σ) σ p c rs a c' :=
  Says.imp h fun q hq x y hg => ⟨hg, fun a h e => by obtain ⟨s, h1⟩ := hs q hq; rw [h1] at e; simp only [src, derS] at e; omega⟩

/-! ## The record of an effect -/

/-- **What an effect with the program `p` holds, and what it takes for a new evaluation to give the same.** `p` begins with the values `vs`. The run went from the
    memory `H` to `F`. All reads made a dependency (no `untrack`). -/
structure Ran {α : Type} (C : Cx) (S : Sto (SV Prim)) (p : Prg (SV Prim) α) (r : Rc α) (vs : List XV) (σ : Nat → SV Prim) (H F : HH) (rs : Reads) : Prop where
  says : Says (grF C σ) σ p (.mem H) rs r.val (.mem F)
  reads : rs.tracked = r.deps.map (·.1)
  deps : ∀ q ∈ rs, q.1 = true
  neat : Neat H
  firm : Firm σ H
  vals : ∀ v ∈ vs, Ex' H v
  grow : (worlds C).grow (.mem F) S.world
  vers : ∀ d ∈ r.deps, d.1 ≠ 0 ∧ d.2 ≤ S.ver d.1 ∧ (S.ver d.1 = d.2 → σ d.1 = S.val d.1)
  kept : ∀ G, S.world = .mem G → Kept H F G σ S.val (fun s => s ∈ r.deps.map (·.1)) vs

variable {C : Cx} {α : Type}

/-- **MarkReactions keeps it** (sec-markreactions), when what happened to the store broke no condition of `Kept`. -/
theorem ran_mark {hH : HostOk C} {S S' : Sto (SV Prim)} {ws : List Nat} {p : Prg (SV Prim) α} {r : Rc α} {vs : List XV} {σ : Nat → SV Prim} {H F : HH} {rs : Reads} (n : Nat)
    (h : Ran C S p r vs σ H F rs) (g : Grow (jsVals C hH) S S') (hk : ∀ G, S'.world = .mem G → Kept H F G σ S'.val (fun s => s ∈ r.deps.map (·.1)) vs) :
    Ran C S' p (r.mark n S ws) vs σ H F rs := by
  refine { h with grow := (worlds C).grow_trans h.grow g.world, vers := fun d hd => ?_, kept := hk }
  obtain ⟨a, b, c⟩ := h.vers d hd
  have := g.ver d.1
  exact ⟨a, by omega, fun e => by rw [g.val _ a (by omega)]; exact c (by omega)⟩

/-- The two evaluations of a record that nothing marked. -/
theorem ran_two {S : Sto (SV Prim)} {p : Prg (SV Prim) α} {r : Rc α} {vs : List XV} {σ : Nat → SV Prim} {H F : HH} {rs : Reads} (h : Ran C S p r vs σ H F rs)
    (hd : ∀ d ∈ r.deps, S.ver d.1 = d.2) : ∃ T : Two C, T.H = H ∧ T.F = F ∧ S.world = .mem T.G ∧ T.v2 = S.val ∧ Start T vs ∧
      Says T.gr T.v1 p (.mem T.H) rs r.val (.mem T.F) ∧ ∀ q ∈ rs, T.R q.2 := by
  obtain ⟨G, hG, hl⟩ := h.grow F rfl
  have hv : ∀ s, s ∈ r.deps.map (·.1) → S.val s = σ s := fun s hs => by
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hs
    exact ((h.vers d hm).2.2 (hd d hm)).symm
  refine ⟨twoOf C hl hv (h.kept G hG), rfl, rfl, hG, rfl, ⟨h.neat, h.firm, fun v hv => ⟨.start hv, h.vals v hv⟩⟩, h.says, fun q hq => ?_⟩
  show q.2 ∈ r.deps.map (·.1)
  rw [← h.reads]
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, h.deps q hq⟩, rfl⟩

/-- **An expression of the template or of a prop**: an effect that is clean holds what an evaluation would give now (reactivity.inv.no-lost-updates, sec-isdirty). The
    new evaluation reads the same signals; its result is the same, but objects that it makes itself are new ones (`OutR`). -/
theorem ran_expr (hH : HostOk C) (hS : HostSame C) {S : Sto (SV Prim)} {e : Ex} {ρ : Scope} {r : Rc (Except (Option XV) XV)} {σ : Nat → SV Prim} {H F : HH} {rs : Reads}
    (h : Ran C S (exprP C e ρ) r (ρ.map (·.2)) σ H F rs) (hd : ∀ d ∈ r.deps, S.ver d.1 = d.2) (hb : r.val ≠ .error none) :
    ∃ (T : Two C) (s : Pkg00Front30.St) (r' : Except (Option XV) XV) (rs' : Reads) (G' : SV Prim), OutR T (VR T) s r.val r' ∧ Says Still S.val (exprP C e ρ) S.world rs' r' G' ∧
      rs'.tracked = r.deps.map (·.1) := by
  obtain ⟨T, -, -, hG, hv, h0, h1, h2⟩ := ran_two h hd
  obtain ⟨s, r', rs', G', a, b, c⟩ := again_expr hH hS h0 h1 h2 hb
  exact ⟨T, s, r', rs', G', a, by rw [← hv, hG]; exact b, c.trans h.reads⟩

/-- **The text of an expression tag** (markup.expression-tag.stringify): the document shows the String that an evaluation would give now. -/
theorem ran_tag (hH : HostOk C) (hS : HostSame C) {S : Sto (SV Prim)} {e : Ex} {ρ : Scope} {r : Rc (Except (Option XV) String)} {σ : Nat → SV Prim} {H F : HH} {rs : Reads} {t : String}
    (h : Ran C S (tagP C e ρ) r (ρ.map (·.2)) σ H F rs) (hd : ∀ d ∈ r.deps, S.ver d.1 = d.2) (ht : r.val = .ok t) :
    ∃ (rs' : Reads) (G' : SV Prim), Says Still S.val (tagP C e ρ) S.world rs' (.ok t) G' ∧ rs'.tracked = r.deps.map (·.1) := by
  obtain ⟨T, -, -, hG, hv, h0, h1, h2⟩ := ran_two h hd
  obtain ⟨s, r', rs', G', a, b, c⟩ := again_tag hH hS h0 h1 h2 (by rw [ht]; exact fun e => by cases e)
  rw [ht] at a
  cases r' with
  | error e => exact a.elim
  | ok u => cases (show t = u from a); exact ⟨rs', G', by rw [← hv, hG]; exact b, c.trans h.reads⟩

/-- **The value of an attribute** (sec-attribute-runtime-client). -/
theorem ran_attr (hH : HostOk C) (hS : HostSame C) {S : Sto (SV Prim)} {v : XV} {r : Rc (Except (Option XV) (Option String))} {σ : Nat → SV Prim} {H F : HH} {rs : Reads} {t : Option String}
    (h : Ran C S (attrP C v) r [v] σ H F rs) (hd : ∀ d ∈ r.deps, S.ver d.1 = d.2) (ht : r.val = .ok t) :
    ∃ (rs' : Reads) (G' : SV Prim), Says Still S.val (attrP C v) S.world rs' (.ok t) G' ∧ rs'.tracked = r.deps.map (·.1) := by
  obtain ⟨T, -, -, hG, hv, h0, h1, h2⟩ := ran_two h hd
  obtain ⟨s, r', rs', G', a, b, c⟩ := again_attr hH hS h0 h1 h2 (by rw [ht]; exact fun e => by cases e)
  rw [ht] at a
  cases r' with
  | error e => exact a.elim
  | ok u => cases (show t = u from a); exact ⟨rs', G', by rw [← hv, hG]; exact b, c.trans h.reads⟩

/-! ## No reference leads nowhere -/

/-- **An evaluation leaves no reference that leads nowhere** (`Firm`), under the conditions of `Two`: for every program that does the same in two evaluations, so for
    every expression, tag, attribute and derived. So the next evaluation can start from its memory, and a derived that runs at a read meets `grF`. -/
theorem firm_end {C : Cx} (T : Two C) {α β : Type} {A : Pkg00Front30.St → α → α → Prop} {k : RK} {m : Cx → J α} {fin : Except Ab α → β} {vs : List XV} (h0 : Start T vs)
    (hm : TJ T A (st0 T k) (m T.C1) (m T.C2)) {rs : Reads} {b : β} (hs : Says T.gr T.v1 (inCell (beginRun k) (fun h => m (C.reads h)) fin) (.mem T.H) rs b (.mem T.F))
    (hr : ∀ q ∈ rs, T.R q.2) (hb : b ≠ fin (.error .ban)) : Firm T.v1 T.F := by
  rw [inCell_eq] at hs
  cases hs with
  | look h => exact absurd rfl h
  | world hs =>
    dsimp only at hs
    obtain ⟨rs1, rs2, r, c1, hs1, hs2, rfl⟩ := Says.bind hs
    have hk := see0 T h0 k
    have hl : Link T.H.objs.length (.mem T.H) (st0 T k).m := ⟨T.H, rfl, h0.neat, Nat.le_refl _, hk.low1⟩
    obtain ⟨u1, -⟩ := fi_says hs1 (hm.fine _ _ hk.neat hl)
    obtain ⟨hF, rfl, hok, -⟩ := cell_end hs2
    have hF : T.F = backTo T.H r.mem := SV.mem.inj hF
    have u2 : Rest T r.mem := by unfold Rest; rw [hF]; exact up_flags u1.2.1 rfl rfl rfl rfl
    obtain ⟨S, r2, -, a2, -, a4, -⟩ := hm.run _ (St.refl _) _ hk (u1.trans u2) _ rs1 r c1 hl hs1 (fun q hq => hr q (List.mem_append_left _ hq)) u2 (fun x h' e hx => by
      cases (show x = _ from hx); exact hb (hok _ _ e))
    have := a4.firm
    rw [a2] at this
    rw [hF]
    exact this.flags rfl rfl rfl rfl

/-- The memory after an expression of the template. -/
theorem ran_firm (hH : HostOk C) (hS : HostSame C) {S : Sto (SV Prim)} {e : Ex} {ρ : Scope} {r : Rc (Except (Option XV) XV)} {σ : Nat → SV Prim} {H F : HH} {rs : Reads}
    (h : Ran C S (exprP C e ρ) r (ρ.map (·.2)) σ H F rs) (hd : ∀ d ∈ r.deps, S.ver d.1 = d.2) (hb : r.val ≠ .error none) : Firm σ F := by
  obtain ⟨G, hG, hl⟩ := h.grow F rfl
  have hv : ∀ s, s ∈ r.deps.map (·.1) → S.val s = σ s := fun s hs => by
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hs
    exact ((h.vers d hm).2.2 (hd d hm)).symm
  have h0 : Start (twoOf C hl hv (h.kept G hG)) (ρ.map (·.2)) := ⟨h.neat, h.firm, fun v hv => ⟨.start hv, h.vals v hv⟩⟩
  exact firm_end (twoOf C hl hv (h.kept G hG)) (m := fun D => evalN D D.deep e ρ) (fin := outcome) h0 (evalN_twin hH hS C.deep _ e ρ ρ (start_scope h0 _)) h.says (fun q hq => by
    show q.2 ∈ r.deps.map (·.1)
    rw [← h.reads]
    exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, h.deps q hq⟩, rfl⟩) hb

end SvelteReactivity.Pkg00Front33Mean
