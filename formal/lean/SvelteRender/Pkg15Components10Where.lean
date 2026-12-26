/-
  Annex D.6 (SvelteRender), work package 15-components-10: the outros and intros of TransitionsOf, read from the templates.

  `mem_outrosOf` says which managers have an outro in terms of the tree of the machine, whose slots are marked as scoping or not. `Dir t ns b i d` says
  it in terms of the template: `d` is a directive of an element of the template `t`, or of the template of a component that `t` shows at any
  depth, the content `ns` shows that element as the instance `i`, and `b` says whether an `#if` block of these templates is around it.
  Component elements and dynamic component elements around it do not count.

  * `outros_page`: the outros of the content of the root, for `unmount`;
  * `outros_unit`: those of the content of the component that a dynamic component element shows;
  * `intros_page`: the intros of the content of the root, for `mount`.
-/
import SvelteRender.Pkg15Components10Intro

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness
open SvelteRender.Pkg13Transitions02 (Holds)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The content `ns` of the template `t` shows an element with the directive `d` as the instance `i`; `b`: an `#if` block encloses it. -/
inductive Dir : List CNode → List INode → Bool → Nat → UDir → Prop where
  | here {id dirs x as kT rT iid ms kids rest d} (h : d ∈ dirs) : Dir (.node id dirs x as kT :: rT) (.el iid ms kids :: rest) false iid d
  | elem {id dirs x as kT rT iid ms kids rest b i d} (h : Dir kT kids b i d) : Dir (.node id dirs x as kT :: rT) (.el iid ms kids :: rest) b i d
  | ifb {c kT rT sc us rest key g kids b i d} (hu : .mk key .on g kids ∈ us) (h : Dir kT kids b i d) :
      Dir (.ifb c kT :: rT) (.slot sc us :: rest) true i d
  | dyn {n v as cs t rT sc us rest k g iid ms kids b i d} (hu : .mk k .on g [.el iid ms kids] ∈ us) (ht : cs[k.headD 0]? = some t)
      (h : Dir t kids b i d) : Dir (.dyn n v as cs :: rT) (.slot sc us :: rest) b i d
  | next {c rT j rest b i d} (h : Dir rT rest b i d) : Dir (c :: rT) (j :: rest) b i d

/-- The content has a manager of the instance `i` for the directive `d`. -/
def Man (S : UState F) (ns : List INode) (b : Bool) (i : Nat) (d : UDir) : Prop :=
  ∃ m y, Holds ns b m ∧ S.mgr? m = some y ∧ y.el = i ∧ y.dir = d

theorem rec_mem {S : UState F} {b : Bool} {iid : Nat} {ms : List Nat} {r : InfoRec} {dirs : List UDir} (h : Rec S b iid ms r dirs) :
    (∀ m ∈ ms, ∀ y, S.mgr? m = some y → y.el = iid ∧ y.dir ∈ dirs) ∧ ∀ d ∈ dirs, ∃ m ∈ ms, ∃ y, S.mgr? m = some y ∧ y.el = iid ∧ y.dir = d := by
  have h := h.2
  constructor
  · intro m hm y hy
    have := List.mem_map_of_mem (f := fun m => (tags S)[m]?) hm
    rw [h, tag_of hy] at this
    obtain ⟨d, hd, e⟩ := List.mem_map.mp this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨e.1.symm, by rw [← e.2]; exact hd⟩
  · intro d hd
    have := List.mem_map_of_mem (f := fun d => some (iid, d)) hd
    rw [← h] at this
    obtain ⟨m, hm, e⟩ := List.mem_map.mp this
    cases hy : S.mgr? m with
    | none => rw [tag_of hy] at e; cases e
    | some y =>
      rw [tag_of hy] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨m, hm, y, hy, e.1, e.2⟩

mutual
theorem dir_man {S : UState F} {b : Bool} {i : Nat} {d : UDir} : ∀ (t : List CNode) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat),
    Cf (Rec S) e ps t ns → (Man S ns b i d ↔ Dir t ns b i d)
  | [], [], _, _, _ => ⟨fun ⟨_, _, h, _⟩ => (by cases h), fun h => by cases h⟩
  | [], _ :: _, _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .node _ _ _ _ _ :: _, .slot _ _ :: _, _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .ifb _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, [], _, _, h => by simp only [Cf] at h
  | .dyn _ _ _ _ :: _, .el _ _ _ :: _, _, _, h => by simp only [Cf] at h
  | .node id dirs x args kT :: rT, .el iid ms kids :: rest, e, ps, h => by
    simp only [Cf] at h
    have h1 := dir_man kT kids e _ h.2.1 (S := S) (b := b) (i := i) (d := d)
    have h2 := dir_man rT rest e ps h.2.2 (S := S) (b := b) (i := i) (d := d)
    constructor
    · rintro ⟨m, y, hh, hy, rfl, rfl⟩
      cases hh with
      | here hm =>
        obtain ⟨a, b⟩ := (rec_mem h.1).1 m hm y hy
        rw [a]; exact .here b
      | inside hh => exact .elem (h1.mp ⟨m, y, hh, hy, rfl, rfl⟩)
      | next hh => exact .next (h2.mp ⟨m, y, hh, hy, rfl, rfl⟩)
    · intro hd
      cases hd with
      | here hd => obtain ⟨m, hm, y, hy, a, b⟩ := (rec_mem h.1).2 d hd; exact ⟨m, y, .here hm, hy, a, b⟩
      | elem hd => obtain ⟨m, y, a, b⟩ := h1.mpr hd; exact ⟨m, y, .inside a, b⟩
      | next hd => obtain ⟨m, y, a, b⟩ := h2.mpr hd; exact ⟨m, y, .next a, b⟩
  | .ifb c kT :: rT, .slot sc us :: rest, e, ps, h => by
    simp only [Cf] at h
    have h2 := dir_man rT rest e ps h.2.2.2 (S := S) (b := b) (i := i) (d := d)
    obtain ⟨rfl, -, hu, -⟩ := h
    constructor
    · rintro ⟨m, y, hh, hy, rfl, rfl⟩
      cases hh with
      | @unit _ _ _ k g kids b' _ hm hh => exact .ifb hm ((dir_man kT kids _ ps (hu _ hm).2).mp ⟨m, y, hh, hy, rfl, rfl⟩)
      | next hh => exact .next (h2.mp ⟨m, y, hh, hy, rfl, rfl⟩)
    · intro hd
      cases hd with
      | @ifb _ _ _ _ _ _ key g kids b' _ _ hm hd =>
        obtain ⟨m, y, a, b⟩ := (dir_man kT kids _ ps (hu _ hm).2).mpr hd
        exact ⟨m, y, .unit (b := b') hm a, b⟩
      | next hd => obtain ⟨m, y, a, b⟩ := h2.mpr hd; exact ⟨m, y, .next a, b⟩
  | .dyn n v args cands :: rT, .slot sc us :: rest, e, ps, h => by
    simp only [Cf] at h
    have h2 := dir_man rT rest e ps h.2.2.2 (S := S) (b := b) (i := i) (d := d)
    obtain ⟨rfl, -, hu, -⟩ := h
    constructor
    · rintro ⟨m, y, hh, hy, rfl, rfl⟩
      generalize hb : b = b0 at hh
      cases hh with
      | @unit _ _ _ k g kids b' _ hm hh =>
        have eb : b' = b := by rw [hb]; simp
        subst eb
        obtain ⟨-, iid, ks, ek, -, c⟩ := hu _ hm
        have ek : kids = [.el iid [] ks] := ek
        subst ek
        cases hh with
        | here hm' => simp at hm'
        | next hh => cases hh
        | inside hh =>
          obtain ⟨t, ht, hd⟩ := (dirA_man cands _ ks _ _ c).mp ⟨m, y, hh, hy, rfl, rfl⟩
          rw [← hb]; exact .dyn hm ht hd
      | next hh => exact .next ((hb ▸ h2).mp ⟨m, y, hh, hy, rfl, rfl⟩)
    · intro hd
      cases hd with
      | @dyn _ _ _ _ t _ _ _ _ k g iid ms kids _ _ _ hm ht hd =>
        obtain ⟨-, iid', ks, ek, -, c⟩ := hu _ hm
        simp only [IUnit.kids, List.cons.injEq, INode.el.injEq, and_true] at ek
        obtain ⟨rfl, rfl, rfl⟩ := ek
        obtain ⟨m, y, a, b1⟩ := (dirA_man cands _ kids _ _ c).mpr ⟨t, ht, hd⟩
        have := Holds.unit (sc := false) (rest := rest) hm (.inside (ms := []) (iid := iid) (rest := []) a)
        rw [Bool.false_or] at this
        exact ⟨m, y, this, b1⟩
      | next hd => obtain ⟨m, y, a, b⟩ := h2.mpr hd; exact ⟨m, y, .next a, b⟩
theorem dirA_man {S : UState F} {b : Bool} {i : Nat} {d : UDir} : ∀ (cs : List (List CNode)) (j : Nat) (ns : List INode) (e : Option (Nat → Val)) (ps : List Nat),
    CfA (Rec S) e ps cs j ns → (Man S ns b i d ↔ ∃ t, cs[j]? = some t ∧ Dir t ns b i d)
  | [], _, _, _, _, h => by
    simp only [CfA] at h; subst h
    exact ⟨fun ⟨_, _, h, _⟩ => (by cases h), fun ⟨_, h, _⟩ => by simp at h⟩
  | c :: _, 0, ns, e, ps, h => by
    simp only [CfA] at h
    have := dir_man c ns e ps h (S := S) (b := b) (i := i) (d := d)
    simp [this]
  | _ :: cs, j + 1, ns, e, ps, h => by
    simp only [CfA] at h
    have := dirA_man cs j ns e ps h (S := S) (b := b) (i := i) (d := d)
    simpa using this
end

theorem outros_man (S : UState F) (ns : List INode) (q i : Nat) : (∃ m, ((i, some m, false, some q) : Sig) ∈ outrosOf S ns q) ↔
    ∃ b d, Man S ns b i d ∧ d.isOut = true ∧ (d.global = true ∨ b = false) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨m', b, y, a1, a2, a3, a4, e⟩ := (mem_outrosOf S ns q _).mp hm
    exact ⟨b, y.dir, ⟨m', y, a1, a2, (congrArg (·.1) e).symm, rfl⟩, a4, a3⟩
  · rintro ⟨b, d, ⟨m, y, a1, a2, rfl, rfl⟩, a4, a3⟩
    exact ⟨m, (mem_outrosOf S ns q _).mpr ⟨m, b, y, a1, a2, a3, a4, rfl⟩⟩

theorem intros_man (S : UState F) (ns : List INode) (i : Nat) : (∃ m, ((i, some m, true, none) : Sig) ∈ introsOf S ns) ↔
    ∃ b d, Man S ns b i d ∧ d.isIn = true ∧ (d.global = true ∨ b = false) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨m', b, y, a1, a2, a3, a4, e⟩ := (mem_introsOf S ns _).mp hm
    exact ⟨b, y.dir, ⟨m', y, a1, a2, (congrArg (·.1) e).symm, rfl⟩, a4, a3⟩
  · rintro ⟨b, d, ⟨m, y, a1, a2, rfl, rfl⟩, a4, a3⟩
    exact ⟨m, (mem_introsOf S ns _).mpr ⟨m, b, y, a1, a2, a3, a4, rfl⟩⟩

/-- The outros that `unmount` requests on a page (`unmount_outro`): the element `i` has one iff the content shows an element of the templates with a
    directive that has an outro and is global, or that no `#if` block encloses. -/
theorem outros_page (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (q i : Nat) :
    let p := run P init intro es
    (∃ m, ((i, some m, false, some q) : Sig) ∈ outrosOf p.S p.S.tree q) ↔
      ∃ b d, Dir P.tmpl p.S.tree b i d ∧ d.isOut = true ∧ (d.global = true ∨ b = false) := by
  dsimp only
  rw [outros_man]
  simp only [dir_man P.tmpl _ _ _ (run_ok P init intro es).fit.cf]

/-- The outros of a switch (`dynamic_switch`, `dynamic_resume`): the same for the content of the instance that a dynamic component element shows and the
    template of its component. An `#if` block around the element itself does not count. -/
theorem outros_unit (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) {n : Nat} {v : Ref} {args : List Ref}
    {cands : List (List CNode)} {gs qs us} {k : Val} {g : Option Nat} {iid : Nat} {ks : List INode}
    (ha : At n v args cands P.tmpl [] (run P init intro es).S.tree gs qs us) (hu : .mk k .on g [.el iid [] ks] ∈ us) (q i : Nat) :
    (∃ m, ((i, some m, false, some q) : Sig) ∈ outrosOf (run P init intro es).S [.el iid [] ks] q) ↔
      ∃ t b d, cands[k.headD 0]? = some t ∧ Dir t ks b i d ∧ d.isOut = true ∧ (d.global = true ∨ b = false) := by
  obtain ⟨-, h⟩ := at_cf ha (run_ok P init intro es).fit.cf
  obtain ⟨-, iid', ks', ek, -, c⟩ := h _ hu
  simp only [IUnit.kids, List.cons.injEq, INode.el.injEq, true_and, and_true] at ek
  obtain ⟨rfl, rfl⟩ := ek
  rw [outros_man]
  have e : ∀ b d, Man (run P init intro es).S [.el iid [] ks] b i d ↔ Man (run P init intro es).S ks b i d := by
    intro b d
    constructor
    · rintro ⟨m, y, hh, r⟩
      cases hh with
      | here hm => simp at hm
      | inside hh => exact ⟨m, y, hh, r⟩
      | next hh => cases hh
    · rintro ⟨m, y, hh, r⟩; exact ⟨m, y, .inside hh, r⟩
  simp only [e, dirA_man cands _ ks _ _ c]
  constructor
  · rintro ⟨b, d, ⟨t, h1, h2⟩, h3⟩; exact ⟨t, b, d, h1, h2, h3⟩
  · rintro ⟨t, b, d, h1, h2, h3⟩; exact ⟨b, d, ⟨t, h1, h2⟩, h3⟩

/-- The intros that `mount` requests (`mount_intro`). -/
theorem intros_page (P : Prog F) (init : List (Nat × Val)) (i : Nat) :
    let p := mounted P init true
    (∃ m, ((i, some m, true, none) : Sig) ∈ introsOf p.S p.S.tree) ↔
      ∃ b d, Dir P.tmpl p.S.tree b i d ∧ d.isIn = true ∧ (d.global = true ∨ b = false) := by
  have c : Cf (Rec (mounted P init true).S) (some (mounted P init true).S.var) [] P.tmpl (mounted P init true).S.tree := (run_ok P init true []).fit.cf
  dsimp only
  rw [intros_man]
  simp only [dir_man P.tmpl _ _ _ c]

end SvelteRender.Pkg15Components10
