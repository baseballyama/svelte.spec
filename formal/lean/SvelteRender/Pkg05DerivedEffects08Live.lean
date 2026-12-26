/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: which effects run. The components that the
  template renders with given sources (`Shown`); their user effects that have not run run in the batch
  (effect.timing.mount), a `pre` effect with a changed dependency runs in the traversal (effect.pre.timing),
  and the effects of a component that is not rendered any more are destroyed (effect.class).
-/
import SvelteRender.Pkg05DerivedEffects08Order

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## The components that are rendered -/

mutual
/-- With the sources `S`, the template node at `L` renders the component `q` with the script `sc`, directly,
    in the branch that a condition selects, or in the template of another component. -/
def ShownN (S : Store) (q : Path) (sc : List Stmt) : Path → Tm → Prop
  | _, .text _ => False
  | L, .comp script body => (L = q ∧ script = sc) ∨ ShownL S q sc L 0 body
  | L, .ifb f a b => if sel S f then ShownL S q sc (arm L true) 0 a else ShownL S q sc (arm L false) 0 b

/-- `ShownN` of a fragment at `L` from position `i`. -/
def ShownL (S : Store) (q : Path) (sc : List Stmt) (L : Path) (i : Nat) : List Tm → Prop
  | [] => False
  | t :: ts => ShownN S q sc (L ++ [i]) t ∨ ShownL S q sc L (i + 1) ts
end

mutual
/-- The instances of an effect tree. -/
def instsN : Node → List Path
  | .inst p _ b _ => p :: instsL b
  | .block _ _ _ _ _ _ _ _ kids => instsL kids
  | _ => []

/-- `instsN` of each node. -/
def instsL : List Node → List Path
  | [] => []
  | n :: ns => instsN n ++ instsL ns
end

mutual
/-- The user effects of a tree that are in no other user effect. -/
def topsN : Node → List Node
  | .eff t false l fn ran mark deps kids => [.eff t false l fn ran mark deps kids]
  | .eff _ true _ _ _ _ _ kids => topsL kids
  | .root kids => topsL kids
  | .text .. => []
  | .inst _ a b c => topsL a ++ topsL b ++ topsL c
  | .block _ _ _ _ _ _ _ _ kids => topsL kids

/-- `topsN` of each node. -/
def topsL : List Node → List Node
  | [] => []
  | n :: ns => topsN n ++ topsL ns
end

theorem topsL_mem {n x : Node} : ∀ {ns : List Node}, n ∈ ns → x ∈ topsN n → x ∈ topsL ns
  | _ :: _, h, hx => by
    simp only [topsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (topsL_mem h hx)

mutual
theorem topsN_join : ∀ (n : Node), topsN (joinN n) = topsN n
  | .eff _ false _ _ _ _ _ _ | .eff _ true _ _ _ _ _ _ | .root _ | .text .. => rfl
  | .inst _ a b c => by simp only [joinN, topsN, topsL_join b]
  | .block _ _ _ _ _ _ _ _ kids => by simp only [joinN, topsN, topsL_join kids]

theorem topsL_join : ∀ (ns : List Node), topsL (joinL ns) = topsL ns
  | [] => rfl
  | n :: ns => by simp only [joinL, topsL, topsN_join n, topsL_join ns]
end

/-! ## The user effects run -/

mutual
/-- **A user effect that has not run, or that a change before the user effects made dirty, runs in the batch**
    (sec-runusereffects). -/
theorem userN_runs (S1 : Store) (d : List Nat) {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool}
    {deps : Deps} {kids : List Node} (hd : ran = false ∨ stale S1 deps = true) : ∀ (n : Node) (S : Store),
    .eff t false l fn ran mark deps kids ∈ topsN n → .user t l d ∈ (userN S1 d n S).2.1
  | .eff t' false l' fn' ran' mark' deps' kids', S, h => by
    simp only [topsN, List.mem_singleton, Node.eff.injEq, true_and] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    have : due S1 S ran mark deps = true := by
      rcases hd with h | h <;> simp [due, h]
    simp only [userN, this, ↓reduceIte, List.mem_append, List.mem_cons]
    exact .inr (.inl trivial)
  | .eff _ true _ _ _ _ _ kids', S, h => userL_runs S1 d hd kids' S h
  | .root kids', S, h => userL_runs S1 d hd kids' S h
  | .text .., _, h => by simp [topsN] at h
  | .inst _ a b c, S, h => by
    simp only [topsN, List.mem_append] at h
    simp only [userN, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (userL_runs S1 d hd a _ h))
    · exact .inl (.inr (userL_runs S1 d hd b _ h))
    · exact .inr (userL_runs S1 d hd c _ h)
  | .block _ _ _ _ _ _ _ _ kids', S, h => userL_runs S1 d hd kids' S h

theorem userL_runs (S1 : Store) (d : List Nat) {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool}
    {deps : Deps} {kids : List Node} (hd : ran = false ∨ stale S1 deps = true) : ∀ (ns : List Node) (S : Store),
    .eff t false l fn ran mark deps kids ∈ topsL ns → .user t l d ∈ (userL S1 d ns S).2.1
  | [], _, h => by simp [topsL] at h
  | n :: ns, S, h => by
    simp only [topsL, List.mem_append] at h
    simp only [userL, List.mem_append]
    exact h.imp (userN_runs S1 d hd n S) (userL_runs S1 d hd ns _)
end

/-- The deferred user effect `l` of the instance `q` is in the list and has not run. -/
def Waits (q : Path) (l : Nat) (fn : List Stmt) (ns : List Node) : Prop :=
  ∃ mark deps kids, .eff ⟨q, .late⟩ false l fn false mark deps kids ∈ ns

theorem Waits.imp {q : Path} {l : Nat} {fn : List Stmt} {a b : List Node} (h : Waits q l fn a)
    (k : ∀ x ∈ a, x ∈ b) : Waits q l fn b := by
  obtain ⟨m, d, s, h⟩ := h; exact ⟨m, d, s, k _ h⟩

mutual
/-- New content: every user effect that a script creates waits. -/
theorem instN_waits (S : Store) (p : Path) {q : Path} {sc : List Stmt} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff false l fn) sc) : ∀ (t : Tm) (L : Path), ShownN S q sc L t →
    Waits q l fn (topsN (instN S p L t).2)
  | .text _, _, h => h.elim
  | .comp script body, L, h => by
    simp only [instN, topsN]
    rcases h with ⟨rfl, rfl⟩ | h
    · obtain ⟨S', _, _, _, h3⟩ := execL_runs (cx := ⟨⟨L, .early⟩, true, false⟩) hr S
      refine ⟨false, [], [], List.mem_append_right _
        (topsL_mem (h3 _ (by simp only [execS, ↓reduceIte]; exact List.mem_singleton.mpr rfl)) ?_)⟩
      exact List.mem_singleton.mpr rfl
    · exact (instL_waits S L hr body L 0 h).imp fun _ hx =>
        List.mem_append_left _ (List.mem_append_right _ hx)
  | .ifb f a b, L, h => by
    simp only [ShownN] at h
    simp only [instN, topsN]
    split at h
    · rename_i hs; rw [ite_eq_left hs]; exact instL_waits S p hr a _ 0 h
    · rename_i hs; rw [ite_eq_right hs]; exact instL_waits S p hr b _ 0 h

theorem instL_waits (S : Store) (p : Path) {q : Path} {sc : List Stmt} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff false l fn) sc) : ∀ (ts : List Tm) (L : Path) (i : Nat), ShownL S q sc L i ts →
    Waits q l fn (topsL (instL S p L i ts).2)
  | [], _, _, h => h.elim
  | t :: ts, L, i, h => by
    simp only [instL, topsL]
    rcases h with h | h
    · exact (instN_waits S p hr t _ h).imp fun _ => List.mem_append_left _
    · exact (instL_waits S p hr ts L (i + 1) h).imp fun _ => List.mem_append_right _
end

/-- No user effect of the tree has run, as after `mount`. -/
def NotRun (n : Node) : Prop := ∀ t l fn mark deps kids, .eff t false l fn true mark deps kids ∉ topsN n

mutual
/-- After the traversal of a batch, a user effect that the script of a rendered component created waits, if
    no user effect of the tree has run (the first flush after `mount`), or if the component was not there
    before the batch (it is part of the content of a new branch). -/
theorem travN_waits (S : Store) (p : Path) {q : Path} {sc : List Stmt} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff false l fn) sc) : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n → ShownN S q sc L t →
    ((∀ t l fn mark deps kids, .eff t false l fn true mark deps kids ∉ topsN n) ∨ q ∉ instsN n) →
    Waits q l fn (topsN (travN S n).2)
  | .text _, _, _, _, h, _ => h.elim
  | .comp script body, L, .inst q' a b c, h, hs, hn => by
    simp only [travN, topsN]
    simp only [topsN, instsN, List.mem_append, List.mem_cons, not_or] at hn
    rcases hs with ⟨rfl, rfl⟩ | hs
    · rcases hn with hn | hn
      · obtain ⟨ran, m, d, k, hm⟩ := h.2.2.2.2.user l fn hr
        have hf : ran = false := by
          cases ran with
          | false => rfl
          | true => exact ((hn _ _ _ _ _ _).2 (topsL_mem hm (List.mem_singleton.mpr rfl))).elim
        subst hf
        have := travL_mem S hm
        simp only [travN] at this
        exact ⟨_, _, _, List.mem_append_right _ (topsL_mem this (List.mem_singleton.mpr rfl))⟩
      · exact (hn.1 h.1.symm).elim
    · exact (travL_waits S L hr body L 0 b h.2.2.1 hs
        (hn.imp (fun k t l fn m d s => (k t l fn m d s).1.2) (fun k => k.2))).imp fun _ hx =>
          List.mem_append_left _ (List.mem_append_right _ hx)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h, hs, hn => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [ShownN] at hs
    simp only [topsN, instsN] at hn
    simp only [travN]
    split
    · rename_i hc
      have ho : on = sel S f' := hc.elim (fun e => h7 e.symm) Eq.symm
      simp only [topsN]
      split at hs
      · rename_i o; exact travL_waits S p' hr a' _ 0 kids (h8 (ho.trans o)) hs hn
      · rename_i o; exact travL_waits S p' hr b' _ 0 kids (h9 (ho.trans (by simpa using o))) hs hn
    · simp only [topsN, instB]
      split at hs
      · rename_i o; rw [ite_eq_left o]; exact instL_waits S p' hr a' _ 0 hs
      · rename_i o; rw [ite_eq_right o]; exact instL_waits S p' hr b' _ 0 hs
  | .comp .., _, .eff .., h, _, _ | .comp .., _, .root _, h, _, _ | .comp .., _, .text .., h, _, _
  | .comp .., _, .block .., h, _, _ => h.elim
  | .ifb .., _, .eff .., h, _, _ | .ifb .., _, .root _, h, _, _ | .ifb .., _, .text .., h, _, _
  | .ifb .., _, .inst .., h, _, _ => h.elim

theorem travL_waits (S : Store) (p : Path) {q : Path} {sc : List Stmt} {l : Nat} {fn : List Stmt}
    (hr : Runs (.eff false l fn) sc) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → ShownL S q sc L i ts →
    ((∀ t l fn mark deps kids, .eff t false l fn true mark deps kids ∉ topsL ns) ∨ q ∉ instsL ns) →
    Waits q l fn (topsL (travL S ns).2)
  | [], _, _, _, _, h, _ => h.elim
  | t :: ts, L, i, n :: ns, h, hs, hn => by
    simp only [topsL, instsL, List.mem_append, not_or] at hn
    simp only [travL, topsL]
    rcases hs with hs | hs
    · exact (travN_waits S p hr t _ n h.1 hs
        (hn.imp (fun k t l fn m d s => (k t l fn m d s).1) (fun k => k.1))).imp fun _ => List.mem_append_left _
    · exact (travL_waits S p hr ts L (i + 1) ns h.2 hs
        (hn.imp (fun k t l fn m d s => (k t l fn m d s).2) (fun k => k.2))).imp fun _ => List.mem_append_right _
  | _ :: _, _, _, [], h, _, _ => h.elim
end

/-! ## `mount` runs no user effect -/

mutual
/-- The effects that code creates have not run, except the `pre` ones. -/
theorem execS_notRun (cx : Cx) : ∀ (s : Stmt) (S : Store),
    (∀ t l fn m d k, Node.eff t false l fn true m d k ∉ topsL (execS cx s S).kids) ∧
      (∀ t l fn m d k, Node.eff t false l fn true m d k ∉ topsL (execS cx s S).defs)
  | .say .., _ | .write .., _ => by simp [execS, topsL]
  | .eff true l fn, S => by
    simp only [execS, topsL, topsN, List.append_nil]
    exact ⟨(execL_notRun ⟨cx.t, false, false⟩ fn S).1, by simp⟩
  | .eff false l fn, S => by
    simp only [execS]; split <;> simp [topsL, topsN]
  | .root fn, S => by
    simp only [execS, topsL, topsN, List.append_nil]
    exact ⟨(execL_notRun ⟨cx.t, false, cx.w⟩ fn S).1, by simp⟩
  | .call fn, S => by simp only [execS]; exact execL_notRun cx fn S

theorem execL_notRun (cx : Cx) : ∀ (ss : List Stmt) (S : Store),
    (∀ t l fn m d k, Node.eff t false l fn true m d k ∉ topsL (execL cx ss S).kids) ∧
      (∀ t l fn m d k, Node.eff t false l fn true m d k ∉ topsL (execL cx ss S).defs)
  | [], _ => by simp [execL, topsL]
  | s :: ss, S => by
    have ap : ∀ (a b : List Node), topsL (a ++ b) = topsL a ++ topsL b := by
      intro a b; induction a with
      | nil => rfl
      | cons n a ih => simp only [List.cons_append, topsL, ih, List.append_assoc]
    have h1 := execS_notRun cx s S
    have h2 := execL_notRun cx ss (execS cx s S).S
    simp only [execL, ap, List.mem_append, not_or]
    exact ⟨fun t l fn m d k => ⟨h1.1 t l fn m d k, h2.1 t l fn m d k⟩,
      fun t l fn m d k => ⟨h1.2 t l fn m d k, h2.2 t l fn m d k⟩⟩
end

mutual
theorem instN_notRun (S : Store) (p : Path) : ∀ (t : Tm) (L : Path), NotRun (instN S p L t).2
  | .text _, _ => by simp [NotRun, instN, topsN]
  | .comp script body, L => by
    intro t l fn m d k
    have h := execL_notRun ⟨⟨L, .early⟩, true, false⟩ script S
    simp only [instN, topsN, List.mem_append, not_or]
    exact ⟨⟨h.1 _ _ _ _ _ _, instL_notRun S L body L 0 _ _ _ _ _ _⟩, h.2 _ _ _ _ _ _⟩
  | .ifb f a b, L => by
    intro t l fn m d k
    simp only [instN, topsN]
    split
    · exact instL_notRun S p a _ 0 _ _ _ _ _ _
    · exact instL_notRun S p b _ 0 _ _ _ _ _ _

theorem instL_notRun (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat),
    ∀ t l fn m d k, Node.eff t false l fn true m d k ∉ topsL (instL S p L i ts).2
  | [], _, _ => by simp [instL, topsL]
  | t :: ts, L, i => by
    intro t' l fn m d k
    simp only [instL, topsL, List.mem_append, not_or]
    exact ⟨instN_notRun S p t _ _ _ _ _ _ _, instL_notRun S p ts L (i + 1) _ _ _ _ _ _⟩
end

/-! ## A user effect that waits makes the flush process a batch -/

theorem dirtyL_mem {S : Store} {n : Node} : ∀ {ns : List Node}, n ∈ ns → dirtyN S n = true → dirtyL S ns = true
  | m :: ns, h, hd => by
    simp only [dirtyL, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hd
    · exact .inr (dirtyL_mem h hd)

mutual
theorem dirtyN_tops {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} (hd : ran = false ∨ stale S deps = true) : ∀ (n : Node),
    .eff t false l fn ran mark deps kids ∈ topsN n → dirtyN S n = true
  | .eff t' false l' fn' ran' mark' deps' kids', h => by
    simp only [topsN, List.mem_singleton, Node.eff.injEq, true_and] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rcases hd with h | h <;> simp [dirtyN, h]
  | .eff _ true _ _ _ _ _ kids', h => by simp [dirtyN, dirtyL_tops hd kids' h]
  | .root kids', h => dirtyL_tops hd kids' h
  | .text .., h => by simp [topsN] at h
  | .inst _ a b c, h => by
    simp only [topsN, List.mem_append] at h
    simp only [dirtyN, Bool.or_eq_true]
    exact h.imp (Or.imp (dirtyL_tops hd a) (dirtyL_tops hd b)) (dirtyL_tops hd c)
  | .block _ _ _ _ _ _ _ _ kids', h => by simp [dirtyN, dirtyL_tops hd kids' h]

theorem dirtyL_tops {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} (hd : ran = false ∨ stale S deps = true) : ∀ (ns : List Node),
    .eff t false l fn ran mark deps kids ∈ topsL ns → dirtyL S ns = true
  | [], h => by simp [topsL] at h
  | n :: ns, h => by
    simp only [topsL, List.mem_append] at h
    simp only [dirtyL, Bool.or_eq_true]
    exact h.imp (dirtyN_tops hd n) (dirtyL_tops hd ns)
end

/-! ## The `pre` effects run in the traversal -/

mutual
/-- The effects that are still in the tree when the traversal with the sources `S` arrives at them: a `pre`
    effect that runs destroys its children, and a block effect whose branch changes destroys the content of
    the old branch (sec-traverseeffecttree). -/
def metN (S : Store) : Node → List Node
  | .eff t true l fn ran mark deps kids =>
    .eff t true l fn ran mark deps kids :: if stale S deps then [] else metL S kids
  | .eff t false l fn ran mark deps kids => .eff t false l fn ran mark deps kids :: metL S kids
  | .root kids => metL S kids
  | .text .. => []
  | .inst _ a b c => metL S a ++ metL S b ++ metL S c
  | .block _ _ f _ _ v on _ kids => if S.ver (.flag f) = v ∨ sel S f = on then metL S kids else []

/-- `metN` of each node. -/
def metL (S : Store) : List Node → List Node
  | [] => []
  | n :: ns => metN S n ++ metL S ns
end

theorem metL_mem {S : Store} {n x : Node} : ∀ {ns : List Node}, n ∈ ns → x ∈ metN S n → x ∈ metL S ns
  | _ :: _, h, hx => by
    simp only [metL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (metL_mem h hx)

mutual
/-- **A `pre` effect with a changed dependency runs in the traversal** (sec-traverseeffecttree). -/
theorem travN_pre {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} (hd : stale S deps = true) : ∀ (n : Node),
    .eff t true l fn ran mark deps kids ∈ metN S n → .pre t l ∈ (travN S n).1 ∧ dirtyN S n = true
  | .eff t' true l' fn' ran' mark' deps' kids', h => by
    simp only [metN, List.mem_cons] at h
    rcases h with h | h
    · simp only [Node.eff.injEq, true_and] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp [travN, dirtyN, hd]
    · split at h
      · cases h
      · rename_i hs
        have := travL_pre hd kids' h
        simp only [travN, hs, Bool.false_eq_true, ↓reduceIte]
        exact ⟨this.1, by simp [dirtyN, this.2]⟩
  | .eff t' false l' fn' ran' mark' deps' kids', h => by
    simp only [metN, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · have := travL_pre hd kids' h
      exact ⟨this.1, by simp [dirtyN, this.2]⟩
  | .root kids', h => travL_pre hd kids' h
  | .text .., h => by simp [metN] at h
  | .inst _ a b c, h => by
    simp only [metN, List.mem_append] at h
    simp only [travN, dirtyN, List.mem_append, Bool.or_eq_true]
    rcases h with (h | h) | h
    · exact ⟨.inl (.inl (travL_pre hd a h).1), .inl (.inl (travL_pre hd a h).2)⟩
    · exact ⟨.inl (.inr (travL_pre hd b h).1), .inl (.inr (travL_pre hd b h).2)⟩
    · exact ⟨.inr (travL_pre hd c h).1, .inr (travL_pre hd c h).2⟩
  | .block _ _ _ _ _ _ _ _ kids', h => by
    simp only [metN] at h
    split at h
    · rename_i hc
      have := travL_pre hd kids' h
      simp only [travN, hc, ↓reduceIte]
      exact ⟨this.1, by simp [dirtyN, this.2]⟩
    · cases h

theorem travL_pre {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} (hd : stale S deps = true) : ∀ (ns : List Node),
    .eff t true l fn ran mark deps kids ∈ metL S ns → .pre t l ∈ (travL S ns).1 ∧ dirtyL S ns = true
  | [], h => by simp [metL] at h
  | n :: ns, h => by
    simp only [metL, List.mem_append] at h
    simp only [travL, dirtyL, List.mem_append, Bool.or_eq_true]
    rcases h with h | h
    · exact ⟨.inl (travN_pre hd n h).1, .inl (travN_pre hd n h).2⟩
    · exact ⟨.inr (travL_pre hd ns h).1, .inr (travL_pre hd ns h).2⟩
end

mutual
/-- The user effects in no other user effect that the traversal with the sources `S` leaves in the tree: no
    `pre` effect that contains them runs, and no block effect that contains them changes its branch. -/
def stayN (S : Store) : Node → List Node
  | .eff _ true _ _ _ _ deps kids => if stale S deps then [] else stayL S kids
  | .eff t false l fn ran mark deps kids => [.eff t false l fn ran mark deps kids]
  | .root kids => stayL S kids
  | .text .. => []
  | .inst _ a b c => stayL S a ++ stayL S b ++ stayL S c
  | .block _ _ f _ _ v on _ kids => if S.ver (.flag f) = v ∨ sel S f = on then stayL S kids else []

/-- `stayN` of each node. -/
def stayL (S : Store) : List Node → List Node
  | [] => []
  | n :: ns => stayN S n ++ stayL S ns
end

mutual
theorem travN_stay {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} : ∀ (n : Node), .eff t false l fn ran mark deps kids ∈ stayN S n →
    ∃ kids', .eff t false l fn ran mark deps kids' ∈ topsN (travN S n).2
  | .eff t' false l' fn' ran' mark' deps' kids', h => by
    simp only [stayN, List.mem_singleton, Node.eff.injEq, true_and] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  | .eff t' true l' fn' ran' mark' deps' kids', h => by
    simp only [stayN] at h
    split at h
    · cases h
    · rename_i hs
      simp only [travN, hs, Bool.false_eq_true, ↓reduceIte, topsN]
      exact travL_stay kids' h
  | .root kids', h => travL_stay kids' h
  | .text .., h => by simp [stayN] at h
  | .inst _ a b c, h => by
    simp only [stayN, List.mem_append] at h
    simp only [travN, topsN, List.mem_append]
    rcases h with (h | h) | h
    · obtain ⟨k, h⟩ := travL_stay a h; exact ⟨k, .inl (.inl h)⟩
    · obtain ⟨k, h⟩ := travL_stay b h; exact ⟨k, .inl (.inr h)⟩
    · obtain ⟨k, h⟩ := travL_stay c h; exact ⟨k, .inr h⟩
  | .block _ _ _ _ _ _ _ _ kids', h => by
    simp only [stayN] at h
    split at h
    · rename_i hc
      simp only [travN, hc, ↓reduceIte, topsN]
      exact travL_stay kids' h
    · cases h

theorem travL_stay {S : Store} {t : Tag} {l : Nat} {fn : List Stmt} {ran mark : Bool} {deps : Deps}
    {kids : List Node} : ∀ (ns : List Node), .eff t false l fn ran mark deps kids ∈ stayL S ns →
    ∃ kids', .eff t false l fn ran mark deps kids' ∈ topsL (travL S ns).2
  | [], h => by simp [stayL] at h
  | n :: ns, h => by
    simp only [stayL, List.mem_append] at h
    simp only [travL, topsL, List.mem_append]
    rcases h with h | h
    · obtain ⟨k, h⟩ := travN_stay n h; exact ⟨k, .inl h⟩
    · obtain ⟨k, h⟩ := travL_stay ns h; exact ⟨k, .inr h⟩
end

mutual
theorem stayN_tops {S : Store} {x : Node} : ∀ (n : Node), x ∈ stayN S n → x ∈ topsN n
  | .eff _ false _ _ _ _ _ _, h => h
  | .eff _ true _ _ _ _ _ kids, h => by
    simp only [stayN] at h; split at h
    · cases h
    · exact stayL_tops kids h
  | .root kids, h => stayL_tops kids h
  | .text .., h => h
  | .inst _ a b c, h => by
    simp only [stayN, List.mem_append] at h
    simp only [topsN, List.mem_append]
    exact h.imp (Or.imp (stayL_tops a) (stayL_tops b)) (stayL_tops c)
  | .block _ _ _ _ _ _ _ _ kids, h => by
    simp only [stayN] at h; split at h
    · exact stayL_tops kids h
    · cases h

theorem stayL_tops {S : Store} {x : Node} : ∀ (ns : List Node), x ∈ stayL S ns → x ∈ topsL ns
  | [], h => h
  | n :: ns, h => by
    simp only [stayL, List.mem_append] at h
    simp only [topsL, List.mem_append]
    exact h.imp (stayN_tops n) (stayL_tops ns)
end

/-! ## Destruction -/

mutual
/-- The effects of a tree that belong to it: an effect root is independent of its parent
    (effect.root.independent). -/
def ownN : Node → List Node
  | .eff t pre l fn ran mark deps kids => .eff t pre l fn ran mark deps kids :: ownL kids
  | .root _ => []
  | .text .. => []
  | .inst _ a b c => ownL a ++ ownL b ++ ownL c
  | .block _ _ _ _ _ _ _ _ kids => ownL kids

/-- `ownN` of each node. -/
def ownL : List Node → List Node
  | [] => []
  | n :: ns => ownN n ++ ownL ns
end

theorem ownL_mem {n x : Node} : ∀ {ns : List Node}, n ∈ ns → x ∈ ownN n → x ∈ ownL ns
  | _ :: _, h, hx => by
    simp only [ownL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (ownL_mem h hx)

mutual
/-- **The destruction of a tree destroys every effect in it** (sec-destroyeffect): the teardown of each one
    that has run is called. -/
theorem stopN_all {t : Tag} {pre : Bool} {l : Nat} {fn : List Stmt} {mark : Bool} {deps : Deps}
    {kids : List Node} : ∀ (n : Node), .eff t pre l fn true mark deps kids ∈ ownN n → .stop t l ∈ stopN n
  | .eff t' pre' l' fn' ran' mark' deps' kids', h => by
    simp only [ownN, List.mem_cons] at h
    simp only [stopN, List.mem_append]
    rcases h with h | h
    · simp only [Node.eff.injEq] at h
      obtain ⟨rfl, _, rfl, _, rfl, _⟩ := h
      exact .inr (by simp)
    · exact .inl (stopL_all kids' h)
  | .root _, h => by simp [ownN] at h
  | .text .., h => by simp [ownN] at h
  | .inst _ a b c, h => by
    simp only [ownN, List.mem_append] at h
    simp only [stopN, List.mem_append]
    exact h.imp (Or.imp (stopL_all a) (stopL_all b)) (stopL_all c)
  | .block _ _ _ _ _ _ _ _ kids', h => stopL_all kids' h

theorem stopL_all {t : Tag} {pre : Bool} {l : Nat} {fn : List Stmt} {mark : Bool} {deps : Deps}
    {kids : List Node} : ∀ (ns : List Node), .eff t pre l fn true mark deps kids ∈ ownL ns → .stop t l ∈ stopL ns
  | [], h => by simp [ownL] at h
  | n :: ns, h => by
    simp only [ownL, List.mem_append] at h
    simp only [stopL, List.mem_append]
    exact h.imp (stopN_all n) (stopL_all ns)
end

mutual
theorem effN_own {S : Store} {t : Tag} : ∀ (n : Node), EffN S t n →
    ∀ t' pre l fn ran mark deps kids, .eff t' pre l fn ran mark deps kids ∈ ownN n → t' = t
  | .eff _ _ _ _ _ _ _ kids', h, t', pre, l, fn, ran, mark, deps, kids, hx => by
    simp only [ownN, List.mem_cons] at hx
    rcases hx with hx | hx
    · simp only [Node.eff.injEq] at hx; exact hx.1.trans h.1
    · exact effL_own kids' h.2.2 _ _ _ _ _ _ _ _ hx
  | .root _, _, _, _, _, _, _, _, _, _, hx => by simp [ownN] at hx
  | .text .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .inst .., h, _, _, _, _, _, _, _, _, _ => h.elim
  | .block .., h, _, _, _, _, _, _, _, _, _ => h.elim

theorem effL_own {S : Store} {t : Tag} : ∀ (ns : List Node), EffL S t ns →
    ∀ t' pre l fn ran mark deps kids, .eff t' pre l fn ran mark deps kids ∈ ownL ns → t' = t
  | [], _, _, _, _, _, _, _, _, _, hx => by simp [ownL] at hx
  | n :: ns, h, _, _, _, _, _, _, _, _, hx => by
    simp only [ownL, List.mem_append] at hx
    exact hx.elim (effN_own n h.1 _ _ _ _ _ _ _ _) (effL_own ns h.2 _ _ _ _ _ _ _ _)
end

mutual
/-- **A component that is not rendered any more**: the traversal destroys the effects that belong to its
    instance (sec-updatebranchslot). -/
theorem travN_stops {S : Store} {p : Path} {q : Path} {z : Zone} {pre : Bool} {l : Nat} {fn : List Stmt}
    {mark : Bool} {deps : Deps} {kids : List Node} : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n →
    (∀ sc, ¬ ShownN S q sc L t) → .eff ⟨q, z⟩ pre l fn true mark deps kids ∈ ownN n →
    .stop ⟨q, z⟩ l ∈ (travN S n).1
  | .text _, _, .text .., _, _, hx => by simp [ownN] at hx
  | .comp script body, L, .inst q' a b c, h, hs, hx => by
    simp only [ShownN, not_or, not_and] at hs
    simp only [ownN, List.mem_append] at hx
    simp only [travN, List.mem_append]
    rcases hx with (hx | hx) | hx
    · have := effL_own a h.2.1 _ _ _ _ _ _ _ _ hx
      exact ((hs script).1 (congrArg Tag.p this).symm rfl).elim
    · exact .inl (.inr (travL_stops body L 0 b h.2.2.1 (fun sc => (hs sc).2) hx))
    · have := effL_own c h.2.2.2.1 _ _ _ _ _ _ _ _ hx
      exact ((hs script).1 (congrArg Tag.p this).symm rfl).elim
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids', h, hs, hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [ownN] at hx
    simp only [travN]
    split
    · rename_i hc
      have ho : on = sel S f' := hc.elim (fun e => h7 e.symm) Eq.symm
      cases on with
      | true =>
        exact travL_stops a' _ 0 kids' (h8 rfl) (fun sc => by have := hs sc; simpa [ShownN, ← ho] using this) hx
      | false =>
        exact travL_stops b' _ 0 kids' (h9 rfl) (fun sc => by have := hs sc; simpa [ShownN, ← ho] using this) hx
    · exact List.mem_append_right _ (stopL_all kids' hx)
  | .text _, _, .eff .., h, _, _ | .text _, _, .root _, h, _, _ | .text _, _, .inst .., h, _, _
  | .text _, _, .block .., h, _, _ => h.elim
  | .comp .., _, .eff .., h, _, _ | .comp .., _, .root _, h, _, _ | .comp .., _, .text .., h, _, _
  | .comp .., _, .block .., h, _, _ => h.elim
  | .ifb .., _, .eff .., h, _, _ | .ifb .., _, .root _, h, _, _ | .ifb .., _, .text .., h, _, _
  | .ifb .., _, .inst .., h, _, _ => h.elim

theorem travL_stops {S : Store} {p : Path} {q : Path} {z : Zone} {pre : Bool} {l : Nat} {fn : List Stmt}
    {mark : Bool} {deps : Deps} {kids : List Node} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → (∀ sc, ¬ ShownL S q sc L i ts) → .eff ⟨q, z⟩ pre l fn true mark deps kids ∈ ownL ns →
    .stop ⟨q, z⟩ l ∈ (travL S ns).1
  | [], _, _, [], _, _, hx => by simp [ownL] at hx
  | t :: ts, L, i, n :: ns, h, hs, hx => by
    simp only [ShownL, not_or] at hs
    simp only [ownL, List.mem_append] at hx
    simp only [travL, List.mem_append]
    exact hx.imp (travN_stops t _ n h.1 fun sc => (hs sc).1) (travL_stops ts L (i + 1) ns h.2 fun sc => (hs sc).2)
  | [], _, _, _ :: _, h, _, _ => h.elim
  | _ :: _, _, _, [], h, _, _ => h.elim
end

/-! ## Only rendered components run -/

mutual
/-- After the traversal, the instances of the tree are the components that the template renders. -/
theorem instN_insts (S : Store) (p : Path) {q : Path} : ∀ (t : Tm) (L : Path), q ∈ instsN (instN S p L t).2 →
    ∃ sc, ShownN S q sc L t
  | .text _, _, h => by simp [instN, instsN] at h
  | .comp script body, L, h => by
    simp only [instN, instsN, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨script, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨sc, k⟩ := instL_insts S L body L 0 h; exact ⟨sc, .inr k⟩
  | .ifb f a b, L, h => by
    simp only [instN, instsN] at h
    simp only [ShownN]
    split at h
    · rename_i o; simp only [o, ↓reduceIte]; exact instL_insts S p a _ 0 h
    · rename_i o; rw [Bool.not_eq_true] at o; simp only [o, Bool.false_eq_true, ↓reduceIte]; exact instL_insts S p b _ 0 h

theorem instL_insts (S : Store) (p : Path) {q : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat),
    q ∈ instsL (instL S p L i ts).2 → ∃ sc, ShownL S q sc L i ts
  | [], _, _, h => by simp [instL, instsL] at h
  | t :: ts, L, i, h => by
    simp only [instL, instsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨sc, k⟩ := instN_insts S p t _ h; exact ⟨sc, .inl k⟩
    · obtain ⟨sc, k⟩ := instL_insts S p ts L (i + 1) h; exact ⟨sc, .inr k⟩
end

mutual
theorem travN_insts (S : Store) (p : Path) {q : Path} : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n →
    q ∈ instsN (joinN (travN S n).2) → ∃ sc, ShownN S q sc L t
  | .text _, _, .text p' x deps v, _, h => by
    simp only [travN] at h; split at h <;> simp [joinN, instsN] at h
  | .comp script body, L, .inst q' a b c, h, hx => by
    simp only [travN, joinN, instsN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨script, .inl ⟨h.1.symm, rfl⟩⟩
    · obtain ⟨sc, k⟩ := travL_insts S L body L 0 b h.2.2.1 hx; exact ⟨sc, .inr k⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids', h, hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [ShownN]
    simp only [travN] at hx
    split at hx
    · rename_i hc
      have ho : on = sel S f' := hc.elim (fun e => h7 e.symm) Eq.symm
      simp only [joinN, instsN] at hx
      split
      · rename_i o; exact travL_insts S p' a' _ 0 kids' (h8 (ho.trans o)) hx
      · rename_i o; exact travL_insts S p' b' _ 0 kids' (h9 (ho.trans (by simpa using o))) hx
    · simp only [joinN, instsN, instB, instsL_join] at hx
      split at hx
      · rename_i o; simp only [o, ↓reduceIte]; exact instL_insts S p' a' _ 0 hx
      · rename_i o; rw [Bool.not_eq_true] at o; simp only [o, Bool.false_eq_true, ↓reduceIte]; exact instL_insts S p' b' _ 0 hx
  | .text _, _, .eff .., h, _ | .text _, _, .root _, h, _ | .text _, _, .inst .., h, _
  | .text _, _, .block .., h, _ => h.elim
  | .comp .., _, .eff .., h, _ | .comp .., _, .root _, h, _ | .comp .., _, .text .., h, _
  | .comp .., _, .block .., h, _ => h.elim
  | .ifb .., _, .eff .., h, _ | .ifb .., _, .root _, h, _ | .ifb .., _, .text .., h, _
  | .ifb .., _, .inst .., h, _ => h.elim

theorem travL_insts (S : Store) (p : Path) {q : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → q ∈ instsL (joinL (travL S ns).2) → ∃ sc, ShownL S q sc L i ts
  | [], _, _, [], _, h => by simp [travL, joinL, instsL] at h
  | t :: ts, L, i, n :: ns, h, hx => by
    simp only [travL, joinL, instsL, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨sc, k⟩ := travN_insts S p t _ n h.1 hx; exact ⟨sc, .inl k⟩
    · obtain ⟨sc, k⟩ := travL_insts S p ts L (i + 1) ns h.2 hx; exact ⟨sc, .inr k⟩
  | [], _, _, _ :: _, h, _ => h.elim
  | _ :: _, _, _, [], h, _ => h.elim

theorem instsN_join : ∀ (n : Node), instsN (joinN n) = instsN n
  | .eff .. | .root _ | .text .. => rfl
  | .inst _ a b c => by simp only [joinN, instsN, instsL_join b]
  | .block _ _ _ _ _ _ _ _ kids => by simp only [joinN, instsN, instsL_join kids]

theorem instsL_join : ∀ (ns : List Node), instsL (joinL ns) = instsL ns
  | [] => rfl
  | n :: ns => by simp only [joinL, instsL, instsN_join n, instsL_join ns]
end

mutual
/-- The user effects that run belong to the instances of the tree. -/
theorem userN_insts {S0 : Store} (S1 : Store) (d : List Nat) {p : Path} {e : Ev} : ∀ (t : Tm) (L : Path)
    (n : Node) (S : Store), RepN S0 p L t n → e ∈ (userN S1 d n S).2.1 → e.tag.p ∈ instsN n
  | .text _, _, .text .., _, _, h => by simp [userN] at h
  | .comp _ body, L, .inst q a b c, S, h, he => by
    simp only [userN, List.mem_append] at he
    simp only [instsN, List.mem_cons]
    rcases he with (he | he) | he
    · exact .inl (by rw [userL_tag S1 d a _ h.2.1 e he]; exact h.1.symm)
    · exact .inr (userL_insts S1 d body L 0 b _ h.2.2.1 he)
    · exact .inl (by rw [userL_tag S1 d c _ h.2.2.2.1 e he]; exact h.1.symm)
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids', S, h, he => by
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    cases on with
    | true => exact userL_insts S1 d a _ 0 kids' S (h8 rfl) he
    | false => exact userL_insts S1 d b _ 0 kids' S (h9 rfl) he
  | .text _, _, .eff .., _, h, _ | .text _, _, .root _, _, h, _ | .text _, _, .inst .., _, h, _
  | .text _, _, .block .., _, h, _ => h.elim
  | .comp .., _, .eff .., _, h, _ | .comp .., _, .root _, _, h, _ | .comp .., _, .text .., _, h, _
  | .comp .., _, .block .., _, h, _ => h.elim
  | .ifb .., _, .eff .., _, h, _ | .ifb .., _, .root _, _, h, _ | .ifb .., _, .text .., _, h, _
  | .ifb .., _, .inst .., _, h, _ => h.elim

theorem userL_insts {S0 : Store} (S1 : Store) (d : List Nat) {p : Path} {e : Ev} : ∀ (ts : List Tm) (L : Path)
    (i : Nat) (ns : List Node) (S : Store), RepL S0 p L i ts ns → e ∈ (userL S1 d ns S).2.1 → e.tag.p ∈ instsL ns
  | [], _, _, [], _, _, h => by simp [userL] at h
  | t :: ts, L, i, n :: ns, S, h, he => by
    simp only [userL, List.mem_append] at he
    simp only [instsL, List.mem_append]
    exact he.imp (userN_insts S1 d t _ n S h.1) (userL_insts S1 d ts L (i + 1) ns _ h.2)
  | [], _, _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, _, [], _, h, _ => h.elim
end

end SvelteRender.Pkg05DerivedEffects08
