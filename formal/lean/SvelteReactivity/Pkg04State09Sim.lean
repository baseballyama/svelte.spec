/-
  Annex D.1, package 04-state-09: the mutating methods do to a state proxy what they do to an ordinary array (req state.array.methods).

  `run_sim`: every method of `Meth`, for all arguments and all contents, with a comparison that answers for the values of the proxy as for those of the array (`CmpOk`).

  Clause references: sec-state-proxy-arrays; ECMA-262 23.1.3.
-/
import SvelteReactivity.Pkg04State09Ops

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### Lists of related values -/

/-- Two lists have the same length and related entries. -/
def LR {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ LR R as bs
  | _, _ => False

namespace LR
variable {α β : Type} {R S : α → β → Prop}

theorem imp (hi : ∀ a b, R a b → S a b) : ∀ {l : List α} {l' : List β}, LR R l l' → LR S l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hi _ _ h.1, imp hi h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem length : ∀ {l : List α} {l' : List β}, LR R l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem append : ∀ {l : List α} {l' : List β} {m : List α} {m' : List β}, LR R l l' → LR R m m' → LR R (l ++ m) (l' ++ m')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem present : ∀ {l : List (Option α)} {l' : List (Option β)}, LR (OptR R) l l' → LR R (l.filterMap _root_.id) (l'.filterMap _root_.id)
  | [], [], _ => trivial
  | some _ :: _, some _ :: _, h => ⟨h.1, present h.2⟩
  | none :: l, none :: l', h => present (l := l) (l' := l') h.2
  | some _ :: _, none :: _, h => h.1.elim
  | none :: _, some _ :: _, h => h.1.elim
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem filter {p : α → Bool} {q : β → Bool} (hp : ∀ a b, R a b → p a = q b) : ∀ {l : List α} {l' : List β}, LR R l l' → LR R (l.filter p) (l'.filter q)
  | [], [], _ => trivial
  | a :: as, b :: bs, h => by
    simp only [List.filter_cons, hp a b h.1]
    cases q b with
    | true => exact ⟨h.1, filter hp h.2⟩
    | false => exact filter hp h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end LR

/-- The result of a method on the state proxy stands for that on the ordinary array. -/
def OutR (E : Env P) (h : H P) : Out (XJ P) → Out (XJ P) → Prop
  | .val u, .val v => Img E.O h u v
  | .num n, .num m => n = m
  | .list l, .list l' => LR (OptR (Img E.O h)) l l'
  | .self, .self => True
  | _, _ => False

/-- The two calls are of the same method, and the arguments of the first stand for those of the second. -/
def MethR (E : Env P) (h : H P) : Meth (XJ P) → Meth (XJ P) → Prop
  | .push l, .push l' => LR (Img E.O h) l l'
  | .pop, .pop => True
  | .shift, .shift => True
  | .unshift l, .unshift l' => LR (Img E.O h) l l'
  | .splice s d l, .splice s' d' l' => s = s' ∧ d = d' ∧ LR (Img E.O h) l l'
  | .sort, .sort => True
  | .reverse, .reverse => True
  | .fill v s f, .fill v' s' f' => Img E.O h v v' ∧ s = s' ∧ f = f'
  | .copyWithin t s f, .copyWithin t' s' f' => t = t' ∧ s = s' ∧ f = f'
  | _, _ => False

theorem LR.refl_img (O : POracle P) (h : H P) : ∀ l : List (XJ P), LR (Img O h) l l
  | [] => trivial
  | v :: l => ⟨.refl O h v, refl_img O h l⟩

theorem MethR.refl (h : H P) (f : Meth (XJ P)) : MethR E h f f := by
  cases f <;> simp [MethR, LR.refl_img, Img.refl]

/-- The comparison of `sort` answers for the values of the state proxy as `le` does for those of the ordinary array; it may read state. -/
def CmpOk (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (cmp : XJ P → XJ P → M P Bool) (le : XJ P → XJ P → Bool) : Prop :=
  ∀ h a b a' b', Img E.O h a a' → Img E.O h b b' → Sim E eq i h EqR (cmp a b) ((valOps le).le a' b')

section sim
variable {i : Nat} {h0 : H P} (hB : Base E eq) {o : XJ P} (ho : proxyOf E o = some i) {le : XJ P → XJ P → Bool} {cmp : XJ P → XJ P → M P Bool}

theorem each_sim {f : Nat → M P Unit} {g : Nat → OM (XJ P) Unit} (hf : ∀ n, Sim E eq i h0 EqR (f n) (g n)) : ∀ ns, Sim E eq i h0 EqR (each f ns) (each g ns)
  | [] => .pure (fun _ _ => rfl)
  | n :: ns => .bind (hf n) (fun _ _ _ hl _ => (each_sim hf ns).later hl)

include hB ho

theorem move_sim (fr to : Nat) : Sim E eq i h0 EqR (move (proxyOps E o cmp) fr to) (move (valOps le) fr to) := by
  refine .bind (has_sim hB ho le cmp fr) (fun h1 a b hl hab => ?_)
  cases hab
  cases a with
  | true => exact .bind (get_sim hB ho le cmp fr) (fun h2 u w hl2 hu => set_sim hB ho le cmp to hu)
  | false => exact del_sim hB ho le cmp to

theorem setAll_sim : ∀ {h0 : H P} (s : Nat) {l l' : List (XJ P)}, LR (Img E.O h0) l l' → Sim E eq i h0 EqR (setAll (proxyOps E o cmp) s l) (setAll (valOps le) s l')
  | _, _, [], [], _ => .pure (fun _ _ => rfl)
  | _, s, _ :: _, _ :: _, h => .bind (set_sim hB ho le cmp s h.1) (fun _ _ _ hl _ => setAll_sim (s + 1) (h.2.imp (fun _ _ h => h.later hl)))
  | _, _, [], _ :: _, h => h.elim
  | _, _, _ :: _, [], h => h.elim

theorem gets_sim : ∀ {h0 : H P} (ks : List Nat), Sim E eq i h0 (fun h => LR (OptR (Img E.O h))) (gets (proxyOps E o cmp) ks) (gets (valOps le) ks)
  | _, [] => .pure (fun _ _ => trivial)
  | _, k :: ks => by
    refine .bind (has_sim hB ho le cmp k) (fun h1 a b hl hab => ?_)
    cases hab
    cases a with
    | true => exact .bind (get_sim hB ho le cmp k) (fun h2 u w hl2 hu => .bind (gets_sim ks) (fun h3 r r' hl3 hr => .pure (fun h4 hl4 =>
        ⟨(hu.later hl3).later hl4, hr.imp (fun _ _ h => h.imp (fun _ _ h => h.later hl4))⟩)))
    | false => exact .bind (gets_sim ks) (fun h3 r r' hl3 hr => .pure (fun h4 hl4 => ⟨trivial, hr.imp (fun _ _ h => h.imp (fun _ _ h => h.later hl4))⟩))

omit hB ho in
theorem insertM_sim (hC : CmpOk E eq i cmp le) : ∀ {h0 : H P} {x y : XJ P} {l l' : List (XJ P)}, Img E.O h0 x y → LR (Img E.O h0) l l' →
    Sim E eq i h0 (fun h => LR (Img E.O h)) (insertM (proxyOps E o cmp) x l) (insertM (valOps le) y l')
  | _, _, _, [], [], hx, _ => .pure (fun _ hl => ⟨hx.later hl, trivial⟩)
  | h0, x, y, a :: l, b :: l', hx, h => by
    refine .bind (hC h0 x a y b hx h.1) (fun h1 c d hl hcd => ?_)
    cases hcd
    cases c with
    | true => exact .pure (fun h2 hl2 => ⟨hx.later (hl.trans hl2), h.1.later (hl.trans hl2), h.2.imp (fun _ _ h => h.later (hl.trans hl2))⟩)
    | false => exact .bind (insertM_sim hC (hx.later hl) (h.2.imp (fun _ _ h => h.later hl))) (fun h2 r r' hl2 hr => .pure (fun h3 hl3 =>
        ⟨h.1.later ((hl.trans hl2).trans hl3), hr.imp (fun _ _ h => h.later hl3)⟩))
  | _, _, _, [], _ :: _, _, h => h.elim
  | _, _, _, _ :: _, [], _, h => h.elim

omit hB ho in
theorem sortM_sim (hC : CmpOk E eq i cmp le) : ∀ {h0 : H P} {l l' : List (XJ P)}, LR (Img E.O h0) l l' →
    Sim E eq i h0 (fun h => LR (Img E.O h)) (sortM (proxyOps E o cmp) l) (sortM (valOps le) l')
  | _, [], [], _ => .pure (fun _ _ => trivial)
  | _, _ :: _, _ :: _, h => .bind (sortM_sim hC h.2) (fun h1 r r' hl hr => insertM_sim hC (h.1.later hl) hr)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

/-- The conditional read of `reverse`, before the rest of the step. -/
theorem getIf_sim (b : Bool) (n : Nat) {S : H P → Unit → Unit → Prop} {f : XJ P → M P Unit} {g : XJ P → OM (XJ P) Unit} (hf : ∀ h1 u w, Later h0 h1 → ImgR E h1 u w → Sim E eq i h1 S (f u) (g w)) :
    Sim E eq i h0 S (if b then (proxyOps E o cmp).get n >>= f else pure (proxyOps E o cmp).undef >>= f) (if b then (valOps le).get n >>= g else pure (valOps le).undef >>= g) := by
  cases b with
  | true => exact .bind (get_sim hB ho le cmp n) hf
  | false => exact .bind (.pure (fun h _ => .refl _ h _)) hf

theorem revStep_sim (lo hi : Nat) : Sim E eq i h0 EqR (revStep (proxyOps E o cmp) lo hi) (revStep (valOps le) lo hi) := by
  refine .bind (has_sim hB ho le cmp lo) (fun h1 a b hl1 hab => ?_)
  cases hab
  refine getIf_sim hB ho a lo (fun h2 lv lv' hl2 hlv => ?_)
  refine .bind (has_sim hB ho le cmp hi) (fun h3 c d hl3 hcd => ?_)
  cases hcd
  refine getIf_sim hB ho c hi (fun h4 uv uv' hl4 huv => ?_)
  have hlv4 : ImgR E h4 lv lv' := (Img.later hl3 hlv).later hl4
  cases a <;> cases c
  · exact .pure (fun _ _ => rfl)
  · exact .bind (set_sim hB ho le cmp lo huv) (fun _ _ _ _ _ => del_sim hB ho le cmp hi)
  · exact .bind (del_sim hB ho le cmp lo) (fun _ _ _ hl _ => set_sim hB ho le cmp hi (hlv4.later hl))
  · exact .bind (set_sim hB ho le cmp lo huv) (fun _ _ _ hl _ => set_sim hB ho le cmp hi (hlv4.later hl))

theorem push_sim {l l' : List (XJ P)} (h : LR (Img E.O h0) l l') : Sim E eq i h0 (OutR E) (push (proxyOps E o cmp) l) (push (valOps le) l') := by
  unfold push
  rw [h.length]
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  exact .bind (setAll_sim hB ho n (h.imp (fun _ _ h => h.later hl1))) (fun _ _ _ _ _ => .bind (setLen_sim hB ho le cmp _) (fun _ _ _ _ _ => .pure (fun _ _ => rfl)))

theorem pop_sim : Sim E eq i h0 (OutR E) (pop (proxyOps E o cmp)) (pop (valOps le)) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  split
  · exact .bind (setLen_sim hB ho le cmp _) (fun _ _ _ _ _ => .pure (fun h _ => Img.refl _ h _))
  · exact .bind (get_sim hB ho le cmp _) (fun _ _ _ _ hu => .bind (del_sim hB ho le cmp _) (fun _ _ _ hl2 _ => .bind (setLen_sim hB ho le cmp _) (fun _ _ _ hl3 _ =>
      .pure (fun h hl4 => Img.later (hl2.trans (hl3.trans hl4)) hu))))

theorem shift_sim : Sim E eq i h0 (OutR E) (shift (proxyOps E o cmp)) (shift (valOps le)) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  split
  · exact .bind (setLen_sim hB ho le cmp _) (fun _ _ _ _ _ => .pure (fun h _ => Img.refl _ h _))
  · exact .bind (get_sim hB ho le cmp _) (fun _ _ _ _ hu => .bind (each_sim (fun k => move_sim hB ho _ _) _) (fun _ _ _ hl1 _ => .bind (del_sim hB ho le cmp _) (fun _ _ _ hl2 _ =>
      .bind (setLen_sim hB ho le cmp _) (fun _ _ _ hl3 _ => .pure (fun h hl4 => Img.later (hl1.trans (hl2.trans (hl3.trans hl4))) hu)))))

theorem unshift_sim {l l' : List (XJ P)} (h : LR (Img E.O h0) l l') : Sim E eq i h0 (OutR E) (unshift (proxyOps E o cmp) l) (unshift (valOps le) l') := by
  unfold unshift
  rw [h.length]
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  dsimp only
  split
  · exact .bind (setLen_sim hB ho le cmp _) (fun _ _ _ _ _ => .pure (fun _ _ => rfl))
  · exact .bind (each_sim (fun k => move_sim hB ho _ _) _) (fun _ _ _ hl2 _ => .bind (setAll_sim hB ho 0 (h.imp (fun _ _ h => h.later (hl1.trans hl2)))) (fun _ _ _ _ _ =>
      .bind (setLen_sim hB ho le cmp _) (fun _ _ _ _ _ => .pure (fun _ _ => rfl))))

theorem splice_sim (s d : Option Int) {l l' : List (XJ P)} (h : LR (Img E.O h0) l l') : Sim E eq i h0 (OutR E) (splice (proxyOps E o cmp) s d l) (splice (valOps le) s d l') := by
  unfold splice
  rw [h.length]
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  dsimp only
  refine .bind (gets_sim hB ho _) (fun h2 r r' hl2 hr => ?_)
  have rest : ∀ {h3}, Later h2 h3 → Sim E eq i h3 (OutR E) (do setAll (proxyOps E o cmp) (rel n (s.getD 0)) l; (proxyOps E o cmp).setLen (n - spliceCount s d n (rel n (s.getD 0)) + l'.length); pure (.list r))
      (do setAll (valOps le) (rel n (s.getD 0)) l'; (valOps le).setLen (n - spliceCount s d n (rel n (s.getD 0)) + l'.length); pure (.list r')) := by
    intro h3 hl3
    exact .bind (setAll_sim hB ho _ (h.imp (fun _ _ h => h.later (hl1.trans (hl2.trans hl3))))) (fun _ _ _ hl4 _ => .bind (setLen_sim hB ho le cmp _) (fun _ _ _ hl5 _ =>
      .pure (fun _ hl6 => hr.imp (fun _ _ h => h.imp (fun _ _ h => h.later (hl3.trans (hl4.trans (hl5.trans hl6))))))))
  split
  · exact .bind (each_sim (fun k => move_sim hB ho _ _) _) (fun _ _ _ hl3 _ => .bind (each_sim (fun k => del_sim hB ho le cmp k) _) (fun _ _ _ hl4 _ => rest (hl3.trans hl4)))
  · split
    · exact .bind (each_sim (fun k => move_sim hB ho _ _) _) (fun _ _ _ hl3 _ => rest hl3)
    · exact rest (.refl h2)

theorem sort_sim (hC : CmpOk E eq i cmp le) : Sim E eq i h0 (OutR E) (sort (proxyOps E o cmp)) (sort (valOps le)) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  refine .bind (gets_sim hB ho _) (fun h2 r r' hl2 hr => ?_)
  have hx := hr.present
  have hu : LR (Img E.O h2) ((r.filterMap id).filter isU) ((r'.filterMap id).filter isU) := hx.filter (fun _ _ h => h.isU)
  have hv : LR (Img E.O h2) ((r.filterMap id).filter (fun x => !isU x)) ((r'.filterMap id).filter (fun x => !isU x)) := hx.filter (fun _ _ h => by rw [h.isU])
  dsimp only
  rw [hx.length]
  refine .bind (sortM_sim hC hv) (fun h3 y y' hl3 hy => ?_)
  exact .bind (setAll_sim hB ho 0 (hy.append (hu.imp (fun _ _ h => h.later hl3)))) (fun _ _ _ _ _ => .bind (each_sim (fun k => del_sim hB ho le cmp k) _) (fun _ _ _ _ _ => .pure (fun _ _ => trivial)))

theorem reverse_sim : Sim E eq i h0 (OutR E) (reverse (proxyOps E o cmp)) (reverse (valOps le)) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  exact .bind (each_sim (fun k => revStep_sim hB ho _ _) _) (fun _ _ _ _ _ => .pure (fun _ _ => trivial))

theorem fill_sim {v v' : XJ P} (hv : Img E.O h0 v v') (s : Int) (f : Option Int) : Sim E eq i h0 (OutR E) (fill (proxyOps E o cmp) v s f) (fill (valOps le) v' s f) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  exact .bind (each_sim (fun k => set_sim hB ho le cmp _ (hv.later hl1)) _) (fun _ _ _ _ _ => .pure (fun _ _ => trivial))

theorem copyWithin_sim (t s : Int) (f : Option Int) : Sim E eq i h0 (OutR E) (copyWithin (proxyOps E o cmp) t s f) (copyWithin (valOps le) t s f) := by
  refine .bind (len_sim hB ho le cmp) (fun h1 n m hl1 hn => ?_)
  cases hn
  exact .bind (each_sim (fun k => move_sim hB ho _ _) _) (fun _ _ _ _ _ => .pure (fun _ _ => trivial))

/-- **The mutating methods** (req state.array.methods, sec-state-proxy-arrays): a call of `push`, `pop`, `shift`, `unshift`, `splice`, `sort`, `reverse`, `fill` or `copyWithin` on a state proxy that holds the
  contents of an ordinary array completes when the same call on that array does (that is, unless the length would reach 2³²), its result stands for the other one, and the state proxy then holds the contents
  that the call leaves in the ordinary array. -/
theorem run_sim (hC : CmpOk E eq i cmp le) {f g : Meth (XJ P)} (hf : MethR E h0 f g) : Sim E eq i h0 (OutR E) (f.run (proxyOps E o cmp)) (g.run (valOps le)) := by
  cases f <;> cases g <;> simp only [MethR] at hf <;> simp only [Meth.run]
  · exact push_sim hB ho hf
  · exact pop_sim hB ho
  · exact shift_sim hB ho
  · exact unshift_sim hB ho hf
  · obtain ⟨rfl, rfl, h⟩ := hf; exact splice_sim hB ho _ _ h
  · exact sort_sim hB ho hC
  · exact reverse_sim hB ho
  · obtain ⟨h, rfl, rfl⟩ := hf; exact fill_sim hB ho h _ _
  · obtain ⟨rfl, rfl, rfl⟩ := hf; exact copyWithin_sim hB ho _ _ _

end sim

/-- A comparison without effects whose answer is the same for a state proxy and its target. -/
theorem CmpOk.pure {i : Nat} {le : XJ P → XJ P → Bool} (hle : ∀ (h : H P) a b a' b', Img E.O h a a' → Img E.O h b b' → le a b = le a' b') : CmpOk E eq i (fun a b => M.pure (le a b)) le := by
  intro h a b a' b' ha hb
  exact Sim.pure (R := EqR) (fun _ _ => hle h a b a' b' ha hb)

end SvelteReactivity.Pkg04State09
