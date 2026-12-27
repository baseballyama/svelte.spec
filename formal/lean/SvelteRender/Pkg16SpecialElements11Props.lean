/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the properties of a boundary and its snippet blocks.

  * `own` removes the attributes `failed` and `pending` of the boundaries that have a snippet block of the same name as
    a direct child, and `drop` everything about `pending`. `lower_own`, `lower_drop`: what this does to the resolved
    template.
  * `mkT_lookup`, `srvT_lookup`: a property that names a snippet block renders its body.
-/
import SvelteRender.Pkg16SpecialElements11Pending

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type}

/-- Whether a node is a snippet block with this name. -/
def Tm.isSnip (n : String) : Tm V X → Bool
  | .snip m _ => m == n
  | _ => false

mutual
/-- The template without the attributes `failed` and `pending` that a snippet block of the boundary overrides. -/
def own : Tm V X → Tm V X
  | .lit s => .lit s
  | .err => .err
  | .text e => .text e
  | .wait => .wait
  | .elem t on cs => .elem t on (ownL cs)
  | .ife e a b => .ife e (ownL a) (ownL b)
  | .comp ds cs => .comp ds (ownL cs)
  | .snip n cs => .snip n (ownL cs)
  | .bnd as o cs =>
    .bnd ⟨as.onerror, if cs.any (Tm.isSnip "failed") then none else as.failed,
      if cs.any (Tm.isSnip "pending") then none else as.pending⟩ (ownL o) (ownL cs)
def ownL : List (Tm V X) → List (Tm V X)
  | [] => []
  | t :: ts => own t :: ownL ts
end

mutual
/-- The template whose boundaries have no `pending` property: neither the attribute nor the snippet block. -/
def drop : Tm V X → Tm V X
  | .lit s => .lit s
  | .err => .err
  | .text e => .text e
  | .wait => .wait
  | .elem t on cs => .elem t on (dropL cs)
  | .ife e a b => .ife e (dropL a) (dropL b)
  | .comp ds cs => .comp ds (dropL cs)
  | .snip n cs => .snip n (dropL cs)
  | .bnd as o cs => .bnd ⟨as.onerror, as.failed, none⟩ (dropL o) ((dropL cs).filter fun t => !t.isSnip "pending")
def dropL : List (Tm V X) → List (Tm V X)
  | [] => []
  | t :: ts => drop t :: dropL ts
end

theorem lowerL_map (ts : List (Tm V X)) : lowerL ts = ts.map lower := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [lowerL, List.map_cons, ih]

theorem nopL_map (cs : List (Cm V X)) : nopL cs = cs.map nop := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [nopL, List.map_cons, ih]

theorem isSnip_lower (n : String) (t : Tm V X) : (lower t).isSnip n = t.isSnip n := by
  cases t <;> simp only [lower, Cm.isSnip, Tm.isSnip]

theorem isSnip_nop (n : String) (c : Cm V X) : (nop c).isSnip n = c.isSnip n := by
  cases c <;> simp only [nop, Cm.isSnip]

theorem any_lower (n : String) (ts : List (Tm V X)) : (lowerL ts).any (Cm.isSnip n) = ts.any (Tm.isSnip n) := by
  rw [lowerL_map, List.any_map]
  congr 1
  funext t
  exact isSnip_lower n t

mutual
/-- The overridden attributes make no difference to the resolved template. -/
theorem lower_own : ∀ t : Tm V X, lower (own t) = lower t
  | .lit _ | .err | .text _ | .wait => rfl
  | .elem _ _ cs => by simp only [own, lower, lowerL_own cs]
  | .ife _ a b => by simp only [own, lower, lowerL_own a, lowerL_own b]
  | .comp _ cs => by simp only [own, lower, lowerL_own cs]
  | .snip _ cs => by simp only [own, lower, lowerL_own cs]
  | .bnd as o cs => by
    simp only [own, lower, lowerL_own o, lowerL_own cs, use, tbl, any_lower]
    cases cs.any (Tm.isSnip "failed") <;> cases cs.any (Tm.isSnip "pending") <;> rfl
theorem lowerL_own : ∀ ts : List (Tm V X), lowerL (ownL ts) = lowerL ts
  | [] => rfl
  | t :: ts => by simp only [ownL, lowerL, lower_own t, lowerL_own ts]
end

theorem use_filter {n : String} (hn : n ≠ "pending") (a : Option (Env V → PV)) (cs : List (Cm V X)) :
    use n a ((cs.map nop).filter fun c => !c.isSnip "pending") = use n a cs := by
  have : ((cs.map nop).filter fun c => !c.isSnip "pending").any (Cm.isSnip n) = cs.any (Cm.isSnip n) := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.filter_cons, isSnip_nop, List.any_cons]
      split
      · simp only [List.any_cons, isSnip_nop, ih]
      · rename_i h
        have : c.isSnip n = false := by
          cases c <;> simp_all [Cm.isSnip]
          exact fun h => hn h.symm
        rw [this, Bool.false_or, ih]
  simp only [use, this]

theorem snips_filter {n : String} (hn : n ≠ "pending") (cs : List (Cm V X)) :
    ((cs.map nop).filter fun c => !c.isSnip "pending").filter (Cm.isSnip n) = (cs.filter (Cm.isSnip n)).map nop := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases hp : c.isSnip "pending"
    · cases hc : c.isSnip n <;> simp [isSnip_nop, hp, hc, ih]
    · have : c.isSnip n = false := by
        cases c <;> simp_all [Cm.isSnip]
        exact fun h => hn h.symm
      simp [isSnip_nop, hp, this, ih]

theorem content_filter (cs : List (Cm V X)) :
    content ((cs.map nop).filter fun c => !c.isSnip "pending") = (content cs).map nop := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [content, List.map_cons, List.filter_cons, isSnip_nop] at ih ⊢
    cases hp : c.isSnip "pending" <;> cases hc : c.isSnip "failed" <;>
      simp only [hp, hc, List.filter_cons, isSnip_nop, Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
        ite_false, List.map_cons, ih]

theorem lowerL_filter (ts : List (Tm V X)) :
    lowerL (ts.filter fun t => !t.isSnip "pending") = (lowerL ts).filter fun c => !c.isSnip "pending" := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons, lowerL, isSnip_lower]
    split <;> simp only [lowerL, ih]

mutual
/-- The template without `pending` properties resolves to the resolved template without them (`nop`). -/
theorem lower_drop : ∀ t : Tm V X, lower (drop t) = nop (lower t)
  | .lit _ | .err | .text _ | .wait => rfl
  | .elem _ _ cs => by simp only [drop, lower, nop, lowerL_drop cs]
  | .ife _ a b => by simp only [drop, lower, nop, lowerL_drop a, lowerL_drop b]
  | .comp _ cs => by simp only [drop, lower, nop, lowerL_drop cs]
  | .snip _ cs => by simp only [drop, lower, nop, lowerL_drop cs]
  | .bnd as o cs => by
    have hp : ((lowerL cs).map nop |>.filter fun c => !c.isSnip "pending").any (Cm.isSnip "pending") = false := by
      simp [List.any_filter]
    have hf : ((lowerL cs).map nop |>.filter fun c => !c.isSnip "pending").any (Cm.isSnip "failed") = (lowerL cs).any (Cm.isSnip "failed") := by
      have := congrArg List.isEmpty (snips_filter (n := "failed") (by decide) (lowerL cs))
      rw [Bool.eq_iff_iff]
      simp [List.any_filter, isSnip_nop]
      constructor
      · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, h1, h3⟩
      · rintro ⟨c, h1, h2⟩
        refine ⟨c, h1, ?_, h2⟩
        cases c <;> simp_all [Cm.isSnip]
    simp only [drop, lower, nop, lowerL_filter, lowerL_drop o, lowerL_drop cs, nopL_map, content_filter, use_filter (n := "failed") (by decide)]
    congr 1
    · simp only [tbl, hf, snips_filter (n := "failed") (by decide)]
      split
      · rfl
      · split <;> rfl
    · simp only [use, hp]; rfl
    · simp only [tbl, hp]; rfl
theorem lowerL_drop : ∀ ts : List (Tm V X), lowerL (dropL ts) = nopL (lowerL ts)
  | [] => rfl
  | t :: ts => by simp only [dropL, lowerL, nopL, lower_drop t, lowerL_drop ts]
end

/-! ## The snippet that a property names -/

theorem lookup_filter (n : String) (cs : List (Cm V X)) : lookup n (cs.filter (Cm.isSnip n)) = lookup n cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | snip m b =>
      by_cases h : m = n <;> simp [Cm.isSnip, lookup, h, ih]
    | _ => simp [Cm.isSnip, lookup, ih]

/-- The first snippet block with the name is the one that is looked up. -/
theorem lookup_child {n : String} {pre post : List (Tm V X)} {body : List (Tm V X)} (h : ∀ t ∈ pre, t.isSnip n = false) :
    lookup n (lowerL (pre ++ .snip n body :: post)) = lowerL body := by
  induction pre with
  | nil => simp [lowerL, lower, lookup]
  | cons t pre ih =>
    have h1 := h t (List.mem_cons_self ..)
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    cases t with
    | snip m b =>
      have hm : ¬ m = n := by simpa [Tm.isSnip] using h1
      simp only [List.cons_append, lowerL, lower, lookup, hm, ite_false, h2]
    | _ => simp only [List.cons_append, lowerL, lower, lookup, h2]

/-- A snippet block that is a direct child gives the property and its snippet, whatever the attribute is. -/
theorem use_child {n : String} {pre post : List (Tm V X)} {body : List (Tm V X)} (h : ∀ t ∈ pre, t.isSnip n = false)
    (a : Option (Env V → PV)) (o : List (Cm V X)) :
    use n a (lowerL (pre ++ .snip n body :: post)) = (fun _ => .fn n) ∧
      lookup n (tbl n a o (lowerL (pre ++ .snip n body :: post))) = lowerL body := by
  have h1 : (lowerL (pre ++ .snip n body :: post)).any (Cm.isSnip n) = true := by
    rw [any_lower]; simp [Tm.isSnip]
  simp only [use, tbl, h1, ite_true, lookup_filter, lookup_child h, and_self]

/-- The snippet blocks `failed` and `pending` are no part of the content. -/
theorem content_child {n : String} (hn : n = "failed" ∨ n = "pending") (pre post body : List (Tm V X)) :
    content (lowerL (pre ++ .snip n body :: post)) = content (lowerL (pre ++ post)) := by
  simp only [lowerL_map, content, List.map_append, List.map_cons, List.filter_append, List.filter_cons]
  congr 1
  rcases hn with rfl | rfl <;> simp [lower, Cm.isSnip]

variable [Vals V] (cfg : Cfg V X) (env : Env V)

/-- To instantiate the snippet with a name is to instantiate its body. -/
theorem mkT_lookup (n : String) (cs : List (Cm V X)) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s : St V X) :
    mkT cfg env n cs ds S ev s = mkL cfg env (lookup n cs) ds S ev s := by
  induction cs with
  | nil => simp only [mkT, lookup, mkL]
  | cons c cs ih =>
    cases c with
    | snip m b => simp only [mkT, lookup]; split <;> first | rfl | exact ih
    | _ => simp only [mkT, lookup, ih]

/-- To render the snippet with a name on the server is to render its body. -/
theorem srvT_lookup (sv : V → String) (sx : X → String) (tf : Option (X → X)) (n : String) (cs : List (Cm V X))
    (ds : List (Except X V)) (ev : Option X) :
    srvT cfg env sv sx tf n cs ds ev = srvL cfg env sv sx tf (lookup n cs) ds ev := by
  induction cs with
  | nil => simp only [srvT, lookup, srvL]
  | cons c cs ih =>
    cases c with
    | snip m b => simp only [srvT, lookup]; split <;> first | rfl | exact ih
    | _ => simp only [srvT, lookup, ih]

end SvelteRender.Pkg16SpecialElements11
