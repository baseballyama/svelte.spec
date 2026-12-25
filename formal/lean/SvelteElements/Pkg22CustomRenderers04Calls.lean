/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the calls of a mount or an update, with
  their renderers.

  * `rc_calls`: `rcL` are the calls of `updL`, each with a renderer;
  * `made_rc`, `mount_rc`, `update_rc`: the nodes are created with the renderer that is current at their
    place: that of the innermost crossing around it, or the one of the mount;
  * `attr_rc`: so are the attribute calls on them.
-/
import SvelteElements.Pkg22CustomRenderers04Tree

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Rd place)
open SvelteElements.Pkg22CustomRenderers03

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

mutual
theorem rcT_calls : ∀ (t : T V Unit) (r : Rd) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    (rcT x r p o t len).map (·.2) = (updT x.base p o t len).calls
  | .text k _ s, r, p, o, len => by simp [rcT, List.map_map, Function.comp_def]
  | .comment k _ m d, r, p, o, len => by simp [rcT, List.map_map, Function.comp_def]
  | .elem k _ n as cs, r, p, o, len => by
    unfold rcT updT
    split
    · simp [List.map_map, Function.comp_def, rcL_calls cs]
    · simp [List.map_map, Function.comp_def, rcL_calls cs]
/-- **`rcL` are the calls of an update** (sec-custom-renderer-rendering): without the renderers they are those
    of `updL`. -/
theorem rcL_calls : ∀ (ts : List (T V Unit)) (r : Rd) (p : Nat) (av : List (T V Nat)) (len : Nat),
    (rcL x r p av ts len).map (·.2) = (updL x.base p av ts len).calls
  | [], r, p, av, len => by simp [rcL, updL, List.map_map, Function.comp_def]
  | t :: ts, r, p, av, len => by simp [rcL, updL, rcT_calls t, rcL_calls ts]
end

/-! ## Creations -/

/-- What a call creates, if it is not a marker, with the renderer. -/
def madeR (c : Rd × Call V) : Option (Rd × NewKind) := c.2.made.map (c.1, ·)

mutual
/-- The creations of a tree in content of the renderer `r`, each with the renderer that is current at the
    place of the node (`under`), in document order. -/
def ckT (r : Rd) : Tr V → List (Rd × NewKind)
  | .text s => [(r, .text s)]
  | .comment d => [(r, .comment d)]
  | .elem n _ cs => (r, .element n) :: ckL (under r n) cs
/-- `ckT` for a list. -/
def ckL (r : Rd) : List (Tr V) → List (Rd × NewKind)
  | [] => []
  | t :: ts => ckT r t ++ ckL r ts
end

mutual
/-- `newT` of package 03 with the renderers. -/
def nkT (b : Nat) (r : Rd) : T V Nat → List (Rd × NewKind)
  | .text _ y s => if b ≤ y then [(r, .text s)] else []
  | .comment _ y m d => if m || !decide (b ≤ y) then [] else [(r, .comment d)]
  | .elem _ y n _ cs => (if b ≤ y then [(r, .element n)] else []) ++ nkL b (under r n) cs
/-- `nkT` for a list. -/
def nkL (b : Nat) (r : Rd) : List (T V Nat) → List (Rd × NewKind)
  | [] => []
  | t :: ts => nkT b r t ++ nkL b r ts
end

theorem ckL_append (r : Rd) (a b : List (Tr V)) : ckL r (a ++ b) = ckL r a ++ ckL r b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [ckL, ih]

theorem fm_none (r : Rd) (cs : List (Call V)) (h : ∀ c ∈ cs, c.made = none) :
    (cs.map (r, ·)).filterMap madeR = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simp [madeR, h d hd]

theorem attr_made (y : Nat) (a : AOp V) : (AOp.call y a).made = none := by cases a <;> rfl

theorem fm_attr (r : Rd) (y : Nat) (os : List (AOp V)) :
    (os.map fun a => (r, AOp.call y a)).filterMap madeR = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  simp [madeR, attr_made]

mutual
theorem nkT_mono {b b' : Nat} (h : b ≤ b') : ∀ (t : T V Nat) (r : Rd), (∀ y ∈ posT t, y < b ∨ b' ≤ y) →
    nkT b r t = nkT b' r t
  | .text _ x s, r, hy => by
    have := hy x (by simp [posT])
    by_cases h1 : b ≤ x
    · simp [nkT, h1, show b' ≤ x by omega]
    · simp [nkT, h1, show ¬ b' ≤ x by omega]
  | .comment _ x m d, r, hy => by
    have := hy x (by simp [posT])
    by_cases h1 : b ≤ x
    · simp [nkT, h1, show b' ≤ x by omega]
    · simp [nkT, h1, show ¬ b' ≤ x by omega]
  | .elem _ x n as cs, r, hy => by
    have := hy x (by simp [posT])
    have hc := nkL_mono h cs (under r n) fun y h' => hy y (by simp [posT, h'])
    by_cases h1 : b ≤ x
    · simp [nkT, h1, show b' ≤ x by omega, hc]
    · simp [nkT, h1, show ¬ b' ≤ x by omega, hc]
theorem nkL_mono {b b' : Nat} (h : b ≤ b') : ∀ (ts : List (T V Nat)) (r : Rd), (∀ y ∈ posL ts, y < b ∨ b' ≤ y) →
    nkL b r ts = nkL b' r ts
  | [], _, _ => rfl
  | t :: ts, r, hy => by
    simp only [nkL]
    rw [nkT_mono h t r fun y h' => hy y (by simp [posL, h']), nkL_mono h ts r fun y h' => hy y (by simp [posL, h'])]
end

mutual
theorem made_rcT : ∀ (t : T V Unit) (r : Rd) (p : Nat) (o : Option (T V Nat)) (len : Nat),
    (posL (optL o)).Nodup → (∀ y ∈ posL (optL o), y < len) →
    (rcT x r p o t len).filterMap madeR = nkT len r (updT x.base p o t len).lay
  | .text k _ s, r, p, o, len, hnd, hlt => by
    unfold rcT updT; split
    · rename_i y s0
      have := hlt y (by simp [optL, posL, posT])
      by_cases h : s0 = s <;> simp [madeR, h, nkT, Call.made, show ¬ len ≤ y by omega]
    · simp [madeR, nkT, Call.made]
  | .comment k _ m d, r, p, o, len, hnd, hlt => by
    unfold rcT updT; split
    · rename_i y _ _
      have := hlt y (by simp [optL, posL, posT])
      simp [madeR, nkT, Call.made, show ¬ len ≤ y by omega]
    · cases m <;> simp [madeR, nkT, Call.made]
  | .elem k _ n as cs, r, p, o, len, hnd, hlt => by
    unfold rcT updT; split
    · rename_i y _ as0 cs0
      simp only [optL, posL, posT, List.append_nil, List.nodup_cons, List.mem_cons] at hnd hlt
      have hx := hlt y (.inl rfl)
      have hr := made_rcL cs (under r n) y cs0 len hnd.2 fun z hz => hlt z (.inr hz)
      simp only [List.filterMap_append, fm_attr, hr, nkT, show ¬ len ≤ y by omega, ite_false]
      simp [madeR, Call.made]
    · have hr := made_rcL cs (under r n) len [] (len + 1) (by simp [posL]) (by simp [posL])
      obtain ⟨_, _, hpos⟩ := updL_pos x.base cs len [] (len + 1) (by simp [posL]) (by simp [posL])
      have hm : nkL len (under r n) (updL x.base len [] cs (len + 1)).lay =
          nkL (len + 1) (under r n) (updL x.base len [] cs (len + 1)).lay :=
        nkL_mono (Nat.le_succ len) _ _ fun y hy => by
          rcases hpos y hy with h | h
          · simp [posL] at h
          · exact .inr h.1
      have hcons : ∀ (l : List (Rd × Call V)), ((r, Call.create false (.element n)) :: l).filterMap madeR =
          (r, .element n) :: l.filterMap madeR := fun l => rfl
      simp only [hcons, List.filterMap_append, fm_attr, hr, nkT, Nat.le_refl, ite_true, hm]
      simp [madeR, Call.made]
/-- **Each new node is created with the renderer of its place** (sec-custom-renderer-component-instantiation,
    renderer.attr.custom-properties): the creations of an update that are not markers are the nodes of
    the new tree that did not exist, in document order, each with the renderer that is current at its
    place. -/
theorem made_rcL : ∀ (ts : List (T V Unit)) (r : Rd) (p : Nat) (av : List (T V Nat)) (len : Nat),
    (posL av).Nodup → (∀ y ∈ posL av, y < len) →
    (rcL x r p av ts len).filterMap madeR = nkL len r (updL x.base p av ts len).lay
  | [], r, p, av, len, _, _ => by
    simp only [rcL, updL, nkL, List.filterMap_eq_nil_iff]
    intro c hc
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hc
    rfl
  | t :: ts, r, p, av, len, hnd, hlt => by
    have hp := pick_perm x.base t av
    have hnd' := hp.nodup_iff.mp hnd
    rw [List.nodup_append] at hnd'
    have hm := fun y => hp.mem_iff (a := y)
    have h1 := fun y hy => hlt y ((hm y).mpr (List.mem_append_left _ hy))
    have h2 := fun y hy => hlt y ((hm y).mpr (List.mem_append_right _ hy))
    obtain ⟨hge, _, _⟩ := updT_pos x.base t p (pick x.base t av).1 len hnd'.1 h1
    have h2' : ∀ y ∈ posL (pick x.base t av).2, y < (updT x.base p (pick x.base t av).1 t len).len :=
      fun y hy => Nat.lt_of_lt_of_le (h2 y hy) hge
    obtain ⟨_, _, hpos⟩ := updL_pos x.base ts p (pick x.base t av).2 _ hnd'.2.1 h2'
    simp only [rcL, updL, List.filterMap_append, nkL]
    rw [made_rcT t r p _ len hnd'.1 h1, made_rcL ts r p _ _ hnd'.2.1 h2']
    congr 1
    exact (nkL_mono hge _ _ fun y hy => by
      rcases hpos y hy with h | h
      · exact .inl (h2 y h)
      · exact .inr h.1).symm
end

mutual
theorem nkT_sub (b : Nat) : ∀ (t : T V Nat) (r : Rd), (nkT b r t).Sublist (ckL r (stripT t))
  | .text _ y s, r => by simp only [nkT, stripT, ckL, ckT]; split <;> simp
  | .comment _ y m d, r => by
    simp only [nkT, stripT]; cases m
    · by_cases h : b ≤ y <;> simp [h, ckL, ckT]
    · simp [ckL]
  | .elem _ y n as cs, r => by
    simp only [nkT, stripT, ckL, ckT, List.append_nil]; split
    · exact (nkL_sub b cs _).cons_cons _
    · exact (nkL_sub b cs _).cons _
theorem nkL_sub (b : Nat) : ∀ (ts : List (T V Nat)) (r : Rd), (nkL b r ts).Sublist (ckL r (stripL ts))
  | [], _ => List.Sublist.refl _
  | t :: ts, r => by simp only [nkL, stripL, ckL_append]; exact (nkT_sub b t r).append (nkL_sub b ts r)
end

mutual
theorem nkT_all (b : Nat) : ∀ (t : T V Nat) (r : Rd), (∀ y ∈ posT t, b ≤ y) → nkT b r t = ckL r (stripT t)
  | .text _ y s, r, h => by simp [nkT, stripT, ckL, ckT, h y (by simp [posT])]
  | .comment _ y m d, r, h => by cases m <;> simp [nkT, stripT, ckL, ckT, h y (by simp [posT])]
  | .elem _ y n as cs, r, h => by
    simp [nkT, stripT, ckL, ckT, h y (by simp [posT]), nkL_all b cs (under r n) fun z hz => h z (by simp [posT, hz])]
theorem nkL_all (b : Nat) : ∀ (ts : List (T V Nat)) (r : Rd), (∀ y ∈ posL ts, b ≤ y) → nkL b r ts = ckL r (stripL ts)
  | [], _, _ => rfl
  | t :: ts, r, h => by
    simp only [nkL, stripL, ckL_append]
    rw [nkT_all b t r fun y hy => h y (by simp [posL, hy]), nkL_all b ts r fun y hy => h y (by simp [posL, hy])]
end

/-- **The creations of a mount with their renderers** (renderer.attr.custom-properties,
    renderer.attr.custom-properties-dom-content): the nodes of the content of the component, once each and in
    document order, each with the renderer that is current at its place. -/
theorem mount_rc (ts : List (T V Unit)) (r : Rd) (p len : Nat) :
    (rcL x r p [] ts len).filterMap madeR = ckL r (stripL ts) := by
  rw [made_rcL x ts r p [] len (by simp [posL]) (by simp [posL]), nkL_all, ← stripL_erase, erase_updL]
  intro y hy
  rcases (updL_pos x.base ts p [] len (by simp [posL]) (by simp [posL])).2.2 y hy with h | h
  · simp [posL] at h
  · exact h.1

/-- **The creations of an update with their renderers**: a part of those of the new content. -/
theorem update_rc (ts : List (T V Unit)) (r : Rd) (p len : Nat) {lay : List (T V Nat)}
    (h1 : (posL lay).Nodup) (h2 : ∀ y ∈ posL lay, y < len) :
    ((rcL x r p lay ts len).filterMap madeR).Sublist (ckL r (stripL ts)) := by
  rw [made_rcL x ts r p lay len h1 h2]
  have := nkL_sub len (updL x.base p lay ts len).lay r
  rwa [← stripL_erase, erase_updL] at this

/-! ## Attribute calls -/

mutual
/-- The elements of a mounted tree in content of `r`, each with the renderer that is current at its place. -/
def rdsT (r : Rd) : T V Nat → List (Rd × El V)
  | .elem k y n as cs => (r, ⟨y, k, n, as⟩) :: rdsL (under r n) cs
  | _ => []
/-- `rdsT` for a list. -/
def rdsL (r : Rd) : List (T V Nat) → List (Rd × El V)
  | [] => []
  | t :: ts => rdsT r t ++ rdsL r ts
end

mutual
theorem rdsT_els : ∀ (t : T V Nat) (r : Rd), (rdsT r t).map (·.2) = elsT t
  | .text _ _ _, _ => rfl
  | .comment _ _ _ _, _ => rfl
  | .elem _ _ n as cs, r => by simp [rdsT, elsT, rdsL_els cs]
theorem rdsL_els : ∀ (ts : List (T V Nat)) (r : Rd), (rdsL r ts).map (·.2) = elsL ts
  | [], _ => rfl
  | t :: ts, r => by simp [rdsL, elsL, rdsT_els t, rdsL_els ts]
end

mutual
theorem attr_rcT : ∀ (t : T V Unit) (r : Rd) (p : Nat) (o : Option (T V Nat)) (len : Nat) (r' : Rd) (y : Nat) (a : AOp V),
    (r', AOp.call y a) ∈ rcT x r p o t len → ∃ e, (r', e) ∈ rdsT r (updT x.base p o t len).lay ∧ e.x = y
  | .text k _ s, r, p, o, len, r', y, a, h => by
    unfold rcT updT at h; split at h
    · rename_i z s0
      by_cases hs : s0 = s <;> cases a <;> simp [hs, AOp.call] at h
    · cases a <;> simp [AOp.call] at h
  | .comment k _ m d, r, p, o, len, r', y, a, h => by
    unfold rcT updT at h; split at h <;> cases a <;> simp [AOp.call] at h
  | .elem k _ n as cs, r, p, o, len, r', y, a, h => by
    have own : ∀ {z : Nat} {os : List (AOp V)}, (r', AOp.call y a) ∈ (os.map fun a => (r, AOp.call z a)) → r' = r ∧ z = y := by
      intro z os hm
      obtain ⟨b, _, he⟩ := List.mem_map.mp hm
      cases a <;> cases b <;> simp_all [AOp.call]
    unfold rcT at h; unfold updT; split at h
    · rename_i z _ as0 cs0
      simp only [List.mem_append, List.mem_singleton] at h
      simp only [rdsT, List.mem_cons]
      rcases h with h | h | h
      · obtain ⟨rfl, rfl⟩ := own h; exact ⟨_, .inl rfl, rfl⟩
      · obtain ⟨e, h1, h2⟩ := attr_rcL cs _ _ _ _ _ _ _ h; exact ⟨e, .inr h1, h2⟩
      · cases a <;> simp [AOp.call] at h
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
      simp only [rdsT, List.mem_cons]
      rcases h with h | h | h | h
      · cases a <;> simp [AOp.call] at h
      · obtain ⟨rfl, rfl⟩ := own h; exact ⟨_, .inl rfl, rfl⟩
      · obtain ⟨e, h1, h2⟩ := attr_rcL cs _ _ _ _ _ _ _ h; exact ⟨e, .inr h1, h2⟩
      · cases a <;> simp [AOp.call] at h
/-- **Attribute calls are made on the renderer of the place of the element** (renderer.attr.custom-properties):
    `setAttribute` and `removeAttribute` for the element `y` in a mount or an update. -/
theorem attr_rcL : ∀ (ts : List (T V Unit)) (r : Rd) (p : Nat) (av : List (T V Nat)) (len : Nat) (r' : Rd) (y : Nat)
    (a : AOp V), (r', AOp.call y a) ∈ rcL x r p av ts len → ∃ e, (r', e) ∈ rdsL r (updL x.base p av ts len).lay ∧ e.x = y
  | [], r, p, av, len, r', y, a, h => by cases a <;> simp [rcL, AOp.call] at h
  | t :: ts, r, p, av, len, r', y, a, h => by
    simp only [rcL, List.mem_append] at h
    simp only [updL, rdsL, List.mem_append]
    rcases h with h | h
    · obtain ⟨e, h1, h2⟩ := attr_rcT t _ _ _ _ _ _ _ h; exact ⟨e, .inl h1, h2⟩
    · obtain ⟨e, h1, h2⟩ := attr_rcL ts _ _ _ _ _ _ _ h; exact ⟨e, .inr h1, h2⟩
end

end SvelteElements.Pkg22CustomRenderers04
