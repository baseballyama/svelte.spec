/-
  Annex D.6 (SvelteRender), package 15-components-09: what holds of every page that events can reach (`Core`):
  the targets hold exactly the nodes of the roots, the heap has exactly one exports object for each instance,
  and `mount` returned that of the root instance; and that the change of the content of any roots keeps it.
-/
import SvelteRender.Pkg15Components09Lists

namespace SvelteRender.Pkg15Components09

open SvelteRender.Comp (Path)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made Reach User)

/-! ## The tree of a root -/

/-- The root is mounted, and does not play its outro. See sec-unmount. -/
def Playing (w : World) : Prop := ∃ sh f ns kids, w.roots = [.mk 0 sh false f ns kids]

theorem pass_playing {w : World} (h : Playing w) (m : Pkg15Components08.Mode) : Playing (w.pass m) := by
  obtain ⟨sh, f, ns, kids, h⟩ := h
  exact ⟨sh, f, ns, (Pkg15Components08.passEL m kids w.s).1, by
    simp [World.pass, h, Pkg15Components08.passR]⟩

theorem pass_nil {w : World} (h : w.roots = []) (m : Pkg15Components08.Mode) : (w.pass m).roots = [] := by
  simp [World.pass, h, Pkg15Components08.passR]

theorem runOne_playing {w : World} (h : Playing w) (u : User) : Playing (Pkg15Components08.runOne w u) := by
  unfold Pkg15Components08.runOne
  split
  · exact pass_playing (w := { w with s := Pkg15Components08.runUser u w.s }) h _
  · exact h

theorem runOne_nil {w : World} (h : w.roots = []) (u : User) : (Pkg15Components08.runOne w u).roots = [] := by
  unfold Pkg15Components08.runOne
  split
  · exact pass_nil (w := { w with s := Pkg15Components08.runUser u w.s }) h _
  · exact h

theorem runAll_playing : ∀ (us : List User) {w : World}, Playing w → Playing (us.foldl Pkg15Components08.runOne w)
  | [], _, h => h
  | u :: us, _, h => runAll_playing us (runOne_playing h u)

theorem runAll_nil : ∀ (us : List User) {w : World}, w.roots = [] → (us.foldl Pkg15Components08.runOne w).roots = []
  | [], _, h => h
  | u :: us, _, h => runAll_nil us (runOne_nil h u)

theorem round_playing {w : World} (h : Playing w) : Playing (Pkg15Components08.round w).1 := by
  unfold Pkg15Components08.round
  dsimp only
  split
  · exact pass_playing h _
  · exact runAll_playing _ (pass_playing h _)

theorem round_nil {w : World} (h : w.roots = []) : (Pkg15Components08.round w).1.roots = [] := by
  unfold Pkg15Components08.round
  dsimp only
  split
  · exact pass_nil h _
  · exact runAll_nil _ (pass_nil h _)

theorem flush_playing : ∀ (n : Nat) {w w' : World}, Playing w → Pkg15Components08.flush n w = some w' → Playing w'
  | 0, _, _, _, hf => by simp [Pkg15Components08.flush] at hf
  | n + 1, w, w', h, hf => by
    simp only [Pkg15Components08.flush] at hf
    split at hf
    · injection hf with hf; subst hf; exact round_playing h
    · exact flush_playing n (round_playing h) hf

theorem flush_nil : ∀ (n : Nat) {w w' : World}, w.roots = [] → Pkg15Components08.flush n w = some w' → w'.roots = []
  | 0, _, _, _, hf => by simp [Pkg15Components08.flush] at hf
  | n + 1, w, w', h, hf => by
    simp only [Pkg15Components08.flush] at hf
    split at hf
    · injection hf with hf; subst hf; exact round_nil h
    · exact flush_nil n (round_nil h) hf

theorem act_roots (w : World) (n : Nat) (ops : List Op) : (Pkg15Components08.act w n ops).roots = w.roots := by
  unfold Pkg15Components08.act
  split
  · split <;> rfl
  · rfl

theorem unmount_nil {w : World} (h : w.roots = []) (o : Bool) : (Pkg15Components08.unmount w 0 o).roots = [] := by
  simp [Pkg15Components08.unmount, h, Pkg15Components08.unmountR]

/-- `unmount` without `outro` of a mounted root destroys its tree at once. -/
theorem unmount_gone {w : World} (h : Playing w) : (Pkg15Components08.unmount w 0 false).roots = [] := by
  obtain ⟨sh, f, ns, kids, h⟩ := h
  simp [Pkg15Components08.unmount, h, Pkg15Components08.unmountR]

theorem mount_playing (ps : List Nat) (ss : List Stmt) (b : List Tmpl) : Playing (Pkg15Components08.mount {} ps ss b) :=
  ⟨_, _, _, _, rfl⟩

/-- The nodes that exist stay the same when the state changes. See sec-instantiatecomponent. -/
def Ext (w w' : World) : Prop := ∃ ms, w'.s.made = w.s.made ++ ms

/-- The state `w'` of a root can follow the state `w`. See sec-mount-functions. -/
structure Next (limit : Nat) (w w' : World) : Prop where
  reach : Reach limit w'
  ext : Ext w w'
  dead : w.roots = [] → w'.roots = []

theorem next_of {limit : Nat} {w w' : World} (h : Reach limit w) (ev : Pkg15Components08.Event)
    (hs : Pkg15Components08.stepW limit w ev = some w') (hd : w.roots = [] → w'.roots = []) : Next limit w w' :=
  ⟨.step ev h hs, (Pkg15Components08.step_spec (Pkg15Components08.reach_ok h) ev hs).2.made, hd⟩

theorem next_refl {limit : Nat} {w : World} (h : Reach limit w) : Next limit w w := ⟨h, ⟨[], by simp⟩, id⟩

theorem next_act {limit : Nat} {w : World} (h : Reach limit w) (n : Nat) (ops : List Op) :
    Next limit w (Pkg15Components08.act w n ops) :=
  next_of h (.act n ops) rfl fun hd => by rw [act_roots]; exact hd

theorem next_unmount {limit : Nat} {w : World} (h : Reach limit w) (o : Bool) :
    Next limit w (Pkg15Components08.unmount w 0 o) := next_of h (.unmount 0 o) rfl fun hd => unmount_nil hd o

theorem next_finish {limit : Nat} {w : World} (h : Reach limit w) : Next limit w (w.pass .finish) :=
  next_of h .finish rfl fun hd => pass_nil hd _

theorem next_flush {limit : Nat} {w w' : World} (h : Reach limit w) (hf : Pkg15Components08.flush limit w = some w') :
    Next limit w w' := next_of h .flush hf fun hd => flush_nil limit hd hf

theorem mount_reach (limit : Nat) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) :
    Reach limit (Pkg15Components08.mount {} ps ss b) := .step (.mount ps ss b) .refl rfl

/-! ## The objects of a root -/

theorem objOf_is {r : Root} {w : World} {n : Nat} {o : Obj} (h : objOf r w n = some o) (k m : Nat) :
    o.is k m = (r.key == k && n == m) := by
  unfold objOf at h
  cases hm : w.s.made[n]? with
  | none => simp [hm] at h
  | some x =>
    simp only [hm, Option.bind_some] at h
    split at h
    · injection h with h; subst h; rfl
    · cases h

theorem filter_range' (r : Root) (w : World) (k n : Nat) : ∀ (c b : Nat),
    ((List.range' b c).filterMap (objOf r w)).filter (Obj.is k n) =
      if r.key = k ∧ b ≤ n ∧ n < b + c then (objOf r w n).toList else []
  | 0, b => by rw [ite_eq_right (by omega)]; rfl
  | c + 1, b => by
    have ih := filter_range' r w k n c (b + 1)
    rw [List.range'_succ, List.filterMap_cons]
    cases ho : objOf r w b with
    | none =>
      simp only [ih]
      by_cases hb : b = n
      · subst hb; rw [ho]; simp
      · congr 1; apply propext; omega
    | some o =>
      simp only [List.filter_cons, objOf_is ho, ih]
      by_cases hb : b = n
      · subst hb
        by_cases hk : r.key = k
        · rw [ite_eq_left (by simp [hk]), ite_eq_right (by omega), ite_eq_left (by omega), ho]; rfl
        · rw [ite_eq_right (by simp [hk]), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by simp [hb])]
        congr 1; apply propext; omega

theorem objOf_none {r : Root} {w : World} {n : Nat} (h : w.s.made.length ≤ n) : objOf r w n = none := by
  simp [objOf, List.getElem?_eq_none h]

theorem objOf_ext {r : Root} {w w' : World} (h : Ext w w') {n : Nat} (hn : n < w.s.made.length) :
    objOf r w' n = objOf r w n := by
  obtain ⟨ms, h⟩ := h
  simp [objOf, h, List.getElem?_append_left hn]

theorem Ext.le {w w' : World} (h : Ext w w') : w.s.made.length ≤ w'.s.made.length := by
  obtain ⟨ms, h⟩ := h; rw [h]; simp

/-- The objects that a change of the state of `r` creates: those of its new instances. -/
theorem newObjs_filter (r : Root) (w' : World) (a k n : Nat) (ha : a ≤ w'.s.made.length) :
    (newObjs r a w').filter (Obj.is k n) = if r.key = k ∧ a ≤ n then (objOf r w' n).toList else [] := by
  unfold newObjs
  rw [filter_range']
  by_cases h : r.key = k ∧ a ≤ n
  · rw [ite_eq_left h]
    by_cases h2 : n < w'.s.made.length
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), objOf_none (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem filter_single {α : Type} {f : α → Bool} {a : α} : ∀ {l : List α}, l.filter f = [a] →
    ∃ i, l.findIdx? f = some i ∧ l[i]? = some a ∧ ∀ j b, l[j]? = some b → f b = true → j = i
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : f x with
    | true =>
      simp only [List.filter_cons, hx, ite_true, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      refine ⟨0, by simp [List.findIdx?_cons, hx], rfl, fun j b hb hf => ?_⟩
      cases j with
      | zero => rfl
      | succ j =>
        have : b ∈ xs.filter f := List.mem_filter.mpr ⟨List.mem_of_getElem? (by simpa using hb), hf⟩
        rw [h] at this; simp at this
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false] at h
      obtain ⟨i, h1, h2, h3⟩ := filter_single h
      refine ⟨i + 1, by simp [List.findIdx?_cons, hx, h1], by simpa using h2, fun j b hb hf => ?_⟩
      cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; rw [hx] at hf; cases hf
      | succ j => rw [h3 j b (by simpa using hb) hf]

theorem findIdx?_filter_nil {α : Type} {f : α → Bool} {l : List α} (h : l.filter f = []) : l.findIdx? f = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  have := List.filter_eq_nil_iff.mp h x hx
  simpa using this

/-! ## The invariant of a page -/

/-- What holds of every page (sec-mount-functions):
    * `reach`: the content of every root is one of package 15-components-08;
    * `mem`, `known`: the target of a root has exactly the nodes of the root (component.mount.target), no other
      target has one, and there is no node of another root;
    * `objs`, `made`: the heap has exactly one exports object for each instance, and none for anything else
      (component.instance.exports-object);
    * `rets`: a call of `mount` or `hydrate` returned the exports object of the root instance
      (component.mount.returns). -/
structure Core (limit : Nat) (p : Page) : Prop where
  reach : ∀ r ∈ p.roots, Reach limit r.w
  keys : (p.roots.map (·.key)).Nodup
  mem : ∀ r ∈ p.roots, ∀ t y, y.of r.key = true → (y ∈ p.kids t ↔ t = r.target ∧ y ∈ r.nodes r.w)
  known : ∀ t y k, y ∈ p.kids t → y.of k = true → ∃ r ∈ p.roots, r.key = k
  objs : ∀ r ∈ p.roots, ∀ n, p.heap.filter (Obj.is r.key n) = (objOf r r.w n).toList
  made : ∀ k n names, Obj.exports k n names ∈ p.heap → ∃ r ∈ p.roots, r.key = k
  first : ∀ r ∈ p.roots, ∃ m, r.w.s.made[0]? = some m ∧ m.path = [0] ∧
    ∃ ps ss b, r.comp = .comp ps ss b ∧ m.what = .inst ps ss
  rets : ∀ r ∈ p.roots, ∃ i, p.rets.lookup r.key = some i ∧ p.heap[i]? = some (.exports r.key 0 (r.exports.at [0]))
  noRet : ∀ k, (∀ r ∈ p.roots, r.key ≠ k) → p.rets.lookup k = none
  plain : ∀ i j, p.plains.lookup i = some j → p.heap[j]? = some .plain

theorem Core.uniq {limit : Nat} {p : Page} (h : Core limit p) {r r' : Root} (hr : r ∈ p.roots) (hr' : r' ∈ p.roots)
    (hk : r.key = r'.key) : r = r' := by
  have := h.keys
  generalize p.roots = l at *
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
    rcases List.mem_cons.mp hr with h1 | h1 <;> rcases List.mem_cons.mp hr' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd hk.symm (this.1 _ h2)
    · subst h2; exact absurd hk (this.1 _ h1)
    · exact ih h1 h2 this.2

theorem empty_core (limit : Nat) : Core limit {} := by
  constructor <;> simp

/-! ## The change of the content of the roots -/

/-- The child nodes when the roots get new states (`Page.commit`). See sec-flushbatch. -/
def moves (ms : List (Root × World)) (kids : Nat → List Nd) : Nat → List Nd :=
  ms.foldl (fun f m t => if t = m.1.target then move m.1 m.2 (f t) else f t) kids

theorem moves_cons (m : Root × World) (ms : List (Root × World)) (kids : Nat → List Nd) :
    moves (m :: ms) kids = moves ms fun t => if t = m.1.target then move m.1 m.2 (kids t) else kids t := rfl

theorem moves_out {f : Nd → Bool} : ∀ (ms : List (Root × World)) (kids : Nat → List Nd),
    (∀ m ∈ ms, ∀ y, y.of m.1.key = true → f y = false) → ∀ t, (moves ms kids t).filter f = (kids t).filter f
  | [], _, _, _ => rfl
  | m :: ms, kids, h, t => by
    rw [moves_cons, moves_out ms _ (fun m' hm => h m' (List.mem_cons_of_mem _ hm)) t]
    split
    · exact move_out (h m (List.mem_cons_self ..)) _
    · rfl

/-- The nodes of the other roots and of the page change as if the root `k` did not exist
    (component.unmount.no-residue). -/
theorem moves_without (k : Nat) : ∀ (ms : List (Root × World)) (kids : Nat → List Nd) (t : Nat),
    (moves ms kids t).filter (fun y => !y.of k) =
      moves (ms.filter fun m => m.1.key != k) (fun t => (kids t).filter fun y => !y.of k) t
  | [], _, _ => rfl
  | m :: ms, kids, t => by
    rw [moves_cons, moves_without k ms _ t]
    by_cases hk : m.1.key = k
    · rw [List.filter_cons_of_neg (by simp [hk])]
      congr 1; funext t'
      split
      · refine move_out (fun y hy => ?_) _
        rw [hk] at hy; simp [hy]
      · rfl
    · rw [List.filter_cons_of_pos (by simp [hk]), moves_cons]
      congr 1; funext t'
      split
      · refine move_in (fun y hy => ?_) _
        cases hy' : y.of k with
        | false => rfl
        | true => exact absurd (Nd.of_unique hy hy') hk
      · rfl

theorem moves_mem : ∀ (ms : List (Root × World)) (kids : Nat → List Nd), (ms.map (·.1.key)).Nodup →
    (∀ m ∈ ms, ∀ t y, y.of m.1.key = true → (y ∈ kids t ↔ t = m.1.target ∧ y ∈ m.1.nodes m.1.w)) →
    (∀ m ∈ ms, m.1.w.roots = [] → m.2.roots = []) →
    ∀ m ∈ ms, ∀ t y, y.of m.1.key = true → (y ∈ moves ms kids t ↔ t = m.1.target ∧ y ∈ m.1.nodes m.2)
  | [], _, _, _, _, m, hm => by simp at hm
  | m0 :: ms, kids, hn, hk, hd, m, hm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    intro t y hy
    rw [moves_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 := moves_out (f := fun y => y.of m.1.key) ms
        (fun t => if t = m.1.target then move m.1 m.2 (kids t) else kids t) (fun m' hm' y hy => by
          cases hc : y.of m.1.key with
          | false => rfl
          | true => exact absurd (Nd.of_unique hy hc) (hn.1 m' hm')) t
      have h2 : y ∈ moves ms (fun t => if t = m.1.target then move m.1 m.2 (kids t) else kids t) t ↔
          y ∈ (if t = m.1.target then move m.1 m.2 (kids t) else kids t) := by
        have h3 := congrArg (y ∈ ·) h1
        simp only [List.mem_filter, hy, and_true, eq_iff_iff] at h3
        exact h3
      rw [h2]
      by_cases ht : t = m.1.target
      · subst ht
        simp only [ite_true, true_and]
        exact move_mem (fun y hy => by rw [hk m (List.mem_cons_self ..) _ y hy]; simp) (hd m (List.mem_cons_self ..)) y hy
      · rw [ite_eq_right ht, hk m (List.mem_cons_self ..) t y hy]; simp [ht]
    · refine moves_mem ms _ hn.2 (fun m' hm' t y hy => ?_) (fun m' hm' => hd m' (List.mem_cons_of_mem _ hm')) m hm t y hy
      rw [← hk m' (List.mem_cons_of_mem _ hm') t y hy]
      split
      · have h1 := congrArg (y ∈ ·) (move_out (r := m0.1) (w := m0.2) (f := fun y => y.of m'.1.key) (fun y hy' => by
          cases hc : y.of m'.1.key with
          | false => rfl
          | true => exact absurd (Nd.of_unique hc hy') (hn.1 m' hm')) (kids t))
        simp only [List.mem_filter, hy, and_true, eq_iff_iff] at h1
        exact h1
      · rfl

theorem moves_same : ∀ (ms : List (Root × World)) (kids : Nat → List Nd),
    (∀ m ∈ ms, ∀ t y, y.of m.1.key = true → (y ∈ kids t ↔ t = m.1.target ∧ y ∈ m.1.nodes m.1.w)) →
    (∀ m ∈ ms, m.2.roots = m.1.w.roots) → moves ms kids = kids
  | [], _, _, _ => rfl
  | m :: ms, kids, h, hw => by
    have h1 : (fun t => if t = m.1.target then move m.1 m.2 (kids t) else kids t) = kids := by
      funext t
      split
      · rename_i ht
        exact move_same (fun y hy => by rw [h m (List.mem_cons_self ..) t y hy]; simp [ht]) (hw m (List.mem_cons_self ..))
      · rfl
    rw [moves_cons, h1]
    exact moves_same ms kids (fun m' hm => h m' (List.mem_cons_of_mem _ hm)) fun m' hm => hw m' (List.mem_cons_of_mem _ hm)

/-- `ms` gives a possible next state for every root of the page. See sec-mount-functions. -/
structure Nexts (limit : Nat) (p : Page) (ms : List (Root × World)) : Prop where
  roots : ms.map (·.1) = p.roots
  next : ∀ m ∈ ms, Next limit m.1.w m.2

theorem Nexts.mem {limit : Nat} {p : Page} {ms : List (Root × World)} (h : Nexts limit p ms) {m : Root × World}
    (hm : m ∈ ms) : m.1 ∈ p.roots := by rw [← h.roots]; exact List.mem_map_of_mem hm

theorem Nexts.nodup {limit : Nat} {p : Page} {ms : List (Root × World)} (h : Nexts limit p ms) (hc : Core limit p) :
    (ms.map (·.1.key)).Nodup := by
  have := hc.keys
  rw [← h.roots, List.map_map] at this; exact this

theorem flatMap_filter_one {limit : Nat} {ms : List (Root × World)} {m : Root × World} {n : Nat}
    (hn : (ms.map (·.1.key)).Nodup) (hx : ∀ m ∈ ms, Next limit m.1.w m.2) (hm : m ∈ ms) :
    (ms.flatMap fun m => newObjs m.1 m.1.w.s.made.length m.2).filter (Obj.is m.1.key n) =
      if m.1.w.s.made.length ≤ n then (objOf m.1 m.2 n).toList else [] := by
  have other : ∀ ms' : List (Root × World), (∀ m' ∈ ms', m'.1.key ≠ m.1.key) → (∀ m ∈ ms', Next limit m.1.w m.2) →
      (ms'.flatMap fun m => newObjs m.1 m.1.w.s.made.length m.2).filter (Obj.is m.1.key n) = [] := by
    intro ms'
    induction ms' with
    | nil => intros; rfl
    | cons x xs ih =>
      intro h1 h2
      rw [List.flatMap_cons, List.filter_append, newObjs_filter _ _ _ _ _ (h2 x (List.mem_cons_self ..)).ext.le,
        ite_eq_right (fun hc => h1 x (List.mem_cons_self ..) hc.1),
        ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) (fun y hy => h2 y (List.mem_cons_of_mem _ hy))]
      rfl
  induction ms with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rw [List.flatMap_cons, List.filter_append, newObjs_filter _ _ _ _ _ (hx x (List.mem_cons_self ..)).ext.le]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [other xs hn.1 fun y hy => hx y (List.mem_cons_of_mem _ hy)]; simp
    · rw [ih hn.2 (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hm, ite_eq_right (fun hc => hn.1 m hm hc.1.symm)]; rfl

/-- **component.unmount**, **component.instance.exports-object**: new states of the roots keep the invariant. -/
theorem commit_core {limit : Nat} {p : Page} (h : Core limit p) {ms : List (Root × World)} (hn : Nexts limit p ms) :
    Core limit (p.commit ms) := by
  have hnd := hn.nodup h
  have hkids : (p.commit ms).kids = moves ms p.kids := rfl
  have back : ∀ r ∈ (p.commit ms).roots, ∃ m ∈ ms, r = { m.1 with w := m.2 } := by
    intro r hr
    obtain ⟨m, h1, h2⟩ := List.mem_map.mp hr
    exact ⟨m, h1, h2.symm⟩
  have forth : ∀ r ∈ p.roots, ∃ m ∈ ms, m.1 = r := by
    intro r hr; rw [← hn.roots] at hr
    exact List.mem_map.mp hr
  have mem := moves_mem ms p.kids hnd (fun m hm => h.mem m.1 (hn.mem hm)) fun m hm => (hn.next m hm).dead
  refine ⟨fun r hr => ?_, ?_, fun r hr t y hy => ?_, fun t y k hy hk => ?_, fun r hr n => ?_, fun k n names hm => ?_,
    fun r hr => ?_, fun r hr => ?_, fun k hk => ?_, fun i j hi => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := back r hr; exact (hn.next m hm).reach
  · show ((ms.map _).map _).Nodup
    rw [List.map_map]; exact hnd
  · obtain ⟨m, hm, rfl⟩ := back r hr
    exact mem m hm t y hy
  · cases hc : p.roots.any (·.key == k) with
    | true =>
      obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp hc
      obtain ⟨m, h3, h4⟩ := forth r h1
      exact ⟨_, List.mem_map_of_mem h3, by simpa [h4] using h2⟩
    | false =>
      exfalso
      have h1 : ∀ r ∈ p.roots, r.key ≠ k := by simpa using hc
      have h2 := congrArg (y ∈ ·) (moves_out (f := fun y => y.of k) ms p.kids (fun m hm y hy => by
        cases hc : y.of k with
        | false => rfl
        | true => exact absurd (Nd.of_unique hy hc) (h1 _ (hn.mem hm))) t)
      simp only [List.mem_filter, hk, and_true, eq_iff_iff] at h2
      obtain ⟨r, h3, h4⟩ := h.known t y k (h2.mp hy) hk
      exact h1 r h3 h4
  · obtain ⟨m, hm, rfl⟩ := back r hr
    show (p.heap ++ ms.flatMap _).filter _ = (objOf { m.1 with w := m.2 } m.2 n).toList
    rw [List.filter_append, h.objs m.1 (hn.mem hm) n, flatMap_filter_one hnd hn.next hm]
    show _ = (objOf m.1 m.2 n).toList
    split
    · rename_i hl; rw [objOf_none hl]; rfl
    · rename_i hl; rw [objOf_ext (hn.next m hm).ext (by omega)]; simp
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r, h1, h2⟩ := h.made k n names hm
      obtain ⟨m, h3, h4⟩ := forth r h1
      exact ⟨_, List.mem_map_of_mem h3, by simpa [h4] using h2⟩
    · obtain ⟨m, h3, h4⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, _, h5⟩ := List.mem_filterMap.mp h4
      have := objOf_is h5 k n
      simp only [Obj.is, BEq.rfl, Bool.and_self, Bool.true_eq, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨_, List.mem_map_of_mem h3, this.1⟩
  · obtain ⟨m, hm, rfl⟩ := back r hr
    obtain ⟨x, h1, h2⟩ := h.first m.1 (hn.mem hm)
    obtain ⟨ms', h3⟩ := (hn.next m hm).ext
    exact ⟨x, by show m.2.s.made[0]? = _; rw [h3, List.getElem?_append_left (Pkg15Components08.getElem?_lt h1)]; exact h1, h2⟩
  · obtain ⟨m, hm, rfl⟩ := back r hr
    obtain ⟨i, h1, h2⟩ := h.rets m.1 (hn.mem hm)
    exact ⟨i, h1, by show (p.heap ++ _)[i]? = _; rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt h2)]; exact h2⟩
  · refine h.noRet k fun r hr => ?_
    obtain ⟨m, h3, h4⟩ := forth r hr
    have := hk _ (List.mem_map_of_mem h3)
    rw [← h4]; exact this
  · have := h.plain i j hi
    show (p.heap ++ _)[j]? = _
    rw [List.getElem?_append_left (Pkg15Components08.getElem?_lt this)]; exact this

end SvelteRender.Pkg15Components09
