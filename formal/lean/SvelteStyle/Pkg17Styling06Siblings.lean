/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: what PossibleElementSiblings finds
  (sec-possibleelementsiblings, css.analysis.sibling), as rules: `Found`, inside a node or among the
  nodes of a fragment, and `Beyond`, around a node. `siblings_iff`: the function `possibleSiblings` finds
  exactly these, in both directions, with and without adjacentOnly.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Search

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

/-- Where a search looks: in a node with its path, or among the nodes `ms` of the fragment `fi` of `o`,
    the first of which has the index `j` (sec-possibleelementsiblings). -/
inductive Tg where
  | node (c : List Fr) (n : Node)
  | list (o : Node) (fi : Nat) (c : List Fr) (j : Nat) (ms : List Node)

/-- The body of a snippet block (sec-possibleelementsiblings). -/
def bodyOf (a : At) : Tg := .list a.node 0 a.ctx 0 (a.node.frag 0)

/-- The node is an if, each, await or key block (sec-possibleelementsiblings). -/
def Node.isBlock : Node → Bool
  | .cond .. | .each .. => true
  | _ => false

/-- What is found inside a node or among the nodes of a fragment, in the direction `d` and, if `adj`,
    only up to the first node that is always there (NestedSiblings and steps 2.a.i to 2.a.iv of
    PossibleElementSiblings, sec-possibleelementsiblings): `some e` for an element, `none` for a node
    with unknown content.

    - an element is found itself, and nothing inside it;
    - a block gives what each of its fragments gives;
    - a component, a `slot` element, a render tag and an `{@html ...}` tag have unknown content; these and
      a `svelte:boundary` give what their children give, and what the body of each snippet that they may
      render gives;
    - among the nodes of a fragment, a node is reached if no node before it in the direction of the
      search ends the search. -/
inductive Found (t : List Node) (d : Dir) (adj : Bool) : Tg → Option At → Prop where
  | el {c : List Fr} {n : Node} : n.isElement = true → Found t d adj (.node c n) (some ⟨n, c⟩)
  | frag {c : List Fr} {n : Node} {i : Nat} {f : List Node} {x : Option At} : n.isBlock = true →
      n.frags[i]? = some (some f) → Found t d adj (.list n i c 0 f) x → Found t d adj (.node c n) x
  | unk {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} : k ≠ .boundary →
      Found t d adj (.node c (.wrap i k ks r)) none
  | kids {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {x : Option At} :
      Found t d adj (.list (.wrap i k ks r) 0 c 0 ks) x → Found t d adj (.node c (.wrap i k ks r)) x
  | snip {c : List Fr} {i : Nat} {k : WKind} {ks : List Node} {r : List Callee} {x : Option At} {s : Nat} {a : At} :
      s ∈ mayRender t (.wrap i k ks r) → a ∈ decls t s → Found t d adj (bodyOf a) x →
      Found t d adj (.node c (.wrap i k ks r)) x
  | first {o : Node} {fi : Nat} {c : List Fr} {j : Nat} {m : Node} {ms : List Node} {x : Option At} :
      (d = .bwd → adj = true → endsList o fi c (j + 1) ms = false) →
      Found t d adj (.node (⟨o, fi, j⟩ :: c) m) x → Found t d adj (.list o fi c j (m :: ms)) x
  | rest {o : Node} {fi : Nat} {c : List Fr} {j : Nat} {m : Node} {ms : List Node} {x : Option At} :
      (d = .fwd → adj = true → ends (⟨o, fi, j⟩ :: c) m = false) →
      Found t d adj (.list o fi c (j + 1) ms) x → Found t d adj (.list o fi c j (m :: ms)) x

/-- The nodes beside a node in its fragment, as a place to look (step 2.a of
    sec-possibleelementsiblings). -/
def besideTg (d : Dir) (f : Fr) (rest : List Fr) : Tg := .list f.owner f.fi rest (beside d f).1 (beside d f).2

/-- No node beside a node in its fragment ends the search (step 2.a of sec-possibleelementsiblings). -/
def Passes (d : Dir) (adj : Bool) (f : Fr) (rest : List Fr) : Prop :=
  (adj && endsList f.owner f.fi rest (beside d f).1 (beside d f).2) = false

/-- What is found around a node with the path given (step 2 of PossibleElementSiblings,
    sec-possibleelementsiblings): beside it in its fragment; if no node there ends the search, around the
    block, component, `slot` element or `svelte:boundary` that owns the fragment; for a node in the body of
    an each block, in the each block itself, which stands for the other iterations; and for a node of a
    snippet, around each render site of the snippet. -/
inductive Beyond (t : List Node) (d : Dir) (adj : Bool) : List Fr → Option At → Prop where
  | beside {f : Fr} {rest : List Fr} {x : Option At} : Found t d adj (besideTg d f rest) x → Beyond t d adj (f :: rest) x
  | out {f : Fr} {rest : List Fr} {x : Option At} : Passes d adj f rest →
      (f.owner.isBlock = true ∨ ∃ i k ks r, f.owner = .wrap i k ks r) → Beyond t d adj rest x → Beyond t d adj (f :: rest) x
  | again {f : Fr} {rest : List Fr} {x : Option At} {i : Nat} {b : List Node} {a : Option (List Node)} :
      Passes d adj f rest → f.owner = .each i b a → f.fi = 0 → Found t d adj (.node rest f.owner) x → Beyond t d adj (f :: rest) x
  | site {f : Fr} {rest : List Fr} {x : Option At} {s : Nat} {nm : String} {k : List Node} {a : At} :
      Passes d adj f rest → f.owner = .snippet s nm k → a ∈ sites t s → Beyond t d adj a.ctx x → Beyond t d adj (f :: rest) x

/-! ## The scans are sound -/

theorem scanFrags_mem (t : List Node) (d : Dir) (adj : Bool) (n : Node) (c : List Fr) (h : Hit) :
    ∀ (fs : List (Option (List Node))) (i : Nat), h ∈ scanFrags t d adj n c i fs ↔
      ∃ k f, fs[k]? = some (some f) ∧ h ∈ scanList t d adj n (i + k) c 0 f
  | [], i => by simp [scanFrags]
  | x :: fs, i => by
    rw [scanFrags, List.mem_append, scanFrags_mem t d adj n c h fs (i + 1)]
    constructor
    · rintro (h | ⟨k, f, h1, h2⟩)
      · cases x with
        | none => simp [scanOpt] at h
        | some f => exact ⟨0, f, rfl, by simpa [scanOpt] using h⟩
      · exact ⟨k + 1, f, by simpa using h1, by rwa [show i + 1 + k = i + (k + 1) by omega] at h2⟩
    · rintro ⟨k, f, h1, h2⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1; exact .inl (by simpa [scanOpt] using h2)
      | succ k => exact .inr ⟨k, f, by simpa using h1, by rwa [show i + 1 + k = i + (k + 1) by omega]⟩

theorem scan_block (t : List Node) (d : Dir) (adj : Bool) (c : List Fr) {n : Node} (h : n.isBlock = true) :
    scan t d adj c n = scanFrags t d adj n c 0 n.frags := by
  cases n <;> simp [Node.isBlock] at h
  · rw [scan]; rfl
  · rw [scan]; simp [Node.frags, scanFrags, scanOpt]

/-- What a hit of a scan stands for: its result is found there, and so is everything found in the body
    of the snippet that it names
    (sec-possibleelementsiblings). -/
def Stands (t : List Node) (d : Dir) (adj : Bool) (R : Option At → Prop) (h : Hit) : Prop :=
  (∀ x, h.Is x → R x) ∧ ∀ k, h = .go k → ∃ s, k = .body s ∧ ∀ a ∈ decls t s, ∀ x, Found t d adj (bodyOf a) x → R x

theorem Stands.mono {t : List Node} {d : Dir} {adj : Bool} {R R' : Option At → Prop} {h : Hit} (hs : Stands t d adj R h)
    (hr : ∀ x, R x → R' x) : Stands t d adj R' h :=
  ⟨fun x hx => hr x (hs.1 x hx), fun k hk => by
    obtain ⟨s, h1, h2⟩ := hs.2 k hk
    exact ⟨s, h1, fun a ha x hx => hr x (h2 a ha x hx)⟩⟩

theorem scanList_sound (t : List Node) (d : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (h : Hit) :
    ∀ (ms : List Node) (j : Nat), (∀ m ∈ ms, ∀ c, h ∈ scan t d adj c m → Stands t d adj (Found t d adj (.node c m)) h) →
      h ∈ scanList t d adj o fi c j ms → Stands t d adj (Found t d adj (.list o fi c j ms)) h
  | [], j, _, hh => by simp [scanList] at hh
  | m :: ms, j, ih, hh => by
    rw [scanList, List.mem_append] at hh
    rcases hh with hh | hh
    · split at hh
      · simp at hh
      · rename_i hc
        refine (ih m List.mem_cons_self _ hh).mono fun x hx => .first (fun h1 h2 => ?_) hx
        subst h1 h2; simpa using hc
    · split at hh
      · simp at hh
      · rename_i hc
        refine (scanList_sound t d adj o fi c h ms (j + 1) (fun m hm => ih m (List.mem_cons_of_mem _ hm)) hh).mono
          fun x hx => .rest (fun h1 h2 => ?_) hx
        subst h1 h2; simpa using hc

theorem scan_sound_aux (t : List Node) (d : Dir) (adj : Bool) (h : Hit) (n : Node)
    (ih : ∀ m, sizeOf m < sizeOf n → ∀ c, h ∈ scan t d adj c m → Stands t d adj (Found t d adj (.node c m)) h)
    (c : List Fr) (hh : h ∈ scan t d adj c n) : Stands t d adj (Found t d adj (.node c n)) h := by
  by_cases hb : n.isBlock = true
  · rw [scan_block t d adj c hb] at hh
    obtain ⟨i, f, h1, h2⟩ := (scanFrags_mem t d adj n c h _ _).mp hh
    rw [Nat.zero_add] at h2
    refine (scanList_sound t d adj n i c h f 0 (fun m hm c hh => ?_) h2).mono fun x hx => .frag hb h1 hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    exact ih m (kid_size h1 hj) c hh
  · cases n with
    | el i tg as k =>
      rw [scan, List.mem_singleton] at hh; subst hh
      exact ⟨fun x hx => by simp only [Hit.Is] at hx; subst hx; exact .el rfl, by simp⟩
    | dyn i as k =>
      rw [scan, List.mem_singleton] at hh; subst hh
      exact ⟨fun x hx => by simp only [Hit.Is] at hx; subst hx; exact .el rfl, by simp⟩
    | wrap i kd ks r =>
      rw [scan, List.mem_append, List.mem_append] at hh
      rcases hh with (hh | hh) | hh
      · split at hh
        · simp at hh
        · rename_i hk
          simp only [List.mem_singleton] at hh; subst hh
          exact ⟨fun x hx => by simp only [Hit.Is] at hx; subst hx; exact .unk (by simpa using hk), by simp⟩
      · refine (scanList_sound t d adj _ 0 c h ks 0 (fun m hm c hh => ?_) hh).mono fun x hx => .kids hx
        have : sizeOf m < sizeOf (Node.wrap i kd ks r) := by
          have := List.sizeOf_lt_of_mem hm
          simp only [Node.wrap.sizeOf_spec]; omega
        exact ih m this c hh
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hh
        exact ⟨by simp [Hit.Is], fun k hk => by
          simp only [Hit.go.injEq] at hk
          exact ⟨s, hk.symm, fun a ha x hx => .snip hs ha hx⟩⟩
    | cond _ _ => simp [Node.isBlock] at hb
    | each _ _ _ => simp [Node.isBlock] at hb
    | _ => simp [scan] at hh

theorem scan_sound (t : List Node) (d : Dir) (adj : Bool) (n : Node) (c : List Fr) (h : Hit) (hh : h ∈ scan t d adj c n) :
    Stands t d adj (Found t d adj (.node c n)) h :=
  scan_sound_aux t d adj h n (fun m _ c hh => scan_sound t d adj m c h hh) c hh
termination_by sizeOf n

theorem list_stands (t : List Node) (d : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (j : Nat) (ms : List Node)
    (h : Hit) (hh : h ∈ scanList t d adj o fi c j ms) : Stands t d adj (Found t d adj (.list o fi c j ms)) h :=
  scanList_sound t d adj o fi c h ms j (fun m _ c hh => scan_sound t d adj m c h hh) hh

/-- What a hit of the search around a node stands for: as `Stands`, and everything found around a render
    site of the snippet that it names
    (sec-possibleelementsiblings). -/
def StandsOut (t : List Node) (d : Dir) (adj : Bool) (R : Option At → Prop) (h : Hit) : Prop :=
  (∀ x, h.Is x → R x) ∧ ∀ k, h = .go k →
    (∃ s, k = .body s ∧ ∀ a ∈ decls t s, ∀ x, Found t d adj (bodyOf a) x → R x) ∨
    ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ x, Beyond t d adj a.ctx x → R x

theorem StandsOut.mono {t : List Node} {d : Dir} {adj : Bool} {R R' : Option At → Prop} {h : Hit} (hs : StandsOut t d adj R h)
    (hr : ∀ x, R x → R' x) : StandsOut t d adj R' h :=
  ⟨fun x hx => hr x (hs.1 x hx), fun k hk => by
    rcases hs.2 k hk with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · exact .inl ⟨s, h1, fun a ha x hx => hr x (h2 a ha x hx)⟩
    · exact .inr ⟨s, h1, fun a ha x hx => hr x (h2 a ha x hx)⟩⟩

theorem Stands.outer {t : List Node} {d : Dir} {adj : Bool} {R : Option At → Prop} {h : Hit} (hs : Stands t d adj R h) :
    StandsOut t d adj R h := ⟨hs.1, fun k hk => .inl (hs.2 k hk)⟩

theorem around_sound (t : List Node) (d : Dir) (adj : Bool) (h : Hit) : ∀ (c : List Fr), h ∈ around t d adj c →
    StandsOut t d adj (Beyond t d adj c) h
  | [], hh => by simp [around] at hh
  | f :: rest, hh => by
    rw [around, List.mem_append] at hh
    rcases hh with hh | hh
    · exact ((list_stands t d adj _ _ _ _ _ h hh).mono fun x hx => .beside hx).outer
    · split at hh
      · simp at hh
      · rename_i hp
        have hp : Passes d adj f rest := by unfold Passes; simpa using hp
        split at hh
        · rename_i ho
          exact (around_sound t d adj h rest hh).mono fun x hx => .out hp (.inl (by rw [ho]; rfl)) hx
        · rename_i ho
          exact (around_sound t d adj h rest hh).mono fun x hx => .out hp (.inr ⟨_, _, _, _, ho⟩) hx
        · rename_i ho
          rcases List.mem_append.mp hh with hh | hh
          · split at hh
            · rename_i h0
              exact ((scan_sound t d adj _ _ h hh).mono fun x hx => .again hp ho h0 hx).outer
            · simp at hh
          · exact (around_sound t d adj h rest hh).mono fun x hx => .out hp (.inl (by rw [ho]; rfl)) hx
        · rename_i ho
          simp only [List.mem_singleton] at hh; subst hh
          exact ⟨by simp [Hit.Is], fun k hk => .inr (by
            simp only [Hit.go.injEq] at hk
            exact ⟨_, hk.symm, fun a ha x hx => .site hp ho ha hx⟩)⟩
        · simp at hh

/-! ## The scans are complete -/

/-- The hits at a place (sec-possibleelementsiblings). -/
def hitsAt (t : List Node) (d : Dir) (adj : Bool) : Tg → List Hit
  | .node c n => scan t d adj c n
  | .list o fi c j ms => scanList t d adj o fi c j ms

/-- `x` is a hit of `l`, or of a place reached from `l0`
    (sec-possibleelementsiblings). -/
def Got (t : List Node) (d : Dir) (adj : Bool) (l0 : List Key) (l : List Hit) (x : Option At) : Prop :=
  (∃ h ∈ l, h.Is x) ∨ ∃ k, Reach (keys t) (sibStep t d adj) l0 k ∧ ∃ h ∈ sibStep t d adj k, h.Is x

/-- Every snippet that the hits `l` name is reached from `l0`
    (sec-possibleelementsiblings). -/
def Covers (t : List Node) (d : Dir) (adj : Bool) (l0 : List Key) (l : List Hit) : Prop :=
  ∀ k ∈ gos l, k ∈ keys t → Reach (keys t) (sibStep t d adj) l0 k

theorem Covers.sub {t : List Node} {d : Dir} {adj : Bool} {l0 : List Key} {l l' : List Hit} (h : Covers t d adj l0 l)
    (hs : ∀ x ∈ l', x ∈ l) : Covers t d adj l0 l' :=
  fun k hk hi => h k ((mem_gos _ _).mpr (hs _ ((mem_gos _ _).mp hk))) hi

theorem Got.sub {t : List Node} {d : Dir} {adj : Bool} {l0 : List Key} {l l' : List Hit} {x : Option At}
    (h : Got t d adj l0 l' x) (hs : ∀ x ∈ l', x ∈ l) : Got t d adj l0 l x := by
  rcases h with ⟨h, h1, h2⟩ | h
  · exact .inl ⟨h, hs h h1, h2⟩
  · exact .inr h

/-- Through a snippet that the hits name. -/
theorem got_go {t : List Node} {d : Dir} {adj : Bool} {l0 : List Key} {l l' : List Hit} {x : Option At} {k : Key}
    (hc : Covers t d adj l0 l) (hk : Hit.go k ∈ l) (hi : k ∈ keys t) (hs : ∀ h ∈ l', h ∈ sibStep t d adj k)
    (ih : Covers t d adj l0 l' → Got t d adj l0 l' x) : Got t d adj l0 l x := by
  have hr := hc k ((mem_gos _ _).mpr hk) hi
  rcases ih (fun k' h1 h2 => .go hr ((mem_gos _ _).mpr (hs _ ((mem_gos _ _).mp h1))) h2) with ⟨h, h1, h2⟩ | h
  · exact .inr ⟨k, hr, h, hs h h1, h2⟩
  · exact .inr h

theorem found_got {t : List Node} {d : Dir} {adj : Bool} {g : Tg} {x : Option At} (h : Found t d adj g x) :
    ∀ l0, Covers t d adj l0 (hitsAt t d adj g) → Got t d adj l0 (hitsAt t d adj g) x := by
  induction h with
  | @el c n h =>
    intro l0 _
    refine .inl ⟨.el ⟨n, c⟩, ?_, rfl⟩
    cases n <;> simp [Node.isElement] at h <;> simp [hitsAt, scan]
  | @frag c n i f x hb hi _ ih =>
    intro l0 hc
    have hs : ∀ h ∈ hitsAt t d adj (.list n i c 0 f), h ∈ hitsAt t d adj (.node c n) := fun h hh => by
      simp only [hitsAt] at hh ⊢
      rw [scan_block t d adj c hb]
      exact (scanFrags_mem t d adj n c h _ _).mpr ⟨i, f, hi, by simpa using hh⟩
    exact (ih l0 (hc.sub hs)).sub hs
  | @unk c i k ks r hk =>
    intro l0 _
    exact .inl ⟨.unk, by simp [hitsAt, scan, hk], rfl⟩
  | @kids c i k ks r x _ ih =>
    intro l0 hc
    have hs : ∀ h ∈ hitsAt t d adj (.list (.wrap i k ks r) 0 c 0 ks), h ∈ hitsAt t d adj (.node c (.wrap i k ks r)) :=
      fun h hh => by simp only [hitsAt] at hh ⊢; rw [scan]; exact List.mem_append_left _ (List.mem_append_right _ hh)
    exact (ih l0 (hc.sub hs)).sub hs
  | @snip c i k ks r x s a hs ha _ ih =>
    intro l0 hc
    obtain ⟨h1, nm, kk, h2⟩ := (mem_decls t s a).mp ha
    have hsi : s ∈ snippetIds t := snip_ids (nm := nm) (k := kk) (c := a.ctx) (by rw [← h2]; exact h1)
    refine got_go hc (k := .body s) (by
      simp only [hitsAt]; rw [scan]; exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)) (mem_keys t s hsi).1
      (fun h hh => ?_) (ih l0)
    rw [sibStep]; exact List.mem_flatMap.mpr ⟨a, ha, hh⟩
  | @first o fi c j m ms x he _ ih =>
    intro l0 hc
    have hs : ∀ h ∈ hitsAt t d adj (.node (⟨o, fi, j⟩ :: c) m), h ∈ hitsAt t d adj (.list o fi c j (m :: ms)) := fun h hh => by
      simp only [hitsAt] at hh ⊢
      rw [scanList]
      refine List.mem_append_left _ ?_
      split
      · rename_i hx
        rw [he hx.1 hx.2.1] at hx; simp at hx
      · exact hh
    exact (ih l0 (hc.sub hs)).sub hs
  | @rest o fi c j m ms x he _ ih =>
    intro l0 hc
    have hs : ∀ h ∈ hitsAt t d adj (.list o fi c (j + 1) ms), h ∈ hitsAt t d adj (.list o fi c j (m :: ms)) := fun h hh => by
      simp only [hitsAt] at hh ⊢
      rw [scanList]
      refine List.mem_append_right _ ?_
      split
      · rename_i hx
        rw [he hx.1 hx.2.1] at hx; simp at hx
      · exact hh
    exact (ih l0 (hc.sub hs)).sub hs

theorem around_step (t : List Node) (d : Dir) (adj : Bool) {f : Fr} {rest : List Fr} (hp : Passes d adj f rest) :
    (f.owner.isBlock = true ∨ (∃ i k ks r, f.owner = .wrap i k ks r) → ∀ h ∈ around t d adj rest, h ∈ around t d adj (f :: rest)) ∧
    (∀ i b a, f.owner = .each i b a → f.fi = 0 → ∀ h ∈ scan t d adj rest f.owner, h ∈ around t d adj (f :: rest)) ∧
    ∀ s nm k, f.owner = .snippet s nm k → Hit.go (.outer s) ∈ around t d adj (f :: rest) := by
  unfold Passes at hp
  obtain ⟨o, fi, idx⟩ := f
  refine ⟨fun ho h hh => ?_, fun i b a ho h0 h hh => ?_, fun s nm k ho => ?_⟩
  · rw [around]
    refine List.mem_append_right _ ?_
    simp only at ho hp ⊢
    rcases ho with ho | ⟨i, k, ks, r, rfl⟩
    · cases o <;> simp [Node.isBlock] at ho
      · simp only [hp]; exact hh
      · simp only [hp]; exact List.mem_append_right _ hh
    · simp only [hp]; exact hh
  · simp only at ho h0; subst ho h0
    rw [around]
    refine List.mem_append_right _ ?_
    simp only at hp hh ⊢
    simp only [hp]
    exact List.mem_append_left _ hh
  · simp only at ho; subst ho
    rw [around]
    refine List.mem_append_right _ ?_
    simp only at hp ⊢
    simp [hp]

theorem beyond_got {t : List Node} {d : Dir} {adj : Bool} {c : List Fr} {x : Option At} (h : Beyond t d adj c x) :
    ∀ n, InT t ⟨n, c⟩ → ∀ l0, Covers t d adj l0 (around t d adj c) → Got t d adj l0 (around t d adj c) x := by
  induction h with
  | @beside f rest x h =>
    intro n _ l0 hc
    have hs : ∀ h ∈ hitsAt t d adj (besideTg d f rest), h ∈ around t d adj (f :: rest) := fun h hh => by
      rw [around]; exact List.mem_append_left _ hh
    exact (found_got h l0 (hc.sub hs)).sub hs
  | @out f rest x hp ho _ ih =>
    intro n hn l0 hc
    have hs := (around_step t d adj hp).1 ho
    exact (ih _ hn.owner.1 l0 (hc.sub hs)).sub hs
  | @again f rest x i b a hp ho h0 h =>
    intro n _ l0 hc
    have hs := (around_step t d adj hp).2.1 i b a ho h0
    exact (found_got h l0 (hc.sub hs)).sub hs
  | @site f rest x s nm k a hp ho ha _ ih =>
    intro n hn l0 hc
    have hi : s ∈ snippetIds t := snip_ids (by have := hn.owner.1; rwa [ho] at this)
    exact got_go hc ((around_step t d adj hp).2.2 s nm k ho) (mem_keys t s hi).2
      (fun h hh => by rw [sibStep]; exact List.mem_flatMap.mpr ⟨a, ha, hh⟩) (ih _ ((mem_sites t s a).mp ha).1 l0)

/-- **PossibleElementSiblings finds exactly what the rules `Beyond` say** (css.analysis.sibling,
    sec-possibleelementsiblings), for a node of the template, in both directions, and with or without
    adjacentOnly: visiting each snippet once loses nothing. -/
theorem siblings_iff (t : List Node) (d : Dir) (adj : Bool) {n : Node} {c : List Fr} (hn : InT t ⟨n, c⟩) (x : Option At) :
    x ∈ possibleSiblings t d adj c ↔ Beyond t d adj c x := by
  unfold possibleSiblings
  constructor
  · intro hx
    have key : ∀ k, Reach (keys t) (sibStep t d adj) (gos (around t d adj c)) k →
        (∃ s, k = .body s ∧ ∀ a ∈ decls t s, ∀ x, Found t d adj (bodyOf a) x → Beyond t d adj c x) ∨
        ∃ s, k = .outer s ∧ ∀ a ∈ sites t s, ∀ x, Beyond t d adj a.ctx x → Beyond t d adj c x := by
      intro k hk
      induction hk with
      | start h1 _ => exact (around_sound t d adj _ c ((mem_gos _ _).mp h1)).2 _ rfl
      | @go k k' _ h1 _ ih =>
        have h1 := (mem_gos _ _).mp h1
        rcases ih with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
        · rw [sibStep, List.mem_flatMap] at h1
          obtain ⟨a, ha, h1⟩ := h1
          exact .inl (((list_stands t d adj _ _ _ _ _ _ h1).mono fun x hx => hs a ha x hx).2 _ rfl)
        · rw [sibStep, List.mem_flatMap] at h1
          obtain ⟨a, ha, h1⟩ := h1
          exact ((around_sound t d adj _ _ h1).mono fun x hx => hs a ha x hx).2 _ rfl
    rcases (mem_follow _ _ _ _).mp hx with ⟨h, h1, h2⟩ | ⟨k, hk, h, h1, h2⟩
    · exact (around_sound t d adj h c h1).1 x h2
    · rcases key k hk with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
      · rw [sibStep, List.mem_flatMap] at h1
        obtain ⟨a, ha, h1⟩ := h1
        exact hs a ha x ((list_stands t d adj _ _ _ _ _ h h1).1 x h2)
      · rw [sibStep, List.mem_flatMap] at h1
        obtain ⟨a, ha, h1⟩ := h1
        exact hs a ha x ((around_sound t d adj h _ h1).1 x h2)
  · intro h
    exact (mem_follow _ _ _ _).mpr (beyond_got h n hn _ fun k h1 h2 => .start h1 h2)

end SvelteStyle.Pkg17Styling06
