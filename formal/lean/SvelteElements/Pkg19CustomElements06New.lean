/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the intros of the content that any
  block at any depth of a hosted instance creates (ce.lifecycle.no-intro, second part), on the
  transition machine of `SvelteRender/MotionUnits.lean`.

  `Creates σ t ns d`: when the template `t`, with the instantiated content `ns`, is updated for the
  values `σ` of the variables, some block (`{#if}`, `{#key}`, `{#each}` or `<svelte:element>`), at the
  top level or inside elements and shown blocks, creates content, whose intros that play are `d`
  (`dueL`). `flush_intros`: a flush runs all of them. `created_only`: the creation of content by a
  block requests intro runs for these directives only.
-/
import SvelteElements.Pkg19CustomElements06Intro

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteRender SvelteRender.MotionU

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable (C : UCtx F)

/-- An update of `<svelte:element>` that replaces an element by one with another tag name, which plays
    no intro (transition.svelte-element.replace). -/
def replaces (tag : Val) (us : List IUnit) : Bool :=
  us.any (fun u => u.st == .on && truthy u.key && (if truthy tag then some tag else none).isSome &&
    some u.key != (if truthy tag then some tag else none))

/-- A block of the template `t` creates content when `ns` is updated for the values `σ`; `d` are the
    directives of this content whose intro plays as usual. -/
inductive Creates (σ : Nat → Val) : List UNode → List INode → List (Nat × UDir) → Prop
  | next (t : UNode) (n : INode) {restT rest d} (h : Creates σ restT rest d) :
      Creates σ (t :: restT) (n :: rest) d
  | inEl {id dirs an td kidsT restT iid ms kids rest d} (h : Creates σ kidsT kids d) :
      Creates σ (.el id dirs an td kidsT :: restT) (.el iid ms kids :: rest) d
  | newIf {id v kidsT restT sc us rest} (ht : truthy (σ v) = true)
      (hu : us.any (fun u => u.key == [1]) = false) :
      Creates σ (.ifb id v kidsT :: restT) (.slot sc us :: rest) (dueL σ (some true) kidsT)
  | inIf {id v kidsT restT sc us rest g kids d} (ht : truthy (σ v) = true)
      (hu : IUnit.mk [1] .on g kids ∈ us) (h : Creates σ kidsT kids d) :
      Creates σ (.ifb id v kidsT :: restT) (.slot sc us :: rest) d
  | newKey {id v kidsT restT sc us rest} (hu : us.any (fun u => u.key == σ v) = false) :
      Creates σ (.keyb id v kidsT :: restT) (.slot sc us :: rest) (dueL σ (some true) kidsT)
  | inKey {id v kidsT restT sc us rest g kids d} (hu : IUnit.mk (σ v) .on g kids ∈ us)
      (h : Creates σ kidsT kids d) :
      Creates σ (.keyb id v kidsT :: restT) (.slot sc us :: rest) d
  | newItem {id v body restT sc us rest k} (hk : k ∈ σ v) (hu : us.any (fun u => u.key == [k]) = false) :
      Creates σ (.each id v body :: restT) (.slot sc us :: rest) (dueL σ (some true) body)
  | inItem {id v body restT sc us rest k g kids d} (hk : k ∈ σ v) (hu : IUnit.mk [k] .on g kids ∈ us)
      (h : Creates σ body kids d) :
      Creates σ (.each id v body :: restT) (.slot sc us :: rest) d
  | newDyn {id v dirs td kidsT restT sc us rest} (ht : truthy (σ v) = true)
      (hr : replaces (σ v) us = false) (hu : us.any (fun u => u.key == σ v) = false) :
      Creates σ (.dyn id v dirs td kidsT :: restT) (.slot sc us :: rest)
        ((dirs.filter (played (some true))).map (id, ·) ++ dueL σ (some true) kidsT)
  | inDyn {id v dirs td kidsT restT sc us rest g iid ms kids ks d} (ht : truthy (σ v) = true)
      (hr : replaces (σ v) us = false) (hu : IUnit.mk (σ v) .on g (.el iid ms kids :: ks) ∈ us)
      (h : Creates σ kidsT kids d) :
      Creates σ (.dyn id v dirs td kidsT :: restT) (.slot sc us :: rest) d

/-- A hidden `{#if}` block (`HiddenIf`) whose condition becomes true creates its content. -/
theorem hidden_creates {σ : Nat → Val} : ∀ {t : List UNode} {ns : List INode} {k v : Nat} {kids : List UNode},
    HiddenIf t ns k v kids → truthy (σ v) = true → Creates σ t ns (dueL σ (some true) kids)
  | [], _, _, _, _, h, _ => by obtain ⟨⟨_, h⟩, _⟩ := h; simp at h
  | _ :: _, [], _, _, _, h, _ => by obtain ⟨_, ⟨_, h⟩⟩ := h; simp at h
  | t :: restT, n :: rest, 0, v, kids, h, ht => by
    obtain ⟨⟨id, h1⟩, ⟨sc, h2⟩⟩ := h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact .newIf ht rfl
  | t :: restT, n :: rest, k + 1, v, kids, h, ht => by
    obtain ⟨⟨id, h1⟩, ⟨sc, h2⟩⟩ := h
    exact .next t n (hidden_creates (k := k) ⟨⟨id, by simpa using h1⟩, ⟨sc, by simpa using h2⟩⟩ ht)

/-! ## Folds that only add -/

/-- The step of a fold for an element of the list happens in a state after the start, and the end is
    after that step. -/
theorem foldP_at {A B : Type} (f : UState F × B → A → UState F × B) (hf : ∀ p a, Grow p.1 (f p a).1)
    {a : A} : ∀ {l : List A}, a ∈ l → ∀ p, ∃ q, Grow p.1 q.1 ∧ Grow (f q a).1 (l.foldl f p).1
  | b :: l, h, p => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, .refl _, .foldP f hf l _⟩
    · obtain ⟨q, h1, h2⟩ := foldP_at f hf h (f p b)
      exact ⟨q, (hf p b).trans h1, h2⟩

theorem foldl_out {A B : Type} (f : UState F × List B → A → UState F × List B) (b : B)
    (hf : ∀ p a, b ∈ p.2 → b ∈ (f p a).2) : ∀ (l : List A) p, b ∈ p.2 → b ∈ (l.foldl f p).2
  | [], _, h => h
  | a :: l, p, h => foldl_out f b hf l _ (hf p a h)

theorem foldl_out_at {A B : Type} (f : UState F × List B → A → UState F × List B) (b : B) (a : A)
    (hf : ∀ p a, b ∈ p.2 → b ∈ (f p a).2) (ha : ∀ p, b ∈ (f p a).2) :
    ∀ {l : List A}, a ∈ l → ∀ p, b ∈ (l.foldl f p).2
  | c :: l, h, p => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_out f b hf l _ (ha p)
    · exact foldl_out_at f b a hf ha h _

/-- UpdateBranchSlot updates the content of the shown unit that stays selected (sec-updatebranchslot
    step 4), in a state after the start. -/
theorem slotUpd_in (S : UState F) (k : Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (hu : ∀ S k, Grow S (upd S k).1)
    {us : List IUnit} {g : Option Nat} {kids : List INode} (h : IUnit.mk k .on g kids ∈ us) :
    ∃ S1, Grow S S1 ∧ Grow (upd S1 kids).1 (slotUpd C S (some k) create upd us).1 := by
  have hany : us.any (fun u => u.key == k) = true :=
    List.any_eq_true.mpr ⟨_, h, by simp [IUnit.key]⟩
  unfold MotionU.slotUpd
  dsimp only
  rw [hany]
  simp only [↓reduceIte]
  let f1 : UState F × List IUnit → IUnit → UState F × List IUnit := fun acc u =>
    if u.key == k then
      match u.st with
      | .leaving _ => ((MotionU.resumeUnit C acc.1 u).1, acc.2 ++ [(MotionU.resumeUnit C acc.1 u).2])
      | .on => (acc.1, acc.2 ++ [u])
    else (acc.1, acc.2 ++ [u])
  let f2 : UState F × List IUnit → IUnit → UState F × List IUnit := fun acc u =>
    if some u.key == some k then
      match u.st with
      | .on => ((upd acc.1 u.kids).1, acc.2 ++ [u.withKids (upd acc.1 u.kids).2])
      | .leaving _ => (acc.1, acc.2 ++ [u])
    else
      match u.st with
      | .on => ((MotionU.pauseUnit C acc.1 none u).1, acc.2 ++ [(MotionU.pauseUnit C acc.1 none u).2])
      | .leaving _ => (acc.1, acc.2 ++ [u])
  have g1 : ∀ p u, Grow p.1 (f1 p u).1 := by
    intro p u; dsimp only [f1]
    split
    · split
      · exact .resumeUnit C _ _
      · exact .refl _
    · exact .refl _
  have g2 : ∀ p u, Grow p.1 (f2 p u).1 := by
    intro p u; dsimp only [f2]
    split
    · split
      · exact hu _ _
      · exact .refl _
    · split
      · exact .pauseUnit C _ _ _
      · exact .refl _
  have hm : IUnit.mk k .on g kids ∈ (us.foldl f1 (S, [])).2 := by
    refine foldl_out_at f1 _ _ ?_ ?_ h _
    · intro p a hp; dsimp only [f1]
      split
      · split <;> exact List.mem_append_left _ hp
      · exact List.mem_append_left _ hp
    · intro p; simp [f1, IUnit.key, IUnit.st]
  obtain ⟨q, h1, h2⟩ := foldP_at f2 g2 hm ((us.foldl f1 (S, [])).1, [])
  refine ⟨q.1, (Grow.foldP f1 g1 us (S, [])).trans h1, ?_⟩
  have e : (f2 q (IUnit.mk k .on g kids)).1 = (upd q.1 kids).1 := by
    simp [f2, IUnit.key, IUnit.st, IUnit.kids]
  rw [e] at h2
  exact h2

/-! ## Each blocks -/

/-- The third part of `eachUpd`: the items that exist (sec-createeachblock steps 3.d and 3.f). -/
def itemStep (ks : List Nat) (g : Nat) (upd : UState F → Nat → List INode → UState F × List INode)
    (acc : UState F × List IUnit × List Val) (u : IUnit) : UState F × List IUnit × List Val :=
  let (S, out, res) := acc
  if selected ks u then
    match u.st with
    | .leaving _ =>
      let S := match itemEl u.kids with
        | some iid => { S with fixed := S.fixed.filter (· != iid) }
        | none => S
      let (S, u') := resumeUnit C S u
      (S, out ++ [u'], res ++ [u.key])
    | .on =>
      let (S, a) := upd S (u.key.headD 0) u.kids
      (S, out ++ [u.withKids a], res)
  else
    match u.st with
    | .on =>
      let (S, u') := pauseUnit C S (some g) u
      (S, out ++ [u'], res)
    | .leaving _ => (S, out ++ [u], res)

/-- The fourth part of `eachUpd`: the items of new keys (sec-createeachblock step 3.d.vi). -/
def newStep (create : UState F → Nat → UState F × List INode) (acc : UState F × List IUnit) (k : Nat) :
    UState F × List IUnit :=
  let (S, out) := acc
  if out.any (fun u => u.key == [k]) then (S, out)
  else
    let (S, a) := create S k
    (S, out ++ [IUnit.mk [k] .on none a])

theorem itemStep_grow (ks : List Nat) (g : Nat) (upd : UState F → Nat → List INode → UState F × List INode)
    (hu : ∀ S k ns, Grow S (upd S k ns).1) (p : UState F × List IUnit × List Val) (u : IUnit) :
    Grow p.1 (itemStep C ks g upd p u).1 := by
  unfold itemStep
  dsimp only
  split
  · split
    · have a1 : Grow p.1 (match itemEl u.kids with
          | some iid => { p.1 with fixed := p.1.fixed.filter (· != iid) }
          | none => p.1) := by
        split
        · exact .of_eq rfl rfl rfl
        · exact .refl _
      exact a1.trans (.resumeUnit C _ u)
    · exact hu _ _ _
  · split
    · exact .pauseUnit C _ _ _
    · exact .refl _

theorem newStep_grow (create : UState F → Nat → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    (p : UState F × List IUnit) (k : Nat) : Grow p.1 (newStep create p k).1 := by
  unfold newStep
  dsimp only
  split
  · exact .refl _
  · exact hc _ _

theorem pauseUnit_key (S : UState F) (g : Option Nat) : ∀ u : IUnit, (pauseUnit C S g u).2.key = u.key
  | .mk _ _ _ _ => rfl

theorem resumeUnit_key (S : UState F) : ∀ u : IUnit, (resumeUnit C S u).2.key = u.key
  | .mk _ (.leaving _) _ _ => rfl
  | .mk _ .on _ _ => rfl

theorem withKids_key (a : List INode) : ∀ u : IUnit, (u.withKids a).key = u.key
  | .mk _ _ _ _ => rfl

/-- The third part keeps the keys of the items. -/
theorem itemStep_keys (ks : List Nat) (g : Nat) (upd : UState F → Nat → List INode → UState F × List INode) :
    ∀ (us : List IUnit) (p : UState F × List IUnit × List Val),
      (us.foldl (itemStep C ks g upd) p).2.1.map IUnit.key = p.2.1.map IUnit.key ++ us.map IUnit.key
  | [], p => by simp
  | u :: us, p => by
    have h : (itemStep C ks g upd p u).2.1.map IUnit.key = p.2.1.map IUnit.key ++ [u.key] := by
      unfold itemStep
      dsimp only
      split
      · split
        · simp [resumeUnit_key]
        · simp [withKids_key]
      · split
        · simp [pauseUnit_key]
        · simp
    rw [List.foldl_cons, itemStep_keys ks g upd us, h]; simp

/-- An update of an each block is the third part, then the fourth part, between steps that only add. -/
theorem eachUpd_shape (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (us : List IUnit) :
    ∃ (S1 : UState F) (g : Nat), Grow S S1 ∧
      Grow (ks.foldl (newStep create) ((us.foldl (itemStep C ks g upd) (S1, [], [])).1,
        (us.foldl (itemStep C ks g upd) (S1, [], [])).2.1)).1 (eachUpd C S anim oldKs ks create upd us).1 := by
  have h5 : ∀ (oldOn : List Nat) (out : List IUnit) (resumed : List Val) (S : UState F),
      Grow S (match (generalizing := false) anim with
        | some a => ks.foldl (fun S k => match out.find? (fun u => u.key == [k]) with
          | some u => match itemEl u.kids with
            | some iid =>
              if oldOn.contains k && !resumed.contains [k] then
                MotionU.applyAnimation C S iid a (rowTop oldOn k) (rowTop ks k)
              else S
            | none => S
          | none => S) S
        | none => S) := by
    intro oldOn out resumed S
    split
    · refine Grow.fold _ (fun S k => ?_) _ _
      split
      · split
        · exact Grow.ite (fun _ => .applyAnimation C _ _ _ _ _) fun _ => .refl _
        · exact .refl _
      · exact .refl _
    · exact .refl _
  have h2 : ∀ (removed : List IUnit) (S : UState F), Grow S (match (generalizing := false) anim with
      | some _ => removed.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S
      | none => S) := by
    intro removed S
    split
    · refine Grow.fold _ (fun S u => ?_) _ _
      split
      · exact Grow.ite (fun _ => .of_eq rfl rfl rfl) fun _ => .of_eq rfl rfl rfl
      · exact .refl _
    · exact .refl _
  have h1 : ∀ b : Bool, Grow S (if b then S else { S with ngroups := S.ngroups + 1 }) :=
    fun b => Grow.ite (fun _ => .refl _) fun _ => .of_eq rfl rfl rfl
  unfold MotionU.eachUpd
  dsimp only
  exact ⟨_, S.ngroups, (h1 _).trans (h2 _ _), h5 _ _ _ _⟩

/-- An item that stays is updated in a state after the start. -/
theorem eachUpd_in (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    (hu : ∀ S k ns, Grow S (upd S k ns).1) {us : List IUnit} {k : Nat} {g : Option Nat} {kids : List INode}
    (hk : k ∈ ks) (h : IUnit.mk [k] .on g kids ∈ us) :
    ∃ S1, Grow S S1 ∧ Grow (upd S1 k kids).1 (eachUpd C S anim oldKs ks create upd us).1 := by
  obtain ⟨Sa, n, h1, h2⟩ := eachUpd_shape C S anim oldKs ks create upd us
  obtain ⟨q, h3, h4⟩ := foldP_at (itemStep C ks n upd) (itemStep_grow C ks n upd hu) h (Sa, [], [])
  have hs : selected ks (.mk [k] .on g kids) = true := by
    unfold selected; exact List.any_eq_true.mpr ⟨k, hk, by simp [IUnit.key]⟩
  have e : (itemStep C ks n upd q (.mk [k] .on g kids)).1 = (upd q.1 k kids).1 := by
    unfold itemStep; simp [hs, IUnit.key, IUnit.st, IUnit.kids]
  rw [e] at h4
  exact ⟨q.1, h1.trans h3, (h4.trans (.foldP _ (newStep_grow create hc) ks (_, _))).trans h2⟩

theorem newStep_at (create : UState F → Nat → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    {k : Nat} : ∀ (ks : List Nat) (p : UState F × List IUnit), k ∈ ks → p.2.any (fun u => u.key == [k]) = false →
      ∃ S1, Grow p.1 S1 ∧ Grow (create S1 k).1 (ks.foldl (newStep create) p).1
  | j :: ks, p, hk, hn => by
    by_cases e : j = k
    · subst e
      refine ⟨p.1, .refl _, ?_⟩
      have e : (newStep create p j).1 = (create p.1 j).1 := by unfold newStep; simp only [hn]; rfl
      rw [List.foldl_cons, ← e]
      exact .foldP _ (newStep_grow create hc) ks _
    · have hk : k ∈ ks := (List.mem_cons.mp hk).resolve_left (fun h => e h.symm)
      have hn' : (newStep create p j).2.any (fun u => u.key == [k]) = false := by
        unfold newStep
        dsimp only
        split
        · exact hn
        · rw [List.any_append, hn]; simp [IUnit.key, e]
      obtain ⟨S1, h1, h2⟩ := newStep_at create hc ks _ hk hn'
      exact ⟨S1, (newStep_grow create hc p j).trans h1, h2⟩

/-- An item of a new key is created in a state after the start. -/
theorem eachUpd_new (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    (hu : ∀ S k ns, Grow S (upd S k ns).1) {us : List IUnit} {k : Nat}
    (hk : k ∈ ks) (h : us.any (fun u => u.key == [k]) = false) :
    ∃ S1, Grow S S1 ∧ Grow (create S1 k).1 (eachUpd C S anim oldKs ks create upd us).1 := by
  obtain ⟨Sa, n, h1, h2⟩ := eachUpd_shape C S anim oldKs ks create upd us
  have hkeys := itemStep_keys C ks n upd us (Sa, [], [])
  have hn : (us.foldl (itemStep C ks n upd) (Sa, [], [])).2.1.any (fun u => u.key == [k]) = false := by
    have e : ∀ l : List IUnit, l.any (fun u => u.key == [k]) = (l.map IUnit.key).any (· == [k]) := by
      intro l; rw [List.any_map]; rfl
    rw [e, hkeys, List.map_nil, List.nil_append, ← e]; exact h
  obtain ⟨S1, h3, h4⟩ := newStep_at create hc ks (_, _) hk hn
  exact ⟨S1, (h1.trans (.foldP _ (itemStep_grow C ks n upd hu) us (Sa, [], []))).trans h3, h4.trans h2⟩

/-! ## The intros of an update -/

theorem IntrosRun.base {b b' : Nat} {S : UState F} {l : List (Nat × UDir)} (hb : b ≤ b')
    (h : IntrosRun b' S l) : IntrosRun b S l := by
  obtain ⟨ms, h1, h2, h3⟩ := h
  exact ⟨ms, h1, h2, fun m hm => ⟨Nat.le_trans hb (h3 m hm).1, (h3 m hm).2⟩⟩

theorem sel_intros {S S1 : UState F} {ms : List Nat} {l : List (Nat × UDir)} (h : Sel S S1 ms l)
    (hl : ∀ x ∈ l, x.2.isIn = true) (hf : (MotionU.intros C S1 ms).failed = false) :
    IntrosRun S.mgrs.length (MotionU.intros C S1 ms) l := by
  have g := Grow.intros C S1 ms
  refine ⟨ms, names_grow g h.names, h.nodup, fun m hm => ⟨h.lo m hm, intros_run C _ _ ?_ hf m hm⟩⟩
  intro k hk
  have h2 : nameOf S1 k ∈ l.map some := by rw [← h.names]; exact List.mem_map_of_mem hk
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h2
  have h3 := hl x hx
  unfold nameOf at he
  cases h4 : (tags S1)[k]? with
  | none => rw [h4] at he; simp at he
  | some t =>
    rw [h4] at he
    simp only [Option.bind_some] at he
    cases h5 : S1.info[t.1]? with
    | none => rw [h5] at he; simp at he
    | some y =>
      rw [h5] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨t.1, t.2, rfl, by rw [he] at h3; exact h3⟩

theorem not_failed {S S' : UState F} (g : Grow S S') (h : S'.failed = false) : S.failed = false := by
  cases e : S.failed with
  | false => rfl
  | true => rw [g.fl e] at h; cases h

/-- Content created in a state `S1` after `S`, whose result is before `S'`. -/
theorem created_between {S S1 S' : UState F} {path : List Nat} {kids : List UNode} (g1 : Grow S S1)
    (h : S.ie = true)
    (g2 : Grow (MotionU.intros C (MotionU.instL C S1 (some true) path kids).1
      (MotionU.instL C S1 (some true) path kids).2.2) S') (hf : S'.failed = false) :
    IntrosRun S.mgrs.length S' (dueL S.var (some true) kids) := by
  have := created_intros C S1 path kids (g1.ie h) (not_failed g2 hf)
  rw [var_of_env g1.env] at this
  exact (this.grow g2).base g1.mlen

theorem creates_run {σ : Nat → Val} {t : List UNode} {ns : List INode} {d : List (Nat × UDir)}
    (h : Creates σ t ns d) : ∀ (S : UState F) (path : List Nat), S.ie = true → S.var = σ →
      (updL C S path t ns).1.failed = false → IntrosRun S.mgrs.length (updL C S path t ns).1 d := by
  induction h with
  | @next t n restT rest d _ ih =>
    intro S path hie hv hf
    obtain ⟨S1, g, e⟩ : ∃ S1, Grow S S1 ∧
        (updL C S path (t :: restT) (n :: rest)).1 = (updL C S1 path restT rest).1 := by
      have g := Grow.updL C [t] S path [n]
      refine ⟨(updL C S path [t] [n]).1, g, ?_⟩
      obtain ⟨S2, h⟩ := updL_cons C S path t n
      rw [h restT rest, h [] []]
      rw [show updL C S2 path [] [] = (S2, []) from by unfold MotionU.updL; rfl]
    rw [e] at hf ⊢
    exact (ih S1 path (g.ie hie) ((var_of_env g.env).trans hv) hf).base g.mlen
  | @inEl id dirs an td kidsT restT iid ms kids rest d _ ih =>
    intro S path hie hv
    simp only [MotionU.updL]
    intro hf
    have g := Grow.updL C restT (updL C S path kidsT kids).1 path rest
    exact (ih S path hie hv (not_failed g hf)).grow g
  | @newIf id v kidsT restT sc us rest ht hu =>
    intro S path hie hv
    subst hv
    simp only [MotionU.updL, ht, ↓reduceIte]
    intro hf
    refine created_between C (path := path) (.refl S) hie (Grow.trans ?_ (Grow.updL C restT _ path rest)) hf
    exact slotUpd_create C S [1] (fun S _ => (MotionU.intros C (MotionU.instL C S (some true) path kidsT).1
      (MotionU.instL C S (some true) path kidsT).2.2, (MotionU.instL C S (some true) path kidsT).2.1)) _
      (fun S ks => Grow.updL C kidsT S path ks) us hu
  | @inIf id v kidsT restT sc us rest g kids d ht hu _ ih =>
    intro S path hie hv
    subst hv
    simp only [MotionU.updL, ht, ↓reduceIte]
    intro hf
    obtain ⟨S1, g1, g2⟩ := slotUpd_in C S [1] (fun S _ => (MotionU.intros C
      (MotionU.instL C S (some true) path kidsT).1 (MotionU.instL C S (some true) path kidsT).2.2,
      (MotionU.instL C S (some true) path kidsT).2.1)) (fun S ks => updL C S path kidsT ks)
      (fun S ks => Grow.updL C kidsT S path ks) hu
    have g3 := g2.trans (Grow.updL C restT _ path rest)
    exact ((ih S1 path (g1.ie hie) (var_of_env g1.env) (not_failed g3 hf)).grow g3).base g1.mlen
  | @newKey id v kidsT restT sc us rest hu =>
    intro S path hie hv
    subst hv
    simp only [MotionU.updL]
    intro hf
    refine created_between C (path := path ++ [(S.var v).headD 0]) (.refl S) hie (Grow.trans ?_ (Grow.updL C restT _ path rest)) hf
    exact slotUpd_create C S (S.var v) (fun S k => (MotionU.intros C
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).1
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).2.2,
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).2.1)) _
      (fun S1 ks => Grow.updL C kidsT S1 (path ++ [(S.var v).headD 0]) ks) us hu
  | @inKey id v kidsT restT sc us rest g kids d hu _ ih =>
    intro S path hie hv
    subst hv
    simp only [MotionU.updL]
    intro hf
    obtain ⟨S1, g1, g2⟩ := slotUpd_in C S (S.var v) (fun S k => (MotionU.intros C
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).1
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).2.2,
      (MotionU.instL C S (some true) (path ++ [k.headD 0]) kidsT).2.1))
      (fun S1 ks => updL C S1 (path ++ [(S.var v).headD 0]) kidsT ks)
      (fun S1 ks => Grow.updL C kidsT S1 (path ++ [(S.var v).headD 0]) ks) hu
    have g3 := g2.trans (Grow.updL C restT _ path rest)
    exact ((ih S1 _ (g1.ie hie) (var_of_env g1.env) (not_failed g3 hf)).grow g3).base g1.mlen
  | @newItem id v body restT sc us rest k hk hu =>
    intro S path hie hv
    subst hv
    unfold MotionU.updL
    intro hf
    obtain ⟨S1, g1, g2⟩ := eachUpd_new C S _ ((S.view.lookup v).getD (S.var v)) (S.var v)
      (fun S k => (MotionU.intros C (MotionU.instL C S (some true) (path ++ [k]) body).1
        (MotionU.instL C S (some true) (path ++ [k]) body).2.2,
        (MotionU.instL C S (some true) (path ++ [k]) body).2.1))
      (fun S k ks => updL C S (path ++ [k]) body ks)
      (fun S _ => .units C _ body _ S) (fun S _ _ => Grow.updL C body S _ _) hk hu
    exact created_between C g1 hie (g2.trans (Grow.updL C restT _ path rest)) hf
  | @inItem id v body restT sc us rest k g kids d hk hu _ ih =>
    intro S path hie hv
    subst hv
    unfold MotionU.updL
    intro hf
    obtain ⟨S1, g1, g2⟩ := eachUpd_in C S _ ((S.view.lookup v).getD (S.var v)) (S.var v)
      (fun S k => (MotionU.intros C (MotionU.instL C S (some true) (path ++ [k]) body).1
        (MotionU.instL C S (some true) (path ++ [k]) body).2.2,
        (MotionU.instL C S (some true) (path ++ [k]) body).2.1))
      (fun S k ks => updL C S (path ++ [k]) body ks)
      (fun S _ => .units C _ body _ S) (fun S _ _ => Grow.updL C body S _ _) hk hu
    have g3 := g2.trans (Grow.updL C restT _ path rest)
    exact ((ih S1 _ (g1.ie hie) (var_of_env g1.env) (not_failed g3 hf)).grow g3).base g1.mlen
  | @newDyn id v dirs td kidsT restT sc us rest ht hr hu =>
    intro S path hie hv
    subst hv
    have hr' : replaces (S.var v) us = false := hr
    unfold replaces at hr'
    unfold MotionU.updL
    dsimp only
    rw [hr']
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    intro hf
    have hupd : ∀ (S1 : UState F) (ks : List INode), Grow S1 (match firstEl ks with
        | some (iid, ms, kids) =>
          ((MotionU.updL C S1 (path ++ [(S.var v).headD 0]) kidsT kids).1,
            [INode.el iid ms (MotionU.updL C S1 (path ++ [(S.var v).headD 0]) kidsT kids).2])
        | none => (S1, ks)).1 := by
      intro S1 ks
      split
      · exact Grow.updL C kidsT _ _ _
      · exact .refl _
    have g := (slotUpd_create C S (S.var v) (fun S k => (MotionU.intros C
        (MotionU.instL C (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).1 (some true)
          (path ++ [k.headD 0]) kidsT).1
        ((MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.2 ++
          (MotionU.instL C (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
          (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).1 (some true)
          (path ++ [k.headD 0]) kidsT).2.2),
        [INode.el (MotionU.newEl S id (path ++ [k.headD 0]) td).2
          (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
            (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.1
          (MotionU.instL C (MotionU.newMgrs (MotionU.newEl S id (path ++ [k.headD 0]) td).1
            (MotionU.newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).1 (some true)
            (path ++ [k.headD 0]) kidsT).2.1])) _ hupd us hu).trans (Grow.updL C restT _ path rest)
    have h1 := newMgrs_sel hie id (path ++ [(S.var v).headD 0]) td dirs (some true)
    have h2 := instL_due C kidsT _ (some true) (path ++ [(S.var v).headD 0]) h1.ie
    rw [var_of_env h1.env] at h2
    refine (sel_intros C (h1.append h2) ?_ (not_failed g hf)).grow g
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_map, List.mem_filter, played, Bool.and_eq_true] at hx
      obtain ⟨d, h, rfl⟩ := hx
      exact h.2.1
    · exact due_isIn S.var kidsT (some true) x hx
  | @inDyn id v dirs td kidsT restT sc us rest g iid ms kids ks d ht hr hu _ ih =>
    intro S path hie hv
    subst hv
    have hr' : replaces (S.var v) us = false := hr
    unfold replaces at hr'
    unfold MotionU.updL
    dsimp only
    rw [hr']
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    intro hf
    obtain ⟨S1, g1, g2⟩ := slotUpd_in C S (S.var v) _ (fun (S1 : UState F) (ks : List INode) =>
        match firstEl ks with
        | some (iid, ms, kids) =>
          ((MotionU.updL C S1 (path ++ [(S.var v).headD 0]) kidsT kids).1,
            [INode.el iid ms (MotionU.updL C S1 (path ++ [(S.var v).headD 0]) kidsT kids).2])
        | none => (S1, ks)) (by
      intro S1 ks
      split
      · exact Grow.updL C kidsT _ _ _
      · exact .refl _) hu
    have g3 := g2.trans (Grow.updL C restT _ path rest)
    exact ((ih S1 _ (g1.ie hie) (var_of_env g1.env) (not_failed g3 hf)).grow g3).base g1.mlen

/-- ce.lifecycle.no-intro, second part, for every block at any depth: when a flush that writes `w`
    makes a block create content, each directive of the content whose intro plays as usual gets an
    intro run on its new element. `S` is any state, so the intro option of the `mount` that created
    the instance has no effect here. `hf` excludes a transition function that throws. -/
theorem flush_intros {S : UState F} (w : List (Nat × Val)) {d : List (Nat × UDir)}
    (h : Creates (begun S w).var C.prog S.tree d) (hf : (MotionU.flush C S w).failed = false) :
    IntrosRun S.mgrs.length (MotionU.flush C S w) d := by
  cases h0 : S.failed with
  | true =>
    exfalso
    have : (MotionU.flush C S w).failed = true := by
      unfold MotionU.flush
      dsimp only
      simp only [h0, ↓reduceIte]
    rw [hf] at this; cases this
  | false =>
    rw [flush_eq C h0] at hf ⊢
    have g := Grow.finTree C (MotionU.updL C (begun S w) [] C.prog S.tree).1
      (MotionU.updL C (begun S w) [] C.prog S.tree).2
    exact (creates_run C h (begun S w) [] rfl rfl (not_failed g hf)).grow g

/-! ## No other intro -/

/-- `S'` has the same runs as `S`, with their element, manager and direction. -/
def Same (S S' : UState F) : Prop := sigs S' = sigs S

theorem Same.trans {A B D : UState F} (h1 : Same A B) (h2 : Same B D) : Same A D := Eq.trans h2 h1

theorem Same.ite {S A B : UState F} {p : Prop} [Decidable p] (h1 : p → Same S A) (h2 : ¬p → Same S B) :
    Same S (if p then A else B) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem Same.setRun (S : UState F) (r : Nat) (f : URun F → URun F) (h : ∀ x, sig (f x) = sig x) :
    Same S (S.setRun r f) := map_modify_keep sig f h S.runs r

theorem Same.abortRun (S : UState F) (r : Nat) : Same S (abortRun S r) := .setRun _ _ _ (fun _ => rfl)

theorem Same.abortOpt (S : UState F) : ∀ o, Same S (abortOpt S o)
  | none => rfl
  | some r => .abortRun S r

theorem Same.decr (S : UState F) (p : Nat) : Same S (decr S p) := by
  unfold MotionU.decr
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem Same.finishRun (S : UState F) (r : Nat) : Same S (finishRun C S r) := by
  unfold MotionU.finishRun
  split
  · rfl
  · rename_i x _
    dsimp only
    have h2 : Same S (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) := by
      have h1 : Same S (S.setRun r fun x => { x with phase := .fin }) := .setRun _ _ _ (fun _ => rfl)
      split <;> exact h1
    generalize (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) = S2 at h2 ⊢
    refine h2.trans ?_
    split
    · rfl
    · split
      · exact Same.abortRun S2 r
      · split
        · show sigs (match (S2.addLog x.el (.event "introend")).mgr? _ with
            | some y => MotionU.abortOpt (S2.addLog x.el (.event "introend")) y.introRun
            | none => S2.addLog x.el (.event "introend")) = _
          split
          · exact Same.abortOpt (S2.addLog x.el (.event "introend")) _
          · rfl
        · split
          · exact Same.decr (S2.addLog x.el (.event "outroend")) _
          · rfl

theorem Same.startRun (S : UState F) (r : Nat) : Same S (startRun C S r) := by
  unfold MotionU.startRun
  split
  · rfl
  · rename_i x _
    dsimp only
    have h1 : Same S (if x.mgr.isSome then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) := by split <;> rfl
    generalize (if x.mgr.isSome then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = S1 at h1 ⊢
    refine h1.trans ((Same.abortOpt S1 x.cp).trans (Same.ite (fun _ => ?_) fun _ => ?_))
    · exact Same.trans (.setRun _ r _ (by intro _; rfl)) (.finishRun C _ r)
    · exact .setRun _ _ _ (by intro _; rfl)

theorem Same.getConfig (S : UState F) (m : Nat) : Same S (getConfig C S m).1 := by
  unfold MotionU.getConfig
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

/-- RunTransition (sec-runtransition) adds one run and no other. -/
theorem runTransition_one (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool)
    (cp p : Option Nat) : sigs (runTransition C S el m c d i cp p).1 = sigs S ++ [(el, m, i)] := by
  unfold MotionU.runTransition
  dsimp only
  have h0 : sigs (if d then S.addLog el (.deferred i) else S) = sigs S := by split <;> rfl
  generalize (if d then S.addLog el (.deferred i) else S) = S1 at h0 ⊢
  let S2 : UState F := { S1 with runs := S1.runs ++
    [⟨el, m, i, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, p⟩] }
  have e2 : sigs S2 = sigs S ++ [(el, m, i)] := by
    show (S1.runs ++ [_]).map sig = _
    rw [List.map_append, ← h0]; rfl
  have h3 : ∀ S3 : UState F, Same S2 S3 → ∀ (P Q : Bool),
      sigs (if P = true then (MotionU.startRun C S3 S1.runs.length, S1.runs.length)
        else if Q = true then
          ((if (C.cfg c).tick then S3.addLog el (.tick 0) else S3).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (S3, S1.runs.length)).1 = sigs S ++ [(el, m, i)] := by
    intro S3 g P Q
    refine Eq.trans (?_ : _ = sigs S3) (Eq.trans g e2)
    split
    · exact Same.startRun C _ _
    · split
      · refine Same.trans (A := S3) ?_ (.setRun _ _ _ (by intro _; rfl))
        split <;> rfl
      · rfl
  cases cp with
  | none => exact h3 S2 rfl (C.cfg c).immediate (i && true)
  | some q =>
    exact h3 (S2.setRun q fun x => { x with active := false }) (.setRun S2 q _ (by intro _; rfl))
      (C.cfg c).immediate (i && false)

/-- TransitionIn requests no run but an intro run of its manager. -/
theorem transitionIn_only (S : UState F) (m : Nat) :
    ∀ x ∈ sigs (transitionIn C S m), x ∈ sigs S ∨ x.2 = (some m, true) := by
  have same : ∀ {S' : UState F}, Same S S' → ∀ x ∈ sigs S', x ∈ sigs S ∨ x.2 = (some m, true) :=
    fun h x hx => .inl (by rw [← show sigs _ = sigs S from h]; exact hx)
  unfold MotionU.transitionIn
  split
  · exact same rfl
  · split
    · exact same rfl
    · rename_i x _
      dsimp only
      have h1 : Same S { S with inert := S.inert.filter (· != x.el) } := rfl
      generalize ({ S with inert := S.inert.filter (· != x.el) } : UState F) = S1 at h1 ⊢
      split
      · refine same (h1.trans ?_)
        split
        · rename_i r _
          refine (Same.abortRun S1 r).trans ?_
          split
          · split <;> rfl
          · rfl
        · rfl
      · have h2 : Same S1 (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) := by
          split
          · exact .abortOpt _ _
          · rfl
        generalize (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) = S2 at h2 ⊢
        have h3 := (h1.trans h2).trans (Same.getConfig C S2 m)
        split
        · rename_i e; rw [e] at h3; exact same h3
        · rename_i S3 c d e; rw [e] at h3
          intro y hy
          have hy : y ∈ sigs (MotionU.runTransition C S3 x.el (some m) c d true _ none).1 := hy
          rw [runTransition_one, show sigs S3 = sigs S from h3] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact .inl hy
          · simp only [List.mem_singleton] at hy; subst hy; exact .inr rfl

theorem intros_only : ∀ (ms : List Nat) (S : UState F),
    ∀ x ∈ sigs (MotionU.intros C S ms), x ∈ sigs S ∨ ∃ m ∈ ms, x.2 = (some m, true)
  | [], _, x, h => .inl h
  | a :: ms, S, x, h => by
    rcases intros_only ms (transitionIn C S a) x h with h | ⟨m, h1, h2⟩
    · rcases transitionIn_only C S a x h with h | h
      · exact .inl h
      · exact .inr ⟨a, List.mem_cons_self .., h⟩
    · exact .inr ⟨m, List.mem_cons_of_mem _ h1, h2⟩

theorem Same.foldP {A B : Type} (f : UState F × B → A → UState F × B) (h : ∀ p a, Same p.1 (f p a).1) :
    ∀ (l : List A) (p : UState F × B), Same p.1 (l.foldl f p).1
  | [], _ => rfl
  | a :: l, p => (h p a).trans (Same.foldP f h l _)

/-- Instantiation itself requests no run: MaybeScheduleIntro only selects managers. -/
theorem Same.instL : ∀ (t : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    Same S (instL C S inn path t).1
  | [], S, _, _ => by unfold MotionU.instL; rfl
  | .el id dirs _ td kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    exact Same.trans (B := (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs inn).1) rfl
      ((Same.instL kids _ _ _).trans (Same.instL rest _ _ _))
  | .ifb _ v kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Same.trans ?_ (Same.instL rest _ _ _)
    split
    · exact Same.instL kids _ _ _
    · rfl
  | .keyb _ v kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    exact (Same.instL kids _ _ _).trans (Same.instL rest _ _ _)
  | .each _ v body :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Same.trans ?_ (Same.instL rest _ _ _)
    refine Same.foldP _ (fun p k => ?_) (S.var v) (S, [], [])
    exact Same.instL body p.1 _ _
  | .dyn id v dirs td kids :: rest, S, inn, path => by
    simp only [MotionU.instL]
    refine Same.trans ?_ (Same.instL rest _ _ _)
    split
    · exact Same.trans (B := (newMgrs (newEl S id (path ++ [(S.var v).headD 0]) td).1
        (newEl S id (path ++ [(S.var v).headD 0]) td).2 dirs inn).1) rfl (Same.instL kids _ _ _)
    · rfl
  | .later _ :: rest, S, inn, path => by
    simp only [MotionU.instL]; exact Same.instL rest _ _ _
  | .nested :: rest, S, inn, path => by
    simp only [MotionU.instL]
    exact Same.trans (B := { S with ie := if C.restoreAfterNested then S.ie else true }) rfl
      (Same.instL rest _ _ _)

/-- ce.lifecycle.no-intro, second part, the other direction: the creation of content by a block
    requests runs only for the directives of `dueL`: a local directive below a nested block, or an
    `out:` directive, gets no intro. -/
theorem created_only (S : UState F) (path : List Nat) (kids : List UNode) (h : S.ie = true) :
    ∀ x ∈ sigs (MotionU.intros C (MotionU.instL C S (some true) path kids).1
        (MotionU.instL C S (some true) path kids).2.2),
      x ∈ sigs S ∨
        ∃ m, x.2 = (some m, true) ∧ S.mgrs.length ≤ m ∧
          nameOf (MotionU.intros C (MotionU.instL C S (some true) path kids).1
            (MotionU.instL C S (some true) path kids).2.2) m ∈ (dueL S.var (some true) kids).map some := by
  intro x hx
  have h1 := instL_due C kids S (some true) path h
  rcases intros_only C _ _ x hx with hx | ⟨m, hm, e⟩
  · exact .inl (by rw [← show sigs _ = sigs S from Same.instL C kids S (some true) path]; exact hx)
  · refine .inr ⟨m, e, h1.lo m hm, ?_⟩
    rw [← names_grow (Grow.intros C _ _) h1.names]
    exact List.mem_map_of_mem hm

end SvelteElements.Pkg19CustomElements06
