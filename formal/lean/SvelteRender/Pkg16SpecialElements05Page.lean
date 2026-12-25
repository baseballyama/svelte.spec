/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: the programs that `svelte-model window-bindings`
  runs, and the proof that they are well formed, so every theorem of
  `Pkg16SpecialElements05Reqs.lean` speaks about them (`Page.wf`).

  A page is a component with bindings of `svelte:window` and `svelte:document`, each to a variable
  of its own, text nodes that show variables, effects of its script `$effect(() => { if (x !== undefined) y = x; })`, which
  are created after the template (sec-createusereffect), and effects `$effect(() => { y = untrack(() => x); })`
  of a child component. The order of the latter and of the effects of a scroll binding is implementation-defined (Annex E);
  the generated tests use them for the variables of read-only bindings only, for which it makes no difference.
  The host leaves the window where `scrollTo` says, and `busy` is the 100 milliseconds of the reference.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements05Reqs

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity

/-- A page: the bindings (a property and a variable), the variables that the text nodes show, and
    the effects that copy a variable, when it is not undefined, to another (`cps`), and those that
    record in a variable the value that another has when they run, once (`fs`). -/
structure Page where
  bs : List (HProp × Nat)
  txs : List Nat := []
  cps : List (Nat × Nat) := []
  fs : List (Nat × Nat) := []
  deriving Repr

/-- `$effect(() => { if (x !== undefined) y = x; })`. -/
def copyEff (x y : Nat) : Eff W :=
  .read (.src (var x)) fun w => if w = .val .undef then .done else .write (var y) w .done

/-- `$effect(() => { y = untrack(() => x); })`. -/
def firstEff (x y : Nat) : Eff W :=
  .readU (.src (var x)) fun w => .write (var y) w .done

namespace Page
variable (P : Page)

/-- The effects of the program: the records and the copies. -/
def progs : List (Eff W) := P.fs.map (fun c => firstEff c.1 c.2) ++ P.cps.map (fun c => copyEff c.1 c.2)

/-- Their number. -/
def nP : Nat := P.progs.length

/-- The binding `k`. -/
def bnd (k : Nat) : Bnd :=
  let q := (P.bs[k]?).getD (.innerWidth, 0)
  { p := q.1, x := q.2, inst := 0, r := 1 + 2 * k, u := 2 + 2 * k }

/-- The number of effects: the instance, two for each binding, the text nodes and the effects of the program. -/
def size : Nat := 1 + 2 * P.bs.length + P.txs.length + P.nP

/-- The roles: 0 is the instance; `1 + 2k` and `2 + 2k` are the effects of the scroll binding `k`; then
    the text nodes and the effects of the program. -/
def role (e : Nat) : Role :=
  if e = 0 then .elem
  else if e ≤ 2 * P.bs.length then
    if (P.bnd ((e - 1) / 2)).p.isScroll then
      if (e - 1) % 2 = 0 then .scr ((e - 1) / 2) else .usr ((e - 1) / 2)
    else .prog
  else if e - (1 + 2 * P.bs.length) < P.txs.length then
    .txt (e - (1 + 2 * P.bs.length)) (P.txs[e - (1 + 2 * P.bs.length)]?.getD 0)
  else .prog

/-- The effects of the program. -/
def eff (e : Nat) : Eff W := (P.progs[e - (1 + 2 * P.bs.length + P.txs.length)]?).getD .done

/-- The program of the machine. -/
def app : App where
  G := { fn := fun _ => .pure (.val .undef), eff := P.eff, nEff := P.size,
         parent := fun e => if e = 0 ∨ P.size ≤ e then none else some 0 }
  nB := P.bs.length
  b := P.bnd
  role := P.role
  busy := 100
  land := fun _ t => t

/-- Whether the bindings have distinct variables. -/
def ok : Bool := decide ((P.bs.map (·.2)).Nodup)

/-- What the effects of the program write: the targets of the copies and of the records. -/
theorem eff_writes (Q : Nat → W → Prop) (h : ∀ x y w, (x, y) ∈ P.cps → w ≠ .val .undef → Q (var y) w)
    (h' : ∀ x y w, (x, y) ∈ P.fs → Q (var y) w) (e : Nat) : Writes Q (P.eff e) := by
  unfold eff
  cases he : P.progs[e - (1 + 2 * P.bs.length + P.txs.length)]? with
  | none => trivial
  | some f =>
    have hm : f ∈ P.progs := List.mem_of_getElem? he
    simp only [Option.getD_some]
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨x, y⟩, hc, rfl⟩ := List.mem_map.mp hm
      exact fun w => ⟨h' x y w hc, trivial⟩
    · obtain ⟨⟨x, y⟩, hc, rfl⟩ := List.mem_map.mp hm
      intro w
      show Writes Q (if w = .val .undef then .done else .write (var y) w .done)
      split
      · trivial
      · rename_i hw; exact ⟨h x y w hc hw, trivial⟩

theorem only (Q : Nat → W → Prop) (h : ∀ x y w, (x, y) ∈ P.cps → w ≠ .val .undef → Q (var y) w)
    (h' : ∀ x y w, (x, y) ∈ P.fs → Q (var y) w) : P.app.Only Q :=
  ⟨fun e _ => P.eff_writes Q h h' e, fun _ _ _ _ h => by cases h⟩

/-- **The pages are well-formed programs.** -/
theorem wf (h : P.ok = true) : P.app.WF where
  acyclic := fun _ => trivial
  std := ⟨rfl, fun _ v w h _ _ => of_decide_eq_true h⟩
  eq := fun _ v w h => of_decide_eq_true h
  user := P.only _ (fun _ y _ _ _ => by simp [IsVar, var]) (fun _ y _ _ => by simp [IsVar, var])
  inst := fun k _ => ⟨by simp [app, bnd, role], by simp only [app, bnd, size]; omega⟩
  inj := by
    intro k k' hk hk' hx
    have hn : (P.bs.map (·.2)).Nodup := of_decide_eq_true h
    have hk : k < P.bs.length := hk
    have hk' : k' < P.bs.length := hk'
    simp only [app, bnd, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.getD_some] at hx
    exact (List.Nodup.getElem_inj hn (hi := by simpa using hk) (hj := by simpa using hk')).mp
      (by simpa using hx)
  scr := by
    intro e k he
    simp only [app, role] at he
    repeat' split at he
    all_goals first | (cases he; done) | skip
    cases he
    rename_i h1 h2 h3 h4
    exact ⟨by show _ < P.bs.length; omega, h3, by show e = 1 + 2 * _; omega⟩
  usr := by
    intro e k he
    simp only [app, role] at he
    repeat' split at he
    all_goals first | (cases he; done) | skip
    cases he
    rename_i h1 h2 h3 h4
    exact ⟨by show _ < P.bs.length; omega, h3, by show e = 2 + 2 * _; omega⟩
  r := by
    intro k hk hs
    have hk : k < P.bs.length := hk
    have e1 : (1 + 2 * k - 1) / 2 = k := by omega
    refine ⟨?_, ?_, by show 0 < 1 + 2 * k; omega, by show 1 + 2 * k < P.size; unfold size; omega⟩
    · show P.role (1 + 2 * k) = _
      unfold role
      rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, ite_eq_left (by exact hs),
        ite_eq_left (by omega)]
    · show (if 1 + 2 * k = 0 ∨ P.size ≤ 1 + 2 * k then none else some 0) = some 0
      rw [ite_eq_right (by unfold size; omega)]
  u := by
    intro k hk hs
    have hk : k < P.bs.length := hk
    have e1 : (2 + 2 * k - 1) / 2 = k := by omega
    refine ⟨?_, ?_, by show 0 < 2 + 2 * k; omega, by show 2 + 2 * k < P.size; unfold size; omega⟩
    · show P.role (2 + 2 * k) = _
      unfold role
      rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, ite_eq_left (by exact hs),
        ite_eq_right (by omega)]
    · show (if 2 + 2 * k = 0 ∨ P.size ≤ 2 + 2 * k then none else some 0) = some 0
      rw [ite_eq_right (by unfold size; omega)]
  txt := by
    have key : ∀ e j i, P.role e = .txt j i → e = j + (1 + 2 * P.bs.length) := by
      intro e j i he
      unfold role at he
      repeat' split at he
      all_goals first | (cases he; done) | skip
      cases he; omega
    intro e e' j i i' he he'
    rw [key e j i he, key e' j i' he']
  leaf := by
    intro e p he
    simp only [app] at he
    split at he
    · cases he
    · cases he; exact .inr (by simp [app, role])
  busy := by show 0 < 100; omega

end Page

end SvelteRender.Pkg16SpecialElements05
