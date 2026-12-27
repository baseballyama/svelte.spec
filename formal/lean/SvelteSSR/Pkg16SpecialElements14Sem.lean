/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: how the rendering of a template ends, in terms of its parts
  (sec-svelte-boundary-server, sec-ssr-construct-output).

  `sem` is the end of `create` followed by `collect`, without the log: an exception that `create` throws
  (`Res.now`), or what `collect` ends with (`Res.later`). The equations `sem_*` follow the definitions of
  `Pkg16SpecialElements14.lean`; the theorems about the requirements are in `Pkg16SpecialElements14Server.lean`.
-/
import SvelteSSR.Pkg16SpecialElements14

namespace SvelteSSR.Pkg16SpecialElements14

open SvelteSSR (DNode Str)
open SvelteSSR.Api (Mode)

set_option linter.unusedSectionVars false

variable {X V : Type}

/-- How a piece of content ends: with an exception while the template runs from top to bottom, or in the second part of the
    render (sec-svelte-boundary-server step 4 distinguishes the two). -/
inductive Res (V : Type) where
  | now (e : V)
  | later (o : Out V)

/-- The end of what `create` has made. -/
def Made.res (m : Made V) : Res V :=
  match m.2 with
  | .error e => .now e
  | .ok p => .later (collect p).2

/-- The end of a template in the environment `ρ`. -/
def sem (H : Host X V) (m : Mode) (tf : Transform V) (t : T X) (ρ : Nat → V) : Res V := (create H m tf t ρ).res

/-- The end after a wait: an exception is then one of the second part. -/
def Res.flat : Res V → Out V
  | .now e => .threw e
  | .later o => o

/-- The same end with other HTML. -/
def Out.map (f : Html → Html) (o : Out V) : Out V := o.andThen fun h => .ok (f h)

/-- The same end with other HTML. -/
def Res.map (f : Html → Html) : Res V → Res V
  | .now e => .now e
  | .later o => .later (o.map f)

/-- Two pieces in document order (async.ssr.order): the second runs before the render waits for the first. -/
def Res.join : Res V → Res V → Res V
  | .now e, _ => .now e
  | .later _, .now e => .now e
  | .later o, .later o' => .later (o.andThen fun h => o'.andThen fun h' => .ok (h.app h'))

/-- The end of work that waits. -/
def Settle.out (s : Settle V) (k : V → Out V) : Out V :=
  match s with
  | .never => .never
  | .done (.ok v) => k v
  | .done (.error e) => .threw e

/-- The end of work that depends on a value that is awaited. -/
def Host.awaitR (H : Host X V) (v : V) (k : V → Out V) : Out V :=
  match H.thn v with
  | .none => k v
  | .promise s => s.out k
  | .other s => s.out k

/-- The end of content that depends on an expression. -/
def Host.nodeR (H : Host X V) (m : Mode) (aw : Bool) (x : X) (ρ : Nat → V) (k : V → Res V) : Res V :=
  match aw, m, (H.eval x ρ).2 with
  | false, _, .ok v => k v
  | false, _, .error e => .now e
  | true, .sync, _ => .now (H.err "await_invalid")
  | true, .async, .ok v => .later (H.awaitR v fun u => (k u).flat)
  | true, .async, .error e => .later (.threw e)

@[simp] theorem res_after (l : List (Ev V)) (m : Made V) : (Made.after l m).res = m.res := rfl

theorem andThen_snd (a : List (Ev V) × Out V) (f : Html → List (Ev V) × Out V) :
    (thenC a f).2 = a.2.andThen fun h => (f h).2 := by
  obtain ⟨l, o⟩ := a
  cases o <;> rfl

theorem collect_late (m : Made V) : (collect m.late).2 = m.res.flat := by
  obtain ⟨l, r⟩ := m
  cases r <;> rfl

theorem collect_wait (s : Settle V) (k : V → Piece V) :
    (collect (.wait s k)).2 = s.out fun v => (collect (k v)).2 := by
  cases s with
  | never => rfl
  | done r => cases r <;> rfl

theorem collect_await (H : Host X V) (v : V) (k : V → Piece V) :
    (collect (H.await v k)).2 = H.awaitR v fun u => (collect (k u)).2 := by
  unfold Host.await Host.awaitR
  cases H.thn v <;> simp only [collect_wait]

theorem res_map_box (w : Box) (m : Made V) : (m.map (.box w)).res = m.res.map w.apply := by
  obtain ⟨l, r⟩ := m
  cases r with
  | error e => rfl
  | ok p => simp only [Made.map, Made.res, Res.map, Out.map, collect, andThen_snd]

theorem res_map_mark (o : Str) (m : Made V) : (m.map (.mark o)).res = m.res.map (·.mark o) := by
  obtain ⟨l, r⟩ := m
  cases r with
  | error e => rfl
  | ok p => simp only [Made.map, Made.res, Res.map, Out.map, collect, andThen_snd]

theorem res_node (H : Host X V) (m : Mode) (aw : Bool) (x : X) (ρ : Nat → V) (k : V → Made V) :
    (H.node m aw x ρ k).res = H.nodeR m aw x ρ fun v => (k v).res := by
  unfold Host.node Host.nodeR
  obtain ⟨l, r⟩ := H.eval x ρ
  cases aw <;> cases m <;> cases r <;>
    simp only [Made.res, collect_await, collect_late] <;> rfl

section
variable (H : Host X V) (m : Mode) (tf : Transform V)

theorem sem_seq (a b : T X) (ρ : Nat → V) : sem H m tf (.seq a b) ρ = (sem H m tf a ρ).join (sem H m tf b ρ) := by
  unfold sem
  simp only [create]
  obtain ⟨l, r⟩ := create H m tf a ρ
  obtain ⟨l', r'⟩ := create H m tf b ρ
  cases r with
  | error e => rfl
  | ok p =>
    cases r' with
    | error e => rfl
    | ok p' => simp only [Made.after, Made.map, Made.res, Res.join, collect, andThen_snd]

/-- The end of a text. -/
def Host.textR (v : V) : Res V := (H.textOf v).res

theorem sem_expr (aw : Bool) (x : X) (ρ : Nat → V) : sem H m tf (.expr aw x) ρ = H.nodeR m aw x ρ H.textR :=
  res_node ..

/-- The end of the branch of an `{#if}` block for the value `v`. -/
def branchR (c a : Res V) (v : V) : Res V := if H.truthy v then c.map (·.mark mC) else a.map (·.mark mP)

theorem sem_ifb (aw : Bool) (x : X) (c a : T X) (ρ : Nat → V) :
    sem H m tf (.ifb aw x c a) ρ = H.nodeR m aw x ρ (branchR H (sem H m tf c ρ) (sem H m tf a ρ)) := by
  unfold sem
  simp only [create, res_node]
  congr
  funext v
  unfold branchR
  split <;> exact res_map_mark ..

theorem sem_box (w : Box) (cs : T X) (ρ : Nat → V) : sem H m tf (.box w cs) ρ = (sem H m tf cs ρ).map w.apply :=
  res_map_box ..

theorem sem_comp (ss : List (Nat × X)) (t : T X) (ρ : Nat → V) :
    sem H m tf (.comp ss t) ρ = match (script H ss ρ).2 with
      | .ok ρ' => sem H m tf t ρ'
      | .error e => .now e := by
  unfold sem
  simp only [create]
  obtain ⟨l, r⟩ := script H ss ρ
  cases r <;> rfl

/-- The end of the `failed` snippet with the value `v` (`showFailed`). -/
def showR (snip : Nat → V → Res V) (fv : PVal V) (v : V) : Res V :=
  match H.marker v, fv with
  | .error e, _ => .now e
  | .ok o, .snip i => (snip i v).map (·.mark o)
  | .ok _, .junk f => .now (H.notFn f)
  | .ok _, .absent => .now (H.notFn H.undef)

theorem res_show (snip : Nat → V → Made V) (fv : PVal V) (v : V) :
    (showFailed H snip fv v).res = showR H (fun i v => (snip i v).res) fv v := by
  unfold showFailed showR
  cases H.marker v with
  | error e => rfl
  | ok o => cases fv <;> first | rfl | exact res_map_mark ..

/-- What a boundary that can handle an exception makes of the exception `e` that its content throws while it is created
    (`handled`). -/
def nowR (f : V → Except V V) (show' : V → Res V) (e : V) : Res V :=
  match f e with
  | .error e' => .now e'
  | .ok v => match H.thn v, m with
    | .promise _, .sync => .now (H.err "await_invalid")
    | .promise s, .async => .later (s.out fun u => (show' u).flat)
    | _, _ => show' v

/-- What it makes of an exception of asynchronous content. -/
def laterR (f : V → Except V V) (show' : V → Res V) (e : V) : Out V :=
  match f e with
  | .error e' => .threw e'
  | .ok v => H.awaitR v fun u => (show' u).flat

/-- The end of a boundary whose content ends with `c` (`handled`). -/
def handledR (show' : V → Res V) (fv : PVal V) (c : Res V) : Res V :=
  match fv, tf, c with
  | .absent, _, c => c
  | _, none, c => c
  | _, some f, .now e => nowR H m f show' e
  | _, some f, .later (.threw e) => .later (laterR H f show' e)
  | _, some _, .later o => .later o

theorem res_now (snip : Nat → V → Made V) (fv : PVal V) (f : V → Except V V) (e : V) :
    Made.res (match f e with
      | .error e' => ([], .error e')
      | .ok v => match H.thn v, m with
        | .promise _, .sync => ([], .error (H.err "await_invalid"))
        | .promise s, .async => ([], .ok (.wait s fun u => (showFailed H snip fv u).late))
        | _, _ => showFailed H snip fv v) = nowR H m f (showR H (fun i v => (snip i v).res) fv) e := by
  unfold nowR
  cases f e with
  | error e' => rfl
  | ok v =>
    have h := res_show H snip fv v
    have h' : ∀ s : Settle V, Made.res ([], .ok (.wait s fun u => (showFailed H snip fv u).late)) =
        .later (s.out fun u => (showR H (fun i v => (snip i v).res) fv u).flat) := by
      intro s
      show Res.later (collect _).2 = _
      simp only [collect_wait, collect_late, res_show]
    simp only
    rcases H.thn v with _ | s | s <;> cases m <;> first | exact h | exact h' s | rfl

theorem collect_later (snip : Nat → V → Made V) (fv : PVal V) (f : V → Except V V) (e : V) :
    (collect (.act [.transform e] (match f e with
      | .error e' => .fail e'
      | .ok v => H.await v fun u => (showFailed H snip fv u).late))).2 =
      laterR H f (showR H (fun i v => (snip i v).res) fv) e := by
  unfold laterR
  cases f e with
  | error e' => rfl
  | ok v => simp only [collect, collect_await, collect_late, res_show]

theorem res_handled (snip : Nat → V → Made V) (fv : PVal V) (c : Made V) :
    (handled H m tf snip fv c).res = handledR H m tf (showR H (fun i v => (snip i v).res) fv) fv c.res := by
  obtain ⟨l, r⟩ := c
  have key : ∀ (f : V → Except V V) (p : Piece V) (g : V → Piece V),
      (∀ e, (collect (g e)).2 = laterR H f (showR H (fun i v => (snip i v).res) fv) e) → fv ≠ .absent →
      Res.later (collect (.guard p g)).2 =
        handledR H m (some f) (showR H (fun i v => (snip i v).res) fv) fv (.later (collect p).2) := by
    intro f p g hg hf
    simp only [collect]
    rcases collect p with ⟨l', o⟩
    cases fv with
    | absent => exact absurd rfl hf
    | _ => cases o <;> simp only [handledR, hg]
  cases fv with
  | absent => cases tf <;> rfl
  | _ =>
    cases tf with
    | none => rfl
    | some f =>
      cases r with
      | error e => exact res_now H m snip _ f e
      | ok p => exact key f p _ (collect_later H snip _ f) (by simp)

/-- The end of what is inside a boundary (`inside`). -/
def insideR (snip : Nat → Res V) (cs : Res V) : Except V (PVal V) → Res V
  | .error e => .now e
  | .ok .absent => cs.map (·.mark mC)
  | .ok (.snip i) => (snip i).map (·.mark mP)
  | .ok (.junk v) => .now (H.notFn v)

/-- The end of the `failed` snippet of the boundary with the value `v`. -/
def failR (b : Props X) (snips : Nat → T X) (ρ : Nat → V) (fv : PVal V) (v : V) : Res V :=
  showR H (fun i v => sem H m tf (snips i) (params b ρ v H.noop)) fv v

/-- The end of what is inside the boundary. -/
def bodyR (b : Props X) (snips : Nat → T X) (cs : T X) (ρ : Nat → V) : Res V :=
  insideR H (fun i => sem H m tf (snips i) ρ) (sem H m tf cs ρ) (H.source ρ b.pending).2

theorem sem_bnd (b : Props X) (snips : Nat → T X) (cs : T X) (ρ : Nat → V) :
    sem H m tf (.bnd b snips cs) ρ = match (H.source ρ b.failed).2 with
      | .error e => .now e
      | .ok fv => handledR H m tf (failR H m tf b snips ρ fv) fv (bodyR H m tf b snips cs ρ) := by
  unfold sem failR bodyR
  simp only [create]
  obtain ⟨l, r⟩ := H.source ρ b.failed
  cases r with
  | error e => rfl
  | ok fv =>
    simp only [res_after, res_handled]
    congr
    obtain ⟨l', r'⟩ := H.source ρ b.pending
    cases r' with
    | error e => rfl
    | ok pv => cases pv <;> simp only [res_after, inside, insideR] <;> first | rfl | exact res_map_mark ..

/-- The result of a render in terms of the end of its template. -/
theorem render_sem (t : T X) : (render H m tf t).2 = ((sem H m tf t fun _ => H.undef).flat).result := by
  unfold render sem Made.res
  rcases create H m tf t fun _ => H.undef with ⟨l, _ | p⟩ <;> rfl

end

end SvelteSSR.Pkg16SpecialElements14
