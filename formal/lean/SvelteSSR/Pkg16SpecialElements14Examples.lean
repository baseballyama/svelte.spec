/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: the hypotheses of the theorems hold together, for programs of the command
  `pkg-16-special-elements-14`. Each example uses a theorem, so all of its hypotheses are there.
-/
import SvelteSSR.Pkg16SpecialElements14Server
import SvelteSSR.Pkg16SpecialElements14Hydrate
import SvelteSSR.Pkg16SpecialElements14Command

namespace SvelteSSR.Pkg16SpecialElements14.Examples

open SvelteSSR (DNode Str)
open SvelteSSR.Pkg16SpecialElements14.Cmd (Val Ex host)

/-! ## The server -/

abbrev S := host false
/-- The environment of a component without variables. -/
def ρ0 : Nat → Val := fun _ => S.undef
/-- `transformError` that returns a string. -/
def tf : Val → Except Val Val := fun _ => .ok (.str "T")
/-- `transformError` that throws. -/
def tfThrows : Val → Except Val Val := fun _ => .error (.error "t")
/-- `transformError` that returns a promise. -/
def tfPromise : Val → Except Val Val := fun _ => .ok (.prom true "p" (some (true, "P")))
def boom : T Ex := .expr false (.throw "x")
def content : T Ex := .seq (.box .head (.text ['h'])) (.box (.el ['p']) (.seq (.text ['a']) boom))
def own : Props Ex := { failed := .own 0 }
def snips : Nat → T Ex := fun _ => .seq (.box .title (.text ['t'])) (.expr false (.call 1))
def snipsThrow : Nat → T Ex := fun _ => .expr false (.throw "y")

theorem reach (f : Transform Val) (m : Api.Mode) : In S m f .now .now content ρ0 boom ρ0 := .seqR (o := .ok _) (.box (.seqR (o := .ok _) .here rfl)) rfl

theorem threw (f : Val → Except Val Val) (m : Api.Mode) (s : Nat → T Ex) : bodyR S m (some f) own s content ρ0 = raise .now (.error "x") :=
  In.body S m (some f) (b := own) (ρ := ρ0) rfl (reach _ m) rfl

example (m : Api.Mode) : sem S m none (.bnd { onerror := some (.lit (.fn "h" none)) } snips content) ρ0 = raise .now (.error "x") :=
  no_failed S m none (b := {}) rfl rfl (reach none m) rfl _
example (m : Api.Mode) : (render S m (some tf) (.bnd {} snips content)).2 = .threw (.error "x") := no_failed_render S m (some tf) .here rfl rfl (reach _ m) rfl
example (m : Api.Mode) : (render S m none (.bnd own snips content)).2 = .threw (.error "x") := default_rethrow S m .here rfl rfl (reach _ m) rfl
example : ∃ o, S.marker (.str "T") = .ok o ∧ sem S .sync (some tf) (.bnd own snips content) ρ0 =
    (sem S .sync (some tf) (snips 0) (upd (upd ρ0 0 (.str "T")) 1 .noop)).map (·.mark o) :=
  ⟨_, rfl, failed_shown S .sync (b := own) (f := tf) (late := false) rfl rfl (reach _ _) rfl rfl (.value rfl) rfl⟩
example : ∃ o, sem S .async (some tf) (.bnd own snips (.bnd {} snips content)) ρ0 = (sem S .async (some tf) (snips 0) (params own ρ0 (.str "T") .noop)).map (·.mark o) :=
  ⟨_, nested S .async (b0 := own) (b1 := {}) (f := tf) (late := false) rfl rfl .here rfl rfl (reach _ _) rfl rfl (.value rfl) rfl⟩
example : ∃ h, sem S .async (some tf) (.bnd own snips content) ρ0 = .later (.ok h) ∧ h.head = [] ∧ h.titles = [[.text ['t']]] := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hs, h1, h2, h3, -⟩ := failed_head S .async (b := own) (snips := snips) (late := false) rfl rfl (reach (some tf) _) rfl rfl (.value rfl) rfl rfl
  cases h1
  exact ⟨h2, h3⟩
example : (render S .sync (some tf) (.bnd own snipsThrow content)).2 = .threw (.error "y") :=
  failed_throws_render S .sync (b := own) (f := tf) (late := false) rfl (threw _ _ _) rfl (.value rfl) rfl (r := .now) rfl .here
example : ∃ o, sem S .sync (some tf) (.bnd own snips (.bnd own snipsThrow content)) ρ0 = (sem S .sync (some tf) (snips 0) (params own ρ0 (.str "T") .noop)).map (·.mark o) :=
  ⟨_, failed_throws_outer S .sync (b0 := own) (b := own) (f := tf) (late := false) (late0 := false) (r := .now) rfl (threw _ _ _) rfl (.value rfl) rfl rfl rfl rfl .here rfl (.value rfl) rfl⟩
example : (render S .sync (some tfThrows) (.bnd own snips content)).2 = .threw (.error "t") :=
  transform_throws_render S .sync (b := own) (fv := .snip 0) (f := tfThrows) rfl (by simp) (threw _ _ _) (.inl ⟨rfl, rfl⟩) .here
example : (render S .sync (some tfPromise) (.bnd own snips content)).2 = .threw (.code "await_invalid") :=
  transform_throws_render S .sync (b := own) (fv := .snip 0) (f := tfPromise) rfl (by simp) (threw _ _ _) (.inr ⟨_, rfl, .invalid rfl rfl⟩) .here
example : sem S .async (some tfPromise) (.bnd own snips content) ρ0 = .later (failR S .async (some tfPromise) own snips ρ0 (.snip 0) (.str "P")).flat :=
  (transform_promise S (b := own) (fv := .snip 0) (f := tfPromise) (e := .error "x") rfl (by simp) rfl).1 _ rfl (threw _ _ _)

/-! ## The client -/

/-- The host of the client, with a parser for one marker. -/
def K : Host Ex Val := { host true with parse := fun m => if m = ['[', '?', 'v'] then some (.str "v") else none }
def h1 : Val := .fn "h" none
/-- A boundary with `onerror` and a `failed` snippet, whose content logs. -/
def fb : CProps Val := { onerror := h1, failed := .snip 0, pending := .undef }
/-- A boundary with a `pending` snippet. -/
def pb : CProps Val := { onerror := .undef, failed := .undef, pending := .snip 0 }
/-- The boundary with the hydrated `failed` snippet is in another one that is able to handle errors. -/
def prog : C Ex Val := .bnd fb (fun _ => .text ['g']) (.el ['p'] (.bnd fb (fun _ => .text ['f']) (.expr false (.say "content" (.lit (.str "c"))))))
def page : List (DNode Unit) := [.comment mC, .element .html ['p'] [] [] [.comment ['[', '?', 'v'], .text ['f'], .comment mE], .comment mE, .comment mE]

/-- `failed_onerror`, with all its hypotheses: one call, with the value of the marker, for any later operations. -/
example (ops : List (Op Val)) : ∃ i, calls 0 (runOps K .ok ((hydrate K none prog (.comment mC :: page)).state i) (.micro 0 :: ops)).log = [.onerror h1 (.str "v") 0] :=
  ⟨_, failed_onerror (snips := fun _ => .text ['f']) (cs := .expr false (.say "content" (.lit (.str "c")))) .ok none (rfl : rootOf (claim K prog K.env0 page 0).2.2 = .ok _)
    (.main (fun _ h => by cases h) (.el .here)) (by decide) (by decide) rfl rfl
    ⟨fun _ _ => ⟨⟨rfl, trivial, trivial⟩, trivial⟩, ⟨fun _ h => (by cases h), trivial, trivial⟩, trivial⟩ 0 _ (.inl rfl) ops⟩

/-- A missing element in nested boundaries that are able to handle errors: a mismatch. -/
example : (hydrate K (some false) prog [.comment mC, .comment mC, .text ['x'], .comment mE, .comment mE]).out = .threw (.svelte "hydration_failed") ["hydration_mismatch"] :=
  (mismatch (H := K) (some false) (t := prog) (.main trivial .here) rfl).2.1 rfl

/-- A user exception in a boundary that is not able to handle errors, in one that is. -/
example : (claim K (.bnd fb (fun _ => .nil) (.bnd pb (fun _ => .nil) (.expr false (.throw "x")))) K.env0 [.comment mC, .comment mC, .text ['x'], .comment mE, .comment mE] 0).2.2 =
    .ok (.bnd ⟨fb, fun _ => .nil, .bnd pb (fun _ => .nil) (.expr false (.throw "x")), K.env0⟩ (.fail (.error "x")) .nil .nil) [] :=
  (user_exception (H := K) (b := fb) (snips := fun _ => .nil) (cs := .bnd pb (fun _ => .nil) (.expr false (.throw "x"))) rfl (.main (K := fun d _ => K.able d.b = false) rfl .here) rfl rfl).1

/-- The content of a boundary with a `pending` snippet: without async work, and with it. -/
def sleepy (cs : C Ex Val) : Bnd Ex Val := ⟨pb, fun _ => .text ['w'], cs, K.env0⟩
def later : Ex := .lit (.prom true "p" (some (true, "P")))

example : (claim K (.bnd pb (fun _ => .text ['w']) (.text ['c'])) K.env0 [.comment mP, .text ['w'], .comment mE] 0).2.2 = .ok (.bnd (sleepy (.text ['c'])) .load (.text true ['w']) .nil) [] := by
  have h := (claim_pending (H := K) (b := pb) (snips := fun _ => .text ['w']) (.text ['c']) (ρ := K.env0) (Y := [.text ['w'], .comment mE]) (n := 0) (k := 0) rfl rfl).1
  rw [h]; rfl
example : (round K .ok false (.bnd (sleepy (.text ['c'])) .load (.text true ['w']) .nil) 0).inst = .bnd (sleepy (.text ['c'])) .main (.text false ['c']) .nil :=
  ((load_step K .ok false (sleepy (.text ['c'])) (.text true ['w']) 0 (fun h => by cases h) rfl).2.1 rfl).1
example : (round K .ok false (.bnd (sleepy (.expr true later)) .load (.text true ['w']) .nil) 0).inst =
    .bnd (sleepy (.expr true later)) .apart (.text true ['w']) (.run false [] (.ok (.prom true "p" (some (true, "P"))))) :=
  ((load_step K .ok false (sleepy (.expr true later)) (.text true ['w']) 0 (fun h => by cases h) rfl).2.2 rfl).1
/-- The promise settles, and the next round shows the content. -/
example : Shown (runOps K .ok ⟨.bnd (sleepy (.expr true later)) .load (.text true ['w']) .nil, 0, [], []⟩ ([.micro 0, .settle fun _ => true] ++ [.flush 0])).inst :=
  pending_shown K .ok _ _ 0 _ (.inr rfl) ⟨trivial, trivial⟩
example : Ends K (fun _ => true) (.bnd (sleepy (.expr true later)) .apart (.text true ['w']) (.run false [] (.ok (.prom true "p" (some (true, "P")))))) := ⟨trivial, rfl, trivial⟩
example : (round K .ok false (.bnd (sleepy (.expr true later)) .apart (.text true ['w']) (.text false ['P'])) 0).inst = .bnd (sleepy (.expr true later)) .main (.text false ['P']) .nil :=
  ((apart_step K .ok false (sleepy (.expr true later)) (.text true ['w']) (.text false ['P']) 0 rfl).1 rfl).1

end SvelteSSR.Pkg16SpecialElements14.Examples
