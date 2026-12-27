/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the instances of a template with const tags
  (`SvelteRender/Pkg10TemplateTags11.lean`, `upN`) are those of a template without a store.

  * `Pi`, `puN`: the rendering in which each const tag is evaluated for the present values, each time a name is
    read (`scopeP`): no cells, versions, dependencies or caches;
  * `up_spec`: `upN` creates and updates the instance that `puN` gives, or throws what `puN` throws, after any
    reads and assignments.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Scopes

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat out truthy referenceError noSlot)

set_option autoImplicit false

/-! ## Rendering without a store -/

/-- An instance without scopes. -/
inductive Pi where
  | text (s : String)
  | el (tag : String) (f : Pi)
  | none
  | ifb (b : Bool) (f : Pi)
  | each (items : List Pi)
  | item (f : Pi)
  | comp (fs : List Pi)
  | boundary (failed : Bool) (f : Pi)
  | frag (kids : List Pi)

mutual
/-- The HTML of an instance. -/
def viewP : Pi → String
  | .text s => s
  | .el tag f => "<" ++ tag ++ ">" ++ viewP f ++ "</" ++ tag ++ ">"
  | .none => ""
  | .ifb _ f | .item f | .boundary _ f => viewP f
  | .each fs | .comp fs | .frag fs => viewPL fs
/-- `viewP` for a list. -/
def viewPL : List Pi → String
  | [] => ""
  | x :: xs => viewP x ++ viewPL xs
end

mutual
/-- An instance without its scopes. -/
def erase : In → Pi
  | .text s => .text s
  | .el tag f => .el tag (erase f)
  | .none => .none
  | .ifb b f => .ifb b (erase f)
  | .each fs => .each (eraseL fs)
  | .item _ f => .item (erase f)
  | .comp fs => .comp (eraseL fs)
  | .boundary b f => .boundary b (erase f)
  | .frag _ fs => .frag (eraseL fs)
/-- `erase` for a list. -/
def eraseL : List In → List Pi
  | [] => []
  | x :: xs => erase x :: eraseL xs
end

mutual
theorem viewP_erase : ∀ i : In, viewP (erase i) = view i
  | .text _ | .none => by simp only [erase, viewP, view]
  | .el _ f | .ifb _ f | .item _ f | .boundary _ f => by simp only [erase, viewP, view, viewP_erase f]
  | .each fs | .comp fs | .frag _ fs => by simp only [erase, viewP, view, viewPL_erase fs]
theorem viewPL_erase : ∀ is : List In, viewPL (eraseL is) = viewL is
  | [] => by simp only [eraseL, viewPL, viewL]
  | i :: is => by simp only [eraseL, viewPL, viewL, viewP_erase i, viewPL_erase is]
end

/-- Continue unless an exception was thrown. -/
def bindE {α β : Type} (r : Except Val α) (f : α → Except Val β) : Except Val β := match r with
  | .ok a => f a
  | .error e => .error e

/-- `withScope` without a store. -/
def withScopeP (C : Cfg) (eager : Bool) (tags : List Tag) (ρ : PEnv) (k : PEnv → List Pi → Except Val (List Pi))
    (old : Option Pi) : Except Val Pi := match old with
  | some (.frag kids) => bindE (k (scopeP C (C.order tags) ρ) kids) fun ks => .ok (.frag ks)
  | _ => bindE (openP C eager tags ρ) fun ρ' => bindE (k ρ' []) fun ks => .ok (.frag ks)

/-- The scope of item number `i` of an each block without a store: the names of the context pattern have the values
    that destructuring the element gives. -/
def itemP (coll : TE) (pat : Pat) (idx : Option String) (i : Nat) (ρ : PEnv) : PEnv := fun x =>
  if x ∈ (itemTag coll pat i).names then tagVal ρ (itemTag coll pat i) x else if idx = some x then .ok (.int i) else ρ x

/-- `withItem` without a store. -/
def withItemP (coll : TE) (pat : Pat) (idx : Option String) (ρ : PEnv)
    (k : PEnv → Option Pi → Except Val Pi) (i : Nat) (old : Option Pi) : Except Val Pi :=
  bindE (k (itemP coll pat idx i ρ) (match old with | some (.item f) => some f | _ => none)) fun f => .ok (.item f)

/-- `loop` without a store. -/
def loopP {ι : Type} (f : ι → Option Pi → Except Val Pi) : List ι → List Pi → Except Val (List Pi)
  | [], _ => .ok []
  | i :: is, olds => bindE (f i olds.head?) fun x => bindE (loopP f is olds.tail) fun xs => .ok (x :: xs)

/-- The scope of the snippet props of a component element (snippet.props.const-reference): of the const tags of the
    content, only the names whose value is known at compile time. -/
def snippetP (C : Cfg) (tags : List Tag) (ρ : PEnv) : PEnv :=
  fun x => match (knownBinds C tags).lookup x with
    | some (.value v) => .ok v
    | _ => ρ x

/-- Evaluate(e) without a store. -/
def evalP (ρ : PEnv) (e : TE) : Except Val Val := out (answers ρ) (exprP e)

/-- The old instance of the branch `b`. -/
def oldIfP (b : Bool) : Option Pi → Option Pi
  | some (.ifb b' f) => if b' = b then some f else none
  | _ => none
/-- The old instance of the content of an element. -/
def oldElP : Option Pi → Option Pi
  | some (.el _ f) => some f
  | _ => none
/-- The old items of an each block. -/
def oldItemsP : Option Pi → List Pi
  | some (.each fs) => fs
  | _ => []
/-- The old snippets of a component. -/
def oldCompP : Option Pi → List Pi
  | some (.comp fs) => fs
  | _ => []
/-- The old instance of a boundary that shows its snippet `failed`, or (with `false`) its content. -/
def oldBoundaryP (b : Bool) : Option Pi → Option Pi
  | some (.boundary b' f) => if b' = b then some f else none
  | _ => none

mutual
/-- `upN` without a store: the old instance matters only for a boundary that shows its snippet `failed`, and for
    the runs at the creation of const tags. -/
def puN (C : Cfg) : Nd → PEnv → Option Pi → Except Val Pi
  | .text e, ρ, _ => bindE (evalP ρ e) fun v => .ok (.text (textOf v))
  | .el tag kids, ρ, old =>
    bindE (withScopeP C C.eager (tagsOf kids) ρ (puL C kids) (oldElP old)) fun f => .ok (.el tag f)
  | .const _, _, _ => .ok .none
  | .snippet _ _, _, _ => .ok .none
  | .ifb t a b, ρ, old => bindE (evalP ρ t) fun v =>
      if truthy v then bindE (withScopeP C C.eager (tagsOf a) ρ (puL C a) (oldIfP true old)) fun f =>
        .ok (.ifb true f)
      else bindE (withScopeP C C.eager (tagsOf b) ρ (puL C b) (oldIfP false old)) fun f => .ok (.ifb false f)
  | .each coll pat idx body, ρ, old => bindE (evalP ρ coll) fun v => bindE (items v) fun xs =>
      bindE (loopP (withItemP coll pat idx ρ
          (fun ρ' old => withScopeP C C.eager (tagsOf body) ρ' (puL C body) old))
        (List.range xs.length) (oldItemsP old)) fun fs => .ok (.each fs)
  | .comp uses kids, ρ, old =>
    bindE (loopP (fun x old =>
      if x = "children" ∧ hasSnippet "children" kids = false then
        withScopeP C C.eager (tagsOf kids) ρ (puL C kids) old
      else puSnippet C x kids (snippetP C (tagsOf kids) ρ) old) uses (oldCompP old)) fun fs => .ok (.comp fs)
  | .boundary kids, ρ, old =>
    let snip := fun (x : String) (old : Option Pi) => withScopeP C false (tagsOf kids) ρ (fun ρ' olds =>
      bindE (puSnippet C x kids ρ' olds.head?) fun f => .ok [f]) old
    if C.server && hasSnippet "pending" kids then bindE (snip "pending" none) fun f => .ok (.boundary false f)
    else match oldBoundaryP true old with
      | some f => bindE (snip "failed" (some f)) fun f => .ok (.boundary true f)
      | none => match withScopeP C C.eager (tagsOf kids) ρ (puL C kids) (oldBoundaryP false old) with
        | .ok f => .ok (.boundary false f)
        | .error e =>
          if C.catches && hasSnippet "failed" kids then
            bindE (snip "failed" none) fun f => .ok (.boundary true f)
          else .error e
/-- `puN` for the nodes of a fragment. -/
def puL (C : Cfg) : List Nd → PEnv → List Pi → Except Val (List Pi)
  | [], _, _ => .ok []
  | nd :: ns, ρ, olds => bindE (puN C nd ρ olds.head?) fun x =>
      bindE (puL C ns ρ olds.tail) fun xs => .ok (x :: xs)
/-- The snippet block `x` of a fragment, rendered in the scope `ρ`. -/
def puSnippet (C : Cfg) (x : String) : List Nd → PEnv → Option Pi → Except Val Pi
  | [], _, _ => .ok .none
  | .snippet y body :: ns, ρ, old =>
    if y = x then withScopeP C C.eager (tagsOf body) ρ (puL C body) old else puSnippet C x ns ρ old
  | _ :: ns, ρ, old => puSnippet C x ns ρ old
end

/-- `upF` without a store. -/
def puF (C : Cfg) (ns : List Nd) (ρ : PEnv) (old : Option Pi) : Except Val Pi :=
  withScopeP C C.eager (tagsOf ns) ρ (puL C ns) old

/-! ## The scopes of an instance -/

/-- The scope of an instance of a fragment with the const tags `tags` is the one that `declare` makes in the scope
    around it, `W` is about its nodes, and `G` about every scope. -/
def FragOk (C : Cfg) (G : Scope → Prop) (tags : List Tag) (env : Scope) (W : Scope → List In → Prop) : In → Prop
  | .frag env' kids => G env' ∧ (∃ c, env' = openEnv C c tags env) ∧ W env' kids
  | _ => True

/-- The scope of item number `i` of an each block. -/
def ItemOk (G : Scope → Prop) (coll : TE) (pat : Pat) (idx : Option String) (env : Scope)
    (W : Scope → In → Prop) (i : Nat) : In → Prop
  | .item env' f => G env' ∧ (∃ c, env' = itemScope c coll pat idx i env) ∧ W env' f
  | _ => True

mutual
/-- The scopes in the instance of a node in the scope `env` are the right ones. -/
def OkN (C : Cfg) (G : Scope → Prop) : Nd → Scope → In → Prop
  | .text _, _, _ | .const _, _, _ | .snippet _ _, _, _ => True
  | .el _ kids, env, i => ∀ f, oldEl (some i) = some f → FragOk C G (tagsOf kids) env (OkL C G kids) f
  | .ifb _ a b, env, i => (∀ f, oldIf true (some i) = some f → FragOk C G (tagsOf a) env (OkL C G a) f) ∧
      ∀ f, oldIf false (some i) = some f → FragOk C G (tagsOf b) env (OkL C G b) f
  | .each coll pat idx body, env, i => ∀ (j : Nat) (it : In), (oldItems (some i))[j]? = some it →
      ItemOk G coll pat idx env (fun env' f => FragOk C G (tagsOf body) env' (OkL C G body) f) j it
  | .comp uses kids, env, i => ∀ (j : Nat) (x : String) (it : In), uses[j]? = some x →
      (oldComp (some i))[j]? = some it →
      if x = "children" ∧ hasSnippet "children" kids = false then FragOk C G (tagsOf kids) env (OkL C G kids) it
      else OkSnippet C G x kids (knownBinds C (tagsOf kids) ++ env) it
  | .boundary kids, env, i =>
      (∀ f, oldBoundary false (some i) = some f → (C.server && hasSnippet "pending" kids) = false →
        FragOk C G (tagsOf kids) env (OkL C G kids) f) ∧
      (∀ f, oldBoundary true (some i) = some f → FragOk C G (tagsOf kids) env (fun env' olds =>
        ∀ it, olds.head? = some it → OkSnippet C G "failed" kids env' it) f) ∧
      ∀ f, oldBoundary false (some i) = some f → (C.server && hasSnippet "pending" kids) = true →
        FragOk C G (tagsOf kids) env (fun env' olds =>
          ∀ it, olds.head? = some it → OkSnippet C G "pending" kids env' it) f
/-- `OkN` for the nodes of a fragment. -/
def OkL (C : Cfg) (G : Scope → Prop) : List Nd → Scope → List In → Prop
  | [], _, _ => True
  | nd :: ns, env, is => (∀ i, is.head? = some i → OkN C G nd env i) ∧ OkL C G ns env is.tail
/-- `OkN` for the snippet block `x` of a fragment. -/
def OkSnippet (C : Cfg) (G : Scope → Prop) (x : String) : List Nd → Scope → In → Prop
  | [], _, _ => True
  | .snippet y body :: ns, env, i =>
    if y = x then FragOk C G (tagsOf body) env (OkL C G body) i else OkSnippet C G x ns env i
  | _ :: ns, env, i => OkSnippet C G x ns env i
end

section
variable {C : Cfg}

theorem FragOk.mono {G G' : Scope → Prop} (hg : ∀ e, G e → G' e) {tags : List Tag} {env : Scope}
    {W W' : Scope → List In → Prop} (hw : ∀ e k, W e k → W' e k) : ∀ {i : In}, FragOk C G tags env W i →
    FragOk C G' tags env W' i
  | .frag _ _, h => ⟨hg _ h.1, h.2.1, hw _ _ h.2.2⟩
  | .text _, _ | .el _ _, _ | .none, _ | .ifb _ _, _ | .each _, _ | .item _ _, _ | .comp _, _
  | .boundary _ _, _ => trivial

theorem ItemOk.mono {G G' : Scope → Prop} (hg : ∀ e, G e → G' e) {coll : TE} {pat : Pat} {idx : Option String}
    {env : Scope} {W W' : Scope → In → Prop} (hw : ∀ e k, W e k → W' e k) {j : Nat} : ∀ {i : In},
    ItemOk G coll pat idx env W j i → ItemOk G' coll pat idx env W' j i
  | .item _ _, h => ⟨hg _ h.1, h.2.1, hw _ _ h.2.2⟩
  | .text _, _ | .el _ _, _ | .none, _ | .ifb _ _, _ | .each _, _ | .frag _ _, _ | .comp _, _
  | .boundary _ _, _ => trivial

mutual
theorem OkN.mono {G G' : Scope → Prop} (hg : ∀ e, G e → G' e) : ∀ (nd : Nd) (env : Scope) (i : In),
    OkN C G nd env i → OkN C G' nd env i
  | .text _, _, _, _ | .const _, _, _, _ | .snippet _ _, _, _, _ => by simp only [OkN]
  | .el _ kids, _, _, h => by
    simp only [OkN] at h ⊢
    exact fun f hf => (h f hf).mono hg (OkL.mono hg kids)
  | .ifb _ a b, _, _, h => by
    simp only [OkN] at h ⊢
    exact ⟨fun f hf => (h.1 f hf).mono hg (OkL.mono hg a), fun f hf => (h.2 f hf).mono hg (OkL.mono hg b)⟩
  | .each _ _ _ body, _, _, h => by
    simp only [OkN] at h ⊢
    exact fun j it hj => (h j it hj).mono hg fun _ _ h => h.mono hg (OkL.mono hg body)
  | .comp _ kids, _, _, h => by
    simp only [OkN] at h ⊢
    intro j x it hx hj
    have h1 := h j x it hx hj
    split at h1
    · rw [ite_eq_left ‹_›]; exact h1.mono hg (OkL.mono hg kids)
    · rw [ite_eq_right ‹_›]; exact OkSnippet.mono hg x kids _ _ h1
  | .boundary kids, _, _, h => by
    simp only [OkN] at h ⊢
    exact ⟨fun f hf hs => (h.1 f hf hs).mono hg (OkL.mono hg kids),
      fun f hf => (h.2.1 f hf).mono hg fun _ _ h it hi => OkSnippet.mono hg _ kids _ _ (h it hi),
      fun f hf hs => (h.2.2 f hf hs).mono hg fun _ _ h it hi => OkSnippet.mono hg _ kids _ _ (h it hi)⟩
theorem OkL.mono {G G' : Scope → Prop} (hg : ∀ e, G e → G' e) : ∀ (ns : List Nd) (env : Scope) (is : List In),
    OkL C G ns env is → OkL C G' ns env is
  | [], _, _, _ => by simp only [OkL]
  | nd :: ns, _, _, h => by
    simp only [OkL] at h ⊢
    exact ⟨fun i hi => OkN.mono hg nd _ _ (h.1 i hi), OkL.mono hg ns _ _ h.2⟩
theorem OkSnippet.mono {G G' : Scope → Prop} (hg : ∀ e, G e → G' e) (x : String) : ∀ (ns : List Nd) (env : Scope)
    (i : In), OkSnippet C G x ns env i → OkSnippet C G' x ns env i
  | [], _, _, _ => by simp only [OkSnippet]
  | .snippet _ body :: ns, _, _, h => by
    simp only [OkSnippet] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact h.mono hg (OkL.mono hg body)
    · rw [ite_eq_right ‹_›]; exact OkSnippet.mono hg x ns _ _ h
  | .text _ :: ns, _, _, h | .const _ :: ns, _, _, h | .el _ _ :: ns, _, _, h | .ifb _ _ _ :: ns, _, _, h
  | .each _ _ _ _ :: ns, _, _, h | .comp _ _ :: ns, _, _, h | .boundary _ :: ns, _, _, h => by
    simp only [OkSnippet] at h ⊢; exact OkSnippet.mono hg x ns _ _ h
end

/-! ## Sequences of steps -/

/-- From `s` to `s'` by reads and the creation of instances. -/
structure Next (C : Cfg) (s s' : Store) : Prop where
  inv : Inv C s'
  rel : Rel C s s'
  le : s.cells.length ≤ s'.cells.length

theorem Next.trans {s1 s2 s3 : Store} (h : Next C s1 s2) (h' : Next C s2 s3) : Next C s1 s3 :=
  ⟨h'.inv, h.rel.trans h'.rel, Nat.le_trans h.le h'.le⟩

theorem Next.good {s s' : Store} (h : Next C s s') {env : Scope} (hg : Good s env) : Good s' env :=
  hg.mono h.rel.live h.le

/-- A step yields the value `v` without a store (`er` leaves out the scopes), and `W` holds for its result. -/
structure Ran {α β : Type} (C : Cfg) (s : Store) (er : α → β) (r : Res α) (v : Except Val β)
    (W : Store → α → Prop) : Prop where
  next : Next C s r.2
  value : r.1.map er = v
  ok : ∀ a, r.1 = .ok a → W r.2 a

theorem Ran.pure {α β : Type} {s : Store} (hi : Inv C s) {er : α → β} {a : α} {b : β} (hb : er a = b)
    {W : Store → α → Prop} (hw : W s a) : Ran C s er (.ok a, s) (.ok b) W :=
  ⟨⟨hi, Rel.refl _, Nat.le_refl _⟩, by simp only [Except.map, hb], fun _ h => by cases h; exact hw⟩

theorem Ran.bind {α β γ δ : Type} {s : Store} {er : α → β} {er' : γ → δ} {r : Res α} {v : Except Val β}
    {W : Store → α → Prop} {W' : Store → γ → Prop} {f : α → Store → Res γ} {g : β → Except Val δ}
    (h : Ran C s er r v W)
    (hf : ∀ a s1, Next C s s1 → s1.vals = s.vals → W s1 a → Ran C s1 er' (f a s1) (g (er a)) W') :
    Ran C s er' (r.andThen f) (bindE v g) W' := by
  obtain ⟨r, s1⟩ := r
  have hv := h.value
  cases r with
  | error e =>
    simp only [Except.map] at hv
    subst hv
    exact ⟨h.next, rfl, fun _ h => by cases h⟩
  | ok a =>
    simp only [Except.map] at hv
    subst hv
    have h1 := hf a s1 h.next h.next.rel.vals (h.ok a rfl)
    exact ⟨h.next.trans h1.next, h1.value, h1.ok⟩

theorem eraseL_eq : ∀ is : List In, eraseL is = is.map erase
  | [] => rfl
  | _ :: is => by simp only [eraseL, List.map_cons, eraseL_eq is]

theorem eraseL_head (is : List In) : (eraseL is).head? = is.head?.map erase := by
  cases is <;> simp [eraseL]
theorem eraseL_tail (is : List In) : (eraseL is).tail = eraseL is.tail := by
  cases is <;> simp [eraseL]

theorem evalS_spec {env : Scope} {e : TE} {s : Store} (hi : Inv C s) (hg : Good s env) :
    Ran C s id (evalS C env e s) (evalP (look C.late s.vals env) e) (fun _ _ => True) := by
  obtain ⟨h1, h2, h3, _⟩ := runP_spec (getS_spec env s.cells.length) (exprP e) s hi hg.1
  rw [look_settled hg.2] at h3
  unfold evalS evalP
  revert h1 h2 h3
  generalize runP (getS C env) (exprP e) s = r
  obtain ⟨r, s1⟩ := r
  intro h1 h2 h3
  cases r with
  | error e => exact ⟨⟨h1, h2.toRel, Nat.le_of_eq h2.length.symm⟩, by rw [← h3]; rfl, fun _ h => by cases h⟩
  | ok a =>
    refine ⟨⟨h1, h2.toRel, Nat.le_of_eq h2.length.symm⟩, ?_, fun _ _ => trivial⟩
    rw [← h3]
    simp only [Res.andThen, ran]
    cases a.1 <;> rfl

/-- `withScope` and `withScopeP`. -/
theorem withScope_spec {eager : Bool} {tags : List Tag} {env : Scope} {s : Store} {old : Option In}
    {k : Scope → List In → Store → Res (List In)} {kP : PEnv → List Pi → Except Val (List Pi)}
    {W : (Scope → Prop) → Scope → List In → Prop} (hi : Inv C s) (hg : Good s env)
    (hw : ∀ i, old = some i → FragOk C (Good s) tags env (W (Good s)) i) (h0 : ∀ G env', W G env' [])
    (hk : ∀ s1 env' olds, Next C s s1 → s1.vals = s.vals → Good s1 env' → W (Good s1) env' olds →
      Ran C s1 eraseL (k env' olds s1) (kP (look C.late s1.vals env') (eraseL olds))
        (fun s' is => W (Good s') env' is)) :
    Ran C s erase (withScope C eager tags env k old s)
      (withScopeP C eager tags (look C.late s.vals env) kP (old.map erase))
      (fun s' i => FragOk C (Good s') tags env (W (Good s')) i) := by
  have hnew : Ran C s erase ((declare C eager tags env s).andThen fun env' s =>
        (k env' [] s).andThen fun ks s => (.ok (.frag env' ks), s))
      (bindE (openP C eager tags (look C.late s.vals env)) fun ρ' => bindE (kP ρ' []) fun ks => .ok (.frag ks))
      (fun s' i => FragOk C (Good s') tags env (W (Good s')) i) := by
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := declare_spec (eager := eager) (tags := tags) hi hg
    have h6 : Ran C s (look C.late s.vals) (declare C eager tags env s)
        (openP C eager tags (look C.late s.vals env))
        (fun s' env' => Good s' env' ∧ ∃ c, env' = openEnv C c tags env) := ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine h6.bind fun env' s1 hn hv hw1 => ?_
    have h7 := hk s1 env' [] hn hv hw1.1 (h0 _ _)
    rw [hv] at h7
    refine h7.bind fun ks s2 hn2 _ hw2 => ?_
    exact Ran.pure hn2.inv (by simp only [erase]) ⟨hn2.good hw1.1, hw1.2, hw2⟩
  cases old with
  | none => exact hnew
  | some i =>
    cases i with
    | frag env' kids =>
      obtain ⟨h1, ⟨c, h2⟩, h3⟩ := hw _ rfl
      have h4 := hk s env' kids ⟨hi, Rel.refl _, Nat.le_refl _⟩ rfl h1 h3
      rw [show look C.late s.vals env' = scopeP C (C.order tags) (look C.late s.vals env) by
        rw [h2, look_openEnv]] at h4
      exact h4.bind fun ks s2 hn2 _ hw2 =>
        Ran.pure hn2.inv (by simp only [erase]) ⟨hn2.good h1, ⟨c, h2⟩, hw2⟩
    | _ => exact hnew

theorem look_itemScope (σ : Nat → Val) (c : Nat) (coll : TE) (pat : Pat) (idx : Option String) (i : Nat)
    (env : Scope) : look C.late σ (itemScope c coll pat idx i env) = itemP coll pat idx i (look C.late σ env) := by
  rw [itemScope, look_binds]
  funext x
  simp only [itemP]
  by_cases h : x ∈ (itemTag coll pat i).names
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    cases idx with
    | none => simp [idxBind]
    | some y => simp only [idxBind, List.cons_append, List.nil_append, look, val, Option.some.injEq]

/-- `withItem` and `withItemP`. -/
theorem withItem_spec {coll : TE} {pat : Pat} {idx : Option String} {env : Scope} {i : Nat} {s : Store}
    {old : Option In} {k : Scope → Option In → Store → Res In} {kP : PEnv → Option Pi → Except Val Pi}
    {W : (Scope → Prop) → Scope → In → Prop} (hi : Inv C s) (hg : Good s env)
    (hw : ∀ it, old = some it → ItemOk (Good s) coll pat idx env (W (Good s)) i it)
    (hk : ∀ s1 env' o, Next C s s1 → s1.vals = s.vals → Good s1 env' → (∀ f, o = some f → W (Good s1) env' f) →
      Ran C s1 erase (k env' o s1) (kP (look C.late s1.vals env') (o.map erase))
        (fun s' f => W (Good s') env' f)) :
    Ran C s erase (withItem coll pat idx env k i old s)
      (withItemP coll pat idx (look C.late s.vals env) kP i (old.map erase))
      (fun s' it => ItemOk (Good s') coll pat idx env (W (Good s')) i it) := by
  have hnew : Ran C s erase
      ((k (itemScope s.cells.length coll pat idx i env) none
        { s with cells := s.cells ++ [.live (itemTag coll pat i) env none] }).andThen fun f s' =>
          (.ok (.item (itemScope s.cells.length coll pat idx i env) f), s'))
      (bindE (kP (itemP coll pat idx i (look C.late s.vals env)) none) fun f => .ok (.item f))
      (fun s' it => ItemOk (Good s') coll pat idx env (W (Good s')) i it) := by
    generalize hs1 : ({ s with cells := s.cells ++ [.live (itemTag coll pat i) env none] } : Store) = s1
    have h1 : s1.cells = s.cells ++ [.live (itemTag coll pat i) env none] := by rw [← hs1]
    have hcell : s1.cells[s.cells.length]? = some (.live (itemTag coll pat i) env none) := by rw [h1]; simp
    have hlt : ∀ c, c < s.cells.length → s1.cells[c]? = s.cells[c]? := fun c h => by
      rw [h1]; exact List.getElem?_append_left h
    have hnew : ∀ c d e m, ¬ Live s c → s1.cells[c]? = some (.live d e m) →
        c = s.cells.length ∧ e = env ∧ m = none := fun c d e m hl h => by
      rcases Nat.lt_trichotomy c s.cells.length with h2 | h2 | h2
      · rw [hlt c h2] at h; exact absurd ⟨_, _, _, h⟩ hl
      · subst h2; rw [hcell] at h; cases h; exact ⟨rfl, rfl, rfl⟩
      · have := (List.getElem?_eq_some_iff.mp h).1
        rw [h1] at this; simp at this; omega
    have hgr : Grown s s1 := ⟨by rw [← hs1], by rw [← hs1],
      fun c ⟨_, _, _, h⟩ => hlt c (List.getElem?_eq_some_iff.mp h).1, fun c d e m hl h => (hnew c d e m hl h).2.2⟩
    have hle : s.cells.length ≤ s1.cells.length := by rw [h1]; simp
    have hn : Next C s s1 := ⟨hgr.inv hi fun c d e hl h => by
      obtain ⟨h2, h3, _⟩ := hnew c d e none hl h; rw [h2, h3]; exact hg.1, hgr.rel, hle⟩
    have hg1 : Good s1 (itemScope s.cells.length coll pat idx i env) := by
      have h2 := hn.good hg
      refine ⟨wfS_append.mpr ⟨wfS_map (fun x => ?_) _, wfS_append.mpr ⟨?_, h2.1⟩⟩,
        restS_append.mpr ⟨restS_map (fun x => ?_) _, restS_append.mpr ⟨?_, h2.2⟩⟩⟩
      · simp only [WfB]
        exact ⟨(List.getElem?_eq_some_iff.mp hcell).1, ⟨_, hcell⟩, hn.rel.wfS hg.1⟩
      · cases idx <;> simp [idxBind, WfS, WfB]
      · simp only [Rest]; exact h2.2
      · cases idx <;> simp [idxBind, RestS, Rest]
    have h4 := hk s1 _ none hn hn.rel.vals hg1 (fun _ h => by cases h)
    rw [look_itemScope, hn.rel.vals] at h4
    have h6 := h4.bind (er' := erase) (f := fun f s2 => (.ok (.item (itemScope s.cells.length coll pat idx i env) f), s2))
      (g := fun f => .ok (.item f)) (W' := fun s' it => ItemOk (Good s') coll pat idx env (W (Good s')) i it)
      fun f s2 hn2 _ hw2 => Ran.pure hn2.inv (by simp only [erase]) ⟨hn2.good hg1, ⟨_, rfl⟩, hw2⟩
    exact ⟨hn.trans h6.next, h6.value, h6.ok⟩
  cases old with
  | none => simpa only [withItem, withItemP, Option.map] using hnew
  | some it =>
    cases it with
    | item env' f =>
      obtain ⟨h1, ⟨c, h2⟩, h3⟩ := hw _ rfl
      have h4 := hk s env' (some f) ⟨hi, Rel.refl _, Nat.le_refl _⟩ rfl h1 (fun _ h => by cases h; exact h3)
      rw [show look C.late s.vals env' = itemP coll pat idx i (look C.late s.vals env) by
        rw [h2, look_itemScope]] at h4
      exact h4.bind fun f' s2 hn2 _ hw2 =>
        Ran.pure hn2.inv (by simp only [erase]) ⟨hn2.good h1, ⟨c, h2⟩, hw2⟩
    | _ => simpa only [withItem, withItemP, Option.map, erase] using hnew

/-- `loop` and `loopP`. -/
theorem loop_spec {ι : Type} {f : ι → Option In → Store → Res In} {fP : (Nat → Val) → ι → Option Pi → Except Val Pi}
    {W : (Scope → Prop) → ι → In → Prop} (s0 : Store)
    (hm : ∀ {G G' : Scope → Prop}, (∀ e, G e → G' e) → ∀ i l, W G i l → W G' i l)
    (hf : ∀ s i o, Next C s0 s → s.vals = s0.vals → (∀ it, o = some it → W (Good s) i it) →
      Ran C s erase (f i o s) (fP s.vals i (o.map erase)) (fun s' it => W (Good s') i it)) :
    ∀ (is : List ι) (olds : List In) (s : Store), Next C s0 s → s.vals = s0.vals →
      (∀ (j : Nat) (i : ι) (it : In), is[j]? = some i → olds[j]? = some it → W (Good s) i it) →
      Ran C s eraseL (loop f is olds s) (loopP (fP s.vals) is (eraseL olds))
        (fun s' xs => xs.length = is.length ∧
          ∀ (j : Nat) (i : ι) (it : In), is[j]? = some i → xs[j]? = some it → W (Good s') i it)
  | [], _, s, hn, _, _ => Ran.pure hn.inv (by simp only [eraseL]) ⟨rfl, fun _ _ _ h => by simp at h⟩
  | i :: is, olds, s, hn, hv, hw => by
    simp only [loop, loopP, eraseL_head, eraseL_tail]
    refine (hf s i olds.head? hn hv fun it h => hw 0 i it rfl (by rw [← List.head?_eq_getElem?]; exact h)).bind
      fun x s1 hn1 hv1 hx => ?_
    have h1 := loop_spec s0 hm hf is olds.tail s1 (hn.trans hn1) (hv1.trans hv) (fun j i' it h2 h3 =>
      hm (fun e he => hn1.good he) _ _ (hw (j + 1) i' it h2 (by simpa using h3)))
    rw [hv1] at h1
    refine h1.bind fun xs s2 hn2 _ hxs => ?_
    refine Ran.pure hn2.inv (by simp only [eraseL]) ⟨by simp [hxs.1], fun j i' it h2 h3 => ?_⟩
    cases j with
    | zero => cases h2; cases h3; exact hm (fun e he => hn2.good he) _ _ hx
    | succ j => exact hxs.2 j i' it h2 h3

/-! ## Snippet props -/

theorem knownBinds_value (C : Cfg) (tags : List Tag) : ∀ e ∈ knownBinds C tags, ∃ v, e.2 = .value v := by
  intro e he
  obtain ⟨d, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨x, _, he⟩ := List.mem_filterMap.mp he
  cases h : C.known d x with
  | none => rw [h] at he; cases he
  | some v => rw [h] at he; cases he; exact ⟨v, rfl⟩

theorem look_values (L : Nat → String → Except Val Val) (σ : Nat → Val) (env : Scope) (x : String) :
    ∀ kb : Scope, (∀ e ∈ kb, ∃ v, e.2 = .value v) → look L σ (kb ++ env) x =
      match kb.lookup x with
      | some (.value v) => .ok v
      | _ => look L σ env x
  | [], _ => rfl
  | (y, b) :: kb, h => by
    obtain ⟨v, hv⟩ := h _ (.head _)
    simp only at hv
    subst hv
    simp only [List.cons_append, look, List.lookup_cons, val]
    by_cases hy : y = x
    · subst hy; simp
    · rw [ite_eq_right hy, show (x == y) = false by simpa using Ne.symm hy]
      exact look_values L σ env x kb fun e he => h e (.tail _ he)

theorem good_values {s : Store} {env : Scope} (hg : Good s env) : ∀ kb : Scope,
    (∀ e ∈ kb, ∃ v, e.2 = .value v) → Good s (kb ++ env)
  | [], _ => hg
  | (y, b) :: kb, h => by
    obtain ⟨v, hv⟩ := h _ (.head _)
    simp only at hv
    subst hv
    have h1 := good_values hg kb fun e he => h e (.tail _ he)
    exact ⟨by simp only [List.cons_append, WfS, WfB]; exact ⟨trivial, h1.1⟩,
      by simp only [List.cons_append, RestS, Rest]; exact ⟨trivial, h1.2⟩⟩

theorem look_snippet (σ : Nat → Val) (tags : List Tag) (env : Scope) :
    look C.late σ (knownBinds C tags ++ env) = snippetP C tags (look C.late σ env) := by
  funext x
  rw [look_values _ _ _ _ _ (knownBinds_value C tags)]
  rfl

/-! ## The instances -/

theorem oldIf_erase (b : Bool) (o : Option In) : (oldIf b o).map erase = oldIfP b (o.map erase) := by
  cases o with
  | none => rfl
  | some i =>
    cases i <;> simp only [oldIf, oldIfP, Option.map, erase]
    rename_i b' _
    by_cases h : b' = b <;> simp [h]
theorem oldEl_erase (o : Option In) : (oldEl o).map erase = oldElP (o.map erase) := by
  cases o with
  | none => rfl
  | some i => cases i <;> simp only [oldEl, oldElP, Option.map, erase]
theorem oldItems_erase (o : Option In) : eraseL (oldItems o) = oldItemsP (o.map erase) := by
  cases o with
  | none => rfl
  | some i => cases i <;> simp only [oldItems, oldItemsP, Option.map, erase, eraseL]
theorem oldComp_erase (o : Option In) : eraseL (oldComp o) = oldCompP (o.map erase) := by
  cases o with
  | none => rfl
  | some i => cases i <;> simp only [oldComp, oldCompP, Option.map, erase, eraseL]
theorem oldBoundary_erase (b : Bool) (o : Option In) :
    (oldBoundary b o).map erase = oldBoundaryP b (o.map erase) := by
  cases o with
  | none => rfl
  | some i =>
    cases i <;> simp only [oldBoundary, oldBoundaryP, Option.map, erase]
    rename_i b' _
    by_cases h : b' = b <;> simp [h]

theorem okL_nil (G : Scope → Prop) : ∀ (ns : List Nd) (env : Scope), OkL C G ns env []
  | [], _ => by simp only [OkL]
  | _ :: ns, env => by simp [OkL, okL_nil G ns env]

/-- What `up_spec` says about a node, about the nodes of a fragment, and about a snippet block. -/
abbrev UpN (C : Cfg) (nd : Nd) : Prop := ∀ (env : Scope) (old : Option In) (s : Store), Inv C s → Good s env →
  (∀ i, old = some i → OkN C (Good s) nd env i) →
  Ran C s erase (upN C nd env old s) (puN C nd (look C.late s.vals env) (old.map erase))
    (fun s' i => OkN C (Good s') nd env i)
abbrev UpL (C : Cfg) (ns : List Nd) : Prop := ∀ (env : Scope) (olds : List In) (s : Store), Inv C s → Good s env →
  OkL C (Good s) ns env olds →
  Ran C s eraseL (upL C ns env olds s) (puL C ns (look C.late s.vals env) (eraseL olds))
    (fun s' is => OkL C (Good s') ns env is)
abbrev UpSnippet (C : Cfg) (ns : List Nd) : Prop := ∀ (x : String) (env : Scope) (old : Option In) (s : Store),
  Inv C s → Good s env → (∀ i, old = some i → OkSnippet C (Good s) x ns env i) →
  Ran C s erase (upSnippet C x ns env old s) (puSnippet C x ns (look C.late s.vals env) (old.map erase))
    (fun s' i => OkSnippet C (Good s') x ns env i)

/-- A fragment, from its nodes. -/
theorem frag_spec {ns : List Nd} (h : UpL C ns) (env : Scope) (old : Option In) (s : Store) (hi : Inv C s)
    (hg : Good s env) (hw : ∀ i, old = some i → FragOk C (Good s) (tagsOf ns) env (OkL C (Good s) ns) i) :
    Ran C s erase (withScope C C.eager (tagsOf ns) env (upL C ns) old s)
      (withScopeP C C.eager (tagsOf ns) (look C.late s.vals env) (puL C ns) (old.map erase))
      (fun s' i => FragOk C (Good s') (tagsOf ns) env (OkL C (Good s') ns) i) :=
  withScope_spec (W := fun G => OkL C G ns) hi hg hw (fun G env' => okL_nil G ns env')
    fun s1 env' olds hn _ hg1 hw1 => h env' olds s1 hn.inv hg1 hw1

/-- The snippet `failed` or `pending` of a boundary, with its own const tags. -/
theorem copy_spec {kids : List Nd} (h : UpSnippet C kids) (x : String) (env : Scope) (old : Option In) (s : Store)
    (hi : Inv C s) (hg : Good s env) (hw : ∀ i, old = some i → FragOk C (Good s) (tagsOf kids) env
      (fun env' olds => ∀ it, olds.head? = some it → OkSnippet C (Good s) x kids env' it) i) :
    Ran C s erase (withScope C false (tagsOf kids) env (fun env' olds s =>
        (upSnippet C x kids env' olds.head? s).andThen fun f s => (.ok [f], s)) old s)
      (withScopeP C false (tagsOf kids) (look C.late s.vals env) (fun ρ' olds =>
        bindE (puSnippet C x kids ρ' olds.head?) fun f => .ok [f]) (old.map erase))
      (fun s' i => FragOk C (Good s') (tagsOf kids) env
        (fun env' olds => ∀ it, olds.head? = some it → OkSnippet C (Good s') x kids env' it) i) := by
  refine withScope_spec (W := fun G env' olds => ∀ it, olds.head? = some it → OkSnippet C G x kids env' it)
    hi hg hw (fun _ _ _ h => by cases h) fun s1 env' olds hn _ hg1 hw1 => ?_
  rw [eraseL_head]
  refine (h x env' olds.head? s1 hn.inv hg1 hw1).bind fun f s2 hn2 _ hf => ?_
  exact Ran.pure hn2.inv (by simp only [eraseL]) fun it hit => by cases hit; exact hf

mutual
/-- **[const.value], [const.reactive], [const.before-use]** The creation of an instance of a node, and its update
    after any assignments, give the instance in which the names of const tags have the values of `scopeP` for the
    present state variables; or they throw what the evaluation with these values throws. -/
theorem upN_spec : ∀ (nd : Nd), UpN C nd
  | .text e => fun env old s hi hg _ => by
    simp only [upN, puN]
    refine (evalS_spec hi hg).bind fun v s1 hn _ _ => Ran.pure hn.inv (by simp only [erase, id]) ?_
    simp only [OkN]
  | .const _ => fun env old s hi _ _ => by
    simp only [upN, puN]; exact Ran.pure hi (by simp only [erase]) (by simp only [OkN])
  | .snippet _ _ => fun env old s hi _ _ => by
    simp only [upN, puN]; exact Ran.pure hi (by simp only [erase]) (by simp only [OkN])
  | .el tag kids => fun env old s hi hg hw => by
    simp only [upN, puN, ← oldEl_erase]
    refine (frag_spec (upL_spec kids) env (oldEl old) s hi hg fun f hf => ?_).bind fun f s1 hn _ hf =>
      Ran.pure hn.inv (by simp only [erase]) ?_
    · cases old with
      | none => cases hf
      | some i => have := hw i rfl; simp only [OkN] at this; exact this f hf
    · simp only [OkN]; exact fun f' h => by cases h; exact hf
  | .ifb t a b => fun env old s hi hg hw => by
    simp only [upN, puN, ← oldIf_erase]
    refine (evalS_spec hi hg).bind fun v s1 hn hv _ => ?_
    simp only [id]
    have hw1 : ∀ i, old = some i → OkN C (Good s1) (.ifb t a b) env i := fun i h =>
      OkN.mono (fun e he => hn.good he) _ _ _ (hw i h)
    split
    · rw [← hv]
      refine (frag_spec (upL_spec a) env (oldIf true old) s1 hn.inv (hn.good hg) fun f hf => ?_).bind
        fun f s2 hn _ hf => Ran.pure hn.inv (by simp only [erase]) ?_
      · cases old with
        | none => cases hf
        | some i => have := hw1 i rfl; simp only [OkN] at this; exact this.1 f hf
      · simp only [OkN]
        exact ⟨fun f' h => by cases h; exact hf, fun f' h => by cases h⟩
    · rw [← hv]
      refine (frag_spec (upL_spec b) env (oldIf false old) s1 hn.inv (hn.good hg) fun f hf => ?_).bind
        fun f s2 hn _ hf => Ran.pure hn.inv (by simp only [erase]) ?_
      · cases old with
        | none => cases hf
        | some i => have := hw1 i rfl; simp only [OkN] at this; exact this.2 f hf
      · simp only [OkN]
        exact ⟨fun f' h => (by cases h), fun f' h => by cases h; exact hf⟩
  | .each coll pat idx body => fun env old s hi hg hw => by
    simp only [upN, puN, ← oldItems_erase]
    refine (evalS_spec hi hg).bind fun v s1 hn hv _ => ?_
    simp only [id]
    cases items v with
    | error e => exact ⟨⟨hn.inv, Rel.refl _, Nat.le_refl _⟩, rfl, fun _ h => by cases h⟩
    | ok xs =>
      simp only [bindE]
      have h1 := loop_spec (C := C)
        (f := withItem coll pat idx env (fun env' old s => withScope C C.eager (tagsOf body) env' (upL C body) old s))
        (fP := fun σ => withItemP coll pat idx (look C.late σ env)
          (fun ρ' old => withScopeP C C.eager (tagsOf body) ρ' (puL C body) old))
        (W := fun G j it => ItemOk G coll pat idx env (fun env' f => FragOk C G (tagsOf body) env' (OkL C G body) f) j it)
        s1 (fun hG i l h => h.mono hG fun _ _ h => h.mono hG (OkL.mono hG body))
        (fun s2 j o hn2 _ hw2 => withItem_spec
          (W := fun G env' f => FragOk C G (tagsOf body) env' (OkL C G body) f) hn2.inv (hn2.good (hn.good hg)) hw2
          fun s3 env' o hn3 _ hg3 hw3 => frag_spec (upL_spec body) env' o s3 hn3.inv hg3 hw3)
        (List.range xs.length) (oldItems old) s1 ⟨hn.inv, Rel.refl _, Nat.le_refl _⟩ rfl
        (fun j i it h1 h2 => by
          have h3 : i = j := by
            obtain ⟨h, h3⟩ := List.getElem?_eq_some_iff.mp h1
            rw [← h3, List.getElem_range]
          subst h3
          cases old with
          | none => simp [oldItems] at h2
          | some o =>
            have := OkN.mono (fun e he => hn.good he) _ _ _ (hw o rfl)
            simp only [OkN] at this
            exact this i it h2)
      rw [hv] at h1
      refine h1.bind fun fs s2 hn2 _ hfs => Ran.pure hn2.inv (by simp only [erase]) ?_
      simp only [OkN]
      intro j it hj
      have hlt : j < (List.range xs.length).length := hfs.1 ▸ (List.getElem?_eq_some_iff.mp hj).1
      exact hfs.2 j j it (by rw [List.getElem?_eq_getElem hlt, List.getElem_range]) hj
  | .comp uses kids => fun env old s hi hg hw => by
    simp only [upN, puN, ← oldComp_erase]
    refine (loop_spec (C := C)
      (fP := fun σ x old => if x = "children" ∧ hasSnippet "children" kids = false then
          withScopeP C C.eager (tagsOf kids) (look C.late σ env) (puL C kids) old
        else puSnippet C x kids (snippetP C (tagsOf kids) (look C.late σ env)) old)
      (W := fun G x it => if x = "children" ∧ hasSnippet "children" kids = false then
          FragOk C G (tagsOf kids) env (OkL C G kids) it
        else OkSnippet C G x kids (knownBinds C (tagsOf kids) ++ env) it)
      s (fun hG x l h => ?_) (fun s2 x o hn2 _ hw2 => ?_) uses (oldComp old) s ⟨hi, Rel.refl _, Nat.le_refl _⟩ rfl
      (fun j x it h1 h2 => ?_)).bind fun fs s2 hn2 _ hfs => Ran.pure hn2.inv (by simp only [erase]) ?_
    · split at h
      · rw [ite_eq_left ‹_›]; exact h.mono hG (OkL.mono hG kids)
      · rw [ite_eq_right ‹_›]; exact OkSnippet.mono hG x kids _ _ h
    · by_cases hc : x = "children" ∧ hasSnippet "children" kids = false
      · simp only [ite_eq_left hc] at hw2 ⊢
        exact frag_spec (upL_spec kids) env o s2 hn2.inv (hn2.good hg) hw2
      · simp only [ite_eq_right hc] at hw2 ⊢
        rw [← look_snippet]
        exact upSnippet_spec kids x _ o s2 hn2.inv (good_values (hn2.good hg) _ (knownBinds_value C _)) hw2
    · cases old with
      | none => simp [oldComp] at h2
      | some o =>
        have := hw o rfl
        simp only [OkN] at this
        exact this j x it h1 h2
    · simp only [OkN]
      exact fun j x it h1 h2 => hfs.2 j x it h1 h2
  | .boundary kids => fun env old s hi hg hw => by
    have h0 : ∀ i, (none : Option In) = some i → FragOk C (Good s) (tagsOf kids) env (fun env' olds =>
      ∀ it, olds.head? = some it → OkSnippet C (Good s) "pending" kids env' it) i := fun _ h => by cases h
    simp only [upN, puN, ← oldBoundary_erase]
    by_cases hp : (C.server && hasSnippet "pending" kids) = true
    · rw [ite_eq_left hp, ite_eq_left hp]
      refine (copy_spec (upSnippet_spec kids) "pending" env none s hi hg h0).bind fun f s1 hn _ hf =>
        Ran.pure hn.inv (by simp only [erase]) ?_
      simp only [OkN]
      exact ⟨fun f' _ hs => (by rw [hp] at hs; cases hs), fun f' h => (by cases h),
        fun f' h _ => by cases h; exact hf⟩
    · rw [ite_eq_right hp, ite_eq_right hp]
      cases ho : oldBoundary true old with
      | some f0 =>
        simp only [Option.map_some]
        refine (copy_spec (upSnippet_spec kids) "failed" env (some f0) s hi hg fun f hf => ?_).bind
          fun f s1 hn _ hf => Ran.pure hn.inv (by simp only [erase]) ?_
        · cases hf
          cases old with
          | none => cases ho
          | some o => have := hw o rfl; simp only [OkN] at this; exact this.2.1 _ ho
        · simp only [OkN]
          exact ⟨fun f' h => (by cases h), fun f' h => (by cases h; exact hf), fun f' h => by cases h⟩
      | none =>
        simp only [Option.map_none]
        have hc : ∀ i, oldBoundary false old = some i →
            FragOk C (Good s) (tagsOf kids) env (OkL C (Good s) kids) i := fun f hf => by
          cases old with
          | none => cases hf
          | some o =>
            have := hw o rfl
            simp only [OkN] at this
            exact this.1 f hf (by simpa using hp)
        have h1 := frag_spec (upL_spec kids) env (oldBoundary false old) s hi hg hc
        revert h1
        generalize withScope C C.eager (tagsOf kids) env (upL C kids) (oldBoundary false old) s = r
        obtain ⟨r, s1⟩ := r
        intro h1
        have hv := h1.value
        cases r with
        | ok f =>
          simp only [Except.map] at hv
          simp only [← hv]
          have hf := h1.ok f rfl
          refine ⟨h1.next, by simp only [Except.map, erase], fun a ha => ?_⟩
          cases ha
          simp only [OkN]
          exact ⟨fun f' h _ => (by cases h; exact hf), fun f' h => (by cases h),
            fun f' _ h => absurd h hp⟩
        | error e =>
          simp only [Except.map] at hv
          simp only [← hv]
          by_cases hf : (C.catches && hasSnippet "failed" kids) = true
          · rw [ite_eq_left hf, ite_eq_left hf]
            have hv1 := h1.next.rel.vals
            simp only at hv1
            rw [← hv1]
            have h2 := (copy_spec (upSnippet_spec kids) "failed" env none s1 h1.next.inv (h1.next.good hg)
              (fun _ h => by cases h)).bind (er' := erase) (f := fun f s => (.ok (.boundary true f), s))
              (g := fun f => .ok (.boundary true f)) (W' := fun s' i => OkN C (Good s') (.boundary kids) env i)
              fun f s2 hn2 _ hf => Ran.pure hn2.inv (by simp only [erase]) (by
                simp only [OkN]
                exact ⟨fun f' h => (by cases h), fun f' h => (by cases h; exact hf), fun f' h => by cases h⟩)
            exact ⟨h1.next.trans h2.next, h2.value, h2.ok⟩
          · rw [ite_eq_right hf, ite_eq_right hf]
            exact ⟨h1.next, rfl, fun _ h => by cases h⟩
theorem upL_spec : ∀ (ns : List Nd), UpL C ns
  | [] => fun env olds s hi _ _ => by
    simp only [upL, puL]; exact Ran.pure hi (by simp only [eraseL]) (by simp only [OkL])
  | nd :: ns => fun env olds s hi hg hw => by
    simp only [OkL] at hw
    simp only [upL, puL, eraseL_head, eraseL_tail]
    refine (upN_spec nd env olds.head? s hi hg hw.1).bind fun x s1 hn hv hx => ?_
    rw [← hv]
    refine (upL_spec ns env olds.tail s1 hn.inv (hn.good hg)
      (OkL.mono (fun e he => hn.good he) _ _ _ hw.2)).bind fun xs s2 hn2 _ hxs => ?_
    refine Ran.pure hn2.inv (by simp only [eraseL]) ?_
    simp only [OkL]
    exact ⟨fun i h => by cases h; exact OkN.mono (fun e he => hn2.good he) _ _ _ hx, hxs⟩
theorem upSnippet_spec : ∀ (ns : List Nd), UpSnippet C ns
  | [] => fun x env old s hi _ _ => by
    simp only [upSnippet, puSnippet]; exact Ran.pure hi (by simp only [erase]) (by simp only [OkSnippet])
  | .snippet y body :: ns => fun x env old s hi hg hw => by
    simp only [upSnippet, puSnippet, OkSnippet] at hw ⊢
    by_cases h : y = x
    · simp only [ite_eq_left h] at hw ⊢; exact frag_spec (upL_spec body) env old s hi hg hw
    · simp only [ite_eq_right h] at hw ⊢; exact upSnippet_spec ns x env old s hi hg hw
  | .text _ :: ns | .const _ :: ns | .el _ _ :: ns | .ifb _ _ _ :: ns | .each _ _ _ _ :: ns | .comp _ _ :: ns
  | .boundary _ :: ns => fun x env old s hi hg hw => by
    simp only [upSnippet, puSnippet, OkSnippet] at hw ⊢; exact upSnippet_spec ns x env old s hi hg hw
end

end

end SvelteRender.Pkg10TemplateTags11
