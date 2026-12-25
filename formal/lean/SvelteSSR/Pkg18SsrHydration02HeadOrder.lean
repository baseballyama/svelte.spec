/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the `head` of the server output as a function of what
  happened during the render (ssr.output.order): the content of the `svelte:head` elements in the order in
  which they were rendered, whatever blocks, items and components they are in, and the last title.
-/
import SvelteSSR.Pkg18SsrHydration02Order

namespace SvelteSSR.Pkg18SsrHydration02

set_option linter.unusedSimpArgs false

/-- The `svelte:head` elements that are complete, in the order of the rendering: the HTML of the content of
    each, and that of its title, if it has one. -/
def chunks (Δ : List Ev) : List (Str × Option Str) := Δ.filterMap fun
  | .headOut h t => some (h, t)
  | _ => none

/-- The last title. -/
def lastTitle : List (Str × Option Str) → Option Str
  | [] => none
  | c :: cs => lastTitle cs <|> c.2

/-- The HTML of the contents, one after the other. -/
def headHtml (cs : List (Str × Option Str)) : Str := (cs.map Prod.fst).flatten

/-- No output is discarded: no boundary handled an exception, and no binding was assigned, so that no
    template is rendered again. -/
def Undisturbed (Δ : List Ev) : Prop := .caught ∉ Δ ∧ ∀ p a v, .wb p a v ∉ Δ

theorem chunks_append (a b : List Ev) : chunks (a ++ b) = chunks a ++ chunks b := List.filterMap_append

theorem lastTitle_append : ∀ a b, lastTitle (a ++ b) = (lastTitle b <|> lastTitle a)
  | [], b => by simp [lastTitle]
  | c :: a, b => by
    simp only [List.cons_append, lastTitle, lastTitle_append a b]
    cases lastTitle b <;> simp

theorem headHtml_append (a b : List (Str × Option Str)) : headHtml (a ++ b) = headHtml a ++ headHtml b := by
  simp [headHtml]

theorem serList_append {L : Type} : ∀ a b : List (DNode L), serList (a ++ b) = serList a ++ serList b
  | [], _ => by simp [serList]
  | t :: a, b => by simp [serList, serList_append a b]

theorem Undisturbed.left {a b : List Ev} (h : Undisturbed (a ++ b)) : Undisturbed a :=
  ⟨fun x => h.1 (List.mem_append_left _ x), fun p q v x => h.2 p q v (List.mem_append_left _ x)⟩

theorem Undisturbed.right {a b : List Ev} (h : Undisturbed (a ++ b)) : Undisturbed b :=
  ⟨fun x => h.1 (List.mem_append_right _ x), fun p q v x => h.2 p q v (List.mem_append_right _ x)⟩

/-- The head of the output `o` of a computation with the events `Δ`: the contents `cs` of `svelte:head`
    elements that were rendered, in the order of the rendering, and the last of their titles; and of all of
    them when no output was discarded. In the head (`b`), no such element is complete: the content is a part
    of the content of the outer one. -/
def HeadRun (b : Bool) (Δ : List Ev) (o : Out) : Prop :=
  (b = true → Undisturbed Δ → chunks Δ = []) ∧
  (b = false → ∃ cs, cs.Sublist (chunks Δ) ∧ serList o.head = headHtml cs ∧ o.title.map serNode = lastTitle cs ∧
    (Undisturbed Δ → cs = chunks Δ))

/-- `HeadRun` for a computation that returns. -/
def Run (b : Bool) {α : Type} (g : α → Out) (m : M α) : Prop :=
  ∀ s a s', m s = (.ok a, s') → ∃ Δ, s'.trace = s.trace ++ Δ ∧ HeadRun b Δ (g a)

/-- A computation that completes no `svelte:head` element. -/
def Nc : MProp := fun _ _ m => ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧ chunks Δ = []

theorem HeadRun.nil {b : Bool} {Δ : List Ev} {o : Out} (h : chunks Δ = []) (h1 : o.head = []) (h2 : o.title = none) :
    HeadRun b Δ o :=
  ⟨fun _ _ => h, fun _ => ⟨[], List.nil_sublist _, by simp [h1, serList, headHtml], by simp [h2, lastTitle], fun _ => h.symm⟩⟩

theorem HeadRun.app {b : Bool} {Δ Δ' : List Ev} {x y : Out} (h1 : HeadRun b Δ x) (h2 : HeadRun b Δ' y) :
    HeadRun b (Δ ++ Δ') (x.app y) := by
  refine ⟨fun hb hu => by rw [chunks_append, h1.1 hb hu.left, h2.1 hb hu.right]; rfl, fun hb => ?_⟩
  obtain ⟨cs, a1, a2, a3, a4⟩ := h1.2 hb
  obtain ⟨ds, b1, b2, b3, b4⟩ := h2.2 hb
  refine ⟨cs ++ ds, by rw [chunks_append]; exact a1.append b1, ?_, ?_, fun hu => by
    rw [chunks_append, a4 hu.left, b4 hu.right]⟩
  · simp only [Out.app, serList_append, a2, b2, headHtml_append]
  · rw [lastTitle_append, ← a3, ← b3]
    simp only [Out.app]
    cases y.title <;> simp

theorem HeadRun.pre {b : Bool} {Δ Δ' : List Ev} {o : Out} (h : chunks Δ = []) (h' : HeadRun b Δ' o) :
    HeadRun b (Δ ++ Δ') o := by
  refine ⟨fun hb hu => by rw [chunks_append, h, h'.1 hb hu.right]; rfl, fun hb => ?_⟩
  obtain ⟨cs, a1, a2, a3, a4⟩ := h'.2 hb
  exact ⟨cs, by rw [chunks_append, h]; exact a1, a2, a3, fun hu => by rw [chunks_append, h, a4 hu.right]; rfl⟩

theorem HeadRun.post {b : Bool} {Δ Δ' : List Ev} {o : Out} (h : chunks Δ' = []) (h' : HeadRun b Δ o) :
    HeadRun b (Δ ++ Δ') o := by
  refine ⟨fun hb hu => by rw [chunks_append, h, h'.1 hb hu.left]; rfl, fun hb => ?_⟩
  obtain ⟨cs, a1, a2, a3, a4⟩ := h'.2 hb
  exact ⟨cs, by rw [chunks_append, h]; simpa using a1, a2, a3, fun hu => by rw [chunks_append, h, a4 hu.left]; simp⟩

/-- After events by which an output is discarded, only the later ones count. -/
theorem HeadRun.discard {b : Bool} {Δ Δ' : List Ev} {o : Out} (h : ¬Undisturbed Δ) (h' : HeadRun b Δ' o) :
    HeadRun b (Δ ++ Δ') o := by
  refine ⟨fun _ hu => absurd hu.left h, fun hb => ?_⟩
  obtain ⟨cs, a1, a2, a3, a4⟩ := h'.2 hb
  exact ⟨cs, by rw [chunks_append]; exact a1.trans (List.sublist_append_right _ _), a2, a3, fun hu => absurd hu.left h⟩

/-! ## Computations that complete no `svelte:head` element -/

theorem Nc.one {p : IPath} {α : Type} {m : M α}
    (h : ∀ s, (m s).2.trace = s.trace ∨ ∃ e, (m s).2.trace = s.trace ++ [e] ∧ chunks [e] = []) : Nc p m := fun s => by
  rcases h s with h | ⟨e, h1, h2⟩
  · exact ⟨[], by simp [h], rfl⟩
  · exact ⟨[e], h1, h2⟩

theorem nc_bind {p : IPath} {α β : Type} (m : M α) (f : α → M β) (hm : Nc p m)
    (hf : ∀ a, Nc p (f a)) : Nc p (M.bind m f) := fun s => by
  obtain ⟨Δ, h1, h2⟩ := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]; rw [hs] at h1; exact ⟨Δ, h1, h2⟩
  · rw [bind_ok hs]
    rw [hs] at h1
    obtain ⟨Δ', h4, h5⟩ := hf a s1
    exact ⟨Δ ++ Δ', by rw [h4, h1, List.append_assoc], by rw [chunks_append, h2, h5]; rfl⟩

theorem nc_pure (p : IPath) {α : Type} (a : α) : Nc p (M.pure a) := .one fun s => by
  rw [pure_apply]; exact .inl rfl

theorem nc_ctxRef (p : IPath) : Nc p ctxRef := .one fun s => by
  unfold ctxRef
  split
  · exact .inr ⟨_, rfl, rfl⟩
  · exact .inl rfl
  · exact .inl rfl

theorem nc_closed : ClosedS Nc where
  pure p _ a := nc_pure p a
  bind p _ _ m f hm hf := nc_bind m f hm hf
  log p l := .one fun s => .inr ⟨_, rfl, rfl⟩
  raise p _ v := .one fun s => .inr ⟨_, rfl, rfl⟩
  readCell p a := .one fun s => .inl rfl
  readMod p a := .one fun s => .inl rfl
  readAborted p := .one fun s => .inl rfl
  writeMod p i v := .one fun s => .inl rfl
  writeCell p a v := .one fun s => by
    cases a with
    | none => exact .inl rfl
    | some a => exact .inr ⟨_, rfl, rfl⟩
  getCtx p k := by
    simp only [getCtx, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_ctxRef p) fun r => nc_bind _ _ (.one fun s => .inl rfl) fun m =>
      nc_bind _ _ (.one fun s => .inr ⟨_, rfl, rfl⟩) fun _ => nc_pure p _
  hasCtx p k := by
    simp only [hasCtx, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_ctxRef p) fun r => nc_bind _ _ (.one fun s => .inl rfl) fun m =>
      nc_bind _ _ (.one fun s => .inr ⟨_, rfl, rfl⟩) fun _ => nc_pure p _
  ctxKeys p := by
    simp only [ctxKeys, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_ctxRef p) fun r => nc_bind _ _ (.one fun s => .inl rfl) fun m =>
      nc_bind _ _ (.one fun s => .inr ⟨_, rfl, rfl⟩) fun _ => nc_pure p _
  setCtx p k v := by
    simp only [setCtx, bind_eq]
    exact nc_bind _ _ (nc_ctxRef p) fun r => nc_bind _ _ (.one fun s => .inl rfl) fun m =>
      (.one fun s => .inr ⟨_, rfl, rfl⟩)
  alloc p v := .one fun s => .inr ⟨_, rfl, rfl⟩
  register p vs e := .one fun s => .inr ⟨_, rfl, rfl⟩
  hydrPut p C k v := .one fun s => by
    unfold hydrPut
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl, rfl⟩

theorem nc_evAt (env : Env) (q : Pos) (e : Expr) : Nc [] (evAt env q e) := by
  simp only [evAt, bind_eq, pure_eq]
  exact nc_bind _ _ (.one fun s => .inr ⟨_, rfl, rfl⟩) fun _ => nc_bind _ _ (closed_ev nc_closed.toClosedE env e) fun v =>
    nc_bind _ _ (.one fun s => .inr ⟨_, rfl, rfl⟩) fun _ => nc_pure _ _

theorem nc_rAttrs (env : Env) (q : Pos) : ∀ (as : List Attr) (k : Nat) (acc : AAcc), Nc [] (rAttrs env q k as acc)
  | [], _, _ => nc_pure _ _
  | a :: as, k, _ => by
    simp only [rAttrs, bind_eq]
    exact nc_bind _ _ (nc_evAt env _ _) fun _ => nc_rAttrs env q as (k + 1) _

theorem nc_rExprs (env : Env) (q : Pos) : ∀ (es : List Expr) (k : Nat), Nc [] (rExprs env q k es)
  | [], _ => nc_pure _ _
  | _ :: es, k => by
    simp only [rExprs, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_evAt env _ _) fun _ => nc_bind _ _ (nc_rExprs env q es (k + 1)) fun _ => nc_pure _ _

theorem nc_rArgs (env : Env) (q : Pos) : ∀ (as : List Arg) (k : Nat), Nc [] (rArgs env q k as)
  | [], _ => nc_pure _ _
  | .prop .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_evAt env _ _) fun _ => nc_bind _ _ (nc_rArgs env q as (k + 1)) fun _ => nc_pure _ _
  | .spread _ :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact nc_bind _ _ (nc_evAt env _ _) fun _ => nc_bind _ _ (nc_rArgs env q as (k + 1)) fun _ => nc_pure _ _
  | .bind .. :: as, k => nc_rArgs env q as (k + 1)

theorem nc_allocs : ∀ (vs : List Val) (env : Env), Nc [] (allocs env vs)
  | [], _ => nc_pure _ _
  | v :: vs, env => by
    simp only [allocs, bind_eq]
    exact nc_bind _ _ (nc_closed.alloc _ _) fun a => nc_allocs vs (env.add a)

theorem nc_part (t : Nat) (q : Pos) (T : Frag) : Nc [] (startPart t q T) := .one fun _ => .inr ⟨_, rfl, rfl⟩

theorem nc_writeBack (p : IPath) (bs : List (String × Nat)) : ∀ fs, Nc [] (writeBack p bs fs)
  | [] => nc_pure _ _
  | (n, v) :: fs => by
    simp only [writeBack, bind_eq, pure_eq]
    cases bs.lookup n
    · exact nc_writeBack p bs fs
    · refine nc_bind _ _ (.one fun s => ?_) fun _ => nc_writeBack p bs fs
      unfold writeBack1
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl rfl

/-! ## The rules -/

theorem Nc.ok {p : IPath} {α : Type} {m : M α} (h : Nc p m) {s s' : St} {a : α} (e : m s = (.ok a, s')) :
    ∃ Δ, s'.trace = s.trace ++ Δ ∧ chunks Δ = [] := by
  obtain ⟨Δ, h1, h2⟩ := h s
  rw [e] at h1
  exact ⟨Δ, h1, h2⟩

theorem run_pure {b : Bool} {α : Type} {g : α → Out} {a : α} (h1 : (g a).head = []) (h2 : (g a).title = none) :
    Run b g (M.pure a) := fun s x s' e => by
  obtain ⟨rfl, rfl⟩ := pure_inv e
  exact ⟨[], by simp, .nil rfl h1 h2⟩

theorem run_bind {b : Bool} {p : IPath} {α β : Type} {g : β → Out} {m : M α} {f : α → M β} (hm : Nc p m)
    (hf : ∀ a, Run b g (f a)) : Run b g (M.bind m f) := fun s x s' e => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_inv e
  obtain ⟨Δ, a1, a2⟩ := hm.ok h1
  obtain ⟨Δ', b1, b2⟩ := hf a s1 x s' h2
  exact ⟨Δ ++ Δ', by rw [b1, a1, List.append_assoc], b2.pre a2⟩

theorem run_seq {b : Bool} {m m' : M Out} (h1 : Run b id m) (h2 : Run b id m') :
    Run b id (M.bind m fun x => M.bind m' fun y => M.pure (x.app y)) := fun s x s' e => by
  obtain ⟨a, s1, e1, e⟩ := bind_ok_inv e
  obtain ⟨c, s2, e2, e⟩ := bind_ok_inv e
  obtain ⟨rfl, rfl⟩ := pure_inv e
  obtain ⟨Δ, a1, a2⟩ := h1 _ _ _ e1
  obtain ⟨Δ', b1, b2⟩ := h2 _ _ _ e2
  exact ⟨Δ ++ Δ', by rw [b1, a1, List.append_assoc], a2.app b2⟩

/-- An output with the same head. -/
theorem run_el {b : Bool} (tag : String) (as : AAcc) (m : M Out) (h : Run b id m) :
    Run b id (M.bind m fun o => M.pure (elOut tag as o)) := fun s x s' e => by
  obtain ⟨a, s1, e1, e⟩ := bind_ok_inv e
  obtain ⟨rfl, rfl⟩ := pure_inv e
  exact (h _ _ _ e1 : ∃ Δ, _ ∧ HeadRun b Δ a)

theorem run_guard {c : Bool} {b : M Out} {h : Option (Val → M Out)} (hb : Run c id b) (hg : Grow b)
    (hh : ∀ f, h = some f → ∀ v, Run c id (f v)) : Run c id (guard b h) := fun s a s' e => by
  unfold guard at e
  split at e
  · rename_i v s1 hs
    split at e
    · rename_i f
      obtain ⟨Δ, a1⟩ := hg s
      rw [hs] at a1
      have a1 : s1.trace = _ := a1
      obtain ⟨Δ', b1, b2⟩ := hh f rfl _ _ _ _ e
      refine ⟨(Δ ++ [.caught]) ++ Δ', by rw [b1]; simp [St.emit, a1], b2.discard fun hu => hu.1 (by simp)⟩
    · simp at e
  · exact hb s a s' e

theorem run_rItems {b : Bool} (f : Nat → String → M Out) (h : ∀ k x, Run b id (f k x)) :
    ∀ xs k, Run b id (rItems f k xs)
  | [], _ => run_pure rfl rfl
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq]
    exact run_seq (h k x) (run_rItems f h xs (k + 1))

/-- Without an assignment of a binding, the flag of the instance stays true. -/
theorem settledBy_noWb (p : IPath) : ∀ (Δ : List Ev), (∀ q a v, .wb q a v ∉ Δ) → settledBy p true Δ = true
  | [], _ => rfl
  | e :: es, h => by
    have ih := settledBy_noWb p es fun q a v hm => h q a v (List.mem_cons_of_mem _ hm)
    cases e <;> first
      | exact ih
      | exact absurd (List.mem_cons_self ..) (h _ _ _)
      | (simp only [settledBy]; split <;> exact ih)

theorem run_settle {c : Bool} (p : IPath) (T : Frag) (b : Nat → M Out) (h : ∀ t, Run c id (b t))
    (hs : ∀ t, TQ PSettled p (b t)) : ∀ n, Run c id (settle p T b n)
  | 0 => fun s a s' e => by simp [settle, outOfFuel] at e
  | n + 1 => fun s x s' e => by
    simp only [settle, bind_eq, pure_eq] at e
    obtain ⟨t, s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨o, s2, h2, e⟩ := bind_ok_inv e
    obtain ⟨d, s3, h3, e⟩ := bind_ok_inv e
    have h1 : ((Except.ok _ : Except Err Nat), _) = (Except.ok t, s1) := h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h3 : ((Except.ok s2.settled : Except Err Bool), s2) = _ := h3
    cases h3
    obtain ⟨Δ, a1, a2⟩ := h _ _ _ _ h2
    have a1 : s2.trace = (s.trace ++ [.render p]) ++ Δ := a1
    split at e
    · obtain ⟨rfl, rfl⟩ := pure_inv e
      exact ⟨[.render p] ++ Δ, by rw [a1, List.append_assoc], a2.pre rfl⟩
    · rename_i hd
      obtain ⟨Δ', b1, b2⟩ := run_settle p T b h hs n _ _ _ e
      obtain ⟨Δs, c1, c2⟩ := hs s.tmpls.length ({ s with settled := true, tmpls := s.tmpls ++ [T] }.emit (.render p))
      rw [h2] at c1 c2
      have c1 : s2.trace = (s.trace ++ [.render p]) ++ Δs := c1
      obtain rfl := List.append_cancel_left (c1.symm.trans a1)
      have c3 : s2.settled = settledBy p true Δs := c2.1
      refine ⟨([.render p] ++ Δs) ++ Δ', by rw [b1, a1]; simp, b2.discard fun hu => hd ?_⟩
      rw [c3]
      exact settledBy_noWb p Δs hu.right.2

mutual
theorem rNode_run (C : Cfg) : ∀ (n : Node) (env : Env) (q : Pos), Run env.inHead id (rNode C env q n)
  | .text _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact run_bind (nc_evAt _ _ _) fun _ => run_pure rfl rfl
  | .lit _, env, q => by unfold rNode; exact run_pure rfl rfl
  | .html _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact run_bind (nc_evAt _ _ _) fun _ => run_pure rfl rfl
  | .title _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_evAt _ _ _) fun v => ?_
    cases hh : env.inHead
    · exact run_pure rfl rfl
    · intro s x s' e
      obtain ⟨rfl, rfl⟩ := pure_inv e
      exact ⟨[], by simp, fun _ _ => rfl, by simp⟩
  | .el _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact run_bind (nc_rAttrs _ _ _ _ _) fun _ => run_el _ _ _ (rFrag_run C kids env _ _)
  | .dyn _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_evAt _ _ _) fun v => ?_
    split
    · exact run_bind (nc_rAttrs _ _ _ _ _) fun _ => run_el _ _ _ (rFrag_run C kids env _ _)
    · exact run_pure rfl rfl
  | .ifc brs, env, q => by unfold rNode; exact rBrs_run C brs env q 0
  | .each _ body els, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_evAt _ _ _) fun v => ?_
    split
    · exact rFrag_run C els env _ _
    · exact run_rItems _ (fun k x => run_bind (nc_part _ _ _) fun t => run_bind (nc_closed.alloc [] _) fun a =>
        rFrag_run C body { (env.add a) with tid := t } _ _) _ _
  | .key _ body, env, q => by unfold rNode; exact rFrag_run C body env _ _
  | .aw _ pend body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_evAt _ _ _) fun v => ?_
    split
    · exact rFrag_run C pend env _ _
    · exact run_bind (nc_closed.alloc [] _) fun a => rFrag_run C body (env.add a) _ _
  | .render args body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_rExprs _ _ _ _) fun vs => run_bind (nc_part _ _ _) fun t s x s' e => ?_
    obtain ⟨env', s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨Δ, a1, a2⟩ := (nc_allocs vs env).ok h1
    obtain ⟨Δ', b1, b2⟩ := rFrag_run C body { env' with tid := t } [] 0 _ _ _ e
    rw [show ({ env' with tid := t } : Env).inHead = env.inHead from allocs_inHead vs env env' _ _ h1] at b2
    exact ⟨Δ ++ Δ', by rw [b1, a1, List.append_assoc], b2.pre a2⟩
  | .comp args c, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_bind (nc_rArgs _ _ _ _) fun ps s x s' e => ?_
    obtain ⟨y, s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨_, s2, h2, e⟩ := bind_ok_inv e
    obtain ⟨rfl, rfl⟩ := pure_inv e
    obtain ⟨Δ, a1, a2⟩ := rComp_run C c env.path _ env.inHead _ _ _ _ _ h1
    obtain ⟨Δ', b1, b2⟩ := (nc_writeBack _ _ _).ok h2
    exact ⟨Δ ++ Δ', by rw [b1, a1, List.append_assoc], a2.post b2⟩
  | .boundary body, env, q => by
    unfold rNode; exact run_guard (rFrag_run C body env _ _) (grow_rFrag C _ _ _ _) (fun g e => nomatch e)
  | .boundaryF body failed, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine run_guard (rFrag_run C body env _ _) (grow_rFrag C _ _ _ _) fun g hg v => ?_
    cases htf : C.tf with
    | none => simp [htf] at hg
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at hg
      subst hg
      simp only
      split
      · exact fun s a s' e => by simp [raise] at e
      · exact run_bind (nc_part _ _ _) fun t => run_bind (nc_closed.alloc [] _) fun a =>
          rFrag_run C failed { (env.add a) with tid := t } _ _
  | .head f, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    intro s x s' e
    obtain ⟨_, s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨o, s2, h2, e⟩ := bind_ok_inv e
    obtain ⟨_, s3, h3, e⟩ := bind_ok_inv e
    obtain ⟨rfl, rfl⟩ := pure_inv e
    have h1 : ((Except.ok () : Except Err Unit), s.emit (.head env.path)) = _ := h1
    cases h1
    obtain ⟨Δ, a1, a2⟩ := rFrag_run C f { env with inHead := true } _ _ _ _ _ h2
    have a1 : s2.trace = (s.trace ++ [.head env.path]) ++ Δ := a1
    cases hh : env.inHead
    · simp only [endHead, hh, Bool.false_eq_true, ite_false, emit, Prod.mk.injEq, true_and] at h3
      subst h3
      refine ⟨[.head env.path] ++ Δ ++ [.headOut (serList (o.main ++ o.head)) (o.title.map serNode)],
        by simp [St.emit, a1], by simp, fun _ => ⟨[(serList (o.main ++ o.head), o.title.map serNode)], ?_, ?_, ?_, ?_⟩⟩
      · rw [chunks_append]; exact List.sublist_append_right _ _
      · simp [headOut, headHtml]
      · simp [headOut, lastTitle]
      · intro hu
        rw [chunks_append, chunks_append, a2.1 rfl hu.left.right]
        rfl
    · simp only [endHead, hh, ite_true] at h3
      obtain ⟨-, rfl⟩ := pure_inv h3
      exact ⟨[.head env.path] ++ Δ, by rw [a1, List.append_assoc], fun _ hu => by
        rw [chunks_append, a2.1 rfl hu.right]; rfl, by simp⟩

theorem rFrag_run (C : Cfg) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat), Run env.inHead id (rFrag C env q i f)
  | .nil, env, q, i => by unfold rFrag; exact run_pure rfl rfl
  | .cons n rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact run_seq (rNode_run C n env _) (rFrag_run C rest env q (i + 1))
  | .const _ rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact run_bind (nc_evAt _ _ _) fun _ => run_bind (nc_closed.alloc [] _) fun a => rFrag_run C rest (env.add a) q (i + 1)

theorem rBrs_run (C : Cfg) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat), Run env.inHead id (rBrs C env q j b)
  | .els f, env, q, j => by unfold rBrs; exact rFrag_run C f env _ _
  | .br _ f rest, env, q, j => by
    unfold rBrs; simp only [bind_eq, pure_eq]
    refine run_bind (nc_evAt _ _ _) fun v => ?_
    split
    · exact rFrag_run C f env _ _
    · exact rBrs_run C rest env q (j + 1)

theorem rComp_run (C : Cfg) : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)),
    Run inHead Prod.fst (rComp C path src inHead props binds c)
  | .mk params script body css, path, src, inHead, props, binds => by
    rw [rComp_eq]
    intro s x s' e
    unfold withInst at e
    rcases hi : instBody C path inHead props binds params script body s.nInst
        ((s.enter css).emit (.inst (s.nInst :: path) css src)) with ⟨r, s2⟩
    rw [hi] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    unfold instBody at hi
    simp only [bind_eq, pure_eq] at hi
    obtain ⟨env1, s3, h1, hi⟩ := bind_ok_inv hi
    obtain ⟨env, s4, h2, hi⟩ := bind_ok_inv hi
    obtain ⟨o', s5, h3, hi⟩ := bind_ok_inv hi
    obtain ⟨fs', s6, h4, hi⟩ := bind_ok_inv hi
    obtain ⟨rfl, rfl⟩ := pure_inv hi
    have h4 : ((Except.ok _ : Except Err _), s5) = _ := h4
    cases h4
    have e1 := rParams_env props binds params _ _ _ _ h1
    have e2 := rScript_env C script _ _ _ _ h2
    have q1 : Nc (s.nInst :: path) (rParams props binds { path := s.nInst :: path, inHead := inHead } params) := by
      have := rParams_bind nc_closed props binds M.pure (s.nInst :: path) (fun env _ => nc_pure _ _) params
        { path := s.nInst :: path, inHead := inHead } rfl
      rwa [bind_pure] at this
    have q2 : Nc (s.nInst :: path) (rScript C env1 script) := by
      have := rScript_bind nc_closed C M.pure (s.nInst :: path) (fun env _ => nc_pure _ _) script env1 e1.1
      rwa [bind_pure] at this
    obtain ⟨Δa, a1, a2⟩ := q1.ok h1
    obtain ⟨Δb, b1, b2⟩ := q2.ok h2
    have he : env.path = s.nInst :: path := e2.1.trans e1.1
    obtain ⟨Δc, c1, c2⟩ := run_settle (c := env.inHead) (s.nInst :: path) body _
      (fun t => rFrag_run C body { env with tid := t } [] 0)
      (fun t => he ▸ closed_rFrag settled_closed.closed C body { env with tid := t } [] 0) _ _ _ _ h3
    rw [show env.inHead = inHead from e2.2.trans e1.2] at c2
    have a1 : s3.trace = (s.trace ++ [.inst (s.nInst :: path) css src]) ++ Δa := a1
    refine ⟨[.inst (s.nInst :: path) css src] ++ Δa ++ Δb ++ Δc, ?_, HeadRun.pre ?_ c2⟩
    · show s5.trace = _
      rw [c1, b1, a1]; simp
    · rw [chunks_append, chunks_append, a2, b2]; rfl
end

/-! ## The requirement -/

/-- The content of the head and the last title of the content of a render. -/
theorem content_head (C : Cfg) (o : Opts) (c : Comp) (w : World) (out : Out) (h : (content C o c w).1 = .ok out) :
    ∃ cs, cs.Sublist (chunks (content C o c w).2.trace) ∧ serList out.head = headHtml cs ∧
      out.title.map serNode = lastTitle cs ∧
      (Undisturbed (content C o c w).2.trace → cs = chunks (content C o c w).2.trace) := by
  unfold content at h ⊢
  split at h
  · rename_i out' fs s1 he
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨Δ, a1, a2⟩ := rComp_run C c [] none false o.props [] _ _ _ he
    have a1 : s1.trace = Δ := a1
    simp only [a1]
    exact a2.2 rfl
  · simp at h

theorem serList_opt {L : Type} (t : Option (DNode L)) : serList t.toList = (t.map serNode).getD [] := by
  cases t <;> simp [serList]

/-- **The `head` String** (ssr.output.order). The `head` of every render that succeeds is, in this order,
    1. the `script` element of the hydratable values, exactly when the mode is async and there is a value;
    2. the content of the `svelte:head` elements in the order in which they were rendered (`chunks`),
       whatever blocks, items, snippets and components they are in. When a boundary handled an exception or a
       template was rendered again, some of them were discarded (`cs` is a sublist); otherwise it is all;
    3. the last title of these elements;
    4. a `style` element for each style sheet of the components that were instantiated, one per component. -/
theorem head_string (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res) (h : (render C o c w).1 = .ok r) :
    ∃ (sc : Option DN) (cs : List (Str × Option Str)), (Key.get r .head).toList = serList sc.toList ++ headHtml cs ++ (lastTitle cs).getD [] ++
        serList ((Head.dedupFirst (cssOf (content C o c w).2.trace)).map styleDN) ∧
      (sc = if C.mode = .async ∧ (content C o c w).2.hydr ≠ [] then
        some (Hydratable.scriptElem C.Z [] false (content C o c w).2.hydr) else none) ∧
      cs.Sublist (chunks (content C o c w).2.trace) ∧
      (Undisturbed (content C o c w).2.trace → cs = chunks (content C o c w).2.trace) := by
  have hc := render_ok_completion h
  have hst := content_styles C o c w
  have hh := content_head C o c w
  unfold completion at hc
  rcases hk : content C o c w with ⟨_ | out, s⟩
  · rw [hk] at hc; simp at hc
  · rw [hk] at hc hst hh
    simp only at hc hst hh ⊢
    split at hc
    · rename_i sc hs
      simp only [Except.ok.injEq] at hc
      subst hc
      obtain ⟨cs, a1, a2, a3, a4⟩ := hh out rfl
      refine ⟨sc, cs, ?_, ?_, a1, a4⟩
      · simp only [Key.get, String.toList_ofList, headNodes, serList_append, a2, ← a3, serList_opt, hst]
      · unfold serialize at hs
        split at hs
        · rename_i hm
          by_cases he : s.hydr = []
          · rw [he, Hydratable.serialize_empty] at hs
            simp only [Except.ok.injEq] at hs
            simp [he, ← hs]
          · split at hs
            · rename_i sc' he'
              simp only [Except.ok.injEq] at hs
              subst hs
              simp only [hm, he, ne_eq, not_false_eq_true, and_self, ite_true]
              cases sc' with
              | some e => rw [serialize_script_shape he']
              | none =>
                exfalso
                unfold Hydratable.serializeHydratables at he'
                split at he'
                · rename_i hx; exact he (by simpa using hx)
                · simp only at he'
                  split at he' <;> simp at he'
            · simp at hs
        · rename_i hm
          simp only [Except.ok.injEq] at hs
          simp [hm, ← hs]
    · simp at hc

end SvelteSSR.Pkg18SsrHydration02
