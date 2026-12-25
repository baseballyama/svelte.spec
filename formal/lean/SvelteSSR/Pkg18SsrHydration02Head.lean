/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the `head` of the server output
  (ssr.output.head-empty, ssr.output.order).
-/
import SvelteSSR.Pkg18SsrHydration02Fresh

namespace SvelteSSR.Pkg18SsrHydration02

set_option linter.unusedSimpArgs false

/-! ## No content of `svelte:head` -/

theorem true_closed : TClosed (fun _ _ _ _ _ => True) := by constructor <;> (try constructor) <;> (try constructor) <;> intros <;> trivial

/-- The trace only grows. -/
def Grow {α : Type} (m : M α) : Prop := ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ

theorem TQ.grow {p : IPath} {α : Type} {m : M α} (h : TQ (fun _ _ _ _ _ => True) p m) : Grow m := fun s =>
  let ⟨Δ, h, _⟩ := h s; ⟨Δ, h⟩

theorem Grow.bind {α β : Type} {m : M α} {f : α → M β} (hm : Grow m) (hf : ∀ a, Grow (f a)) :
    Grow (M.bind m f) := fun s => by
  obtain ⟨Δ, h⟩ := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [bind_error hs]; rw [hs] at h; exact ⟨Δ, h⟩
  · rw [bind_ok hs]; rw [hs] at h
    obtain ⟨Δ', h'⟩ := hf a s1
    exact ⟨Δ ++ Δ', by rw [h', h, List.append_assoc]⟩

theorem grow_pure {α : Type} (a : α) : Grow (M.pure a) := fun s => ⟨[], by simp [pure_apply]⟩

theorem grow_rFrag (C : Cfg) (env : Env) (q : Pos) (i : Nat) (f : Frag) : Grow (rFrag C env q i f) :=
  (closed_rFrag true_closed.closed C f env q i).grow

/-- No `svelte:head` element was rendered up to a state. -/
def NoHead (s : St) : Prop := ∀ q, .head q ∉ s.trace

/-- The element that a `title` element of `svelte:head` gives. -/
def IsTitle (t : DN) : Prop := ∃ s : String, t = .element .html "title".toList [] [] (textDN s)

/-- What an output has for the head: its title, if any, is a `title` element, and when it is not rendered
    in the head (`b`) and no `svelte:head` element was rendered, there is nothing. -/
def HeadOK (b : Bool) (s : St) (o : Out) : Prop :=
  (∀ t, o.title = some t → IsTitle t) ∧ (b = false → NoHead s → o.head = [] ∧ o.title = none)

/-- `HeadOK` for the output of a computation. -/
def Body (b : Bool) {α : Type} (g : α → Out) (m : M α) : Prop :=
  ∀ s a s', m s = (.ok a, s') → HeadOK b s' (g a)

theorem HeadOK.of_nil {b : Bool} {s : St} {o : Out} (h1 : o.head = []) (h2 : o.title = none) : HeadOK b s o :=
  ⟨by simp [h2], fun _ _ => ⟨h1, h2⟩⟩

theorem HeadOK.mono {b : Bool} {s s' : St} {o : Out} (h : HeadOK b s o) (hs : NoHead s' → NoHead s) :
    HeadOK b s' o := ⟨h.1, fun hb hn => h.2 hb (hs hn)⟩

theorem HeadOK.app {b : Bool} {s : St} {x y : Out} (h1 : HeadOK b s x) (h2 : HeadOK b s y) :
    HeadOK b s (x.app y) := by
  refine ⟨fun t ht => ?_, fun hb hn => by simp [Out.app, h1.2 hb hn, h2.2 hb hn]⟩
  simp only [Out.app] at ht
  cases hy : y.title with
  | some u => rw [hy] at ht; simp at ht; exact ht ▸ h2.1 u hy
  | none => rw [hy] at ht; simp at ht; exact h1.1 t ht

theorem body_pure {b : Bool} {α : Type} {g : α → Out} {a : α} (h : ∀ s, HeadOK b s (g a)) :
    Body b g (M.pure a) := fun s x s' e => by
  rw [pure_apply] at e; cases e; exact h _

theorem body_bind {b : Bool} {α β : Type} {g : β → Out} {m : M α} {f : α → M β} (hf : ∀ a, Body b g (f a)) :
    Body b g (M.bind m f) := fun s x s' e => by
  obtain ⟨a, s1, _, h2⟩ := bind_ok_inv e
  exact hf a s1 x s' h2

/-- An output that is a function of the output of a part. -/
theorem body_map {b : Bool} {α β : Type} {g : β → Out} {k : α → Out} {m : M α} {f : α → M β} (hm : Body b k m)
    (hg : ∀ a, Grow (f a)) (hf : ∀ a s x s', f a s = (.ok x, s') → HeadOK b s' (k a) → HeadOK b s' (g x)) :
    Body b g (M.bind m f) := fun s x s' e => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok_inv e
  refine hf a s1 x s' h2 ((hm s a s1 h1).mono fun hn q hq => ?_)
  obtain ⟨Δ, hΔ⟩ := hg a s1
  rw [h2] at hΔ
  have hΔ : s'.trace = _ := hΔ
  exact hn q (hΔ ▸ List.mem_append_left _ hq)

theorem pure_inv {α : Type} {a x : α} {s s' : St} (h : M.pure a s = (.ok x, s')) : a = x ∧ s = s' := by
  rw [pure_apply] at h; cases h; exact ⟨rfl, rfl⟩

theorem body_seq {b : Bool} {m m' : M Out} (h1 : Body b id m) (h2 : Body b id m') (hg : Grow m') :
    Body b id (M.bind m fun x => M.bind m' fun y => M.pure (x.app y)) :=
  body_map h1 (fun _ => hg.bind fun _ => grow_pure _) fun x s o s' e hx => by
    obtain ⟨y, s1, e1, e2⟩ := bind_ok_inv e
    obtain ⟨rfl, rfl⟩ := pure_inv e2
    exact hx.app (h2 _ _ _ e1)

theorem body_guard {c : Bool} {b : M Out} {h : Option (Val → M Out)} (hb : Body c id b)
    (hh : ∀ f, h = some f → ∀ v, Body c id (f v)) : Body c id (guard b h) := fun s a s' e => by
  unfold guard at e
  split at e
  · split at e
    · rename_i f; exact hh f rfl _ _ _ _ e
    · simp at e
  · exact hb s a s' e

theorem grow_rItems (f : Nat → String → M Out) (hg : ∀ k x, Grow (f k x)) : ∀ xs k, Grow (rItems f k xs)
  | [], _ => grow_pure _
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq]
    exact (hg k x).bind fun _ => (grow_rItems f hg xs (k + 1)).bind fun _ => grow_pure _

theorem body_rItems {b : Bool} (f : Nat → String → M Out) (hg : ∀ k x, Grow (f k x)) (h : ∀ k x, Body b id (f k x)) :
    ∀ xs k, Body b id (rItems f k xs)
  | [], _ => body_pure fun _ => .of_nil rfl rfl
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq]
    exact body_seq (h k x) (body_rItems f hg h xs (k + 1)) (grow_rItems f hg xs (k + 1))

theorem body_settle {c : Bool} (p : IPath) (T : Frag) (b : Nat → M Out) (h : ∀ t, Body c id (b t)) :
    ∀ n, Body c id (settle p T b n)
  | 0 => fun s a s' e => by simp [settle, outOfFuel] at e
  | n + 1 => by
    simp only [settle, bind_eq, pure_eq]
    refine body_bind fun t => fun s x s' e => ?_
    obtain ⟨o, s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨d, s2, h2, e⟩ := bind_ok_inv e
    have h2 : ((Except.ok s1.settled : Except Err Bool), s1) = _ := h2
    cases h2
    split at e
    · obtain ⟨rfl, rfl⟩ := pure_inv e
      exact h t _ _ _ h1
    · exact body_settle p T b h n _ _ _ e

theorem body_el {b : Bool} (tag : String) (as : AAcc) (m : M Out) (h : Body b id m) :
    Body b id (M.bind m fun o => M.pure (elOut tag as o)) :=
  body_map h (fun _ => grow_pure _) fun o s x s' e ho => by
    obtain ⟨rfl, rfl⟩ := pure_inv e; exact ho

theorem grow_alloc (v : Val) : Grow (alloc v) := fun _ => ⟨_, rfl⟩

theorem grow_part (t : Nat) (q : Pos) (T : Frag) : Grow (startPart t q T) := fun _ => ⟨_, rfl⟩

theorem grow_endHead (b : Bool) (o : Out) : Grow (endHead b o) := by
  unfold endHead; split
  · exact grow_pure _
  · exact fun _ => ⟨_, rfl⟩

theorem allocs_inHead : ∀ (vs : List Val) (env env' : Env) (s s' : St), allocs env vs s = (.ok env', s') →
    env'.inHead = env.inHead
  | [], env, env', s, s', h => by
    simp only [allocs, pure_eq] at h
    obtain ⟨rfl, -⟩ := pure_inv h; rfl
  | v :: vs, env, env', s, s', h => by
    simp only [allocs, bind_eq] at h
    obtain ⟨a, s1, _, h⟩ := bind_ok_inv h
    exact allocs_inHead vs (env.add a) env' _ _ h

mutual
theorem rNode_head (C : Cfg) : ∀ (n : Node) (env : Env) (q : Pos), Body env.inHead id (rNode C env q n)
  | .text _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact body_bind fun _ => body_pure fun _ => .of_nil rfl rfl
  | .lit _, env, q => by unfold rNode; exact body_pure fun _ => .of_nil rfl rfl
  | .html _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact body_bind fun _ => body_pure fun _ => .of_nil rfl rfl
  | .title _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun v => body_pure fun s => ?_
    cases hh : env.inHead
    · exact .of_nil rfl rfl
    · exact ⟨fun t ht => ⟨v.text, by simpa using ht.symm⟩, by simp⟩
  | .el _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact body_bind fun _ => body_el _ _ _ (rFrag_head C kids env _ _)
  | .dyn _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun v => ?_
    split
    · exact body_bind fun _ => body_el _ _ _ (rFrag_head C kids env _ _)
    · exact body_pure fun _ => .of_nil rfl rfl
  | .ifc brs, env, q => by unfold rNode; exact rBrs_head C brs env q 0
  | .each _ body els, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun v => ?_
    split
    · exact rFrag_head C els env _ _
    · exact body_rItems _ (fun k x => (grow_part _ _ _).bind fun t => (grow_alloc _).bind fun a => grow_rFrag C _ _ _ _)
        (fun k x => body_bind fun t => body_bind fun a => rFrag_head C body { (env.add a) with tid := t } _ _) _ _
  | .key _ body, env, q => by unfold rNode; exact rFrag_head C body env _ _
  | .aw _ pend body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun v => ?_
    split
    · exact rFrag_head C pend env _ _
    · exact body_bind fun a => rFrag_head C body (env.add a) _ _
  | .render args body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun vs => body_bind fun t s x s' e => ?_
    obtain ⟨env', s1, h1, e⟩ := bind_ok_inv e
    have := rFrag_head C body { env' with tid := t } [] 0 _ _ _ e
    rwa [show ({ env' with tid := t } : Env).inHead = env.inHead from allocs_inHead vs env env' _ _ h1] at this
  | .comp args c, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_bind fun ps => body_map (rComp_head C c env.path _ env.inHead _ _)
      (fun x => ((closed_writeBack true_closed.closed.toClosedT env.path _ _).grow).bind fun _ => grow_pure _) fun x s o s' e hx => ?_
    obtain ⟨_, s1, _, e⟩ := bind_ok_inv e
    obtain ⟨rfl, rfl⟩ := pure_inv e
    exact hx
  | .boundary body, env, q => by
    unfold rNode; exact body_guard (rFrag_head C body env _ _) (fun g e => nomatch e)
  | .boundaryF body failed, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine body_guard (rFrag_head C body env _ _) fun g hg v => ?_
    cases htf : C.tf with
    | none => simp [htf] at hg
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at hg
      subst hg
      simp only
      split
      · exact fun s a s' e => by simp [raise] at e
      · exact body_bind fun t => body_bind fun a => rFrag_head C failed { (env.add a) with tid := t } _ _
  | .head f, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    intro s x s' e
    obtain ⟨_, s1, h1, e⟩ := bind_ok_inv e
    obtain ⟨o, s2, h2, e⟩ := bind_ok_inv e
    obtain ⟨_, s3, h4, e⟩ := bind_ok_inv e
    obtain ⟨rfl, rfl⟩ := pure_inv e
    have h3 := rFrag_head C f { env with inHead := true } _ _ _ _ _ h2
    refine ⟨fun t ht => h3.1 t ?_, fun _ hn => ?_⟩
    · unfold headOut at ht; split at ht <;> exact ht
    · have h1 : ((Except.ok () : Except Err Unit), s.emit (.head env.path)) = _ := h1
      cases h1
      obtain ⟨Δ, hΔ⟩ := grow_rFrag C { env with inHead := true } (q ++ [1]) 0 f (s.emit (.head env.path))
      rw [h2] at hΔ
      have hΔ : s2.trace = _ := hΔ
      obtain ⟨Δ', hΔ'⟩ := grow_endHead env.inHead o s2
      rw [h4] at hΔ'
      have hΔ' : s3.trace = _ := hΔ'
      exact absurd (hΔ' ▸ List.mem_append_left _ (hΔ ▸ List.mem_append_left _ (by simp [St.emit]))) (hn env.path)

theorem rFrag_head (C : Cfg) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat), Body env.inHead id (rFrag C env q i f)
  | .nil, env, q, i => by unfold rFrag; exact body_pure fun _ => .of_nil rfl rfl
  | .cons n rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact body_seq (rNode_head C n env _) (rFrag_head C rest env q (i + 1)) (grow_rFrag C _ _ _ _)
  | .const _ rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact body_bind fun _ => body_bind fun a => rFrag_head C rest (env.add a) q (i + 1)

theorem rBrs_head (C : Cfg) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat), Body env.inHead id (rBrs C env q j b)
  | .els f, env, q, j => by unfold rBrs; exact rFrag_head C f env _ _
  | .br _ f rest, env, q, j => by
    unfold rBrs; simp only [bind_eq, pure_eq]
    refine body_bind fun v => ?_
    split
    · exact rFrag_head C f env _ _
    · exact rBrs_head C rest env q (j + 1)

theorem rComp_head (C : Cfg) : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)), Body inHead Prod.fst (rComp C path src inHead props binds c)
  | .mk params script body css, path, src, inHead, props, binds => by
    rw [rComp_eq]
    intro s x s' e
    unfold withInst at e
    rcases hi : instBody C path inHead props binds params script body s.nInst
        ((s.enter css).emit (.inst (s.nInst :: path) css src)) with ⟨r, s2⟩
    rw [hi] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    suffices h : HeadOK inHead s2 x.1 from h.mono fun h => h
    unfold instBody at hi
    simp only [bind_eq, pure_eq] at hi
    obtain ⟨env1, s3, h1, hi⟩ := bind_ok_inv hi
    obtain ⟨env, s4, h2, hi⟩ := bind_ok_inv hi
    obtain ⟨o', s5, h3, hi⟩ := bind_ok_inv hi
    obtain ⟨fs', s6, h4, hi⟩ := bind_ok_inv hi
    obtain ⟨rfl, rfl⟩ := pure_inv hi
    have h4 : ((Except.ok _ : Except Err _), s5) = _ := h4
    cases h4
    have e1 := (rParams_env props binds params _ _ _ _ h1).2
    have e2 := (rScript_env C script _ _ _ _ h2).2
    have := body_settle (c := env.inHead) _ body _ (fun t => rFrag_head C body { env with tid := t } [] 0) _ _ _ _ h3
    rwa [show env.inHead = inHead from e2.trans e1] at this
end

/-- The style sheets of a render are those of the components that are instantiated, in the order of the
    instances (css.injected.server). -/
theorem content_styles (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    (content C o c w).2.styles = cssOf (content C o c w).2.trace := by
  have := (content_run count_closed C o c w).1
  simpa [St.init] using this

/-- **The `head` is empty** (ssr.output.head-empty). When no rendered instance has a `svelte:head` element,
    no component is compiled with `css: "injected"`, and no hydratable value is serialized, the `head` of
    the render result is the empty String: it has no element and no text. The conditions are about the
    instances that were rendered. -/
theorem head_empty (C : Cfg) (o : Opts) (c : Comp) (w : World) (r : Res) (h : (render C o c w).1 = .ok r)
    (h1 : ∀ p, .head p ∉ (content C o c w).2.trace) (h2 : ∀ p c' src, .inst p (some c') src ∉ (content C o c w).2.trace)
    (h3 : C.mode = .sync ∨ (content C o c w).2.hydr = []) : r.head = [] ∧ Key.get r .head = "" := by
  have hc : (completion C o c w).1 = .ok r := by
    rcases hc : (completion C o c w).1 with e | r'
    · rw [render_error_eq hc] at h; simp at h
    · rw [render_ok_eq hc] at h
      simp only at h
      split at h
      · simp at h
      · exact h
  have hst : (content C o c w).2.styles = [] := by
    rw [content_styles]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    cases e <;> first | rfl | skip
    rename_i p css src
    cases css with
    | none => rfl
    | some c' => exact absurd he (h2 p c' src)
  have hr : r.head = [] := by
    unfold completion at hc
    rcases hk : content C o c w with ⟨_ | out, s⟩
    · rw [hk] at hc; simp at hc
    · rw [hk] at hc hst h1 h3
      simp only at hc hst h1 h3
      have hs : serialize C s = .ok none := by
        unfold serialize
        rcases h3 with h3 | h3
        · simp [h3]
        · rw [h3, Hydratable.serialize_empty]; simp
      rw [hs] at hc
      simp only [Except.ok.injEq] at hc
      subst hc
      have ho : out.head = [] ∧ out.title = none := by
        unfold content at hk
        split at hk
        · rename_i out' _ s1 he
          simp only [Prod.mk.injEq, Except.ok.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact (rComp_head C c [] none false o.props [] _ _ _ he).2 rfl h1
        · simp at hk
      simp [headNodes, ho, hst, SvelteSSR.Head.dedupFirst]
  exact ⟨hr, by simp [Key.get, hr, serList]⟩

end SvelteSSR.Pkg18SsrHydration02
