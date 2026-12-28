/-
  Annex D.7 (SvelteSSR), work package 00-front-11: when a tree of the machine represents a component
  (sec-instantiatefragment, sec-instantiatecomponent).

  `Rep K t L env n`: the node `n` has the shape of the template node `t` at `L` in the scope `env`, and `K`
  says what is known about the last run of each effect: with `now S`, that it saw the sources `S`; with
  `before S`, that it saw some earlier sources. `inst_ok` proves that `mount` makes a tree that represents
  the component for the sources that it leaves.
-/
import SvelteSSR.Pkg00Front11Scope

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## Lists -/

/-- The elements of two lists are related one by one. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.imp {α β : Type} {R Q : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) :
    (∀ a ∈ as, ∀ b ∈ bs, R a b → Q a b) → All2 Q as bs := by
  induction h with
  | nil => exact fun _ => .nil
  | cons h _ ih =>
    exact fun hq => .cons (hq _ List.mem_cons_self _ List.mem_cons_self h)
      (ih fun a ha b hb => hq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem All2.flat {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ} {as : List α} {bs : List β}
    (h : All2 R as bs) (hf : ∀ a ∈ as, ∀ b ∈ bs, R a b → f a = g b) : as.flatMap f = bs.flatMap g := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, hf _ List.mem_cons_self _ List.mem_cons_self h,
      ih fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

theorem All2.mem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) {a : α}
    (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem nodup_eraseDups : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups]; simp
    · have := List.length_filter_le (fun b => !b == a) l; simp at h; omega

/-- The keys of an each block are distinct. -/
theorem keysOf_nodup (keyed : Bool) (v : Val) : (keysOf keyed v).Nodup := by
  cases keyed
  · exact List.nodup_range
  · exact nodup_eraseDups _ _ (Nat.le_refl _)

/-! ## What the last runs saw -/

/-- What is known about the effects of a tree: `e deps e v`: the last run of a template effect with the
    expression `e` had the dependencies `deps` and the value `v`; `f`: the last run of a `pre` effect; `g`:
    the effects that are not `pre` effects. -/
structure Seen where
  e : List Dep → CE → Val → Prop
  f : List Dep → List CAct → Prop
  g : ENode → Prop

/-- Every run saw the sources `S`. -/
def now (S : Store) (g : ENode → Prop) : Seen :=
  ⟨fun ds e v => ds = e.reads S ∧ v = e.eval S, fun ds fn => ds = fnReads S fn, g⟩

/-- Every run saw earlier sources than `S`, maybe not the same ones. -/
def before (S : Store) (g : ENode → Prop) : Seen :=
  ⟨fun ds e v => ∃ S0, Ext S0 S ∧ core ds = core (e.reads S0) ∧ v = e.eval S0,
    fun ds fn => ∃ S0, Ext S0 S ∧ core ds = core (fnReads S0 fn), g⟩

/-- Every run saw what a run would see now, for the sources `S`: the dependencies have the same cores, and the
    value is the current one. -/
def sett (S : Store) (g : ENode → Prop) : Seen :=
  ⟨fun ds e v => core ds = core (e.reads S) ∧ v = e.eval S, fun ds fn => core ds = core (fnReads S fn), g⟩

/-- The effect was created and has not run. -/
def Fresh (x : ENode) : Prop := x.ran = false ∧ x.mark = false ∧ x.deps = []

/-- What `K` says about effects whose sources have the property `P`, `K'` says too. -/
structure Moves (P : Src → Prop) (K K' : Seen) : Prop where
  e : ∀ ds e v, e.In P → K.e ds e v → K'.e ds e v
  f : ∀ ds fn, (∀ a ∈ fn, a.In P) → K.f ds fn → K'.f ds fn
  g : ∀ x, K.g x → K'.g x

theorem Moves.mono {P Q : Src → Prop} {K K' : Seen} (h : Moves P K K') (hq : ∀ s, Q s → P s) : Moves Q K K' :=
  ⟨fun ds e v he => h.e ds e v (he.mono hq), fun ds fn hf => h.f ds fn fun a ha => by
    have := hf a ha
    cases a with
    | log _ _ => exact CE.In.mono hq this
    | set _ _ => exact ⟨hq _ this.1, CE.In.mono hq this.2⟩
    | skip => trivial, h.g⟩

theorem now_same {P : Src → Prop} {S S' : Store} (h : Same P S S') {g g' : ENode → Prop} (hg : ∀ x, g x → g' x) :
    Moves P (now S g) (now S' g') where
  e _ _ _ he h' := by have := eval_same h he; exact ⟨h'.1.trans this.2.2, h'.2.trans this.1⟩
  f _ _ hf h' := h'.trans (logs_same h none hf).2
  g := hg

theorem now_before {P : Src → Prop} {S S' : Store} (h : Ext S S') {g g' : ENode → Prop} (hg : ∀ x, g x → g' x) :
    Moves P (now S g) (before S' g') where
  e _ _ _ _ h' := ⟨S, h, congrArg core h'.1, h'.2⟩
  f _ _ _ h' := ⟨S, h, congrArg core h'⟩
  g := hg

theorem now_sett {P : Src → Prop} (S : Store) {g g' : ENode → Prop} (hg : ∀ x, g x → g' x) :
    Moves P (now S g) (sett S g') where
  e _ _ _ _ h := ⟨congrArg core h.1, h.2⟩
  f _ _ _ h := congrArg core h
  g := hg

theorem sett_same {P : Src → Prop} {S S' : Store} (hs : Same P S S') {g g' : ENode → Prop} (hg : ∀ x, g x → g' x) :
    Moves P (sett S g) (sett S' g') where
  e _ _ _ hi h := by
    have := eval_same hs hi
    exact ⟨h.1.trans (congrArg core this.2.2), h.2.trans this.1⟩
  f _ _ hf h := h.trans (congrArg core (logs_same hs none hf).2)
  g := hg

theorem sett_before {P : Src → Prop} {S S' : Store} (h : Ext S S') {g g' : ENode → Prop} (hg : ∀ x, g x → g' x) :
    Moves P (sett S g) (before S' g') where
  e _ _ _ _ h' := ⟨S, h, h'⟩
  f _ _ _ h' := ⟨S, h, h'⟩
  g := hg

theorem before_ext {P : Src → Prop} {S S' : Store} (h : Ext S S') (g : ENode → Prop) :
    Moves P (before S g) (before S' g) where
  e _ _ _ _ := fun ⟨S0, h0, h'⟩ => ⟨S0, h0.trans h, h'⟩
  f _ _ _ := fun ⟨S0, h0, h'⟩ => ⟨S0, h0.trans h, h'⟩
  g _ := id

/-! ## Trees that represent a component -/

/-- An attribute of an element. -/
def RepA (K : Seen) (env : Env) (a : String × Exp) (n : ANode) : Prop :=
  n.name = a.1 ∧ n.e = a.2.close env ∧ K.e n.deps n.e n.v

/-- A `pre` effect of an instance: it has run. -/
def RepP (K : Seen) (x : Spec) (n : ENode) : Prop :=
  n.spec = x ∧ n.ran = true ∧ n.mark = false ∧ K.f n.deps x.fn

/-- Another effect of an instance. -/
def RepE (K : Seen) (x : Spec) (n : ENode) : Prop := n.spec = x ∧ K.g n

mutual
/-- The node represents the template node at `L` in the scope `env`. -/
def Rep (K : Seen) : Tm → Path → Env → Node → Prop
  | .text e, _, env, .text e' deps v => e.close env = e' ∧ ∃ w, K.e deps e' w ∧ v = w.text
  | .el tag as click kids, L, env, .el tag' as' click' kids' =>
    tag.name env = tag' ∧ click.map (·.map (Act.close env)) = click' ∧ All2 (RepA K env) as as' ∧ RepL K kids L 0 env kids'
  | .ifb c a b, L, env, .ifb _ _ L' env' e a' b' deps on kids =>
    (L = L' ∧ env = env' ∧ c.close env = e ∧ a = a' ∧ b = b') ∧ (∃ w, K.e deps e w ∧ on = w.truthy) ∧
      (on = true → RepL K a (L ++ [0]) 0 env kids) ∧ (on = false → RepL K b (L ++ [1]) 0 env kids)
  | .each keyed c body, L, env, .each _ _ L' env' keyed' e body' deps items =>
    (L = L' ∧ env = env' ∧ keyed = keyed' ∧ c.close env = e ∧ body = body') ∧
      ∃ w, K.e deps e w ∧
        All2 (fun k n => ∃ (m : Bool × List Str) (kids : List Node), n = .item m.1 m.2 k kids ∧
          RepL K body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]) kids) (keysOf keyed w) items
  | .comp props script body, L, env, .inst _ _ pres tpl lates =>
    All2 (RepP K) (scriptEffs true L 0 (propEnv env props) script) pres ∧
      RepL K body L 0 (scriptEnv L (propEnv env props) script) tpl ∧
      All2 (RepE K) (scriptEffs false L 0 (propEnv env props) script) lates
  | _, _, _, _ => False

/-- The nodes represent the fragment at `L` from position `i`. -/
def RepL (K : Seen) : List Tm → Path → Nat → Env → List Node → Prop
  | [], _, _, _, ns => ns = []
  | t :: ts, L, i, env, ns => ∃ x xs, ns = x :: xs ∧ Rep K t (L ++ [i]) env x ∧ RepL K ts L (i + 1) env xs
end

/-- The node is the item with key `k` of the each block at `L`. -/
def RepItem (K : Seen) (body : List Tm) (L : Path) (env : Env) (keyed : Bool) (e : CE) (k : Nat) (n : Node) : Prop :=
  ∃ (m : Bool × List Str) (kids : List Node), n = .item m.1 m.2 k kids ∧ RepL K body (L ++ [k]) 0 (env ++ [itemOf keyed e k]) kids

/-! ## Moving to other sources -/

theorem effs_in {P : Src → Prop} {L : Path} (pre : Bool) : ∀ {ss : List Stmt} {j : Nat} {env : Env},
    EnvIn (Decl L env.length) env → (∀ s, Up L s → P s) →
    ∀ x ∈ scriptEffs pre L j env ss, ∀ a ∈ x.fn, a.In P
  | [], _, _, _, _, x, hx => by simp [scriptEffs] at hx
  | s :: ss, j, env, h, hp, x, hx => by
    simp only [scriptEffs, List.mem_append] at hx
    rcases hx with hx | hx
    · cases s with
      | eff k l fn td =>
        simp only at hx
        split at hx
        · cases List.mem_singleton.mp hx
          exact close_acts_in (h.mono fun s hs => hp s (decl_up hs)) fn
        · cases hx
      | _ => simp at hx
    · exact effs_in pre (bind_in h s) hp x hx

theorem envIn_snoc {L : Path} {env : Env} (i : Nat) (h : EnvIn (Up L) env) : EnvIn (Out (L ++ [i])) env :=
  h.mono fun _ => up_out_snoc i

theorem envIn_item {L : Path} {env : Env} (h : EnvIn (Up L) env) (keyed : Bool) {e : CE} (he : e.In (Up L)) (k : Nat) :
    EnvIn (Up (L ++ [k])) (env ++ [itemOf keyed e k]) :=
  (h.append (itemOf_in keyed he k)).mono fun _ hs => (up_out_snoc k hs).1

mutual
theorem rep_moves {K K' : Seen} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node), EnvIn (Out L) env →
    Moves (Near L) K K' → Rep K t L env n → Rep K' t L env n
  | .text e, L, env, n, he, hm, h => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨rfl, w, h1, h2⟩ := h
    exact ⟨rfl, w, hm.e _ _ _ (close_in (he.mono fun _ hs => up_near hs.1) e) h1, h2⟩
  | .el tag as click kids, L, env, n, he, hm, h => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3.imp fun a _ b _ hab => ⟨hab.1, hab.2.1, ?_⟩, rep_movesL kids L 0 env _ (he.mono fun _ => out_up) hm h4⟩
    exact hm.e _ _ _ (hab.2.1 ▸ close_in (he.mono fun _ hs => up_near hs.1) a.2) hab.2.2
  | .ifb c a b, L, env, n, he, hm, h => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    have hn : ∀ i, Moves (Near (L ++ [i])) K K' := fun i =>
      hm.mono fun _ => near_of_below (List.prefix_append ..)
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, hm.e _ _ _ (close_in (he.mono fun _ hs => up_near hs.1) c) h1, h2⟩,
      fun ho => rep_movesL a _ 0 env _ (hu 0) (hn 0) (h3 ho), fun ho => rep_movesL b _ 0 env _ (hu 1) (hn 1) (h4 ho)⟩
  | .each keyed c body, L, env, n, he, hm, h => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, hm.e _ _ _ (close_in (he.mono fun _ hs => up_near hs.1) c) h1, ?_⟩
    refine h2.imp fun k _ x _ => ?_
    rintro ⟨m, kids, rfl, h3⟩
    exact ⟨m, kids, rfl, rep_movesL body _ 0 _ _
      (envIn_item (he.mono fun _ => out_up) keyed (close_in (he.mono fun _ => out_up) c) k)
      (hm.mono fun _ => near_of_below (List.prefix_append ..)) h3⟩
  | .comp props script body, L, env, n, he, hm, h => by
    cases n <;> simp only [Rep] at h ⊢
    have hp := propEnv_in he props
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1.imp fun x hx y _ hxy => ⟨hxy.1, hxy.2.1, hxy.2.2.1, hm.f _ _ ?_ hxy.2.2.2⟩,
      rep_movesL body L 0 _ _ (body_env hp script) hm h2, h3.imp fun x _ y _ hxy => ⟨hxy.1, hm.g _ hxy.2⟩⟩
    exact effs_in true (hp.mono fun _ => .inl) (fun _ => up_near) x hx

theorem rep_movesL {K K' : Seen} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node),
    EnvIn (Up L) env → Moves (Near L) K K' → RepL K ts L i env ns → RepL K' ts L i env ns
  | [], _, _, _, _, _, _, h => h
  | t :: ts, L, i, env, ns, he, hm, h => by
    simp only [RepL] at h ⊢
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    exact ⟨x, xs, rfl, rep_moves t _ env x (envIn_snoc i he) (hm.mono fun _ => near_of_below (List.prefix_append ..)) h1,
      rep_movesL ts L (i + 1) env xs he hm h2⟩
end

/-! ## The instances of a component -/

/-- What the scripts of instances do, one after the other. -/
def logOf (S : Store) (Is : List Instance) : List Ev := Is.flatMap fun I => scriptLog S I.L 0 I.env I.script

/-- The `$state` variables of an instance have the values of their initial expressions. -/
def InitOk (S : Store) (I : Instance) : Prop :=
  ∀ p ∈ scriptInits I.L I.env I.script, S.val p.1 = p.2.eval S

/-- The instance is in the content at `L`, and its props come from outside of it. -/
def Instance.At (L : Path) (I : Instance) : Prop := L <+: I.L ∧ EnvIn (Out I.L) I.env

mutual
theorem insts_at (S : Store) : ∀ (t : Tm) (L : Path) (env : Env), EnvIn (Out L) env → ∀ I ∈ insts S t L env, I.At L
  | .text _, _, _, _, I, h => by simp [insts] at h
  | .el _ _ _ kids, L, env, he, I, h => insts_atL S kids L 0 env (he.mono fun _ => out_up) I (by simpa [insts] using h)
  | .ifb c a b, L, env, he, I, h => by
    simp only [insts] at h
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    split at h
    · have := insts_atL S a _ 0 env (hu 0) I h; exact ⟨(List.prefix_append ..).trans this.1, this.2⟩
    · have := insts_atL S b _ 0 env (hu 1) I h; exact ⟨(List.prefix_append ..).trans this.1, this.2⟩
  | .each keyed c body, L, env, he, I, h => by
    simp only [insts, List.mem_flatMap] at h
    obtain ⟨k, _, h⟩ := h
    have he' : EnvIn (Up L) env := he.mono fun _ => out_up
    have := insts_atL S body _ 0 _ (envIn_item he' keyed (close_in he' c) k) I h
    exact ⟨(List.prefix_append ..).trans this.1, this.2⟩
  | .comp props script body, L, env, he, I, h => by
    simp only [insts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.prefix_refl _, propEnv_in he props⟩
    · exact insts_atL S body L 0 _ (body_env (propEnv_in he props) script) I h

theorem insts_atL (S : Store) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env), EnvIn (Up L) env →
    ∀ I ∈ instsL S ts L i env, I.At L
  | [], _, _, _, _, I, h => by simp [instsL] at h
  | t :: ts, L, i, env, he, I, h => by
    simp only [instsL, List.mem_append] at h
    rcases h with h | h
    · have := insts_at S t _ env (envIn_snoc i he) I h; exact ⟨(List.prefix_append ..).trans this.1, this.2⟩
    · exact insts_atL S ts L (i + 1) env he I h
end

mutual
theorem insts_same {S S' : Store} : ∀ (t : Tm) (L : Path) (env : Env), EnvIn (Out L) env → Same (Near L) S S' →
    insts S t L env = insts S' t L env
  | .text _, _, _, _, _ => rfl
  | .el _ _ _ kids, L, env, he, hs => by simpa [insts] using insts_sameL kids L 0 env (he.mono fun _ => out_up) hs
  | .ifb c a b, L, env, he, hs => by
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    have hn : ∀ i, Same (Near (L ++ [i])) S S' := fun i => hs.mono fun _ => near_of_below (List.prefix_append ..)
    simp only [insts, (eval_same hs (close_in (he.mono fun _ hs => up_near hs.1) c)).1,
      insts_sameL a _ 0 env (hu 0) (hn 0), insts_sameL b _ 0 env (hu 1) (hn 1)]
  | .each keyed c body, L, env, he, hs => by
    have he' : EnvIn (Up L) env := he.mono fun _ => out_up
    simp only [insts, (eval_same hs (close_in (he.mono fun _ hs => up_near hs.1) c)).1]
    congr 1; funext k
    exact insts_sameL body _ 0 _ (envIn_item he' keyed (close_in he' c) k)
      (hs.mono fun _ => near_of_below (List.prefix_append ..))
  | .comp props script body, L, env, he, hs => by
    simp only [insts, insts_sameL body L 0 _ (body_env (propEnv_in he props) script) hs]

theorem insts_sameL {S S' : Store} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env), EnvIn (Up L) env →
    Same (Near L) S S' → instsL S ts L i env = instsL S' ts L i env
  | [], _, _, _, _, _ => rfl
  | t :: ts, L, i, env, he, hs => by
    simp only [instsL, insts_same t _ env (envIn_snoc i he) (hs.mono fun _ => near_of_below (List.prefix_append ..)),
      insts_sameL ts L (i + 1) env he hs]
end

theorem scriptLog_same {P : Src → Prop} {S S' : Store} (hs : Same P S S') {L : Path} (hp : ∀ s, Up L s → P s) :
    ∀ {ss : List Stmt} {j : Nat} {env : Env}, EnvIn (Decl L env.length) env →
    scriptLog S L j env ss = scriptLog S' L j env ss
  | [], _, _, _ => rfl
  | s :: ss, j, env, he => by
    have ih := scriptLog_same hs hp (ss := ss) (j := j + 1) (bind_in he s)
    have he' : EnvIn P env := he.mono fun s hs => hp s (decl_up hs)
    simp only [scriptLog, ih]
    cases s with
    | log l e => simp only [(eval_same hs (close_in he' e)).1]
    | eff k l fn td =>
      cases k <;> simp only [(logs_same hs (some (L, j)) (close_acts_in he' fn)).1]
    | _ => rfl

theorem inits_in {L : Path} {P : Src → Prop} (hp : ∀ s, Up L s → P s) : ∀ {ss : List Stmt} {env : Env},
    EnvIn (Decl L env.length) env → ∀ p ∈ scriptInits L env ss, P p.1 ∧ p.2.In P
  | [], _, _, p, h => by simp [scriptInits] at h
  | s :: ss, env, he, p, h => by
    simp only [scriptInits, List.mem_append] at h
    rcases h with h | h
    · cases s with
      | state e =>
        cases List.mem_singleton.mp h
        exact ⟨hp _ (List.prefix_refl _), close_in (he.mono fun s hs => hp s (decl_up hs)) e⟩
      | _ => simp at h
    · exact inits_in hp (bind_in he s) p h

/-- What instances do, and their first values, do not depend on sources elsewhere. -/
theorem logOf_same {S S' : Store} {L : Path} (hs : Same (Near L) S S') {Is : List Instance} (h : ∀ I ∈ Is, I.At L) :
    logOf S Is = logOf S' Is ∧ ((∀ I ∈ Is, InitOk S I) → ∀ I ∈ Is, InitOk S' I) := by
  have hp : ∀ I ∈ Is, ∀ s, Up I.L s → Near L s := fun I hI s hs' => near_of_below (h I hI).1 (.inl hs')
  constructor
  · unfold logOf
    induction Is with
    | nil => rfl
    | cons I Is ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
        fun J hJ => hp J (List.mem_cons_of_mem _ hJ),
        scriptLog_same hs (hp I List.mem_cons_self) ((h I List.mem_cons_self).2.mono fun _ => .inl)]
  · intro hi I hI p hp'
    have := inits_in (P := Near L) (hp I hI) ((h I hI).2.mono fun _ => .inl) p hp'
    rw [← (hs _ this.1).1, ← (eval_same hs this.2).1]
    exact hi I hI p hp'

/-! ## The creation of content -/

/-- What the creation of the content at `L` gives: only sources of its instances change; what happens is what the scripts
    of its instances do, in document order, for the values that they leave. -/
structure MadeOk (L : Path) (Is : Store → List Instance) (R : Store → Prop) (S : Store) (S' : Store) (evs : List Ev) :
    Prop where
  within : Within L S S'
  rep : R S'
  evs : evs = logOf S' (Is S')
  init : ∀ I ∈ Is S', InitOk S' I
  frame : Same (fun s => ∀ I ∈ Is S', s.1 ≠ I.L) S S'

/-- `forKeys` when `f` works on the part of the content at `L` with the number of the key. -/
theorem forKeys_ok {α : Type} (L : Path) (f : Nat → Store → Made α) (R : Store → Nat → α → Prop)
    (E : Store → Nat → List Ev) (F : Store → Nat → Src → Prop)
    (hs : ∀ k a S S', Same (Near (L ++ [k])) S S' → E S k = E S' k ∧ (R S k a → R S' k a))
    (hF : ∀ k S S', Same (Near (L ++ [k])) S S' → ∀ s, F S' k s → F S k s) :
    ∀ (ks : List Nat), ks.Nodup → ∀ S : Store,
      (∀ k ∈ ks, ∀ S', Ext S S' → Within (L ++ [k]) S' (f k S').1 ∧ R (f k S').1 k (f k S').2.2 ∧
        (f k S').2.1 = E (f k S').1 k ∧ Same (F (f k S').1 k) S' (f k S').1) →
      Parts L (· ∈ ks) S (forKeys f ks S).1 ∧ All2 (R (forKeys f ks S).1) ks (forKeys f ks S).2.2 ∧
        (forKeys f ks S).2.1 = ks.flatMap (E (forKeys f ks S).1) ∧
        Same (fun s => ∀ k ∈ ks, F (forKeys f ks S).1 k s) S (forKeys f ks S).1
  | [], _, S, _ => ⟨.refl _ _ _, .nil, rfl, .refl _ _⟩
  | k :: ks, hn, S, hf => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1, h2, h3, h4⟩ := hf k List.mem_cons_self S (.refl S)
    obtain ⟨g1, g2, g3, g4⟩ := forKeys_ok L f R E F hs hF ks hn (f k S).1
      fun k' hk' S' he => hf k' (List.mem_cons_of_mem _ hk') S' (h1.1.trans he)
    have hsame := hs k (f k S).2.2 _ _ (g1.near hk)
    refine ⟨(h1.parts.mono ?_).trans (g1.mono fun _ => List.mem_cons_of_mem _), .cons (hsame.2 h2) g2, ?_, ?_⟩
    · rintro _ rfl; exact List.mem_cons_self
    · simp only [forKeys, List.flatMap_cons] at g3 ⊢
      rw [← g3, h3, hsame.1]
    · refine .trans (b := (f k S).1) ?_ (g4.mono fun s h k' hk' => h k' (List.mem_cons_of_mem _ hk'))
      exact h4.mono fun s h => hF k _ _ (g1.near hk) s (h k List.mem_cons_self)

mutual
/-- **`mount` of a template node** (sec-instantiatefragment, component.instance.order): the tree represents
    the node for the sources that are left, no effect other than the `pre` effects has run, and what happened is
    what the scripts of the instances do, each instance before those in its template. -/
theorem inst_ok : ∀ (t : Tm) (L : Path) (env : Env) (S : Store), EnvIn (Out L) env →
    MadeOk L (fun S' => insts S' t L env) (fun S' => Rep (now S' Fresh) t L env (inst t L env S).2.2) S
      (inst t L env S).1 (inst t L env S).2.1
  | .text e, L, env, S, he => ⟨.refl _ _, ⟨rfl, _, ⟨rfl, rfl⟩, rfl⟩, rfl, by simp [insts], .refl _ _⟩
  | .el tag as click kids, L, env, S, he => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL kids L 0 env S (he.mono fun _ => out_up)
    refine ⟨h1.within, ?_, by simpa [inst, insts] using h3, by simpa [inst, insts] using h4,
      by simpa [inst, insts] using h5⟩
    simp only [inst, Rep, true_and]
    refine ⟨?_, h2⟩
    have hs := h1.up
    clear h1 h2 h3 h4 h5
    induction as with
    | nil => exact .nil
    | cons a as ih =>
      refine .cons ⟨rfl, rfl, ?_⟩ ih
      have := eval_same hs (close_in (he.mono fun _ => out_up) a.2)
      exact ⟨this.2.2, this.1⟩
  | .ifb c a b, L, env, S, he => by
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    have hc := close_in (he.mono fun _ => out_not) c
    by_cases ht : ((c.close env).eval S).truthy = true
    · obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL a (L ++ [0]) 0 env S (hu 0)
      have h1 := h1.within.snoc
      have he := eval_same h1.2 hc
      simp only [inst, ht, ite_true] at h2 h3 h4 h5 ⊢
      refine ⟨h1, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨_, ⟨he.2.2, rfl⟩, ?_⟩, fun _ => h2, by simp⟩, ?_, ?_, ?_⟩
      · rw [← he.1, ht]
      · simpa only [insts, ← he.1, ht, ite_true] using h3
      · simpa only [insts, ← he.1, ht, ite_true] using h4
      · simpa only [insts, ← he.1, ht, ite_true] using h5
    · obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL b (L ++ [1]) 0 env S (hu 1)
      have h1 := h1.within.snoc
      have he := eval_same h1.2 hc
      have ht : ((c.close env).eval S).truthy = false := by simpa using ht
      simp only [inst, ht, Bool.false_eq_true, ite_false] at h2 h3 h4 h5 ⊢
      refine ⟨h1, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨_, ⟨he.2.2, rfl⟩, ?_⟩, by simp, fun _ => h2⟩, ?_, ?_, ?_⟩
      · rw [← he.1, ht]
      · simpa only [insts, ← he.1, ht, Bool.false_eq_true, ite_false] using h3
      · simpa only [insts, ← he.1, ht, Bool.false_eq_true, ite_false] using h4
      · simpa only [insts, ← he.1, ht, Bool.false_eq_true, ite_false] using h5
  | .each keyed c body, L, env, S, he => by
    have he' : EnvIn (Up L) env := he.mono fun _ => out_up
    have hn : ∀ k, EnvIn (Up (L ++ [k])) (env ++ [itemOf keyed (c.close env) k]) :=
      fun k => envIn_item he' keyed (close_in he' c) k
    have := forKeys_ok L (instItem keyed (c.close env) body L env)
      (fun S' k n => RepItem (now S' Fresh) body L env keyed (c.close env) k n ∧
        ∀ I ∈ instsL S' body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]), InitOk S' I)
      (fun S' k => logOf S' (instsL S' body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k])))
      (fun S' k s => ∀ I ∈ instsL S' body (L ++ [k]) 0 (env ++ [itemOf keyed (c.close env) k]), s.1 ≠ I.L)
      (fun k n S1 S2 hs => by
        have hl := logOf_same hs (insts_atL S1 body _ 0 _ (hn k))
        rw [← insts_sameL body _ 0 _ (hn k) hs]
        refine ⟨hl.1, fun ⟨⟨m, kids, e, h⟩, hi⟩ => ⟨⟨m, kids, e, ?_⟩, hl.2 hi⟩⟩
        exact rep_movesL body _ 0 _ _ (hn k) (now_same hs fun _ => id) h)
      (fun k S1 S2 hs s h => by rwa [insts_sameL body _ 0 _ (hn k) hs])
      (keysOf keyed ((c.close env).eval S)) (keysOf_nodup _ _) S
      (fun k _ S' _ => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL body (L ++ [k]) 0 _ S' (hn k)
        exact ⟨h1.within, ⟨⟨(true, []), _, rfl, h2⟩, h4⟩, h3, h5⟩)
    obtain ⟨h1, h2, h3, h5⟩ := this
    have hv := eval_same h1.up (close_in he' c)
    have hv' : (c.close env).eval (inst (.each keyed c body) L env S).1 = (c.close env).eval S := hv.1.symm
    refine ⟨h1.within, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, _, ⟨hv.2.2, rfl⟩, ?_⟩
      rw [hv']
      exact h2.imp fun _ _ _ _ h => h.1
    · refine h3.trans ?_
      simp only [insts, logOf, List.flatMap_assoc]
      rw [hv']
      rfl
    · intro I hI
      simp only [insts, List.mem_flatMap] at hI
      obtain ⟨k, hk, hI⟩ := hI
      rw [hv'] at hk
      obtain ⟨_, _, hr⟩ := h2.mem hk
      exact hr.2 I hI
    · refine h5.mono fun s hs k hk I hI => hs I ?_
      simp only [insts, List.mem_flatMap]
      exact ⟨k, by rw [hv']; exact hk, hI⟩
  | .comp props script body, L, env, S, he => by
    have hp := propEnv_in he props
    have hd : EnvIn (Decl L (propEnv env props).length) (propEnv env props) := hp.mono fun _ => .inl
    obtain ⟨s1, s2, s3, s4, s5⟩ := runScript_ok L script 0 (propEnv env props) S hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL body L 0 (scriptEnv L (propEnv env props) script)
      (runScript L 0 (propEnv env props) script S).S (body_env hp script)
    have hu := h1.up
    simp only [inst]
    refine ⟨s1.within.trans h1.within, ⟨?_, h2, ?_⟩, ?_, ?_, ?_⟩
    · rw [s3]
      have : ∀ xs : List Spec, (∀ x ∈ xs, ∀ a ∈ x.fn, a.In (Up L)) →
          All2 (RepP (now (instL body L 0 (scriptEnv L (propEnv env props) script)
            (runScript L 0 (propEnv env props) script S).S).1 Fresh)) xs (xs.map fun x => ⟨x, true, false, fnReads (runScript L 0 (propEnv env props) script S).S x.fn⟩) := by
        intro xs
        induction xs with
        | nil => exact fun _ => .nil
        | cons x xs ih =>
          intro hx
          exact .cons ⟨rfl, rfl, rfl, (logs_same hu none (hx x List.mem_cons_self)).2⟩
            (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
      exact this _ (effs_in true hd fun _ => id)
    · rw [s4]
      have : ∀ xs : List Spec, All2 (RepE (now (instL body L 0 (scriptEnv L (propEnv env props) script)
            (runScript L 0 (propEnv env props) script S).S).1 Fresh)) xs (xs.map fun x => ⟨x, false, false, []⟩) := by
        intro xs
        induction xs with
        | nil => exact .nil
        | cons x xs ih => exact .cons ⟨rfl, rfl, rfl, rfl⟩ ih
      exact this _
    · simp only [insts, logOf, List.flatMap_cons]
      rw [s2, h3, scriptLog_same hu (fun _ => id) hd]; rfl
    · intro I hI
      simp only [insts, List.mem_cons] at hI
      rcases hI with rfl | hI
      · intro p hp'
        have := inits_in (P := Up L) (fun _ => id) hd p hp'
        rw [← (hu _ this.1).1, ← (eval_same hu this.2).1]
        exact s5 p hp'
      · exact h4 I hI
    · simp only [insts]
      refine .trans (b := (runScript L 0 (propEnv env props) script S).S) (fun s hs => s1.2 s fun h => ?_)
        (h5.mono fun s hs I hI => hs I (List.mem_cons_of_mem _ hI))
      exact hs _ List.mem_cons_self h.1

/-- `inst_ok` for a fragment. -/
theorem inst_okL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Store), EnvIn (Up L) env →
    Parts L (i ≤ ·) S (instL ts L i env S).1 ∧
      RepL (now (instL ts L i env S).1 Fresh) ts L i env (instL ts L i env S).2.2 ∧
      (instL ts L i env S).2.1 = logOf (instL ts L i env S).1 (instsL (instL ts L i env S).1 ts L i env) ∧
      (∀ I ∈ instsL (instL ts L i env S).1 ts L i env, InitOk (instL ts L i env S).1 I) ∧
      Same (fun s => ∀ I ∈ instsL (instL ts L i env S).1 ts L i env, s.1 ≠ I.L) S (instL ts L i env S).1
  | [], L, i, env, S, _ => ⟨.refl _ _ _, rfl, rfl, by simp [instsL], .refl _ _⟩
  | t :: ts, L, i, env, S, he => by
    have ho := envIn_snoc i he
    obtain ⟨h1, h2, h3, h4, h5⟩ := inst_ok t (L ++ [i]) env S ho
    obtain ⟨g1, g2, g3, g4, g5⟩ := inst_okL ts L (i + 1) env (inst t (L ++ [i]) env S).1 he
    have hs := g1.near (i := i) (by omega)
    have hl := logOf_same hs (insts_at (inst t (L ++ [i]) env S).1 t _ env ho)
    have hi := insts_same t _ env ho hs
    simp only [instL]
    refine ⟨(h1.parts.mono ?_).trans (g1.mono fun _ h => Nat.le_of_succ_le h),
      ⟨_, _, rfl, rep_moves t _ env _ ho (now_same hs fun _ => id) h2, g2⟩, ?_, ?_, ?_⟩
    · rintro _ rfl; exact Nat.le_refl _
    · have ha : ∀ S' (A B : List Instance), logOf S' (A ++ B) = logOf S' A ++ logOf S' B :=
        fun _ _ _ => List.flatMap_append
      rw [instsL, ha, ← g3, h3, ← hi, hl.1]
    · intro I hI
      simp only [instsL, List.mem_append, ← hi] at hI
      rcases hI with hI | hI
      · exact hl.2 h4 I hI
      · exact g4 I hI
    · simp only [instsL, List.mem_append, ← hi]
      exact (h5.mono fun s hs I hI => hs I (.inl hI)).trans (g5.mono fun s hs I hI => hs I (.inr hI))
end

end SvelteSSR.Pkg00Front11
