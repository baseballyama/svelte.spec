/-
  Annex D.7 (SvelteSSR), work package 00-front-27: every handler of the machine is one of the source of the joined language, and a
  dispatch does what these mean (conformance.runtime.client).

  The first part is `app_hand` to `stations_from` of package 00-front-25 for any property `P` of the functions of a program.
-/
import SvelteSSR.Pkg00Front27Source

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Evt sub HA encL El Key Station Fields StY stations fieldsOf passiveTypes Part ordered leafN leafL numbered rowsL' rowsI
  inTarget globals globals_ok globalAt)
open SvelteSSR.Pkg00Front26 (W WOk Halt Rho Cx er vl low lowL lowFn lowHnds withB withT)

set_option autoImplicit false

/-! ## The functions of a program on the machine -/

/-- A function of the machine that comes from one of the program with the property `P`. -/
def SrcOf (P : List Act → Prop) (g : List CAct) : Prop := ∃ env fn, P fn ∧ g = fn.map (Act.close env)

/-- All handlers have the property. -/
def FromH (P : List Act → Prop) (hs : List (Hnd (List Act))) : Prop := ∀ h ∈ hs, P h.fn

variable {P : List Act → Prop}

mutual
/-- `FromH` for all elements of a template node. -/
def handN (P : List Act → Prop) : Sx → Prop
  | .el _ _ click _ kids => FromH P click ∧ handL P kids
  | .dyn _ _ _ click _ kids => FromH P click ∧ handL P kids
  | .ifb _ a b => handL P a ∧ handL P b
  | .each _ _ b | .key _ b | .const _ b | .boundary b | .comp _ _ b => handL P b
  | .snippet _ a b | .srec _ a b => handL P a ∧ handL P b
  | .text _ | .html .. | .render .. => True

/-- `handN` of each node. -/
def handL (P : List Act → Prop) : List Sx → Prop
  | [] => True
  | t :: ts => handN P t ∧ handL P ts
end

theorem handL_mem : ∀ ts : List Sx, handL P ts ↔ ∀ t ∈ ts, handN P t
  | [] => by simp [handL]
  | t :: ts => by simp [handL, handL_mem ts]

theorem handL_append (a b : List Sx) : handL P (a ++ b) ↔ handL P a ∧ handL P b := by
  simp only [handL_mem, List.mem_append, or_imp, forall_and]

mutual
theorem frontN_hand : ∀ t : Sx, handN P t → handN P (frontN t)
  | .snippet _ _ rest, h | .srec _ _ rest, h => ⟨h.1, front_hand rest h.2⟩
  | .const _ rest, h => by simp only [frontN, handN] at h ⊢; exact front_hand rest h
  | .text _, h | .html .., h | .el .., h | .dyn .., h | .ifb .., h | .each .., h | .key .., h | .render .., h | .boundary _, h | .comp .., h => h

theorem front_hand : ∀ ts : List Sx, handL P ts → handL P (front ts)
  | [], h => h
  | [t], h => ⟨frontN_hand t h.1, trivial⟩
  | t :: u :: ts, h => by
    simp only [front]
    rw [handL_mem] at h ⊢
    exact fun x hx => h x ((sorted_ok _).1.subset hx)
end

mutual
theorem hoistN_hand : ∀ t : Sx, handN P t → handN P (hoistN t)
  | .el _ _ _ _ kids, h | .dyn _ _ _ _ _ kids, h => ⟨h.1, hoistL_hand kids h.2⟩
  | .ifb _ a b, h | .snippet _ a b, h | .srec _ a b, h => ⟨hoistL_hand a h.1, hoistL_hand b h.2⟩
  | .each _ _ b, h | .key _ b, h | .const _ b, h | .boundary b, h => by simp only [hoistN, handN] at h ⊢; exact hoistL_hand b h
  | .comp _ _ b, h => by simp only [hoistN, handN] at h ⊢; exact front_hand _ (hoistL_hand b h)
  | .text _, h | .html .., h | .render .., h => h

theorem hoistL_hand : ∀ ts : List Sx, handL P ts → handL P (hoistL ts)
  | [], h => h
  | t :: ts, h => ⟨hoistN_hand t h.1, hoistL_hand ts h.2⟩
end

mutual
theorem placeN_hand : ∀ (t : Sx) (c : Spot), handN P t → handN P (placeN c t)
  | .el _ _ _ _ kids, c, h => by simp only [placeN]; split <;> exact ⟨h.1, placeL_hand kids _ h.2⟩
  | .dyn _ _ _ _ _ kids, c, h => ⟨h.1, placeL_hand kids _ h.2⟩
  | .ifb _ a b, c, h | .snippet _ a b, c, h | .srec _ a b, c, h => ⟨placeL_hand a _ h.1, placeL_hand b _ h.2⟩
  | .each _ _ b, c, h | .key _ b, c, h | .const _ b, c, h | .boundary b, c, h | .comp _ _ b, c, h => by
    simp only [placeN, handN] at h ⊢; exact placeL_hand b _ h
  | .text _, _, h | .html .., _, h | .render .., _, h => h

theorem placeL_hand : ∀ (ts : List Sx) (c : Spot), handL P ts → handL P (placeL c ts)
  | [], _, h => h
  | t :: ts, c, h => ⟨placeN_hand t c h.1, placeL_hand ts c h.2⟩
end

mutual
/-- `FromH` for all elements of a template node of the machine. -/
def handT (P : List Act → Prop) : Tm → Prop
  | .text _ => True
  | .el _ _ click kids => FromH P click ∧ handTs P kids
  | .ifb _ a b => handTs P a ∧ handTs P b
  | .each _ _ b | .comp _ _ b => handTs P b

/-- `handT` of each node. -/
def handTs (P : List Act → Prop) : List Tm → Prop
  | [] => True
  | t :: ts => handT P t ∧ handTs P ts
end

/-- `handT` for all snippets of a scope. -/
def SnH (P : List Act → Prop) (sn : List (List Exp → Tm)) : Prop := ∀ f ∈ sn, ∀ args, handT P (f args)

theorem SnH.snoc {sn : List (List Exp → Tm)} (h : SnH P sn) {f : List Exp → Tm} (hf : ∀ args, handT P (f args)) : SnH P (sn ++ [f]) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · rw [List.mem_singleton.mp hg]; exact hf

mutual
theorem tm_hand (fuel : Nat) : ∀ (t : Sx) (m : Nat) (sn : List (List Exp → Tm)), handN P t → SnH P sn → handT P (t.lower fuel m sn)
  | .text _, _, _, _, _ | .html .., _, _, _, _ => trivial
  | .el _ _ _ _ kids, m, sn, h, hs => by
    simp only [Sx.lower]
    split
    · exact ⟨h.1, tm_handL fuel kids m sn h.2 hs⟩
    · exact ⟨⟨h.1, tm_handL fuel kids m sn h.2 hs⟩, trivial⟩
  | .dyn _ _ _ _ _ kids, m, sn, h, hs => ⟨trivial, ⟨h.1, tm_handL fuel kids _ sn h.2 hs⟩, trivial⟩
  | .ifb _ a b, m, sn, h, hs => ⟨tm_handL fuel a m sn h.1 hs, tm_handL fuel b m sn h.2 hs⟩
  | .each _ _ b, m, sn, h, hs | .key _ b, m, sn, h, hs | .const _ b, m, sn, h, hs | .boundary b, m, sn, h, hs | .comp _ _ b, m, sn, h, hs => by
    simp only [Sx.lower, handT, handN] at h ⊢; exact tm_handL fuel b _ sn h hs
  | .snippet n a b, m, sn, h, hs => by
    simp only [Sx.lower, handT]
    exact tm_handL fuel b m _ h.2 (hs.snoc fun args => by simp only [handT]; exact tm_handL fuel a _ sn h.1 hs)
  | .srec n a b, m, sn, h, hs => by
    simp only [Sx.lower, handT]
    refine tm_handL fuel b m _ h.2 (hs.snoc ?_)
    have : ∀ k args, handT P (iter (fun _ => Tm.comp (pass m) [deepStmt] [])
        (fun g (args : List Exp) => Tm.comp (pass m ++ argsOf n args) [] (lowerL fuel (m + n) (sn ++ [g]) a)) k args) := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ k ih => intro args; simp only [iter, handT]; exact tm_handL fuel a _ _ h.1 (hs.snoc ih)
    exact this fuel
  | .render i args, m, sn, _, hs => by
    simp only [Sx.lower]
    split
    · rename_i f hf; exact hs f (List.mem_of_getElem? hf) args
    · trivial

theorem tm_handL (fuel : Nat) : ∀ (ts : List Sx) (m : Nat) (sn : List (List Exp → Tm)), handL P ts → SnH P sn → handTs P (lowerL fuel m sn ts)
  | [], _, _, _, _ => trivial
  | t :: ts, m, sn, h, hs => ⟨tm_hand fuel t m sn h.1 hs, tm_handL fuel ts m sn h.2 hs⟩
end

/-- The functions are functions of the source. -/
def FromC (P : List Act → Prop) (hs : List (Hnd (List CAct))) : Prop := ∀ h ∈ hs, SrcOf P h.fn

mutual
/-- `FromC` for all elements of a tree. -/
def handNd (P : List Act → Prop) : Nd → Prop
  | .text _ => True
  | .el _ _ click kids => FromC P click ∧ handNds P kids
  | .blk _ _ _ _ _ _ items => handNds P items
  | .item _ _ _ _ kids => handNds P kids
  | .inst _ _ _ tpl _ => handNds P tpl

/-- `handNd` of each node. -/
def handNds (P : List Act → Prop) : List Nd → Prop
  | [] => True
  | n :: ns => handNd P n ∧ handNds P ns
end

theorem close_from {env : Env} {hs : List (Hnd (List Act))} (h : FromH P hs) : FromC P (closeOn env hs) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨env, y.fn, h y hy, rfl⟩

theorem items_hand {G : Nat → List Nd → Prop} (hG : ∀ k kids, G k kids → handNds P kids) : ∀ items : List Nd,
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → handNds P items
  | [], _ => trivial
  | n :: ns, h => by
    obtain ⟨k, born, s, h0, kids, rfl, g⟩ := h n List.mem_cons_self
    exact ⟨hG k kids g, items_hand hG ns fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

mutual
theorem good_hand {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), handT P t → Good u S t L env n → handNd P n
  | .text _, _, _, n, _, h => by obtain ⟨r, rfl, _⟩ := h; trivial
  | .el _ _ _ kids, L, env, n, ht, h => by
    obtain ⟨rs, ns, rfl, _, h2⟩ := h
    exact ⟨close_from ht.1, good_handL kids L 0 env ns ht.2 h2⟩
  | .ifb c a b, L, env, n, ht, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine items_hand (fun k kids hk => ?_) items h.each
    by_cases h0 : k = 0
    · simp only [h0, ite_true] at hk; exact good_handL a _ 0 env kids ht.1 hk
    · simp only [h0, ite_false] at hk; exact good_handL b _ 0 env kids ht.2 hk
  | .each _ _ body, L, env, n, ht, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [handT] at ht
    exact items_hand (fun k kids hk => good_handL body _ 0 _ kids ht hk) items h.each
  | .comp _ _ body, L, env, n, ht, h => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h5⟩ := h
    simp only [handT] at ht
    exact good_handL body L 0 _ ns ht h5

theorem good_handL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), handTs P ts → GoodL u S ts L i env ns →
    handNds P ns
  | [], _, _, _, ns, _, h => by subst h; trivial
  | t :: ts, L, i, env, ns, ht, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨good_hand t _ env n ht.1 h1, good_handL ts L (i + 1) env ns' ht.2 h2⟩
end

/-- `FromC` for the elements of a list. -/
def FromE (P : List Act → Prop) (up : List El) : Prop := ∀ x ∈ up, FromC P x.hs

theorem FromE.cons {x : El} {up : List El} (h : FromC P x.hs) (hu : FromE P up) : FromE P (x :: up) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hu y hy

mutual
theorem leafN_hand (k : Key) : ∀ (n : DNode Unit) (up : List El), FromE P up → ∀ r ∈ leafN k up n, FromE P r
  | .element ns n as _ cs, up, hu, r, hr => by
    have h' : FromE P (⟨⟨ns, String.ofList n⟩, as, [], k, []⟩ :: up) := FromE.cons (fun x (h : x ∈ []) => by cases h) hu
    simp only [leafN, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h'
    · exact leafL_hand k cs _ h' r hr
  | .text _, _, _, _, hr | .comment _, _, _, _, hr | .raw _, _, _, _, hr => by cases hr

theorem leafL_hand (k : Key) : ∀ (ns : List (DNode Unit)) (up : List El), FromE P up → ∀ r ∈ leafL k up ns, FromE P r
  | [], _, _, _, hr => by cases hr
  | n :: ns, up, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact leafN_hand k n up hu r hr
    · exact leafL_hand k ns up hu r hr
end

theorem numbered_hand {rows : List (List El)} (h : ∀ r ∈ rows, FromE P r) : ∀ r ∈ numbered rows, FromE P r := by
  intro r hr
  obtain ⟨⟨r0, i⟩, h0, rfl⟩ := List.mem_map.mp hr
  have := h r0 (List.fst_mem_of_mem_zipIdx h0)
  cases r0 with
  | nil => exact this
  | cons x up => exact FromE.cons (this x List.mem_cons_self) fun y hy => this y (List.mem_cons_of_mem _ hy)

mutual
theorem rows_hand : ∀ (n : Nd) (L : Path) (b : Nat) (up : List El), handNd P n → FromE P up → ∀ r ∈ Pkg00Front25.Nd.rows L b up n, FromE P r
  | .text _, L, b, up, _, hu => numbered_hand (leafL_hand _ _ up hu)
  | .el tag _ click kids, L, b, up, h, hu => by
    intro r hr
    simp only [Pkg00Front25.Nd.rows, List.mem_cons] at hr
    have h' := fun k d a => FromE.cons (x := ⟨tag, a, click, k, d⟩) h.1 hu
    rcases hr with rfl | hr
    · exact h' _ _ _
    · exact rows_handL kids L 0 b _ h.2 (h' _ _ _) r hr
  | .blk _ _ _ _ _ _ items, L, b, up, h, hu => rows_handI items L b up h hu
  | .item _ born s _ kids, L, b, up, h, hu => by
    intro r hr
    simp only [Pkg00Front25.Nd.rows] at hr
    split at hr
    · exact rows_handL kids L 0 born up h hu r hr
    · cases hr
  | .inst _ born _ tpl _, L, b, up, h, hu => rows_handL tpl L 0 born up h hu

theorem rows_handL : ∀ (ns : List Nd) (L : Path) (i b : Nat) (up : List El), handNds P ns → FromE P up → ∀ r ∈ rowsL' L i b up ns, FromE P r
  | [], _, _, _, _, _, _, _, hr => by cases hr
  | n :: ns, L, i, b, up, h, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact rows_hand n _ b up h.1 hu r hr
    · exact rows_handL ns L (i + 1) b up h.2 hu r hr

theorem rows_handI : ∀ (ns : List Nd) (L : Path) (b : Nat) (up : List El), handNds P ns → FromE P up → ∀ r ∈ rowsI L b up ns, FromE P r
  | [], _, _, _, _, _, _, hr => by cases hr
  | n :: ns, L, b, up, h, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact rows_hand n _ b up h.1 hu r hr
    · exact rows_handI ns L b up h.2 hu r hr
end

theorem fns_from {x : El} (h : FromC P x.hs) (type : String) (cap deleg : Bool) : ∀ g ∈ x.fns type cap deleg, SrcOf P g := by
  intro g hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  exact h y (List.mem_filter.mp hy).1

/-- The functions of all stations of an event are functions of the source. -/
theorem stations_from {rows : List (List El)} (h : ∀ r ∈ rows, FromE P r) (e : Event) : ∀ st ∈ stations e rows, ∀ g ∈ st.fns, SrcOf P g := by
  have hg : ∀ (cap : Bool) (n : String), ∀ g ∈ (globalAt rows e.type cap n).fns, SrcOf P g := by
    intro cap n g hg
    obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
    have hx := (globals_ok n rows).1.mem_iff.mp hx
    obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
    refine fns_from ?_ _ _ _ g hg
    cases r with
    | nil => cases he
    | cons y up =>
      simp only at he
      split at he
      · cases he; exact h _ hr _ List.mem_cons_self
      · cases he
  have hm : ∀ (cap : Bool) (l : List String), ∀ st ∈ l.map (globalAt rows e.type cap), ∀ g ∈ st.fns, SrcOf P g := by
    intro cap l st hst
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hst
    exact hg cap n
  unfold stations
  simp only
  split
  · split
    · rename_i i _ x up hx
      have hr : FromE P (x :: up) := h _ (List.mem_filter.mp (List.mem_of_getElem? hx)).1
      have hl : ∀ (cap deleg : Bool) (l : List El), (∀ y ∈ l, y ∈ x :: up) →
          ∀ st ∈ l.map (fun y => (⟨y.name.name, some y.key, deleg, y.fns e.type cap deleg⟩ : Station)), ∀ g ∈ st.fns, SrcOf P g := by
        intro cap deleg l hl st hst
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hst
        exact fns_from (hr y (hl y hy)) _ _ _
      intro st hst
      rcases List.mem_append.mp hst with hst | hst
      · rcases List.mem_append.mp hst with hst | hst
        · exact hm _ _ st hst
        · exact hl _ _ _ (fun y hy => List.mem_reverse.mp hy) st hst
      · split at hst
        · rcases List.mem_append.mp hst with hst | hst
          · rcases List.mem_append.mp hst with hst | hst
            · exact hl _ _ _ (fun y hy => hy) st hst
            · refine hl _ _ (x :: up.filter fun y => !y.disabled) (fun y hy => ?_) st hst
              rcases List.mem_cons.mp hy with rfl | hy
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_filter.mp hy).1
          · exact hm _ _ st hst
        · exact hl _ _ [x] (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self) st hst
    · intro st hst; cases hst
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact hm _ _ st hst
    · exact hm _ _ st hst
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact hm _ _ st hst
    · exact hm _ _ st hst
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact hg _ _
    · exact hg _ _

/-! ## The functions of the source -/

/-- A function of the source: the scope of its place, how its variables are translated, and its statements. -/
structure FnZ where
  env : Env
  r : Rho
  hs : List HA

/-- Its statements on the machine. -/
def FnZ.mach (f : FnZ) : List CAct := (lowFn f.r (encL f.hs)).map (Act.close f.env)

/-- A function as the joined language gives it to the translation. -/
def IsE (fn : List Act) : Prop := ∃ hs, smallL hs = true ∧ fn = encL hs

/-- A function as the translation gives it to the machine. -/
def IsL (fn : List Act) : Prop := ∃ r hs, smallL hs = true ∧ fn = lowFn r (encL hs)

/-- The labels of the logs in the handlers of a part are below those of the translation (`smallH`). -/
def smallP : Part → Bool
  | .bind _ _ f | .on _ _ f | .spreadOn _ _ _ f => smallL f
  | _ => true

mutual
/-- `smallP` for all start tags of a node. -/
def smallY : Yz → Bool
  | .el _ ps kids | .dyn _ ps kids => ps.all smallP && smallYL kids
  | .ifb _ a b | .snippet _ a b | .srec _ a b => smallYL a && smallYL b
  | .each _ _ b | .key _ b | .const _ b | .comp _ _ b | .latch _ b => smallYL b
  | .two _ a b c => smallYL a && smallYL b && smallYL c
  | .await _ a b c _ => smallYL a && smallYL b && smallYL c
  | .boundary k _ _ f _ q => smallYL k && smallYL f && smallYL q
  | _ => true

/-- `smallY` of each node. -/
def smallYL : List Yz → Bool
  | [] => true
  | t :: ts => smallY t && smallYL ts
end

mutual
/-- All handlers of a node of the language of package 00-front-26 are functions of the joined language. -/
def handE : Pkg00Front26.Yx → Prop
  | .el _ _ click _ kids | .dyn _ _ _ click _ kids => FromH IsE click ∧ handEL kids
  | .ifb _ a b | .snippet _ a b | .srec _ a b => handEL a ∧ handEL b
  | .each _ _ b | .key _ b | .const _ b | .comp _ _ b | .prog _ _ _ b => handEL b
  | .await _ a b c _ => handEL a ∧ handEL b ∧ handEL c
  | .boundary k _ _ f _ q => handEL k ∧ handEL f ∧ handEL q
  | _ => True

/-- `handE` of each node. -/
def handEL : List Pkg00Front26.Yx → Prop
  | [] => True
  | t :: ts => handE t ∧ handEL ts
end

theorem handEL_append : ∀ a b : List Pkg00Front26.Yx, handEL (a ++ b) ↔ handEL a ∧ handEL b
  | [], b => by simp [handEL]
  | t :: a, b => by simp only [List.cons_append, handEL, handEL_append a b, and_assoc]

mutual
theorem inner_handE : ∀ t : Sx, handEL (innerE t)
  | .comp _ _ b => ⟨inner_handEL b, trivial⟩
  | .ifb _ a b => ⟨⟨inner_handEL a, inner_handEL b⟩, trivial⟩
  | .key _ b => ⟨inner_handEL b, trivial⟩
  | .text _ | .html .. | .el .. | .dyn .. | .each .. | .const .. | .snippet .. | .srec .. | .render .. | .boundary _ => trivial

theorem inner_handEL : ∀ ts : List Sx, handEL (innerL ts)
  | [] => trivial
  | t :: ts => by rw [innerL, handEL_append]; exact ⟨inner_handE t, inner_handEL ts⟩
end

mutual
theorem kids_hand (n : Nat) : ∀ x : Fx, handEL (x.kids n)
  | .ite _ a b => by rw [Fx.kids, handEL_append]; exact ⟨kidsL_hand n a, kidsL_hand n b⟩
  | .eff _ fn _ => ⟨kidsL_hand n fn, trivial⟩
  | .log .. | .set .. | .fail _ | .tracking _ => trivial

theorem kidsL_hand (n : Nat) : ∀ xs : List Fx, handEL (kidsL n xs)
  | [] => trivial
  | x :: xs => by rw [kidsL, handEL_append]; exact ⟨kids_hand n x, kidsL_hand n xs⟩
end

theorem lateE_hand (n : Nat) : ∀ ss : List StmtZ, handEL (lateE n ss)
  | [] => trivial
  | s :: ss => by
    show handEL (_ ++ lateE n ss)
    rw [handEL_append]
    refine ⟨?_, lateE_hand n ss⟩
    dsimp only
    split
    · exact ⟨kidsL_hand n _, trivial⟩
    all_goals trivial

theorem frontE_hand {b : List Pkg00Front26.Yx} (h : handEL b) : ∀ (ss : List StmtZ) (n : Nat), handEL (frontE n ss b).2
  | [], _ => h
  | .prog true fn td :: ss, n => ⟨kidsL_hand n fn, by simp only [handE]; exact frontE_hand h ss n, trivial⟩
  | .prog false _ _ :: ss, n => frontE_hand h ss n
  | .old (.eff .pre _ _ _) :: ss, n | .old (.eff .user _ _ _) :: ss, n | .old (.eff .mount _ _ _) :: ss, n | .old (.eff .destroy _ _ _) :: ss, n => by
    simp only [frontE]; exact frontE_hand h ss n
  | .old (.state _) :: ss, n | .old (.derived _) :: ss, n | .old (.log _ _) :: ss, n => by simp only [frontE]; exact frontE_hand h ss _

/-- The effects of a script bring no handlers. -/
theorem scriptE_hand {b : List Pkg00Front26.Yx} (n : Nat) (ss : List StmtZ) (h : handEL b) : handEL (scriptE n ss b).2 := by
  unfold scriptE; split
  · exact frontE_hand (b := .comp [] [] b :: lateE (n + declsZ ss) ss) ⟨h, lateE_hand _ ss⟩ ss n
  · exact h

theorem hnds_isE (tag : String) {ps : List Part} (h : ps.all smallP = true) : FromH IsE ((ordered ps).flatMap (Part.hnds tag)) := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  have hp' : p ∈ ps := by
    rcases List.mem_append.mp hp with hp | hp <;> exact (List.mem_filter.mp hp).1
  have hs := List.all_eq_true.mp h p hp'
  cases p <;> simp only [Part.hnds, List.mem_singleton, List.not_mem_nil] at hx <;> (subst hx; exact ⟨_, hs, rfl⟩)

mutual
theorem toE_hand : ∀ (t : Yz) (m : Nat), smallY t = true → handEL (t.toE m)
  | .text _, _, _ | .html _, _, _ | .render .., _, _ | .renderTwo .., _, _ | .pick .., _, _ => by simp [Yz.toE, handEL, handE]
  | .title _, _, _ => by simp [Yz.toE, handEL, handE, FromH]
  | .el tag ps kids, m, h => by
    simp only [smallY, Bool.and_eq_true] at h
    simp only [Yz.toE, handEL, handE, handEL_append, and_true]
    exact ⟨hnds_isE _ h.1, toEL_hand kids m h.2, inner_handEL _⟩
  | .dyn e ps kids, m, h => by
    simp only [smallY, Bool.and_eq_true] at h
    simp only [Yz.toE, handEL, handE, handEL_append, and_true]
    exact ⟨hnds_isE _ h.1, toEL_hand kids _ h.2, inner_handEL _⟩
  | .ifb _ a b, m, h | .snippet _ a b, m, h | .srec _ a b, m, h => by
    simp only [smallY, Bool.and_eq_true] at h
    simp only [Yz.toE, handEL, handE, and_true]; exact ⟨toEL_hand a _ h.1, toEL_hand b _ h.2⟩
  | .each _ _ b, m, h | .key _ b, m, h | .const _ b, m, h | .latch _ b, m, h => by
    simp only [smallY] at h
    simp only [Yz.toE, handEL, handE, and_true]; exact toEL_hand b _ h
  | .comp _ _ b, m, h => by
    simp only [smallY] at h
    simp only [Yz.toE, handEL, handE, and_true]; exact scriptE_hand _ _ (toEL_hand b _ h)
  | .two _ a b c, m, h => by
    simp only [smallY, Bool.and_eq_true] at h
    simp only [Yz.toE, handEL, handE, and_true]; exact ⟨⟨toEL_hand a _ h.1.1, toEL_hand b _ h.1.2⟩, toEL_hand c _ h.2⟩
  | .await _ a b c _, m, h | .boundary a _ _ b _ c, m, h => by
    simp only [smallY, Bool.and_eq_true] at h
    simp only [Yz.toE, handEL, handE, and_true]; exact ⟨toEL_hand a _ h.1.1, toEL_hand b _ h.1.2, toEL_hand c _ h.2⟩

theorem toEL_hand : ∀ (ts : List Yz) (m : Nat), smallYL ts = true → handEL (toEL m ts)
  | [], _, _ => trivial
  | t :: ts, m, h => by
    simp only [smallYL, Bool.and_eq_true] at h
    rw [toEL, handEL_append]; exact ⟨toE_hand t m h.1, toEL_hand ts m h.2⟩
end

theorem withB_hand {es : List Exp} {n : Sx} {l : Nat} (h : handN P n) : handN P (withB es n l) := by
  unfold withB; split
  · exact h
  · exact ⟨h, trivial⟩

theorem withT_hand (es : List Exp) : handL P (withT es) := by
  unfold withT; split
  · trivial
  · exact ⟨trivial, trivial⟩

theorem prgKids_hand : ∀ (ks : List Sx) (m : Nat), handL P ks → handL P (Pkg00Front26.prgKids m ks)
  | [], _, _ => trivial
  | _ :: ks, m, h => ⟨⟨⟨h.1, trivial⟩, trivial⟩, prgKids_hand ks (m + 1) h.2⟩

theorem hnds_low {r : Rho} {hs : List (Hnd (List Act))} (h : FromH IsE hs) : FromH IsL (lowHnds r hs) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, h1, h2⟩ := h y hy
  exact ⟨r, f, h1, by simp only [h2]⟩

theorem and_withT {a : List Sx} {es : List Exp} (h : handL P a) : handL P (a ++ withT es) := (handL_append _ _).mpr ⟨h, withT_hand es⟩

mutual
theorem low_hand (c : Cx) : ∀ (t : Pkg00Front26.Yx) (r : Rho) (m : Nat), handE t → handN IsL (low c r m t).1
  | .text e, r, m, _ => by
    simp only [low]; split
    · exact withB_hand trivial
    · trivial
  | .html _ _, _, _, _ => withB_hand trivial
  | .el tag as click hooks kids, r, m, h => by
    have h' : handN IsL (.el tag (as.map (Pkg00Front26.atMap (Pkg00Front26.vl r))) (lowHnds r click) (Pkg00Front26.lowHooks r hooks) (lowL c r m kids).1) := ⟨hnds_low h.1, lowL_hand c kids r m h.2⟩
    simp only [low]; split
    · exact withB_hand h'
    · exact h'
  | .dyn _ _ _ _ _ kids, r, m, h => by
    simp only [low]
    refine withB_hand ⟨hnds_low h.1, ?_⟩
    simp only [handL_append]
    exact ⟨⟨withT_hand _, lowL_hand c kids _ _ h.2⟩, withT_hand _⟩
  | .ifb _ a b, r, m, h => withB_hand ⟨and_withT (lowL_hand c a _ _ h.1), and_withT (lowL_hand c b _ _ h.2)⟩
  | .snippet _ a b, r, m, h | .srec _ a b, r, m, h => ⟨and_withT (lowL_hand c a _ _ h.1), and_withT (lowL_hand c b _ _ h.2)⟩
  | .each _ _ b, r, m, h => withB_hand (by simp only [handN]; exact and_withT (lowL_hand c b _ _ h))
  | .key _ b, r, m, h => by
    have h' : ∀ (k : Nat) (es : List Exp) (y : Exp), handN IsL (withB es (.key y ((lowL c (r ++ [⟨m + k, none⟩]) (m + k + 1) b).1 ++ withT (lowL c (r ++ [⟨m + k, none⟩]) (m + k + 1) b).2))
        Pkg00Front26.guardK) := fun k es y => withB_hand (by simp only [handN]; exact and_withT (lowL_hand c b _ _ h))
    simp only [low]; split
    · exact ⟨h' _ _ _, trivial⟩
    · exact h' _ _ _
  | .const e b, r, m, h => by
    simp only [handE] at h
    simp only [low]; split
    · simp only [handN]; exact and_withT (lowL_hand c b _ _ h)
    · rename_i y _
      have h' : handN IsL (.const (vl r e) [.const y ((lowL c (r ++ [⟨m, some (m + 1)⟩]) (m + 2) b).1 ++ withT (lowL c (r ++ [⟨m, some (m + 1)⟩]) (m + 2) b).2)]) := by
        simp only [handN, handL, and_true]; exact and_withT (lowL_hand c b _ _ h)
      dsimp only
      split
      · exact withB_hand h'
      · exact h'
  | .render .., _, _, _ => trivial
  | .comp _ _ b, r, m, h => by simp only [low, handN]; exact and_withT (lowL_hand c b _ _ h)
  | .await _ a b d _, r, m, h => by
    refine withB_hand ?_
    simp only [handN, Pkg00Front26.awaitBody, handL, and_true]
    exact ⟨and_withT (lowL_hand c a _ _ h.1), and_withT (lowL_hand c b _ _ h.2.1), and_withT (lowL_hand c d _ _ h.2.2)⟩
  | .boundary a _ _ b _ d, r, m, h => by
    simp only [low, handN, Pkg00Front26.bndBody, handL, and_true]
    exact ⟨and_withT (lowL_hand c a _ _ h.1), and_withT (lowL_hand c b _ _ h.2.1), and_withT (lowL_hand c d _ _ h.2.2)⟩
  | .prog _ _ _ kids, r, m, h => ⟨trivial, prgKids_hand _ _ (lowL_hand c kids _ _ h)⟩

theorem lowL_hand (c : Cx) : ∀ (ts : List Pkg00Front26.Yx) (r : Rho) (m : Nat), handEL ts → handL IsL (lowL c r m ts).1
  | [], _, _, _ => trivial
  | t :: ts, r, m, h => ⟨low_hand c t r m h.1, lowL_hand c ts r m h.2⟩
end

/-- The handlers of a component on the machine are those of its source. -/
theorem app_hand (hy thr : Bool) (p : AppZ) (h : smallYL p.body = true) : handT IsL (p.prog hy thr).lower.tm := by
  simp only [App.tm, AppX.lower, handT]
  exact tm_handL _ _ _ _ (placeL_hand _ _ (front_hand _ (hoistL_hand _ (and_withT (lowL_hand _ _ _ _ (scriptE_hand _ _ (toEL_hand p.body _ h))))))) fun f hf => by cases hf

/-! ## A dispatch of the source -/

/-- What the functions of one station do, by the meaning of the source (`exZL`): each finds the machine and the event as the one before left
    them, also if that one threw, and after `stopImmediatePropagation` none is called (nor at the bound of the machine). For each call its side effects and its
    exception. -/
def saysZ (F : Bool → Nat → Val) (pas : Bool) : List FnZ → Evt → W → W × Evt × List (List Ev × Option Val)
  | [], q, w => (w, q, [])
  | f :: fs, q, w => if q.now || w.halt.isSome then (w, q, []) else
    let r := exZL f.env f.r F pas f.hs q w
    let y := saysZ F pas fs r.q r.w
    (y.1, y.2.1, (r.evs, r.err) :: y.2.2)

/-- What the stations do one after the other: after `stopPropagation` none is reached. -/
def saysAllZ (pas : Bool) : List ((Bool → Nat → Val) × List FnZ) → Evt → W → W × Evt × List (List Ev × Option Val)
  | [], q, w => (w, q, [])
  | st :: sts, q, w => if q.stop then (w, q, []) else
    let r := saysZ st.1 pas st.2 q w
    let y := saysAllZ pas sts r.2.1 r.1
    (y.1, y.2.1, r.2.2 ++ y.2.2)

/-- The side effects and the exception of each call. -/
def AccZ.said (a : AccZ) : List (List Ev × Option Val) := a.parts.map fun c => (c.evs, c.err)

theorem runHsZ_source (F : Fields) (pas : Bool) (st : Station) : ∀ (fs : List FnZ) (a : AccZ), (∀ f ∈ fs, smallL f.hs = true) →
    let x := runHsZ F pas st (fs.map FnZ.mach) a
    let y := saysZ (F st) pas fs a.q a.w
    x.w = y.1 ∧ x.q = y.2.1 ∧ x.said = a.said ++ y.2.2
  | [], a, _ => ⟨rfl, rfl, (List.append_nil _).symm⟩
  | f :: fs, a, h => by
    simp only [List.map_cons, runHsZ, saysZ]
    split
    · exact ⟨rfl, rfl, (List.append_nil _).symm⟩
    · rename_i hq
      simp only [Bool.or_eq_true, not_or, Option.not_isSome_iff_eq_none] at hq
      obtain ⟨h1, h2, h3, h4⟩ := low_enc_ok (env := f.env) (r := f.r) (F := F st) (pas := pas) f.hs a.q a.w (h f List.mem_cons_self) hq.2
      obtain ⟨g1, g2, g3⟩ := runHsZ_source F pas st fs ⟨(execZ (F st) pas 0 f.mach a.q a.w).w, (execZ (F st) pas 0 f.mach a.q a.w).q,
        a.parts ++ [⟨(execZ (F st) pas 0 f.mach a.q a.w).done, (execZ (F st) pas 0 f.mach a.q a.w).evs, (execZ (F st) pas 0 f.mach a.q a.w).err, st.deleg⟩]⟩
        fun g hg => h g (List.mem_cons_of_mem _ hg)
      simp only [FnZ.mach] at g1 g2 g3 ⊢
      rw [h1, h2] at g1 g2 g3 ⊢
      refine ⟨g1, g2, g3.trans ?_⟩
      simp only [AccZ.said, List.map_append, List.map_cons, List.map_nil, h3, h4, List.append_assoc, List.cons_append, List.nil_append]

theorem runStsZ_source (F : Fields) (pas : Bool) : ∀ (sts : List (Station × List FnZ)) (a : AccZ),
    (∀ x ∈ sts, x.1.fns = x.2.map FnZ.mach ∧ ∀ f ∈ x.2, smallL f.hs = true) →
    let x := runStsZ F pas (sts.map (·.1)) a
    let y := saysAllZ pas (sts.map fun x => (F x.1, x.2)) a.q a.w
    x.w = y.1 ∧ x.q = y.2.1 ∧ x.said = a.said ++ y.2.2
  | [], a, _ => ⟨rfl, rfl, (List.append_nil _).symm⟩
  | x :: sts, a, h => by
    simp only [List.map_cons, runStsZ, saysAllZ]
    split
    · exact ⟨rfl, rfl, (List.append_nil _).symm⟩
    · obtain ⟨h0, hs⟩ := h x List.mem_cons_self
      obtain ⟨h1, h2, h3⟩ := runHsZ_source F pas x.1 x.2 a hs
      rw [← h0] at h1 h2 h3
      obtain ⟨g1, g2, g3⟩ := runStsZ_source F pas sts (runHsZ F pas x.1 x.1.fns a) fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [h1, h2] at g1 g2 g3
      exact ⟨g1, g2, by rw [g3, h3, List.append_assoc]⟩

theorem pick_fns : ∀ gs : List (List CAct), (∀ g ∈ gs, SrcOf IsL g) → ∃ fs : List FnZ, gs = fs.map FnZ.mach ∧ ∀ f ∈ fs, smallL f.hs = true
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | g :: gs, h => by
    obtain ⟨env, _, ⟨r, hs, h1, rfl⟩, rfl⟩ := h g List.mem_cons_self
    obtain ⟨fs, rfl, h2⟩ := pick_fns gs fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨⟨env, r, hs⟩ :: fs, rfl, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h1
    · exact h2 f hf

theorem pick_src : ∀ sts : List Station, (∀ st ∈ sts, ∀ g ∈ st.fns, SrcOf IsL g) →
    ∃ src : List (Station × List FnZ), src.map (·.1) = sts ∧ ∀ x ∈ src, x.1.fns = x.2.map FnZ.mach ∧ ∀ f ∈ x.2, smallL f.hs = true
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | st :: sts, h => by
    obtain ⟨fs, hf⟩ := pick_fns st.fns (h st List.mem_cons_self)
    obtain ⟨src, h1, h2⟩ := pick_src sts fun s hs => h s (List.mem_cons_of_mem _ hs)
    refine ⟨(st, fs) :: src, by simp only [List.map_cons, h1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · exact h2 x hx

/-- **An event on any component, by the meaning of its handlers** (conformance.runtime.client, sec-event-attributes-client, event.delegate.path-order, event.delegate.stop,
    event.delegate.errors, svelte-boundary.reset): in every state that a component of the joined language reaches, the functions of the
    stations of an event are functions `src` of its source, and the machine after the event, and the side effects and the exception of each call, are those of
    `saysAllZ`, which runs the statements of the source one after the other (`exZ`) and mentions neither guards nor jumps. -/
theorem client_event_source_z {hy thr : Bool} {p : AppZ} {z : StZ} (h : ReachedZ hy thr p z) (hs : smallYL p.body = true) (hd : z.w.dead = false)
    (hn : z.w.halt = none) (e : Event) :
    ∃ src : List (Station × List FnZ), src.map (·.1) = stations e z.y.rows ∧ (∀ x ∈ src, x.1.fns = x.2.map FnZ.mach) ∧
      let y := saysAllZ (passiveTypes.contains e.type) (src.map fun x => (fieldsOf z.y e x.1, x.2)) {} { z.w with used := [] }
      (opZ (.event e) z).1.w = y.1 ∧ (fireZ z e).said = y.2.2 := by
  have hr : ∀ r ∈ z.y.rows, FromE IsL r := by
    rw [rows_at z hd]
    exact rows_hand z.w.t [] 0 [] (good_hand _ _ _ _ (app_hand hy thr p hs) (reachedZ_ok h).1.good) fun _ h => by cases h
  obtain ⟨src, h1, h2⟩ := pick_src _ (stations_from hr e)
  have := runStsZ_source (fieldsOf z.y e) (passiveTypes.contains e.type) src ⟨{ z.w with used := [] }, {}, []⟩ h2
  rw [h1] at this
  rw [(client_event_z h hd hn e).1]
  exact ⟨src, h1, fun x hx => (h2 x hx).1, this.1, by simpa [AccZ.said, fireZ] using this.2.2⟩

end SvelteSSR.Pkg00Front27
