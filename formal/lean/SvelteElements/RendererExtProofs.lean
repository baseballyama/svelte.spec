/-
  Annex D.12 (SvelteElements): renderer independence for the extended renderer model
  (sec-annex-d-elements-rext).

  For every extended renderer that satisfies the contract (`XLawful`) and every program of
  `XProg` that the reference runs with the outcomes that the renderer produces, the renderer runs
  the program as the reference does: the same calls, the same exceptions caught by the same
  boundaries, the same variables, the same abstract tree at the node of every variable, and the
  same registered listeners (`x_exec_corr`, `x_renderer_independence`). Two such renderers that
  produce the same outcomes (they throw at the same calls and their connections return nodes of
  the same kinds) therefore agree (`x_same_tree_two`), with listeners and exceptions included.
  `domXLawful` shows that the DOM, idealized as an extended renderer, satisfies the contract.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.RendererExt

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false

variable {N V : Type} [DecidableEq N]

/-! ## The correspondence with listeners -/

/-- A registered listener of a renderer and one of the reference correspond: the element is the
    node of the variable, and the type, option and listener are the same (sec-annex-d-elements-rext). -/
def RegRel (env : List N) (a : Reg N) (b : Reg Nat) : Prop := Hd env a.1 b.1 ∧ a.2 = b.2

/-- The correspondence of an extended renderer's abstraction with the reference
    (sec-annex-d-elements-rext): the stores correspond (`Corr`), and the registered listeners
    correspond one by one, in order. -/
structure XCorr (env : List N) (A : Store N V) (LA : List (Reg N)) (B : XRef V) : Prop where
  corr : Corr env A B.1
  lis : LRel (RegRel env) LA B.2

theorem lrel_snoc {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ (l1 : List α) (l2 : List β), LRel R l1 l2 → LRel R (l1 ++ [a]) (l2 ++ [b])
  | [], [], _ => ⟨hab, trivial⟩
  | _ :: as, _ :: bs, ⟨h1, h2⟩ => ⟨h1, lrel_snoc hab as bs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_reg_mono {env : List N} {x : N} :
    ∀ (l1 : List (Reg N)) (l2 : List (Reg Nat)), LRel (RegRel env) l1 l2 →
      LRel (RegRel (env ++ [x])) l1 l2
  | [], [], _ => trivial
  | _ :: as, _ :: bs, ⟨h1, h2⟩ => ⟨⟨hd_mono h1.1, h1.2⟩, lrel_reg_mono as bs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem regRel_eq {env : List N} (hn : env.Nodup) {a a' : Reg N} {b b' : Reg Nat}
    (h : RegRel env a b) (h' : RegRel env a' b') : (a = a') ↔ (b = b') := by
  obtain ⟨n, ra⟩ := a
  obtain ⟨n', ra'⟩ := a'
  obtain ⟨j, rb⟩ := b
  obtain ⟨j', rb'⟩ := b'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  subst h2 h2'
  have e := hd_inj hn h1 h1'
  simp only [Prod.mk.injEq]
  rw [e]

theorem lrel_eraseReg {env : List N} (hn : env.Nodup) {r : Reg N} {rb : Reg Nat}
    (hr : RegRel env r rb) :
    ∀ (l1 : List (Reg N)) (l2 : List (Reg Nat)), LRel (RegRel env) l1 l2 →
      LRel (RegRel env) (eraseReg r l1) (eraseReg rb l2)
  | [], [], _ => trivial
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    have e := regRel_eq hn h1 hr
    have ih := lrel_eraseReg hn hr as bs h2
    unfold eraseReg at ih ⊢
    simp only [List.filter_cons]
    by_cases ha : a = r
    · have hb : b = rb := e.mp ha
      simp only [ha, hb, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact ih
    · have hb : ¬ b = rb := fun hb => ha (e.mpr hb)
      simp only [ha, hb, decide_false, Bool.not_false, ite_true]
      exact ⟨h1, ih⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The registered listeners that correspond to the same reference list are equal
    (sec-annex-d-elements-rext): the reference determines them, through the variables. -/
theorem lrel_reg_unique {env : List N} :
    ∀ (l1 l2 : List (Reg N)) (L : List (Reg Nat)), LRel (RegRel env) l1 L →
      LRel (RegRel env) l2 L → l1 = l2
  | [], [], [], _, _ => rfl
  | a :: as, a' :: as', b :: bs, ⟨h1, h2⟩, ⟨h1', h2'⟩ => by
    obtain ⟨n, ra⟩ := a
    obtain ⟨n', ra'⟩ := a'
    obtain ⟨j, rb⟩ := b
    obtain ⟨hj, hr⟩ := h1
    obtain ⟨hj', hr'⟩ := h1'
    simp only [Hd] at hj hj' hr hr'
    rw [hj] at hj'
    cases hj'
    subst hr hr'
    rw [lrel_reg_unique as as' bs h2 h2']
  | [], _ :: _, [], _, h => h.elim
  | _ :: _, [], [], h, _ => h.elim
  | [], [], _ :: _, h, _ => h.elim
  | [], _ :: _, _ :: _, h, _ => h.elim
  | _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

/-! ## Inserting fragments, and an anchor equal to the node -/

theorem foldIns_corr {env : List N} {np : N} {p : Nat} (hp : Hd env np p) {na : Option N}
    {a : Option Nat} (ha : ORel (Hd env) na a) :
    ∀ (l1 : List N) (l2 : List Nat) (A : Store N V) (B : Store Nat V), LRel (Hd env) l1 l2 →
      Corr env A B →
      Corr env (l1.foldl (fun t ch => t.insert np ch na) A) (l2.foldl (fun t ch => t.insert p ch a) B)
  | [], [], _, _, _, hc => hc
  | c1 :: l1, c2 :: l2, A, B, ⟨h1, h2⟩, hc => by
    simp only [List.foldl_cons]
    exact foldIns_corr hp ha l1 l2 _ _ h2 (insert_corr hc hp h1 ha)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem anchor_eq_corr {env : List N} (hn : env.Nodup) {nc : N} {c : Nat} (hcc : Hd env nc c)
    {na : Option N} {a : Option Nat} (ha : ORel (Hd env) na a) :
    (na = some nc) ↔ (a = some c) := by
  cases na with
  | none => cases a with
    | none => simp
    | some _ => exact ha.elim
  | some nx => cases a with
    | none => exact ha.elim
    | some x =>
      have := hd_inj hn ha hcc
      simp only [Option.some.injEq]
      exact this

/-- `insertX` preserves the correspondence (sec-annex-d-elements-rext). -/
theorem insertX_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {np nc : N} {p c : Nat} (hp : Hd env np p) (hcc : Hd env nc c) {na : Option N}
    {a : Option Nat} (ha : ORel (Hd env) na a) :
    Corr env (A.insertX np nc na) (B.insertX p c a) := by
  have hr := hc.rel c nc hcc
  unfold Store.insertX
  revert hr
  cases hA : A nc with
  | none => cases hB : B c with
    | none => intro _; exact hc
    | some _ => intro h; exact h.elim
  | some rA => cases hB : B c with
    | none => intro h; exact h.elim
    | some rB =>
      intro hr
      simp only
      rw [hr.1]
      cases rB.kind with
      | fragment =>
        simp only
        exact foldIns_corr hp ha _ _ A B hr.2.1 hc
      | element _ _ =>
        simp only
        have e := anchor_eq_corr hc.nodup hcc ha
        by_cases h : a = some c
        · simp only [e.mpr h, h, ite_true]; exact hc
        · have h' : ¬ na = some nc := fun h' => h (e.mp h')
          simp only [h, h', ite_false]
          exact insert_corr hc hp hcc ha
      | text _ =>
        simp only
        have e := anchor_eq_corr hc.nodup hcc ha
        by_cases h : a = some c
        · simp only [e.mpr h, h, ite_true]; exact hc
        · have h' : ¬ na = some nc := fun h' => h (e.mp h')
          simp only [h, h', ite_false]
          exact insert_corr hc hp hcc ha
      | comment _ =>
        simp only
        have e := anchor_eq_corr hc.nodup hcc ha
        by_cases h : a = some c
        · simp only [e.mpr h, h, ite_true]; exact hc
        · have h' : ¬ na = some nc := fun h' => h (e.mp h')
          simp only [h, h', ite_false]
          exact insert_corr hc hp hcc ha

theorem decide_mem_corr {env : List N} (hn : env.Nodup) {nx : N} {x : Nat} (hx : Hd env nx x)
    {l1 : List N} {l2 : List Nat} (h : LRel (Hd env) l1 l2) :
    decide (nx ∈ l1) = decide (x ∈ l2) := by
  have := lrel_mem hn hx l1 l2 h
  by_cases h1 : nx ∈ l1
  · simp [h1, this.mp h1]
  · have h2 : x ∉ l2 := fun h2 => h1 (this.mpr h2)
    simp [h1, h2]

/-- `okInsertX` is the same on corresponding stores (sec-annex-d-elements-rext). -/
theorem okInsertX_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {np nc : N} {p c : Nat} (hp : Hd env np p) (hcc : Hd env nc c) {na : Option N}
    {a : Option Nat} (ha : ORel (Hd env) na a) :
    A.okInsertX np nc na = B.okInsertX p c a := by
  unfold Store.okInsertX
  rw [hasType_corr hc hp, hasType_corr hc hcc]
  have e1 : decide (nc = np) = decide (c = p) := by
    have := hd_inj hc.nodup hcc hp
    by_cases h : c = p
    · simp [h, this.mpr h]
    · have h2 : ¬ nc = np := fun e => h (this.mp e)
      simp [h, h2]
  rw [e1]
  have e2 : A.fragOK np nc na = B.fragOK p c a := by
    unfold Store.fragOK
    have hr := hc.rel c nc hcc
    revert hr
    cases A nc <;> cases B c <;> intro hr
    · rfl
    · exact hr.elim
    · exact hr.elim
    · rename_i rA rB
      simp only
      rw [hr.1]
      cases rB.kind with
      | fragment =>
        simp only
        rw [decide_mem_corr hc.nodup hp hr.2.1]
        cases na with
        | none => cases a with
          | none => rfl
          | some _ => exact ha.elim
        | some nx => cases a with
          | none => exact ha.elim
          | some x => simp only; rw [decide_mem_corr hc.nodup ha hr.2.1]
      | element _ _ => rfl
      | text _ => rfl
      | comment _ => rfl
  have e3 : A.anchorOK np na = B.anchorOK p a := by
    unfold Store.anchorOK
    cases na with
    | none => cases a with
      | none => rfl
      | some _ => exact ha.elim
    | some nx => cases a with
      | none => exact ha.elim
      | some x =>
        simp only
        have hr := hc.rel p np hp
        revert hr
        cases A np <;> cases B p <;> intro hr
        · rfl
        · exact hr.elim
        · exact hr.elim
        · rename_i rA rB
          exact decide_mem_corr hc.nodup ha hr.2.1
  rw [e2, e3]

/-- `okConnect` is the same on corresponding stores (sec-annex-d-elements-rext). -/
theorem okConnect_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {na : N} {a : Nat} (ha : Hd env na a) {npa : Option N} {pa : Option Nat}
    (hpa : ORel (Hd env) npa pa) : okConnect A npa na = okConnect B pa a := by
  unfold okConnect
  rw [hasType_corr hc ha]
  cases npa with
  | none => cases pa with
    | none => rfl
    | some _ => exact hpa.elim
  | some np => cases pa with
    | none => exact hpa.elim
    | some p => simp only; rw [hasType_corr hc hpa]

/-! ## Helpers on variables -/

theorem env_some {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {x : Nat}
    (hx : B x ≠ none) : ∃ n, env[x]? = some n :=
  corr_hd hc hx

theorem optNode_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    (a : Option Nat) (h : ∀ x, a = some x → B x ≠ none) :
    ∃ na, optNode env a = some na ∧ ORel (Hd env) na a := by
  cases a with
  | none => exact ⟨none, rfl, trivial⟩
  | some x =>
    obtain ⟨n, hn⟩ := corr_hd hc (h x rfl)
    exact ⟨some n, by simp [optNode, show env[x]? = some n from hn], hn⟩

theorem anchor_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {np : N} {p : Nat} (hp : Hd env np p) {a : Option Nat} (han : B.anchorOK p a = true) :
    ∃ na, optNode env a = some na ∧ ORel (Hd env) na a := by
  cases a with
  | none => exact ⟨none, rfl, trivial⟩
  | some y =>
    unfold Store.anchorOK at han
    have hrel := hc.rel p np hp
    revert han hrel
    cases B p with
    | none => intro han; simp at han
    | some rB =>
      intro han hrel
      revert hrel
      cases A np with
      | none => intro hrel; exact hrel.elim
      | some rA =>
        intro hrel
        have hm : y ∈ rB.children := by simpa using han
        obtain ⟨na, hna⟩ := lrel_mem_right _ _ hrel.2.1 hm
        exact ⟨some na, by simp [optNode, show env[y]? = some na from hna], hna⟩

/-! ## Simulation -/

section sim
variable {S E : Type}

/-- The kind of a node in the abstraction of a lawful renderer (sec-annex-d-elements-rext): what
    the outcome of a connection that returns a node records. -/
def koOf {R : XRenderer V S N E} (L : XLawful R) (s : S) (n : N) : Kind V :=
  match L.abs s n with
  | some r => r.kind
  | none => .fragment

/-- **Simulation for the extended model** (sec-renderer-objects, renderer.interface.operations,
    sec-custom-renderer-events, sec-crossrenderers, sec-svelte-boundary;
    sec-annex-d-elements-rext): for every extended renderer that satisfies the contract and every
    program that the reference runs with the outcomes that the renderer produces (followed by
    any further outcomes `rest`), the renderer's run stops with the same exception, uses exactly
    its own outcomes, keeps the invariant, and its abstract store and registered listeners
    correspond to the reference's, variable by variable. Listener calls, connections,
    exceptions and boundaries are part of the programs, so the run takes the same branch at every
    read, every exception and every boundary. -/
theorem x_exec_corr (R : XRenderer V S N E) (L : XLawful R) :
    ∀ (p : XProg V E) (s : S) (env : List N) (B : XRef V) (rest : List (Out V E))
      (B' : XRef V) (len' : Nat) (e : Option E) (rest' : List (Out V E)),
      L.inv s → XCorr env (L.abs s) (L.labs s) B →
      execRefX p B env.length ((execX R (koOf L) p s env).tr ++ rest) = some (B', len', e, rest') →
      (execX R (koOf L) p s env).stop = e.map Stop.thrown ∧ rest' = rest ∧
        L.inv (execX R (koOf L) p s env).st ∧
        XCorr (execX R (koOf L) p s env).env (L.abs (execX R (koOf L) p s env).st)
          (L.labs (execX R (koOf L) p s env).st) B' ∧
        (execX R (koOf L) p s env).env.length = len' := by
  intro p
  induction p with
  | done =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execX, execRefX, List.nil_append, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hs, hc, rfl⟩
  | create k next ih =>
    intro s env B rest B' len' e rest' hs hc h
    obtain ⟨hfresh, habs, hinv⟩ := L.create s k hs
    have hl := L.create_lis s k hs
    have hc' := alloc_corr hc.corr hfresh k.kind
    rw [← habs] at hc'
    have hx : XCorr (env ++ [(R.create k s).1]) (L.abs (R.create k s).2) (L.labs (R.create k s).2)
        (B.1.alloc env.length k.kind, B.2) := ⟨hc', by rw [hl]; exact lrel_reg_mono _ _ hc.lis⟩
    simp only [execRefX, execX] at h ⊢
    have hlen : (env ++ [(R.create k s).1]).length = env.length + 1 := by simp
    rw [← hlen] at h
    exact ih _ _ _ _ _ _ _ _ hinv hx h
  | setText x t next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.text] = true := by rw [hasType_corr hc.corr hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.setText s n t hs ht'
      have hl := L.setText_lis s n t hs ht'
      have hc' := upd_corr hc.corr hn (fun r => { r with kind := r.kind.withText t })
        (fun r => { r with kind := r.kind.withText t }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.setText, ← Store.setText, ← habs] at hc'
      have hx : XCorr env (L.abs (R.setText n t s)) (L.labs (R.setText n t s))
          (B.1.setText x t, B.2) := ⟨hc', by rw [hl]; exact hc.lis⟩
      simp only [execX, hn'] at h ⊢
      exact ih _ _ _ _ _ _ _ _ hinv hx h
    · exact absurd h (by simp)
  | setAttribute x k v next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc.corr hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.setAttribute s n k v hs ht'
      have hl := L.setAttribute_lis s n k v hs ht'
      have hc' := upd_corr hc.corr hn (fun r => { r with kind := r.kind.withAttr k v })
        (fun r => { r with kind := r.kind.withAttr k v }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.setAttribute, ← Store.setAttribute, ← habs] at hc'
      have hx : XCorr env (L.abs (R.setAttribute n k v s)) (L.labs (R.setAttribute n k v s))
          (B.1.setAttribute x k v, B.2) := ⟨hc', by rw [hl]; exact hc.lis⟩
      simp only [execX, hn'] at h ⊢
      exact ih _ _ _ _ _ _ _ _ hinv hx h
    · exact absurd h (by simp)
  | removeAttribute x k next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc.corr hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.removeAttribute s n k hs ht'
      have hl := L.removeAttribute_lis s n k hs ht'
      have hc' := upd_corr hc.corr hn (fun r => { r with kind := r.kind.withoutAttr k })
        (fun r => { r with kind := r.kind.withoutAttr k }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.removeAttribute, ← Store.removeAttribute, ← habs] at hc'
      have hx : XCorr env (L.abs (R.removeAttribute n k s)) (L.labs (R.removeAttribute n k s))
          (B.1.removeAttribute x k, B.2) := ⟨hc', by rw [hl]; exact hc.lis⟩
      simp only [execX, hn'] at h ⊢
      exact ih _ _ _ _ _ _ _ _ hinv hx h
    · exact absurd h (by simp)
  | insert p x a next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i hok
      have hok2 := hok
      unfold Store.okInsertX at hok2
      simp only [Bool.and_eq_true] at hok2
      obtain ⟨⟨⟨⟨hpt, hxt⟩, _⟩, _⟩, han⟩ := hok2
      obtain ⟨np, hnp⟩ := corr_hd hc.corr (hasType_some hpt)
      obtain ⟨nx, hnx⟩ := corr_hd hc.corr (hasType_some hxt)
      obtain ⟨na, hna, hna'⟩ := anchor_corr hc.corr hnp han
      have hok' : (L.abs s).okInsertX np nx na = true := by
        rw [okInsertX_corr hc.corr hnp hnx hna']; exact hok
      obtain ⟨habs, hl, hinv⟩ := L.insertX s np nx na hs hok'
      have hc' := insertX_corr hc.corr hnp hnx hna'
      rw [← habs] at hc'
      have hx : XCorr env (L.abs (R.insert np nx na s)) (L.labs (R.insert np nx na s))
          (B.1.insertX p x a, B.2) := ⟨hc', by rw [hl]; exact hc.lis⟩
      have hnp' : env[p]? = some np := hnp
      have hnx' : env[x]? = some nx := hnx
      simp only [execX, hnp', hnx', hna] at h ⊢
      exact ih _ _ _ _ _ _ _ _ hinv hx h
    · exact absurd h (by simp)
  | remove x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.fragment, .element, .text, .comment] = true := by
        rw [hasType_corr hc.corr hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.remove s n hs ht'
      have hl := L.remove_lis s n hs ht'
      have hc' := detach_corr hc.corr hn
      rw [← Store.remove, ← Store.remove, ← habs] at hc'
      have hx : XCorr env (L.abs (R.remove n s)) (L.labs (R.remove n s))
          (B.1.remove x, B.2) := ⟨hc', by rw [hl]; exact hc.lis⟩
      simp only [execX, hn'] at h ⊢
      exact ih _ _ _ _ _ _ _ _ hinv hx h
    · exact absurd h (by simp)
  | getNodeType x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
      have hn' : env[x]? = some n := hn
      have hr := hc.corr.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro hr
        have hv : R.getNodeType s n = rB.kind.type := by
          rw [L.getNodeType s n rA hs hA, hr.1]
        simp only [execX, hn', hv] at h ⊢
        exact ih _ _ _ _ _ _ _ _ _ hs hc h
    · exact absurd h (by simp)
  | getText x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
        have hn' : env[x]? = some n := hn
        have hr := hc.corr.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .text ∨ rA.kind.type = .comment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.getText s n = rB.kind.text? := by
            rw [L.getText s n rA hs hA htype, hr.1]
          simp only [execX, hn', hv] at h ⊢
          exact ih _ _ _ _ _ _ _ _ _ hs hc h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getAttribute x k next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
        have hn' : env[x]? = some n := hn
        have hr := hc.corr.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.getAttribute s n k = rB.kind.attrs?.bind (getAttr k) := by
            rw [L.getAttribute s n rA k hs hA htype, hr.1]
          simp only [execX, hn', hv] at h ⊢
          exact ih _ _ _ _ _ _ _ _ _ hs hc h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | hasAttribute x k next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
        have hn' : env[x]? = some n := hn
        have hr := hc.corr.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.hasAttribute s n k = (rB.kind.attrs?.bind (getAttr k)).isSome := by
            rw [L.hasAttribute s n rA k hs hA htype, hr.1]
          simp only [execX, hn', hv] at h ⊢
          exact ih _ _ _ _ _ _ _ _ _ hs hc h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getFirstChild x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
        have hn' : env[x]? = some n := hn
        have hr := hc.corr.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element ∨ rA.kind.type = .fragment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : (R.getFirstChild s n).bind (indexIn · env) = rB.children.head? := by
            rw [L.getFirstChild s n rA hs hA htype]
            exact orel_indexIn hc.corr.nodup _ _ (lrel_head _ _ hr.2.1)
          simp only [execX, hn', hv] at h ⊢
          exact ih _ _ _ _ _ _ _ _ _ hs hc h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getLastChild x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
        have hn' : env[x]? = some n := hn
        have hr := hc.corr.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element ∨ rA.kind.type = .fragment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : (R.getLastChild s n).bind (indexIn · env) = rB.children.getLast? := by
            rw [L.getLastChild s n rA hs hA htype]
            exact orel_indexIn hc.corr.nodup _ _ (lrel_last _ _ hr.2.1)
          simp only [execX, hn', hv] at h ⊢
          exact ih _ _ _ _ _ _ _ _ _ hs hc h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getNextSibling x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
      have hn' : env[x]? = some n := hn
      have hr := hc.corr.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro _
        have hv : (R.getNextSibling s n).bind (indexIn · env) = B.1.nextSibling x := by
          rw [L.getNextSibling s n rA hs hA]
          exact orel_indexIn hc.corr.nodup _ _ (nextSibling_corr hc.corr hn)
        simp only [execX, hn', hv] at h ⊢
        exact ih _ _ _ _ _ _ _ _ _ hs hc h
    · exact absurd h (by simp)
  | getParent x next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc.corr (by rw [hB]; simp)
      have hn' : env[x]? = some n := hn
      have hr := hc.corr.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro hr
        have hv : (R.getParent s n).bind (indexIn · env) = rB.parent := by
          rw [L.getParent s n rA hs hA]
          exact orel_indexIn hc.corr.nodup _ _ hr.2.2
        simp only [execX, hn', hv] at h ⊢
        exact ih _ _ _ _ _ _ _ _ _ hs hc h
    · exact absurd h (by simp)
  | addListener x t c l next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc.corr hn]; exact ht
      cases hadd : R.addEventListener n t c l s with
      | ok s' =>
        obtain ⟨habs, hl, hinv⟩ := L.add s n t c l s' hs ht' hadd
        have hx : XCorr env (L.abs s') (L.labs s') (B.1, B.2 ++ [(x, t, c, l)]) :=
          ⟨by rw [habs]; exact hc.corr, by rw [hl]; exact lrel_snoc ⟨hn, rfl⟩ _ _ hc.lis⟩
        simp only [execX, hn', hadd, List.cons_append] at h ⊢
        exact ih _ _ _ _ _ _ _ _ hinv hx h
      | error er =>
        simp only [execX, hn', hadd, List.cons_append, List.nil_append, Option.some.injEq,
          Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, hs, hc, rfl⟩
    · exact absurd h (by simp)
  | removeListener x t c l next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc.corr (hasType_some ht)
      have hn' : env[x]? = some n := hn
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc.corr hn]; exact ht
      cases hrem : R.removeEventListener n t c l s with
      | ok s' =>
        obtain ⟨habs, hl, hinv⟩ := L.rem s n t c l s' hs ht' hrem
        have hx : XCorr env (L.abs s') (L.labs s') (B.1, eraseReg (x, t, c, l) B.2) :=
          ⟨by rw [habs]; exact hc.corr,
            by rw [hl]; exact lrel_eraseReg hc.corr.nodup ⟨hn, rfl⟩ _ _ hc.lis⟩
        simp only [execX, hn', hrem, List.cons_append] at h ⊢
        exact ih _ _ _ _ _ _ _ _ hinv hx h
      | error er =>
        simp only [execX, hn', hrem, List.cons_append, List.nil_append, Option.some.injEq,
          Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, hs, hc, rfl⟩
    · exact absurd h (by simp)
  | connect pa a next ih =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execRefX] at h
    split at h
    · rename_i hok
      have hok2 := hok
      unfold okConnect at hok2
      simp only [Bool.and_eq_true] at hok2
      obtain ⟨hat, hpt⟩ := hok2
      obtain ⟨na, hna⟩ := corr_hd hc.corr (hasType_some hat)
      have hna' : env[a]? = some na := hna
      obtain ⟨npa, hpa, hpa'⟩ := optNode_corr hc.corr pa (fun y hy => by
        subst hy; exact hasType_some hpt)
      have hok' : okConnect (L.abs s) npa na = true := by
        rw [okConnect_corr hc.corr hna hpa']; exact hok
      cases hcn : R.connect npa na s with
      | error er =>
        simp only [execX, hna', hpa, hcn, List.cons_append, List.nil_append, Option.some.injEq,
          Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, hs, hc, rfl⟩
      | ok res =>
        obtain ⟨on, s'⟩ := res
        cases on with
        | none =>
          obtain ⟨habs, hl, hinv⟩ := L.connectNone s npa na s' hs hok' hcn
          simp only [execX, hna', hpa, hcn, List.cons_append] at h ⊢
          exact ih false _ _ _ _ _ _ _ _ hinv
            ⟨by rw [habs]; exact hc.corr, by rw [hl]; exact hc.lis⟩ h
        | some n =>
          obtain ⟨hfresh, ⟨k, habs⟩, hl, hinv⟩ := L.connectSome s npa na n s' hs hok' hcn
          have hko : koOf L s' n = k := by simp [koOf, habs, Store.alloc]
          have hc' := alloc_corr hc.corr hfresh k
          rw [← habs] at hc'
          simp only [execX, hna', hpa, hcn, List.cons_append, hko] at h ⊢
          have hlen : (env ++ [n]).length = env.length + 1 := by simp
          rw [← hlen] at h
          exact ih true _ _ _ _ _ _ _ _ hinv ⟨hc', by rw [hl]; exact lrel_reg_mono _ _ hc.lis⟩ h
    · exact absurd h (by simp)
  | raise er =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execX, execRefX, List.nil_append, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hs, hc, rfl⟩
  | boundary body hd next ihb ihh ihn =>
    intro s env B rest B' len' e rest' hs hc h
    simp only [execX] at h ⊢
    generalize hr1 : execX R (koOf L) body s env = r1 at h ⊢
    obtain ⟨st1, env1, stop1, tr1⟩ := r1
    cases stop1 with
    | none =>
      simp only [List.append_assoc] at h ⊢
      simp only [execRefX] at h
      cases hb : execRefX body B env.length (tr1 ++ ((execX R (koOf L) next st1 env1).tr ++ rest)) with
      | none => rw [hb] at h; simp at h
      | some res =>
        obtain ⟨B1, len1, e1, τ1⟩ := res
        have hb' := hb
        rw [← show (execX R (koOf L) body s env).tr = tr1 by rw [hr1]] at hb'
        obtain ⟨hst, hτ, hinv1, hc1, hl1⟩ := ihb s env B _ B1 len1 e1 τ1 hs hc hb'
        rw [hr1] at hst hinv1 hc1 hl1
        simp only at hst hinv1 hc1 hl1
        cases e1 with
        | some _ => simp at hst
        | none =>
          rw [hb] at h
          simp only at h
          subst hτ
          rw [← hl1] at h
          exact ihn st1 env1 B1 rest B' len' e rest' hinv1 hc1 h
    | some st =>
      cases st with
      | stuck =>
        simp only [execRefX] at h
        cases hb : execRefX body B env.length (tr1 ++ rest) with
        | none => rw [hb] at h; simp at h
        | some res =>
          obtain ⟨B1, len1, e1, τ1⟩ := res
          have hb' := hb
          rw [← show (execX R (koOf L) body s env).tr = tr1 by rw [hr1]] at hb'
          obtain ⟨hst, _⟩ := ihb s env B _ B1 len1 e1 τ1 hs hc hb'
          rw [hr1] at hst
          cases e1 <;> simp at hst
      | thrown e1 =>
        simp only at h ⊢
        generalize hr2 : execX R (koOf L) (hd e1 env1.length) st1 env1 = r2 at h ⊢
        obtain ⟨st2, env2, stop2, tr2⟩ := r2
        have key : ∀ (X : List (Out V E)),
            execRefX (.boundary body hd next) B env.length (tr1 ++ (tr2 ++ X)) = some (B', len', e, rest') →
            ∃ B1 B2 len2 e2,
              execRefX body B env.length (tr1 ++ (tr2 ++ X)) = some (B1, env1.length, some e1, tr2 ++ X) ∧
              L.inv st1 ∧ XCorr env1 (L.abs st1) (L.labs st1) B1 ∧
              execRefX (hd e1 env1.length) B1 env1.length (tr2 ++ X) = some (B2, len2, e2, X) ∧
              stop2 = e2.map Stop.thrown ∧ L.inv st2 ∧ XCorr env2 (L.abs st2) (L.labs st2) B2 ∧
              env2.length = len2 ∧
              (match e2 with
               | none => execRefX next B2 len2 X = some (B', len', e, rest')
               | some e2' => (B2, len2, some e2', X) = (B', len', e, rest')) := by
          intro X hX
          simp only [execRefX] at hX
          cases hb : execRefX body B env.length (tr1 ++ (tr2 ++ X)) with
          | none => rw [hb] at hX; simp at hX
          | some res =>
            obtain ⟨B1, len1, e1', τ1⟩ := res
            have hb' := hb
            rw [← show (execX R (koOf L) body s env).tr = tr1 by rw [hr1]] at hb'
            obtain ⟨hst, hτ, hinv1, hc1, hl1⟩ := ihb s env B _ B1 len1 e1' τ1 hs hc hb'
            rw [hr1] at hst hinv1 hc1 hl1
            simp only at hst hinv1 hc1 hl1
            cases e1' with
            | none => simp at hst
            | some e1'' =>
              simp only [Option.map_some, Option.some.injEq, Stop.thrown.injEq] at hst
              subst hst hτ hl1
              rw [hb] at hX
              simp only at hX
              cases hh : execRefX (hd e1 env1.length) B1 env1.length (tr2 ++ X) with
              | none => rw [hh] at hX; simp at hX
              | some res2 =>
                obtain ⟨B2, len2, e2, τ2⟩ := res2
                have hh' := hh
                rw [← show (execX R (koOf L) (hd e1 env1.length) st1 env1).tr = tr2 by rw [hr2]] at hh'
                obtain ⟨hst2, hτ2, hinv2, hc2, hl2⟩ := ihh e1 env1.length st1 env1 B1 X B2 len2 e2 τ2
                  hinv1 hc1 hh'
                rw [hr2] at hst2 hinv2 hc2 hl2
                simp only at hst2 hinv2 hc2 hl2
                subst hτ2
                rw [hh] at hX
                refine ⟨B1, B2, len2, e2, rfl, hinv1, hc1, hh, hst2, hinv2, hc2, hl2, ?_⟩
                cases e2 with
                | none => simpa using hX
                | some e2' => simpa using hX
        cases stop2 with
        | none =>
          simp only [List.append_assoc] at h ⊢
          obtain ⟨B1, B2, len2, e2, _, _, _, _, hst2, hinv2, hc2, hl2, hnext⟩ := key _ h
          cases e2 with
          | some _ => simp at hst2
          | none =>
            simp only at hnext
            rw [← hl2] at hnext
            exact ihn st2 env2 B2 rest B' len' e rest' hinv2 hc2 hnext
        | some st2' =>
          simp only [List.append_assoc] at h ⊢
          have h' : execRefX (.boundary body hd next) B env.length (tr1 ++ (tr2 ++ rest)) =
              some (B', len', e, rest') := by simpa using h
          obtain ⟨B1, B2, len2, e2, _, _, _, _, hst2, hinv2, hc2, hl2, hnext⟩ := key _ h'
          cases e2 with
          | none => simp at hst2
          | some e2' =>
            simp only [Prod.mk.injEq] at hnext
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hnext
            exact ⟨hst2, rfl, hinv2, hc2, hl2⟩

end sim

/-! ## Renderer independence -/

theorem regVars_lrel {env : List N} (hn : env.Nodup) :
    ∀ (LA : List (Reg N)) (LB : List (Reg Nat)), LRel (RegRel env) LA LB →
      LA.map (fun r => (indexIn r.1 env, r.2)) = LB.map (fun r => (some r.1, r.2))
  | [], [], _ => rfl
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨indexIn_hd hn h1.1, h1.2⟩, regVars_lrel hn as bs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section indep
variable {S E : Type}

/-- **Renderer independence, with events, connections, exceptions and boundaries**
    (sec-renderer-objects, renderer.interface.operations, sec-custom-renderer-events,
    renderer.cross.connection-error, renderer.cross.boundary, renderer.construct.boundary;
    sec-annex-d-elements-rext): for every extended renderer that satisfies the contract, started
    in a state that satisfies its invariant and has no registered listener, a program that the
    reference runs to the end with the outcomes of the renderer stops with the same exception,
    binds the same number of variables, shows at the node of each variable the abstract tree that
    the variable shows in the reference, and has the reference's registered listeners. -/
theorem x_renderer_independence (R : XRenderer V S N E) (L : XLawful R) (p : XProg V E) (s : S)
    (hs : L.inv s) (hl0 : L.labs s = []) (B : XRef V) (len : Nat) (e : Option E)
    (h : execRefX p (Store.empty, []) 0 (execX R (koOf L) p s []).tr = some (B, len, e, [])) :
    (execX R (koOf L) p s []).stop = e.map Stop.thrown ∧ L.inv (execX R (koOf L) p s []).st ∧
      (execX R (koOf L) p s []).env.length = len ∧
      (∀ j n, (execX R (koOf L) p s []).env[j]? = some n →
        ∀ k, (L.abs (execX R (koOf L) p s []).st).view k n = B.1.view k j) ∧
      LRel (RegRel (execX R (koOf L) p s []).env) (L.labs (execX R (koOf L) p s []).st) B.2 := by
  have hc0 : XCorr ([] : List N) (L.abs s) (L.labs s) (Store.empty, []) :=
    ⟨⟨List.nodup_nil, fun j => by simp [Store.empty], fun j n hj => by simp at hj⟩,
      by rw [hl0]; trivial⟩
  have h' : execRefX p (Store.empty, []) ([] : List N).length
      ((execX R (koOf L) p s []).tr ++ []) = some (B, len, e, []) := by simpa using h
  obtain ⟨hst, _, hinv, hc, hlen⟩ := x_exec_corr R L p s [] _ [] B len e [] hs hc0 h'
  exact ⟨hst, hinv, hlen, fun j n hj k => view_corr hc.corr k n j hj, hc.lis⟩

/-- **Two extended renderers agree** (sec-renderer-objects, renderer.interface.operations,
    sec-custom-renderer-nodes, sec-custom-renderer-events, renderer.cross.boundary;
    sec-annex-d-elements-rext): two renderers that satisfy the contract and produce the same
    outcomes (they throw at the same listener calls and connections, with the same exceptions,
    and their connections return nodes of the same kinds), run a program that the reference runs
    to the end, stop with the same exception, bind as many variables, show the same abstract tree
    at the node of every variable, and register the same listeners on the nodes of the same
    variables. -/
theorem x_same_tree_two {S₁ S₂ N₁ N₂ : Type} [DecidableEq N₁] [DecidableEq N₂]
    (R₁ : XRenderer V S₁ N₁ E) (L₁ : XLawful R₁) (R₂ : XRenderer V S₂ N₂ E) (L₂ : XLawful R₂)
    (p : XProg V E) (s₁ : S₁) (s₂ : S₂) (hs₁ : L₁.inv s₁) (hs₂ : L₂.inv s₂)
    (hl₁ : L₁.labs s₁ = []) (hl₂ : L₂.labs s₂ = [])
    (htr : (execX R₁ (koOf L₁) p s₁ []).tr = (execX R₂ (koOf L₂) p s₂ []).tr)
    (B : XRef V) (len : Nat) (e : Option E)
    (h : execRefX p (Store.empty, []) 0 (execX R₁ (koOf L₁) p s₁ []).tr = some (B, len, e, [])) :
    (execX R₁ (koOf L₁) p s₁ []).stop = (execX R₂ (koOf L₂) p s₂ []).stop ∧
      (execX R₁ (koOf L₁) p s₁ []).env.length = (execX R₂ (koOf L₂) p s₂ []).env.length ∧
      (∀ (j : Nat) (n₁ : N₁) (n₂ : N₂), (execX R₁ (koOf L₁) p s₁ []).env[j]? = some n₁ →
        (execX R₂ (koOf L₂) p s₂ []).env[j]? = some n₂ →
        ∀ k, (L₁.abs (execX R₁ (koOf L₁) p s₁ []).st).view k n₁ =
          (L₂.abs (execX R₂ (koOf L₂) p s₂ []).st).view k n₂) ∧
      (L₁.labs (execX R₁ (koOf L₁) p s₁ []).st).map
          (fun r => (indexIn r.1 (execX R₁ (koOf L₁) p s₁ []).env, r.2)) =
        (L₂.labs (execX R₂ (koOf L₂) p s₂ []).st).map
          (fun r => (indexIn r.1 (execX R₂ (koOf L₂) p s₂ []).env, r.2)) := by
  obtain ⟨st₁, _, hlen₁, hv₁, hr₁⟩ := x_renderer_independence R₁ L₁ p s₁ hs₁ hl₁ B len e h
  obtain ⟨st₂, _, hlen₂, hv₂, hr₂⟩ :=
    x_renderer_independence R₂ L₂ p s₂ hs₂ hl₂ B len e (by rw [← htr]; exact h)
  have hn₁ := (x_exec_corr R₁ L₁ p s₁ [] (Store.empty, []) [] B len e []
    hs₁ ⟨⟨List.nodup_nil, fun j => by simp [Store.empty], fun j n hj => by simp at hj⟩,
      by rw [hl₁]; trivial⟩ (by simpa using h)).2.2.2.1.corr.nodup
  have hn₂ := (x_exec_corr R₂ L₂ p s₂ [] (Store.empty, []) [] B len e []
    hs₂ ⟨⟨List.nodup_nil, fun j => by simp [Store.empty], fun j n hj => by simp at hj⟩,
      by rw [hl₂]; trivial⟩ (by rw [← htr]; simpa using h)).2.2.2.1.corr.nodup
  refine ⟨by rw [st₁, st₂], by rw [hlen₁, hlen₂], ?_, ?_⟩
  · intro j n₁ n₂ h₁ h₂ k
    rw [hv₁ j n₁ h₁ k, hv₂ j n₂ h₂ k]
  · rw [regVars_lrel hn₁ _ _ hr₁, regVars_lrel hn₂ _ _ hr₂]

end indep

/-! ## The DOM satisfies the extended contract -/

theorem insertX_of_okInsert {st : Store N V} {p c : N} {a : Option N}
    (h : st.okInsert p c a = true) : st.insertX p c a = st.insert p c a := by
  unfold Store.okInsert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, hc⟩, _⟩, ha⟩, _⟩ := h
  have hne : ¬ a = some c := by simpa using ha
  unfold Store.insertX
  unfold Store.hasType at hc
  revert hc
  cases st c with
  | none => simp
  | some r =>
    intro hc
    simp only
    cases hk : r.kind with
    | fragment => simp [hk, Kind.type] at hc
    | element _ _ => simp [hne]
    | text _ => simp [hne]
    | comment _ => simp [hne]

theorem foldIns_none {m p : Nat} {a : Option Nat} :
    ∀ (l : List Nat) (st : Store Nat V), st m = none →
      (l.foldl (fun t ch => t.insert p ch a) st) m = none
  | [], _, h => h
  | _ :: l, st, h => by
    simp only [List.foldl_cons]
    exact foldIns_none l _ (insert_none h)

theorem insertX_none {st : Store Nat V} {m p c : Nat} {a : Option Nat} (h : st m = none) :
    st.insertX p c a m = none := by
  unfold Store.insertX
  cases st c with
  | none => exact h
  | some r =>
    simp only
    cases r.kind with
    | fragment => exact foldIns_none _ _ h
    | element _ _ => by_cases e : a = some c <;> simp [e, h, insert_none]
    | text _ => by_cases e : a = some c <;> simp [e, h, insert_none]
    | comment _ => by_cases e : a = some c <;> simp [e, h, insert_none]

/-- The DOM, idealized as an extended renderer (`domX`), satisfies the extended contract
    (sec-annex-d-elements-rext): the contract is not vacuous. -/
def domXLawful {E : Type} : XLawful (domX (V := V) (E := E)) where
  abs s := s.1.1
  inv s := domInv s.1
  create s k hs := by
    have hfresh : s.1.1 s.1.2 = none := hs s.1.2 (Nat.le_refl _)
    have hinv : ∀ kk : Kind V, domInv (s.1.1.alloc s.1.2 kk, s.1.2 + 1) := by
      intro kk m hm
      show s.1.1.alloc s.1.2 kk m = none
      unfold Store.alloc
      have : m ≠ s.1.2 := by simp at hm; omega
      simp only [this, ite_false]
      exact hs m (by simp at hm; omega)
    cases k <;> exact ⟨hfresh, rfl, hinv _⟩
  setText s n t hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  setAttribute s n k v hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  removeAttribute s n k hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  insert s p c a hs hok := ⟨insertX_of_okInsert hok, fun m hm => insertX_none (hs m hm)⟩
  remove s n hs _ := ⟨rfl, fun m hm => detach_none (hs m hm)⟩
  getNodeType s n r _ h := by simp [domX, domRenderer, h]
  getText s n r _ h _ := by simp [domX, domRenderer, h]
  getAttribute s n r k _ h _ := by simp [domX, domRenderer, h]
  hasAttribute s n r k _ h _ := by simp [domX, domRenderer, h]
  getFirstChild s n r _ h _ := by simp [domX, domRenderer, h]
  getLastChild s n r _ h _ := by simp [domX, domRenderer, h]
  getNextSibling s n r _ _ := rfl
  getParent s n r _ h := by simp [domX, domRenderer, h]
  labs s := s.2
  create_lis s k _ := by cases k <;> rfl
  setText_lis _ _ _ _ _ := rfl
  setAttribute_lis _ _ _ _ _ _ := rfl
  removeAttribute_lis _ _ _ _ _ := rfl
  insertX s p c a hs _ := ⟨rfl, rfl, fun m hm => insertX_none (hs m hm)⟩
  remove_lis _ _ _ _ := rfl
  add s n t c l s' hs _ h := by
    simp only [domX, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, hs⟩
  rem s n t c l s' hs _ h := by
    simp only [domX, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, hs⟩
  connectNone s pa a s' hs _ h := by
    simp only [domX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, hs⟩
  connectSome s pa a n s' _ _ h := by
    simp [domX] at h

end SvelteElements.Ext
