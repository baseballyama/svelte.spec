/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": a renderer with neither `embed` nor `host` shows the content that is
  rendered with it (renderer.interface.operations: "MUST be usable for content that does not cross renderers").

  `usable` (`Object.lean`) is relative to a run of the reference that is assumed to complete. `usable_shows` has no such assumption:
  for every renderer that satisfies the contract and whose `addEventListener` does not throw, the whole life of any content on its object
  completes, reads only required methods, and the target shows the last template, and nothing after the unmount.
-/
import SvelteElements.Pkg22CustomRenderers08Object

namespace SvelteElements.Pkg22CustomRenderers08.Object

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option autoImplicit false

/-! ## The operations create no node -/

section
variable {V : Type} {st : Store Nat V} {len : Nat}

theorem fresh_upd (h : Fresh st len) (n : Nat) (f : Rec Nat V → Rec Nat V) : Fresh (st.upd n f) len := fun j hj => by
  by_cases e : j = n
  · subst e; rw [upd_at, h j hj]; rfl
  · rw [upd_ne _ _ _ _ e]; exact h j hj

theorem fresh_detach (h : Fresh st len) (c : Nat) : Fresh (st.detach c) len := by
  unfold Store.detach; split
  · exact fresh_upd (fresh_upd h _ _) _ _
  · exact h

theorem fresh_insert (h : Fresh st len) (p c : Nat) (a : Option Nat) : Fresh (st.insert p c a) len :=
  fresh_upd (fresh_upd (fresh_detach h c) _ _) _ _

theorem fresh_fold (p : Nat) (a : Option Nat) : ∀ (cs : List Nat) (st : Store Nat V), Fresh st len → Fresh (cs.foldl (fun t ch => t.insert p ch a) st) len
  | [], _, h => h
  | x :: xs, _, h => fresh_fold p a xs _ (fresh_insert h p x a)

theorem fresh_insertX (h : Fresh st len) (p c : Nat) (a : Option Nat) : Fresh (st.insertX p c a) len := by
  unfold Store.insertX
  cases st c with
  | none => exact h
  | some r =>
    dsimp only
    cases r.kind with
    | fragment => exact fresh_fold p a _ _ h
    | _ => dsimp only; split; exact h; exact fresh_insert h p c a

theorem fresh_alloc (h : Fresh st len) (k : Kind V) : Fresh (st.alloc len k) (len + 1) := fun j hj => by
  rw [alloc_ne _ _ _ _ (by omega : j ≠ len)]; exact h j (by omega)

theorem has_lt (h : Fresh st len) {x : Nat} {ts : List NodeType} (hx : st.hasType x ts = true) : x < len :=
  Nat.lt_of_not_le fun e => hasType_some hx (h x e)

end

/-! ## The outcomes of a renderer that does not throw -/

theorem env_some {N : Type} {env : List N} {x : Nat} (h : x < env.length) : ∃ n, env[x]? = some n := ⟨env[x], List.getElem?_eq_getElem h⟩

/-- When the reference runs the program of mounts and updates with `n` calls that return, then a renderer whose `addEventListener` does not throw makes `n` calls that
    return: it does not stop before. -/
theorem trace_ok {S N E : Type} [DecidableEq N] (R : XRenderer String S N E) (ko : S → N → Kind String)
    (hadd : ∀ n t c l s, ∃ s', R.addEventListener n t c l s = .ok s') {b : Nat} :
    ∀ (p : XProg String E), Pkg18SsrHydration06Doc.Upd b p → ∀ (s : S) (env : List N) (B : XRef String) (n : Nat) (q : XRef String × Nat × Option E),
      Fresh B.1 env.length → execRefX p B env.length (List.replicate n .ok) = some (q.1, q.2.1, q.2.2, []) →
        (execX R ko p s env).tr = List.replicate n .ok ∧ q.2.2 = none
  | .done, _, s, env, B, n, q, _, h => by
    simp only [execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, h3, h4⟩ := h
    exact ⟨by rw [h4]; rfl, h3.symm⟩
  | .create k next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    have := trace_ok R ko hadd next hu.2 (R.create k s).2 (env ++ [(R.create k s).1]) (B.1.alloc env.length k.kind, B.2) n q
      (by simpa using fresh_alloc hf k.kind) (by simpa using h)
    simpa only [execX] using this
  | .setText x t next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    split at h
    · rename_i hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx)
      simp only [execX, hm]
      exact trace_ok R ko hadd next hu _ env _ n q (fresh_upd hf _ _) h
    · cases h
  | .setAttribute x k v next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    split at h
    · rename_i hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx)
      simp only [execX, hm]
      exact trace_ok R ko hadd next hu _ env _ n q (fresh_upd hf _ _) h
    · cases h
  | .removeAttribute x k next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    split at h
    · rename_i hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx)
      simp only [execX, hm]
      exact trace_ok R ko hadd next hu _ env _ n q (fresh_upd hf _ _) h
    · cases h
  | .insert p x a next, hu, s, env, B, n, q, hf, h => by
    obtain ⟨_, rfl, hu⟩ := hu
    simp only [execRefX] at h
    split at h
    · rename_i hx
      unfold Store.okInsertX at hx
      simp only [Bool.and_eq_true] at hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx.1.1.1.1)
      obtain ⟨m', hm'⟩ := env_some (has_lt hf hx.1.1.1.2)
      simp only [execX, hm, hm', optNode]
      exact trace_ok R ko hadd next hu _ env _ n q (fresh_insertX hf _ _ _) h
    · cases h
  | .remove x next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    split at h
    · rename_i hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx)
      simp only [execX, hm]
      exact trace_ok R ko hadd next hu _ env _ n q (fresh_detach hf _) h
    · cases h
  | .addListener x t c l next, hu, s, env, B, n, q, hf, h => by
    simp only [execRefX] at h
    split at h
    · rename_i hx
      obtain ⟨m, hm⟩ := env_some (has_lt hf hx)
      cases n with
      | zero => simp at h
      | succ n =>
        simp only [List.replicate_succ] at h
        obtain ⟨s', hs⟩ := hadd m t c l s
        obtain ⟨h1, h2⟩ := trace_ok R ko hadd next hu s' env (B.1, B.2 ++ [(x, t, c, l)]) n q hf h
        simp only [execX, hm, hs, h1, List.replicate_succ]
        exact ⟨trivial, h2⟩
    · cases h
  | .getNodeType _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getText _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getAttribute _ _ _, h, _, _, _, _, _, _, _ => h.elim
  | .hasAttribute _ _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getFirstChild _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getLastChild _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getNextSibling _ _, h, _, _, _, _, _, _, _ => h.elim
  | .getParent _ _, h, _, _, _, _, _, _, _ => h.elim
  | .removeListener _ _ _ _ _, h, _, _, _, _, _, _, _ => h.elim
  | .connect _ _ _, h, _, _, _, _, _, _, _ => h.elim
  | .raise _, h, _, _, _, _, _, _, _ => h.elim
  | .boundary _ _ _, h, _, _, _, _, _, _, _ => h.elim

/-! ## The reference completes -/

theorem has_all {st : Store Nat String} {x : Nat} {r : Rec Nat String} (h : st x = some r) : st.hasType x [.fragment, .element, .text, .comment] = true := by
  unfold Store.hasType; rw [h]; cases r with | mk k _ _ => cases k <;> rfl

/-- Removing all children of a node, one after the other, leaves it empty. -/
theorem unmount_ref {E : Type} (p : Nat) (rp : Rec Nat String) (τ : List (Out String E)) : ∀ (rs : List Nat) (B : XRef String) (len : Nat),
    B.1 p = some { rp with children := rs } → rs.Nodup → p ∉ rs → (∀ x ∈ rs, ∃ r, B.1 x = some r ∧ r.parent = some p) →
      ∃ B', execRefX (unmountProg rs) B len τ = some (B', len, none, τ) ∧ B'.1 p = some { rp with children := [] }
  | [], B, len, hp, _, _, _ => ⟨B, rfl, hp⟩
  | x :: rs, B, len, hp, hn, hpn, hx => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    simp only [List.mem_cons, not_or] at hpn
    obtain ⟨r, hr, hq⟩ := hx x (by simp)
    have e : B.1.remove x = (B.1.upd p fun r => { r with children := eraseN x r.children }).upd x fun r => { r with parent := none } := by
      unfold Store.remove Store.detach
      obtain ⟨k, cs, q⟩ := r
      dsimp only at hq; subst hq
      rw [hr]
    simp only [unmountProg, execRefX, has_all hr, ↓reduceIte]
    refine unmount_ref p rp τ rs (B.1.remove x, B.2) len ?_ n2 hpn.2 fun y hy => ?_
    · dsimp only
      rw [e, upd_ne _ _ _ _ hpn.1, upd_at, hp]; simp [eraseN]
    · obtain ⟨r', hr', hq'⟩ := hx y (by simp [hy])
      refine ⟨r', ?_, hq'⟩
      dsimp only
      rw [e, upd_ne _ _ _ _ (fun h : y = x => n1 (h ▸ hy)), upd_ne _ _ _ _ (fun h : y = p => hpn.2 (h ▸ hy))]
      exact hr'

/-- What a target shows that has the kind `k` and the children `ts`. -/
def shown (k : NewKind) (ts : List (ATree String)) : ATree String := match k with
  | .element name => .elem name [] ts
  | _ => .frag ts

theorem view_target {st : Store Nat String} {k : NewKind} (hk : (k.kind (V := String)).type = .element ∨ (k.kind (V := String)).type = .fragment) {p : Nat} {rs : List Nat}
    {ts : List (ATree String)} {f : Nat} (hp : st p = some ⟨k.kind, rs, none⟩) (hv : rs.mapM (st.view f) = some ts) : st.view (f + 1) p = some (shown k ts) := by
  cases k with
  | fragment => simp [Store.view, hp, NewKind.kind, hv, shown]
  | element name => simp [Store.view, hp, NewKind.kind, hv, shown]
  | text t => simp [NewKind.kind, Kind.type] at hk
  | comment t => simp [NewKind.kind, Kind.type] at hk

/-- **The reference runs the whole life of content**, with as many calls of `addEventListener` as elements get listeners, and shows the last template in the target. -/
theorem life_ref {E : Type} (target : NewKind) (hk : (target.kind (V := String)).type = .element ∨ (target.kind (V := String)).type = .fragment)
    (first : List INode) (rest : List (List INode)) (gone : Bool) : ∃ (B : XRef String) (len : Nat),
      execRefX (life target first rest gone : XProg String E) (Store.empty, []) 0 (List.replicate (evRun first rest 1) .ok) = some (B, len, none, []) ∧ 0 < len ∧
        ∃ d, ∀ f, d ≤ f → ∃ ts, B.1.view f 0 = some (shown target ts) ∧ AEqL ts (if gone then [] else aTL (stripL (lastOr first rest))) := by
  have hp : (Store.empty.alloc 0 target.kind : Store Nat String) 0 = some { (⟨target.kind, [], none⟩ : Rec Nat String) with children := [] } := by simp [Store.alloc]
  have hf : Fresh (Store.empty.alloc 0 target.kind : Store Nat String) 1 := fresh_alloc (len := 0) (fun _ _ => rfl) _
  let k : Nat → XProg String E := fun _ =>
    if gone then unmountProg ((resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).1.map PN.pos) else .done
  obtain ⟨B1, h1, h2, _⟩ := inv_mount 0 first 1 (fun len' => updChain 0 (pnOfL first 1) rest len' k) ((Store.empty.alloc 0 target.kind, []) : XRef String)
    (List.replicate (evChain (pnOfL first 1) rest (1 + sizeL (stripL first))) .ok ++ []) ⟨target.kind, [], none⟩ [] hp hk (by omega) .nil (by simp) hf
  obtain ⟨B2, g1, g2, g3, _⟩ := chain_ref 0 rest (pnOfL first 1) 1 (1 + sizeL (stripL first)) k B1 [] ⟨target.kind, [], none⟩ [] h2
  rw [iOfL_pnOfL] at g3
  have run : execRefX (life target first rest gone : XProg String E) (Store.empty, []) 0 (List.replicate (evRun first rest 1) .ok) =
      execRefX (k (resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).2) B2 (resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).2 [] := by
    rw [← g1, ← h1]
    unfold life evRun
    simp only [execRefX]
    rw [rep_add, List.append_nil]
    rfl
  rw [run]
  generalize hq : resChain (pnOfL first 1) rest (1 + sizeL (stripL first)) = q at g2 g3 ⊢
  have hpar := g2.parent
  simp only [List.nil_append] at hpar
  have hlen : 0 < q.2 := by have := g2.base_le; omega
  cases gone with
  | false =>
    refine ⟨B2, q.2, by simp [k, execRefX], hlen, ?_⟩
    obtain ⟨d, hd⟩ := inv_view _ _ _ _ _ _ _ g2
    refine ⟨d + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨ts, t1, t2⟩ := hd f (by omega)
    exact ⟨ts, view_target hk hpar t1, by rw [g3] at t2; simpa using t2⟩
  | true =>
    have hmem : ∀ x ∈ q.1.map PN.pos, x ∈ posL q.1 := fun x hx => map_pos_sub q.1 x hx
    obtain ⟨B3, u1, u2⟩ := unmount_ref (E := E) 0 ⟨target.kind, [], none⟩ [] (q.1.map PN.pos) B2 q.2 hpar ((map_pos_sublist q.1).nodup g2.nodup)
      (fun hx => by have := g2.ge 0 (hmem 0 hx); omega) (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, r1, r2, _⟩ := laysP_rec t (laysPL_mem g2.lays ht)
        exact ⟨r, r1, r2⟩)
    refine ⟨B3, q.2, by simp only [k, hq, ↓reduceIte]; exact u1, hlen, 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact ⟨[], view_target hk u2 (by simp), by simp [AEqL]⟩

/-! ## The requirement -/

/-- The kinds of the nodes of connections do not matter to a program without a connection. -/
theorem kinds_irrelevant {S N E : Type} [DecidableEq N] (R : XRenderer String S N E) (ko ko' : S → N → Kind String) {b : Nat} :
    ∀ (p : XProg String E), Pkg18SsrHydration06Doc.Upd b p → ∀ (s : S) (env : List N), execX R ko p s env = execX R ko' p s env
  | .done, _, _, _ => rfl
  | .create k next, h, s, env => kinds_irrelevant R ko ko' next h.2 _ _
  | .setText x _ next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h
    simp only [execX]; cases env[x]? <;> simp [ih]
  | .setAttribute x _ _ next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h
    simp only [execX]; cases env[x]? <;> simp [ih]
  | .removeAttribute x _ next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h
    simp only [execX]; cases env[x]? <;> simp [ih]
  | .insert p x a next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h.2.2
    simp only [execX, ih]
  | .remove x next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h
    simp only [execX]; cases env[x]? <;> simp [ih]
  | .addListener x t c l next, h, s, env => by
    have ih := kinds_irrelevant R ko ko' next h
    simp only [execX, ih]
  | .getNodeType _ _, h, _, _ => h.elim
  | .getText _ _, h, _, _ => h.elim
  | .getAttribute _ _ _, h, _, _ => h.elim
  | .hasAttribute _ _ _, h, _, _ => h.elim
  | .getFirstChild _ _, h, _, _ => h.elim
  | .getLastChild _ _, h, _, _ => h.elim
  | .getNextSibling _ _, h, _, _ => h.elim
  | .getParent _ _, h, _, _ => h.elim
  | .removeListener _ _ _ _ _, h, _, _ => h.elim
  | .connect _ _ _, h, _, _ => h.elim
  | .raise _, h, _, _ => h.elim
  | .boundary _ _ _, h, _, _ => h.elim

/-- The part of `life` after the creation of the target. -/
theorem life_upd {E : Type} (first : List INode) (rest : List (List INode)) (gone : Bool) :
    Pkg18SsrHydration06Doc.Upd 1 (runProg 0 first rest 1 fun _ =>
      if gone then unmountProg ((resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).1.map PN.pos) else .done : XProg String E) := by
  refine Pkg18SsrHydration06Doc.upd_runProg 0 first rest _ fun l _ => ?_
  split
  · exact upd_unmount _
  · trivial

/-- **A renderer with neither `embed` nor `host` is usable for content that does not cross renderers** (renderer.interface.operations). Let `R` be any renderer that
    satisfies the contract of sec-renderer-objects and whose `addEventListener` returns, and `O` its object, whose `embed` and `host` are undefined; the other
    properties of `O` are arbitrary. For every content, given by the templates that a mount and the updates show (blocks switch, items are added, moved and
    removed), the run on `O` that creates the target, mounts, updates and (when `gone`) unmounts

    * reads only required methods of the table, so neither `embed` nor `host`;
    * stops at its end, without an exception and without a call that fails;
    * leaves the last template in the target, or nothing after the unmount. -/
theorem usable_shows {S N E : Type} [DecidableEq N] (R : XRenderer String S N E) (L : XLawful R) (other : Obj String S N E)
    (hno : other "embed" = none ∧ other "host" = none) (hadd : ∀ n t c l s, ∃ s', R.addEventListener n t c l s = .ok s') (sd : Side)
    (target : NewKind) (hk : (target.kind (V := String)).type = .element ∨ (target.kind (V := String)).type = .fragment)
    (first : List INode) (rest : List (List INode)) (gone : Bool) (s : S) (hs : L.inv s) (hl : L.labs s = []) :
    ofR R other "embed" = none ∧ ofR R other "host" = none ∧
    let r := execO (ofR R other) sd (koOf L) (life target first rest gone) s []
    (∀ q ∈ r.2, q ∈ required ∧ q ≠ "embed" ∧ q ≠ "host") ∧ r.1.stop = none ∧
    ∃ n0, r.1.env[0]? = some n0 ∧ ∃ d, ∀ f, d ≤ f → ∃ ts, (L.abs r.1.st).view f n0 = some (shown target ts) ∧
      AEqL ts (if gone then [] else aTL (stripL (lastOr first rest))) := by
  obtain ⟨B, len, h1, h2, d, h3⟩ := life_ref (E := E) target hk first rest gone
  have hc : NoConnect (life target first rest gone : XProg String E) := content_no_connect target first rest gone
  have tr : (execX R (koOf L) (life target first rest gone) s []).tr = List.replicate (evRun first rest 1) .ok := by
    have hr : execRefX (runProg 0 first rest 1 fun _ =>
        if gone then unmountProg ((resChain (pnOfL first 1) rest (1 + sizeL (stripL first))).1.map PN.pos) else .done : XProg String E)
        (Store.empty.alloc 0 target.kind, []) 1 (List.replicate (evRun first rest 1) .ok) = some (B, len, none, []) := h1
    exact (trace_ok R (koOf L) hadd _ (life_upd first rest gone) (R.create target s).2 [(R.create target s).1] (Store.empty.alloc 0 target.kind, []) _ (B, len, none)
      (fresh_alloc (len := 0) (fun _ _ => rfl) _) hr).1
  have hu := usable R L other hno sd target first rest gone s hs hl B len none (by
    rw [object_run R other sd (koOf L) _ hc s [], tr]; exact h1)
  obtain ⟨u1, u2, u3, u4, u5, u6, _⟩ := hu
  refine ⟨u1, u2, u3, u4, ?_⟩
  obtain ⟨n0, hn⟩ := env_some (env := (execO (ofR R other) sd (koOf L) (life target first rest gone) s []).1.env) (x := 0) (by rw [u5]; exact h2)
  refine ⟨n0, hn, d, fun f hf => ?_⟩
  obtain ⟨ts, t1, t2⟩ := h3 f hf
  exact ⟨ts, (u6 0 n0 hn f).trans t1, t2⟩

/-- The renderer of the executable satisfies the hypotheses: the programs of the generated tests `object-*` complete and show their templates. -/
theorem usable_domT (first : List INode) (rest : List (List INode)) (gone : Bool) :
    let r := execO (ofR (domT (E := Empty)) fun _ => none) .embed (fun _ _ => .fragment) (life .fragment first rest gone) ((Store.empty, 0), []) []
    (∀ q ∈ r.2, q ∈ required ∧ q ≠ "embed" ∧ q ≠ "host") ∧ r.1.stop = none ∧
    ∃ n0, r.1.env[0]? = some n0 ∧ ∃ d, ∀ f, d ≤ f → ∃ ts, r.1.st.1.1.view f n0 = some (.frag ts) ∧
      AEqL ts (if gone then [] else aTL (stripL (lastOr first rest))) := by
  have hc : NoConnect (life .fragment first rest gone : XProg String Empty) := content_no_connect .fragment first rest gone
  have h := usable_shows (domX (V := String) (E := Empty)) domXLawful (fun _ => none) ⟨rfl, rfl⟩ (fun n t c l s => ⟨_, rfl⟩) .embed .fragment (.inr rfl) first rest gone
    ((Store.empty, 0), []) (fun _ _ => rfl) rfl
  rw [domT_eq]
  dsimp only
  refine ⟨(reads_listed _ .embed _ _ _ []).2 hc, ?_⟩
  have h := h.2.2.2
  rw [object_run _ _ _ _ _ hc] at h ⊢
  have e : execX (domX (V := String) (E := Empty)) (fun _ _ => Kind.fragment) (life .fragment first rest gone) ((Store.empty, 0), []) [] =
      execX (domX (V := String) (E := Empty)) (koOf (domXLawful (V := String) (E := Empty))) (life .fragment first rest gone) ((Store.empty, 0), []) [] :=
    kinds_irrelevant _ _ _ _ (life_upd first rest gone) _ _
  rw [e]
  exact h

end SvelteElements.Pkg22CustomRenderers08.Object
