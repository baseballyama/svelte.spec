/-
  Annex D.7 (SvelteSSR), work package 00-front-37: content that hydration creates because the server has rendered something else (if.hydrate.mismatch, each.hydrate.count, await.hydrate.mismatch,
  svelte-boundary.hydrate.pending, conformance.profile.hydration).

  `hydrate` claims the nodes of a block only if the server has rendered the same branch. For another branch, and for the items that the server does not have, the reference removes the nodes of the
  server and creates the content as `mount` does (steps 5 and 6 of sec-hydration-repairs): an `{#await}` in it shows its pending fragment in a microtask and not at once, and a boundary with a `pending`
  snippet shows its content. An `{#await}` whose own state differs from that of the server is itself created so.

  * `cuts`: the places of this content, from the nodes of the target and the tree of the machine;
  * `instC`: the creation of `inst` (package 00-front-22), with the flag off at these places; `instC_ok`: what it creates represents the template in the store.
-/
import SvelteSSR.Pkg00Front37Title
import SvelteSSR.Pkg00Front37Idle

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Exp CE Val propEnv scriptEnv closeOn itemOf keysOf)
open SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 (keysOf_nodup)
open SvelteSSR.Pkg00Front24 (NN NCur AOut claimM glue)
open SvelteSSR.Pkg00Front28 (repair)
open SvelteSSR.Pkg00Front26 (awaitL)

set_option autoImplicit false

/-! ## The places -/

/-- The instance of an `{#await}`. -/
def isAwait (pres : List ENd) : Bool := pres.any fun x => x.spec.l = awaitL

mutual
/-- The places in the node at the cursor whose content is created and not claimed: a branch or an item, by the path of the block and its key, or an `{#await}`. -/
def cutsN (M : Markers) (g : Bool) : Nd → NCur → List Path
  | .text _, _ => []
  | .el tag _ _ kids, c =>
    if tag.name = headTag then match c.heads with
      | p :: hs => match claimM (M.opening .head) p with
        | some o => cutsL M false kids ⟨o.2, hs⟩
        | none => []
      | [] => []
    else if special tag.name.toList then cutsL M g kids c
    else match c.here with
      | .el _ _ _ _ cs :: _ => cutsL M false kids ⟨cs, c.heads⟩
      | _ => []
  | .blk b L _ _ _ _ items, c => match b with
    | .each _ _ => match claimM (M.opening .each) c.here with
      | some o => cutsI M L items ⟨o.2, c.heads⟩
      | none => []
    | .ifb x y => match claimM (Pkg00Front24.opens M (.ifb x y) items) c.here with
      | some o => cutsL M false items ⟨o.2, c.heads⟩
      | none => items.map fun n => L ++ [n.key]
  | .item _ _ _ _ kids, c => cutsL M false kids c
  | .inst L _ pres tpl _, c => match claimM (M.opening .comp) c.here with
    | some o => let r := cutsL M false tpl ⟨o.2, c.heads⟩
      if isAwait pres && r.any (fun P => P.length = L.length + 2 && L <+: P) then L :: r else r
    | none => []

/-- `cutsN` of each node. -/
def cutsL (M : Markers) (g : Bool) : List Nd → NCur → List Path
  | [], _ => []
  | n :: ns, c => cutsN M (glue g ns) n c ++ match repair M (glue g ns) n c with
    | some o => cutsL M g ns o.rest
    | none => []

/-- The items of an `{#each}` block: those behind the last one of the server are created. -/
def cutsI (M : Markers) (L : Path) : List Nd → NCur → List Path
  | [], _ => []
  | n :: ns, c =>
    if (claimM M.close c.here).isSome then (n :: ns).map fun n => L ++ [n.key]
    else cutsN M false n c ++ match repair M false n c with
      | some o => cutsI M L ns o.rest
      | none => []
end

/-- The places in the tree `n` of a component on the nodes of a target. -/
def cuts (M : Markers) (n : Nd) (ns : List NN) (hs : List (List NN)) : List Path := match Pkg00Front24.rootAt M ns with
  | some r => cutsN M false n ⟨r.2.2, hs⟩
  | none => []

/-! ## The creation -/

/-- The node at `P` is one of the places, or in the fragment of one. -/
def coldAt (C : List Path) (P : Path) : Bool := C.contains P || C.contains P.dropLast

/-- `f` while the variable `F`, the flag that says that the component is hydrated, is off. -/
def cold (F : CE) (f : Sto → Made Nd) (S : Sto) : Made Nd :=
  let r := f (S.put F ⟨.bool false, none⟩)
  ⟨r.S.put F ⟨.num 1, none⟩, r.evs, r.n.map (markM .trav r.S [F]), F :: (r.ws ++ [F])⟩

mutual
/-- `inst` of package 00-front-22 with the content at the places `C` created as by `mount`. -/
def instC (F : CE) (C : List Path) : Tm → Path → Env → Sto → Made Nd
  | .text e, _, env, S => let x := newRec "" (e.close env) S; ⟨x.1, [], .text x.2, []⟩
  | .el tag as click kids, L, env, S =>
    let a := newAs env as S
    let r := instCL F C kids L 0 env a.1
    ⟨r.S, r.evs, .el (tag.name env) (a.2.map (markM .trav a.1 r.ws).r) (closeOn env click) r.n, r.ws⟩
  | .ifb c a b, L, env, S =>
    let x := newRec "" (c.close env) S
    let k := if x.2.v.v.truthy then 0 else 1
    let r := if x.2.v.v.truthy then instCL F C a (L ++ [0]) 0 env x.1 else instCL F C b (L ++ [1]) 0 env x.1
    ⟨r.S, r.evs, .blk (.ifb a b) L env S.now false ((markM .trav x.1 r.ws).b x.2) [.item k S.now true false r.n], r.ws⟩
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let x := newRec "" e S
    let r := mkKeys (fun k S =>
      let p := putVar ((Blk.each keyed body).var L e k) x.2.v k S
      let r := instCL F C body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1
      ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩) (keysOf keyed x.2.v.v) x.1
    ⟨r.S, r.evs, .blk (.each keyed body) L env S.now false ((markM .trav x.1 r.ws).b x.2) r.n, r.ws⟩
  | .comp props script body, L, env, S =>
    let penv := propEnv env props
    let x := runSc L 0 penv script S
    let r := instCL F C body L 0 (scriptEnv L penv script) x.S
    let m := markM .trav x.S r.ws
    ⟨r.S, x.evs ++ r.evs, .inst L S.now (x.n.1.map m.e) r.n (x.n.2.map m.e), x.ws ++ r.ws⟩

/-- `instC` of a fragment. -/
def instCL (F : CE) (C : List Path) : List Tm → Path → Nat → Env → Sto → Made (List Nd)
  | [], _, _, _, S => ⟨S, [], [], []⟩
  | t :: ts, L, i, env, S =>
    let x := if coldAt C (L ++ [i]) then cold F (inst t (L ++ [i]) env) S else instC F C t (L ++ [i]) env S
    let y := instCL F C ts L (i + 1) env x.S
    ⟨y.S, x.evs ++ y.evs, x.n.map (markM .trav x.S y.ws) :: y.n, x.ws ++ y.ws⟩
end

/-- What is created with the flag off represents the template with the flag on, too: its effects do not read it, or are marked. -/
theorem cold_ok {u : Bool} {F : CE} (hF : IsGet F) {t : Tm} {L : Path} {env : Env} {f : Sto → Made Nd} {S : Sto} (hw : Wf S) (hf : ∀ S, Wf S → MadeOk (At L) (fun S n => Good u S t L env n) S (f S)) :
    MadeOk (At L) (fun S n => Good u S t L env n) S (cold F f S) := by
  have hs : isSrc F = true := by obtain ⟨s, rfl⟩ := hF; rfl
  have k1 := put_step hs (⟨.bool false, none⟩ : V) hw
  obtain ⟨h1, h2, h3⟩ := hf _ (k1.wf hw)
  have hw2 := h1.wf (k1.wf hw)
  have k2 := put_step hs (⟨.num 1, none⟩ : V) hw2
  refine ⟨(k1.trans (h1.trans k2) : Step ([F] ++ _) S _), fun c hc => ?_, good_move (by simp) hw2 k2 (fun c hc => ?_) h3⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl hF
    · rcases List.mem_append.mp hc with hc | hc
      · exact h2 c hc
      · exact .inl (List.mem_singleton.mp hc ▸ hF)
  · exact not_at_get (List.mem_singleton.mp hc ▸ hF)

mutual
/-- What creation makes is good, also with content that is created as by `mount`. -/
theorem instC_ok {u : Bool} {F : CE} (hF : IsGet F) (C : List Path) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), Wf S →
    MadeOk (At L) (fun S n => Good u S t L env n) S (instC F C t L env S)
  | .text e, L, env, S, hw => by
    obtain ⟨h1, h2, _⟩ := newRec_ok hw u "" (e.close env)
    exact ⟨h1, by simp [instC], _, rfl, h2⟩
  | .el tag as click kids, L, env, S, hw => by
    obtain ⟨h1, h2⟩ := newAs_ok (u := u) (env := env) as S hw
    obtain ⟨g1, g2, g3⟩ := instC_okL (u := u) hF C kids L 0 env _ (h1.wf hw)
    exact ⟨h1.trans g1, fun c hc => (g2 c hc).imp id AtF.at, _, _, rfl,
      all2_map h2 fun a r h => ⟨h.1, ri_mark (by simp) (h1.wf hw) g1 h.2 _⟩, g3⟩
  | .ifb c a b, L, env, S, hw => by
    have key := blk_ok (u := u) (b := .ifb a b) (L := L) (e := c.close env) (S0 := S) hw
      (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
      (r := ⟨(instC F C (.ifb c a b) L env S).S, (instC F C (.ifb c a b) L env S).evs,
        [.item (if (newRec "" (c.close env) S).2.v.v.truthy then 0 else 1) S.now true false
          (if (newRec "" (c.close env) S).2.v.v.truthy then instCL F C a (L ++ [0]) 0 env (newRec "" (c.close env) S).1
            else instCL F C b (L ++ [1]) 0 env (newRec "" (c.close env) S).1).n], (instC F C (.ifb c a b) L env S).ws⟩)
      (by
        have hw1 := (newRec_ok hw u "" (c.close env)).1.wf hw
        simp only [Blk.keys, instC]
        split
        · have := item_ok (L := L) (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
            (o := none) (v := (newRec "" (c.close env) S).2.v) (sh := true) (k := 0) (born := S.now)
            (f := instCL F C a (L ++ [0]) 0 env) (var := (Blk.ifb a b).var L (c.close env)) (by simp) (fun S hw => by
              obtain ⟨g1, g2, g3⟩ := instC_okL (u := u) hF C a (L ++ [0]) 0 env S hw; exact ⟨g1, g2, by simpa using g3⟩) hw1 rfl
          simpa [putVar] using this
        · have := item_ok (L := L) (G := fun S k ns => if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns)
            (o := none) (v := (newRec "" (c.close env) S).2.v) (sh := true) (k := 1) (born := S.now)
            (f := instCL F C b (L ++ [1]) 0 env) (var := (Blk.ifb a b).var L (c.close env)) (by simp) (fun S hw => by
              obtain ⟨g1, g2, g3⟩ := instC_okL (u := u) hF C b (L ++ [1]) 0 env S hw; exact ⟨g1, g2, by simpa using g3⟩) hw1 rfl
          simpa [putVar] using this)
    obtain ⟨h1, h2, h3⟩ := key
    exact ⟨h1, h2, _, _, _, _, rfl, h3⟩
  | .each keyed c body, L, env, S, hw => by
    let v0 := (newRec "" (c.close env) S).2.v
    have key := blk_ok (u := u) (b := .each keyed body) (L := L) (e := c.close env) (S0 := S) hw
      (mkKeys_ok (L := L) (sh := true) (var := (Blk.each keyed body).var L (c.close env)) (v := (newRec "" (c.close env) S).2.v)
        (G := fun S k ns => GoodL u S body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) ns)
        (f := fun k S =>
          let p := putVar ((Blk.each keyed body).var L (c.close env) k) v0 k S
          let r := instCL F C body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
          ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩)
        (fun k c hc => var_src hc)
        (fun k ns hw hk hn h => good_moveL (by simp) hw hk (fun c hc ha => hn c hc ha.at) h)
        (fun k S hw => item_ok (fun c hc => var_src hc) (fun S hw => instC_okL hF C body (L ++ [k]) 0 _ S hw) hw rfl)
        _ _ (keysOf_nodup _ _) ((newRec_ok hw u "" (c.close env)).1.wf hw))
    obtain ⟨h1, h2, h3⟩ := key
    exact ⟨h1, h2, _, _, _, _, rfl, h3⟩
  | .comp props script body, L, env, S, hw => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runSc_ok (u := u) (L := L) script 0 (propEnv env props) S hw
    obtain ⟨g1, g2, g3⟩ := instC_okL (u := u) hF C body L 0 (scriptEnv L (propEnv env props) script) _ (h1.wf hw)
    refine ⟨h1.trans g1, fun c hc => ?_, _, _, _, _, rfl, ?_, ?_, ?_, ?_, g3⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inl (h2 c hc)
      · exact (g2 c hc).imp id AtF.at
    · rw [List.map_map]; exact h3
    · rw [List.map_map]; exact h4
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_mark (by simp) (h1.wf hw) g1 (h5 y hy)
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_mark (by simp) (h1.wf hw) g1 (h6 y hy)

theorem instC_okL {u : Bool} {F : CE} (hF : IsGet F) (C : List Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), Wf S →
    MadeOk (AtF L i) (fun S ns => GoodL u S ts L i env ns) S (instCL F C ts L i env S)
  | [], _, _, _, S, _ => ⟨.refl S, by simp [instCL], rfl⟩
  | t :: ts, L, i, env, S, hw => by
    obtain ⟨h1, h2, h3⟩ : MadeOk (At (L ++ [i])) (fun S n => Good u S t (L ++ [i]) env n) S (if coldAt C (L ++ [i]) then cold F (inst t (L ++ [i]) env) S else instC F C t (L ++ [i]) env S) := by
      split
      · exact cold_ok hF hw (fun S hw => inst_ok t _ env S hw)
      · exact instC_ok hF C t _ env S hw
    obtain ⟨g1, g2, g3⟩ := instC_okL (u := u) hF C ts L (i + 1) env _ (h1.wf hw)
    refine ⟨h1.trans g1, fun c hc => ?_, _, _, rfl, good_move (by simp) (h1.wf hw) g1 (fun c hc ha => ?_) h3, g3⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact (h2 c hc).imp id At.frag
      · exact (g2 c hc).imp id AtF.next
    · rcases g2 c hc with h | h
      · exact not_at_get h ha
      · exact at_sib ha h
end

mutual
/-- It does not wait for a commit. -/
theorem pends_instC (F : CE) (C : List Path) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), (instC F C t L env S).n.pends = false
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by simp only [instC, Nd.pends]; exact pends_instCL F C kids L 0 env _
  | .ifb c a b, L, env, S => by
    simp only [instC, Nd.pends, pendsL, Bool.false_or, Bool.or_false]
    split
    · exact pends_instCL F C a _ 0 env _
    · exact pends_instCL F C b _ 0 env _
  | .each keyed c body, L, env, S => by
    simp only [instC, Nd.pends, Bool.false_or]
    exact pends_keys (fun k S => by simp only [Nd.pends]; exact pends_instCL F C body _ 0 _ _) _ _
  | .comp props script body, L, env, S => by simp only [instC, Nd.pends]; exact pends_instCL F C body L 0 _ _

theorem pends_instCL (F : CE) (C : List Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), pendsL (instCL F C ts L i env S).n = false
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by 
    have h : (if coldAt C (L ++ [i]) then cold F (inst t (L ++ [i]) env) S else instC F C t (L ++ [i]) env S).n.pends = false := by
      split
      · show ((inst t (L ++ [i]) env (S.put F ⟨.bool false, none⟩)).n.map _).pends = false
        rw [pends_map]; exact pends_inst t _ env _
      · exact pends_instC F C t _ env S
    simp only [instCL, pendsL, pends_map, h, pends_instCL F C ts, Bool.or_self]
end

end SvelteSSR.Pkg00Front37
