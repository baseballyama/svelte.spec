/-
  Annex D.12 (SvelteElements), package "06-props-11": the paths of the events. Every statement that
  the machine of `SvelteRender/Rows1016Machine.lean` or a server render (`srv`) logs belongs to a
  component element of the template (`machine_ok`, `srv_ok`), so the instance whose `$host()` the log
  records exists (`recAt_some`); and the log of a mount has the statements of the root script
  (`mount_script`).
-/
import SvelteElements.Pkg06Props11
import SvelteElements.Pkg19CustomElements06Reqs

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg06Props11

open SvelteElements SvelteElements.CE SvelteElements.Pkg19CustomElements06
open SvelteRender.Comp (Path CMap Tmpl Stmt Ev)
open SvelteRender.Upd (MS MNode mountM setM flushM unmountM MReach Op instM instLM selM stmtM
  scriptM markN markL destroyN destroyL destroyBr travN travL runN runL keeps)

variable {K W V : Type}

/-! ## Nodes at paths -/

/-- The nodes below a node of a template, by position. -/
def tKids : Tmpl K W → List (Tmpl K W)
  | .comp _ b => b
  | .slot _ alts => alts

/-- The node at a path below a node. -/
def tAt : Tmpl K W → Path → Option (Tmpl K W)
  | t, [] => some t
  | t, i :: c => match (tKids t)[i]? with
    | some t' => tAt t' c
    | none => none

theorem tAt_child : ∀ (p : Path) (R t : Tmpl K W) (i : Nat), tAt R p = some t →
    tAt R (p ++ [i]) = (tKids t)[i]?
  | [], R, t, i, h => by
    simp only [tAt, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, tAt]
    split <;> simp_all
  | j :: p, R, t, i, h => by
    simp only [tAt] at h
    simp only [List.cons_append, tAt]
    split at h
    · exact tAt_child p _ t i h
    · cases h

theorem eraseL_eq : ∀ b : List (HT K W V), eraseL b = b.map erase
  | [] => rfl
  | t :: ts => by simp [eraseL, eraseL_eq ts]

theorem tKids_erase (t : HT K W V) : tKids (erase t) = (kidsOf t).map erase := by
  cases t <;> simp [erase, tKids, kidsOf, eraseL_eq]

/-- An instance has a props record: the path of a component element of the erased template is a path
    of `recAt`. -/
theorem recAt_some (u : HV V) : ∀ (c : Path) (t : HT K W V) (cur : Rec V) {S : List (Stmt K W)} {b : List (Tmpl K W)},
    tAt (erase t) c = some (.comp S b) → ∃ r, recAt u t cur c = some r
  | [], t, cur, S, b, h => by
    cases t with
    | comp a S' b' => exact ⟨cur, rfl⟩
    | slot s alts => simp [tAt, erase] at h
  | i :: c, t, cur, S, b, h => by
    simp only [tAt, tKids_erase, List.getElem?_map] at h
    simp only [recAt]
    cases hk : (kidsOf t)[i]? with
    | none => rw [hk] at h; cases h
    | some t' => rw [hk] at h; exact recAt_some u c t' _ h

/-! ## The machine -/

/-- There is a component element at the path. -/
def Ok (R : Tmpl K W) (c : Path) : Prop := ∃ S b, tAt R c = some (.comp S b)

/-- An event is the removal of nodes, or a statement of an instance of the template. -/
def EvOk (R : Tmpl K W) (e : Ev K W) : Prop := phaseOf e = none ∨ Ok R e.pos.1

mutual
/-- The effects belong to instances of the template, and the alternatives of a block effect are those
    of its slot. -/
def NOk (R : Tmpl K W) : MNode K W → Prop
  | .user c _ _ _ _ _ => Ok R c
  | .block _ c _ alts _ _ _ kids => (∀ (a : Nat) t, alts[a]? = some t → tAt R (c ++ [a]) = some t) ∧ NOkL R kids

/-- `NOk` of the children. -/
def NOkL (R : Tmpl K W) : List (MNode K W) → Prop
  | [] => True
  | n :: ns => NOk R n ∧ NOkL R ns
end

theorem NOkL_append {R : Tmpl K W} : ∀ {a b : List (MNode K W)}, NOkL R a → NOkL R b → NOkL R (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, NOkL_append h2 h⟩

/-- `EvOk` of every event. -/
def EvsOk (R : Tmpl K W) (evs : List (Ev K W)) : Prop := ∀ e ∈ evs, EvOk R e

theorem EvsOk.nil {R : Tmpl K W} : EvsOk R [] := fun _ h => by cases h

theorem EvsOk.append {R : Tmpl K W} {a b : List (Ev K W)} (h1 : EvsOk R a) (h2 : EvsOk R b) :
    EvsOk R (a ++ b) := fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem EvsOk.one {R : Tmpl K W} {e : Ev K W} (h : EvOk R e) : EvsOk R [e] := by
  intro e' he; rw [List.mem_singleton.mp he]; exact h

theorem EvsOk.cons {R : Tmpl K W} {e : Ev K W} {a : List (Ev K W)} (h : EvOk R e) (h2 : EvsOk R a) :
    EvsOk R (e :: a) := (EvsOk.one h).append h2

section machine
variable [DecidableEq K] {R : Tmpl K W}

theorem scriptM_ok (c : Path) (i : Nat) (hc : Ok R c) : ∀ (S : List (Stmt K W)) (r : Nat) (store : SvelteRender.Upd.Store K W),
    EvsOk R (scriptM c i r store S).2.1 ∧ NOkL R (scriptM c i r store S).2.2
  | [], _, _ => ⟨.nil, trivial⟩
  | s :: ss, r, store => by
    have h1 : EvsOk R (stmtM c i r store s).2.1 ∧ NOkL R (stmtM c i r store s).2.2 := by
      cases s <;> first
        | exact ⟨.nil, trivial⟩
        | exact ⟨.one (.inr hc), trivial⟩
        | exact ⟨.nil, hc, trivial⟩
    obtain ⟨h2, h3⟩ := scriptM_ok c i hc ss (r + 1) (stmtM c i r store s).1
    exact ⟨h1.1.append h2, NOkL_append h1.2 h3⟩

mutual
theorem instM_ok (src : Nat → Option Nat) : ∀ (t : Tmpl K W) (cur : Option Nat) (p : Path) (store : SvelteRender.Upd.Store K W),
    tAt R p = some t → EvsOk R (instM src cur p t store).2.1 ∧ NOkL R (instM src cur p t store).2.2
  | .comp S b, cur, p, store, h => by
    simp only [instM]
    obtain ⟨a1, a2⟩ := scriptM_ok p store.length ⟨S, b, h⟩ S 0 (store ++ [⟨cur, none⟩])
    obtain ⟨b1, b2⟩ := instLM_ok src b (some store.length) p 0 (scriptM p store.length 0 (store ++ [⟨cur, none⟩]) S).1
      (fun k t' hk => by rw [tAt_child p R _ _ h, Nat.zero_add]; exact hk)
    exact ⟨a1.append b1, NOkL_append b2 a2⟩
  | .slot s alts, cur, p, store, h => by
    simp only [instM]
    have ha : ∀ (a : Nat) t, alts[a]? = some t → tAt R (p ++ [a]) = some t := fun a t' hk => by
      rw [tAt_child p R _ _ h]; exact hk
    obtain ⟨a1, a2⟩ := selM_ok src alts cur p (src s) 0 store (fun k t' hk => by rw [Nat.zero_add]; exact ha k t' hk)
    exact ⟨a1, ⟨ha, a2⟩, trivial⟩

theorem instLM_ok (src : Nat → Option Nat) : ∀ (b : List (Tmpl K W)) (cur : Option Nat) (p : Path) (i : Nat)
    (store : SvelteRender.Upd.Store K W), (∀ (k : Nat) t, b[k]? = some t → tAt R (p ++ [i + k]) = some t) →
    EvsOk R (instLM src cur p i b store).2.1 ∧ NOkL R (instLM src cur p i b store).2.2
  | [], _, _, _, _, _ => ⟨.nil, trivial⟩
  | t :: ts, cur, p, i, store, h => by
    simp only [instLM]
    obtain ⟨a1, a2⟩ := instM_ok src t cur (p ++ [i]) store (h 0 t rfl)
    obtain ⟨b1, b2⟩ := instLM_ok src ts cur p (i + 1) (instM src cur (p ++ [i]) t store).1
      (fun k t' hk => by rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) t' hk)
    exact ⟨a1.append b1, NOkL_append a2 b2⟩

theorem selM_ok (src : Nat → Option Nat) : ∀ (alts : List (Tmpl K W)) (cur : Option Nat) (p : Path)
    (key : Option Nat) (i : Nat) (store : SvelteRender.Upd.Store K W),
    (∀ (k : Nat) t, alts[k]? = some t → tAt R (p ++ [i + k]) = some t) →
    EvsOk R (selM src cur p key i alts store).2.1 ∧ NOkL R (selM src cur p key i alts store).2.2
  | [], _, _, _, _, _, _ => ⟨.nil, trivial⟩
  | t :: ts, cur, p, key, i, store, h => by
    simp only [selM]
    split
    · exact instM_ok src t cur (p ++ [i]) store (h 0 t rfl)
    · exact selM_ok src ts cur p key (i + 1) store
        (fun k t' hk => by rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) t' hk)
end

mutual
theorem markN_ok (i : Nat) : ∀ n : MNode K W, NOk R n → NOk R (markN i n)
  | .user .., h => h
  | .block _ _ _ _ _ _ _ kids, ⟨h1, h2⟩ => ⟨h1, markL_ok i kids h2⟩

theorem markL_ok (i : Nat) : ∀ ns : List (MNode K W), NOkL R ns → NOkL R (markL i ns)
  | [], _ => trivial
  | n :: ns, ⟨h1, h2⟩ => ⟨markN_ok i n h1, markL_ok i ns h2⟩
end

mutual
theorem destroyN_ok : ∀ n : MNode K W, NOk R n → EvsOk R (destroyN n)
  | .user c r _ _ _ td, h => by
    simp only [destroyN]; split
    · exact .one (.inr h)
    · exact .nil
  | .block _ _ _ _ _ _ _ kids, ⟨_, h2⟩ => by simp only [destroyN]; exact destroyL_ok kids h2

theorem destroyL_ok : ∀ ns : List (MNode K W), NOkL R ns → EvsOk R (destroyL ns)
  | [], _ => .nil
  | n :: ns, ⟨h1, h2⟩ => by simp only [destroyL]; exact (destroyN_ok n h1).append (destroyL_ok ns h2)
end

theorem destroyBr_ok (c : Path) (k : Option Nat) (ns : List (MNode K W)) (h : NOkL R ns) :
    EvsOk R (destroyBr c k ns) := by
  unfold destroyBr; split
  · exact .cons (.inl rfl) (destroyL_ok ns h)
  · exact destroyL_ok ns h

mutual
theorem travN_ok (src : Nat → Option Nat) : ∀ (n : MNode K W) (store : SvelteRender.Upd.Store K W), NOk R n →
    EvsOk R (travN src n store).2.1 ∧ NOk R (travN src n store).2.2
  | .user .., _, h => by simp only [travN]; exact ⟨.nil, h⟩
  | .block s c ctx alts d key bkey kids, store, ⟨h1, h2⟩ => by
    simp only [travN]
    obtain ⟨a1, a2⟩ := travL_ok src kids store h2
    split
    · split
      · exact ⟨a1, h1, a2⟩
      · obtain ⟨b1, b2⟩ := selM_ok src alts ctx c (src s) 0 store
          (fun k t hk => by rw [Nat.zero_add]; exact h1 k t hk)
        exact ⟨b1.append (destroyBr_ok c bkey kids h2), h1, b2⟩
    · exact ⟨a1, h1, a2⟩

theorem travL_ok (src : Nat → Option Nat) : ∀ (ns : List (MNode K W)) (store : SvelteRender.Upd.Store K W), NOkL R ns →
    EvsOk R (travL src ns store).2.1 ∧ NOkL R (travL src ns store).2.2
  | [], _, _ => ⟨.nil, trivial⟩
  | n :: ns, store, ⟨h1, h2⟩ => by
    simp only [travL]
    obtain ⟨a1, a2⟩ := travN_ok src n store h1
    obtain ⟨b1, b2⟩ := travL_ok src ns (travN src n store).1 h2
    exact ⟨a1.append b1, a2, b2⟩
end

mutual
theorem runN_ok : ∀ n : MNode K W, NOk R n → EvsOk R (runN n).1 ∧ NOk R (runN n).2
  | .user c r k d ran td, h => by
    simp only [runN]; split
    · refine ⟨?_, h⟩
      dsimp only; split
      · exact .one (.inr h)
      · exact .nil
    · exact ⟨.nil, h⟩
  | .block _ _ _ _ _ _ _ kids, ⟨h1, h2⟩ => by
    simp only [runN]
    obtain ⟨a1, a2⟩ := runL_ok kids h2
    exact ⟨a1, h1, a2⟩

theorem runL_ok : ∀ ns : List (MNode K W), NOkL R ns → EvsOk R (runL ns).1 ∧ NOkL R (runL ns).2
  | [], _ => ⟨.nil, trivial⟩
  | n :: ns, ⟨h1, h2⟩ => by
    simp only [runL]
    obtain ⟨a1, a2⟩ := runN_ok n h1
    obtain ⟨b1, b2⟩ := runL_ok ns h2
    exact ⟨a1.append b1, a2, b2⟩
end

/-- Every statement that the machine logs, at the mount, at any later flush and at the unmount, is
    one of an instance of the template. -/
theorem machine_ok {src : Nat → Option Nat} {caller : List (Option (CMap K W))} {opt : Option (CMap K W)}
    {st : MS K W} (h : MReach src caller opt R st) :
    EvsOk R st.log ∧ ∀ cx ns, st.root = some (cx, ns) → NOkL R ns := by
  induction h with
  | mount =>
    simp only [mountM]
    obtain ⟨a, b⟩ := instM_ok (R := R) src R (some caller.length) [] _ rfl
    exact ⟨a, fun cx ns e => by cases e; exact b⟩
  | @op st o _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases o with
    | set i v =>
      simp only [Op.run, setM]
      split
      · exact ⟨ih1, ih2⟩
      · refine ⟨ih1, fun cx ns e => ?_⟩
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨⟨cx', ns'⟩, e1, e2⟩ := e
        cases e2
        exact markL_ok i ns' (ih2 _ _ e1)
    | flush =>
      simp only [Op.run, flushM]
      split
      · exact ⟨ih1, ih2⟩
      · rename_i cx ns hr
        obtain ⟨a1, a2⟩ := travL_ok st.src ns st.store (ih2 _ _ hr)
        obtain ⟨b1, b2⟩ := runL_ok _ a2
        exact ⟨(ih1.append a1).append b1, fun cx' ns' e => by cases e; exact b2⟩
    | unmount =>
      simp only [Op.run, unmountM]
      split
      · exact ⟨ih1, ih2⟩
      · rename_i cx ns hr
        exact ⟨ih1.append (.cons (.inl rfl) (destroyL_ok ns (ih2 _ _ hr))), fun _ _ e => by cases e⟩

/-- An operation of the machine only adds to the log. -/
theorem op_log (o : Op) (st : MS K W) : ∃ evs, (o.run st).log = st.log ++ evs := by
  cases o with
  | set i v => exact ⟨[], by simp only [Op.run, setM]; split <;> simp⟩
  | flush =>
    simp only [Op.run, flushM]; split
    · exact ⟨[], by simp⟩
    · exact ⟨_, List.append_assoc _ _ _⟩
  | unmount =>
    simp only [Op.run, unmountM]; split
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩

/-! ## The statements of the root script -/

theorem scriptM_log (c : Path) (i : Nat) : ∀ (S : List (Stmt K W)) (r j : Nat) (store : SvelteRender.Upd.Store K W),
    S[j]? = some .log → .init c (r + j) ∈ (scriptM c i r store S).2.1
  | [], _, _, _, h => by simp at h
  | s :: ss, r, 0, store, h => by
    obtain rfl : s = .log := by simpa using h
    simp [scriptM, stmtM]
  | s :: ss, r, j + 1, store, h => by
    simp only [scriptM]
    have := scriptM_log c i ss (r + 1) j (stmtM c i r store s).1 (by simpa using h)
    rw [show r + (j + 1) = r + 1 + j by omega]
    exact List.mem_append_right _ this

/-- The mount of a component runs the statements of its instance script. -/
theorem mount_script (src : Nat → Option Nat) (caller : List (Option (CMap K W))) (opt : Option (CMap K W))
    (S : List (Stmt K W)) (b : List (Tmpl K W)) (j : Nat) (h : S[j]? = some .log) :
    .init [] j ∈ (mountM src caller opt (.comp S b)).log := by
  simp only [mountM, instM]
  refine List.mem_append_left _ ?_
  rw [← Nat.zero_add j]
  exact scriptM_log _ _ S 0 j _ h

end machine

/-! ## The server -/

section server
variable {R : Tmpl K W}

theorem srvScript_ok (c : Path) (hc : Ok R c) : ∀ (S : List (Stmt K W)) (r : Nat),
    EvsOk R (srvScript c r S).1 ∧ EvsOk R (srvScript c r S).2
  | [], _ => ⟨.nil, .nil⟩
  | s :: ss, r => by
    obtain ⟨h1, h2⟩ := srvScript_ok c hc ss (r + 1)
    cases s <;> simp only [srvScript] <;> first
      | exact ⟨h1, h2⟩
      | exact ⟨.cons (.inr hc) h1, h2⟩
      | exact ⟨h1, .cons (.inr hc) h2⟩

mutual
theorem srv_ok (σ : Nat → Option Nat) : ∀ (t : Tmpl K W) (p : Path), tAt R p = some t →
    EvsOk R (srv σ p t).1 ∧ EvsOk R (srv σ p t).2
  | .comp S b, p, h => by
    simp only [srv]
    obtain ⟨a1, a2⟩ := srvScript_ok p ⟨S, b, h⟩ S 0
    obtain ⟨b1, b2⟩ := srvL_ok σ b p 0 (fun k t' hk => by rw [tAt_child p R _ _ h, Nat.zero_add]; exact hk)
    exact ⟨a1.append b1, b2.append a2⟩
  | .slot s alts, p, h => by
    simp only [srv]
    exact srvSel_ok σ alts p (σ s) 0 (fun k t' hk => by rw [tAt_child p R _ _ h, Nat.zero_add]; exact hk)

theorem srvL_ok (σ : Nat → Option Nat) : ∀ (b : List (Tmpl K W)) (p : Path) (i : Nat),
    (∀ (k : Nat) t, b[k]? = some t → tAt R (p ++ [i + k]) = some t) →
    EvsOk R (srvL σ p i b).1 ∧ EvsOk R (srvL σ p i b).2
  | [], _, _, _ => ⟨.nil, .nil⟩
  | t :: ts, p, i, h => by
    simp only [srvL]
    obtain ⟨a1, a2⟩ := srv_ok σ t (p ++ [i]) (h 0 t rfl)
    obtain ⟨b1, b2⟩ := srvL_ok σ ts p (i + 1)
      (fun k t' hk => by rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) t' hk)
    exact ⟨a1.append b1, a2.append b2⟩

theorem srvSel_ok (σ : Nat → Option Nat) : ∀ (alts : List (Tmpl K W)) (p : Path) (key : Option Nat) (i : Nat),
    (∀ (k : Nat) t, alts[k]? = some t → tAt R (p ++ [i + k]) = some t) →
    EvsOk R (srvSel σ p key i alts).1 ∧ EvsOk R (srvSel σ p key i alts).2
  | [], _, _, _, _ => ⟨.nil, .nil⟩
  | t :: ts, p, key, i, h => by
    simp only [srvSel]
    split
    · exact srv_ok σ t (p ++ [i]) (h 0 t rfl)
    · exact srvSel_ok σ ts p key (i + 1)
        (fun k t' hk => by rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) t' hk)
end

/-- Every statement that a server render runs is one of an instance of the template. -/
theorem srvLog_ok {F : Type} (c : Cls K W F V) : EvsOk (erase c.tree) (srvLog c) := by
  obtain ⟨a, b⟩ := srv_ok (R := erase c.tree) c.C.keys0 (erase c.tree) [] rfl
  exact a.append b

end server

end SvelteElements.Pkg06Props11
