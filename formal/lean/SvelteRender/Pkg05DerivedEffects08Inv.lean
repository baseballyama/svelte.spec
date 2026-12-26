/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the effect tree represents the template
  (`RepN`), in every state (`reach_rep`), and after the traversal of a flush the document is the rendering of
  the template with the current sources (`trav_doc`; effect.timing.update, effect.timing.mount).
-/
import SvelteRender.Pkg05DerivedEffects08Exec

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

/-! ## The rendering of a template -/

mutual
/-- The texts that a template node shows when the sources are `S`, without any effect: the document that the
    specification asks for (sec-expression-tag-runtime, sec-if-block-runtime). -/
def renderN (S : Store) : Tm → List Nat
  | .text e => [e.eval S]
  | .comp _ body => renderL S body
  | .ifb f a b => if sel S f then renderL S a else renderL S b

/-- `renderN` of a fragment. -/
def renderL (S : Store) : List Tm → List Nat
  | [] => []
  | t :: ts => renderN S t ++ renderL S ts
end

/-! ## The invariant -/

/-- The effects of the instance `p` are those of its script: for each `$effect.pre` and each `$effect` that
    the script calls, directly or in a function or constructor (`Runs`), there is an effect with its function,
    a `pre` one among the effects that the script created (`a`), a user one among the deferred ones (`c`). -/
structure Keeps (p : Path) (script : List Stmt) (a c : List Node) : Prop where
  pre : ∀ l fn, Runs (.eff true l fn) script →
    ∃ mark deps kids, .eff ⟨p, .early⟩ true l fn true mark deps kids ∈ a
  user : ∀ l fn, Runs (.eff false l fn) script →
    ∃ ran mark deps kids, .eff ⟨p, .late⟩ false l fn ran mark deps kids ∈ c

mutual
/-- The effect tree `n` represents the template node `t` of the instance `p` at `L`: a template effect that
    is not dirty has written the current value; a block effect that has seen the current condition has
    selected its branch, and its children represent the content of the branch that it has selected; the
    effects of an instance belong to it and are those of its script. -/
def RepN (S : Store) (p : Path) : Path → Tm → Node → Prop
  | _, .text e, .text p' e' deps v =>
    p' = p ∧ e' = e ∧ Past S deps ∧ (stale S deps = false → deps = snap S (e.reads S) ∧ v = e.eval S)
  | L, .comp script body, .inst q a b c =>
    q = L ∧ EffL S ⟨L, .early⟩ a ∧ RepL S L L 0 body b ∧ EffL S ⟨L, .late⟩ c ∧ Keeps L script a c
  | L, .ifb f a b, .block p' L' f' a' b' v on _ kids =>
    p' = p ∧ L' = L ∧ f' = f ∧ a' = a ∧ b' = b ∧ v ≤ S.ver (.flag f) ∧
      (v = S.ver (.flag f) → on = sel S f) ∧
      ((on = true → RepL S p (arm L true) 0 a kids) ∧ (on = false → RepL S p (arm L false) 0 b kids))
  | _, _, _ => False

/-- `RepN` of a fragment at `L` from position `i`. -/
def RepL (S : Store) (p L : Path) (i : Nat) : List Tm → List Node → Prop
  | [], [] => True
  | t :: ts, n :: ns => RepN S p (L ++ [i]) t n ∧ RepL S p L (i + 1) ts ns
  | _, _ => False
end

mutual
theorem repN_ext {S S' : Store} (e : Ext S S') {p : Path} : ∀ (t : Tm) (L : Path) (n : Node),
    RepN S p L t n → RepN S' p L t n
  | .text x, L, .text p' x' deps v, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3.ext e, fun hf => ?_⟩
    rw [fresh_iff] at hf
    have hd : ∀ d ∈ deps, S.ver d.1 = d.2 := fun d hd => by
      have := hf d hd; have := h3 d hd; have := e.ver d.1; omega
    obtain ⟨a, b⟩ := h4 ((fresh_iff ..).mpr hd)
    have hv : ∀ s ∈ x.reads S, S'.ver s = S.ver s := fun s hs => by
      have : (s, S.ver s) ∈ deps := by rw [a]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
      exact hf _ this
    obtain ⟨c, d⟩ := exp_congr x fun s hs => e.val s (hv s hs)
    refine ⟨?_, by rw [b, d]⟩
    rw [a, c]; exact List.map_congr_left fun s hs => by rw [hv s hs]
  | .comp _ body, L, .inst q a b c, h =>
    ⟨h.1, effL_ext e _ h.2.1, repL_ext e body L 0 b h.2.2.1, effL_ext e _ h.2.2.2.1, h.2.2.2.2⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    have := e.ver (.flag f)
    refine ⟨h1, h2, h3, h4, h5, by omega, fun hv => ?_, fun o => repL_ext e a _ 0 kids (h8 o),
      fun o => repL_ext e b _ 0 kids (h9 o)⟩
    have hs : S'.ver (.flag f) = S.ver (.flag f) := by omega
    rw [h7 (by omega)]; simp only [sel, e.val _ hs]
  | .text _, _, .eff .., h | .text _, _, .root _, h | .text _, _, .inst .., h | .text _, _, .block .., h => h.elim
  | .comp .., _, .eff .., h | .comp .., _, .root _, h | .comp .., _, .text .., h | .comp .., _, .block .., h => h.elim
  | .ifb .., _, .eff .., h | .ifb .., _, .root _, h | .ifb .., _, .text .., h | .ifb .., _, .inst .., h => h.elim

theorem repL_ext {S S' : Store} (e : Ext S S') {p : Path} : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → RepL S' p L i ts ns
  | [], _, _, [], _ => trivial
  | t :: ts, L, i, n :: ns, h => ⟨repN_ext e t _ n h.1, repL_ext e ts L (i + 1) ns h.2⟩
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => h.elim
end

/-! ## Creation -/

theorem script_ok (L : Path) (script : List Stmt) (S : Store) :
    ExecOk ⟨⟨L, .early⟩, true, false⟩ S (execL ⟨⟨L, .early⟩, true, false⟩ script S) := execL_ok _ _ _

theorem script_keeps (L : Path) (script : List Stmt) (S : Store) :
    Keeps L script (execL ⟨⟨L, .early⟩, true, false⟩ script S).kids
      (execL ⟨⟨L, .early⟩, true, false⟩ script S).defs where
  pre l fn h := by
    obtain ⟨S', _, _, h2, _⟩ := execL_runs (cx := ⟨⟨L, .early⟩, true, false⟩) h S
    exact ⟨_, _, _, h2 _ (by simp only [execS]; exact List.mem_singleton.mpr rfl)⟩
  user l fn h := by
    obtain ⟨S', _, _, _, h3⟩ := execL_runs (cx := ⟨⟨L, .early⟩, true, false⟩) h S
    exact ⟨_, _, _, _, h3 _ (by simp only [execS, ↓reduceIte]; exact List.mem_singleton.mpr rfl)⟩

theorem effL_defs {S : Store} {t : Tag} : ∀ (ns : List Node),
    (∀ n ∈ ns, ∃ l fn, n = .eff t false l fn false false [] []) → EffL S t ns
  | [], _ => trivial
  | n :: ns, h => by
    obtain ⟨l, fn, rfl⟩ := h _ (List.mem_cons_self ..)
    exact ⟨⟨rfl, .inl ⟨rfl, rfl⟩, trivial⟩, effL_defs ns fun n hn => h n (List.mem_cons_of_mem _ hn)⟩

mutual
theorem instN_rep (S : Store) (p : Path) : ∀ (t : Tm) (L : Path), RepN S p L t (instN S p L t).2
  | .text e, L => by
    simp only [instN, RepN]
    exact ⟨trivial, trivial, past_snap _ _, fun _ => ⟨trivial, trivial⟩⟩
  | .comp script body, L => by
    have h := script_ok L script S
    simp only [instN, RepN]
    exact ⟨trivial, by have := h.kids; rwa [h.same rfl] at this, instL_rep S L body L 0, effL_defs _ h.defs,
      script_keeps L script S⟩
  | .ifb f a b, L => by
    simp only [instN, RepN]
    refine ⟨trivial, trivial, trivial, trivial, trivial, Nat.le_refl _, fun _ => trivial, fun o => ?_, fun o => ?_⟩
    · rw [ite_eq_left o]; exact instL_rep S p a _ 0
    · rw [ite_eq_right (by simp [o])]; exact instL_rep S p b _ 0

theorem instL_rep (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat),
    RepL S p L i ts (instL S p L i ts).2
  | [], _, _ => trivial
  | t :: ts, L, i => ⟨instN_rep S p t _, instL_rep S p ts L (i + 1)⟩
end

/-! ## The traversal -/

mutual
theorem travN_eff (S : Store) (t : Tag) : ∀ (n : Node), EffN S t n → EffN S t (travN S n).2
  | .eff t' true l fn ran mark deps kids, h => by
    simp only [travN]
    split
    · have k := execL_ok ⟨t', false, false⟩ fn S
      have hk := k.kids
      rw [k.same rfl] at hk
      exact ⟨h.1, .inr ⟨rfl, S, .refl S, by rw [h.1]; rfl⟩, h.1 ▸ hk⟩
    · exact ⟨h.1, h.2.1, travL_eff S t kids h.2.2⟩
  | .eff t' false l fn ran mark deps kids, h => ⟨h.1, h.2.1, travL_eff S t kids h.2.2⟩
  | .root kids, h => travL_eff S t kids h
  | .text .., h => h.elim
  | .inst .., h => h.elim
  | .block .., h => h.elim

theorem travL_eff (S : Store) (t : Tag) : ∀ (ns : List Node), EffL S t ns → EffL S t (travL S ns).2
  | [], _ => trivial
  | n :: ns, h => ⟨travN_eff S t n h.1, travL_eff S t ns h.2⟩
end

theorem travL_mem (S : Store) : ∀ {ns : List Node} {n : Node}, n ∈ ns → (travN S n).2 ∈ (travL S ns).2
  | m :: ns, n, h => by
    simp only [travL]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (travL_mem S h)

theorem Keeps.trav (S : Store) {p : Path} {script : List Stmt} {a c : List Node} (h : Keeps p script a c) :
    Keeps p script (travL S a).2 (travL S c).2 where
  pre l fn r := by
    obtain ⟨m, d, k, hm⟩ := h.pre l fn r
    have := travL_mem S hm
    simp only [travN] at this
    split at this
    · exact ⟨_, _, _, this⟩
    · exact ⟨_, _, _, this⟩
  user l fn r := by
    obtain ⟨ran, m, d, k, hm⟩ := h.user l fn r
    have := travL_mem S hm
    simp only [travN] at this
    exact ⟨_, _, _, _, this⟩

mutual
/-- The traversal keeps the invariant. -/
theorem travN_rep (S : Store) (p : Path) : ∀ (t : Tm) (L : Path) (n : Node),
    RepN S p L t n → RepN S p L t (travN S n).2
  | .text x, L, .text p' x' deps v, h => by
    simp only [travN]
    split
    · obtain ⟨h1, h2, _⟩ := h
      subst h2
      exact ⟨h1, rfl, past_snap _ _, fun _ => ⟨rfl, rfl⟩⟩
    · exact h
  | .comp _ body, L, .inst q a b c, h =>
    ⟨h.1, travL_eff S _ a h.2.1, travL_rep S L body L 0 b h.2.2.1, travL_eff S _ c h.2.2.2.1,
      h.2.2.2.2.trav S⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [travN]
    split
    · rename_i hc
      refine ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => ?_, fun o => travL_rep S p' a' _ 0 kids (h8 o),
        fun o => travL_rep S p' b' _ 0 kids (h9 o)⟩
      rcases hc with hc | hc
      · exact h7 hc.symm
      · exact hc.symm
    · refine ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun o => ?_, fun o => ?_⟩
      · simp only [instB, o, ↓reduceIte]; exact instL_rep S p' a' _ 0
      · simp only [instB, o, Bool.false_eq_true, ↓reduceIte]; exact instL_rep S p' b' _ 0
  | .text _, _, .eff .., h | .text _, _, .root _, h | .text _, _, .inst .., h | .text _, _, .block .., h => h.elim
  | .comp .., _, .eff .., h | .comp .., _, .root _, h | .comp .., _, .text .., h | .comp .., _, .block .., h => h.elim
  | .ifb .., _, .eff .., h | .ifb .., _, .root _, h | .ifb .., _, .text .., h | .ifb .., _, .inst .., h => h.elim

theorem travL_rep (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → RepL S p L i ts (travL S ns).2
  | [], _, _, [], _ => trivial
  | t :: ts, L, i, n :: ns, h => ⟨travN_rep S p t _ n h.1, travL_rep S p ts L (i + 1) ns h.2⟩
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => h.elim
end

/-! ## The document -/

mutual
theorem joinN_rep (S : Store) (p : Path) : ∀ (t : Tm) (L : Path) (n : Node), RepN S p L t n → RepN S p L t (joinN n)
  | .text x, L, .text p' x' deps v, h => h
  | .comp _ body, L, .inst q a b c, h => ⟨h.1, h.2.1, joinL_rep S L body L 0 b h.2.2.1, h.2.2.2⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun o => joinL_rep S p a _ 0 kids (h8 o),
      fun o => joinL_rep S p b _ 0 kids (h9 o)⟩
  | .text _, _, .eff .., h | .text _, _, .root _, h | .text _, _, .inst .., h | .text _, _, .block .., h => h.elim
  | .comp .., _, .eff .., h | .comp .., _, .root _, h | .comp .., _, .text .., h | .comp .., _, .block .., h => h.elim
  | .ifb .., _, .eff .., h | .ifb .., _, .root _, h | .ifb .., _, .text .., h | .ifb .., _, .inst .., h => h.elim

theorem joinL_rep (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → RepL S p L i ts (joinL ns)
  | [], _, _, [], _ => trivial
  | t :: ts, L, i, n :: ns, h => ⟨joinN_rep S p t _ n h.1, joinL_rep S p ts L (i + 1) ns h.2⟩
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => h.elim
end

mutual
/-- New content shows the rendering once it is in the document. -/
theorem instN_doc (S : Store) (p : Path) : ∀ (t : Tm) (L : Path), docN (joinN (instN S p L t).2) = renderN S t
  | .text e, L => by simp only [instN, joinN, docN, renderN]
  | .comp script body, L => by simp only [instN, joinN, docN, renderN]; exact instL_doc S L body L 0
  | .ifb f a b, L => by
    simp only [instN, joinN, docN, renderN, ↓reduceIte]
    split
    · exact instL_doc S p a _ 0
    · exact instL_doc S p b _ 0

theorem instL_doc (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat),
    docL (joinL (instL S p L i ts).2) = renderL S ts
  | [], _, _ => rfl
  | t :: ts, L, i => by
    simp only [instL, joinL, docL, renderL, instN_doc S p t, instL_doc S p ts]
end

mutual
/-- **After the traversal and the commit of a batch, the document is the rendering of the template** with the
    sources of the batch (effect.timing.update): every template effect that the changes invalidated has
    written its value, every block shows the content of the branch that its condition selects, and the
    content that was created is in the document. -/
theorem travN_doc (S : Store) (p : Path) : ∀ (t : Tm) (L : Path) (n : Node),
    RepN S p L t n → docN (joinN (travN S n).2) = renderN S t
  | .text x, L, .text p' x' deps v, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h2
    simp only [travN, renderN]
    split
    · rfl
    · rename_i hs
      simp only [joinN, docN, (h4 (by simpa using hs)).2]
  | .comp _ body, L, .inst q a b c, h => by
    simp only [travN, joinN, docN, renderN]; exact travL_doc S L body L 0 b h.2.2.1
  | .ifb f a b, L, .block p' L' f' a' b' v on _ kids, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    subst h1 h2 h3 h4 h5
    simp only [travN, renderN]
    split
    · rename_i hc
      have ho : on = sel S f' := hc.elim (fun e => h7 e.symm) Eq.symm
      simp only [joinN, docN, ↓reduceIte]
      split
      · rename_i o; exact travL_doc S p' a' _ 0 kids (h8 (ho.trans o))
      · rename_i o; exact travL_doc S p' b' _ 0 kids (h9 (ho.trans (by simpa using o)))
    · simp only [joinN, docN, instB, ↓reduceIte]
      split
      · exact instL_doc S p' a' _ 0
      · exact instL_doc S p' b' _ 0
  | .text _, _, .eff .., h | .text _, _, .root _, h | .text _, _, .inst .., h | .text _, _, .block .., h => h.elim
  | .comp .., _, .eff .., h | .comp .., _, .root _, h | .comp .., _, .text .., h | .comp .., _, .block .., h => h.elim
  | .ifb .., _, .eff .., h | .ifb .., _, .root _, h | .ifb .., _, .text .., h | .ifb .., _, .inst .., h => h.elim

theorem travL_doc (S : Store) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node),
    RepL S p L i ts ns → docL (joinL (travL S ns).2) = renderL S ts
  | [], _, _, [], _ => rfl
  | t :: ts, L, i, n :: ns, h => by
    simp only [travL, joinL, docL, renderL, travN_doc S p t _ n h.1, travL_doc S p ts L (i + 1) ns h.2]
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => h.elim
end

/-! ## The user effects -/

mutual
/-- The sources only go on while the user effects run. -/
theorem userN_ext (S1 : Store) (d : List Nat) : ∀ (n : Node) (S : Store), Ext S (userN S1 d n S).1
  | .eff t false l fn ran mark deps kids, S => by
    simp only [userN]
    split
    · exact (execL_ok _ fn S).ext
    · exact userL_ext S1 d kids S
  | .eff t true l fn ran mark deps kids, S => userL_ext S1 d kids S
  | .root kids, S => userL_ext S1 d kids S
  | .text .., S => .refl S
  | .inst p a b c, S =>
    ((userL_ext S1 d a S).trans (userL_ext S1 d b _)).trans (userL_ext S1 d c _)
  | .block p L f a b v on sh kids, S => userL_ext S1 d kids S

theorem userL_ext (S1 : Store) (d : List Nat) : ∀ (ns : List Node) (S : Store), Ext S (userL S1 d ns S).1
  | [], S => .refl S
  | n :: ns, S => (userN_ext S1 d n S).trans (userL_ext S1 d ns _)
end

mutual
/-- **User effects do not change the document** (sec-runusereffects), so the text of the document that `userN`
    logs is the text at every moment of the phase. -/
theorem userN_doc (S1 : Store) (d : List Nat) : ∀ (n : Node) (S : Store), docN (userN S1 d n S).2.2 = docN n
  | .eff t false l fn ran mark deps kids, S => by simp only [userN]; split <;> rfl
  | .eff t true l fn ran mark deps kids, S => rfl
  | .root kids, S => rfl
  | .text .., S => rfl
  | .inst p a b c, S => by simp only [userN, docN]; exact userL_doc S1 d b _
  | .block p L f a b v on sh kids, S => by simp only [userN, docN, userL_doc S1 d kids S]

theorem userL_doc (S1 : Store) (d : List Nat) : ∀ (ns : List Node) (S : Store), docL (userL S1 d ns S).2.2 = docL ns
  | [], S => rfl
  | n :: ns, S => by simp only [userL, docL, userN_doc S1 d n S, userL_doc S1 d ns]
end

mutual
theorem userN_eff (S1 : Store) (d : List Nat) (t : Tag) : ∀ (n : Node) (S S' : Store), Ext (userN S1 d n S).1 S' →
    EffN S t n → EffN S' t (userN S1 d n S).2.2
  | .eff t' false l fn ran mark deps kids, S, S', e, h => by
    have e0 := (userN_ext S1 d (.eff t' false l fn ran mark deps kids) S).trans e
    revert e
    simp only [userN]
    split
    · intro e
      have k := execL_ok ⟨t', false, true⟩ fn S
      exact ⟨h.1, .inr ⟨rfl, S, e0, by rw [h.1]; rfl⟩, h.1 ▸ effL_ext e _ k.kids⟩
    · exact fun e => ⟨h.1, h.2.1.ext e0, userL_eff S1 d t kids S S' e h.2.2⟩
  | .eff t' true l fn ran mark deps kids, S, S', e, h =>
    ⟨h.1, h.2.1.ext ((userN_ext S1 d (.eff t' true l fn ran mark deps kids) S).trans e),
      userL_eff S1 d t kids S S' e h.2.2⟩
  | .root kids, S, S', e, h => userL_eff S1 d t kids S S' e h
  | .text .., _, _, _, h => h.elim
  | .inst .., _, _, _, h => h.elim
  | .block .., _, _, _, h => h.elim

theorem userL_eff (S1 : Store) (d : List Nat) (t : Tag) : ∀ (ns : List Node) (S S' : Store),
    Ext (userL S1 d ns S).1 S' → EffL S t ns → EffL S' t (userL S1 d ns S).2.2
  | [], _, _, _, _ => trivial
  | n :: ns, S, S', e, h =>
    ⟨userN_eff S1 d t n S S' ((userL_ext S1 d ns _).trans e) h.1,
      userL_eff S1 d t ns _ S' e (effL_ext (userN_ext S1 d n S) _ h.2)⟩
end

theorem userL_mem (S1 : Store) (d : List Nat) : ∀ {ns : List Node} {n : Node} (S : Store), n ∈ ns →
    ∃ S', Ext S S' ∧ (userN S1 d n S').2.2 ∈ (userL S1 d ns S).2.2 ∧
      ∀ e ∈ (userN S1 d n S').2.1, e ∈ (userL S1 d ns S).2.1
  | m :: ns, n, S, h => by
    simp only [userL]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨S, .refl S, List.mem_cons_self .., fun e he => List.mem_append_left _ he⟩
    · obtain ⟨S', e, h1, h2⟩ := userL_mem S1 d (userN S1 d m S).1 h
      exact ⟨S', (userN_ext S1 d m S).trans e, List.mem_cons_of_mem _ h1,
        fun x hx => List.mem_append_right _ (h2 x hx)⟩

theorem Keeps.userL (S1 : Store) (d : List Nat) {p : Path} {script : List Stmt} {a c : List Node}
    (h : Keeps p script a c) (S S' : Store) :
    Keeps p script (userL S1 d a S).2.2 (userL S1 d c S').2.2 where
  pre l fn r := by
    obtain ⟨m, dp, k, hm⟩ := h.pre l fn r
    obtain ⟨_, _, this, _⟩ := userL_mem S1 d S hm
    simp only [userN] at this
    exact ⟨_, _, _, this⟩
  user l fn r := by
    obtain ⟨ran, m, dp, k, hm⟩ := h.user l fn r
    obtain ⟨_, _, this, _⟩ := userL_mem S1 d S' hm
    simp only [userN] at this
    split at this
    · exact ⟨_, _, _, _, this⟩
    · exact ⟨_, _, _, _, this⟩

mutual
/-- The user effects keep the invariant. -/
theorem userN_rep (S1 : Store) (d : List Nat) (p : Path) : ∀ (t : Tm) (L : Path) (n : Node) (S S' : Store),
    Ext (userN S1 d n S).1 S' → RepN S p L t n → RepN S' p L t (userN S1 d n S).2.2
  | .text x, L, .text p' x' deps v, S, S', e, h => repN_ext e (.text x) L (.text p' x' deps v) h
  | .comp sc body, L, .inst q a b c, S, S', e, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have ea := userL_ext S1 d a S
    have eb := userL_ext S1 d b (userL S1 d a S).1
    have ec := userL_ext S1 d c (userL S1 d b (userL S1 d a S).1).1
    exact ⟨h1, userL_eff S1 d _ a S S' ((eb.trans ec).trans e) h2,
      userL_rep S1 d L body L 0 b _ S' (ec.trans e) (repL_ext ea body L 0 b h3),
      userL_eff S1 d _ c _ S' e (effL_ext (ea.trans eb) _ h4), h5.userL S1 d _ _⟩
  | .ifb f a b, L, .block p' L' f' a' b' v on sh kids, S, S', e, h => by
    have h' := repN_ext ((userL_ext S1 d kids S).trans e) (.ifb f a b) L (.block p' L' f' a' b' v on sh kids) h
    obtain ⟨_, _, _, _, _, _, _, h8, h9⟩ := h
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, _, _⟩ := h'
    exact ⟨g1, g2, g3, g4, g5, g6, g7, fun o => userL_rep S1 d p a _ 0 kids S S' e (h8 o),
      fun o => userL_rep S1 d p b _ 0 kids S S' e (h9 o)⟩
  | .text _, _, .eff .., _, _, _, h | .text _, _, .root _, _, _, _, h | .text _, _, .inst .., _, _, _, h
  | .text _, _, .block .., _, _, _, h => h.elim
  | .comp .., _, .eff .., _, _, _, h | .comp .., _, .root _, _, _, _, h | .comp .., _, .text .., _, _, _, h
  | .comp .., _, .block .., _, _, _, h => h.elim
  | .ifb .., _, .eff .., _, _, _, h | .ifb .., _, .root _, _, _, _, h | .ifb .., _, .text .., _, _, _, h
  | .ifb .., _, .inst .., _, _, _, h => h.elim

theorem userL_rep (S1 : Store) (d : List Nat) (p : Path) : ∀ (ts : List Tm) (L : Path) (i : Nat) (ns : List Node)
    (S S' : Store), Ext (userL S1 d ns S).1 S' → RepL S p L i ts ns → RepL S' p L i ts (userL S1 d ns S).2.2
  | [], _, _, [], _, _, _, _ => trivial
  | t :: ts, L, i, n :: ns, S, S', e, h =>
    ⟨userN_rep S1 d p t _ n S S' ((userL_ext S1 d ns _).trans e) h.1,
      userL_rep S1 d p ts L (i + 1) ns _ S' e (repL_ext (userN_ext S1 d n S) ts L (i + 1) ns h.2)⟩
  | [], _, _, _ :: _, _, _, _, h | _ :: _, _, _, [], _, _, _, h => h.elim
end

/-! ## Rounds and reachable states -/

/-- The mounted component (sec-mount): its place is the empty path. -/
def Mounted (S : Store) (script : List Stmt) (body : List Tm) (n : Node) : Prop :=
  RepN S [] [] (.comp script body) n

/-- A batch keeps the invariant, and the sources go on. -/
theorem roundN_ok {S : Store} {script : List Stmt} {body : List Tm} {n : Node} (h : Mounted S script body n) :
    Mounted (roundN S n).2.1 script body (roundN S n).2.2 ∧ Ext S (roundN S n).2.1 ∧
      (roundN S n).1.doc = renderL S body ∧ docN (roundN S n).2.2 = renderL S body := by
  have h1 := joinN_rep S [] _ _ _ (travN_rep S [] _ _ _ h)
  have hd : docN (joinN (travN S n).2) = renderL S body := travN_doc S [] _ _ _ h
  refine ⟨userN_rep S _ [] _ _ _ S _ (.refl _) h1, userN_ext S _ _ S, hd, ?_⟩
  simp only [roundN, userN_doc]; exact hd

theorem flushN_ok : ∀ (k : Nat) {S : Store} {script : List Stmt} {body : List Tm} {n : Node},
    Mounted S script body n → Mounted (flushN k S n).2.1 script body (flushN k S n).2.2 ∧
      Ext S (flushN k S n).2.1
  | 0, S, _, _, _, h => ⟨h, .refl S⟩
  | k + 1, S, _, _, n, h => by
    simp only [flushN]
    split
    · have h1 := roundN_ok h
      have h2 := flushN_ok k h1.1
      exact ⟨h2.1, h1.2.1.trans h2.2⟩
    · exact ⟨h, .refl S⟩

/-- **In every state that a mounted or hydrated component reaches, the effect tree represents its template**
    (sec-mount, sec-flushbatch, sec-set). -/
theorem reach_rep {S : Store} {script : List Stmt} {body : List Tm} {st : St} (h : Reach S script body st)
    {n : Node} (hn : st.tree = some n) : Mounted st.S script body n := by
  induction h generalizing n with
  | start hyd =>
    simp only [start, boot, Option.map_some, Option.some.injEq] at hn ⊢
    subst hn
    exact joinN_rep S [] _ _ _ (instN_rep S [] _ _)
  | op o _ ih =>
    rename_i st _
    cases o with
    | write s v => exact repN_ext (ext_set _ _ _) _ _ _ (ih hn)
    | flush k =>
      simp only [Op.run] at hn ⊢
      split at hn
      · rename_i e; rw [e] at hn; cases hn
      · rename_i m e
        simp only [Option.some.injEq] at hn
        subst hn
        exact (flushN_ok k (ih e)).1
    | unmount =>
      simp only [Op.run] at hn ⊢
      split at hn
      · rename_i e; rw [e] at hn; cases hn
      · cases hn

end SvelteRender.Pkg05DerivedEffects08
