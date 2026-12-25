/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: lemmas about the model of
  `Pkg18SsrHydration05.lean`.

  `inst_srv` is the main one: over the server output of a template, with any values on the two
  sides, the client claims all nodes and its instance corresponds to that of the server (`HydL`).
  `inst_split` shows that split texts change nothing, and `inst_cbs` which callbacks an
  instantiation queues, whether it creates or claims nodes.
-/
import SvelteSSR.Pkg18SsrHydration05

namespace SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

/-! ## The correspondence of the instances of the server and of the client -/

/-- `HydL ρ sdev cdev ss cs w`: the client instances `cs`, hydrated with the values `ρ` over the
    output of the server instances `ss`, and the warnings `w` of this hydration. A text keeps its
    Text node, when the server wrote one; an element is the server's, with the client's attributes
    applied to its state; an `{@html}` tag keeps the content; a block that selected the same branch
    corresponds inside, one that selected the other branch does not; a component instance has the
    identifier of the server's. -/
inductive HydL (ρ : Env) (sdev cdev : Bool) : List IT → List IT → List Warn → Prop
  | nil : HydL ρ sdev cdev [] [] []
  | text (i j : Nat) (d : Str) (ps : List Ex) {ss cs : List IT} {w : List Warn} (h : d ≠ [] → j = i)
      (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.text i d ps :: ss) (.text j (textOf ρ ps) ps :: cs) w
  | el (i : Nat) (tag : Str) (st : ElSt) (as : List Attr) (use : List (Bool × Str))
      {ks ks' ss cs : List IT} {wk w : List Warn}
      (k : HydL ρ sdev cdev ks ks' wk) (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.el i tag st as use ks :: ss)
        (.el i tag (applyAll true cdev ρ tag as st).1 as use ks' :: cs)
        ((applyAll true cdev ρ tag as st).2 ++ wk ++ w)
  | html (c v v' : Str) {ss cs : List IT} {w : List Warn} (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.html c v :: ss) (.html c v' :: cs)
        ((if sdev && cdev && decide (v ≠ v') then [.htmlChanged] else []) ++ w)
  | same (b : Bool) {ks ks' ss cs : List IT} {wk w : List Warn}
      (k : HydL ρ sdev cdev ks ks' wk) (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.ifb b ks :: ss) (.ifb b ks' :: cs) (wk ++ w)
  | diff (b b' : Bool) (ne : b ≠ b') {ks ks' ss cs : List IT} {w : List Warn} (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.ifb b ks :: ss) (.ifb b' ks' :: cs) w
  | comp (name : Str) (uid : Option Str) (effs : List (Bool × Str)) {ks ks' ss cs : List IT}
      {wk w : List Warn} (k : HydL ρ sdev cdev ks ks' wk) (r : HydL ρ sdev cdev ss cs w) :
      HydL ρ sdev cdev (.comp name uid effs ks :: ss) (.comp name uid effs ks' :: cs) (wk ++ w)

variable {ρ σ : Env} {sdev cdev : Bool}

theorem HydL.cons {s c : IT} {w : List Warn} (h : HydL ρ sdev cdev [s] [c] w) {ss cs : List IT}
    {w' : List Warn} (r : HydL ρ sdev cdev ss cs w') : HydL ρ sdev cdev (s :: ss) (c :: cs) (w ++ w') := by
  cases h with
  | text i j d ps h r0 => cases r0; exact .text i j d ps h r
  | el i tag st as use k r0 =>
    cases r0; simpa [List.append_assoc] using HydL.el i tag st as use k r
  | html c v v' r0 => cases r0; simpa [List.append_assoc] using HydL.html c v v' r
  | same b k r0 => cases r0; simpa [List.append_assoc] using HydL.same b k r
  | diff b b' ne r0 => cases r0; exact .diff b b' ne r
  | comp n u e k r0 => cases r0; simpa [List.append_assoc] using HydL.comp n u e k r

/-! ## The end of a block -/

/-- Skipping goes over nodes in which the blocks are balanced. -/
def Bal (D : List DN) : Prop := ∀ (d : Nat) (rest : List DN), skip d (D ++ rest) = skip d rest

theorem Bal.append {a b : List DN} (ha : Bal a) (hb : Bal b) : Bal (a ++ b) := by
  intro d rest; rw [List.append_assoc, ha, hb]

mutual
theorem ser_bal (dev : Bool) : ∀ (t : IT), Bal (ser dev t)
  | .text i d ps => by intro n rest; unfold ser; split <;> simp [skip]
  | .el i tag st as use kids => by intro n rest; simp [ser, skip]
  | .html c v => by intro n rest; cases c <;> simp [ser, skip]
  | .ifb b kids => by
    intro n rest
    simp only [ser, List.cons_append, List.append_assoc, skip]
    rw [serL_bal dev kids]; simp [skip]
  | .comp name u effs kids => by
    intro n rest
    cases u <;> simp only [ser, List.cons_append, List.append_assoc, List.nil_append, skip] <;>
      rw [serL_bal dev kids] <;> simp [skip]
theorem serL_bal (dev : Bool) : ∀ (ts : List IT), Bal (serL dev ts)
  | [] => fun _ _ => rfl
  | t :: ts => (ser_bal dev t).append (serL_bal dev ts)
end

/-! ## Adjacent texts -/

/-- Whether the next node is a Text node. -/
def headText : List DN → Bool
  | .text _ _ :: _ => true
  | _ => false

theorem dropTexts_of {D : List DN} (h : headText D = false) : dropTexts D = D := by
  cases D with
  | nil => rfl
  | cons a D => cases a <;> first | rfl | simp [headText] at h

theorem ser_head (dev : Bool) (pre : Str) (u : Option Str) (t : Tm) (h : t.isText = false) (s : S) (r : List DN) :
    headText (ser dev (srv σ pre u t s).2 ++ r) = false := by
  cases t <;> simp [Tm.isText] at h <;> simp [srv, ser, headText]

theorem serL_head (dev : Bool) (pre : Str) (u : Option Str) (ts : List Tm) (h : startsText ts = false) (s : S)
    {r : List DN} (hr : headText r = false) : headText (serL dev (srvL σ pre u ts s).2 ++ r) = false := by
  cases ts with
  | nil => simpa [srvL, serL] using hr
  | cons t ts =>
    simp only [srvL, serL, List.append_assoc]
    exact ser_head dev pre u t (by simpa [startsText] using h) s _

/-! ## Creating nodes -/

mutual
theorem inst_fresh (ρ : Env) (dev : Bool) : ∀ (t : Tm) (u : Option Str) (s : S),
    ∃ s' it, inst ρ dev u t none s = (s', some (it, none)) ∧ s'.warns = s.warns
  | .text ps, u, s => by
    simp only [inst]; exact ⟨_, _, rfl, rfl⟩
  | .el tag as use kids, u, s => by
    obtain ⟨s', its, h, hw⟩ := instL_fresh ρ dev kids u { s with nextN := s.nextN + 1 }
    simp only [inst, h, bindR]; exact ⟨_, _, rfl, hw⟩
  | .html e, u, s => by
    simp only [inst]; exact ⟨_, _, rfl, rfl⟩
  | .ifb n a b, u, s => by
    obtain ⟨s1, i1, h1, w1⟩ := instL_fresh ρ dev a u s
    obtain ⟨s2, i2, h2, w2⟩ := instL_fresh ρ dev b u s
    cases hc : (ρ.val n).truthy
    · exact ⟨s2, .ifb false i2, by simp [inst, h2, bindR, hc], w2⟩
    · exact ⟨s1, .ifb true i1, by simp [inst, h1, bindR, hc], w1⟩
  | .comp name id effs body, u, s => by
    cases id
    · obtain ⟨s', its, h, hw⟩ := instL_fresh ρ dev body none { s with scripts := s.scripts ++ [(name, none)] }
      simp only [inst, openComp, Bool.false_eq_true, ite_false, h, bindR, closeBlock, Option.map]; exact ⟨_, _, rfl, hw⟩
    · obtain ⟨s', its, h, hw⟩ := instL_fresh ρ dev body (some ('c' :: (toString s.nextU).toList))
        { s with nextU := s.nextU + 1, scripts := s.scripts ++ [(name, some ('c' :: (toString s.nextU).toList))] }
      simp only [inst, openComp, claimUid, ite_true, h, bindR, closeBlock, Option.map]; exact ⟨_, _, rfl, hw⟩
theorem instL_fresh (ρ : Env) (dev : Bool) : ∀ (ts : List Tm) (u : Option Str) (s : S),
    ∃ s' its, instL ρ dev u ts none s = (s', some (its, none)) ∧ s'.warns = s.warns
  | [], u, s => by
    simp only [instL]; exact ⟨_, _, rfl, rfl⟩
  | t :: ts, u, s => by
    obtain ⟨s1, i1, h1, w1⟩ := inst_fresh ρ dev t u s
    obtain ⟨s2, i2, h2, w2⟩ := instL_fresh ρ dev ts u s1
    simp only [instL, h1, h2, bindR]; exact ⟨_, _, rfl, w2.trans w1⟩
end

/-! ## Claiming the server output -/

theorem claimHtml_ser (dev : Bool) (c v : Str) (rest : List DN) :
    claimHtml (ser dev (.html c v) ++ rest) = some (c, if dev then some v else none, rest) := by
  unfold ser
  cases c <;> simp [claimHtml]

mutual
theorem inst_srv (ρ σ : Env) (sdev cdev : Bool) (pre : Str) : ∀ (t : Tm) (u : Option Str) (s0 s : S) (rest : List DN),
    t.wf = true → (t.isText = true → headText rest = false) →
    ∃ s' it w, inst ρ cdev u t (some (ser sdev (srv σ pre u t s0).2 ++ rest)) s = (s', some (it, some rest)) ∧
      s'.warns = s.warns ++ w ∧ HydL ρ sdev cdev [(srv σ pre u t s0).2] [it] w
  | .text ps, u, s0, s, rest, _, hr => by
    have hr := hr rfl
    simp only [srv, ser]
    by_cases hd : textOf σ (ps.map (Ex.res u)) = []
    · refine ⟨{ s with nextN := s.nextN + 1 }, .text s.nextN (textOf ρ (ps.map (Ex.res u))) (ps.map (Ex.res u)), [],
        ?_, (List.append_nil _).symm, .text _ _ _ _ (fun h => absurd hd h) .nil⟩
      simp only [hd, List.isEmpty_nil, ite_true, List.nil_append, inst]
      split
      · rename_i heq; cases heq; simp [headText] at hr
      · rfl
    · have he : (textOf σ (ps.map (Ex.res u))).isEmpty = false := by
        cases h : textOf σ (ps.map (Ex.res u)) <;> simp_all
      refine ⟨s, .text s0.nextN (textOf ρ (ps.map (Ex.res u))) (ps.map (Ex.res u)), [],
        ?_, (List.append_nil _).symm, .text _ _ _ _ (fun _ => rfl) .nil⟩
      simp only [he, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, inst, dropTexts_of hr, ite_self]
  | .el tag as use kids, u, s0, s, rest, hw, _ => by
    simp only [Tm.wf] at hw
    obtain ⟨s', its, w, h, h2, h3⟩ := instL_srv ρ σ sdev cdev pre kids u { s0 with nextN := s0.nextN + 1 }
      { s with warns := s.warns ++ (applyAll true cdev ρ tag (as.map (Attr.res u)) (srvEl σ tag (as.map (Attr.res u)))).2 }
      [] hw rfl
    simp only [List.append_nil] at h
    simp only [srv, ser, List.cons_append, List.nil_append, inst, h, bindR]
    refine ⟨_, _, _, rfl, ?_, .el _ _ _ _ _ h3 .nil⟩
    simp only [h2, List.append_assoc, List.append_nil]
  | .html e, u, s0, s, rest, _, _ => by
    simp only [srv, inst, claimHtml_ser]
    refine ⟨_, _, _, rfl, rfl, ?_⟩
    have := HydL.html (ρ := ρ) (sdev := sdev) (cdev := cdev) ((e.res u).eval σ).text ((e.res u).eval σ).text
      ((e.res u).eval ρ).text .nil
    cases sdev <;> simpa using this
  | .ifb n a b, u, s0, s, rest, hw, _ => by
    simp only [Tm.wf, Bool.and_eq_true] at hw
    cases hs : (σ.val n).truthy <;> cases hc : (ρ.val n).truthy
    · obtain ⟨s', its, w, h, h2, h3⟩ := instL_srv ρ σ sdev cdev pre b u s0 s (.mk .closeB :: rest) hw.2 rfl
      refine ⟨s', .ifb false its, w, ?_, h2, by simpa [srv, hs] using HydL.same false h3 .nil⟩
      simp [srv, ser, hs, inst, hc, h, bindR, closeBlock]
    · obtain ⟨s', its, h, h2⟩ := instL_fresh ρ cdev a u s
      refine ⟨s', .ifb true its, [], ?_, by simp [h2], by simpa [srv, hs] using HydL.diff false true (by simp) .nil⟩
      have hb := serL_bal sdev (srvL σ pre u b s0).2 0 (.mk .closeB :: rest)
      simp only [skip] at hb
      simp [srv, ser, hs, inst, hc, h, bindR, hb]
    · obtain ⟨s', its, h, h2⟩ := instL_fresh ρ cdev b u s
      refine ⟨s', .ifb false its, [], ?_, by simp [h2], by simpa [srv, hs] using HydL.diff true false (by simp) .nil⟩
      have hb := serL_bal sdev (srvL σ pre u a s0).2 0 (.mk .closeB :: rest)
      simp only [skip] at hb
      simp [srv, ser, hs, inst, hc, h, bindR, hb]
    · obtain ⟨s', its, w, h, h2, h3⟩ := instL_srv ρ σ sdev cdev pre a u s0 s (.mk .closeB :: rest) hw.1 rfl
      refine ⟨s', .ifb true its, w, ?_, h2, by simpa [srv, hs] using HydL.same true h3 .nil⟩
      simp [srv, ser, hs, inst, hc, h, bindR, closeBlock]
  | .comp name id effs body, u, s0, s, rest, hw, _ => by
    simp only [Tm.wf] at hw
    let u' := if id then some (pre ++ 's' :: (toString s0.nextU).toList) else none
    obtain ⟨s', its, w, h, h2, h3⟩ := instL_srv ρ σ sdev cdev pre body u'
      { s0 with nextU := if id then s0.nextU + 1 else s0.nextU, scripts := s0.scripts ++ [(name, u')] }
      { s with scripts := s.scripts ++ [(name, u')] } (.mk .closeB :: rest) hw rfl
    refine ⟨{ s' with queue := s'.queue ++ effCbs effs }, .comp name u' effs its, w, ?_, h2, ?_⟩
    rotate_left
    · have := HydL.comp name u' effs h3 .nil
      rw [List.append_nil] at this
      simp only [srv]; exact this
    cases id
    · simp only [Bool.false_eq_true, ite_false, u'] at h ⊢
      simp only [srv, ser, inst, openComp, claimUid, Bool.false_eq_true, ite_false, List.cons_append,
        List.append_assoc, List.nil_append, h, bindR, closeBlock, Option.map]
    · simp only [ite_true, u'] at h ⊢
      simp only [srv, ser, inst, openComp, claimUid, ite_true, List.cons_append,
        List.append_assoc, List.nil_append, h, bindR, closeBlock, Option.map]
theorem instL_srv (ρ σ : Env) (sdev cdev : Bool) (pre : Str) : ∀ (ts : List Tm) (u : Option Str) (s0 s : S) (rest : List DN),
    wfL ts = true → headText rest = false →
    ∃ s' its w, instL ρ cdev u ts (some (serL sdev (srvL σ pre u ts s0).2 ++ rest)) s = (s', some (its, some rest)) ∧
      s'.warns = s.warns ++ w ∧ HydL ρ sdev cdev (srvL σ pre u ts s0).2 its w
  | [], u, s0, s, rest, _, _ => ⟨s, [], [], by simp [instL, srvL, serL], by simp, by simpa [srvL] using HydL.nil⟩
  | t :: ts, u, s0, s, rest, hw, hr => by
    simp only [wfL, Bool.and_eq_true] at hw
    obtain ⟨s1, i1, w1, h1, a1, b1⟩ := inst_srv ρ σ sdev cdev pre t u s0 s
      (serL sdev (srvL σ pre u ts (srv σ pre u t s0).1).2 ++ rest) hw.1.1
      (fun ht => serL_head sdev pre u ts (by simpa [ht] using hw.1.2) _ hr)
    obtain ⟨s2, i2, w2, h2, a2, b2⟩ := instL_srv ρ σ sdev cdev pre ts u (srv σ pre u t s0).1 s1 rest hw.2 hr
    refine ⟨s2, i1 :: i2, w1 ++ w2, ?_, by rw [a2, a1, List.append_assoc], b1.cons b2⟩
    simp only [srvL, serL, List.append_assoc, instL, h1, bindR, h2]
end

/-! ## Split texts -/

theorem dropTexts_texts (xs : List (Nat × Str)) (b : List DN) :
    dropTexts (xs.map (fun x => DN.text x.1 x.2) ++ b) = dropTexts b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [dropTexts] using ih

theorem Split.dropTexts {a b : List DN} (h : Split a b) : Split (dropTexts a) (dropTexts b) := by
  induction h with
  | nil => exact .nil
  | text i d0 xs h r ih =>
    simp only [Pkg18SsrHydration05.dropTexts, List.cons_append, dropTexts_texts]; exact ih
  | el i tag st k r => exact .el i tag st k r
  | mk m r => exact .mk m r
  | raw s r => exact .raw s r

theorem skip_texts (xs : List (Nat × Str)) (d : Nat) (b : List DN) :
    skip d (xs.map (fun x => DN.text x.1 x.2) ++ b) = skip d b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [skip] using ih

/-- Two optional cursors, equal except for split texts. -/
inductive SplitC : Cur → Cur → Prop
  | created : SplitC none none
  | claimed {a b : List DN} (h : Split a b) : SplitC (some a) (some b)

/-- Two results, equal except for split texts in what is not yet claimed. -/
inductive SplitR {α : Type} : Res (α × Cur) → Res (α × Cur) → Prop
  | fail (s : S) : SplitR (s, none) (s, none)
  | ok (s : S) (x : α) {c c' : Cur} (h : SplitC c c') : SplitR (s, some (x, c)) (s, some (x, c'))

theorem SplitR.bind {α β : Type} {x y : Res (α × Cur)} (h : SplitR x y) {f g : α × Cur → S → Res (β × Cur)}
    (hf : ∀ (s : S) (a : α) (c c' : Cur), SplitC c c' → SplitR (f (a, c) s) (g (a, c') s)) :
    SplitR (bindR x f) (bindR y g) := by
  cases h with
  | fail s => exact .fail s
  | ok s x h => exact hf s x _ _ h

theorem Split.skip {a b : List DN} (h : Split a b) : ∀ (d : Nat),
    (skip d a = none ∧ skip d b = none) ∨
    ∃ a' b', skip d a = some a' ∧ skip d b = some b' ∧ Split a' b' := by
  induction h with
  | nil => intro d; left; simp [Pkg18SsrHydration05.skip]
  | text i d0 xs h r ih =>
    intro d
    simp only [Pkg18SsrHydration05.skip, List.cons_append, skip_texts]; exact ih d
  | el i tag st k r _ ih => intro d; simp only [Pkg18SsrHydration05.skip]; exact ih d
  | raw s r ih => intro d; simp only [Pkg18SsrHydration05.skip]; exact ih d
  | mk m r ih =>
    intro d
    cases m with
    | closeB =>
      cases d with
      | zero => right; exact ⟨_, _, by simp only [Pkg18SsrHydration05.skip], by simp only [Pkg18SsrHydration05.skip], r⟩
      | succ d => simp only [Pkg18SsrHydration05.skip]; exact ih d
    | openIf b => simp only [Pkg18SsrHydration05.skip]; exact ih _
    | openC => simp only [Pkg18SsrHydration05.skip]; exact ih _
    | _ => simp only [Pkg18SsrHydration05.skip]; exact ih _

theorem units_append (a b : Str) : u16len (a ++ b) = u16len a + u16len b := by
  simp [u16len, SvelteRender.Pkg09ControlFlow05.units]

theorem SplitC.close {c c' : Cur} (h : SplitC c c') :
    (closeBlock c = none ∧ closeBlock c' = none) ∨
    ∃ d d', closeBlock c = some d ∧ closeBlock c' = some d' ∧ SplitC d d' := by
  cases h with
  | created => exact .inr ⟨_, _, rfl, rfl, .created⟩
  | claimed h =>
    cases h with
    | mk m r => cases m <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, .claimed r⟩
    | _ => exact .inl ⟨rfl, rfl⟩

theorem SplitC.openC {c c' : Cur} (h : SplitC c c') :
    (openComp c = none ∧ openComp c' = none) ∨
    ∃ d d', openComp c = some d ∧ openComp c' = some d' ∧ SplitC d d' := by
  cases h with
  | created => exact .inr ⟨_, _, rfl, rfl, .created⟩
  | claimed h =>
    cases h with
    | mk m r => cases m <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, .claimed r⟩
    | _ => exact .inl ⟨rfl, rfl⟩

theorem SplitC.uid {c c' : Cur} (h : SplitC c c') (s : S) :
    (claimUid c s).1 = (claimUid c' s).1 ∧ (claimUid c s).2.1 = (claimUid c' s).2.1 ∧
      SplitC (claimUid c s).2.2 (claimUid c' s).2.2 := by
  cases h with
  | created => exact ⟨rfl, rfl, .created⟩
  | claimed h =>
    cases h with
    | nil => exact ⟨rfl, rfl, .claimed .nil⟩
    | text i d0 xs h r => exact ⟨rfl, rfl, .claimed (.text i d0 xs h r)⟩
    | el i t st k r => exact ⟨rfl, rfl, .claimed (.el i t st k r)⟩
    | raw x r => exact ⟨rfl, rfl, .claimed (.raw x r)⟩
    | mk m r => cases m <;> first | exact ⟨rfl, rfl, .claimed r⟩ | exact ⟨rfl, rfl, .claimed (.mk _ r)⟩

theorem Split.html {a b : List DN} (h : Split a b) :
    (claimHtml a = none ∧ claimHtml b = none) ∨
    ∃ c w a' b', claimHtml a = some (c, w, a') ∧ claimHtml b = some (c, w, b') ∧ Split a' b' := by
  cases h with
  | mk m r =>
    cases m with
    | openH v =>
      cases r with
      | nil => exact .inl ⟨rfl, rfl⟩
      | text => exact .inl ⟨rfl, rfl⟩
      | el => exact .inl ⟨rfl, rfl⟩
      | mk m r => cases m <;> first | exact .inr ⟨_, _, _, _, rfl, rfl, r⟩ | exact .inl ⟨rfl, rfl⟩
      | raw s r =>
        cases r with
        | mk m r => cases m <;> first | exact .inr ⟨_, _, _, _, rfl, rfl, r⟩ | exact .inl ⟨rfl, rfl⟩
        | _ => exact .inl ⟨rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl⟩

mutual
theorem inst_split (ρ : Env) (dev : Bool) : ∀ (t : Tm) (u : Option Str) (c c' : Cur) (s : S), SplitC c c' →
    SplitR (inst ρ dev u t c s) (inst ρ dev u t c' s)
  | .text ps, u, _, _, s, .created => by simp only [inst]; exact .ok _ _ .created
  | .text ps, u, _, _, s, .claimed h => by
    cases h with
    | text i d0 xs h r =>
      simp only [inst, List.cons_append]
      refine .ok _ _ (.claimed ?_)
      by_cases hl : splitLen ≤ u16len d0
      · rw [ite_eq_left hl, ite_eq_left (by rw [units_append]; omega), dropTexts_texts]; exact r.dropTexts
      · have : xs = [] := h.resolve_right hl
        subst this
        simp only [List.flatMap_nil, List.append_nil, List.map_nil, List.nil_append, ite_eq_right hl]; exact r
    | nil => simp only [inst]; exact .ok _ _ (.claimed .nil)
    | el i t st k r => simp only [inst]; exact .ok _ _ (.claimed (.el i t st k r))
    | mk m r => simp only [inst]; exact .ok _ _ (.claimed (.mk m r))
    | raw x r => simp only [inst]; exact .ok _ _ (.claimed (.raw x r))
  | .el tag as use kids, u, _, _, s, .created => by
    simp only [inst]
    exact (instL_split ρ dev kids u _ _ _ .created).bind fun s a c c' _ => .ok _ _ .created
  | .el tag as use kids, u, _, _, s, .claimed h => by
    cases h with
    | el i t st k r =>
      simp only [inst]
      refine (instL_split ρ dev kids u _ _ _ (.claimed k)).bind fun s a c c' hc => ?_
      cases hc with
      | created => exact .fail _
      | claimed hc =>
        cases hc with
        | nil => exact .ok _ _ (.claimed r)
        | _ => exact .fail _
    | _ => simp only [inst]; exact .fail _
  | .html e, u, _, _, s, .created => by simp only [inst]; exact .ok _ _ .created
  | .html e, u, _, _, s, .claimed h => by
    simp only [inst]
    rcases h.html with ⟨h1, h2⟩ | ⟨c, w, a', b', h1, h2, h3⟩
    · rw [h1, h2]; exact .fail _
    · rw [h1, h2]; exact .ok _ _ (.claimed h3)
  | .ifb n a b, u, _, _, s, .created => by
    simp only [inst]
    refine SplitR.bind ?_ fun s a c c' _ => .ok _ _ .created
    split
    · exact instL_split ρ dev a u _ _ _ .created
    · exact instL_split ρ dev b u _ _ _ .created
  | .ifb n a b, u, _, _, s, .claimed h => by
    cases h with
    | mk m r =>
      cases m with
      | openIf sb =>
        simp only [inst]
        by_cases hs : sb = (ρ.val n).truthy
        · rw [ite_eq_left hs, ite_eq_left hs]
          refine SplitR.bind ?_ fun s a c c' hc => ?_
          · split
            · exact instL_split ρ dev a u _ _ _ (.claimed r)
            · exact instL_split ρ dev b u _ _ _ (.claimed r)
          · rcases hc.close with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3⟩
            · simp only [h1, h2, Option.map]; exact .fail _
            · simp only [h1, h2, Option.map]; exact .ok _ _ h3
        · rw [ite_eq_right hs, ite_eq_right hs]
          rcases r.skip 0 with ⟨h1, h2⟩ | ⟨a', b', h1, h2, h3⟩
          · rw [h1, h2]; exact .fail _
          · rw [h1, h2]
            refine SplitR.bind ?_ fun s a c c' _ => .ok _ _ (.claimed h3)
            split
            · exact instL_split ρ dev a u _ _ _ .created
            · exact instL_split ρ dev b u _ _ _ .created
      | _ => simp only [inst]; exact .fail _
    | _ => simp only [inst]; exact .fail _
  | .comp name id effs body, u, c, c', s, h => by
    simp only [inst]
    rcases h.openC with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3⟩
    · rw [h1, h2]; exact .fail _
    · rw [h1, h2]
      have fin : ∀ (s : S) (a : List IT) (c c' : Cur) (u' : Option Str), SplitC c c' →
          SplitR ({ s with queue := s.queue ++ effCbs effs }, (closeBlock c).map fun c' => (IT.comp name u' effs a, c'))
            ({ s with queue := s.queue ++ effCbs effs }, (closeBlock c').map fun c' => (IT.comp name u' effs a, c')) := by
        intro s a c c' u' hc
        rcases hc.close with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3⟩
        · simp only [h1, h2, Option.map]; exact .fail _
        · simp only [h1, h2, Option.map]; exact .ok _ _ h3
      cases id
      · simp only [Bool.false_eq_true, ite_false]
        exact (instL_split ρ dev body none _ _ _ h3).bind fun s a c c' hc => fin s a c c' none hc
      · simp only [ite_true]
        obtain ⟨e1, e2, e3⟩ := h3.uid s
        rw [e1, e2]
        exact (instL_split ρ dev body _ _ _ _ e3).bind fun s a c c' hc => fin s a c c' _ hc
theorem instL_split (ρ : Env) (dev : Bool) : ∀ (ts : List Tm) (u : Option Str) (c c' : Cur) (s : S), SplitC c c' →
    SplitR (instL ρ dev u ts c s) (instL ρ dev u ts c' s)
  | [], u, c, c', s, h => by simp only [instL]; exact .ok _ _ h
  | t :: ts, u, c, c', s, h => by
    simp only [instL]
    refine (inst_split ρ dev t u c c' s h).bind fun s a c c' h => ?_
    exact (instL_split ρ dev ts u c c' s h).bind fun s b c c' h => .ok _ _ h
end

/-! ## Callbacks -/

/-- A callback without its node. -/
def stripCb (x : List Nat × Cb) : List Nat × CbK × Str := (x.1, x.2.kind, x.2.name)

/-- What an instantiation of the template that has the callbacks `exp p` at the path `p` does to the
    callbacks: none runs, and those of the instance are appended to the queue in tree order. -/
def CbsOK (s s' : S) (got : List Nat → List (List Nat × Cb)) (exp : List Nat → List (List Nat × CbK × Str)) : Prop :=
  s'.ran = s.ran ∧ ∀ p, s'.queue = s.queue ++ (got p).map (·.2) ∧ (got p).map stripCb = exp p

theorem bindR_some {α β : Type} {x : Res α} {f : α → S → Res β} {s' : S} {b : β} (h : bindR x f = (s', some b)) :
    ∃ s1 a, x = (s1, some a) ∧ f a s1 = (s', some b) := by
  obtain ⟨s1, o⟩ := x
  cases o with
  | none => simp [bindR] at h
  | some a => exact ⟨s1, a, rfl, h⟩

theorem useCbs_strip (p : List Nat) (i : Nat) (use : List (Bool × Str)) :
    ((useCbs i use).map (p, ·)).map stripCb =
      use.map fun x => (p, if x.1 then CbK.attachment else CbK.action, x.2) := by
  simp [useCbs, stripCb, Function.comp_def]

theorem effCbs_strip (p : List Nat) (effs : List (Bool × Str)) :
    ((effCbs effs).map (p, ·)).map stripCb =
      effs.map fun x => (p, if x.1 then CbK.onMount else CbK.effect, x.2) := by
  simp [effCbs, stripCb, Function.comp_def]

theorem map_pair (p : List Nat) (l : List Cb) : (l.map fun c => (p, c)).map (·.2) = l := by
  simp [Function.comp_def]

mutual
theorem inst_cbs (ρ : Env) (dev : Bool) : ∀ (t : Tm) (u : Option Str) (c : Cur) (s s' : S) (it : IT) (c' : Cur),
    inst ρ dev u t c s = (s', some (it, c')) → CbsOK s s' (fun p => it.cbs p) (fun p => t.cbs ρ p)
  | .text ps, u, c, s, s', it, c', h => by
    simp only [inst] at h
    split at h <;> cases h <;> exact ⟨rfl, fun p => by simp [IT.cbs, Tm.cbs]⟩
  | .el tag as use kids, u, c, s, s', it, c', h => by
    simp only [inst] at h
    split at h
    · obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      cases h2
      obtain ⟨r, q⟩ := instL_cbs ρ dev kids u _ _ _ a.1 a.2 h1
      refine ⟨r, fun p => ⟨?_, ?_⟩⟩
      · simp only [IT.cbs, List.map_append, map_pair, (q p 0).1, List.append_assoc]
      · simp only [IT.cbs, Tm.cbs, List.map_append, (q p 0).2, useCbs_strip]
    · obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      split at h2
      · cases h2
        obtain ⟨r, q⟩ := instL_cbs ρ dev kids u _ _ _ a.1 a.2 h1
        refine ⟨r, fun p => ⟨?_, ?_⟩⟩
        · simp only [IT.cbs, List.map_append, map_pair, (q p 0).1, List.append_assoc]
        · simp only [IT.cbs, Tm.cbs, List.map_append, (q p 0).2, useCbs_strip]
      · cases h2
    · cases h
  | .html e, u, c, s, s', it, c', h => by
    simp only [inst] at h
    split at h
    · cases h; exact ⟨rfl, fun p => by simp [IT.cbs, Tm.cbs]⟩
    · split at h
      · cases h
      · cases h; exact ⟨rfl, fun p => by simp [IT.cbs, Tm.cbs]⟩
  | .ifb n a b, u, c, s, s', it, c', h => by
    have key : ∀ (c1 : Cur) (s1 : S) (r : List IT × Cur),
        (if (ρ.val n).truthy then instL ρ dev u a c1 s else instL ρ dev u b c1 s) = (s1, some r) →
        CbsOK s s1 (fun p => (IT.ifb (ρ.val n).truthy r.1).cbs p) (fun p => (Tm.ifb n a b).cbs ρ p) := by
      intro c1 s1 r h
      cases hc : (ρ.val n).truthy
      · rw [hc] at h
        obtain ⟨x, q⟩ := instL_cbs ρ dev b u _ _ _ r.1 r.2 h
        exact ⟨x, fun p => by simpa [IT.cbs, Tm.cbs, hc, branchIx] using q (p ++ [1]) 0⟩
      · rw [hc] at h
        obtain ⟨x, q⟩ := instL_cbs ρ dev a u _ _ _ r.1 r.2 h
        exact ⟨x, fun p => by simpa [IT.cbs, Tm.cbs, hc, branchIx] using q (p ++ [0]) 0⟩
    simp only [inst] at h
    split at h
    · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
      cases h2; exact key _ _ _ h1
    · split at h
      · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
        cases hx : closeBlock r.2 with
        | none => simp [hx] at h2
        | some d => simp only [hx, Option.map] at h2; cases h2; exact key _ _ _ h1
      · split at h
        · cases h
        · obtain ⟨s1, r, h1, h2⟩ := bindR_some h
          cases h2; exact key _ _ _ h1
    · cases h
  | .comp name id effs body, u, c, s, s', it, c', h => by
    have hu : ∀ c, (claimUid c s).1.ran = s.ran ∧ (claimUid c s).1.queue = s.queue := by
      intro c; unfold claimUid; split <;> exact ⟨rfl, rfl⟩
    simp only [inst] at h
    split at h
    · cases h
    · rename_i c1 _
      obtain ⟨s1, a, h1, h2⟩ := bindR_some h
      cases hx : closeBlock a.2 with
      | none => simp [hx] at h2
      | some d =>
        simp only [hx, Option.map] at h2
        cases h2
        obtain ⟨r, q⟩ := instL_cbs ρ dev body _ _ _ _ a.1 a.2 h1
        have e1 : (if id then (let y := claimUid c1 s; (y.1, some y.2.1, y.2.2)) else (s, none, c1) :
            S × Option Str × Cur).1.ran = s.ran := by cases id <;> simp [(hu c1).1]
        have e2 : (if id then (let y := claimUid c1 s; (y.1, some y.2.1, y.2.2)) else (s, none, c1) :
            S × Option Str × Cur).1.queue = s.queue := by cases id <;> simp [(hu c1).2]
        refine ⟨r.trans e1, fun p => ⟨?_, ?_⟩⟩
        · have := (q p 0).1
          simp only at this
          rw [e2] at this
          simp only [IT.cbs, List.map_append, map_pair, this, List.append_assoc]
        · simp only [IT.cbs, Tm.cbs, List.map_append, (q p 0).2, effCbs_strip]
theorem instL_cbs (ρ : Env) (dev : Bool) : ∀ (ts : List Tm) (u : Option Str) (c : Cur) (s s' : S) (its : List IT) (c' : Cur),
    instL ρ dev u ts c s = (s', some (its, c')) →
    s'.ran = s.ran ∧ ∀ p n, s'.queue = s.queue ++ (cbsL p n its).map (·.2) ∧ (cbsL p n its).map stripCb = tcbsL ρ p n ts
  | [], u, c, s, s', its, c', h => by
    simp only [instL] at h; cases h; exact ⟨rfl, fun p n => by simp [cbsL, tcbsL]⟩
  | t :: ts, u, c, s, s', its, c', h => by
    simp only [instL] at h
    obtain ⟨s1, a, h1, h2⟩ := bindR_some h
    obtain ⟨s2, b, h3, h4⟩ := bindR_some h2
    cases h4
    obtain ⟨r1, q1⟩ := inst_cbs ρ dev t u _ _ _ a.1 a.2 h1
    obtain ⟨r2, q2⟩ := instL_cbs ρ dev ts u _ _ _ b.1 b.2 h3
    refine ⟨r2.trans r1, fun p n => ⟨?_, ?_⟩⟩
    · simp only [cbsL, List.map_append, (q2 p (n + 1)).1, (q1 (p ++ [n])).1, List.append_assoc]
    · simp only [cbsL, tcbsL, List.map_append, (q2 p (n + 1)).2, (q1 (p ++ [n])).2]
end

end SvelteSSR.Pkg18SsrHydration05
