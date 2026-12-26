/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): what every execution of the machine preserves.
  `run_rule` reduces a statement about all executions to its elementary changes of the state (`Rule`).
-/
import SvelteLegacy.Pkg91AnnexBLegacy10

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open SvelteLegacy (Modifier innerHandler)

/-- The commands that a program can run satisfy `A`. -/
structure Prog.Only (P : Prog) (A : Cmd → Prop) : Prop where
  body : ∀ f, ∀ c ∈ P.body f, A c
  init : ∀ k, ∀ c ∈ (P.insts k).init, A c

/-- An entry that is not a call and that a command of level `L` can log. -/
def Entry.plain (L : Nat) : Entry → Prop
  | .read l _ | .result l _ | .reported l _ => l = L
  | _ => False

/-- The function of a directive with the modifier `once`. -/
def Listener.isOnce : Listener → Prop
  | .dir _ mods _ => Modifier.once ∈ mods
  | _ => False

instance (l : Listener) : Decidable l.isOnce := by cases l <;> simp only [Listener.isOnce] <;> infer_instance

/-- `S L` is a preorder that contains the elementary changes of level `L` of the programs whose commands
    satisfy `A` and whose listeners satisfy `T`; `Q c L` is what one call `c` does. -/
structure Rule (P : Prog) (A : Cmd → Prop) (T : Listener → Prop) (S : Nat → St → St → Prop)
    (Q : Call → Nat → St → St → Prop) : Prop where
  refl : ∀ L st, S L st st
  trans : ∀ {L a b c}, S L a b → S L b c → S L a c
  mono : ∀ {L a b}, S (L + 1) a b → S L a b
  guard : ∀ {L st st'}, ((∀ k, ∀ p ∈ st.maps k, T p.2) → S L st st') → S L st st'
  els : ∀ e ty, ∀ l ∈ P.elListeners e ty, T l
  meth : ∀ L st v m, S L st (st.meth v m)
  create : ∀ L st e, S L st (st.create e)
  push : ∀ L st e, e.plain L → S L st (st.push e)
  queue : ∀ L st es, S L st (st.queue es)
  disp : ∀ L st s d, S L st { st with disps := upd st.disps s d }
  bub : ∀ L st s d, S L st { st with bubs := upd st.bubs s d }
  on : ∀ L st r ty f s, A (.on r ty f s) → st.ready r = true → S L st (st.addOn r ty f s)
  off : ∀ L st s h, A (.off s) → st.removers s = some h → S L st (st.remove h)
  mountOn : ∀ L st r ty f, A (.mountOn r ty f) → st.ready r = true → S L st (st.addRaw r ty f)
  setVar : ∀ L st x f, A (.setVar x f) → S L st { st with vars := upd st.vars x f }
  enter : ∀ L st k, (∃ r, A (.mount r)) → st.live k = false → S L st (st.enter P k)
  ready : ∀ L st st' k, (∃ r, A (.mount r)) → st.live k = false → S L (st.enter P k) st' →
    S L st { st' with ready := upd st'.ready k true }
  call0 : ∀ c L st, Q c L st st
  call : ∀ c L st st', S (L + 1) (st.push (.call L c (st.evs c.ev))) st' → Q c L st st'
  fn : ∀ i f t v L st st', Q ⟨.fn i, f, t, v⟩ L st st' → S L st st'
  use : ∀ l c L st st', T l → ¬ l.isOnce → c.via = l.key → Q c L st st' → S L st st'
  fire : ∀ key L st st', key ∉ st.fired → S L (st.fire key) st' → S L st st'
  once : ∀ key mods tgt c L st s1 st', T (.dir key mods tgt) → Modifier.once ∈ mods → key ∉ st.fired → c.via = key →
    S L (st.fire key) s1 → Q c L s1 st' → S L st st'

theorem each_ind {α : Type} (S : St → St → Prop) (hr : ∀ s, S s s) (ht : ∀ {a b c}, S a b → S b c → S a c)
    (g : α → St → R) : ∀ (l : List α) (st : St), (∀ a ∈ l, ∀ s, S s (g a s).2) → S st (each g l st).2
  | [], st, _ => hr st
  | a :: as, st, h => by
    have h1 := h a List.mem_cons_self st
    simp only [each, andThen]
    split
    · rename_i st' heq
      rw [heq] at h1
      exact ht h1 (each_ind S hr ht g as st' fun b hb => h b (List.mem_cons_of_mem _ hb))
    · exact h1

theorem andThen_ind (S : St → St → Prop) (ht : ∀ {a b c}, S a b → S b c → S a c) {st : St} {r : R}
    {k : St → R} (h : S st r.2) (hk : ∀ s, r = (.ok, s) → S s (k s).2) : S st (andThen r k).2 := by
  unfold andThen
  split
  · rename_i s; exact ht h (hk s rfl)
  · exact h

theorem each_append {α : Type} (g : α → St → R) : ∀ (l l' : List α) (st : St),
    each g (l ++ l') st = andThen (each g l st) (each g l')
  | [], _, _ => rfl
  | a :: as, l', st => by
    simp only [List.cons_append, each]
    rcases g a st with ⟨o, s⟩
    cases o <;> simp [andThen, each_append g as l']

/-- Methods of event `v`, called in order. -/
def St.meths (st : St) (v : Nat) (ms : List Method) : St := ms.foldl (fun s m => s.meth v m) st

def Method.act : Method → SvelteLegacy.Act
  | .prevent => .preventDefault
  | .stopP => .stopPropagation
  | .stopI => .stopImmediatePropagation

theorem steps_meths (rec : Rec) (ctx : Ctx) (L : Nat) (key : Key) (tgt : Target) (t : This) (v : Nat) :
    ∀ (ms : List Method) (st : St), each (handlerStep rec ctx L key tgt t v) (ms.map Method.act ++ [.call]) st =
      handlerStep rec ctx L key tgt t v .call (st.meths v ms)
  | [], st => by
    simp only [List.map_nil, List.nil_append, each, St.meths, List.foldl_nil]
    rcases handlerStep rec ctx L key tgt t v .call st with ⟨o, s'⟩
    cases o <;> rfl
  | m :: ms, st => by
    have := steps_meths rec ctx L key tgt t v ms (st.meth v m)
    cases m <;> exact this

/-- What a function made by OnDirectiveHandler does after the check of `once`: nothing, if a modifier rejects
    the event, or some methods of the event and then the call (`innerHandler_shape`). -/
theorem steps_eq (rec : Rec) (ctx : Ctx) (L : Nat) (key : Key) (tgt : Target) (t : This) (v : Nat)
    (mods : List Modifier) (e : SvelteLegacy.Ev) (st : St) :
    (innerHandler mods e = [] ∧
      each (handlerStep rec ctx L key tgt t v) (innerHandler mods e) st = (.ok, st)) ∨
    ∃ ms, (innerHandler mods e ≠ [] ∧
      each (handlerStep rec ctx L key tgt t v) (innerHandler mods e) st =
        handlerStep rec ctx L key tgt t v .call (st.meths v ms)) := by
  by_cases h : innerHandler mods e = []
  · exact .inl ⟨h, by rw [h]; rfl⟩
  · refine .inr ⟨(if decide (Modifier.preventDefault ∈ mods) then [.prevent] else []) ++
      (if decide (Modifier.stopImmediatePropagation ∈ mods) then [.stopI] else []) ++
      (if decide (Modifier.stopPropagation ∈ mods) then [.stopP] else []), h, ?_⟩
    rw [innerHandler_shape mods e h, ← steps_meths]
    congr 1
    split <;> split <;> split <;> rfl

theorem mem_listeners {st : St} {k : Nat} {ty : String} {l : Listener} (h : l ∈ st.listeners k ty) :
    ∃ p ∈ st.maps k, p.2 = l := by
  simp only [St.listeners, List.mem_map, List.mem_filter] at h
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h
  exact ⟨p, hp, rfl⟩

section
variable {P : Prog} {A : Cmd → Prop} {T : Listener → Prop} {S : Nat → St → St → Prop}
  {Q : Call → Nat → St → St → Prop}

/-- The statement about a task. -/
def TaskSpec (A : Cmd → Prop) (T : Listener → Prop) (S : Nat → St → St → Prop)
    (Q : Call → Nat → St → St → Prop) (L : Nat) (st st' : St) : Task → Prop
  | .listen l _ _ => T l → S L st st'
  | .call c => Q c L st st'
  | .inst _ => (∃ r, A (.mount r)) → S L st st'

variable (hR : Rule P A T S Q) (rec : Rec)
  (hrec : ∀ task ctx L st, TaskSpec A T S Q L st (rec task ctx L st).2 task)
include hR hrec

theorem dce_rule0 (ctx : Ctx) (L k : Nat) (ty : String) (v : Nat) (t : This) (st : St)
    (ls : List Listener) (hl : ls = st.listeners k ty) :
    S L st (each (fun l => rec (.listen l t v) ctx L) ls st).2 := by
  refine hR.guard fun hT => ?_
  refine each_ind (S L) (hR.refl L) hR.trans _ _ _ fun l h s => ?_
  obtain ⟨p, hp, rfl⟩ := mem_listeners (hl ▸ h)
  exact hrec (.listen p.2 t v) ctx L s (hT k p hp)

theorem target_rule (ctx : Ctx) (L : Nat) (key : Key) (tgt : Target) (t : This) (v : Nat) (st0 st : St)
    (h : S L st0 st) (hcall : ∀ s' f, Q ⟨key, f, t, v⟩ L st s' → S L st0 s') :
    S L st0 (handlerStep rec ctx L key tgt t v .call st).2 := by
  simp only [handlerStep]
  split
  · exact hR.trans h (dce_rule0 hR rec hrec ctx L _ _ v t st _ rfl)
  · split
    · exact h
    · exact hcall _ _ (hrec (.call _) ctx L st)

omit hrec in
theorem meths_rule (L v : Nat) : ∀ (ms : List Method) (st : St), S L st (st.meths v ms)
  | [], st => hR.refl L st
  | m :: ms, st => hR.trans (hR.meth L st v m) (meths_rule L v ms (st.meth v m))

theorem listen_rule (ctx : Ctx) (L : Nat) (t : This) (v : Nat) (l : Listener) (st : St) (hT : T l) :
    S L st (listen rec ctx L t v l st).2 := by
  cases l with
  | raw f key => exact hR.use _ _ L st _ hT (by simp [Listener.isOnce]) (by rfl) (hrec (.call ⟨key, f, t, v⟩) ctx L st)
  | wrap f r key =>
    exact hR.use _ _ L st _ hT (by simp [Listener.isOnce]) (by rfl) (hrec (.call ⟨key, f, .inst r, v⟩) ctx L st)
  | dir key mods tgt =>
    simp only [listen]
    split
    · split
      · exact hR.refl L st
      · rename_i ho hf
        rcases steps_eq rec ctx L key tgt t v mods (st.facts t v) (st.fire key) with h | ⟨ms, h⟩
        · rw [h.2]; exact hR.fire key L st _ hf (hR.refl L _)
        · rw [h.2]
          have hm := meths_rule hR L v ms (st.fire key)
          exact target_rule hR rec hrec ctx L key tgt t v st _ (hR.fire key L st _ hf hm)
            fun s' f hq => hR.once key mods tgt _ L st _ s' hT ho hf rfl hm hq
    · rename_i ho
      rcases steps_eq rec ctx L key tgt t v mods (st.facts t v) st with h | ⟨ms, h⟩
      · rw [h.2]; exact hR.refl L _
      · rw [h.2]
        have hm := meths_rule hR L v ms st
        exact target_rule hR rec hrec ctx L key tgt t v st _ hm
          fun s' f hq => hR.trans hm (hR.use _ _ L _ s' hT (by simpa [Listener.isOnce] using ho) rfl hq)

theorem host_rule (ctx : Ctx) (L : Nat) (t : This) (v : Nat) : ∀ (ls : List Listener) (st : St),
    (∀ l ∈ ls, T l) → S L st (host rec ctx L t v ls st).2
  | [], st, _ => hR.refl L st
  | l :: ls, st, hT => by
    have h1 := hrec (.listen l t v) ctx L st (hT l List.mem_cons_self)
    have hT' : ∀ l' ∈ ls, T l' := fun l' h => hT l' (List.mem_cons_of_mem _ h)
    simp only [host]
    split
    · exact hR.refl L st
    · split
      · rename_i s heq; rw [heq] at h1; exact hR.trans h1 (host_rule ctx L t v ls s hT')
      · rename_i e s heq; rw [heq] at h1
        exact hR.trans (hR.trans h1 (hR.push L s (.reported L e) rfl)) (host_rule ctx L t v ls _ hT')
      · rename_i s heq; rw [heq] at h1; exact h1

theorem path_rule (ctx : Ctx) (L : Nat) (ty : String) (v : Nat) : ∀ (es : List Nat) (st : St),
    S L st (path rec P ctx L ty v es st).2
  | [], st => hR.refl L st
  | e :: es, st => by
    simp only [path]
    split
    · exact hR.refl L st
    · exact andThen_ind (S L) hR.trans (host_rule hR rec hrec ctx L _ v _ st (hR.els e ty))
        fun s _ => path_rule ctx L ty v es s

theorem loop_rule (ctx : Ctx) (L : Nat) (t : This) (v base : Nat) : ∀ (fs : List (Option Nat)) (i : Nat)
    (st : St), S L st (loop rec ctx L t v base i fs st).2.2
  | [], _, st => hR.refl L st
  | none :: fs, i, st => loop_rule ctx L t v base fs (i + 1) st
  | some f :: fs, i, st => by
    have h1 := hR.fn i f t v L st _ (hrec (.call ⟨.fn i, f, t, v⟩) ctx L st)
    simp only [loop]
    split
    · exact h1
    · split
      · exact h1
      · exact hR.trans h1 (loop_rule ctx L t v base fs (i + 1) _)

theorem cmd_rule (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (c : Cmd) (st : St) (hA : A c) :
    S L st (cmd rec P ctx L cur c st).2 := by
  cases c with
  | prevent => 
    cases cur with
    | none => exact hR.refl L st
    | some p => exact hR.meth L st p.2 _
  | stopP => 
    cases cur with
    | none => exact hR.refl L st
    | some p => exact hR.meth L st p.2 _
  | stopI => 
    cases cur with
    | none => exact hR.refl L st
    | some p => exact hR.meth L st p.2 _
  | throw n => exact hR.refl L st
  | mkDisp s =>
    simp only [cmd]
    split
    · exact hR.disp L st s _
    · split
      · exact hR.refl L st
      · exact hR.disp L st s _
  | mkBub s =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · split
      · exact hR.refl L st
      · exact hR.bub L st s _
  | dispatch s ty detail o =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · exact hR.push L st (.result L .undef) rfl
    · simp only [dispatchFrom]
      split
      · exact hR.push L st (.result L _) rfl
      · split
        · exact hR.refl L st
        · have hr : S L st (readOpts L o st) := by
            unfold readOpts
            split
            · exact hR.trans (hR.push L st (.read L _) rfl) (hR.push L _ (.read L _) rfl)
            · exact hR.refl L st
          refine andThen_ind (S L) hR.trans (hR.trans (hR.trans hr (hR.create L _ _)) (dce_rule0 hR rec hrec ctx L _ _ _ _ _ _ rfl)) ?_
          exact fun s _ => hR.push L s (.result L _) rfl
  | bubble s ty =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · split
      · exact hR.refl L st
      · simp only [bubbleFrom]
        split
        · exact hR.push L st (.result L _) rfl
        · refine andThen_ind (S L) hR.trans (dce_rule0 hR rec hrec ctx L _ _ _ _ _ _ rfl) ?_
          exact fun s _ => hR.push L s (.result L _) rfl
  | handlers fs =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · exact hR.trans (loop_rule hR rec hrec ctx L _ _ _ fs 0 st) (hR.queue L _ _)
  | dom e ty b c =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · exact hR.trans (hR.create L st _) (path_rule hR rec hrec ctx L ty _ _ _)
  | on r ty f s =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · rename_i h; exact hR.on L st r ty f s hA (by simp at h; exact h.2)
  | off s =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · rename_i h; exact hR.off L st s _ hA h
  | mountOn r ty f =>
    simp only [cmd]
    split
    · exact hR.refl L st
    · rename_i h; exact hR.mountOn L st r ty f hA (by simp at h; exact h.2)
  | setVar x f => exact hR.setVar L st x f hA
  | mount r => exact hrec (.inst r) ctx L st ⟨r, hA⟩

theorem cmds_rule (ctx : Ctx) (L : Nat) (cur : Option (This × Nat)) (cs : List Cmd) (st : St)
    (hA : ∀ c ∈ cs, A c) : S L st (each (cmd rec P ctx L cur) cs st).2 :=
  each_ind (S L) (hR.refl L) hR.trans _ cs st fun c hc s => cmd_rule hR rec hrec ctx L cur c s (hA c hc)

end

/-- **What an execution preserves.** Every execution of a task, with any fuel, is in the preorder of a
    `Rule`. -/
theorem run_rule {P : Prog} {A : Cmd → Prop} {T : Listener → Prop} {S : Nat → St → St → Prop}
    {Q : Call → Nat → St → St → Prop} (hR : Rule P A T S Q) (hP : P.Only A) :
    ∀ n task ctx L st, TaskSpec A T S Q L st (run P n task ctx L st).2 task := by
  intro n
  induction n with
  | zero =>
    intro task ctx L st
    cases task with
    | listen l t v => exact fun _ => hR.refl L st
    | call c => exact hR.call0 c L st
    | inst k => exact fun _ => hR.refl L st
  | succ n ih =>
    intro task ctx L st
    cases task with
    | listen l t v => exact fun hT => listen_rule hR (run P n) ih ctx L t v l st hT
    | call c => exact hR.call c L st _ (cmds_rule hR (run P n) ih ctx (L + 1) _ _ _ (hP.body c.f))
    | inst k =>
      intro hm
      simp only [run]
      split
      · exact hR.refl L st
      · rename_i hl
        have hl : st.live k = false := by simpa using hl
        have he := hR.enter L st k hm hl
        have h1 := hR.mono (cmds_rule hR (run P n) ih (some k) (L + 1) none _ (st.enter P k) (hP.init k))
        generalize each (cmd (run P n) P (some k) (L + 1) none) (P.insts k).init (st.enter P k) = r1 at h1
        obtain ⟨o1, s1⟩ := r1
        cases o1 with
        | ok =>
          have h2 := each_ind (S L) (hR.refl L) hR.trans (fun c => run P n (.inst c) (some k) (L + 1)) (P.insts k).children s1
            fun c _ s => hR.mono (ih (.inst c) (some k) (L + 1) s hm)
          simp only [andThen]
          generalize each (fun c => run P n (.inst c) (some k) (L + 1)) (P.insts k).children s1 = r2 at h2
          obtain ⟨o2, s2⟩ := r2
          cases o2 with
          | ok => exact hR.ready L st s2 k hm hl (hR.trans h1 h2)
          | _ => exact hR.trans he (hR.trans h1 h2)
        | _ => exact hR.trans he h1

theorem run_cmd_rule {P : Prog} {A : Cmd → Prop} {T : Listener → Prop} {S : Nat → St → St → Prop}
    {Q : Call → Nat → St → St → Prop} (hR : Rule P A T S Q) (hP : P.Only A) (n : Nat) (ctx : Ctx) (L : Nat)
    (cur : Option (This × Nat)) (c : Cmd) (st : St) (hA : A c) :
    S L st (cmd (run P n) P ctx L cur c st).2 :=
  cmd_rule hR (run P n) (run_rule hR hP n) ctx L cur c st hA

end SvelteLegacy.Pkg91AnnexBLegacy10
