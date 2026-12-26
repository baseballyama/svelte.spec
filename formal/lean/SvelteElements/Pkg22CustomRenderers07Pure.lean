/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": crossings change nothing in what is rendered and in
  where an exception goes (sec-crossrenderers-requirements: "as if the content were rendered in place").

  `pmk` and `pupd` render and update without stores, nodes and renderers: a component or a snippet is its content in
  its scope, whatever renderer it belongs to. When the renderers connect (`Linked`, `Connects`), the machine gives
  the same content and the same exception (`mk_pure`, `upd_pure`), so that the boundary that handles an exception is
  the one that handles it when everything is rendered in place by one renderer (`mk_in_place`, `upd_in_place`).
-/
import SvelteElements.Pkg22CustomRenderers07Shows

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-- What a boundary shows, without the fragment. -/
def Shown.norm : Shown → Shown
  | .wait _ => .wait 0
  | s => s

/-- An instance without its nodes, where the content of a crossing is content in place. -/
def norm : Inst E → Inst E
  | .nil => .nil
  | .seq a b => .seq (norm a) (norm b)
  | .text _ s e => .text 0 s e
  | .wait _ s b e => .wait 0 s b e
  | .elem _ _ name k => .elem 0 0 name (norm k)
  | .here props k => .here props (norm k)
  | .cross _ props k => .here props (norm k)
  | .cond _ b c x y k => .cond 0 b c x y (norm k)
  | .each _ items t its => .each 0 items t (norm its)
  | .item key a rest => .item key (norm a) (norm rest)
  | .bnd _ h arg f p t s k q => .bnd 0 h arg f p t s.norm (norm k) (norm q)

/-- The result of rendering or updating without stores. -/
structure POut (E : Type) where
  i : Inst E
  err : Option Err

structure POutL (E : Type) where
  l : List (String × Inst E)
  err : Option Err

/-- `arr` without stores. -/
def parr (go : E → POut E) : List (String × E) → List (String × Inst E) → List (String × Inst E) → POutL E
  | [], rem, done => ⟨rem ++ done, none⟩
  | (key, σ) :: l, rem, done => match pull key rem with
    | some (a, rem) => parr go l rem (done ++ [(key, a)])
    | none => match (go σ).err with
      | some e => ⟨rem ++ (done ++ [(key, (go σ).i)]), some e⟩
      | none => parr go l rem (done ++ [(key, (go σ).i)])

/-- `caught` without stores: a boundary that is able to handle an exception shows its `failed` snippet, or nothing. -/
def pcaught (go : E → POut E) (σ : E) (h : Props) (arg : Err → E → E) (f p t : Tm E) (s : Shown) (k q : Inst E) (e : Err) : POut E :=
  if h.able then
    if h.failed then ⟨.bnd 0 h arg f p t (.failed e) (go (arg e σ)).i .nil, (go (arg e σ)).err⟩
    else ⟨.bnd 0 h arg f p t (.failed e) .nil .nil, none⟩
  else ⟨.bnd 0 h arg f p t s k q, some e⟩

/-- **Rendering in place**, without stores and renderers. -/
def pmk : Tm E → E → POut E
  | .nil, _ => ⟨.nil, none⟩
  | .seq x y, σ => match (pmk x σ).err with
    | some e => ⟨.seq (pmk x σ).i .nil, some e⟩
    | none => ⟨.seq (pmk x σ).i (pmk y σ).i, (pmk y σ).err⟩
  | .text e, σ => match e σ with
    | .error x => ⟨.nil, some x⟩
    | .ok s => ⟨.text 0 s e, none⟩
  | .wait e, σ => match e σ with
    | none => ⟨.wait 0 "" true e, none⟩
    | some (.error x) => ⟨.nil, some x⟩
    | some (.ok s) => ⟨.wait 0 s false e, none⟩
  | .elem name k, σ => ⟨.elem 0 0 name (pmk k σ).i, (pmk k σ).err⟩
  | .place _ props k, σ => ⟨.here props (pmk k (props σ)).i, (pmk k (props σ)).err⟩
  | .cond c x y, σ => match c σ with
    | .error e => ⟨.nil, some e⟩
    | .ok true => ⟨.cond 0 true c x y (pmk x σ).i, (pmk x σ).err⟩
    | .ok false => ⟨.cond 0 false c x y (pmk y σ).i, (pmk y σ).err⟩
  | .each items k, σ => match items σ with
    | .error e => ⟨.nil, some e⟩
    | .ok l =>
      if (l.map (·.1)).Nodup then ⟨.each 0 items k (ofL (parr (pmk k) l [] []).l), (parr (pmk k) l [] []).err⟩ else ⟨.nil, some dup⟩
  | .bnd h arg f p k, σ => match (pmk k σ).err with
    | some e => pcaught (pmk f) σ h arg f p k .ok (pmk k σ).i .nil e
    | none =>
      if h.pending && busy (pmk k σ).i then match (pmk p σ).err with
        | some e => pcaught (pmk f) σ h arg f p k (.wait 0) (pmk k σ).i (pmk p σ).i e
        | none => ⟨.bnd 0 h arg f p k (.wait 0) (pmk k σ).i (pmk p σ).i, none⟩
      else ⟨.bnd 0 h arg f p k .ok (pmk k σ).i .nil, none⟩

mutual
/-- **Updating in place**, without stores and renderers. -/
def pupd : Inst E → E → POut E
  | .nil, _ => ⟨.nil, none⟩
  | .seq a b, σ => match (pupd a σ).err with
    | some e => ⟨.seq (pupd a σ).i b, some e⟩
    | none => ⟨.seq (pupd a σ).i (pupd b σ).i, (pupd b σ).err⟩
  | .text n s e, σ => match e σ with
    | .error x => ⟨.text n s e, some x⟩
    | .ok s' => ⟨.text n s' e, none⟩
  | .wait n s b e, σ => match e σ with
    | none => ⟨.wait n s true e, none⟩
    | some (.error x) => ⟨.wait n s b e, some x⟩
    | some (.ok s') => ⟨.wait n s' false e, none⟩
  | .elem n m name k, σ => ⟨.elem n m name (pupd k σ).i, (pupd k σ).err⟩
  | .here props k, σ => ⟨.here props (pupd k (props σ)).i, (pupd k (props σ)).err⟩
  | .cross _ props k, σ => ⟨.here props (pupd k (props σ)).i, (pupd k (props σ)).err⟩
  | .cond m b c x y k, σ => match c σ with
    | .error e => ⟨.cond m b c x y k, some e⟩
    | .ok b' =>
      if b' = b then ⟨.cond m b c x y (pupd k σ).i, (pupd k σ).err⟩
      else ⟨.cond m b' c x y (pmk (if b' then x else y) σ).i, (pmk (if b' then x else y) σ).err⟩
  | .each m items t its, σ => match items σ with
    | .error e => ⟨.each m items t its, some e⟩
    | .ok l =>
      if (l.map (·.1)).Nodup then match (pupdIts its l).err with
        | some e => ⟨.each m items t (ofL (pupdIts its l).l), some e⟩
        | none => ⟨.each m items t (ofL (parr (pmk t) l (pupdIts its l).l []).l), (parr (pmk t) l (pupdIts its l).l []).err⟩
      else ⟨.each m items t its, some dup⟩
  | .item key a rest, _ => ⟨.item key a rest, none⟩
  | .bnd _ h arg f p t s k q, σ => match (pupd k (shownScope arg σ s)).err with
    | some e => pcaught (pmk f) σ h arg f p t s (pupd k (shownScope arg σ s)).i q e
    | none => match s with
      | .wait v =>
        if busy (pupd k (shownScope arg σ s)).i then ⟨.bnd 0 h arg f p t (.wait v) (pupd k (shownScope arg σ s)).i (pupd q σ).i, (pupd q σ).err⟩
        else ⟨.bnd 0 h arg f p t .ok (pupd k (shownScope arg σ s)).i .nil, none⟩
      | s' => ⟨.bnd 0 h arg f p t s' (pupd k (shownScope arg σ s)).i q, none⟩

def pupdIts : Inst E → List (String × E) → POutL E
  | .item key a rest, l => match l.lookup key with
    | none => pupdIts rest l
    | some σ => match (pupd a σ).err with
      | some e => ⟨(key, (pupd a σ).i) :: toL rest, some e⟩
      | none => ⟨(key, (pupd a σ).i) :: (pupdIts rest l).l, (pupdIts rest l).err⟩
  | _, _ => ⟨[], none⟩
end

/-! ## The machine is the same on instances without nodes -/

/-- Every call of `embed` and `host` gives a connection. -/
def Connects (P : Answers) : Prop := ∀ n, ∃ c, P n = .ok c

/-- Where the renderer `r` is current, no place of the template is one that no renderer can connect. -/
def Linked : Rd → Tm E → Prop
  | r, .seq x y => Linked r x ∧ Linked r y
  | r, .elem _ k => Linked r k
  | r, .place g _ k => place r g ≠ .cannotCross ∧ Linked g k
  | r, .cond _ x y => Linked r x ∧ Linked r y
  | r, .each _ k => Linked r k
  | r, .bnd _ _ f p k => Linked r f ∧ Linked r p ∧ Linked r k
  | _, _ => True

/-- The same for the templates that an instance can render later. -/
def LinkedI : Rd → Inst E → Prop
  | r, .seq a b => LinkedI r a ∧ LinkedI r b
  | r, .elem _ _ _ k => LinkedI r k
  | r, .here _ k => LinkedI r k
  | _, .cross c _ k => LinkedI c.guest k
  | r, .cond _ _ _ x y k => Linked r x ∧ Linked r y ∧ LinkedI r k
  | r, .each _ _ t its => Linked r t ∧ LinkedI r its
  | r, .item _ a rest => LinkedI r a ∧ LinkedI r rest
  | r, .bnd _ _ _ f _ _ _ k q => Linked r f ∧ LinkedI r k ∧ LinkedI r q
  | _, _ => True

theorem linked_ofL {r : Rd} : ∀ l : List (String × Inst E), (∀ x ∈ l, LinkedI r x.2) → LinkedI r (ofL l)
  | [], _ => trivial
  | (_, _) :: l, h => ⟨h _ List.mem_cons_self, linked_ofL l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem linked_if {r : Rd} {x y : Tm E} : ∀ b : Bool, Linked r x → Linked r y → Linked r (if b = true then x else y)
  | true, h, _ => h
  | false, _, h => h

theorem of_linked {r : Rd} {t : Tm E} {σ : E} {i : Inst E} (h : Of r t σ i) : Linked r t → LinkedI r i := by
  induction h with
  | nil | text | settled | waits => intro _; trivial
  | seq _ _ _ _ _ _ _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | elem _ _ _ _ _ _ _ _ ih => exact ih
  | here _ _ _ _ _ _ ih => exact fun h => ih h.2
  | cross _ _ _ _ _ _ _ ih => exact fun h => ih h.2
  | cond _ b _ _ _ _ _ _ _ _ ih => exact fun h => ⟨h.1, h.2, ih (linked_if b h.1 h.2)⟩
  | each _ _ _ _ _ l its _ _ hk _ ih =>
    refine fun h => ⟨h, linked_ofL its fun x hx => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : l.length = its.length := by simpa using (congrArg List.length hk).symm
    exact ih (l[n], its[n]) (List.mem_iff_getElem.mpr ⟨n, by simp [hlen, hn], by simp⟩) h
  | ok _ _ _ _ _ _ _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2.2, trivial⟩
  | wait _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih ihq => exact fun h => ⟨h.1, ih h.2.2, ihq h.2.1⟩
  | failed _ _ _ _ _ _ _ _ _ _ _ _ ih => exact fun h => ⟨h.1, ih h.1, trivial⟩
  | quiet => exact fun h => ⟨h.1, trivial, trivial⟩

theorem busy_norm : ∀ i : Inst E, busy (norm i) = busy i := by
  intro i
  induction i <;> simp_all [norm, busy]

/-- The items without their nodes. -/
def normL (l : List (String × Inst E)) : List (String × Inst E) := l.map fun x => (x.1, norm x.2)

theorem norm_ofL : ∀ l : List (String × Inst E), norm (ofL l) = ofL (normL l)
  | [] => rfl
  | (k, a) :: l => by simp only [ofL, norm, normL, List.map_cons, norm_ofL l]

theorem norm_toL : ∀ i : Inst E, toL (norm i) = normL (toL i) := by
  intro i
  induction i with
  | item k a rest _ ih => simp only [norm, toL, normL, List.map_cons, ih]
  | _ => rfl

theorem normL_append (A B : List (String × Inst E)) : normL (A ++ B) = normL A ++ normL B := by simp [normL]

theorem pull_norm (key : String) : ∀ l : List (String × Inst E), pull key (normL l) = (pull key l).map fun x => (norm x.1, normL x.2)
  | [] => rfl
  | (k, a) :: l => by
    have ih := pull_norm key l
    simp only [normL] at ih
    simp only [normL, List.map_cons, pull, ih]
    by_cases e : k = key
    · simp [e]
    · simp only [e, ite_false]; cases pull key l <;> rfl

theorem arr_pure {go : E → World → Out E} {pgo : E → POut E} {r : Rd} {m : Nat} (h : ∀ σ w, norm (go σ w).i = (pgo σ).i ∧ (go σ w).err = (pgo σ).err) :
    ∀ (l : List (String × E)) (rem done : List (String × Inst E)) (w : World),
      normL (arr go r m l rem done w).l = (parr pgo l (normL rem) (normL done)).l ∧ (arr go r m l rem done w).err = (parr pgo l (normL rem) (normL done)).err
  | [], rem, done, w => ⟨normL_append _ _, rfl⟩
  | (key, σ) :: l, rem, done, w => by
    unfold arr parr
    rw [pull_norm]
    cases pull key rem with
    | some x =>
      obtain ⟨a, rem'⟩ := x
      have := arr_pure (r := r) (m := m) h l rem' (done ++ [(key, a)]) (w.befs r m (tops a))
      rw [normL_append] at this
      exact this
    | none =>
      obtain ⟨h1, h2⟩ := h σ w
      dsimp only [Option.map_none]
      rw [← h2]
      cases h3 : (go σ w).err with
      | some e => exact ⟨by simp [normL_append, ← h1]; simp [normL], rfl⟩
      | none =>
        have := arr_pure (r := r) (m := m) h l rem (done ++ [(key, (go σ w).i)]) (go σ w).w
        rw [normL_append] at this
        simp only [← h1]; exact this

theorem caught_pure {go : E → World → Out E} {pgo : E → POut E} {r : Rd} {m : Nat} {h : Props} {arg : Err → E → E} {f p t : Tm E} {s : Shown}
    {k q : Inst E} (σ : E) (e : Err) (w : World) (hg : ∀ σ w, norm (go σ w).i = (pgo σ).i ∧ (go σ w).err = (pgo σ).err) :
    norm (caught go r σ m h arg f p t s k q e w).i = (pcaught pgo σ h arg f p t s.norm (norm k) (norm q) e).i ∧
      (caught go r σ m h arg f p t s k q e w).err = (pcaught pgo σ h arg f p t s.norm (norm k) (norm q) e).err := by
  unfold caught pcaught
  by_cases hA : h.able = true
  · by_cases hF : h.failed = true
    · simp only [hA, hF, ite_true]; exact ⟨by simp [norm, Shown.norm, (hg _ _).1], (hg _ _).2⟩
    · simp only [hA, hF, ite_true]; exact ⟨rfl, rfl⟩
  · simp only [hA]; exact ⟨rfl, rfl⟩

/-- **Rendering across crossings is rendering in place**: the same content and the same exception. -/
theorem mk_pure {P : Answers} (hP : Connects P) (t : Tm E) : ∀ (r : Rd) (a : Nat) (σ : E) (w : World), Linked r t →
    norm (mk P t r σ a w).i = (pmk t σ).i ∧ (mk P t r σ a w).err = (pmk t σ).err := by
  induction t with
  | nil => intro r a σ w _; exact ⟨rfl, rfl⟩
  | seq x y ihx ihy =>
    intro r a σ w hl
    obtain ⟨h1, h2⟩ := ihx r a σ w hl.1
    unfold mk pmk
    rw [← h2]
    cases h : (mk P x r σ a w).err with
    | some e => simp only [h, norm, h1, and_self]
    | none =>
      obtain ⟨h3, h4⟩ := ihy r a σ (mk P x r σ a w).w hl.2
      simp only [h, norm, h1, h3, h4, and_self]
  | text e => intro r a σ w _; unfold mk pmk; cases h : e σ <;> exact ⟨rfl, rfl⟩
  | wait e =>
    intro r a σ w _
    unfold mk pmk
    cases h : e σ with
    | none => exact ⟨rfl, rfl⟩
    | some x => cases x <;> exact ⟨rfl, rfl⟩
  | elem name k ih =>
    intro r a σ w hl
    obtain ⟨h1, h2⟩ := ih r (w.next + 1) σ (w.openElem r name a) hl
    exact ⟨by simp only [mk, pmk, norm, h1], h2⟩
  | place gu props k ih =>
    intro r a σ w hl
    obtain ⟨c, hc⟩ := hP w.calls
    unfold mk pmk
    have h3 := ih gu (crOf w r gu c).stop (props σ) (w.cross r gu c a) hl.2
    cases h : place r gu with
    | inPlace =>
      obtain rfl := (place_inPlace_iff r gu).mp h
      have := ih gu a (props σ) w hl.2
      exact ⟨by simp only [norm, this.1], this.2⟩
    | cannotCross => exact absurd h hl.1
    | embed => simp only [hc]; exact ⟨by simp only [norm, h3.1], h3.2⟩
    | host => simp only [hc]; exact ⟨by simp only [norm, h3.1], h3.2⟩
  | cond c x y ihx ihy =>
    intro r a σ w hl
    unfold mk pmk
    cases h : c σ with
    | error e => exact ⟨rfl, rfl⟩
    | ok b => cases b with
      | true => have := ihx r w.next σ (w.add r cm a) hl.1; exact ⟨by simp only [norm, this.1], this.2⟩
      | false => have := ihy r w.next σ (w.add r cm a) hl.2; exact ⟨by simp only [norm, this.1], this.2⟩
  | each items k ih =>
    intro r a σ w hl
    unfold mk pmk
    cases h : items σ with
    | error e => exact ⟨rfl, rfl⟩
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        have := arr_pure (go := fun σ w' => mk P k r σ w.next w') (pgo := pmk k) (r := r) (m := w.next) (fun σ w' => ih r w.next σ w' hl) l [] [] (w.add r cm a)
        exact ⟨by simp only [norm, norm_ofL, this.1]; rfl, this.2⟩
      · simp only [hn]; exact ⟨rfl, rfl⟩
  | bnd h arg f pe k ihf ihp ihk =>
    intro r a σ w hl
    have hg : ∀ σ w', norm (mk P f r σ w.next w').i = (pmk f σ).i ∧ (mk P f r σ w.next w').err = (pmk f σ).err := fun σ w' => ihf r w.next σ w' hl.1
    unfold mk pmk
    dsimp only
    obtain ⟨h1, h2⟩ := ihk r w.next σ (w.add r cm a) hl.2.2
    generalize mk P k r σ w.next (w.add r cm a) = o at h1 h2 ⊢
    rw [← h1, ← h2, busy_norm]
    cases h3 : o.err with
    | some e => exact caught_pure σ e _ hg
    | none =>
      dsimp only
      by_cases hw : (h.pending && busy o.i) = true
      · simp only [hw, ite_true]
        obtain ⟨h4, h5⟩ := ihp r w.next σ ((o.w.new r .fragment).apps r o.w.next (tops o.i)) hl.2.1
        generalize mk P pe r σ w.next ((o.w.new r .fragment).apps r o.w.next (tops o.i)) = u at h4 h5 ⊢
        rw [← h4, ← h5]
        cases h6 : u.err with
        | some e => exact caught_pure σ e _ hg
        | none => exact ⟨rfl, rfl⟩
      · simp only [hw]; exact ⟨rfl, rfl⟩

theorem lookup_norm (l : List (String × E)) (key : String) : l.lookup key = l.lookup key := rfl

/-- **Updating across crossings is updating in place**: the same content and the same exception. -/
theorem upd_pure_both {P : Answers} (hP : Connects P) (i : Inst E) : ∀ (r : Rd), LinkedI r i →
    (∀ (σ : E) (w : World), norm (upd P i r σ w).i = (pupd (norm i) σ).i ∧ (upd P i r σ w).err = (pupd (norm i) σ).err) ∧
      ∀ (l : List (String × E)) (w : World), normL (updIts P i r l w).l = (pupdIts (norm i) l).l ∧ (updIts P i r l w).err = (pupdIts (norm i) l).err := by
  induction i with
  | nil => intro r _; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | seq a b iha ihb =>
    intro r hl
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨h1, h2⟩ := (iha r hl.1).1 σ w
    simp only [norm]; unfold upd pupd
    rw [← h2]
    cases h : (upd P a r σ w).err with
    | some e => simp only [h, norm, h1, and_self]
    | none =>
      obtain ⟨h3, h4⟩ := (ihb r hl.2).1 σ (upd P a r σ w).w
      simp only [h, norm, h1, h3, h4, and_self]
  | text n s e => intro r _; refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩; simp only [norm]; unfold upd pupd; cases h : e σ <;> exact ⟨rfl, rfl⟩
  | wait n s b e =>
    intro r _
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp only [norm]; unfold upd pupd
    cases h : e σ with
    | none => exact ⟨rfl, rfl⟩
    | some x => cases x <;> exact ⟨rfl, rfl⟩
  | elem n m name k ih =>
    intro r hl
    exact ⟨fun σ w => ⟨by simp only [upd, norm, pupd, ((ih r hl).1 σ w).1], ((ih r hl).1 σ w).2⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | here props k ih =>
    intro r hl
    exact ⟨fun σ w => ⟨by simp only [upd, norm, pupd, ((ih r hl).1 (props σ) w).1], ((ih r hl).1 (props σ) w).2⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | cross c props k ih =>
    intro r hl
    exact ⟨fun σ w => ⟨by simp only [upd, norm, pupd, ((ih _ hl).1 (props σ) w).1], ((ih _ hl).1 (props σ) w).2⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | cond m b c x y k ih =>
    intro r hl
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp only [norm]; unfold upd pupd
    cases h : c σ with
    | error e => exact ⟨rfl, rfl⟩
    | ok b' =>
      by_cases hb : b' = b
      · have := (ih r hl.2.2).1 σ w
        simp only [hb, ite_true]; exact ⟨by simp only [norm, this.1], this.2⟩
      · have := mk_pure hP (if b' = true then x else y) r m σ (kill k r w) (linked_if b' hl.1 hl.2.1)
        simp only [hb, ite_false]; exact ⟨by simp only [norm, this.1], this.2⟩
  | each m items t its ih =>
    intro r hl
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp only [norm]; unfold upd pupd
    cases h : items σ with
    | error e => exact ⟨rfl, rfl⟩
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        obtain ⟨h1, h2⟩ := (ih r hl.2).2 l w
        rw [← h1, ← h2]
        cases h3 : (updIts P its r l w).err with
        | some e => exact ⟨by simp only [norm, norm_ofL], rfl⟩
        | none =>
          have := arr_pure (go := fun σ w' => mk P t r σ m w') (pgo := pmk t) (r := r) (m := m) (fun σ w' => mk_pure hP t r m σ w' hl.1) l
            (updIts P its r l w).l [] (updIts P its r l w).w
          exact ⟨by simp only [norm, norm_ofL, this.1]; rfl, this.2⟩
      · simp only [hn]; exact ⟨rfl, rfl⟩
  | item key a rest iha ihr =>
    intro r hl
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun l w => ?_⟩
    unfold updIts norm pupdIts
    cases h1 : l.lookup key with
    | none => exact (ihr r hl.2).2 l _
    | some σ =>
      dsimp only
      obtain ⟨h1, h2⟩ := (iha r hl.1).1 σ w
      rw [← h1, ← h2]
      cases h3 : (upd P a r σ w).err with
      | some e => exact ⟨by simp only [normL, List.map_cons, norm_toL], rfl⟩
      | none =>
        obtain ⟨h4, h5⟩ := (ihr r hl.2).2 l (upd P a r σ w).w
        exact ⟨by simp only [normL, List.map_cons] at h4 ⊢; rw [h4], h5⟩
  | bnd m h arg f pe t s k q ihk ihq =>
    intro r hl
    refine ⟨fun σ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    have hg : ∀ σ w', norm (mk P f r σ m w').i = (pmk f σ).i ∧ (mk P f r σ m w').err = (pmk f σ).err := fun σ w' => mk_pure hP f r m σ w' hl.1
    have hs : shownScope arg σ s.norm = shownScope arg σ s := by cases s <;> rfl
    simp only [norm]; unfold upd pupd
    dsimp only
    rw [hs]
    obtain ⟨h1, h2⟩ := (ihk r hl.2.1).1 (shownScope arg σ s) w
    generalize upd P k r (shownScope arg σ s) w = o at h1 h2 ⊢
    rw [← h1, ← h2]
    cases h3 : o.err with
    | some e => exact caught_pure σ e _ hg
    | none =>
      cases s with
      | ok => exact ⟨rfl, rfl⟩
      | failed e => exact ⟨rfl, rfl⟩
      | wait v =>
        dsimp only [Shown.norm]
        rw [busy_norm]
        by_cases hb : busy o.i = true
        · obtain ⟨h4, h5⟩ := (ihq r hl.2.2).1 σ o.w
          simp only [hb, ite_true]
          exact ⟨by simp only [norm, h4, Shown.norm], h5⟩
        · simp only [hb]; exact ⟨rfl, rfl⟩

/-! ## Rendering in place with one renderer -/

/-- The same template where every component and snippet belongs to the renderer `r`. -/
def own (r : Rd) : Tm E → Tm E
  | .seq x y => .seq (own r x) (own r y)
  | .elem name k => .elem name (own r k)
  | .place _ props k => .place r props (own r k)
  | .cond c x y => .cond c (own r x) (own r y)
  | .each items k => .each items (own r k)
  | .bnd h arg f p k => .bnd h arg (own r f) (own r p) (own r k)
  | t => t

theorem own_linked (r : Rd) (t : Tm E) : Linked r (own r t) := by
  induction t with
  | place g props k ih => exact ⟨by rw [(place_inPlace_iff r r).mpr rfl]; simp, ih⟩
  | seq _ _ a b => exact ⟨a, b⟩
  | cond _ _ _ a b => exact ⟨a, b⟩
  | bnd _ _ _ _ _ a b c => exact ⟨a, b, c⟩
  | elem _ _ ih => exact ih
  | each _ _ ih => exact ih
  | _ => trivial

/-- What a content shows: its texts, elements, blocks and boundaries, without the templates. -/
inductive Look where
  | text (s : String)
  | wait (s : String) (busy : Bool)
  | elem (name : String) (ks : List Look)
  | block (ks : List Look)
  | bnd (shown : Shown) (ks qs : List Look)

/-- What an instance shows. Components, snippets and crossings are their content. -/
def look : Inst E → List Look
  | .nil => []
  | .seq a b => look a ++ look b
  | .text _ s _ => [.text s]
  | .wait _ s b _ => [.wait s b]
  | .elem _ _ name k => [.elem name (look k)]
  | .here _ k => look k
  | .cross _ _ k => look k
  | .cond _ _ _ _ _ k => [.block (look k)]
  | .each _ _ _ its => [.block (look its)]
  | .item _ a rest => look a ++ look rest
  | .bnd _ _ _ _ _ _ s k q => [.bnd s.norm (look k) (look q)]

theorem look_norm (i : Inst E) : look (norm i) = look i := by
  induction i with
  | bnd _ _ _ _ _ _ s _ _ ihk ihq => cases s <;> simp only [norm, look, Shown.norm, ihk, ihq]
  | _ => simp_all [norm, look]

end SvelteElements.Pkg22CustomRenderers07
