/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": what a template renders, without stores.

  * `XT`: the content that a run renders, as a tree. An instance of a component or a snippet is a node
    `place`, with the renderer that its content belongs to and how it was rendered (`How`): in place, across
    a crossing with its call and its connection, or not at all;
  * `Sem P cur goal ts err`: the declarative rules: rendering `goal` where `cur` is current gives the content
    `ts` and the exception `err`. There is no anchor, no store and no recursion bound in it;
  * `traceL`: the log of a content; `placesL`: its instances, each with the renderer that was current;
    `thrownL`: the first exception of a content that no boundary in it handled;
  * `showL`: which nodes of the stores show a content.
-/
import SvelteElements.Pkg22CustomRenderers06

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false

/-- How an instance was rendered: in place; across a crossing, with its call and the connection that the
    renderer returned; not at all, because the renderer threw or because no renderer can connect them. -/
inductive How where
  | inPlace
  | across (c : Call) (k : Conn)
  | refused (c : Call) (e : String)
  | impossible

/-- The call of an instance, if there is one. -/
def How.call? : How → Option Call
  | .across c _ => some c
  | .refused c _ => some c
  | _ => none

/-- Content: a text; a marker; an element, which is the node `n`; the content of a block; an instance `who`
    whose content belongs to the renderer `g`; what a boundary shows after it handled the exception `e` of the
    content `tried`, with the name of its `onerror`; and an exception thrown at this place. -/
inductive XT where
  | text (s : String)
  | mark
  | elem (n : Nat) (name : String) (kids : List XT)
  | blk (kids : List XT)
  | place (who : Who) (g : Rd) (how : How) (kids : List XT)
  | caught (tried : List XT) (e : Err) (on : Option String) (kids : List XT)
  | err (e : Err)

/-- The call `c` is the one of CrossRenderers for content of `g` where `cur` is current
    (sec-crossrenderers steps 1 to 4): `embed` of the guest when it has one, otherwise `host` of the host;
    the this value; an argument whose only properties are the other renderer, `parent` and `anchor`; and the
    anchor is a child of the parent when the call is made. -/
def CallOk (cur g : Rd) (c : Call) : Prop :=
  ∃ p a, a ∈ c.around ∧
    ((g.embed? = true ∧ c.method = .embed ∧ c.this = g ∧
        c.args = [("host", .rd cur), ("parent", .node (some p)), ("anchor", .node (some a))]) ∨
      (g.embed? = false ∧ cur.host? = true ∧ c.method = .host ∧ c.this = cur ∧
        c.args = [("guest", .rd g), ("parent", .node (some p)), ("anchor", .node (some a))]))

/-- The crossings directly in `ks` were created with `parent` the node `n`. -/
def Direct (n : Nat) (ks : List XT) : Prop :=
  ∀ who g how kk, .place who g how kk ∈ ks → ∀ c, how.call? = some c → ("parent", Arg.node (some n)) ∈ c.args

/-- The marker after a content that was rendered completely. -/
def fin : Option Err → List XT
  | none => [.mark]
  | some _ => []

/-- **What is rendered** (sec-instantiatefragment, sec-custom-renderer-component-instantiation,
    sec-crossrenderers, sec-custom-renderer-snippets): the goal, where the renderer `cur` is current, gives
    the content and the exception. After an exception the content is what was rendered before it. -/
inductive Sem (P : Prog) : Rd → Goal → List XT → Option Err → Prop where
  | nil (cur : Rd) (env : Env) : Sem P cur (.nodes env []) [] none
  | cons (cur : Rd) (env : Env) (t : Tm) (ts : List Tm) (a b : List XT) (err : Option Err) :
      Sem P cur (.node env t) a none → Sem P cur (.nodes env ts) b err → Sem P cur (.nodes env (t :: ts)) (a ++ b) err
  | stop (cur : Rd) (env : Env) (t : Tm) (ts : List Tm) (a : List XT) (e : Err) :
      Sem P cur (.node env t) a (some e) → Sem P cur (.nodes env (t :: ts)) a (some e)
  | reps0 (cur : Rd) (env : Env) (ts : List Tm) : Sem P cur (.reps env 0 ts) [] none
  | reps (cur : Rd) (env : Env) (k : Nat) (ts : List Tm) (a b : List XT) (err : Option Err) :
      Sem P cur (.frag env ts) a none → Sem P cur (.reps env k ts) b err → Sem P cur (.reps env (k + 1) ts) (a ++ b) err
  | repsStop (cur : Rd) (env : Env) (k : Nat) (ts : List Tm) (a : List XT) (e : Err) :
      Sem P cur (.frag env ts) a (some e) → Sem P cur (.reps env (k + 1) ts) a (some e)
  | frag (cur : Rd) (env : Env) (ts : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.nodes (scope env ts) ts) a err → Sem P cur (.frag env ts) [.blk a] err
  | text (cur : Rd) (env : Env) (s : String) : Sem P cur (.node env (.text s)) [.text s] none
  | elem (cur : Rd) (env : Env) (n : Nat) (name : String) (kids : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.nodes (scope env kids) kids) a err → Direct n a →
      Sem P cur (.node env (.elem name kids)) [.elem n name (a ++ fin err)] err
  | comp (cur : Rd) (env : Env) (c : String) (props : List (String × Ex)) (kids : List Tm) (C : Comp)
      (a : List XT) (err : Option Err) : P.comp c = some C →
      Sem P cur (.content (.comp c) C.rd ⟨c, C.rd, propVals env props kids⟩ C.body) a err →
      Sem P cur (.node env (.comp c props kids)) (a ++ fin err) err
  | snippet (cur : Rd) (env : Env) (n : String) (b : List Tm) : Sem P cur (.node env (.snippet n b)) [] none
  | render (cur : Rd) (env : Env) (e : Ex) (opt : Bool) (a : List XT) (err : Option Err) :
      Sem P cur (.value (some (env.rd, opt)) (eval env e)) a err →
      Sem P cur (.node env (.render e opt)) (a ++ fin err) err
  | whenNow (cur : Rd) (env : Env) (id : String) (kids : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.frag env kids) a err → Sem P cur (.node env (.when_ id true kids)) (a ++ fin err) err
  | whenLater (cur : Rd) (env : Env) (id : String) (kids : List Tm) :
      Sem P cur (.node env (.when_ id false kids)) [.mark] none
  | each (cur : Rd) (env : Env) (k : Nat) (kids : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.reps env k kids) a err → Sem P cur (.node env (.each k kids)) (a ++ fin err) err
  | key (cur : Rd) (env : Env) (kids : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.frag env kids) a err → Sem P cur (.node env (.key kids)) (a ++ fin err) err
  | boundary (cur : Rd) (env : Env) (f : Ex) (on : Option String) (kids : List Tm) (a : List XT) :
      Sem P cur (.frag env kids) a none → Sem P cur (.node env (.boundary f on kids)) (.mark :: a ++ [.mark]) none
  | rethrow (cur : Rd) (env : Env) (f : Ex) (on : Option String) (kids : List Tm) (a : List XT) (e : Err) :
      Sem P cur (.frag env kids) a (some e) → able on (eval env f) = false →
      Sem P cur (.node env (.boundary f on kids)) [.blk a] (some e)
  | caught (cur : Rd) (env : Env) (f : Ex) (on : Option String) (kids : List Tm) (a b : List XT) (e : Err)
      (err : Option Err) : Sem P cur (.frag env kids) a (some e) → able on (eval env f) = true →
      Sem P cur (.value none (eval env f)) b err →
      Sem P cur (.node env (.boundary f on kids)) [.caught a e on (.mark :: b ++ fin err)] err
  | oops (cur : Rd) (env : Env) (m : String) : Sem P cur (.node env (.oops m)) [.err (.user m)] (some (.user m))
  | inPlace (who : Who) (g : Rd) (env : Env) (ts : List Tm) (a : List XT) (err : Option Err) :
      Sem P g (.frag env ts) a err → Sem P g (.content who g env ts) [.place who g .inPlace a] err
  | across (cur : Rd) (who : Who) (g : Rd) (env : Env) (ts : List Tm) (c : Call) (k : Conn) (a : List XT)
      (err : Option Err) : g ≠ cur → CallOk cur g c → P.conn c = .ok k → Sem P g (.frag env ts) a err →
      Sem P cur (.content who g env ts) [.place who g (.across c k) a] err
  | refused (cur : Rd) (who : Who) (g : Rd) (env : Env) (ts : List Tm) (c : Call) (e : String) :
      g ≠ cur → CallOk cur g c → P.conn c = .error e →
      Sem P cur (.content who g env ts) [.place who g (.refused c e) []] (some (.user e))
  | impossible (cur : Rd) (who : Who) (g : Rd) (env : Env) (ts : List Tm) :
      g ≠ cur → g.embed? = false → cur.host? = false →
      Sem P cur (.content who g env ts) [.place who g .impossible []] (some (.code "renderer_cannot_cross"))
  | nullish (cur : Rd) (tag : Option (Rd × Bool)) : (∀ r, tag ≠ some (r, false)) → Sem P cur (.value tag .nul) [] none
  | nullCall (cur r : Rd) :
      Sem P cur (.value (some (r, false)) .nul) [.err (.user "TypeError")] (some (.user "TypeError"))
  | snip (cur : Rd) (tag : Option (Rd × Bool)) (d name : String) (rd : Rd) (vars : List (String × Val))
      (body : List Tm) (a : List XT) (err : Option Err) :
      Sem P cur (.content (.snip d name) rd ⟨d, rd, vars⟩ body) a err → Sem P cur (.value tag (.snip d name rd vars body)) a err
  | mismatch (cur : Rd) (tag : Option (Rd × Bool)) (v : Val) : foreign tag = true →
      (v = .fn ∨ (∃ b, v = .other b) ∨ ∃ t x, v = .raw t x) →
      Sem P cur (.value tag v) [.err (.code "snippet_renderer_mismatch")] (some (.code "snippet_renderer_mismatch"))
  | fn (cur : Rd) (tag : Option (Rd × Bool)) : foreign tag = false → Sem P cur (.value tag .fn) [] none
  | falsy (cur : Rd) (tag : Option (Rd × Bool)) : foreign tag = false → Sem P cur (.value tag (.other false)) [] none
  | noCall (cur : Rd) (tag : Option (Rd × Bool)) : foreign tag = false →
      Sem P cur (.value tag (.other true)) [.err (.user "TypeError")] (some (.user "TypeError"))
  | raw (tag : Option (Rd × Bool)) (n : Nat) (t x : String) : foreign tag = false →
      Sem P .dom (.value tag (.raw t x)) [.elem n t [.text x]] none
  | rawCustom (cur : Rd) (tag : Option (Rd × Bool)) (t x : String) : foreign tag = false → cur ≠ .dom →
      Sem P cur (.value tag (.raw t x)) [.err (.code "invalid_snippet_in_custom_renderer")]
        (some (.code "invalid_snippet_in_custom_renderer"))

/-! ## The log, the instances and the exception of a content -/

/-- The log of an instance itself: its call, then the start of its content. -/
def How.trace (who : Who) (g : Rd) : How → List Ev
  | .inPlace => [.enter who g]
  | .across c _ => [.connect c, .enter who g]
  | .refused c _ => [.connect c]
  | .impossible => []

mutual
/-- The log of a content, in the order in which it is rendered. -/
def traceT : XT → List Ev
  | .elem _ _ ks => traceL ks
  | .blk ks => traceL ks
  | .place who g how ks => how.trace who g ++ traceL ks
  | .caught tried e on ks => traceL tried ++ (onEv on e ++ traceL ks)
  | _ => []
def traceL : List XT → List Ev
  | [] => []
  | t :: ts => traceT t ++ traceL ts
end

/-- An instance in a content: the renderer that was current where it was rendered, what it is, the renderer
    that its content belongs to and how it was rendered. -/
structure Inst where
  cur : Rd
  who : Who
  g : Rd
  how : How

mutual
/-- The instances of a content that is rendered where `cur` is current, in order, also those that a boundary
    removed. In an instance, the renderer of its content is current. -/
def placesT (cur : Rd) : XT → List Inst
  | .elem _ _ ks => placesL cur ks
  | .blk ks => placesL cur ks
  | .place who g how ks => ⟨cur, who, g, how⟩ :: placesL g ks
  | .caught tried _ _ ks => placesL cur tried ++ placesL cur ks
  | _ => []
def placesL (cur : Rd) : List XT → List Inst
  | [] => []
  | t :: ts => placesT cur t ++ placesL cur ts
end

mutual
/-- The exception that leaves a content: that of the first place that threw and is not in a boundary that
    handled it. -/
def thrownT : XT → Option Err
  | .elem _ _ ks => thrownL ks
  | .blk ks => thrownL ks
  | .place _ _ how ks => match how with
    | .refused _ e => some (.user e)
    | .impossible => some (.code "renderer_cannot_cross")
    | _ => thrownL ks
  | .caught _ _ _ ks => thrownL ks
  | .err e => some e
  | _ => none
def thrownL : List XT → Option Err
  | [] => none
  | t :: ts => match thrownT t with
    | some e => some e
    | none => thrownL ts
end

mutual
/-- The elements of a content, each with its node and its children. -/
def elemsT : XT → List (Nat × List XT)
  | .elem n _ ks => (n, ks) :: elemsL ks
  | .blk ks => elemsL ks
  | .place _ _ _ ks => elemsL ks
  | .caught tried _ _ ks => elemsL tried ++ elemsL ks
  | _ => []
def elemsL : List XT → List (Nat × List XT)
  | [] => []
  | t :: ts => elemsT t ++ elemsL ts
end

mutual
/-- The boundaries of a content that handled an exception: the content that threw, the exception, and the name of
    `onerror`. -/
def caughtT : XT → List (List XT × Err × Option String)
  | .elem _ _ ks => caughtL ks
  | .blk ks => caughtL ks
  | .place _ _ _ ks => caughtL ks
  | .caught tried e on ks => (tried, e, on) :: (caughtL tried ++ caughtL ks)
  | _ => []
def caughtL : List XT → List (List XT × Err × Option String)
  | [] => []
  | t :: ts => caughtT t ++ caughtL ts
end

/-! ## The nodes that show a content -/

/-- The kind and the children of the node `n` in the store of the renderer `r`. -/
def kc (st : Rd → S) (r : Rd) (n : Nat) : Option (Kind Unit × List Nat) := (st r n).map fun x => (x.kind, x.children)

mutual
/-- **The nodes `L` of the renderer `r` show a content.** All nodes are new: from `lo` on and before `hi`. An
    element is one node with its name, whose children show its content. The content of an instance in place is
    in `r` itself, with no node of its own. A crossing is one node of `r`: the one of the connection, of the
    kind that the renderer returned, or a marker of `r` (`markerKind`); its content is in the container, which
    is a node of the guest, between two markers of the guest. -/
def showT (st : Rd → S) (reg : List Cr) (lo hi : Nat) (r : Rd) : XT → List Nat → Prop
  | .text s, L => ∃ n, L = [n] ∧ lo ≤ n ∧ n < hi ∧ kc st r n = some (.text s, [])
  | .mark, L => ∃ n, L = [n] ∧ lo ≤ n ∧ n < hi ∧ kc st r n = some (.comment "", [])
  | .elem n name ks, L => L = [n] ∧ lo ≤ n ∧ n < hi ∧ ∃ K, kc st r n = some (.element name [], K) ∧ showL st reg lo hi r ks K
  | .blk ks, L => showL st reg lo hi r ks L
  | .place _ g how ks, L => match how with
    | .inPlace => showL st reg lo hi r ks L
    | .across _ k => ∃ n b s z K, L = [n] ∧ lo ≤ n ∧ n < hi ∧ kc st r n = some ((k.node.getD (markerKind r)).kind, []) ∧
        lo ≤ b ∧ b < hi ∧ kc st g b = some (k.box.kind, s :: K ++ [z]) ∧
        (lo ≤ s ∧ s < hi ∧ kc st g s = some ((markerKind g).kind, [])) ∧
        (lo ≤ z ∧ z < hi ∧ kc st g z = some ((markerKind g).kind, [])) ∧
        ⟨r, g, n, b, s, z⟩ ∈ reg ∧ showL st reg lo hi g ks K
    | _ => False
  | .caught _ _ _ ks, L => showL st reg lo hi r ks L
  | .err _, _ => False
def showL (st : Rd → S) (reg : List Cr) (lo hi : Nat) (r : Rd) : List XT → List Nat → Prop
  | [], L => L = []
  | t :: ts, L => ∃ A B, L = A ++ B ∧ showT st reg lo hi r t A ∧ showL st reg lo hi r ts B
end

mutual
/-- A content stays shown when the kinds and the children of the nodes in the range do not change. -/
theorem showT_mono {st st' : Rd → S} {reg reg' : List Cr} {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (h3 : ∀ r n, lo ≤ n → n < hi → kc st' r n = kc st r n) (h4 : ∀ c ∈ reg, c ∈ reg') :
    ∀ (r : Rd) (t : XT) (L : List Nat), showT st reg lo hi r t L → showT st' reg' lo' hi' r t L
  | r, .text s, L, h => by
    obtain ⟨n, a, b, c, d⟩ := h
    exact ⟨n, a, Nat.le_trans h1 b, Nat.lt_of_lt_of_le c h2, by rw [h3 r n b c]; exact d⟩
  | r, .mark, L, h => by
    obtain ⟨n, a, b, c, d⟩ := h
    exact ⟨n, a, Nat.le_trans h1 b, Nat.lt_of_lt_of_le c h2, by rw [h3 r n b c]; exact d⟩
  | r, .elem n name ks, L, h => by
    simp only [showT] at h ⊢
    obtain ⟨a, b, c, K, d, e⟩ := h
    exact ⟨a, Nat.le_trans h1 b, Nat.lt_of_lt_of_le c h2, K, by rw [h3 r n b c]; exact d, showL_mono h1 h2 h3 h4 r ks K e⟩
  | r, .blk ks, L, h => by
    simp only [showT] at h ⊢
    exact showL_mono h1 h2 h3 h4 r ks L h
  | r, .place _ g how ks, L, h => by
    cases how with
    | inPlace =>
      simp only [showT] at h ⊢
      exact showL_mono h1 h2 h3 h4 r ks L h
    | across c k =>
      simp only [showT] at h ⊢
      obtain ⟨n, b, s, z, K, a1, a2, a3, a4, a5, a6, a7, ⟨a8, a9, a10⟩, ⟨a11, a12, a13⟩, a14, a15⟩ := h
      refine ⟨n, b, s, z, K, a1, Nat.le_trans h1 a2, Nat.lt_of_lt_of_le a3 h2, by rw [h3 r n a2 a3]; exact a4,
        Nat.le_trans h1 a5, Nat.lt_of_lt_of_le a6 h2, by rw [h3 g b a5 a6]; exact a7,
        ⟨Nat.le_trans h1 a8, Nat.lt_of_lt_of_le a9 h2, by rw [h3 g s a8 a9]; exact a10⟩,
        ⟨Nat.le_trans h1 a11, Nat.lt_of_lt_of_le a12 h2, by rw [h3 g z a11 a12]; exact a13⟩,
        h4 _ a14, showL_mono h1 h2 h3 h4 g ks K a15⟩
    | refused c e => simp only [showT] at h
    | impossible => simp only [showT] at h
  | r, .caught tried e _ ks, L, h => by
    simp only [showT] at h ⊢
    exact showL_mono h1 h2 h3 h4 r ks L h
  | _, .err _, _, h => by simp only [showT] at h
theorem showL_mono {st st' : Rd → S} {reg reg' : List Cr} {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
    (h3 : ∀ r n, lo ≤ n → n < hi → kc st' r n = kc st r n) (h4 : ∀ c ∈ reg, c ∈ reg') :
    ∀ (r : Rd) (ts : List XT) (L : List Nat), showL st reg lo hi r ts L → showL st' reg' lo' hi' r ts L
  | _, [], _, h => h
  | r, t :: ts, L, h => by
    simp only [showL] at h ⊢
    obtain ⟨A, B, a, b, c⟩ := h
    exact ⟨A, B, a, showT_mono h1 h2 h3 h4 r t A b, showL_mono h1 h2 h3 h4 r ts B c⟩
end

theorem showL_append {st : Rd → S} {reg : List Cr} {lo hi : Nat} {r : Rd} {ts us : List XT} {A B : List Nat}
    (h : showL st reg lo hi r ts A) (h' : showL st reg lo hi r us B) : showL st reg lo hi r (ts ++ us) (A ++ B) := by
  induction ts generalizing A with
  | nil => simp only [showL] at h; subst h; exact h'
  | cons t ts ih =>
    simp only [showL] at h
    obtain ⟨X, Y, rfl, h1, h2⟩ := h
    simp only [List.cons_append, showL]
    exact ⟨X, Y ++ B, by simp, h1, ih h2⟩

theorem showL_one {st : Rd → S} {reg : List Cr} {lo hi : Nat} {r : Rd} {t : XT} {A : List Nat} :
    showL st reg lo hi r [t] A ↔ showT st reg lo hi r t A := by
  simp only [showL]
  constructor
  · rintro ⟨X, Y, rfl, h, rfl⟩; simpa using h
  · intro h; exact ⟨A, [], by simp, h, rfl⟩

theorem traceL_append (a b : List XT) : traceL (a ++ b) = traceL a ++ traceL b := by
  induction a with
  | nil => simp [traceL]
  | cons t ts ih => simp [traceL, ih]

theorem traceL_fin (e : Option Err) : traceL (fin e) = [] := by cases e <;> simp [fin, traceL, traceT]

theorem direct_append {n : Nat} {a b : List XT} (h : Direct n a) (h' : Direct n b) : Direct n (a ++ b) := by
  intro who g how kk hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h _ _ _ _ hm
  · exact h' _ _ _ _ hm

theorem direct_fin (n : Nat) (e : Option Err) : Direct n (fin e) := by
  intro who g how kk hm
  cases e <;> simp [fin] at hm

theorem direct_none {n : Nat} {ks : List XT} (h : ∀ who g how kk, .place who g how kk ∉ ks) : Direct n ks :=
  fun who g how kk hm => absurd hm (h who g how kk)

end SvelteElements.Pkg22CustomRenderers06
