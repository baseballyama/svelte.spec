/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: the server output.

  * `srvL_hist`: whatever the expressions do, the title of a render is that of the title element that was rendered last;
  * `srvL_pure`: with the values of an environment, the server renders what the client shows (`outL`), without empty Text nodes;
  * `srvL_drop`: a template and the same template without its `svelte:window`, `svelte:document` and `svelte:body`
    elements are the same computation, with the same evaluations, for every oracle.
-/
import SvelteSSR.Pkg16SpecialElements07Upd

namespace SvelteSSR.Pkg16SpecialElements07

open SvelteRender.Pkg16SpecialElements06 (Val)

section
variable {σ α β : Type}

/-! ## The last title -/

/-- A computation in which the title stays that of the title element rendered last. -/
def Last (m : Run σ α) : Prop := ∀ s, s.title = s.hist.getLast? → (m s).2.title = (m s).2.hist.getLast?

theorem Last.ret (a : α) : Last (ret a : Run σ α) := fun _ h => h

theorem Last.ask (f : σ → Except Val α × σ) : Last (ask f) := fun _ h => h

theorem Last.andThen {m : Run σ α} {f : α → Run σ β} (hm : Last m) (hf : ∀ a, Last (f a)) : Last (andThen m f) := fun s h => by
  have := hm s h
  unfold Pkg16SpecialElements07.andThen
  rcases e : m s with ⟨_ | a, s'⟩
  · rw [e] at this; exact this
  · rw [e] at this; exact hf a s' this

theorem Last.setTitle (t : Str) : Last (setTitle t : Run σ Unit) := fun s _ => by simp [Pkg16SpecialElements07.setTitle]

variable (O : Orc σ)

theorem srvText_last : ∀ ps, Last (srvText O ps)
  | [] => .ret _
  | .txt _ :: ps => (srvText_last ps).andThen fun _ => .ret _
  | .tag _ :: ps => (Last.ask _).andThen fun _ => (srvText_last ps).andThen fun _ => .ret _

theorem srvAttrs_last : ∀ as, Last (srvAttrs O as)
  | [] => .ret _
  | (_, .lit _) :: as => (srvAttrs_last as).andThen fun _ => .ret _
  | (_, .ex _) :: as => (Last.ask _).andThen fun _ => (srvAttrs_last as).andThen fun _ => .ret _

theorem srvTitles_last : ∀ ns, Last (srvTitles O ns)
  | [] => .ret _
  | .title p :: ns => (srvText_last O p).andThen fun _ => (Last.setTitle _).andThen fun _ => srvTitles_last ns
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .block .. :: ns | .comp .. :: ns | .head _ :: ns | .glob .. :: ns => srvTitles_last ns

theorem srvKeys_last {f : Nat → Run σ SOut} (hf : ∀ k, Last (f k)) : ∀ ks, Last (srvKeys f ks)
  | [] => .ret _
  | k :: ks => (hf k).andThen fun _ => (srvKeys_last hf ks).andThen fun _ => .ret _

mutual
theorem srvN_last : ∀ n, Last (srvN O n)
  | .text p => (srvText_last O p).andThen fun _ => .ret _
  | .el _ ats cs => (srvAttrs_last O ats).andThen fun _ => (srvL_last cs).andThen fun _ => .ret _
  | .html _ => (Last.ask _).andThen fun _ => .ret _
  | .title _ => .ret _
  | .block _ body => (Last.ask _).andThen fun ks =>
    (srvKeys_last (fun k => (srvL_last (body k)).andThen fun _ => (srvTitles_last O (body k)).andThen fun _ => .ret _) ks.eraseDups).andThen fun _ => .ret _
  | .comp h body => (srvH_last h body).andThen fun _ => (srvL_last body).andThen fun _ => .ret _
  | .head _ => .ret _
  | .glob _ _ => .ret _
theorem srvL_last : ∀ ns, Last (srvL O ns)
  | [] => .ret _
  | n :: ns => (srvN_last n).andThen fun _ => (srvL_last ns).andThen fun _ => .ret _
theorem srvH_last (h : Str) : ∀ ns, Last (srvH O h ns)
  | [] => .ret _
  | .head content :: ns => (srvL_last content).andThen fun _ => (srvTitles_last O content).andThen fun _ => (srvH_last h ns).andThen fun _ => .ret _
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .title _ :: ns | .block .. :: ns | .comp .. :: ns | .glob .. :: ns => srvH_last h ns
end

/-! ## Templates without `svelte:window`, `svelte:document` and `svelte:body` -/

theorem ret_andThen (a : α) (f : α → Run σ β) : andThen (ret a) f = f a := rfl

theorem andThen_ret (m : Run σ α) : andThen m (fun a => ret a) = m := by
  funext s; unfold andThen; rcases m s with ⟨_ | a, s'⟩ <;> rfl

theorem SOut.nil_add (b : SOut) : SOut.add {} b = b := by simp [SOut.add]

theorem srvTitles_drop : ∀ ns, srvTitles O (dropL ns) = srvTitles O ns
  | [] => rfl
  | n :: ns => by cases n <;> simp [dropL, dropN, srvTitles, srvTitles_drop ns]

mutual
theorem srvN_drop : ∀ (n : Node) (ys : List Node), srvL O (dropN n ++ ys) = andThen (srvN O n) fun a => andThen (srvL O ys) fun b => ret (a.add b)
  | .text p, ys => rfl
  | .el tag ats cs, ys => by simp only [dropN, List.cons_append, List.nil_append, srvL, srvN, srvL_drop cs]
  | .html _, ys => rfl
  | .title _, ys => rfl
  | .block e body, ys => by
    simp only [dropN, List.cons_append, List.nil_append, srvL, srvN, fun k => srvL_drop (body k), srvTitles_drop]
  | .comp h body, ys => by simp only [dropN, List.cons_append, List.nil_append, srvL, srvN, srvL_drop body, srvH_drop h body]
  | .head content, ys => rfl
  | .glob _ _, ys => by simp only [dropN, List.nil_append, srvN, ret_andThen, SOut.nil_add, andThen_ret]
theorem srvL_drop : ∀ ns, srvL O (dropL ns) = srvL O ns
  | [] => rfl
  | n :: ns => by rw [dropL, srvN_drop n, srvL_drop ns, srvL]
theorem srvH_drop (h : Str) : ∀ ns, srvH O h (dropL ns) = srvH O h ns
  | [] => rfl
  | .head content :: ns => by simp only [dropL, dropN, List.cons_append, List.nil_append, srvH, srvL_drop content, srvTitles_drop, srvH_drop h ns]
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .title _ :: ns | .block .. :: ns | .comp .. :: ns | .glob .. :: ns => by
    simp only [dropL, dropN, List.cons_append, List.nil_append, srvH, srvH_drop h ns]
end

end

/-! ## The server and the client -/

/-- What the server outputs for what the client shows. -/
def Out.srv (o : Out) : SOut := ⟨pruneL o.here, o.heads.map fun h => (h.1, pruneL h.2)⟩

/-- The state after the title elements with the texts `ts` have been rendered. -/
def SSt.push {σ : Type} (s : SSt σ) (ts : List Str) : SSt σ := ts.foldl (fun s t => { s with title := some t, hist := s.hist ++ [t] }) s

theorem push_append {σ : Type} (s : SSt σ) (a b : List Str) : s.push (a ++ b) = (s.push a).push b := by simp [SSt.push, List.foldl_append]

theorem push_hist {σ : Type} : ∀ (ts : List Str) (s : SSt σ), (s.push ts).hist = s.hist ++ ts
  | [], s => by simp [SSt.push]
  | t :: ts, s => by
    have := push_hist ts { s with title := some t, hist := s.hist ++ [t] }
    simp only [SSt.push, List.foldl_cons] at this ⊢; rw [this]; simp

theorem srv_add (a b : Out) : (a.add b).srv = a.srv.add b.srv := by simp [Out.srv, SOut.add, Out.add, pruneL_append]

theorem mark_prune1 : ∀ x : DN, pruneL (erL (markT x)) = erL (markT x)
  | .text i s => by by_cases h : s = [] <;> simp [markT, h, erL, er, pruneL, pruneT]
  | .com _ _ => rfl
  | .el i t as cs => by simp only [markT, erL, er, pruneL, pruneT, markL cs, List.append_nil]
where
  markL : ∀ F : List DN, pruneL (erL (markF F)) = erL (markF F)
  | [] => rfl
  | x :: F => by simp only [markF, erL_append, pruneL_append, mark_prune1 x, markL F]

theorem mark_prune (F : List DN) : pruneL (erL (markF F)) = erL (markF F) := mark_prune1.markL F

section
variable (E : Env)

/-- A computation that gives `a` and renders title elements with the texts `ts`. -/
def Gives {α : Type} (m : Run Unit α) (a : α) (ts : List Str) : Prop := ∀ s, m s = (.ok a, s.push ts)

theorem Gives.ret {α : Type} (a : α) : Gives (ret a) a [] := fun _ => rfl

theorem Gives.andThen {α β : Type} {m : Run Unit α} {f : α → Run Unit β} {a : α} {b : β} {ts us : List Str} (h1 : Gives m a ts)
    (h2 : Gives (f a) b us) : Gives (andThen m f) b (ts ++ us) := fun s => by
  simp only [Pkg16SpecialElements07.andThen, h1 s, push_append]; exact h2 _

theorem Gives.andThen0 {α β : Type} {m : Run Unit α} {f : α → Run Unit β} {a : α} {b : β} {us : List Str} (h1 : Gives m a [])
    (h2 : Gives (f a) b us) : Gives (Pkg16SpecialElements07.andThen m f) b us := h1.andThen h2

theorem Gives.andRet {α β : Type} {m : Run Unit α} {f : α → β} {a : α} {ts : List Str} (h1 : Gives m a ts) :
    Gives (Pkg16SpecialElements07.andThen m fun a => Pkg16SpecialElements07.ret (f a)) (f a) ts := by
  have := h1.andThen (f := fun a => Pkg16SpecialElements07.ret (f a)) (Gives.ret (f a))
  rwa [List.append_nil] at this

theorem Gives.eq {α : Type} {m : Run Unit α} {a b : α} {ts us : List Str} (h : Gives m a ts) (e1 : a = b) (e2 : ts = us) : Gives m b us :=
  e1 ▸ e2 ▸ h

theorem ask_val (e : Ex) : Gives (ask (E.orc.val e)) (E.val e) [] := fun _ => rfl
theorem ask_sel (e : Ex) : Gives (ask (E.orc.sel e)) (E.sel e) [] := fun _ => rfl
theorem ask_html (e : Ex) : Gives (ask (E.orc.html e)) (E.html e) [] := fun _ => rfl

theorem srvText_pure : ∀ ps, Gives (srvText E.orc ps) (textOf E ps) []
  | [] => .ret _
  | .txt _ :: ps => (srvText_pure ps).andRet (f := fun r => _ ++ r)
  | .tag e :: ps => (ask_val E e).andThen0 ((srvText_pure ps).andRet (f := fun r => _ ++ r))

theorem srvAttrs_pure : ∀ as, Gives (srvAttrs E.orc as) (attrsOf E as) []
  | [] => .ret _
  | (_, .lit _) :: as => (srvAttrs_pure as).andRet (f := fun r => _ :: r)
  | (_, .ex e) :: as => (ask_val E e).andThen0 ((srvAttrs_pure as).andRet (f := fun r => _ ++ r))

theorem srvTitles_pure : ∀ ns, Gives (srvTitles E.orc ns) () (outTitles E ns)
  | [] => .ret _
  | .title p :: ns => (srvText_pure E p).andThen0 (Gives.andThen (ts := [textOf E p]) (fun _ => rfl) (srvTitles_pure ns))
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .block .. :: ns | .comp .. :: ns | .head _ :: ns | .glob .. :: ns => srvTitles_pure ns

theorem srvKeys_pure {f : Nat → Run Unit SOut} {g : Nat → Out} (hf : ∀ k, Gives (f k) (g k).srv (g k).titles) :
    ∀ ks, Gives (srvKeys f ks) (outKeys g ks).srv (outKeys g ks).titles
  | [] => .ret _
  | k :: ks => by
    have : (outKeys g (k :: ks)).srv = SOut.add { (g k).srv with here := .comment brO :: (g k).srv.here } (outKeys g ks).srv := by
      rw [outKeys, srv_add]; rfl
    rw [this]
    exact (hf k).andThen ((srvKeys_pure hf ks).andRet (f := fun b => SOut.add _ b))

theorem outH_here (h : Str) : ∀ ns, (outH E h ns).here = []
  | [] => rfl
  | .head content :: ns => by simp [outH, Out.asHead, Out.add, outH_here h ns]
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .title _ :: ns | .block .. :: ns | .comp .. :: ns | .glob .. :: ns => outH_here h ns

mutual
theorem srvN_pure : ∀ n, Gives (srvN E.orc n) (outN E n).srv (outN E n).titles
  | .text p => by
    simp only [srvN]
    refine Gives.eq (Gives.andRet (srvText_pure E p)) ?_ rfl
    by_cases h : textOf E p = [] <;> simp [outN, Out.srv, pruneL, pruneT, h]
  | .el tag ats cs => by
    simp only [srvN]
    refine Gives.eq (Gives.andThen0 (srvAttrs_pure E ats) (Gives.andRet (srvL_pure cs))) ?_ rfl
    simp [outN, Out.srv, pruneL, pruneT]
  | .html e => by
    simp only [srvN]
    refine Gives.eq (Gives.andRet (ask_html E e)) ?_ rfl
    simp [outN, Out.srv, pruneL_append, pruneL, pruneT, mark_prune]
  | .title _ => .ret _
  | .block e body => by
    have h : ∀ k, Gives (andThen (srvL E.orc (body k)) fun o => andThen (srvTitles E.orc (body k)) fun _ => ret o) (outF E (body k)).srv (outF E (body k)).titles := by
      intro k
      refine Gives.eq (Gives.andThen (srvL_pure (body k)) (Gives.andRet (srvTitles_pure E (body k)))) ?_ rfl
      simp [outF, Out.add, Out.srv]
    simp only [srvN]
    refine Gives.eq (Gives.andThen0 (ask_sel E e) (Gives.andRet (srvKeys_pure h (keys E e)))) ?_ rfl
    simp [outN, outF, Out.srv, Out.between, pruneL_append, pruneL, pruneT]
  | .comp h body => by
    simp only [srvN]
    refine Gives.eq (Gives.andThen (srvH_pure h body) (Gives.andRet (srvL_pure body))) ?_ rfl
    simp [outN, Out.srv, Out.between, Out.add, pruneL_append, pruneL, pruneT, outH_here E h body]
  | .head _ => .ret _
  | .glob _ _ => .ret _
/-- **The server renders what the client shows.** -/
theorem srvL_pure : ∀ ns, Gives (srvL E.orc ns) (outL E ns).srv (outL E ns).titles
  | [] => .ret _
  | n :: ns => by
    simp only [srvL]
    exact Gives.eq (Gives.andThen (srvN_pure n) (Gives.andRet (srvL_pure ns))) (srv_add _ _).symm rfl
theorem srvH_pure (h : Str) : ∀ ns, Gives (srvH E.orc h ns) (outH E h ns).srv (outH E h ns).titles
  | [] => .ret _
  | .head content :: ns => by
    simp only [srvH]
    refine Gives.eq (Gives.andThen (srvL_pure content) (Gives.andThen (srvTitles_pure E content) (Gives.andRet (srvH_pure h ns)))) ?_ ?_
    · simp [outH, Out.srv, Out.asHead, Out.add, pruneL, outH_here E h ns]
    · simp [outH, Out.asHead, Out.add]
  | .text _ :: ns | .el .. :: ns | .html _ :: ns | .title _ :: ns | .block .. :: ns | .comp .. :: ns | .glob .. :: ns => srvH_pure h ns
end

end

end SvelteSSR.Pkg16SpecialElements07
