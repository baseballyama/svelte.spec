/-
  Annex D.6 (SvelteRender), package 15-components-06: programs that satisfy the hypotheses of the
  theorems, checked by the kernel, and what fails without them.
-/
import SvelteRender.Pkg15Components06Create
import SvelteRender.Pkg15Components06Mount

namespace SvelteRender.Pkg15Components06

/-- The String "a". -/
def sa : Lit := .str [97]
/-- The Number `n`. -/
def num (n : Int) : Lit := .num (.fin n)

/-- A provider that sets "a" and a `createContext` context, and a descendant two levels below. -/
def provider : List Cmd :=
  [.op 0 .create, .op 1 (.elem (.var 0) 0), .op 2 (.elem (.var 0) 1), .op 3 (.elem (.var 0) 2),
    .enter, .op 9 (.set (.lit sa) (.lit (num 1))), .enter, .enter]

example : (run provider).ctx.cur = some 2 := by decide +kernel

/-- The hypotheses of `create_get`, `create_set`, `create_has` and `create_missing` hold here. -/
example : Is (run provider) (.var 1) .get 0 ∧ Is (run provider) (.var 2) .set 0 ∧ Is (run provider) (.var 3) .has 0 :=
  ⟨⟨1, by decide +kernel, by decide +kernel⟩, ⟨2, by decide +kernel, by decide +kernel⟩,
    ⟨3, by decide +kernel, by decide +kernel⟩⟩

/-- Both outcomes of `get()`: `missing_context` before `set`, and the value, undefined included, after it. -/
example : (run (provider ++ [.op 8 (.call (.var 1) []), .op 8 (.call (.var 2) []), .op 8 (.call (.var 1) []),
      .op 8 (.call (.var 3) [])])).log.drop 5 =
    [.err "missing_context", .val .undef, .val .undef, .val (.bool true)] := by decide +kernel

/-- The nearest of two providers (`create_get`). -/
example : (run (provider ++ [.op 8 (.call (.var 2) [.lit (num 1)]), .enter, .op 8 (.call (.var 2) [.lit (num 2)]),
      .enter, .op 8 (.call (.var 1) []), .leave, .leave, .op 8 (.call (.var 1) [])])).log.drop 5 =
    [.val (num 1).val, .val (num 2).val, .val (num 2).val, .val (num 1).val] := by decide +kernel

/-- **The hypothesis of `key_secret` is needed**: a program that reads a key of `getAllContexts()` holds
    the key of `createContext`, and `getContext` with it gives the value (context.create). -/
example : let p := provider ++ [.op 8 (.call (.var 2) [.lit (num 5)]), .op 7 (.keyAt 1)]
    (run p).vars 7 = .obj 0 ∧ (run p).heap[1]? = some (.fn .get 0) ∧
      (evalOp (run p) (.get (.var 7))).2 = .val (num 5).val := by decide +kernel

/-- `same_key` for +0 and -0, and `read_after_set` for NaN: these keys are not equal as values. -/
example : (run (provider ++ [.op 8 (.set (.lit (.num .negZero)) (.lit sa)), .op 8 (.get (.lit (num 0))),
      .op 8 (.set (.lit (.num .nan)) (.lit (num 3))), .op 8 (.get (.lit (.num .nan))),
      .op 8 (.has (.lit (num 1))), .op 8 .all])).log.drop 5 =
    [.val sa.val, .val sa.val, .val (num 3).val, .val (num 3).val, .val (.bool false),
      .map [(sa.val, (num 1).val), ((num 0).val, sa.val), (.num .nan, (num 3).val)]] := by decide +kernel

/-- Two trees mounted from an event handler, the first with a wrapper function (context.mount-isolation):
    the first sees the entry of the wrapper, the second does not. -/
def twoTrees : List Node :=
  [.mount none [.op 0 (.set (.lit sa) (.lit (num 1))), .comp [.op 1 (.get (.lit sa))]],
    .mount none [.comp [.op 1 (.get (.lit sa)), .op 1 (.has (.lit sa))]]]

example : (run (flatL twoTrees)).log = [.val (num 1).val, .val (num 1).val, .val .undef, .val (.bool false)] := by
  decide +kernel

/-- What the effects of the two trees read at the end (`earlier_trees`): the root context and the instance of
    the first tree have the entry of its wrapper, those of the second tree none. -/
example : (run (flatL twoTrees)).ctx.later =
    [.map [(sa.val, (num 1).val)], .map [(sa.val, (num 1).val)], .map [], .map []] := by decide +kernel

/-- **Without the hypothesis of `mount_isolation` that no context is current** a tree mounted by a component
    without the `context` option sees the entries of the wrapper of the outer tree
    (component.mount.context-parent). -/
example : (run (flatL [.mount none [.op 0 (.set (.lit sa) (.lit (num 1))),
      .comp [.mount none [.comp [.op 1 (.get (.lit sa))]], .mount (some []) [.comp [.op 1 (.get (.lit sa))]]]]])).log =
    [.val (num 1).val, .val (num 1).val, .val .undef] := by
  decide +kernel

/-- The hypotheses of `mounts_apart` hold for the second tree. -/
example : (evalOp (run (flatL [twoTrees[0]] ++ .mount none :: [.enter])) (.get (.lit sa))).2 = .val .undef :=
  (mounts_apart [twoTrees[0]] none [.comp [.op 1 (.get (.lit sa))]] [.enter] (by simp [flatL, flat]) (.lit sa)
    (by decide +kernel)
    (by
      intro a r es ha hr hg
      have h := region_mount (flatL [twoTrees[0]]) none [.enter] rfl (A := True) (by simp [Cmd.hasOpt])
      by_cases e : a = (run (flatL [twoTrees[0]])).ctx.recs.length
      · obtain ⟨m, hm⟩ := h.root
        rw [e, hm] at hr; cases hr; cases hg
      · rw [(h.new a r (by omega) hr).2 trivial] at hg; cases hg)).1

/-- The hypotheses of `wrapper_visible` hold at a point two instances below the wrapper, for the key "a"
    that only the wrapper has set; the conclusion gives its value there. -/
example : (run ([] ++ .mount none :: flatL [.op 0 (.set (.lit sa) (.lit (num 1)))] ++ .enter :: [.enter])).ctx.nearest 2
    sa.val = some (num 1).val := by
  obtain ⟨_, c, hc, h⟩ := wrapper_visible [] none [.op 0 (.set (.lit sa) (.lit (num 1)))] [.comp []] [.enter]
    (by simp [flatL, flat]) (by simp [Cmd.hasOpt])
  have : c = 2 := by
    have h2 : (run ([] ++ .mount none :: flatL [.op 0 (.set (.lit sa) (.lit (num 1)))] ++ .enter :: [.enter])).ctx.cur =
        some 2 := by decide +kernel
    exact Option.some.inj (hc.symm.trans h2)
  subst this
  rw [h sa.val (by decide +kernel)]
  decide +kernel

/-- The hypotheses of `key_secret` hold for a program that has made a key and set its context. -/
example : (∀ c ∈ provider ++ [.op 8 (.call (.var 2) [.lit (num 5)]), .op 8 .all], c.readsKey = false) ∧
    IsKey (run (provider ++ [.op 8 (.call (.var 2) [.lit (num 5)]), .op 8 .all])).heap 0 :=
  ⟨by decide +kernel, 1, .get, by decide +kernel⟩

/-- Two results of `createContext` in one program, with the keys 0 and 5 (`create_distinct`). -/
example : IsResult (run [.op 0 .create, .op 1 .create]).heap 4 0 ∧ IsResult (run [.op 0 .create, .op 1 .create]).heap 9 5 :=
  ⟨⟨1, 2, 3, by decide +kernel⟩, ⟨6, 7, 8, by decide +kernel⟩⟩

end SvelteRender.Pkg15Components06
