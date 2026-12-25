/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: the hypotheses of the theorems are
  satisfiable, on a host with the own properties of ECMA-262 (`esHost`) and on one that lacks a
  set method and has more names on `Date.prototype` (`oddHost`); and the installed methods are not there
  before the first construction in this model, so the theorems about them are not vacuous.
-/
import SvelteStdlib.R20Command
import SvelteStdlib.Pkg20StdlibReactivity01Program
import SvelteStdlib.Pkg20StdlibReactivity01Calls

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01
namespace Examples

/-- The own properties of the built-in prototypes, a part of those of ECMA-262 and of the URL Standard. -/
def esOwn : Cls → List (PKey × HPrp)
  | .map => (.str "constructor", .constructor) :: (.toStringTag, .tag "Map") ::
      (MapM.all.filter fun m => coreKey m.key).map fun m => (m.key, stdMap m)
  | .set => (.str "constructor", .constructor) :: (.toStringTag, .tag "Set") ::
      (SetM.body ++ SetM.lazy).map fun m => (m.key, stdSet m)
  | .date => [(.str "constructor", .constructor), (.toPrimitive, .method .toPrimitive)] ++
      ["getTime", "setTime", "getUTCHours", "setUTCHours", "toString", "valueOf", "toUTCString"].map
        (fun n => (PKey.str n, HPrp.method (.str n))) ++ [(.str "toGMTString", .method (.str "toUTCString"))]
  | .url => (.str "constructor", .constructor) :: UrlM.all.map fun m =>
      (m.key, if m = .toString ∨ m = .toJSON then .method m.key else .accessor m.key m.setter.isSome)
  | .params => (.str "constructor", .constructor) :: ParM.all.map fun m =>
      (m.key, if m = .size then .accessor m.key false else .method (if m = .iterator then .str "entries" else m.key))

/-- A host whose `Date` has getTime() and setTime(t) only as results. -/
def esHost : Host FullURL.PList where
  own := esOwn
  dateOf args := match args with | [.num n] => some n | _ => none
  dres _ _ t := match t with | some n => .num n | none => .nan
  dset _ args _ := match args with | [.num n] => (some n, .num n) | _ => (none, .nan)
  url := R20Cmd.oracle
  parser := R20Cmd.parser
  u0 := []

theorem esHost_std : Std esHost := stdB_sound esHost (by decide +kernel)

theorem esHost_iter : IterStd esHost := esHost_std.iter

/-- The host without `Set.prototype.union`, and with other names on `Date.prototype`. -/
def oddHost : Host FullURL.PList :=
  { esHost with own := fun c => match c with
      | .set => (esOwn .set).filter fun e => e.1 ≠ .str "union"
      | .date => esOwn .date ++ [(.str "getFoo", .method (.str "getFoo")), (.str "tomorrow", .method (.str "tomorrow")),
          (.str "other", .method (.str "other"))]
      | c => esOwn c }

/-- `new` returns an object in both variants, for each class (the hypothesis `h` of the theorems). -/
example : ∀ v ∈ [Variant.client, .server],
    ∀ init ∈ [Init.map [(.num 1, .str "a")], .set [.num 1], .date [.num 0], .url "https://a.test/?a=1", .params [("a", "1")]],
    (step esHost (after esHost v []) (.new .svelte init)).2 = .val (.ref 0) := by decide +kernel

/-- The methods exist after the first construction, also on `oddHost`. -/
example : (∀ m ∈ SetM.lazy, (step oddHost (after oddHost .client [.new .svelte (.set [])]) (.own .set m.key)).2 = .own true false) ∧
    (∀ n ∈ ["getFoo", "tomorrow", "getTime", "setTime", "valueOf", "toGMTString"],
      (step oddHost (after oddHost .client [.new .svelte (.date [])]) (.own .date (.str n))).2 = .own true false) ∧
    (step oddHost (after oddHost .client [.new .svelte (.date [])]) (.own .date (.str "other"))).2 = .own false false := by
  decide +kernel

/-- Before the first construction this model has none of them (implementation-defined,
    sec-svelteset-lazy-methods). -/
example : (∀ m ∈ SetM.lazy, (step esHost (after esHost .client []) (.own .set m.key)).2 = .own false false) ∧
    (step esHost (after esHost .client [.new .builtin (.set [])]) (.own .set (.str "union"))).2 = .own false false := by
  decide +kernel

/-- A method that the host lacks exists and throws a TypeError when it is called. -/
example : (run oddHost (World.init .client) [.new .svelte (.set [.num 1]), .method 0 (.str "union") [.ref 0],
      .method 0 (.str "difference") [.ref 0], .instanceof 1 .svelte .set]).2 =
    [.val (.ref 0), .typeError, .val (.ref 1), .val (.bool true)] := by decide +kernel

/-- The brand check: the hypotheses of `brand`, and the methods that perform none. -/
example : checks .map (.str "get") = true ∧ checks .set (.str "union") = true ∧ checks .url (.str "href") = true ∧
    (run esHost (World.init .client) [.new .builtin (.map [(.num 1, .num 2)]), .call .svelte .map (.str "get") 0 [.num 1],
      .call .svelte .map (.str "getOrInsert") 0 [.num 1, .num 3], .call .svelte .map .iterator 0 [],
      .call .svelte .map (.str "getOrInsertComputed") 0 [.num 5, .num 3], .new .svelte (.map []),
      .call .svelte .map (.str "get") 2 [.num 1]]).2 =
    [.val (.ref 0), .typeError, .val (.num 2), .val (.ref 1), .typeError, .val (.ref 2), .val .undef] := by decide +kernel

/-- A program of `subclass_program` in which the results of the overriding methods differ from those of
    the built-in object, and those of the built-in methods do not. -/
def mixed : List Op :=
  [.new .svelte (.map [(.num 1, .num 2)]), .method 0 (.str "has") [.num 1], .call .builtin .map (.str "delete") 0 [.num 1],
   .method 0 (.str "has") [.num 1], .call .builtin .map (.str "has") 0 [.num 1], .method 0 (.str "set") [.num 3, .num 4],
   .call .builtin .map (.str "entries") 0 [], .next 1, .next 1, .tag 1]

example : (∀ o ∈ mixed, coreOp o) ∧ (run esHost (World.init .client) mixed).2[3]? = some (.val (.bool true)) ∧
    (run esHost (World.init .client) (mixed.map Op.builtin)).2[3]? = some (.val (.bool false)) ∧
    (run esHost (World.init .client) mixed).2.drop 4 = (run esHost (World.init .client) (mixed.map Op.builtin)).2.drop 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o ho
    simp only [mixed, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | exact Or.inl rfl | exact (by decide : coreKey _ = true)
  all_goals decide +kernel

/-- Two objects with the same contents (the hypotheses of `native_same_as_builtin`), for a map after writes. -/
example : let ops := [Op.new .svelte (.map [(.num 1, .num 2)]), .new .builtin (.map []), .method 0 (.str "set") [.num 3, .num 4],
      .method 1 (.str "set") [.num 1, .num 2], .method 1 (.str "set") [.num 3, .num 4]]
    contents (after esHost .client ops) 0 = contents (after esHost .client ops) 1 := rfl

/-- The hypotheses of the theorems about the other properties of `SvelteDate.prototype`. -/
example : alookup (esHost.own .date) .toPrimitive = some (.method .toPrimitive) ∧
    alookup (esHost.own .date) (.str "constructor") = some .constructor := by decide +kernel

/-- The hypothesis of `new_url_contents` holds for a URL Standard whose records are their serializations. -/
def strHost : Host String where
  own := esOwn
  dateOf _ := none
  dres _ _ _ := .undef
  dset _ _ t := (t, .undef)
  url := { get := fun u _ => u, set := fun _ _ v => v, host := id, origin := id, href := id,
           parseQ := fun _ => [], ser := fun _ => "", sortL := id }
  parser := { parse := fun s _ => some s }
  u0 := ""

example : ∀ u, ∃ u', strHost.parser.parse (strHost.url.href u) none = some u' ∧
    ∀ m, hostUrl strHost m u' = hostUrl strHost m u := fun u => ⟨u, rfl, fun _ => rfl⟩

-- The built-in `searchParams` of a `SvelteURL` works on its URL: a write through it is seen by the
-- built-in getters, and one of the overriding method by it; the component source keeps the old value.
#guard (run esHost (World.init .client) [.new .svelte (.url "https://a.test/?a=1"), .query 0 (.str "get") [.str "a"],
      .query 0 (.str "append") [.str "b", .str "2"], .call .builtin .url (.str "search") 0 [], .get 0 (.str "search"),
      .method 1 (.str "set") [.str "a", .str "7"], .query 0 .iterator []]).2 =
    [.val (.ref 0), .val (.str "1"), .val .undef, .val (.str "?a=1&b=2"), .val (.str "?a=1"), .val .undef,
     .seen [(.str "a", .str "7")]]

/-- The keys of `native_query` on `esHost`. -/
example : ∀ m ∈ ParM.all, ∃ p, alookup (esHost.own .params) m.key = some p ∧ (p = .method m.key ∨
    (∃ b, p = .accessor m.key b) ∨ m = .iterator ∧ p = .method (.str "entries")) := by
  intro m _
  cases m <;> first
    | exact ⟨_, rfl, Or.inl rfl⟩ | exact ⟨_, rfl, Or.inr (Or.inl ⟨_, rfl⟩)⟩ | exact ⟨_, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

end Examples
end Pkg20StdlibReactivity01
end SvelteStdlib
