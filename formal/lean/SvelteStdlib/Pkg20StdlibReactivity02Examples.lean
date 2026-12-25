/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the hypotheses of the theorems of
  Pkg20StdlibReactivity02*.lean hold for concrete programs, and the examples of the requirements.
-/
import SvelteStdlib.Pkg20StdlibReactivity02Command

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02
namespace Examples

/-- An array. -/
def arr (l : List Val) : ObjD :=
  { iter := some (.ok { items := l }), props := (List.range l.length).zip l |>.map fun p => (.str (toString p.1), true, .ok p.2) }

/-- 0: `[1, 'one']`, 1: `[2, 'two']`, 2: `[1, 'uno']`, 3: `[[1, 'one'], [2, 'two'], [1, 'uno']]`;
    4: `{ 0: 'a', 1: 'b' }`, 5: `[{ 0: 'a', 1: 'b' }]`; 6: `['ab']`; 7: `[[1, 'one'], 5]`; 8: a generator of
    the elements of 3 that logs; 9: `{ a: 1, b: 'x' }`. -/
def objs : List ObjD :=
  [arr [.num 1, .str "one"], arr [.num 2, .str "two"], arr [.num 1, .str "uno"], arr [.obj 0, .obj 1, .obj 2],
   { props := [(.str "0", true, .ok (.str "a")), (.str "1", true, .ok (.str "b"))] }, arr [.obj 4], arr [.str "ab"],
   arr [.obj 0, .num 5],
   { iter := some (.ok { items := [.obj 0, .obj 1, .obj 2], ret := .finish, shared := true, log := some "g" }) },
   { props := [(.str "a", true, .ok (.num 1)), (.str "b", true, .ok (.str "x")), (.str "c", false, .ok .null)] }]

abbrev H := tableHost objs

/-- The entries of a new map, or the error. -/
def entries (m : Mode) (arg : Option Val) : Option (Except Err (List (Val × Val))) :=
  (newMap H m 10 {} arg).map fun r => r.2.map fun
    | .builtin d => d
    | .client st => st.data

/-- The hypotheses of `map_of_arrays`, and its result: a repeated key keeps its place and takes the last value. -/
example : IsArray (arr [Val.num 1, .str "one"]) [.num 1, .str "one"] := by
  refine ⟨rfl, fun n v h => ?_⟩
  match n with
  | 0 | 1 => simp at h; subst h; rfl
  | n + 2 => simp at h
example : contents [(.num 1, .str "one"), (.num 2, .str "two"), (.num 1, .str "uno")] =
    [(Val.num 1, Val.str "uno"), (.num 2, .str "two")] := by decide
example : ∀ m, entries m (some (.obj 3)) = some (.ok [(.num 1, .str "uno"), (.num 2, .str "two")]) := by
  intro m; cases m <;> rfl
example : contents [(.negZero, .num 1), (.nan, .num 2), (.num 0, .num 3), (.nan, .num 4)] =
    [(Val.num 0, Val.num 3), (.nan, .num 4)] := by decide

/-- `MapGives` holds for a generator, and so the hypothesis of `map_constructor` does, in every mode. -/
example (m : Mode) : ∃ s', MapGives H m {} (some (.obj 8)) [(.num 1, .str "one"), (.num 2, .str "two"), (.num 1, .str "uno")] s' := by
  have key : ∀ (m : Mode) L s', ¬ Skipped m (some (.obj 8)) →
      Iterates H (fun s v => some (readerOf (entryOf H) (destructure H) m s v)) {} (.obj 8) L s' → MapGives H m {} (some (.obj 8)) L s' := by
    intro m L s' hs h
    unfold MapGives Gives; rw [ite_eq_right hs]; exact h
  cases m <;> exact ⟨_, key _ _ _ (by simp [Skipped, Val.truthy])
    ⟨_, _, _, rfl, .cons rfl rfl (.cons rfl rfl (.cons rfl rfl (.nil _))), rfl⟩⟩

/-- The three hypotheses of `map_bad_element` and `map_prod_bad_element` (`[[1, 'one'], 5]`), and an element that only
    production mode rejects (`{ 0: 'a', 1: 'b' }`) or accepts (`'ab'`). -/
example : ∀ m, entries m (some (.obj 7)) = some (.error .typeError) := by intro m; cases m <;> rfl
example : ∃ s1 it L s2 s3, H.getIter {} (.obj 7) = (s1, .iter it) ∧
    Items H (fun s v => some (destructure H s v)) it s1 L s2 ∧ H.next s2 it = (s3, .value (.num 5)) ∧
    (Val.num 5).isObject = false ∧ (H.getIter s3 (.num 5)).2 = .notIterable :=
  ⟨_, _, _, _, _, rfl, .cons rfl rfl (.nil _), rfl, rfl, rfl⟩
example : entries .dev (some (.obj 5)) = some (.ok [(.str "a", .str "b")]) ∧ entries .prod (some (.obj 5)) = some (.error .typeError) :=
  ⟨rfl, rfl⟩
example : entries .dev (some (.obj 6)) = some (.error .typeError) ∧ entries .prod (some (.obj 6)) = some (.ok [(.str "a", .str "b")]) :=
  ⟨rfl, rfl⟩
/-- `map_not_iterable`, and the falsy value `0`, which only production mode accepts. -/
example : (Val.num 5).truthy = true ∧ H.getIter {} (.num 5) = ({}, .notIterable) := ⟨rfl, rfl⟩
example : entries .dev (some (.num 0)) = some (.error .typeError) ∧ entries .prod (some (.num 0)) = some (.ok []) := ⟨rfl, rfl⟩

/-- The hypotheses of `init_sequence` and `init_record`. -/
example : ∃ l s', Iterates H (strSeq H 10) {} (.obj 3) l s' ∧ l = [["1", "one"], ["2", "two"], ["1", "uno"]] :=
  ⟨_, _, ⟨_, _, _, rfl, .cons rfl rfl (.cons rfl rfl (.cons rfl rfl (.nil _))), rfl⟩, rfl⟩
example : ∃ s', Props H (.obj 9) {} [.str "a", .str "b", .str "c"] [("a", "1"), ("b", "x")] s' :=
  ⟨_, .cons rfl rfl rfl (.cons rfl rfl rfl (.skip rfl (.nil _)))⟩

/-- The hypotheses of `set_of_array` and `map_prod_of_strings`; `new Set(5)` and an iterator that throws (`nativeSet_throws`). -/
example : ∃ vs, (arr [Val.num 3, .negZero, .num 3, .num 0]).iter = some (.ok { items := vs }) ∧
    firstOcc (vs.map Val.canon) = [.num 3, .num 0] := ⟨_, rfl, by decide⟩
example : objs[6]? = some (arr [.str "ab"]) ∧
    (arr [Val.str "ab"]).iter = some (.ok { items := [('a', 'b', [])].map fun x => .str (String.ofList (x.1 :: x.2.1 :: x.2.2)) }) := ⟨rfl, rfl⟩
example : ∃ s', nativeSet (tableHost [{ iter := some (.ok { items := [.num 1], fin := some (.thrown (.str "next")) }) }]) 10 {}
    (some (.obj 0)) = some (s', .error (.thrown (.str "next"))) := ⟨_, rfl⟩

/-- A table of the parser that satisfies the hypothesis `Roundtrip` of `url_constructor`. -/
def rec1 : Cmd.Rec := { get := ["https:", "", "", "a.test", "", "/p", "", "?x=1"], host := "a.test", origin := "https://a.test",
                        href := "https://a.test/p?x=1", params := [("x", "1")] }
def table : Cmd.PTable := [("p?x=1", some "https://a.test/", some rec1), ("https://a.test/p?x=1", none, some rec1), ("//", none, none)]
example : Roundtrip (Cmd.recOracle [rec1]) (Cmd.recParser table) ∧ ∃ s b, (Cmd.recParser table).parse s b = some rec1 :=
  ⟨Cmd.roundB_sound _ _ (by decide), "p?x=1", some "https://a.test/", by decide⟩

/-- The hypotheses of `params_forms`: the environment of the command. -/
example (parse : String → FullURL.PList) :
    let E : Env TS Cmd.Rec := { H, O := Cmd.recOracle [rec1], P := Cmd.recParser table, u0 := rec1, initList := stdInit H parse 10 10 }
    E.initList = stdInit E.H parse 10 10 ∧ ∀ s y, E.H.toStr s (.str y) = (s, .ok y) := ⟨rfl, fun _ _ => rfl⟩

end Examples
end Pkg20StdlibReactivity02
end SvelteStdlib
