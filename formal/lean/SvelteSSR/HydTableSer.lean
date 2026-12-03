/-
  Annex D.7 (SvelteSSR): the hydratable table of a render with the concrete encoding `hser`
  (sec-annex-d-ssr-hydser-table).

  `HydTable.lean` states its theorems for any lawful `Ser`. This file instantiates them with
  `hser` of `HydSer.lean` and goes through the HTML of the script element: the final table of the
  calls of a render is written as the script element of SerializeHydratables (`scriptElem`),
  serialized (`serList`), parsed back (`parseHtml`) and executed (`run`). The client's call at the
  position of a server call that returned `v` then returns exactly `settled v`, the server's value
  with each promise settled with its fulfillment value (api.hydratable.client.transferred,
  api.hydratable.server.promise), not only a value that serializes like it.

  `hydratableSrv` compares serializations, so `SV N B` needs a decidable equality; the theorem
  holds for every instance (all of them agree with `=`), for example `Classical.decEq`.

  The calls of a render are still given as a list in render order: the core language of
  SvelteRender has no `hydratable` call, so they are not produced by `sRender`
  (sec-annex-d-ssr-hydser-not-proved).
-/
import SvelteSSR.HydTable

namespace SvelteSSR.HSer

open SvelteSSR SvelteSSR.Hydratable

variable {N B : Type} [DecidableEq N] [DecidableEq (SV N B)] (O : NumO N) (BO : BigO B) {E : Type}

/-- **The client's calls receive the server's settled values, through the HTML of the script**
    (api.hydratable.server.value, api.hydratable.server.same-key, api.hydratable.server.promise,
    api.hydratable.client.transferred, sec-serializehydratables step 5, sec-hydratable-client): run
    the calls of a render on the empty table of the render with `hser`; write the final table as
    the script element of SerializeHydratables, serialize it, parse it back and execute its text.
    A hydrating client that makes calls with the same keys in the same order (with any `fn`) gets,
    at the position of every server call that returned `v`, the value `settled v` without calling
    `fn` and without a warning. -/
theorem render_hydrate_hser (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
    (hn : ∀ c ∈ nonce, c ≠ '\x00') (cs cs' : List (Call (JV N B) E))
    (hkeys : cs'.map Call.key = cs.map Call.key) (i : Nat) (c : Call (JV N B) E) (v : JV N B)
    (t' : Table (JV N B) (SV N B)) (cl : Bool) (hc : cs[i]? = some c)
    (ho : (srvRun (hser O BO) dev [] cs).1[i]? = some (.ok v t' cl)) :
    (cliRun (hser O BO) dev ((hser O BO).run (scriptOfParsed (parseHtml (serList
        [scriptElem (L := Unit) (hser O BO) nonce hash (srvRun (hser O BO) dev [] cs).2]) :
        List (DNode Unit)))) cs')[i]? = some (.ok (settled v) false []) := by
  obtain ⟨e, he, hv⟩ := srvRun_entry (hser O BO) dev [] cs i c v t' cl hc ho
  have hok := srvRun_tableOK (hser O BO) dev [] cs (fun _ h => by simp at h)
  obtain ⟨c', hc'⟩ : ∃ c', cs'[i]? = some c' := by
    have hl : i < cs'.length := by
      have := congrArg List.length hkeys
      simp at this
      have : i < cs.length := (List.getElem?_eq_some_iff.mp hc).1
      omega
    exact ⟨cs'[i], List.getElem?_eq_getElem hl⟩
  have hkey : c'.key = c.key := by
    have := congrArg (fun l => l[i]?) hkeys
    simp [hc, hc'] at this
    exact this
  simp only [cliRun, List.getElem?_map, hc', Option.map_some]
  rw [hkey, transfer_hser O BO hO hB dev nonce hash _ hok hn c.key e he c'.fn, hv]

end SvelteSSR.HSer
