<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<span data-x="u" k={"u"+s}><em><div><em data-x={"r"}></em><section data-x={s}>{s}</section></div></em></span>{#if s==="c"}{#key s}{#each s==="a"?["u","p","p"]:s==="b"?[]:["q"] as v0}p{"r"}{:else}{"r"}{/each}{/key}{"q"+s}{#if s==="c"}{#key s}{"p"}{/key}<div k="q"></div>{#each s==="a"?["p","u"]:s==="b"?["u","q","p"]:["p"] as v0 (v0)}q{v0}{/each}{:else}q{/if}{:else}u{s}{/if}
