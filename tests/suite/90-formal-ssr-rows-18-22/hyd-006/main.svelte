<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#if s==="b"}<span k="q">{s}</span>{#if s!=="c"}{#key s==="c"}q{"u"+s}{/key}{:else}{#key s==="a"}r{/key}{#each s==="a"?["r"]:s==="b"?[]:["r","p"] as v0 (v0)}r{/each}{/if}{:else}{#key s}{#each s==="a"?["q","u"]:s==="b"?["r","u"]:["q","r","p"] as v0 (v0)}q{/each}{/key}{/if}
