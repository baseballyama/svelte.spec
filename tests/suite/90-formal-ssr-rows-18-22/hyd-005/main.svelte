<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#if s==="c"}u{"r"}{#if s==="a"}{#each s==="a"?["r"]:s==="b"?["p"]:["r","q","r"] as v0}u{:else}{/each}{:else}r{/if}{:else}<span k={s} title={"u"}><b id="u">r</b>{#if s!=="b"}r{:else}{s}{/if}{#each s==="a"?["u","r","p"]:s==="b"?["r"]:[] as v0 (v0)}p{/each}</span>{/if}
