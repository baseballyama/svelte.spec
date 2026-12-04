<script>
	import { nodesOf } from './nodes.js';

	let s = $state("b");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#key s==="a"}{#if s!=="a"}{"r"+s}{:else}u{/if}{#each s==="a"?["u"]:s==="b"?["p","q","r"]:["q","p","r"] as v0}{:else}{"p"+s}{/each}{/key}
