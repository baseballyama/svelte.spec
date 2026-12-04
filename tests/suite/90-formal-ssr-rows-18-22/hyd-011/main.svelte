<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#if s!=="c"}{#each s==="a"?[]:s==="b"?["p","r","p"]:["p","u"] as v0}<span></span>p{"q"+v0}{:else}q{/each}{:else}<section title="p"></section>{#key s}{/key}{/if}
