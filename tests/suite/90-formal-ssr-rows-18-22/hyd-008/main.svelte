<script>
	import { nodesOf } from './nodes.js';

	let s = $state("a");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#each s==="a"?["p","r","p"]:s==="b"?["p"]:[] as v0}{#each s==="a"?["r","u"]:s==="b"?["p","r","q"]:["p","u"] as v1 (v1)}{v1}{/each}{:else}{#key s}<span id="u" data-x={"u"}></span>{#key s}{/key}{/key}{#if s!=="b"}{#each s==="a"?["u","r"]:s==="b"?["q"]:["q","r","p"] as v0 (v0)}r{/each}{"p"}{:else}q{/if}{/each}u{s}
