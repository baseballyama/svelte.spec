<script>
	import { nodesOf } from './nodes.js';

	let s = $state("b");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<b>r{#if s==="b"}<b>u{"r"+s}</b>{:else}<div>{s}</div><em data-x="u">p{"p"+s}</em>{"p"+s}{/if}</b>
