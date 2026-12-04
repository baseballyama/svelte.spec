<script>
	import { nodesOf } from './nodes.js';

	let s = $state("b");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{"q"+s}<em k="p" data-x="r">{#if s!=="b"}{:else}r{/if}</em>
