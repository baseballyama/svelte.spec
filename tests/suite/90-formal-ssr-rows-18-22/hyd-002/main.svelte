<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<span title="r">{#each s==="a"?[]:s==="b"?["u","p","u"]:[] as v0}u{"p"}{:else}r<em k={s}>u</em>{s}{/each}</span>
