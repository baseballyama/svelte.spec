<script>
	import { nodesOf } from './nodes.js';

	let s = $state("a");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#if s!=="b"}{#if s!=="c"}{:else}{s}<b title="u" data-x="r"><em id={s} data-x={s}>r{s}<section id={"p"}></section>r</em>{"p"+s}</b>{/if}{:else}<div title="u">r{"p"+s}<em k={"q"}>p{s}<b><b>{s}<em></em></b></b></em>q</div><span id="q" k="u">p{"p"+s}</span>{#key s==="c"}r{"q"+s}{/key}{/if}
