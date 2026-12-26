<script>
	import C from './C.svelte';
	import { none } from './lib.js';
	let s = $state(null);
	const plain = null;
	let o = $state({ f: { g: undefined } });
</script>

{#snippet p(x)}({@render x?.(1)}){/snippet}{#snippet t(n)}<i>{n}</i>{/snippet}{@render s?.()}{@render plain?.()}{@render none?.()}{@render o.f.g?.()}{@render o?.h?.()}{@render undefined?.()}{@render null?.()}{@render p()}{@render p(null)}{@render p(t)}
<C /><C f={null} /><C f={t}>c</C>{#each [null, t] as e}{@const k = e}<b>{@render e?.(2)}{@render k?.(3)}</b>{/each}
