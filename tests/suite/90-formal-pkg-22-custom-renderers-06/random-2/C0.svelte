<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterA from './EnterA.svelte';
	let { q, p, children } = $props();
	enter("component C0");
</script>
{#snippet s0()}<EnterA what="snippet s0 of C0" />{#key 0}<row><C3 q={q}><EnterA what="snippet children of C0" />t</C3><C1><EnterA what="snippet children of C0" />t</C1></row>{/key}<box>{#snippet s1()}<EnterA what="snippet s1 of C0" /><C3 q={p}><EnterA what="snippet children of C0" />t</C3><C4 p={q} q={p}><EnterA what="snippet children of C0" />t</C4><C4 q={p} />{/snippet}<row>x</row><box>z<C4 />{@render s1?.()}</box><C4><EnterA what="snippet children of C0" /><C1 p={q} q={s1} />y</C4></box>{/snippet}{#each Array(2)}<C4 p={p}><EnterA what="snippet children of C0" /><C4 p={children} q={children} />{#key 0}z{/key}<box>x</box></C4>{/each}<C4 p={p} />y
