<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterA from './EnterA.svelte';
	let { children, q, p } = $props();
	enter("component C0");
</script>
{#snippet s0()}<EnterA what="snippet s0 of C0" />{#each Array(2)}{#snippet s1()}<EnterA what="snippet s1 of C0" />z<C2 q={children} />{/snippet}<cell><C3 /></cell>{#each Array(2)}y<C2><EnterA what="snippet children of C0" />t</C2><C2 q={q} />{/each}{/each}<box><C4 p={children} q={p} /><C2><EnterA what="snippet children of C0" /><C4 q={p}><EnterA what="snippet children of C0" />t</C4>yy</C2></box>{/snippet}x<cell>{#key 0}{#snippet s2()}<EnterA what="snippet s2 of C0" />{@render p?.()}{/snippet}<C1 /><box><C4><EnterA what="snippet children of C0" />t</C4></box>z{/key}</cell>
