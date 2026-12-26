<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterZ from './EnterZ.svelte';
	let { children, p } = $props();
	enter("component C1");
</script>
<box>{#snippet s0()}<EnterZ what="snippet s0 of C1" /><row>y</row>{/snippet}<C4 p={s0} q={children} /><C3 />{@render s0?.()}</box><box><box>{#if true}<C3 p={p} q={p}><EnterZ what="snippet children of C1" />t</C3>{/if}x{#key 0}<C3 p={p}><EnterZ what="snippet children of C1" />t</C3><C4 p={p}><EnterZ what="snippet children of C1" />t</C4>{@render p?.()}{/key}</box></box>{#if true}<C2 p={p}><EnterZ what="snippet children of C1" />{#if true}x{/if}</C2>{/if}
