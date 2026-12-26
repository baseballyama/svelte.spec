<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import EnterA from './EnterA.svelte';
	let { p, children } = $props();
	enter("component C1");
</script>
{#if true}<C2><EnterA what="snippet children of C1" />{#snippet s0()}<EnterA what="snippet s0 of C1" /><C3 p={p}><EnterA what="snippet children of C1" />t</C3><C3 p={children}><EnterA what="snippet children of C1" />t</C3>z{/snippet}z{@render s0?.()}</C2>{@render p?.()}{/if}y
