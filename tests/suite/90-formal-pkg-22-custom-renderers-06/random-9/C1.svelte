<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import EnterA from './EnterA.svelte';
	let { p, children } = $props();
	enter("component C1");
</script>
{#snippet s1()}<EnterA what="snippet s1 of C1" />{@render p?.()}{/snippet}{@render children?.()}
