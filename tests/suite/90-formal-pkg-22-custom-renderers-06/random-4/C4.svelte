<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import EnterA from './EnterA.svelte';
	let { p, q, children } = $props();
	enter("component C4");
</script>
{#snippet s13()}<EnterA what="snippet s13 of C4" /><row>{#snippet s14()}<EnterA what="snippet s14 of C4" />{@render p?.()}{/snippet}{@render q?.()}{@render s14?.()}{@render s14?.()}</row>{@render children?.()}{/snippet}{@render q?.()}
