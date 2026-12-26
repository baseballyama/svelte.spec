<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import EnterA from './EnterA.svelte';
	let { p, children } = $props();
	enter("component C4");
</script>
{#snippet s5()}<EnterA what="snippet s5 of C4" />{#snippet s6()}<EnterA what="snippet s6 of C4" />{#snippet s7()}<EnterA what="snippet s7 of C4" />{@render p?.()}{@render children?.()}{/snippet}{@render p?.()}{/snippet}{@render p?.()}{@render children?.()}{/snippet}{@render children?.()}
