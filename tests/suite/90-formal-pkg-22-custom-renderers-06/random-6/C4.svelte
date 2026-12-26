<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import EnterH from './EnterH.svelte';
	let { children, p, q } = $props();
	enter("component C4");
</script>
{#snippet s5()}<EnterH what="snippet s5 of C4" />{#snippet s6()}<EnterH what="snippet s6 of C4" />{#snippet s7()}<EnterH what="snippet s7 of C4" />z{@render children?.()}{/snippet}<box>{@render p?.()}</box>{/snippet}{@render q?.()}{@render q?.()}<row>{@render children?.()}{@render s6?.()}{@render p?.()}</row>{/snippet}{@render q?.()}
