<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import EnterE from './EnterE.svelte';
	let { p, children, q } = $props();
	enter("component C4");
</script>
{#snippet s2()}<EnterE what="snippet s2 of C4" />{#snippet s3()}<EnterE what="snippet s3 of C4" />{#key 0}{@render p?.()}zy{/key}<row>{@render p?.()}</row>{/snippet}{@render children?.()}{/snippet}<box>{#if true}<box>{@render children?.()}z</box>{/if}{@render q?.()}</box>
