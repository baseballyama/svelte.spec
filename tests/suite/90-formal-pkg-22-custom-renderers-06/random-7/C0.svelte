<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterA from './EnterA.svelte';
	let { p, q, children } = $props();
	enter("component C0");
</script>
<box>{#snippet s0()}<EnterA what="snippet s0 of C0" />{#snippet s1()}<EnterA what="snippet s1 of C0" />z{@render p?.()}{/snippet}<C4 p={p} />{/snippet}<box>{@render q?.()}</box>{@render children?.()}</box>{@render q?.()}<cell><cell><C4><EnterA what="snippet children of C0" /><C3 /></C4>{@render q?.()}</cell><C4 p={q} />{@render p?.()}</cell>
