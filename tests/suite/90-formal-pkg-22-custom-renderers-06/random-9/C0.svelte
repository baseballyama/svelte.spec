<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterE from './EnterE.svelte';
	import { state } from './state.svelte.js';
	let { p, q, children } = $props();
	enter("component C0");
</script>
<C3 p={p}><EnterE what="snippet children of C0" />{@render (q ?? p)?.()}{#if true}<box><C2 q={q} /><C2 /></box>{/if}</C3><C4><EnterE what="snippet children of C0" />y</C4>{#if state.i0}{#snippet s0()}<EnterE what="snippet s0 of C0" /><C1 /><C4 p={q} q={p}><EnterE what="snippet children of C0" />xz</C4>{/snippet}{@render children?.()}{/if}
