<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterZ from './EnterZ.svelte';
	import { state } from './state.svelte.js';
	let { q, children, p } = $props();
	enter("component C0");
</script>
{#if state.i0}{#snippet s0()}<EnterZ what="snippet s0 of C0" />{#snippet s1()}<EnterZ what="snippet s1 of C0" /><C2 p={q}><EnterZ what="snippet children of C0" />t</C2><C3 p={(children ?? children)} q={q}><EnterZ what="snippet children of C0" />t</C3>{/snippet}{@render s1?.()}{/snippet}<box>y<C4 /></box><C3><EnterZ what="snippet children of C0" />{#key 0}<C2 /><C2 p={p} />{@render p?.()}{/key}<C3 p={s0} /></C3><C1 p={p} q={(p ?? q)}><EnterZ what="snippet children of C0" />{@render (children ?? q)?.()}</C1>{/if}z
