<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import EnterZ from './EnterZ.svelte';
	import { state } from './state.svelte.js';
	let { children, q, p } = $props();
	enter("component C0");
</script>
{#if state.i0}<box><cell><C2 /></cell></box><box><C3 q={(children ?? q)}><EnterZ what="snippet children of C0" />y</C3><row>y</row><C1><EnterZ what="snippet children of C0" />{@render p?.()}</C1></box><C2 p={q}><EnterZ what="snippet children of C0" />x</C2>{/if}<C2 p={p} />{#key 0}<C2 p={children} q={children} /><C2 p={p}><EnterZ what="snippet children of C0" />{@render (children ?? p)?.()}{#if true}x{/if}{#if true}{@render q?.()}{/if}</C2>{/key}
