<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterH from './EnterH.svelte';
	let { q, p, children } = $props();
	enter("component C2");
</script>
{#snippet s2()}<EnterH what="snippet s2 of C2" />{#snippet s3()}<EnterH what="snippet s3 of C2" /><row><C3><EnterH what="snippet children of C2" />t</C3>{@render q?.()}<C3 p={p} q={q} /></row>{#if true}<C3 p={p}><EnterH what="snippet children of C2" />t</C3>z<C3><EnterH what="snippet children of C2" />t</C3>{/if}y{/snippet}{@render s3?.()}<C3 p={q}><EnterH what="snippet children of C2" /><row>{@render (s3 ?? q)?.()}<C3 p={p} />z</row></C3>z{/snippet}<cell><C3 />{#if true}<C3 q={s2}><EnterH what="snippet children of C2" /><C4><EnterH what="snippet children of C2" />t</C4><C3 p={p}><EnterH what="snippet children of C2" />t</C3><C4><EnterH what="snippet children of C2" />t</C4></C3>{/if}</cell><C3 p={children}><EnterH what="snippet children of C2" /><cell>{#snippet s4()}<EnterH what="snippet s4 of C2" /><C4 p={p}><EnterH what="snippet children of C2" />t</C4>{@render (q ?? q)?.()}{@render q?.()}{/snippet}{@render children?.()}</cell></C3>
