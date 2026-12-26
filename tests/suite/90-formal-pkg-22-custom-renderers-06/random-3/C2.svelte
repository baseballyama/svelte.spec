<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterE from './EnterE.svelte';
	let { p, q, children } = $props();
	enter("component C2");
</script>
{#snippet s1()}<EnterE what="snippet s1 of C2" />y{@render p?.()}<cell><C4 /></cell>{/snippet}{@render q?.()}<C3 p={s1}><EnterE what="snippet children of C2" />{#snippet s2()}<EnterE what="snippet s2 of C2" />xx<C4 q={q}><EnterE what="snippet children of C2" />y</C4>{/snippet}<cell>{#snippet s3()}<EnterE what="snippet s3 of C2" /><C3 q={p}><EnterE what="snippet children of C2" />t</C3><C3 p={p} q={p} /><C4 q={p} />{/snippet}{#each Array(2)}<C4 q={children}><EnterE what="snippet children of C2" />t</C4><C4 p={s1} q={p} />{/each}<C3 />{#if true}<C4 p={p} /><C3 p={s1} />{/if}</cell>x{#if true}<C3><EnterE what="snippet children of C2" />x<C4 /></C3><C4 />{/if}</C3><row><cell>x{@render p?.()}</cell>{#if true}<C4><EnterE what="snippet children of C2" />{@render p?.()}</C4>{@render p?.()}{/if}</row>
