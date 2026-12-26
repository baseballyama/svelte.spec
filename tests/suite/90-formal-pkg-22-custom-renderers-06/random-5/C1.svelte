<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterZ from './EnterZ.svelte';
	let { children, q, p } = $props();
	enter("component C1");
</script>
{#snippet s0()}<EnterZ what="snippet s0 of C1" />{#snippet s1()}<EnterZ what="snippet s1 of C1" />{#snippet s2()}<EnterZ what="snippet s2 of C1" />y<C2 p={children} /><C2 q={q} />{/snippet}<C2 />{#if true}<C4><EnterZ what="snippet children of C1" />t</C4>{/if}<cell>x{@render s2?.()}</cell>{/snippet}<C2><EnterZ what="snippet children of C1" />{#snippet s3()}<EnterZ what="snippet s3 of C1" />zz{/snippet}<C2 p={s1}><EnterZ what="snippet children of C1" />z</C2></C2>{/snippet}<C3><EnterZ what="snippet children of C1" /><C4 /></C3>{@render p?.()}<C2><EnterZ what="snippet children of C1" />{@render children?.()}</C2>
