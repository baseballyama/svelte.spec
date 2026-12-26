<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	import EnterH from './EnterH.svelte';
	let { p, children, q } = $props();
	enter("component C3");
</script>
{#each Array(2)}<cell>{#snippet s3()}<EnterH what="snippet s3 of C3" /><C4 p={p} q={p} /><C4 q={children} /><C4 q={p} />{/snippet}<C4 q={q} /><row><C4 q={children}><EnterH what="snippet children of C3" />t</C4>z<C4 p={p} q={p} /></row></cell><cell>{#snippet s4()}<EnterH what="snippet s4 of C3" /><C4><EnterH what="snippet children of C3" />t</C4>{/snippet}<C4 />{@render q?.()}<row>{@render children?.()}</row></cell>{/each}<cell>{#if true}<C4 />{@render p?.()}{/if}<C4 p={(p ?? p)} q={q} />{@render q?.()}</cell>z
