<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let t = $derived(state.t);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
{#key v}<svelte:boundary><viewBox title="t" c:d={w} {...o}> </viewBox>t</svelte:boundary><svelte:element this="Lit" bB="{v}" data-X="{v}" c:d="{w}"> <button bB="k{v}" title="{v}" c:d={v}>tt<!--note 11--></button><a-b {...o} c:d="">  {w}</a-b></svelte:element><svelte:element this={t} bB="k{v}">{#key v}<leaf /><!--note 19-->{/key}<box Aa="t" bB="k{v}"> {w}</box></svelte:element>{/key} <a-b c:d>{#key w}{#key v} {/key}{#await v then n28}t<!--note 30-->{/await}{/key}<svelte:element this={t} Aa="{v}" bB="{v}" title="t" hidden="k{v}" c:d="k{w}"><svelte:boundary>t<leaf /></svelte:boundary><svelte:element this={t} data-X>t</svelte:element><li Aa="k{v}" data-X="{v}">t</li></svelte:element></a-b><viewBox Aa={v} data-X title="k{v}" hidden=""><Child p><svelte:element this={t} bB="k{v}" c:d="{w}"><leaf /> </svelte:element>{#key w}t{/key}</Child></viewBox>
