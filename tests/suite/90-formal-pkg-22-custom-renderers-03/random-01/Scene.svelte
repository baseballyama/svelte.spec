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
{#each xs as n1 (n1)} {:else}{#if w}{@const n3 = w}<template><!--note 5-->  <leaf /></template><template hidden={v}> <leaf /><leaf /></template>{/if}{#if v}{@const n12 = w}{#if n12}{@const n13 = v}<leaf /><!--note 15-->{/if}{/if}<Child p={w}>{#key v} <leaf />{/key}{#if v}{@const n20 = v}tt<!--note 23-->{/if}<li Aa="k{w}" data-X="" hidden="{v}" style="">{w}t</li></Child>{/each}<svelte:element this={t} Aa="" hidden="{w}">{#each xs as n28}<viewBox Aa="{v}" {...o}><!--note 30--> t</viewBox>{:else}<g>{#snippet sn33(xn33)}{v}<leaf />{v}{/snippet}{@render sn33(w)}{@render sn33(v)}</g>{#key v}tt{/key}{/each}<Child p><g>{#snippet sn41(xn41)}<!--note 42-->t{/snippet}{@render sn41(w)}{@render sn41(v)}</g><g>{#snippet sn44(xn44)}<!--note 45--> t{/snippet}{@render sn44(w)}{@render sn44(w)}</g></Child></svelte:element>
