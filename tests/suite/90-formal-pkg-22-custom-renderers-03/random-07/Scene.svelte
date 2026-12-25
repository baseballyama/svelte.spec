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
{#if v}{@const n1 = v}{#key v}<viewBox Aa="" hidden={n1} {...o}><!--note 4--><leaf /></viewBox>{/key}{/if}<!--note 5-->{#key w}<Child p>{#if v}{@const n8 = v} t{/if}{#if v}{@const n11 = v}<leaf />{/if}</Child><li hidden c:d="k{w}"><svelte:element this={t} data-X="k{w}" hidden={v}><!--note 15--> <leaf /></svelte:element><a-b {...o} Aa bB="" data-X={v} hidden={w}><leaf /></a-b></li>{/key}
