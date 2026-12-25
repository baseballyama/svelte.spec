<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let xs = $derived(state.xs);
</script>
a{#if v}b{v}{:else}c{/if}d{#each xs as x (x)}{x},{:else}none{/each}{w}{#key w}{w}{/key}<Child>e{w}</Child>{#snippet s(x)}<b>{x}</b>f{/snippet}{@render s(w)}{@render s(v)}g
