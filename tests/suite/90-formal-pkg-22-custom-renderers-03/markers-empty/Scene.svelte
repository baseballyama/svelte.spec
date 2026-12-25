<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
	let xs = $derived(state.xs);
</script>
{#if v}{/if}{#each xs as x}{/each}{#each xs as x}{:else}{/each}{#key v}{/key}{#await v then x}{/await}{#snippet s()}{/snippet}{@render s()}<Child /><Child>{#if v}{/if}</Child><svelte:element this={t} /><svelte:boundary></svelte:boundary><box>{#if v}{/if}{@render s()}</box>
