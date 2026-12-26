<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
</script>
{#snippet shown()}<one>{state.s}</one>{#if state.b}<svelte:boundary>in<two></two></svelte:boundary>{/if}{/snippet}{@render shown()}{#key state.s}<svelte:element this={'box'} {...{ u: state.u, w: state.w }}>{state.s}{#each state.l as i (i)}{i}{/each}</svelte:element>{/key}<svelte:boundary><three>{state.s}</three><Child /></svelte:boundary>
