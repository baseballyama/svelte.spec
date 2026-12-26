<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
</script>
{#if state.b}<one><Child /></one>{#each state.l as i (i)}{i}{/each}{/if}
