<svelte:options customRenderer="./a.js" />
<script>
	import Four from './Four.svelte';
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
</script>
{#if state.b}<Two />{:else}no{/if}{#each state.l as i (i)}<Four {i} />{/each}
