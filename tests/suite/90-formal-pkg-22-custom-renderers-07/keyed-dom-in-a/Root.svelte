<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
</script>
x{#each state.l as i (i)}{i}<Child i={i} s={state.s} />{/each}y
