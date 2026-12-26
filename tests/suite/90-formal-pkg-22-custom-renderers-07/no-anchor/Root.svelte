<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
</script>
x{state.s}{#if state.b}<b>{state.s}</b>{/if}{#each state.l as i (i)}<i>{i}</i>{/each}
