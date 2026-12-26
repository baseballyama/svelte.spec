<svelte:options customRenderer="./z.js" />
<script>
	import { state } from './state.svelte.js';
</script>
f9{#if state.c}{state.s}j8{state.s}{:else}{state.s}{/if}
