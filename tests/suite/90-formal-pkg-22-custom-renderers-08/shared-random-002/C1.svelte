<svelte:options customRenderer="./z.js" />
<script>
	import { state } from './state.svelte.js';
</script>
c3<div>{state.s}</div>{#if state.c}f9{state.s}{/if}
