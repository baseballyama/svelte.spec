<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
</script>
{state.s}<Child t={state.s} b={state.b} l={state.l}><i>{state.s}</i>{#each state.l as j (j)}{j}{/each}</Child>
