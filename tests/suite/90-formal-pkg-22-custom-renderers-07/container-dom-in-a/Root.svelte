<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
</script>
{#if state.b}<p>x<Child s={state.s} /></p>{/if}
