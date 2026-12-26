<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import B2 from './B2.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	enter("component B");
</script>
{#if state.two}<row><Dom /></row><B2 />{/if}
