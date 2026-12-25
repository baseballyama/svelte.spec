<script>
	import { look, t2_0 } from './trace.svelte.js';
</script>

{#each look(0) as k (k)}
	<svelte:boundary>
		<div id="e2" transition:t2_0.fn|global></div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{/each}
