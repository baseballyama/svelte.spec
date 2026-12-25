<script>
	import { listen, look, t2_0, write } from './trace.svelte.js';

	export { write, listen };
</script>

<svelte:boundary>
	<div id="e1"></div>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	{#if look(0).length}
		<div id="e2" in:t2_0.fn></div>
	{/if}
</svelte:boundary>
