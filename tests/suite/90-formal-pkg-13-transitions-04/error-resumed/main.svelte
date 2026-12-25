<script>
	import { listen, look, t2_0, t2_1, write } from './trace.svelte.js';

	export { write, listen };
</script>

<svelte:boundary>
	<div id="e1"></div>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e2" in:t2_0.fn out:t2_1.fn></div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
