<script>
	import { listen, look, t2_0, write } from './trace.svelte.js';

	export { write, listen };
</script>

<svelte:boundary>
	<div id="e1"></div>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{#if look(0).length}
	<svelte:boundary>
		<div id="e2" out:t2_0.fn={t2_0.params}></div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{/if}
