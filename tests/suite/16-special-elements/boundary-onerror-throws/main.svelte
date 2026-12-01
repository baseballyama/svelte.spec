<script>
	import Thrower from './Thrower.svelte';
</script>

<svelte:boundary onerror={(e) => console.log('outer ' + e.message)}>
	<svelte:boundary
		onerror={(e) => {
			throw new Error('rethrown ' + e.message);
		}}
	>
		<Thrower />
		{#snippet failed()}<p>inner failed</p>{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}<p>outer failed: {e.message}</p>{/snippet}
</svelte:boundary>
