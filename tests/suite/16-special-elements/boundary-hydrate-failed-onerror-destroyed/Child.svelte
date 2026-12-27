<script>
	let { check, late, log = () => {} } = $props();
</script>

<svelte:boundary onerror={(e) => log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => log('inner ' + e.message)}>
		<p>{check()}</p>
		{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
	</svelte:boundary>
	{late()}
	{#snippet failed(e)}<p>outer failed {e.message}</p>{/snippet}
</svelte:boundary>
