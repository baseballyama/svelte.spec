<script>
	let { load, log = () => {} } = $props();
</script>

<svelte:boundary onerror={(e) => log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => log('inner ' + e.message)}>
		<p>content</p>
		{#snippet pending()}<p>{load()}</p>{/snippet}
		{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
	</svelte:boundary>
	<p>after</p>
</svelte:boundary>
