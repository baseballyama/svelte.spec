<script>
	const reason = new Error('boom');
</script>

<svelte:boundary>
	<p>{await Promise.reject(reason)}</p>
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>

<p>{await Promise.reject(new Error('outside'))}</p>
