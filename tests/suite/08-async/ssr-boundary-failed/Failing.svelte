<svelte:boundary>
	<p>{await Promise.reject(new Error('boom'))}</p>

	{#snippet failed(error)}
		<p>failed {error.message}</p>
	{/snippet}
</svelte:boundary>
