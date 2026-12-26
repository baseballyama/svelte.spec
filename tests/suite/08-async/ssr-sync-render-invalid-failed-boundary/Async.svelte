<svelte:boundary>
	<p>{await Promise.resolve('hello')}</p>

	{#snippet failed(error)}
		<p>failed {error}</p>
	{/snippet}
</svelte:boundary>
