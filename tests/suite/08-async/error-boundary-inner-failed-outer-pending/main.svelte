<svelte:boundary>
	<svelte:boundary>
		<p>{await Promise.reject(new Error('inner'))}</p>

		{#snippet failed(error)}
			<p>inner failed: {error.message}</p>
		{/snippet}
	</svelte:boundary>
	<p>{await Promise.resolve('sibling')}</p>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}

	{#snippet failed(error)}
		<p>outer failed: {error.message}</p>
	{/snippet}
</svelte:boundary>
