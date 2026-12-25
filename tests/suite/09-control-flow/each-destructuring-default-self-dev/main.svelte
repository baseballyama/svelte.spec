<svelte:boundary>
	<p>{#each [{}] as { a = a }}{a}{/each}</p>

	{#snippet failed(error)}
		<p>{error.name}</p>
	{/snippet}
</svelte:boundary>
