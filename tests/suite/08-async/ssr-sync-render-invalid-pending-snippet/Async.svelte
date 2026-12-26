<svelte:boundary>
	<p>content</p>

	{#snippet pending()}
		<p>{await Promise.resolve('loading')}</p>
	{/snippet}
</svelte:boundary>
