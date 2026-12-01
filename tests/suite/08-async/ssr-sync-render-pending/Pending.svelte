<svelte:boundary>
	<p>{await Promise.resolve('hello')}</p>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
