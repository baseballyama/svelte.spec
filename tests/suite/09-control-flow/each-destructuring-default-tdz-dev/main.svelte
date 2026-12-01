<script>
	const items = [{ a: 1, c: 2 }];
</script>

<svelte:boundary>
	<p>{#each items as { a, b = c, c }}{b}{/each}</p>

	{#snippet failed(error)}
		<p>{error.name}</p>
	{/snippet}
</svelte:boundary>
