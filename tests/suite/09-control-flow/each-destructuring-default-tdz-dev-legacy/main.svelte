<script>
	let items = [{ a: 1, c: 2 }];
</script>

<svelte:boundary>
	<p>{#each items as { a, b = c, c }}{a}{b}{c}{/each}</p>

	{#snippet failed(error)}
		<p>{error.name}</p>
	{/snippet}
</svelte:boundary>
