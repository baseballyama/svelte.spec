<script>
	let items = $state([{ a: 1, b: 2, c: 3 }]);
</script>

<button onclick={() => (items[0].b = undefined)}>remove</button>
<svelte:boundary>
	<p>{#each items as { a, b = String(c), c }}{b}{/each}</p>

	{#snippet failed(error)}
		<p>{error.name}</p>
	{/snippet}
</svelte:boundary>
