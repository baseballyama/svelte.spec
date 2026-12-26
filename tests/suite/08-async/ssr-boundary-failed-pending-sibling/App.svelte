<script>
	let { a, b } = $props();
</script>

<svelte:boundary>
	{await a}{await b}
	{#snippet failed(error)}
		<p>failed {error}</p>
	{/snippet}
</svelte:boundary>
