<script>
	let { query } = $props();
	function search(q) {
		throw new Error(q);
	}
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<p>{search(query)}</p>
	{#snippet failed(error)}<p class="error">{error.message}</p>{/snippet}
</svelte:boundary>
