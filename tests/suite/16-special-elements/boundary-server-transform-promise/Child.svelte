<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary>
	{fail()}
	{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
