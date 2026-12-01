<script>
	function fail() {
		throw new Error('x');
	}
</script>

{#snippet fallback(error)}<p>fallback {error.message}</p>{/snippet}
<svelte:boundary failed={fallback}>
	{fail()}
</svelte:boundary>
