<script>
	function fail() {
		throw new Error('x');
	}
</script>

{#snippet fallback(error)}<p>attribute {error.message}</p>{/snippet}
<svelte:boundary failed={fallback}>
	<p>partial</p>
	{fail()}
	{#snippet failed(error, reset)}<p>snippet {error.message} {typeof reset}</p>{/snippet}
</svelte:boundary>
