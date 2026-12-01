<script>
	function fail() {
		throw new Error('x');
	}
</script>

{#snippet fallback(error, reset)}<p>fallback {error.message} {typeof reset}</p>{/snippet}
<svelte:boundary failed={fallback}>
	<p>partial</p>
	{fail()}
</svelte:boundary>
