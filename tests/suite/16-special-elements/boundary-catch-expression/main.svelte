<script>
	function fail() {
		throw new Error('expr');
	}
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<p>{fail()}</p>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
