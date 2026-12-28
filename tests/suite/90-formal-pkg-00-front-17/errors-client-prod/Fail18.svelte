<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={(e, reset) => reset()}>
	<p>{fail()}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
