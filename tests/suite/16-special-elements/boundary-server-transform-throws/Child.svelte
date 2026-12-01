<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary>
	{fail()}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
