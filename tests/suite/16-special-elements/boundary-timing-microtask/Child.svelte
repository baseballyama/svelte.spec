<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary>
	{fail()}
	{#snippet failed()}<b>failed</b>{/snippet}
</svelte:boundary>
