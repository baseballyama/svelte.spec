<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	{fail()}
	{#snippet failed()}<b>failed</b>{/snippet}
</svelte:boundary>
