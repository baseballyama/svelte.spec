<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{fail()}
	{#snippet failed(e)}<p>{e.message}</p>{/snippet}
</svelte:boundary>
