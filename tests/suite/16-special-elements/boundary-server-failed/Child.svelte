<script>
	function fail() {
		throw new Error('x');
	}
</script>

<p>before</p>
<svelte:boundary onerror={() => console.log('onerror')}>
	<p>partial</p>
	{fail()}
	{#snippet failed(error, reset)}<p>{error.message} {typeof reset} {String(reset())}</p>{/snippet}
</svelte:boundary>
