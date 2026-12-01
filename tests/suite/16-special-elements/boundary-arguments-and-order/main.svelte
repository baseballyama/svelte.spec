<script>
	const thrown = new Error('original');
	function fail() {
		throw thrown;
	}
	function onerror(error, reset) {
		console.log(['onerror', error === thrown, typeof reset, arguments.length]);
	}
</script>

<svelte:boundary {onerror}>
	{fail()}
	{#snippet failed(error, reset)}
		{console.log(['failed', error === thrown, typeof reset])}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
