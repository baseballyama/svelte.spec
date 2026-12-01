<script>
	const notAFunction = 5;
	function onerror(error) {
		console.log(error instanceof TypeError);
	}
</script>

<svelte:boundary {onerror}>
	<div use:notAFunction></div>
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
