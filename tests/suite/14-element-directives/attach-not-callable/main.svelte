<script>
	const notAFunction = { x: 1 };
	function onerror(error) {
		console.log(error instanceof TypeError);
	}
</script>

<svelte:boundary {onerror}>
	<div {@attach notAFunction}></div>
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
