<script>
	function fail() {
		throw new Error('x');
	}
	function attr($$anchor) {
		console.log('attribute snippet used');
	}
</script>

<svelte:boundary failed={attr}>
	{fail()}
	{#snippet failed()}<p>snippet</p>{/snippet}
</svelte:boundary>
