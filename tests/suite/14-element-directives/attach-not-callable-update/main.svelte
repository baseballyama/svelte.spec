<script>
	let on = $state(true);
	function fn(node) {
		console.log('attach');
		return () => console.log('cleanup');
	}
	function onerror(error) {
		console.log('error', error instanceof TypeError);
	}
</script>

<svelte:boundary {onerror}>
	<button onclick={() => (on = false)}>break</button>
	<div {@attach on ? fn : {}}></div>
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
