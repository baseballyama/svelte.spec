<script>
	function fail() {
		console.log('content created');
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={() => console.log('outer onerror')}>
	<svelte:boundary
		onerror={(e, reset) => {
			console.log('inner onerror');
			reset();
		}}
	>
		{fail()}
	</svelte:boundary>
	{#snippet failed()}<p>outer failed</p>{/snippet}
</svelte:boundary>
