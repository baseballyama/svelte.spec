<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={(e) => console.log('outer onerror ' + e.message)}>
	<svelte:boundary onerror={(e) => console.log('inner onerror ' + e.message)}>
		<p>{fail()}</p>
		{#snippet failed(e)}<p>inner failed {e.message}</p>{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}<p>outer failed {e.message}</p>{/snippet}
</svelte:boundary>
