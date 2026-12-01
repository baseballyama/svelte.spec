<script>
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary>
	<p>outer</p>
	<svelte:boundary onerror={() => console.log('inner onerror')}>
		<p>{fail()}</p>
	</svelte:boundary>
	{#snippet failed(e)}<p>outer failed {e.message}</p>{/snippet}
</svelte:boundary>
