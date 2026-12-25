<script>
	function fail() {
		throw new Error('content');
	}
</script>

<svelte:boundary>
	<p>outer content</p>
	<svelte:boundary onerror={() => {}}>
		<svelte:boundary>
			{fail()}
			{#snippet failed(e)}<p>inner {e}</p>{/snippet}
		</svelte:boundary>
	</svelte:boundary>
	{#snippet failed(e)}<p>outer {e}</p>{/snippet}
</svelte:boundary>
