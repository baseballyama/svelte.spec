<script>
	function fail(message) {
		throw new Error(message);
	}
</script>

<svelte:boundary>
	<svelte:boundary>
		<p>{fail('in content')}</p>
		{#snippet failed()}<p>{fail('in failed')}</p>{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}<p>outer {e.message}</p>{/snippet}
</svelte:boundary>
