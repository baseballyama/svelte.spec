<script>
	const never = new Promise(() => {});

	function load() {
		throw new Error('no');
	}
</script>

<svelte:boundary onerror={(e) => console.log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => console.log('inner ' + e.message)}>
		<p>{await never}</p>
		{#snippet pending()}<p>{load()}</p>{/snippet}
		{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
	</svelte:boundary>
	<p>after</p>
</svelte:boundary>
