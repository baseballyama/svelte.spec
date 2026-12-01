<script>
	let show = $state(true);
	const deferred = Promise.withResolvers();
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => deferred.resolve('late')}>resolve</button>

<svelte:boundary>
	{#if show}
		<p>{await deferred.promise}</p>
	{/if}

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
