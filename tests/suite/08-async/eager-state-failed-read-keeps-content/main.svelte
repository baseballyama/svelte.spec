<script>
	let data = $state.raw({ id: 'a' });
	const deferred = Promise.withResolvers();
</script>

<button onclick={() => (data = null)}>navigate</button>
<button onclick={() => deferred.resolve('b')}>resolve</button>

<svelte:boundary>
	{#if data}
		<p>{$state.eager(data.id)}</p>
	{:else}
		<p>{await deferred.promise}</p>
	{/if}
	{#snippet failed(error)}<p>failed</p>{/snippet}
</svelte:boundary>
