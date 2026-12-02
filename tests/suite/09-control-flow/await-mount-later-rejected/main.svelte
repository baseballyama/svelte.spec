<script>
	const promise = Promise.reject(new Error('Test'));
	promise.catch(() => {});
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<svelte:boundary>
	{#if show}{#await promise}{/await}{/if}
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
