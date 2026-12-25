<script>
	let data = $state.raw({ id: 'a' });
</script>

<button onclick={() => (data = null)}>clear</button>

<svelte:boundary>
	{#if data}
		{@const id = data.id}
		<p>{$state.eager(id)}</p>
	{:else}
		<p>none</p>
	{/if}
	{#snippet failed(e)}<p>failed: {e.message}</p>{/snippet}
</svelte:boundary>
