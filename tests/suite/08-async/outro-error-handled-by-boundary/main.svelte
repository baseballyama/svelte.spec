<script>
	let show = $state(true);

	function broken() {
		throw new Error('outro failed');
	}
</script>

<button onclick={() => (show = false)}>hide</button>

<svelte:boundary>
	{#if show}<p out:broken>content</p>{/if}
	{#snippet failed(error)}<i>{error.message}</i>{/snippet}
</svelte:boundary>
