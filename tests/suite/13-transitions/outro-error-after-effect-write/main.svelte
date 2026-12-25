<script>
	let show = $state(true);
	let trigger = $state(false);

	$effect(() => {
		if (trigger) show = false;
	});

	function broken() {
		throw new Error('outro failed');
	}
</script>

<button onclick={() => (trigger = true)}>hide</button>

<svelte:boundary>
	{#if show}<p out:broken>content</p>{/if}
	{#snippet failed(error)}<i>{error.message}</i>{/snippet}
</svelte:boundary>
