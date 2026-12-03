<script>
	let show = $state(true);

	function t() {
		return {};
	}

	function boom() {
		throw new Error('out');
	}
</script>

<button onclick={() => (show = false)}>out</button>

<svelte:boundary onerror={(e) => console.log(`outer ${e.message}`)}>
	{#if show}
		<svelte:boundary onerror={(e) => console.log(`inner ${e.message}`)}>
			<p out:t={boom()}></p>
			{#snippet failed()}<i>inner failed</i>{/snippet}
		</svelte:boundary>
	{/if}
	{#snippet failed()}<i>outer failed</i>{/snippet}
</svelte:boundary>
