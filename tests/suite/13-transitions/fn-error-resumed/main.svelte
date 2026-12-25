<script>
	let show = $state(true);

	const long = () => ({ duration: 100 });

	function boom() {
		throw new Error('in');
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

<svelte:boundary onerror={(e) => console.log(`outer ${e.message}`)}>
	{#if show}
		<svelte:boundary onerror={(e) => console.log(`inner ${e.message}`)}>
			<p out:long in:boom></p>
			{#snippet failed()}<i>inner failed</i>{/snippet}
		</svelte:boundary>
	{/if}
	{#snippet failed()}<i>outer failed</i>{/snippet}
</svelte:boundary>
