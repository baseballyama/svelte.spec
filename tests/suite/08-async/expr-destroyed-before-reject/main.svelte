<script>
	let show = $state(true);
	let reject;
	const promise = new Promise((_, r) => (reject = r));
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => reject(new Error('late'))}>reject</button>

<output>
	<svelte:boundary>
		{#if show}
			<p>{await promise}</p>
		{:else}
			<p>hidden</p>
		{/if}

		{#snippet pending()}
			<p>pending</p>
		{/snippet}

		{#snippet failed(error)}
			<p>failed: {error.message}</p>
		{/snippet}
	</svelte:boundary>
</output>
