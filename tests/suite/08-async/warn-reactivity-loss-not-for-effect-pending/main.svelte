<script>
	let value = $state('a');

	async function read(value) {
		await Promise.resolve();
		return value;
	}
</script>

<button onclick={() => (value = 'b')}>update</button>

<svelte:boundary>
	<p>{await read(value)}</p>
	{#if $effect.pending() > 0}<span>loading</span>{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
