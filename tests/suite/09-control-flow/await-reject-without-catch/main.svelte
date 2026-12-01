<script>
	let reject;
	const promise = new Promise((_, r) => (reject = r));
</script>

<button onclick={() => reject(new Error('oops'))}>reject</button>
<svelte:boundary>
	<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>

	{#snippet failed(error)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>
