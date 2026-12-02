<script>
	let rejectFirst;
	const first = new Promise((_, r) => (rejectFirst = r));
	let promise = $state(first);
</script>

<button onclick={() => (promise = new Promise(() => {}))}>replace</button>
<button onclick={() => rejectFirst(new Error('stale'))}>reject first</button>
<svelte:boundary>
	<output>{#await promise}<i>pending</i>{:then v}<b>{v}</b>{/await}</output>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
