<script>
	let show = $state(true);
	const d = Promise.withResolvers();

	function log(v) {
		console.log(v);
		return v;
	}
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => d.resolve('a')}>resolve</button>
<svelte:boundary>
	{#if show}
		{const before = log('before')}
		{const a = await d.promise}
		{const b = log('declaration')}
		{@const c = log('const')}
		<p>{before} {a} {b} {c}</p>
	{/if}

	{#snippet pending()}
		<i>loading</i>
	{/snippet}
</svelte:boundary>
