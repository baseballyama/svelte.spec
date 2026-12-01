<script>
	const outer = Promise.withResolvers();
	const inner = Promise.withResolvers();
</script>

<button onclick={() => outer.resolve('outer')}>outer</button>
<button onclick={() => inner.resolve('inner')}>inner</button>

<svelte:boundary>
	<h1>{await outer.promise}</h1>

	<svelte:boundary>
		<h2>{await inner.promise}</h2>

		{#snippet pending()}
			<p>loading inner</p>
		{/snippet}
	</svelte:boundary>

	{#snippet pending()}
		<p>loading outer</p>
	{/snippet}
</svelte:boundary>
