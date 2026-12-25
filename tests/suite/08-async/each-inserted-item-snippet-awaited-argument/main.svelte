<script>
	const items = $state([Promise.resolve('a')]);
	const { promise, resolve } = Promise.withResolvers();
</script>

<button onclick={() => items.push(promise)}>add</button>
<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => resolve('b')}>resolve</button>

{#snippet row(label)}
	<i>{label}</i>
{/snippet}

<output>
	{#each items as item (item)}
		{@render row(await item)}
	{/each}
</output>
