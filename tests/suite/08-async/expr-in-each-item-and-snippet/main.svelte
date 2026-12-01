<script>
	let items = $state([1, 2]);
	const get = (value) => Promise.resolve(value);
</script>

{#snippet row(item)}
	<li>{await get(item * 10)}</li>
{/snippet}

<button onclick={() => items.push(items.length + 1)}>add</button>

<ul>
	{#each items as item}
		{@render row(item)}
	{/each}
</ul>
