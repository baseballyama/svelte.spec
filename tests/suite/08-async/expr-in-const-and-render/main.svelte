<script>
	let n = $state(1);
	const get = (value) => Promise.resolve(value);
</script>

{#snippet show(value)}
	<span>{value}</span>
{/snippet}

<button onclick={() => n++}>more</button>

{#if true}
	{@const doubled = await get(n * 2)}
	<p>{doubled}</p>
{/if}

{@render show(await get(n * 3))}
