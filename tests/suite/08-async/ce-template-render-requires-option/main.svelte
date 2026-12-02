{#snippet show(value)}
	<p>{value}</p>
{/snippet}

{@render show(await Promise.resolve(1))}
