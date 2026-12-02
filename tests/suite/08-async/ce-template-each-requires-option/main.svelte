{#each await Promise.resolve([1, 2]) as n}
	<p>{n}</p>
{/each}
