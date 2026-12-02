{#snippet row(item)}
	{#each [item] as x}
		{#if x}
			<button onclick="go()">{x}</button>
		{/if}
	{/each}
{/snippet}

{@render row(1)}
