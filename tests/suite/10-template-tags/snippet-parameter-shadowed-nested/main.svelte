{#snippet foo(item)}
	{#if item}
		{const item = 1}
		<p>{item}</p>
	{/if}
{/snippet}

{@render foo(5)}
