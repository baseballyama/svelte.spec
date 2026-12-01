{#snippet countdown(n)}
	<span>{n}</span>
	{#if n > 0}
		{@render countdown(n - 1)}
	{/if}
{/snippet}

{@render countdown(2)}
<p>{typeof n}</p>
