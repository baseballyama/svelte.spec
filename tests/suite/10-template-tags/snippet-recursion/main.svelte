{#snippet countdown(n)}
	{#if n > 0}<span>{n}</span>{@render countdown(n - 1)}{:else}{@render done()}{/if}
{/snippet}

{#snippet even(n)}{#if n > 0}e{@render odd(n - 1)}{/if}{/snippet}
{#snippet odd(n)}{#if n > 0}o{@render even(n - 1)}{/if}{/snippet}
{#snippet done()}<b>!</b>{/snippet}

<p>{@render countdown(3)}</p>
<p>{@render even(4)}</p>
