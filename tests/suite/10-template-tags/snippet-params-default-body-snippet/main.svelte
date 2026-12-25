{#snippet f(p = typeof b)}
	{#snippet b()}<b>inner</b>{/snippet}
	<p>{p}</p>
	{@render b()}
{/snippet}

{@render f()}
