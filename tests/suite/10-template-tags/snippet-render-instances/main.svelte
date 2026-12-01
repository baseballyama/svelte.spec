{#snippet counter(label)}
	{let n = $state(0)}
	<button onclick={() => n++}>{label}{n}</button>
{/snippet}

{@render counter('a')}
{@render counter('b')}
