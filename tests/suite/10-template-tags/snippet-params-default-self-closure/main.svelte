{#snippet f(a = () => typeof a)}
	<p>{a()}</p>
{/snippet}

{@render f()}
