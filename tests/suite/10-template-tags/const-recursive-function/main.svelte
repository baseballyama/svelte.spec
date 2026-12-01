{#if true}
	{@const f = (n) => (n > 0 ? f(n - 1) : 7)}
	<p>{f(2)}</p>
{/if}
