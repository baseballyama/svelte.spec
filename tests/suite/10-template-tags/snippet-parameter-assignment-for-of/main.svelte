{#snippet f(a)}
	<button onclick={() => { for (a of [1]); }}>{a}</button>
{/snippet}
{@render f(0)}
