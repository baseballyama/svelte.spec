{#snippet f(a)}
	<button onclick={() => { [a] = [1]; }}>{a}</button>
{/snippet}
{@render f(0)}
