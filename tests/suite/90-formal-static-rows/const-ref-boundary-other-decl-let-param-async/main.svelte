<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet other(x)}{x}{/snippet}
</svelte:boundary>
