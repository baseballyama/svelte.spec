<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet pending(x)}{x}{/snippet}
</svelte:boundary>
