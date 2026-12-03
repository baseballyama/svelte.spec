<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet failed(x)}{x}{/snippet}
</svelte:boundary>
