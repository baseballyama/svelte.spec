<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet pending(x)}{x}{/snippet}
</svelte:boundary>
