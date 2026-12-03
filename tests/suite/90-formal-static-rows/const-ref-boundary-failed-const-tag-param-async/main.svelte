<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet failed(x)}{x}{/snippet}
</svelte:boundary>
