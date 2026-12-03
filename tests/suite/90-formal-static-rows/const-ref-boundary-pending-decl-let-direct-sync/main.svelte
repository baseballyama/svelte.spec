<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet pending()}{x}{/snippet}
</svelte:boundary>
