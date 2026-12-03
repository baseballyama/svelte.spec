<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet pending()}{x}{/snippet}
</svelte:boundary>
