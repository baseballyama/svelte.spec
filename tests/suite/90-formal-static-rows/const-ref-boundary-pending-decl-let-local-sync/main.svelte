<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet pending()}{@const x = 2}{x}{/snippet}
</svelte:boundary>
