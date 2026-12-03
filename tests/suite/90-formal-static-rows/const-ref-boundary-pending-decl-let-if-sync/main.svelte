<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet pending()}{#if true}{x}{/if}{/snippet}
</svelte:boundary>
