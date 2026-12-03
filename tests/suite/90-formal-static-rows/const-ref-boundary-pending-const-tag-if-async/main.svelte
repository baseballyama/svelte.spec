<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet pending()}{#if true}{x}{/if}{/snippet}
</svelte:boundary>
