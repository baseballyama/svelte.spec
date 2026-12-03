<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet failed()}{x}{/snippet}
</svelte:boundary>
