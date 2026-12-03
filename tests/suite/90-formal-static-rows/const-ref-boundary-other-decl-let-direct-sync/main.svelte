<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet other()}{x}{/snippet}
</svelte:boundary>
