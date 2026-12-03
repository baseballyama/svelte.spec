<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet other()}{@const x = 2}{x}{/snippet}
</svelte:boundary>
