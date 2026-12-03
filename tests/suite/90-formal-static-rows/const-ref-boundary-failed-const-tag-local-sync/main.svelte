<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet failed()}{@const x = 2}{x}{/snippet}
</svelte:boundary>
