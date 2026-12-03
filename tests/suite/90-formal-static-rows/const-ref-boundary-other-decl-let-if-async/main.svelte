<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet other()}{#if true}{x}{/if}{/snippet}
</svelte:boundary>
