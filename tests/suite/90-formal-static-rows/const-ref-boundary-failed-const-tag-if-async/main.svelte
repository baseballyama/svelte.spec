<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet failed()}{#if true}{x}{/if}{/snippet}
</svelte:boundary>
