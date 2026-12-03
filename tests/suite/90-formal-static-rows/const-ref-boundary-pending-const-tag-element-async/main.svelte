<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet pending()}<span>{x}</span>{/snippet}
</svelte:boundary>
