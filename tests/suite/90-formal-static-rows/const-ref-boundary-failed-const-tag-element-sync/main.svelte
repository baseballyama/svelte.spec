<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet failed()}<span>{x}</span>{/snippet}
</svelte:boundary>
