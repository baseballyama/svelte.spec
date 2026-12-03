<svelte:boundary>
	{@const x = 1}
	{x}
	{#snippet other()}<span>{x}</span>{/snippet}
</svelte:boundary>
