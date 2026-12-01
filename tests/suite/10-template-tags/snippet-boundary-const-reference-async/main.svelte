<svelte:boundary>
	{const foo = 'bar'}
	{foo}
	{#snippet failed()}{foo}{/snippet}
</svelte:boundary>
