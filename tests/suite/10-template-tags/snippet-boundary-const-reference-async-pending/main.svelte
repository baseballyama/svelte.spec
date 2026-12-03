<svelte:options runes />

<svelte:boundary>
	{@const foo = 'bar'}
	{foo}
	{#snippet pending()}{foo}{/snippet}
</svelte:boundary>
