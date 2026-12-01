<svelte:boundary pending={null}>
	<p>content</p>
	{#snippet pending()}<p>snippet</p>{/snippet}
</svelte:boundary>
