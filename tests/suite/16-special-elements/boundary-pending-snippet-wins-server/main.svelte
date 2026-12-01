{#snippet attr()}<p>attribute</p>{/snippet}
<svelte:boundary pending={attr}>
	<p>content</p>
	{#snippet pending()}<p>snippet</p>{/snippet}
</svelte:boundary>
