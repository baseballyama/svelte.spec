<script>
	function boom() {
		throw new Error('oops');
	}
</script>

<!-- $effect.tracking() is false during server rendering and true in a template effect on the client -->
<svelte:boundary>
	{#if $effect.tracking()}
		{boom()}
	{/if}
	<p>content</p>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<p>after</p>
