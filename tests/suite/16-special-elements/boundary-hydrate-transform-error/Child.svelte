<script>
	function boom() {
		throw new Error('oops');
	}
</script>

<!-- $effect.tracking() is false during server rendering and true in a template effect on the client -->
<svelte:boundary onerror={(e) => console.log(['onerror', e.message])}>
	<span>{$effect.tracking() ? boom() : 'server'}</span>
	{#snippet failed(e)}<p>failed: {e.message}</p>{/snippet}
</svelte:boundary>
