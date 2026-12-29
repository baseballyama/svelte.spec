<script>
	export const server = globalThis.document?.querySelector('main p');
	function boom() {
		throw new Error('oops');
	}
</script>

{#snippet text()}a{/snippet}

<p>x</p>
<svelte:boundary>
	<div>{@render text()}</div>
	<span>{$effect.tracking() ? boom() : 'server'}</span>
	{#snippet failed(error)}<i>failed: {error.message}</i>{/snippet}
</svelte:boundary>
<p>after</p>
