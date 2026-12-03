<svelte:boundary>
	<p>{await Promise.reject(new Error('x'))}</p>
	{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
