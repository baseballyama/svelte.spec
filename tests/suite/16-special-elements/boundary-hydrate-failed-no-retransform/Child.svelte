<script>
	let { check } = $props();
</script>

<svelte:boundary onerror={(e) => console.log(['onerror', e.message])}>
	<p>{check()}</p>
	{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
