<script>
	let { check } = $props();
</script>

<svelte:boundary onerror={(e) => console.log(['onerror', e])}>
	<p>{check()}</p>
	{#snippet failed(e)}<p>{e.label}</p><span>{e.n}</span>{/snippet}
</svelte:boundary>
