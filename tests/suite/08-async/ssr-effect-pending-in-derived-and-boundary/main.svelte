<script>
	let count = $derived($effect.pending());
</script>

<p>{count}</p>
<svelte:boundary>
	<p>{await Promise.resolve('x')} {$effect.pending()}</p>
</svelte:boundary>
