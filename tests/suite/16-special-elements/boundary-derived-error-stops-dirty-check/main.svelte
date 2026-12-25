<script>
	let n = $state(0);
</script>

<svelte:boundary>
	{let a = $derived.by(() => {
		if (n > 0) throw new Error('boom');
		return n;
	})}
	{let b = $derived(a + 1)}
	{let c = $derived(n * 2)}

	<p>{b + c}</p>

	{#snippet failed(e)}<p>{e.message}</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
