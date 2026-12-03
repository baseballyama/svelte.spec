<script>
	let { count } = $props();
	const d = $derived.by(() => {
		if (count === 1) throw new Error('kaboom');
		return count;
	});
</script>

<svelte:boundary onerror={(e) => console.log('inner onerror ' + e.message)}>
	<span>{d}</span>
	{#snippet failed()}<p>inner failed</p>{/snippet}
</svelte:boundary>
