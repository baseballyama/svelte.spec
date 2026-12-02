<script>
	let count = $state(0);
	const d = $derived.by(() => {
		if (count === 1) throw new Error('kaboom');
		return count;
	});
</script>

<button onclick={() => count++}>change</button>
<svelte:boundary onerror={() => console.log('caught alone')}>
	{d}
	{#snippet failed()}<p>failed alone</p>{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('caught with state')}>
	{count} / {d}
	{#snippet failed()}<p>failed with state</p>{/snippet}
</svelte:boundary>
