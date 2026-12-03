<script>
	let count = $state(0);
	const d = $derived.by(() => {
		if (count === 1) throw new Error('kaboom');
		return count;
	});
</script>

<button onclick={() => count++}>change</button>
<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{count} / {d}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
