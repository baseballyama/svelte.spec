<script>
	let count = $state(0);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect.pre(() => {
			if (count === 1) throw new Error('pre failed');
		});
		return '';
	})()}
	<p>{count}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => count++}>inc</button>
