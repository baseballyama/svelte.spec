<script>
	let count = $state(0);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => {
			count;
			return () => {
				console.log('teardown');
				throw new Error('boom');
			};
		});
		return '';
	})()}
	<p>content</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => count++}>inc</button>
