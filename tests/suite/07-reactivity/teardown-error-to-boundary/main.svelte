<script>
	let count = $state(0);
	let thrown = false;
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => {
			count;
			return () => {
				if (!thrown) {
					thrown = true;
					throw new Error('teardown failed');
				}
			};
		});
		return '';
	})()}
	<p>{count}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => count++}>inc</button>
