<script>
	let s = $state(0);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => () => {
			console.log('teardown');
			throw new Error('teardown failed');
		});
		$effect(() => {
			if (s === 1) throw new Error('effect failed');
		});
		return '';
	})()}
	<p>content</p>
</svelte:boundary>
<button onclick={() => s++}>inc</button>
