<script>
	let c = $state(0);
</script>

<button onclick={() => c++}>inc</button>
<svelte:boundary onerror={(e) => console.log('handled ' + e.message)}>
	{(() => {
		$effect(() => {
			const n = c;
			console.log('run ' + n);
			if (n === 1) throw new Error('boom');
			return () => console.log('teardown of run ' + n);
		});
		return '';
	})()}
</svelte:boundary>
