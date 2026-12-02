<script>
	async function check(a) {
		await Promise.resolve();
		if (a) throw new Error('error');
		return 'ok';
	}

	let a = $state();
	let b = $derived(await check(a));
</script>

<button onclick={() => (a = 1)}>{b}</button>
