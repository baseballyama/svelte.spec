<script>
	async function load(n) {
		$inspect.trace('load');
		await Promise.resolve();
		if (n < 0) throw new Error('negative');
		return n * 2;
	}

	load(2).then((v) => console.log('value', v));
	load(-1).catch((e) => console.log('error', e.message));
</script>
