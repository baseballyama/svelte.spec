<script>
	function label() {
		console.log('label');
		return 'load';
	}

	async function load(n) {
		$inspect.trace(label());
		await Promise.resolve();
		return n * 2;
	}

	load(1).then((v) => console.log('value', v));
</script>
