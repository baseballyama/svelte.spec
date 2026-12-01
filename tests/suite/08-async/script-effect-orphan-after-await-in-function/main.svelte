<script>
	async function setup_before() {
		$effect(() => {
			console.log('effect created before await');
		});
		await Promise.resolve();
	}

	await setup_before();

	async function setup() {
		await Promise.resolve();
		$effect(() => {});
	}

	try {
		await setup();
		console.log('no error');
	} catch (e) {
		console.log('caught');
		// let the error escape so that its code can be checked
		setTimeout(() => {
			throw e;
		});
	}
</script>
