<script>
	async function setup() {
		await Promise.resolve();
		$effect(() => {});
	}

	try {
		await setup();
		console.log('no error');
	} catch (e) {
		console.log(e instanceof Error);
	}

	async function setup_before() {
		$effect(() => {
			console.log('effect created before await');
		});
		await Promise.resolve();
	}

	await setup_before();
</script>
