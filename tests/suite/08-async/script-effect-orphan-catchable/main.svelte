<script>
	async function foo() {
		await 0;
		$effect(() => {
			console.log('this effect is orphaned');
		});
	}

	try {
		await foo();
		console.log('not thrown');
	} catch (e) {
		console.log('caught');
		// let the error escape so that its code can be checked
		setTimeout(() => {
			throw e;
		});
	}

	const after = await Promise.resolve('script continued');
</script>

<p>{after}</p>
