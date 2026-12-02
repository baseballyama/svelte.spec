<script>
	function delay(value, ms) {
		console.log(`start ${value}`);
		return new Promise((f) =>
			setTimeout(() => {
				console.log(`end ${value}`);
				f(value);
			}, ms)
		);
	}

	console.log('sync');
	const a = await delay('a', 10);
	console.log(`after ${a}`);
	let b = $derived(await delay('b', 1));
	console.log(`after ${b}`);
</script>

<p>{a} {b}</p>
