<script>
	let d = $derived.by(() => {
		throw new Error('boom');
	});
	const results = [];
	for (let i = 0; i < 2; i++) {
		try {
			results.push(d);
		} catch (e) {
			results.push(e.message);
		}
	}
</script>

<p>{results.join(',')}</p>
