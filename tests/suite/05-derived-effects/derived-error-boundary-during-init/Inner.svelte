<script>
	let d = $derived.by(() => {
		throw new Error('boom');
	});
	try {
		console.log('init value', d);
	} catch (e) {
		console.log('init caught ' + e.message);
	}
</script>

<p>inner</p>
