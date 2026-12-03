<script>
	const d = $derived.by(() => {
		throw new Error('derived failed');
	});
	// read while the owner effect of the derived (the component's) runs for the first time
	try {
		d;
		console.log('no exception');
	} catch (e) {
		console.log('caught ' + e.message);
	}
</script>

<p>child</p>
