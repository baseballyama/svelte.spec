<script>
	let d;

	$effect.pre(() => {
		d = (() => {
			const value = $derived.by(() => {
				throw new Error('oops');
			});
			return () => value;
		})();
	});

	// the owner of the derived has completed its first run, the content of the boundary has not
	try {
		d();
		console.log('no exception');
	} catch (e) {
		console.log('caught ' + e.message);
	}
</script>

<p>child</p>
