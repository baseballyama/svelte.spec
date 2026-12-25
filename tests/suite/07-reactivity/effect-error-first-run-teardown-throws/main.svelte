<script>
	try {
		$effect.pre(() => {
			$effect.pre(() => () => {
				console.log('teardown');
				throw new Error('teardown failed');
			});
			throw new Error('effect failed');
		});
	} catch (e) {
		console.log('caught ' + e.message);
	}
</script>

<p>ok</p>
