<script>
	try {
		$effect.pre(() => {
			throw new Error('first run');
		});
	} catch (error) {
		console.log(`caught ${error.message}`);
	}
</script>

<p>content</p>
