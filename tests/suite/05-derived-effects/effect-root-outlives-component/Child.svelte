<script>
	let { shared, register } = $props();
	register(
		$effect.root(() => {
			$effect(() => {
				console.log('root effect ' + shared.n);
			});
			return () => console.log('teardown');
		})
	);
</script>
