<script>
	let s = $state(3);

	$effect.pre(() => {
		console.log(`run ${s}`);
		$effect(() => {
			console.log('child');
			return () => {
				console.log('child teardown');
				s = 0;
			};
		});
	});
</script>

<button onclick={() => (s = 5)}>s</button>
