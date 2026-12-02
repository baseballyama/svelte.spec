<script>
	let count = $state(0);

	$effect.pre(() => {
		console.log('outer start ' + count);
		$effect.pre(() => {
			console.log('inner ' + count);
		});
		console.log('outer end ' + count);
	});
</script>

<button onclick={() => (count += 1)}>Count: {count}</button>
