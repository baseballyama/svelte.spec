<script>
	let count = $state(0);
	const destroy = $effect.root(() => {
		$effect(() => {
			console.log('run ' + count);
			return () => console.log('teardown ' + count);
		});
	});
</script>

<button onclick={() => { count++; destroy(); }}>destroy</button>
