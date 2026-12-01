<script>
	let outer = $state(0);
	let inner = $state(0);
	$effect(() => {
		const o = outer;
		console.log('outer ' + o);
		$effect(() => {
			console.log('inner ' + o + ' ' + inner);
			return () => console.log('inner teardown ' + o);
		});
		return () => console.log('outer teardown ' + o);
	});
</script>

<button onclick={() => outer++}>outer</button>
<button onclick={() => inner++}>inner</button>
