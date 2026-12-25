<script>
	let s = $state(0);

	const stop = $effect.root(() => {
		$effect.pre(() => {
			console.log('inner ' + s);
			if (s === 1) stop();
		});
	});
	$effect.pre(() => {
		console.log('pre ' + s);
	});
	$effect(() => {
		console.log('user ' + s);
	});
</script>

<button onclick={() => s++}>{s}</button>
