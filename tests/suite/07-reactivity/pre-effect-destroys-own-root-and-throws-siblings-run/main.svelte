<script>
	let s = $state(0);

	const stop = $effect.root(() => {
		$effect.pre(() => {
			if (s === 1) {
				stop();
				throw new Error('discarded');
			}
		});
	});
	$effect(() => {
		console.log('user ' + s);
	});
</script>

<button onclick={() => s++}>{s}</button>
