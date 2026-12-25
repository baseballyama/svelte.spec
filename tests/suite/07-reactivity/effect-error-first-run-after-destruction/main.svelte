<script>
	let s = $state(0);

	const stop = $effect.root(() => {
		$effect.pre(() => {
			if (s !== 1) return;
			try {
				$effect.pre(() => {
					stop();
					throw new Error('inner');
				});
			} catch (e) {
				console.log('caught ' + e.message);
			}
		});
	});
</script>

<button onclick={() => s++}>inc</button>
