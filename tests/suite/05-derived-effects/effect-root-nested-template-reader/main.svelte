<script>
	let count = $state(0);
	let started = false;

	const store = {
		get count() {
			if (!started) {
				started = true;
				$effect.root(() => {
					$effect(() => {
						console.log(`root ${count}`);
					});
				});
			}
			return count;
		}
	};
</script>

<button onclick={() => count++}>{store.count}</button>
