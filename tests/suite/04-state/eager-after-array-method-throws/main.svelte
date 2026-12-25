<script>
	let list = $state([3, 1, 2]);
	let count = $state(0);

	// never settles for a value other than 0, so the change of count stays pending
	const slow = (value) => (value === 0 ? 0 : new Promise(() => {}));

	function failing() {
		try {
			list.sort(() => {
				throw new Error('boom');
			});
		} catch {}
	}
</script>

<button onclick={failing}>sort</button>
<button onclick={() => count++}>increment</button>
<p>{$state.eager(count)}</p>
<output>{await slow(count)}</output>
