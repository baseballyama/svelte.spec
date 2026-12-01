<script>
	let values = $state([1, 2]);

	async function total() {
		let sum = 0;
		// svelte-ignore await_reactivity_loss
		for await (const n of values) {
			sum += n;
		}
		return sum;
	}
</script>

<p>{await total()}</p>
