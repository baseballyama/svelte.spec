<script>
	let b = $state(10);

	function iterator() {
		let step = 0;
		return {
			async next() {
				step += 1;
				if (step > 1) return { done: true };
				await 1;
				return { done: false, value: b };
			},
			[Symbol.asyncIterator]() {
				return this;
			}
		};
	}

	async function total() {
		let sum = 1;
		// svelte-ignore await_reactivity_loss
		for await (const n of iterator()) {
			sum += n;
		}
		return sum;
	}
</script>

<button onclick={() => b++}>b</button>
<p>{await total()}</p>
