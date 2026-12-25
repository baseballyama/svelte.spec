<script>
	let b = $state(10);

	function iterator() {
		let step = 0;
		return {
			async next() {
				step += 1;
				if (step === 1) return { done: false, value: 1 };
				if (step === 2) return { done: false, value: b };
				return { done: true };
			},
			[Symbol.asyncIterator]() {
				return this;
			}
		};
	}

	async function total() {
		let sum = 0;
		for await (const n of iterator()) {
			sum += n;
			// svelte-ignore await_reactivity_loss
			await 1;
		}
		return sum;
	}
</script>

<button onclick={() => b++}>b</button>
<p>{await total()}</p>
