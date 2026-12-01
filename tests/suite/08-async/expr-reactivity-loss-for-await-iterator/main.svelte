<script>
	let a = $state(10);

	async function total() {
		let step = 0;
		const iterator = {
			async next() {
				step += 1;
				if (step === 1) return { done: false, value: 1 };
				if (step === 2) return { done: false, value: a };
				return { done: true, value: undefined };
			},
			[Symbol.asyncIterator]() {
				return this;
			}
		};

		let sum = 0;
		for await (const n of iterator) {
			sum += n;
		}
		return sum;
	}
</script>

<button onclick={() => a++}>a</button>
<p>{await total()}</p>
