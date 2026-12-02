<script>
	class Counter {
		count = $state(0);
		#count;
		#_count;

		constructor(initial_count) {
			this.count = initial_count;
			this.#count = 100;
			this.#_count = 100;
		}

		get plain() {
			return this.#count + this.#_count;
		}
	}

	const counter = new Counter(0);
</script>

<button onclick={() => counter.count++}>{counter.count} {counter.plain}</button>
