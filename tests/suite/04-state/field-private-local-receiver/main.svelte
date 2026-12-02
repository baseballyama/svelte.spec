<script>
	class Counter {
		#count = $state();

		constructor() {
			const instance = this;
			instance.#count = 1;
		}

		get count() {
			return this.#count;
		}

		get count2() {
			const instance = this;
			return instance.#count;
		}

		inc() {
			const instance = this;
			instance.#count++;
		}
	}

	const counter = new Counter();
</script>

<button onclick={() => counter.inc()}>{counter.count} {counter.count2}</button>
