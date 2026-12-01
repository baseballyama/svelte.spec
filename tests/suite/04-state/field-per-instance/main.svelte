<script>
	class Counter {
		#count = $state(0);

		get count() {
			return this.#count;
		}

		increment() {
			this.#count++;
		}
	}

	const a = new Counter();
	const b = new Counter();
</script>

<button onclick={() => a.increment()}>{a.count}</button>
<button onclick={() => b.increment()}>{b.count}</button>
