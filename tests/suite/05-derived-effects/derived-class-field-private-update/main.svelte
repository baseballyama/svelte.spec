<script>
	class Counter {
		base = $state(1);
		#double = $derived(this.base * 2);

		increment() {
			return this.#double++;
		}

		get double() {
			return this.#double;
		}
	}

	const counter = new Counter();
	const old = counter.increment();
</script>

<p>{old} {counter.double}</p>
