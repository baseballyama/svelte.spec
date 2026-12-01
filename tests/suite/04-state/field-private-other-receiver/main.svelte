<script>
	class Counter {
		#count = $state(0);

		get count() {
			return this.#count;
		}

		bump(other) {
			other.#count++;
		}
	}

	const a = new Counter();
	const b = new Counter();
</script>

<button onclick={() => a.bump(b)}>bump</button>
<p>{a.count} {b.count}</p>
