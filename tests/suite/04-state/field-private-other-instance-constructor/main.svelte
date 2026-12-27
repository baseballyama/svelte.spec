<script>
	class Counter {
		#count = $state(1);
		#raw = $state.raw(1);
		text;

		constructor(other) {
			if (other) this.text = `${other.#count} ${other.#raw}`;
		}

		up() {
			this.#count++;
			this.#raw++;
		}
	}

	const a = new Counter();

	$effect(() => {
		console.log(new Counter(a).text);
	});
</script>

<button onclick={() => a.up()}>up</button>
