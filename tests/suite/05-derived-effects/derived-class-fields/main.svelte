<script>
	class Counter {
		count = $state(1);
		double = $derived(this.count * 2);
		#triple = $derived.by(() => this.count * 3);
		constructor(offset) {
			this.offset = $derived(this.count + offset);
		}
		get triple() {
			return this.#triple;
		}
	}
	const a = new Counter(100);
	const b = new Counter(200);
</script>

<button onclick={() => a.count++}>inc</button>
<output>{a.double} {a.triple} {a.offset} {b.double} {b.offset}</output>
