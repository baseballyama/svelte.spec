<script>
	class Box {
		#a = $state();
		#b = $state({ v: 0 });
		#c = $state();
		#d = $state();
		pub = $state();

		run(o) {
			const ra = (this.#a ||= o);
			const rb = (this.#b &&= o);
			const rc = (this.#c ??= o);
			const rd = (this.#d = o);
			const rp = (this.pub ||= o);
			return [ra === this.#a, rb === this.#b, rc === this.#c, rd === this.#d, rp === o, ra === o, rb === o, rc === o, rd === o];
		}
	}

	const result = new Box().run({ v: 1 });
</script>

<p>{result.slice(0, 5).join(',')}</p>
<button onclick={() => console.log(result.slice(5))}>log</button>
