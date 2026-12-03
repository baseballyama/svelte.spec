<script>
	let n = 0;
	function f(v) {
		n++;
		return v;
	}

	class Fields {
		#x = $state(1);
		#y = $state(0);
		#z = $state(null);
		pub = $state('p');

		run() {
			this.#x ||= f(2);
			this.#y &&= f(3);
			this.#x ??= f(4);
			this.pub ||= f(5);
			const short = n;
			this.#z ??= f(6);
			this.#y ||= f(7);
			this.#x &&= f(8);
			this.pub &&= f(9);
			return [short, n, this.#x, this.#y, this.#z, this.pub];
		}
	}

	const fields = new Fields();
</script>

<button onclick={() => console.log(fields.run())}>run</button>
