<script>
	class A {
		n = 5;
		#fn = $state(function () {
			return this?.n;
		});
		#raw = $state.raw(function () {
			return this?.n;
		});

		run() {
			return [this.#fn(), this.#raw(), this.#fn?.(), this.#raw`x`].join();
		}
	}

	const a = new A();
</script>

<p>{a.run()}</p>
