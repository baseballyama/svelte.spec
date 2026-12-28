<script>
	class A {
		n = 5;
		#fn = $derived(function () {
			return this?.n;
		});

		run() {
			return [this.#fn(), this.#fn?.(), this.#fn`x`].join();
		}
	}

	const a = new A();
</script>

<p>{a.run()}</p>
