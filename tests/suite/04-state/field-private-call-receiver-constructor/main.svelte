<script>
	class A {
		n = 5;
		#fn = $state(function () {
			return this?.n;
		});

		constructor() {
			this.result = this.#fn();
		}
	}

	const a = new A();
</script>

<p>{a.result}</p>
