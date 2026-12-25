<script>
	class C {
		#x;
		constructor() {
			this.#x = $state.snapshot({ n: 1 });
		}
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
