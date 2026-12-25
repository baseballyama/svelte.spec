<script module>
	class C {
		#x;
		constructor() {
			this.#x = $effect(() => {});
		}
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
