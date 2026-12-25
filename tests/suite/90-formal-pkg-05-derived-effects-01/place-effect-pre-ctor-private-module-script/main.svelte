<script module>
	class C {
		#x;
		constructor() {
			this.#x = $effect.pre(() => {});
		}
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
