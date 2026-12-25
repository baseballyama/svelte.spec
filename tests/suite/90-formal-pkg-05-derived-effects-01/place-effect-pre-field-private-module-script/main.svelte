<script module>
	class C {
		#x = $effect.pre(() => {});
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
