<script module>
	class C {
		#x = $effect(() => {});
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
