<script module>
	class C {
		#x = $derived(1);
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
