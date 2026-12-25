<script>
	class C {
		#x = $derived.by(() => 1);
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
