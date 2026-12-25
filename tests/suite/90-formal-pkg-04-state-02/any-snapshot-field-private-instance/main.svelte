<script>
	class C {
		#x = $state.snapshot({ n: 1 });
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
