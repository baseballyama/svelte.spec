<script module>
	class C {
		#x = $state({ n: 1 });
		get x() {
			return this.#x;
		}
	}
	new C();
</script>
