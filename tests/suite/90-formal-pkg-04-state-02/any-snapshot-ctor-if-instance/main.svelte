<script>
	class C {
		constructor() {
			if (true) {
				this.x = $state.snapshot({ n: 1 });
			}
		}
	}
	new C();
</script>
