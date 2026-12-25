<script>
	class C {
		constructor() {
			if (true) {
				this.x = $state.raw({ n: 1 });
			}
		}
	}
	new C();
</script>
