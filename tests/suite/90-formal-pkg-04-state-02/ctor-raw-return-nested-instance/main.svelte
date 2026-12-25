<script>
	class C {
		constructor() {
			if (true) {
				return (this.x = $state.raw({ n: 1 }));
			}
		}
	}
	new C();
</script>
