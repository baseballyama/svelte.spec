<script>
	class C {
		constructor() {
			if (true) {
				return (this.x = $state.snapshot({ n: 1 }));
			}
		}
	}
	new C();
</script>
