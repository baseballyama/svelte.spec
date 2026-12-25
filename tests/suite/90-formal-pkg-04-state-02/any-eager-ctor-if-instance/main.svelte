<script>
	class C {
		constructor() {
			if (true) {
				this.x = $state.eager({ n: 1 });
			}
		}
	}
	new C();
</script>
