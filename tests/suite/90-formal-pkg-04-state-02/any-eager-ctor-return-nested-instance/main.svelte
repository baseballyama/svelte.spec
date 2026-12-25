<script>
	class C {
		constructor() {
			if (true) {
				return (this.x = $state.eager({ n: 1 }));
			}
		}
	}
	new C();
</script>
