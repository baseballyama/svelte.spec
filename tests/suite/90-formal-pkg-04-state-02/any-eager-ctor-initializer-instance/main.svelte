<script>
	class C {
		constructor() {
			const y = (this.x = $state.eager({ n: 1 }));
		}
	}
	new C();
</script>
