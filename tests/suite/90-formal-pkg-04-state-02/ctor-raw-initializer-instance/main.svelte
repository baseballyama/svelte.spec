<script>
	class C {
		constructor() {
			const y = (this.x = $state.raw({ n: 1 }));
		}
	}
	new C();
</script>
