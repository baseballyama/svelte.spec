<script>
	class C {
		constructor() {
			const y = (this.x = $state.snapshot({ n: 1 }));
		}
	}
	new C();
</script>
