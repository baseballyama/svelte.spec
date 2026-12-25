<script>
	class C {
		constructor() {
			console.log((this.x = $state.raw({ n: 1 })));
		}
	}
	new C();
</script>
