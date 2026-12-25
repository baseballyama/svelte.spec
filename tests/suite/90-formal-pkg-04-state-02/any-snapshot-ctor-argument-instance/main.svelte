<script>
	class C {
		constructor() {
			console.log((this.x = $state.snapshot({ n: 1 })));
		}
	}
	new C();
</script>
