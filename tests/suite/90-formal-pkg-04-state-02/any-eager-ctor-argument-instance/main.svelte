<script>
	class C {
		constructor() {
			console.log((this.x = $state.eager({ n: 1 })));
		}
	}
	new C();
</script>
