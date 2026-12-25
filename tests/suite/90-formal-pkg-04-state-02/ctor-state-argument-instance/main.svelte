<script>
	class C {
		constructor() {
			console.log((this.x = $state({ n: 1 })));
		}
	}
	new C();
</script>
