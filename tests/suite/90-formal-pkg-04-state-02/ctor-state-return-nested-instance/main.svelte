<script>
	class C {
		constructor() {
			if (true) {
				return (this.x = $state({ n: 1 }));
			}
		}
	}
	new C();
</script>
