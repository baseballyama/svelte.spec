<script>
	class C {
		constructor() {
			const y = (this.x = $state({ n: 1 }));
		}
	}
	new C();
</script>
