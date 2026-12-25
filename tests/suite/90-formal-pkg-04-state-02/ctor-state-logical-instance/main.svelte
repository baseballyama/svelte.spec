<script>
	class C {
		constructor() {
			true && (this.x = $state({ n: 1 }));
		}
	}
	new C();
</script>
