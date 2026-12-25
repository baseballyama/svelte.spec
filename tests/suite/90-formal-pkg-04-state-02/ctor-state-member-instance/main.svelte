<script>
	class C {
		constructor() {
			(this.x = $state({ n: 1 })).y;
		}
	}
	new C();
</script>
