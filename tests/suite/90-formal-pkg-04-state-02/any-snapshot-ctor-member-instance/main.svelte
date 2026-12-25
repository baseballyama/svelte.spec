<script>
	class C {
		constructor() {
			(this.x = $state.snapshot({ n: 1 })).y;
		}
	}
	new C();
</script>
