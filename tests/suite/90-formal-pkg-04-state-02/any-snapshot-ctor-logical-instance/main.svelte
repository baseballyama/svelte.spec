<script>
	class C {
		constructor() {
			true && (this.x = $state.snapshot({ n: 1 }));
		}
	}
	new C();
</script>
