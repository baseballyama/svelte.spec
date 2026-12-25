<script>
	class C {
		constructor() {
			true && (this.x = $state.raw({ n: 1 }));
		}
	}
	new C();
</script>
