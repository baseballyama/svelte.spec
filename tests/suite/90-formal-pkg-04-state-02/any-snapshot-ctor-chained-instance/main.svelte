<script>
	class C {
		constructor() {
			this.y = this.x = $state.snapshot({ n: 1 });
		}
	}
	new C();
</script>
