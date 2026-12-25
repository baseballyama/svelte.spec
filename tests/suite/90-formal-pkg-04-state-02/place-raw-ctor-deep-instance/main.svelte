<script>
	class C {
		constructor() {
			this.x = {};
			this.x.y = $state.raw({ n: 1 });
		}
	}
	new C();
</script>
