<script>
	class C {
		constructor() {
			this.x = {};
			this.x.y = $state.snapshot({ n: 1 });
		}
	}
	new C();
</script>
