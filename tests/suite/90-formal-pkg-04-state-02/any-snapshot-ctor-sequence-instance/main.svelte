<script>
	class C {
		constructor() {
			this.x = $state.snapshot({ n: 1 }), (this.y = 1);
		}
	}
	new C();
</script>
