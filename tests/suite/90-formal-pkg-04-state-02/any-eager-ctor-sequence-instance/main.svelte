<script>
	class C {
		constructor() {
			this.x = $state.eager({ n: 1 }), (this.y = 1);
		}
	}
	new C();
</script>
