<script>
	class C {
		constructor() {
			this.y = this.x = $state.eager({ n: 1 });
		}
	}
	new C();
</script>
