<script>
	class C {
		constructor() {
			this.x = {};
			this.x.y = $state.eager({ n: 1 });
		}
	}
	new C();
</script>
